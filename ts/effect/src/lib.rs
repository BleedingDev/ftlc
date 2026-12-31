//! Native Effect diagnostics for the FTL TS driver. The upstream hooks operate on
//! tsrs types, so this pass needs its own typed program, not a second CLI or emit.
use ets_shim::{
    P,
    ast::Diagnostic,
    compiler::{self, ProgramOptions, ProgramRegions},
    core::{collections::OrderedMap, context::Context},
    diagnostics::Category,
    tsoptions::{self, CompilerOptionsValue, ParseConfigHost},
    vfs::{FS, bundled, osvfs},
};
use std::{
    ffi::{CStr, c_char, c_void},
    sync::Arc,
};

struct Host(String);
impl ParseConfigHost for Host {
    fn fs(&self) -> &dyn FS {
        osvfs::fs()
    }
    fn get_current_directory(&self) -> &str {
        &self.0
    }
}

#[repr(C)]
pub struct Finding {
    path: *const u8,
    path_len: usize,
    text: *const u8,
    text_len: usize,
    start: u32,
    end: u32,
    code: i32,
    category: i32,
}

type Report = extern "C" fn(*mut c_void, *const Finding) -> bool;

fn message(d: P<Diagnostic>, depth: usize, out: &mut String) {
    if depth > 0 {
        out.push('\n');
        out.push_str(&"  ".repeat(depth));
    }
    out.push_str(&d.localize());
    for &child in d.message_chain() {
        message(child, depth + 1, out);
    }
}

fn check(
    config: &str,
    args: &[String],
    data: *mut c_void,
    report: Report,
) -> Result<bool, &'static str> {
    #[cfg(not(feature = "direct"))]
    ets_etscheckerhooks::init();
    #[cfg(feature = "direct")]
    {
        static INIT: std::sync::Once = std::sync::Once::new();
        INIT.call_once(|| {
            ets_effectconfigraw::register();
            ets_effectconfigcheck::register();
        });
    }
    let host = Host(ets_shim::core::tspath::normalize_path(
        &osvfs::getwd().map_err(|_| "cannot read cwd")?,
    ));
    let cli = tsoptions::parse_command_line(args, &host);
    let mut raw = OrderedMap::default();
    raw.insert("compilerOptions".to_owned(), cli.raw.clone());
    let (parsed, errors) = tsoptions::get_parsed_command_line_of_config_file(
        config,
        cli.compiler_options().as_deref(),
        Some(&CompilerOptionsValue::Object(raw)),
        &host,
        None,
    );
    let parsed = parsed
        .filter(|_| errors.is_empty())
        .ok_or("cannot parse project")?;
    let opts = parsed.compiler_options().ok_or("no compiler options")?;
    let policy = opts.effect.get().ok_or("missing Effect policy")?;
    if opts.skip_lib_check.is_true() && compiler::lazy_dts_allowed() {
        compiler::enable_lazy_dts();
    }
    if ets_shim::core::fast::enabled() {
        compiler::Checker::enable_shared_results_by_default();
    }
    let fs = Arc::new(bundled::wrap_fs(osvfs::fs()));
    let compiler_host =
        compiler::new_cached_fs_compiler_host(&host.0, fs, &bundled::lib_path(), None, None, None);
    let regions = Arc::new(ProgramRegions::default());
    let mut input = ProgramOptions::new(P::new(parsed), compiler_host);
    input.borrow_import_names = true;
    input.regions = Some(Arc::clone(&regions));
    input.checker_regions = true;
    input.checker_diagnostic_regions = true;
    let ctx = Context::background();
    let program =
        compiler::new_program(&ctx, input).map_err(|_| "cannot construct Effect program")?;
    let result = (|| {
        #[cfg(feature = "direct")]
        let mut findings = direct(&ctx, program, &policy)?;
        #[cfg(not(feature = "direct"))]
        let mut findings = compiler::get_diagnostics_of_any_program(
            &ctx,
            program,
            None,
            false,
            &mut |ctx, file| program.get_bind_diagnostics(ctx, file),
            &mut |ctx, file| program.get_semantic_diagnostics(ctx, file),
        );
        findings.retain(|d| ets_rule::is_effect_code(d.code()));
        for &d in &findings {
            let mut text = String::new();
            message(d, 0, &mut text);
            let file = d.file();
            let path = file.as_ref().map_or("", |f| f.file_name());
            let finding = Finding {
                path: path.as_ptr(),
                path_len: path.len(),
                text: text.as_ptr(),
                text_len: text.len(),
                start: d.pos().unwrap_or_default(),
                end: d.end().unwrap_or_default(),
                code: d.code(),
                category: match d.category() {
                    Category::Warning => 0,
                    Category::Error => 1,
                    Category::Suggestion => 2,
                    Category::Message => 3,
                },
            };
            if !report(data, &finding) {
                return Err("diagnostic outside the FTL program");
            }
        }
        Ok(
            !ets_etsexecutehooks::filter_diagnostics_for_exit_code_exported(
                Some(&policy),
                &findings,
            )
            .is_empty(),
        )
    })();
    // SAFETY: this program is not shared or updated. The synchronous callback copied every
    // path and message, and all checker handles were dropped before freeing their regions.
    unsafe { compiler::free_unshared_program(program) };
    result
}

/// # Safety
/// `project` and the `argc` entries of `argv` must be valid C strings. The caller
/// must copy findings during the synchronous callback and not unwind across it.
#[cfg_attr(feature = "direct", unsafe(export_name = "ftl_effect_direct_v1"))]
#[cfg_attr(not(feature = "direct"), unsafe(no_mangle))]
pub unsafe extern "C" fn ftl_effect_v1(
    project: *const c_char,
    argc: usize,
    argv: *const *const c_char,
    data: *mut c_void,
    report: Report,
) -> i32 {
    let restore = ets_etscore::enter_command_line_mode();
    let run = std::panic::catch_unwind(|| {
        let read = |s| {
            unsafe { CStr::from_ptr(s) }
                .to_str()
                .map_err(|_| "invalid UTF-8 argument")
        };
        let args = if argc == 0 {
            &[]
        } else {
            unsafe { std::slice::from_raw_parts(argv, argc) }
        }
        .iter()
        .map(|&s| read(s).map(str::to_owned))
        .collect::<Result<Vec<_>, _>>()?;
        check(read(project)?, &args, data, report)
    });
    restore();
    match run {
        Ok(Ok(blocks)) => i32::from(blocks),
        Ok(Err(reason)) => {
            eprintln!("ftl-ts: {reason}");
            -1
        }
        Err(_) => -1,
    }
}

// Run the entire upstream registry, but ask for types only when a rule
// needs them. FTL owns the ordinary semantic and declaration checks.
#[cfg(feature = "direct")]
fn direct(
    ctx: &Context,
    program: &'static compiler::Program,
    policy: &ets_etscore::EffectPluginOptions,
) -> Result<Vec<P<Diagnostic>>, &'static str> {
    let mut findings = program.get_config_file_parsing_diagnostics();
    if !program.get_syntactic_diagnostics(ctx, None).is_empty() {
        return Ok(findings);
    }
    let initial = findings.len();
    findings.extend(program.get_program_diagnostics());
    program.bind_source_files();
    findings.extend(program.get_global_diagnostics(ctx));
    if findings.len() != initial || !ets_etscore::diagnostics_enabled(Some(policy)) {
        return Ok(findings);
    }
    let files: Vec<_> = program
        .get_source_files()
        .iter()
        .copied()
        .filter(|&file| {
            !file.is_declaration_file()
                && !program.is_source_file_from_external_library(file)
                && !program.skip_type_checking(file, false)
                && !ets_shim::ast::is_plain_js_file(Some(file), program.options().check_js)
        })
        .collect();
    let min = ets_rulerunner::min_visible_severity(Some(policy));
    let output = std::sync::Mutex::new(Ok(findings));
    if !program.for_each_checker_group(ctx, &files, |checker, _, file| {
        match ets_rulerunner::run(ctx, program, checker, file, Some(policy), None, min) {
            Ok(ds) if !ds.is_empty() => {
                if let Ok(all) = &mut *output.lock().unwrap() {
                    all.extend(ds);
                }
            }
            Ok(_) => (),
            Err(_) => *output.lock().unwrap() = Err("Effect rule failed"),
        }
    }) {
        return Err("no Effect checker pool");
    }
    output.into_inner().unwrap()
}
