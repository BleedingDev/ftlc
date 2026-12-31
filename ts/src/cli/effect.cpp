// MIT License, see LICENSE
// Optional Effect diagnostics. Two mutually exclusive integrations share this
// file: FTL_EFFECT_NATIVE is the standalone C++ implementation inside FTL;
// FTL_EFFECT loads the macOS provider used by the earlier prototypes.
#ifndef FTL_EFFECT_NATIVE
#ifndef __APPLE__
#error FTL_EFFECT currently requires macOS
#endif
#include <dlfcn.h>
#endif

namespace Effect {
#ifdef FTL_EFFECT_NATIVE
static Str path() { return Str("native"); }
static void load() {}
static int check(Compiler::Program*, TsOptions::ParsedCommandLine*, Str, Slice<Str>,
                 Slice<Ast::Diagnostic*>& diags) {
    // The native pass is collected per typed file inside the owning checker and
    // finalized in the driver after the ordinary semantic pass.
    diags = {};
    return 0;
}
#else
static Str path() {
    char buf[PATH_MAX];
    Str exe = own_path();
    if (!exe.n || !::realpath(OsFS::z(exe), buf)) return {};
    return TsPath::get_directory_path(Str(buf, int(strlen(buf)))) + "/libftl_effect.dylib";
}

// The provider links CoreServices. Let dyld run framework initializers in the
// parent before build/watch fork. Only the child calls Rust and starts workers.
static void* load() {
    Str lib = path();
    if (!lib.n || lib.n >= PATH_MAX) return nullptr;
    static void* handle = dlopen(OsFS::z(lib), RTLD_NOW | RTLD_LOCAL);
    return handle;
}

// Keep in sync with effect/src/lib.rs. Strings are borrowed for one callback.
struct Finding {
    const char* path;
    usize path_len;
    const char* text;
    usize text_len;
    u32 start, end;
    i32 code, category;
};
struct Pass {
    Compiler::Program* program;
    Ast::SourceFile* config;
    Slice<Ast::Diagnostic*> found;
};
static bool report(void* data, const Finding* f) {
    auto& pass = *static_cast<Pass*>(data);
    if (f->path_len > INT_MAX || f->text_len > INT_MAX || f->category < 0 || f->category > 3) return false;
    Ast::SourceFile* file = nullptr;
    if (f->path_len) {
        Str name(f->path, int(f->path_len));
        file = pass.config && pass.config->file_name() == name ? pass.config
            : pass.program->get_source_file(TsPath::RootedFilePath(name));
        if (!file || f->start > f->end || f->end > usize(file->text().n)) return false;
    }
    auto* msg = create(Diagnostics::Message{f->code, Diagnostics::Category(f->category),
                                           copy_str({f->text, int(f->text_len)})});
    pass.found.push(file ? Ast::new_diagnostic(file, Core::new_text_range(f->start, f->end), msg, nullptr)
                         : Ast::new_compiler_diagnostic(msg, nullptr));
    return true;
}
static int check(Compiler::Program* program, TsOptions::ParsedCommandLine* cmd, Str config, Slice<Str> args,
                 Slice<Ast::Diagnostic*>& diags) {
    auto* o = program->options();
    if (!config.n || o->no_check == Core::TSTrue || o->list_files_only == Core::TSTrue
        || !Core::some(o->plugins, [](Core::PluginImport p) { return p.name == "@effect/language-service"; })) return 0;
    void* handle = load();
    using Check = int (*)(const char*, usize, const char* const*, void*, bool (*)(void*, const Finding*));
#ifdef FTL_EFFECT_DIRECT
    const char* entry = "ftl_effect_direct_v1";
#else
    const char* entry = "ftl_effect_v1";
#endif
    auto run = handle ? reinterpret_cast<Check>(dlsym(handle, entry)) : nullptr;
    if (!run) {
        if (const char* error = dlerror()) fprintf(stderr, "ftl-ts: %s\n", error);
        return -1;
    }
    Slice<const char*> argv;
    for (auto arg : args) argv.push((arg + Str("\0", 1)).p);
    Pass pass{program, cmd->config_file ? cmd->config_file->source_file : nullptr, {}};
    int result = run(OsFS::z(config), len(args), argv.p, &pass, report);
    diags = pass.found;
    return result;
}
#endif
}
