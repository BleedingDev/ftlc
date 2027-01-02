// Effect language-service rules and messages © 2026 Effect, MIT.
// Reimplemented in C++ from the pinned @effect/language-service 0.80.0 rules
// and evaluated on FTL's own program, AST, binder and type checker. See
// NOTICE.md and src/licenses/Effect-LICENSE.txt. It has no tsrs, Rust, Go, JS,
// subprocess or dynamic library dependency.

namespace EffectNative {

// Rules for one file run on its owning checker's thread, so the AST node
// list and pipe-flow list a file shares across those rules live in thread
// storage and are replaced when the thread moves to another file or program.
static std::atomic<u64> g_shared_generation{1};
static thread_local Ast::SourceFile* g_nodes_file;
static thread_local Slice<Ast::Node*> g_nodes_for_file;
static thread_local u64 g_nodes_generation;


enum Severity : u8 { SeverityOff, SeverityWarning, SeverityError, SeveritySuggestion, SeverityMessage, SeveritySkipFile };

static Severity parse_severity(Str s) {
    s = Strings::to_lower(Strings::trim_space(s));
    if (s == "off") return SeverityOff;
    if (s == "warning" || s == "warn") return SeverityWarning;
    if (s == "error") return SeverityError;
    if (s == "suggestion") return SeveritySuggestion;
    if (s == "message") return SeverityMessage;
    if (s == "skip-file") return SeveritySkipFile;
    return SeverityError;
}
static int severity_rank(Severity s) {
    switch (s) {
        case SeverityError: return 4;
        case SeverityWarning: return 3;
        case SeveritySuggestion: return 2;
        case SeverityMessage: return 1;
        default: return 0;
    }
}
static bool severity_visible(Severity s, Severity min) { return severity_rank(s) >= severity_rank(min); }
static bool severity_off(Severity s) { return s == SeverityOff || s == SeveritySkipFile; }
static Diagnostics::Category category_of(Severity s) {
    switch (s) {
        case SeverityError: return Diagnostics::CategoryError;
        case SeveritySuggestion: return Diagnostics::CategorySuggestion;
        case SeverityMessage: return Diagnostics::CategoryMessage;
        default: return Diagnostics::CategoryWarning;
    }
}


static Str arena_copy(Str s) {
    char* p = alloc_n<char>(usize(s.n) + 1);
    if (s.n) memcpy(p, s.p, usize(s.n));
    p[s.n] = 0;
    return Str(p, s.n);
}

struct RuleSeverity {
    Str rule;
    Severity severity{};
};
struct Directive {
    int line{};
    int pos{};
    int end{};
    bool next_line{};
    Slice<RuleSeverity> rules{};
};
struct DirectiveSet {
    Slice<Directive*> by_line[1]; // unused placeholder
    HashMap<int, Slice<Directive*>> next_line = make_map<int, Slice<Directive*>>();
    Slice<RuleSeverity> file_level{};
    Slice<Directive*> sections{};
    HashMap<int, bool> used = make_map<int, bool>();
};
struct KeyPattern {
    Str target{};
    Str pattern{};
    Slice<Str> skip_leading_path{};
};
struct Override {
    Slice<Str> include{};
    Slice<Str> exclude{};
    Collections::OrderedMap<Str, Severity>* severities{};
    bool has_allowed_unstable{};
    Slice<Str> allowed_unstable{};
    bool has_allowed_experimental{};
    Slice<Str> allowed_experimental{};
    bool has_allowed_duplicated{};
    Slice<Str> allowed_duplicated{};
    bool has_namespace_packages{};
    Slice<Str> namespace_packages{};
    bool has_barrel_packages{};
    Slice<Str> barrel_packages{};
    bool has_top_level_named_reexports{};
    bool follow_reexports{};
    bool has_effect_fn{};
    Slice<Str> effect_fn{};
    bool has_key_patterns{};
    Slice<KeyPattern> key_patterns{};
    bool has_extended_key_detection{};
    bool extended_key_detection{};
    bool has_pipeable_min_arg_count{};
    int pipeable_min_arg_count{};
    bool has_branded_schema_classes{};
    Slice<Str> branded_schema_classes{};
};
struct Options {
    bool present{};
    bool diagnostics{true};
    bool include_suggestions{true};
    bool ignore_suggestions_exit{true};
    bool ignore_warnings_exit{false};
    bool ignore_errors_exit{false};
    Collections::OrderedMap<Str, Severity>* severities{};
    Slice<Override> overrides{};
    Slice<Str> allowed_unstable{};
    Slice<Str> allowed_experimental{};
    Slice<Str> allowed_duplicated{};
    Slice<Str> namespace_packages{};
    Slice<Str> barrel_packages{};
    bool follow_reexports{};
    Slice<Str> effect_fn{};
    Slice<KeyPattern> key_patterns{};
    bool extended_key_detection{};
    int pipeable_min_arg_count{2};
    bool has_branded_schema_classes{};
    Slice<Str> branded_schema_classes{};
};

static bool glob_segment_matches(Str pattern, Str text) {
    int pi = 0, ti = 0, star = -1, mark = 0;
    while (ti < text.n) {
        if (pi < pattern.n && (pattern[pi] == '?' || pattern[pi] == text[ti])) {
            ++pi;
            ++ti;
        } else if (pi < pattern.n && pattern[pi] == '*') {
            star = pi++;
            mark = ti;
        } else if (star >= 0) {
            pi = star + 1;
            ti = ++mark;
        } else return false;
    }
    while (pi < pattern.n && pattern[pi] == '*') ++pi;
    return pi == pattern.n;
}
static Slice<Str> split_path_parts(Str s) {
    Slice<Str> out{};
    int from = 0;
    for (int i = 0; i <= s.n; ++i) {
        if (i == s.n || s[i] == '/') {
            out.push(s.sub(from, i));
            from = i + 1;
        }
    }
    return out;
}
static bool glob_parts_match(Slice<Str> pat, int pi, Slice<Str> path, int si) {
    while (pi < len(pat)) {
        Str p = pat[pi];
        if (p == "**") {
            for (int k = si; k <= len(path); ++k)
                if (glob_parts_match(pat, pi + 1, path, k)) return true;
            return false;
        }
        if (si >= len(path)) return false;
        if (!glob_segment_matches(p, path[si])) return false;
        ++pi;
        ++si;
    }
    return si == len(path);
}
static bool glob_match_path(Str pattern, Str path, Str base_dir) {
    if (pattern == "") return false;
    if (Strings::has_prefix(pattern, "${configDir}")) {
        Str b = base_dir;
        while (b.n && b[b.n - 1] == '/') b = b.to(b.n - 1);
        pattern = b + pattern.from(12);
    } else if (!Strings::has_prefix(pattern, "/") && !Strings::has_prefix(pattern, "**/") && base_dir.n) {
        Str b = base_dir;
        while (b.n && b[b.n - 1] == '/') b = b.to(b.n - 1);
        pattern = b + Str("/") + pattern;
    }
    auto pat = split_path_parts(pattern);
    auto parts = split_path_parts(path);
    return glob_parts_match(pat, 0, parts, 0);
}
static Slice<Str> json_string_list(Any v) {
    Slice<Str> out{};
    auto [arr, ok] = as_ok<Slice<Any>>(v);
    if (ok) {
        for (auto item : arr)
            if (item.is<Str>()) out.push(as<Str>(item));
    }
    return out;
}
static Slice<KeyPattern> parse_key_patterns(Any value) {
    Slice<KeyPattern> out{};
    auto [arr, ok] = as_ok<Slice<Any>>(value);
    if (!ok) return out;
    for (auto item : arr) {
        auto m = as<TsOptions::JsonMap*>(item);
        if (!m) continue;
        KeyPattern kp;
        kp.target = Str("service", 7);
        kp.pattern = Str("default", 7);
        Slice<Str> def{};
        def.push(Str("src/", 4));
        kp.skip_leading_path = def;
        if (auto v = m->get_or_zero("target"); v.is<Str>()) kp.target = as<Str>(v);
        if (auto v = m->get_or_zero("pattern"); v.is<Str>()) kp.pattern = as<Str>(v);
        auto sv = m->get_or_zero("skipLeadingPath");
        if (sv != nullptr) kp.skip_leading_path = json_string_list(sv);
        out.push(kp);
    }
    return out;
}
static Collections::OrderedMap<Str, Severity>* parse_severity_map(Any value) {
    auto* out = create<Collections::OrderedMap<Str, Severity>>();
    if (auto m = as<TsOptions::JsonMap*>(value)) {
        for (auto [k, v] : each(m))
            if (v.is<Str>()) out->set(k, parse_severity(as<Str>(v)));
    }
    return out;
}
static Collections::OrderedMap<Str, Severity>* effective_severities(Options& o, Str file_name, Str base_dir) {
    if (!len(o.overrides)) return o.severities;
    auto* out = create<Collections::OrderedMap<Str, Severity>>();
    if (o.severities)
        for (auto [k, v] : o.severities->mp) out->set(k, v);
    for (auto& ov : o.overrides) {
        bool matched = true;
        if (len(ov.include)) {
            matched = false;
            for (auto p : ov.include)
                if (glob_match_path(p, file_name, base_dir)) { matched = true; break; }
        }
        if (matched && len(ov.exclude)) {
            for (auto p : ov.exclude)
                if (glob_match_path(p, file_name, base_dir)) {
                    matched = false;
                    break;
                }
        }
        if (!matched || !ov.severities) continue;
        for (auto [k, v] : ov.severities->mp) out->set(k, v);
    }
    return out;
}

static bool override_matches(Override& ov, Str file_name, Str base_dir) {
    bool matched = true;
    if (len(ov.include)) {
        matched = false;
        for (auto p : ov.include)
            if (glob_match_path(p, file_name, base_dir)) {
                matched = true;
                break;
            }
    }
    if (matched && len(ov.exclude)) {
        for (auto p : ov.exclude)
            if (glob_match_path(p, file_name, base_dir)) {
                matched = false;
                break;
            }
    }
    return matched;
}
static Slice<Str> normalize_package_list(Slice<Str> in) {
    Slice<Str> out{};
    for (auto s : in) {
        Str v = Strings::to_lower(Strings::trim_space(s));
        if (v.n) out.push(v);
    }
    return out;
}
static Options effective_options(Options& o, Str file_name, Str base_dir) {
    if (!len(o.overrides)) return o;
    Options eff = o;
    bool any = false;
    for (auto& ov : o.overrides) {
        if (!override_matches(ov, file_name, base_dir)) continue;
        any = true;
        if (ov.has_allowed_unstable) eff.allowed_unstable = ov.allowed_unstable;
        if (ov.has_allowed_experimental) eff.allowed_experimental = ov.allowed_experimental;
        if (ov.has_allowed_duplicated) eff.allowed_duplicated = ov.allowed_duplicated;
        if (ov.has_namespace_packages) eff.namespace_packages = normalize_package_list(ov.namespace_packages);
        if (ov.has_barrel_packages) eff.barrel_packages = normalize_package_list(ov.barrel_packages);
        if (ov.has_top_level_named_reexports) eff.follow_reexports = ov.follow_reexports;
        if (ov.has_effect_fn) eff.effect_fn = ov.effect_fn;
        if (ov.has_key_patterns) eff.key_patterns = ov.key_patterns;
        if (ov.has_extended_key_detection) eff.extended_key_detection = ov.extended_key_detection;
        if (ov.has_pipeable_min_arg_count) eff.pipeable_min_arg_count = ov.pipeable_min_arg_count;
        if (ov.has_branded_schema_classes) {
            eff.has_branded_schema_classes = true;
            eff.branded_schema_classes = ov.branded_schema_classes;
        }
    }
    return any ? eff : o;
}

static bool is_geometry_char(char c) {
    return (c >= '0' && c <= '9') || (c >= 'A' && c <= 'Z') || (c >= 'a' && c <= 'z') || c == '_' || c == ':' ||
           c == '-' || c == '*';
}
static bool is_word_char(char c) {
    return (c >= '0' && c <= '9') || (c >= 'A' && c <= 'Z') || (c >= 'a' && c <= 'z') || c == '_';
}

static Slice<Directive*> collect_directives(Str text) {
    Slice<Directive*> out{};
    if (!Strings::contains(text, "@effect-diagnostics")) return out;
    int line = 0;
    for (Str rest = text;;) {
        int nl = Strings::index_byte(rest, '\n');
        Str ln = nl >= 0 ? rest.to(nl) : rest;
        int base = text.n - rest.n;
        int at = Strings::index(ln, "@effect-diagnostics");
        if (at >= 0) {
            int p = at + int(sizeof("@effect-diagnostics") - 1);
            bool next = false;
            if (p + 10 <= ln.n && ln.sub(p, p + 10) == "-next-line") {
                next = true;
                p += 10;
            }
            int q = p;
            while (q < ln.n && (ln[q] == ' ' || ln[q] == '\t' || ln[q] == '\r' || ln[q] == '\f' || ln[q] == '\v')) ++q;
            if (q > p && q < ln.n) {
                int e = q;
                while (e < ln.n) {
                    while (e < ln.n && is_geometry_char(ln[e])) ++e;
                    int look = e;
                    while (look < ln.n && (ln[look] == ' ' || ln[look] == '\t' || ln[look] == '\r')) ++look;
                    if (look > e && look < ln.n && is_geometry_char(ln[look])) e = look;
                    else break;
                }
                Slice<RuleSeverity> rules{};
                for (Str chunk : Strings::split(ln.sub(q, e), Str(" "))) {
                    if (!len(chunk)) continue;
                    int colon = Strings::index_byte(chunk, ':');
                    if (colon <= 0 || colon >= chunk.n - 1) continue;
                    Str rname = chunk.to(colon), sname = chunk.from(colon + 1);
                    bool ok = true;
                    for (int i = 0; i < rname.n; ++i)
                        if (!(is_word_char(rname[i]) || rname[i] == '*')) ok = false;
                    for (int i = 0; i < sname.n; ++i)
                        if (!(is_word_char(sname[i]) || sname[i] == '-')) ok = false;
                    if (!ok) continue;
                    rules.push(RuleSeverity{rname, parse_severity(sname)});
                }
                if (len(rules)) {
                    auto d = create<Directive>();
                    d->line = line;
                    d->pos = base + at;
                    d->end = base + e;
                    d->next_line = next;
                    d->rules = rules;
                    out.push(d);
                }
            }
        }
        if (nl < 0) break;
        rest = rest.from(nl + 1);
        ++line;
    }
    return out;
}

static bool rule_matches(Str pattern, Str rule) {
    return pattern == "*" || Strings::equal_fold(pattern, rule);
}
static void build_directive_set(DirectiveSet& ds, Slice<Directive*> dirs) {
    for (auto d : dirs) {
        bool has_skip = false;
        for (auto rs : d->rules)
            if (rs.severity == SeveritySkipFile) {
                ds.file_level.push(rs);
                has_skip = true;
            }
        if (d->next_line) {
            auto line = d->line + 1;
            auto list = ds.next_line[line];
            list.push(d);
            ds.next_line.set(line, list);
        } else if (!has_skip) {
            Slice<RuleSeverity> keep{};
            for (auto rs : d->rules)
                if (rs.severity != SeveritySkipFile) keep.push(rs);
            if (len(keep)) {
                auto copy = alloc<Directive>(*d);
                copy->rules = keep;
                ds.sections.push(copy);
            }
        }
    }
}
static bool ds_is_skip_file(DirectiveSet& ds, Str rule) {
    for (auto rs : ds.file_level)
        if (rule_matches(rs.rule, rule)) return true;
    return false;
}
static bool ds_has_enabling(DirectiveSet& ds, Str rule) {
    for (auto d : ds.sections)
        for (auto rs : d->rules)
            if (rule_matches(rs.rule, rule) && !severity_off(rs.severity)) return true;
    for (auto [_, list] : ds.next_line)
        for (auto d : list)
            for (auto rs : d->rules)
                if (rule_matches(rs.rule, rule) && !severity_off(rs.severity)) return true;
    return false;
}
static bool ds_has_any(DirectiveSet& ds, Str rule) {
    for (auto rs : ds.file_level)
        if (rule_matches(rs.rule, rule)) return true;
    for (auto d : ds.sections)
        for (auto rs : d->rules)
            if (rule_matches(rs.rule, rule)) return true;
    for (auto [_, list] : ds.next_line)
        for (auto d : list)
            for (auto rs : d->rules)
                if (rule_matches(rs.rule, rule)) return true;
    return false;
}
static Severity ds_effective(DirectiveSet& ds, Str rule, int line, Severity def, bool mark_used) {
    for (auto rs : ds.file_level)
        if (rule_matches(rs.rule, rule)) return SeveritySkipFile;
    if (auto [list, ok] = ds.next_line.find(line); ok)
        for (auto d : list)
            for (auto rs : d->rules)
                if (rule_matches(rs.rule, rule)) {
                    if (mark_used) ds.used.set(d->line, true);
                    return rs.severity;
                }
    for (int i = len(ds.sections) - 1; i >= 0; --i) {
        auto d = ds.sections[i];
        if (d->line > line) continue;
        for (auto rs : d->rules)
            if (rule_matches(rs.rule, rule)) return rs.severity;
    }
    return def;
}

struct Options ParseOptions(TsOptions::ParsedCommandLine* cmd) {
    Options o;
    if (!cmd) return o;
    auto* opts = TsOptions::ParsedCommandLine::compiler_options(cmd);
    if (!opts) return o;
    for (auto p : opts->plugins) {
        if (p.name != "@effect/language-service") continue;
        auto* fields = as<TsOptions::JsonMap*>(p.raw);
        o.present = true;
        if (fields) {
            if (auto v = fields->get_or_zero("diagnostics"); v.is<bool>()) o.diagnostics = as<bool>(v);
            if (auto v = fields->get_or_zero("includeSuggestionsInTsc"); v.is<bool>()) o.include_suggestions = as<bool>(v);
            if (auto v = fields->get_or_zero("ignoreEffectSuggestionsInTscExitCode"); v.is<bool>()) o.ignore_suggestions_exit = as<bool>(v);
            if (auto v = fields->get_or_zero("ignoreEffectWarningsInTscExitCode"); v.is<bool>()) o.ignore_warnings_exit = as<bool>(v);
            if (auto v = fields->get_or_zero("ignoreEffectErrorsInTscExitCode"); v.is<bool>()) o.ignore_errors_exit = as<bool>(v);
            auto sv = fields->get_or_zero("diagnosticSeverity");
            if (sv != nullptr) {
                if (auto m = as<TsOptions::JsonMap*>(sv)) {
                    o.severities = parse_severity_map(sv);
                } else {
                    // diagnosticSeverity: null explicitly disables the plugin.
                    o.present = false;
                }
            }
            o.allowed_unstable = json_string_list(fields->get_or_zero("allowedUnstableApis"));
            o.allowed_experimental = json_string_list(fields->get_or_zero("allowedExperimentalApis"));
            o.allowed_duplicated = json_string_list(fields->get_or_zero("allowedDuplicatedPackages"));
            auto normalize_packages = [](Slice<Str> in) {
                Slice<Str> out{};
                for (auto s : in) {
                    Str v = Strings::to_lower(Strings::trim_space(s));
                    if (v.n) out.push(v);
                }
                return out;
            };
            o.namespace_packages = normalize_packages(json_string_list(fields->get_or_zero("namespaceImportPackages")));
            o.barrel_packages = normalize_packages(json_string_list(fields->get_or_zero("barrelImportPackages")));
            if (auto v = fields->get_or_zero("topLevelNamedReexports"); v.is<Str>())
                o.follow_reexports = Strings::to_lower(Strings::trim_space(as<Str>(v))) == "follow";
            o.effect_fn = json_string_list(fields->get_or_zero("effectFn"));
            if (auto v = fields->get_or_zero("keyPatterns"); v != nullptr) o.key_patterns = parse_key_patterns(v);
            if (auto v = fields->get_or_zero("extendedKeyDetection"); v.is<bool>())
                o.extended_key_detection = as<bool>(v);
            if (auto v = fields->get_or_zero("pipeableMinArgCount"); v.is<double>())
                o.pipeable_min_arg_count = int(as<double>(v));
            if (fields->get_or_zero("brandedSchemaClasses") != nullptr) {
                o.has_branded_schema_classes = true;
                o.branded_schema_classes = json_string_list(fields->get_or_zero("brandedSchemaClasses"));
            }
            if (!len(o.effect_fn)) {
                Slice<Str> d{};
                d.push(Str("span"));
                o.effect_fn = d;
            }
            auto [ovs, has_ovs] = as_ok<Slice<Any>>(fields->get_or_zero("overrides"));
            if (has_ovs) {
                for (auto item : ovs) {
                    auto m = as<TsOptions::JsonMap*>(item);
                    if (!m) continue;
                    Override ov;
                    ov.include = json_string_list(m->get_or_zero("include"));
                    ov.exclude = json_string_list(m->get_or_zero("exclude"));
                    if (auto opts2 = as<TsOptions::JsonMap*>(m->get_or_zero("options"))) {
                        auto s2 = opts2->get_or_zero("diagnosticSeverity");
                        if (s2 != nullptr && s2.is<TsOptions::JsonMap*>()) ov.severities = parse_severity_map(s2);
                        auto read_list = [&](const char* key, bool& present, Slice<Str>& out) {
                            auto v = opts2->get_or_zero(Str(key, int(strlen(key))));
                            if (v == nullptr) return;
                            present = true;
                            out = json_string_list(v);
                        };
                        read_list("allowedUnstableApis", ov.has_allowed_unstable, ov.allowed_unstable);
                        read_list("allowedExperimentalApis", ov.has_allowed_experimental, ov.allowed_experimental);
                        read_list("allowedDuplicatedPackages", ov.has_allowed_duplicated, ov.allowed_duplicated);
                        read_list("namespaceImportPackages", ov.has_namespace_packages, ov.namespace_packages);
                        read_list("barrelImportPackages", ov.has_barrel_packages, ov.barrel_packages);
                        read_list("effectFn", ov.has_effect_fn, ov.effect_fn);
                        if (auto kv = opts2->get_or_zero("keyPatterns"); kv != nullptr) {
                            ov.has_key_patterns = true;
                            ov.key_patterns = parse_key_patterns(kv);
                        }
                        if (auto ev = opts2->get_or_zero("extendedKeyDetection"); ev.is<bool>()) {
                            ov.has_extended_key_detection = true;
                            ov.extended_key_detection = as<bool>(ev);
                        }
                        if (auto pv = opts2->get_or_zero("pipeableMinArgCount"); pv.is<double>()) {
                            ov.has_pipeable_min_arg_count = true;
                            ov.pipeable_min_arg_count = int(as<double>(pv));
                        }
                        if (opts2->get_or_zero("brandedSchemaClasses") != nullptr) {
                            ov.has_branded_schema_classes = true;
                            ov.branded_schema_classes =
                                json_string_list(opts2->get_or_zero("brandedSchemaClasses"));
                        }
                        auto rv = opts2->get_or_zero("topLevelNamedReexports");
                        if (rv != nullptr && rv.is<Str>()) {
                            ov.has_top_level_named_reexports = true;
                            ov.follow_reexports =
                                Strings::to_lower(Strings::trim_space(as<Str>(rv))) == "follow";
                        }
                    }
                    o.overrides.push(ov);
                }
            }
        }
        break;
    }
    return o;
}

struct RuleDef {
    const char* name;
    i32 code;
    Severity default_severity;
};

static const RuleDef known_rules[] = {
{"abortControllerInEffect", 377111, SeveritySuggestion},
    {"acquireReleaseDisposable", 377119, SeveritySuggestion},
    {"allOfMapToForEach", 377113, SeveritySuggestion},
    {"anyUnknownInErrorContext", 377030, SeverityOff},
    {"apiStabilityLeak", 377137, SeverityOff},
    {"asyncFunction", 377081, SeverityOff},
    {"catchAllTagDispatchToCatchTag", 377122, SeveritySuggestion},
    {"catchAllToMapError", 377010, SeveritySuggestion},
    {"catchChainToFirstSuccessOf", 377107, SeveritySuggestion},
    {"catchConditionalRefailToCatchIf", 377116, SeveritySuggestion},
    {"catchDieToOrDie", 377115, SeveritySuggestion},
    {"catchIfTagToCatchTag", 377131, SeveritySuggestion},
    {"catchRefailToTapError", 377133, SeveritySuggestion},
    {"catchTagToCatchReason", 377110, SeveritySuggestion},
    {"catchToIgnore", 377099, SeveritySuggestion},
    {"catchToOrElseSucceed", 377095, SeveritySuggestion},
    {"catchUnfailableEffect", 377009, SeveritySuggestion},
    {"classSelfMismatch", 377046, SeverityError},
    {"cryptoRandomUUID", 377078, SeverityOff},
    {"cryptoRandomUUIDInEffect", 377079, SeverityOff},
    {"deprecatedRuleName", 377158, SeverityOff},
    {"deterministicKeys", 377049, SeverityOff},
    {"duplicatePackage", 377051, SeverityWarning},
    {"effectDoNotation", 377085, SeverityOff},
    {"effectFnIife", 377011, SeverityWarning},
    {"effectFnImplicitAny", 377062, SeverityError},
    {"effectFnOpportunity", 377047, SeveritySuggestion},
    {"effectGenUsesAdapter", 377027, SeverityWarning},
    {"effectInFailure", 377054, SeverityWarning},
    {"effectInVoidSuccess", 377020, SeverityWarning},
    {"effectMapFlatten", 377086, SeveritySuggestion},
    {"effectMapVoid", 377018, SeveritySuggestion},
    {"effectSleepZeroToYieldNow", 377142, SeveritySuggestion},
    {"effectSucceedWithUndefined", 377162, SeveritySuggestion},
    {"effectSucceedWithVoid", 377016, SeveritySuggestion},
    {"effectTryWithoutCatch", 377169, SeverityOff},
    {"emptySchemaStructInTool", 377237, SeveritySuggestion},
    {"errorPayloadShadowsName", 377145, SeveritySuggestion},
    {"experimentalApiUsage", 377135, SeverityWarning},
    {"extendsNativeError", 377055, SeverityOff},
    {"failCauseToConstructor", 377155, SeveritySuggestion},
    {"flatMapConditionalToFilterOrFail", 377120, SeveritySuggestion},
    {"flatMapIdentityToFlatten", 377151, SeveritySuggestion},
    {"flatMapIgnoredParamToAndThen", 377132, SeveritySuggestion},
    {"flatMapMapToZipWith", 377218, SeveritySuggestion},
    {"flatMapProvideServiceToProvideServiceEffect", 377194, SeveritySuggestion},
    {"flatMapToMap", 377100, SeveritySuggestion},
    {"flatMapToTap", 377144, SeveritySuggestion},
    {"floatingEffect", 377001, SeverityError},
    {"floatingEffectInVitest", 377105, SeverityError},
    {"forLoopPushToForEach", 377170, SeverityOff},
    {"genericEffectServices", 377043, SeverityWarning},
    {"globalConsole", 377064, SeverityOff},
    {"globalConsoleInEffect", 377065, SeverityOff},
    {"globalDate", 377066, SeverityOff},
    {"globalDateInEffect", 377067, SeverityOff},
    {"globalErrorInEffectCatch", 377022, SeverityWarning},
    {"globalErrorInEffectFailure", 377023, SeverityWarning},
    {"globalFetch", 377061, SeverityOff},
    {"globalFetchInEffect", 377063, SeverityOff},
    {"globalJson", 377156, SeverityOff},
    {"globalJsonInEffect", 377157, SeverityOff},
    {"globalRandom", 377070, SeverityOff},
    {"globalRandomInEffect", 377071, SeverityOff},
    {"globalTimers", 377072, SeverityOff},
    {"globalTimersInEffect", 377073, SeverityOff},
    {"instanceOfSchema", 377042, SeverityOff},
    {"layerMergeAllWithDependencies", 377035, SeverityWarning},
    {"lazyEffect", 377091, SeveritySuggestion},
    {"lazyPromiseInEffectSync", 377082, SeverityWarning},
    {"leakingRequirements", 377041, SeveritySuggestion},
    {"manualMetricTapToTrack", 377154, SeveritySuggestion},
    {"mapConstToAs", 377152, SeveritySuggestion},
    {"mapMapErrorToMapBoth", 377153, SeverityOff},
    {"mapSomeCatchNoSuchElement", 377167, SeveritySuggestion},
    {"mapSomeToAsSome", 377114, SeveritySuggestion},
    {"matchBooleanToIsSuccess", 377173, SeveritySuggestion},
    {"matchEffectToMapBoth", 377126, SeveritySuggestion},
    {"matchEffectToMatch", 377125, SeveritySuggestion},
    {"matchToResultOrOption", 377175, SeveritySuggestion},
    {"missedPipeableOpportunity", 377050, SeverityOff},
    {"missingConcurrencyOption", 377188, SeverityOff},
    {"missingEffectContext", 377004, SeverityError},
    {"missingEffectError", 377003, SeverityError},
    {"missingEffectServiceDependency", 377039, SeverityOff},
    {"missingLayerContext", 377034, SeverityError},
    {"missingPipeableSignature", 377101, SeverityOff},
    {"missingReturnYieldStar", 377006, SeverityError},
    {"missingStarInYieldEffectGen", 377007, SeverityError},
    {"multipleCatchTag", 377092, SeveritySuggestion},
    {"multipleEffectProvide", 377033, SeverityWarning},
    {"nestedEffectGenYield", 377083, SeverityOff},
    {"newPromise", 377080, SeverityOff},
    {"newSchemaClass", 377094, SeverityOff},
    {"noStaticLayerOnService", 377236, SeverityOff},
    {"nodeBuiltinImport", 377057, SeverityOff},
    {"nonObjectEffectServiceType", 377048, SeverityError},
    {"obsoleteMatchImport", 377129, SeverityWarning},
    {"obsoleteSchemaImport", 377128, SeverityWarning},
    {"onExitFailureToOnError", 377184, SeveritySuggestion},
    {"optionMatchBooleanToPredicate", 377246, SeveritySuggestion},
    {"optionMatchToCombinator", 377241, SeveritySuggestion},
    {"optionMatchToFromOption", 377118, SeveritySuggestion},
    {"outdatedApi", 377052, SeverityWarning},
    {"overriddenSchemaConstructor", 377044, SeverityError},
    {"preferBarrelImport", 377148, SeverityOff},
    {"preferEffectArray", 377140, SeverityOff},
    {"preferEffectNumber", 377230, SeverityOff},
    {"preferEffectRecord", 377143, SeverityOff},
    {"preferEffectString", 377150, SeverityOff},
    {"preferNamespaceImport", 377146, SeverityOff},
    {"preferSchemaOverJson", 377026, SeverityOff},
    {"preferSchemaTaggedError", 377139, SeverityOff},
    {"preferSchemaTypeProperty", 377104, SeverityOff},
    {"preferSucceedSomeOrNone", 377117, SeveritySuggestion},
    {"preferTypedSchemaDecoder", 377112, SeveritySuggestion},
    {"preferUnsafeConstructor", 377109, SeveritySuggestion},
    {"processEnv", 377076, SeverityOff},
    {"processEnvInEffect", 377077, SeverityOff},
    {"promiseAllInEffect", 377198, SeverityOff},
    {"promiseInEffectSuccess", 377108, SeverityWarning},
    {"promiseRaceInEffect", 377212, SeverityOff},
    {"provideLayerSucceedToProvideService", 377124, SeveritySuggestion},
    {"provideMergeAllToArray", 377161, SeverityOff},
    {"raceFirstWithSleepToTimeout", 377121, SeveritySuggestion},
    {"redundantMapError", 377088, SeveritySuggestion},
    {"redundantOrDie", 377096, SeveritySuggestion},
    {"redundantSchemaTagIdentifier", 377045, SeveritySuggestion},
    {"resultMatchToFromResult", 377165, SeveritySuggestion},
    {"returnEffectInGen", 377014, SeveritySuggestion},
    {"runEffectInsideEffect", 377024, SeveritySuggestion},
    {"runOfExitToRunExit", 377123, SeveritySuggestion},
    {"schemaClassMissingBrand", 377141, SeveritySuggestion},
    {"schemaClassObjectLiteral", 377149, SeverityWarning},
    {"schemaLiteralNonFinite", 377106, SeverityError},
    {"schemaNumber", 377098, SeveritySuggestion},
    {"schemaOpaqueInstanceMember", 377102, SeverityError},
    {"schemaStructWithTag", 377036, SeveritySuggestion},
    {"schemaSync", 377130, SeverityOff},
    {"schemaSyncInEffect", 377037, SeveritySuggestion},
    {"schemaUnionOfLiterals", 377038, SeverityOff},
    {"scopeInLayerEffect", 377031, SeverityWarning},
    {"serviceNotAsClass", 377056, SeverityOff},
    {"sqlTaggedRowTypeToSqlSchema", 377224, SeverityOff},
    {"strictBooleanExpressions", 377029, SeverityOff},
    {"strictEffectProvide", 377032, SeverityOff},
    {"suspendFailToFailSync", 377163, SeveritySuggestion},
    {"syncToSucceed", 377103, SeveritySuggestion},
    {"timeoutCatchTagToTimeoutOrElse", 377127, SeveritySuggestion},
    {"tryCatchInEffectGen", 377012, SeveritySuggestion},
    {"typeUnionToSchemaUnion", 377159, SeverityOff},
    {"unknownInEffectCatch", 377021, SeverityWarning},
    {"unknownRuleName", 377134, SeverityOff},
    {"unnecessaryArrowBlock", 377084, SeverityOff},
    {"unnecessaryEffectGen", 377017, SeveritySuggestion},
    {"unnecessaryFailYieldableError", 377019, SeveritySuggestion},
    {"unnecessaryPipe", 377013, SeveritySuggestion},
    {"unnecessaryPipeChain", 377015, SeveritySuggestion},
    {"unnecessaryTypeofType", 377090, SeveritySuggestion},
    {"unsafeEffectTypeAssertion", 377075, SeverityOff},
    {"unstableApiUsage", 377136, SeverityWarning},
    {"yieldInCallArgument", 377171, SeverityOff},
    {"unusedDirective", 377000, SeverityWarning},
};

static bool is_known_rule(Str name) {
    for (auto& r : known_rules)
        if (name == Str(r.name, int(strlen(r.name)))) return true;
    return false;
}
static Severity default_severity_of(Str name) {
    for (auto& r : known_rules)
        if (name == Str(r.name, int(strlen(r.name)))) return r.default_severity;
    return SeverityWarning;
}

struct Hit {
    i32 code{};
    Str message;
    int start{};
    int end{};
};
struct RelationError {
    Checker::Type* source{};
    Checker::Type* target{};
    Ast::Node* error_node{};
};
struct RuleContext {
    Checker::Checker* c{};
    Ast::SourceFile* sf{};
    Slice<Hit>* hits{};
    HashMap<Ast::Node*, bool>* matched{};
    Options* opts{};
    Slice<RelationError> relation_errors{};
    void add(int start, int end, Str msg, i32 code = 0) {
        for (auto& prev : *hits) {
            if (prev.code == code && prev.start == start && prev.end == end && prev.message == msg) return;
        }
        Hit h;
        h.code = code;
        h.message = msg;
        h.start = start;
        h.end = end;
        hits->push(h);
    }
};

static Ast::Node* skip_parens(Ast::Node* n) {
    return n ? Ast::skip_parentheses(n) : nullptr;
}
// Package and module identity of a source file never changes during a run, but
// the checks are string scans on long paths that rules reach millions of times.
struct EffectFileClass {
    u8 state{}; // 0 unknown, 1 ready
    bool effect_pkg{};
    bool any_effect_pkg{};
    Str module{};
};
static thread_local HashMap<Ast::SourceFile*, EffectFileClass> g_file_class;
static thread_local bool g_file_class_ready;
static thread_local u64 g_file_class_generation;
static EffectFileClass& effect_file_class(Ast::SourceFile* f) {
    u64 generation = g_shared_generation.load(std::memory_order_relaxed);
    if (!g_file_class_ready || g_file_class_generation != generation) {
        g_file_class.release();
        g_file_class = make_map<Ast::SourceFile*, EffectFileClass>(128);
        g_file_class_ready = true;
        g_file_class_generation = generation;
    }
    EffectFileClass& entry = g_file_class.ref(f);
    if (entry.state) return entry;
    entry.state = 1;
    Str n = f->file_name();
    entry.effect_pkg = Strings::contains(n, "/node_modules/effect/");
    entry.any_effect_pkg = entry.effect_pkg || Strings::contains(n, "/node_modules/@effect/");
    static const char* exts[] = {".d.ts", ".d.mts", ".d.cts", ".ts", ".mts", ".cts"};
    for (auto ext : exts) {
        Str e = Str(ext, int(strlen(ext)));
        if (!Strings::has_suffix(n, e)) continue;
        Str rest{n.p, n.n - e.n};
        int slash = -1;
        for (int i = rest.n - 1; i >= 0; --i)
            if (rest[i] == '/') {
                slash = i;
                break;
            }
        entry.module = Str{rest.p + slash + 1, rest.n - slash - 1};
        break;
    }
    return entry;
}
static bool is_effect_package_file(Ast::SourceFile* f) {
    if (!f) return false;
    return effect_file_class(f).any_effect_pkg;
}
static Ast::Symbol* alias_target_of(Checker::Checker* c, Ast::Symbol* sym) {
    if (sym && (sym->flags() & Ast::SymbolFlagsAlias)) {
        auto target = c->resolve_alias(sym);
        if (target) return target;
    }
    return sym;
}
static Ast::Symbol* const_alias_target(Checker::Checker* c, Ast::Symbol* sym);
static Ast::Symbol* reference_symbol_at_node(Checker::Checker* c, Ast::Node* node);
static bool is_effect_package_export(Checker::Checker* c, Ast::Node* node, const char* name);
static bool is_effect_pipe_namespace_export(Checker::Checker* c, Ast::Node* node);
static bool is_effect_module_file(Ast::SourceFile* f, Str module);
static bool symbol_in_effect_package(Checker::Checker* c, Ast::Symbol* sym) {
    if (!sym) return false;
    sym = const_alias_target(c, alias_target_of(c, sym));
    for (auto d : sym->declarations()) {
        auto f = Ast::get_source_file_of_node(d);
        if (is_effect_package_file(f)) return true;
    }
    return false;
}
static bool is_effect_api(Checker::Checker* c, Ast::Node* node, Str api) {
    if (!node) return false;
    if (Ast::is_identifier(node)) {
        auto sym = c->get_symbol_at_location(node);
        sym = const_alias_target(c, alias_target_of(c, sym));
        if (!sym || sym->name() != api) return false;
        return symbol_in_effect_package(c, sym);
    }
    if (Ast::is_property_access_expression(node)) {
        auto pa = node->as_property_access_expression();
        if (!pa->name() || pa->name()->text() != api) return false;
        auto sym = c->get_symbol_at_location(node);
        return symbol_in_effect_package(c, sym);
    }
    return false;
}

struct EffectParts {
    Checker::Type* a{};
    Checker::Type* e{};
    Checker::Type* r{};
};
static Checker::Type* extract_covariant(Checker::Checker* c, Checker::Type* t, Str prop) {
    if (!t) return nullptr;
    auto pt = c->get_type_of_property_of_type(t, prop);
    if (!pt) return nullptr;
    auto sigs = c->get_signatures_of_type(pt, Checker::SignatureKindCall);
    if (len(sigs) != 1) return nullptr;
    if (len(sigs[0]->type_parameters()) != 0) return nullptr;
    return c->get_return_type_of_signature(sigs[0]);
}
static bool parse_variance_struct(Checker::Checker* c, Checker::Type* t, EffectParts& out) {
    if (!t) return false;
    auto a = extract_covariant(c, t, "_A");
    if (!a) return false;
    auto e = extract_covariant(c, t, "_E");
    if (!e) return false;
    auto r = extract_covariant(c, t, "_R");
    if (!r) return false;
    out = EffectParts{a, e, r};
    return true;
}
static bool effect_type_uncached(Checker::Checker* c, Checker::Type* t, EffectParts& out) {
    if (!t) return false;
    if (auto vs = c->get_type_of_property_of_type(t, "~effect/Effect"))
        if (parse_variance_struct(c, vs, out)) return true;
    // Some Effect types (for example Stream's variance view) expose the
    // structure through a regular property rather than the marker.
    auto props = c->get_properties_of_type(t);
    for (auto p : props) {
        if (!(p->flags() & Ast::SymbolFlagsProperty)) continue;
        if (p->flags() & Ast::SymbolFlagsOptional) continue;
        auto pt = c->get_type_of_symbol(p);
        if (parse_variance_struct(c, pt, out)) return true;
    }
    return false;
}
struct EffectProbe {
    u8 state{}; // 0 unknown, 1 no, 2 yes
    EffectParts parts{};
};
static thread_local HashMap<Checker::Type*, EffectProbe> g_effect_probe;
static thread_local bool g_effect_probe_ready;
static thread_local u64 g_effect_probe_generation;
static bool effect_type(Checker::Checker* c, Checker::Type* t, EffectParts& out) {
    if (!t) return false;
    u64 generation = g_shared_generation.load(std::memory_order_relaxed);
    if (!g_effect_probe_ready || g_effect_probe_generation != generation) {
        g_effect_probe.release();
        g_effect_probe = make_map<Checker::Type*, EffectProbe>(128);
        g_effect_probe_ready = true;
        g_effect_probe_generation = generation;
    }
    EffectProbe& probe = g_effect_probe.ref(t);
    if (!probe.state) probe.state = effect_type_uncached(c, t, probe.parts) ? 2 : 1;
    if (probe.state != 2) return false;
    out = probe.parts;
    return true;
}
static bool strict_effect_type(Checker::Checker* c, Checker::Type* t, EffectParts& out) {
    if (!t) return false;
    auto sym = t->symbol();
    if (!sym || sym->name() != "Effect") return false;
    return effect_type(c, t, out);
}
static bool is_effect_v4(Checker::Checker* c);
static bool pen_eval_number(Checker::Checker* c, Ast::Node* node, double& out, int depth = 0);
static bool has_explicit_promise_success_type_args(Checker::Checker* c, Ast::Node* node);
static bool match_context_service_class(Checker::Checker* c, Ast::Node* cls, Ast::Node*& self_out, Ast::Node*& name_out, Ast::Node*& key_out);
static bool is_effect_module_api(Checker::Checker* c, Ast::Node* node, const char* module, const char* api);
static bool node_references_symbol(Checker::Checker* c, Ast::Node* node, Ast::Symbol* sym);
static bool can_yield_effect_context(Checker::Checker* c, Ast::Node* node);
static Ast::Symbol* shorthand_value_symbol(Checker::Checker* c, Ast::Node* shorthand);
static bool fmif_is_identity_callback(Checker::Checker* c, Ast::Node* callback);
static Ast::Node* object_literal_property_initializer(Ast::Node* node, const char* name);
// The reference rule engine refuses to type a node that cannot possibly be an
// Effect or Layer library type, so no checker work runs for it. An array,
// function, literal, operator expression or plain object literal produces a
// type that carries neither the `~effect/Effect` nor the `~effect/Layer`
// variance marker, and object literals are only exempted when a computed or
// `~effect/` named property could inject one.
static bool node_cannot_be_effect_library_type(Ast::Node* node) {
    if (!node) return true;
    switch (node->kind) {
        case Ast::KindArrayLiteralExpression:
        case Ast::KindArrowFunction:
        case Ast::KindFunctionExpression:
        case Ast::KindNumericLiteral:
        case Ast::KindBigIntLiteral:
        case Ast::KindTemplateExpression:
        case Ast::KindNoSubstitutionTemplateLiteral:
        case Ast::KindTrueKeyword:
        case Ast::KindFalseKeyword:
        case Ast::KindNullKeyword:
        case Ast::KindRegularExpressionLiteral:
        case Ast::KindPrefixUnaryExpression:
        case Ast::KindVoidExpression:
        case Ast::KindTypeOfExpression: return true;
        case Ast::KindStringLiteral: return !node->parent || node->parent->name() != node;
        case Ast::KindObjectLiteralExpression: {
            auto obj = node->as_object_literal_expression();
            if (!obj->properties) return true;
            for (auto property : obj->properties->nodes) {
                if (!property) return false;
                auto name = property->name();
                if (!name) return false;
                if (name->kind == Ast::KindComputedPropertyName) return false;
                if (name->kind == Ast::KindStringLiteral) {
                    Str n = name->text();
                    if (n.n >= 8 && memcmp(n.p, "~effect/", 8) == 0) return false;
                }
            }
            return true;
        }
        default: return false;
    }
}
// A call expression's type is the return type of its resolved signature, which
// the main check already cached. Asking for the flow type of the call node
// instead re-runs contextual inference for its whole subtree, which costs far
// more than the answer is worth.
static Checker::Type* expression_type_for_effect_rule(Checker::Checker* c, Ast::Node* node) {
    if (!c || !node) return nullptr;
    if (node->kind == Ast::KindCallExpression) {
        auto sig = c->get_resolved_signature(node, nullptr, Checker::CheckModeNormal);
        if (sig) return c->get_return_type_of_signature(sig);
    }
    return c->get_type_of_expression(node);
}
static Checker::Type* type_at_node(Checker::Checker* c, Ast::Node* node) {
    if (!c || !node) return nullptr;
    if (Ast::is_type_node(node)) return c->get_type_from_type_node(node);
    if (Ast::is_identifier(node) && Ast::is_declaration_name_or_import_property_name(node)) {
        auto sym = c->get_symbol_at_location(node);
        return sym ? c->get_type_of_symbol(sym) : nullptr;
    }
    return c->get_type_of_node(node);
}
struct LayerParts {
    Checker::Type* r_out{};
    Checker::Type* e{};
    Checker::Type* r_in{};
};
static Checker::Type* extract_contravariant(Checker::Checker* c, Checker::Type* t, Str prop) {
    if (!t) return nullptr;
    auto pt = c->get_type_of_property_of_type(t, prop);
    if (!pt) return nullptr;
    auto sigs = c->get_signatures_of_type(pt, Checker::SignatureKindCall);
    if (len(sigs) != 1 || len(sigs[0]->type_parameters()) != 0) return nullptr;
    auto params = sigs[0]->parameters;
    if (!len(params)) return nullptr;
    return c->get_type_of_symbol(params[0]);
}
static bool parse_layer_variance_struct(Checker::Checker* c, Checker::Type* t, LayerParts& out) {
    if (!t) return false;
    auto r_out = extract_contravariant(c, t, "_ROut");
    auto e = extract_covariant(c, t, "_E");
    auto r_in = extract_covariant(c, t, "_RIn");
    if (!r_out || !e || !r_in) return false;
    out = LayerParts{r_out, e, r_in};
    return true;
}
static bool layer_type_uncached(Checker::Checker* c, Checker::Type* t, LayerParts& out) {
    if (!t) return false;
    auto vs = c->get_type_of_property_of_type(t, "~effect/Layer");
    return vs && parse_layer_variance_struct(c, vs, out);
}
struct LayerProbe {
    u8 state{}; // 0 unknown, 1 no, 2 yes
    LayerParts parts{};
};
static thread_local HashMap<Checker::Type*, LayerProbe> g_layer_probe;
static thread_local bool g_layer_probe_ready;
static thread_local u64 g_layer_probe_generation;
static bool layer_type(Checker::Checker* c, Checker::Type* t, LayerParts& out) {
    if (!t) return false;
    u64 generation = g_shared_generation.load(std::memory_order_relaxed);
    if (!g_layer_probe_ready || g_layer_probe_generation != generation) {
        g_layer_probe.release();
        g_layer_probe = make_map<Checker::Type*, LayerProbe>(128);
        g_layer_probe_ready = true;
        g_layer_probe_generation = generation;
    }
    LayerProbe& probe = g_layer_probe.ref(t);
    if (!probe.state) probe.state = layer_type_uncached(c, t, probe.parts) ? 2 : 1;
    if (probe.state != 2) return false;
    out = probe.parts;
    return true;
}
static bool is_pipeable_type(Checker::Checker* c, Checker::Type* t) {
    if (!t) return false;
    auto pt = c->get_type_of_property_of_type(t, "pipe");
    return pt && len(c->get_signatures_of_type(pt, Checker::SignatureKindCall)) > 0;
}
struct ServiceParts {
    Checker::Type* identifier{};
    Checker::Type* shape{};
};
static bool service_type(Checker::Checker* c, Checker::Type* t, ServiceParts& out) {
    if (!t || !is_pipeable_type(c, t)) return false;
    if (!c->get_type_of_property_of_type(t, "~effect/Context/Service")) return false;
    auto id = c->get_type_of_property_of_type(t, "Identifier");
    auto sh = c->get_type_of_property_of_type(t, "Service");
    if (!id || !sh) return false;
    out = ServiceParts{id, sh};
    return true;
}
static bool context_tag(Checker::Checker* c, Checker::Type* t, ServiceParts& out) {
    if (!t || !is_pipeable_type(c, t)) return false;
    auto props = c->get_properties_of_type(t);
    for (auto p : props) {
        if (!(p->flags() & Ast::SymbolFlagsProperty) || (p->flags() & Ast::SymbolFlagsOptional)) continue;
        if (!p->value_declaration()) continue;
        auto pt = c->get_type_of_symbol(p);
        if (!pt) continue;
        auto id = extract_covariant(c, pt, "_Identifier");
        auto sh = extract_covariant(c, pt, "_Service");
        if (id && sh) {
            out = ServiceParts{id, sh};
            return true;
        }
    }
    return false;
}
static Slice<Checker::Type*> union_members(Checker::Type* t) {
    Slice<Checker::Type*> out{};
    if (!t) return out;
    if (t->flags() & Checker::TypeFlagsUnion) return t->types();
    out.push(t);
    return out;
}
static Str join_types(Checker::Checker* c, Slice<Checker::Type*> types, Str sep) {
    Strings::Builder out;
    for (int i = 0; i < len(types); ++i) {
        if (i) out.write_string(sep);
        out.write_string(c->type_to_string(types[i]));
    }
    return copy_str(out.view());
}
static bool contains_unresolved_type_variable(Checker::Checker* c, Checker::Type* t,
                                              Collections::Set<Checker::Type*>& seen) {
    if (!t || seen.has(t)) return false;
    seen.add(t);
    if (t->flags() & Checker::TypeFlagsTypeVariable) return true;
    if (t->flags() & Checker::TypeFlagsUnionOrIntersection)
        for (auto part : t->types())
            if (contains_unresolved_type_variable(c, part, seen)) return true;
    if (t->object_flags() & Checker::ObjectFlagsReference)
        for (auto arg : c->get_type_arguments(t))
            if (contains_unresolved_type_variable(c, arg, seen)) return true;
    for (auto prop : c->get_properties_of_type(t))
        if (contains_unresolved_type_variable(c, c->get_type_of_symbol(prop), seen)) return true;
    for (auto info : c->get_index_infos_of_type(t))
        if (contains_unresolved_type_variable(c, info->value_type, seen)) return true;
    return false;
}
static bool is_reference_to_global_promise(Checker::Checker* c, Checker::Type* t) {
    auto global = c->get_global_promise_type_checked();
    if (!global || global == c->empty_generic_type) return false;
    return c->is_reference_to_type(t, global) || t == global;
}
static bool type_contains_promise(Checker::Checker* c, Checker::Type* t) {
    if (!t) return false;
    if (t->flags() & Checker::TypeFlagsUnion) {
        for (auto m : t->types())
            if (is_reference_to_global_promise(c, m)) return true;
        return false;
    }
    return is_reference_to_global_promise(c, t);
}
static bool has_property_named(Checker::Checker* c, Checker::Type* t, Str name) {
    return t && c->get_property_of_type(t, name) != nullptr;
}

static int error_start(Ast::SourceFile* sf, Ast::Node* node) {
    return Scanner::skip_trivia(sf->text(), node->pos());
}
static int error_end(Ast::SourceFile* sf, Ast::Node* node) {
    int e = node->end();
    Str text = sf->text();
    while (e > 0) {
        char ch = text[e - 1];
        if (ch == ' ' || ch == '\t' || ch == '\r' || ch == '\n') --e;
        else break;
    }
    return e;
}

static void walk(Ast::Node* node, Func<void(Ast::Node*)> visit) {
    if (!node) return;
    visit(node);
    node->for_each_child([&](Ast::Node* child) -> bool {
        walk(child, visit);
        return false;
    });
}

static bool is_assignment_expr_like(Ast::Node* e) {
    if (!Ast::is_binary_expression(e)) return false;
    auto k = e->as_binary_expression()->operator_token->kind;
    return k == Ast::KindEqualsToken || k == Ast::KindQuestionQuestionEqualsToken ||
           k == Ast::KindAmpersandAmpersandEqualsToken || k == Ast::KindBarBarEqualsToken;
}
static bool is_stream_type(Checker::Checker* c, Checker::Type* t) {
    if (!t) return false;
    auto sym = t->symbol();
    if (!sym || sym->name() != "Stream") return false;
    EffectParts parts;
    return effect_type(c, t, parts);
}

// floatingEffect: 377001 / 377058
static void rule_floatingEffect(RuleContext& ctx) {
    auto c = ctx.c;
    walk(ctx.sf, [&](Ast::Node* node) {
        if (!Ast::is_expression_statement(node)) return;
        auto expr = node->as_expression_statement()->expression;
        if (!expr || is_assignment_expr_like(expr)) return;
        auto t = c->get_type_of_expression(expr);
        if (!t) return;
        bool has_id = false;
        EffectParts parts;
        if (has_property_named(c, t, "~effect/Effect")) has_id = true;
        else if (effect_type(c, t, parts)) has_id = true;
        if (!has_id && !is_stream_type(c, t)) return;
        if (has_id) {
            if (!effect_type(c, t, parts)) return;
            if (has_property_named(c, t, "await") && has_property_named(c, t, "poll")) return;
            if (has_property_named(c, t, "_tag") || has_property_named(c, t, "get")) return;
        }
        EffectParts strict;
        bool is_strict = strict_effect_type(c, t, strict);
        int s = error_start(ctx.sf, expr), e = error_end(ctx.sf, expr);
        if (expr->kind == Ast::KindSatisfiesExpression) {
            auto se = expr->as_satisfies_expression();
            int from = se->expression ? se->expression->end() : s;
            int to = se->type ? se->type->pos() : e;
            Str text = ctx.sf->text();
            if (to > text.n) to = text.n;
            for (int i = from; i + 9 <= to; ++i) {
                if (memcmp(text.p + i, "satisfies", 9) == 0) { s = i; break; }
            }
        }
        if (is_strict)
            ctx.add(s, e, "This Effect value is neither yielded nor used in an assignment. effect(floatingEffect)", 377001);
        else {
            Str name = c->type_to_string(t);
            Str msg = Str("This Effect-able `") + name +
                      "` value is neither yielded nor assigned to a variable. effect(floatingEffect)";
            ctx.add(s, e, msg, 377058);
        }
    });
}

// promiseInEffectSuccess: 377108
static bool explicit_promise_effect_type(Checker::Checker* c, Ast::Node* type_node) {
    if (!type_node) return false;
    auto t = c->get_type_from_type_node(type_node);
    EffectParts parts;
    if (!strict_effect_type(c, t, parts)) return false;
    return type_contains_promise(c, parts.a);
}
static bool explicit_promise_effect_return(Checker::Checker* c, Ast::Node* fn) {
    if (fn->type() && explicit_promise_effect_type(c, fn->type())) return true;
    auto parent = fn->parent;
    while (parent && Ast::is_parenthesized_expression(parent)) parent = parent->parent;
    if (!parent || !parent->type()) return false;
    auto t = c->get_type_from_type_node(parent->type());
    if (!t) return false;
    Slice<Checker::Type*> members = (t->flags() & Checker::TypeFlagsUnion) ? t->types() : slice_of<Checker::Type*>(t);
    for (auto m : members) {
        auto sigs = c->get_signatures_of_type(m, Checker::SignatureKindCall);
        for (auto sig : sigs) {
            auto rt = c->get_return_type_of_signature(sig);
            EffectParts parts;
            if (strict_effect_type(c, rt, parts) && type_contains_promise(c, parts.a)) return true;
        }
    }
    return false;
}
static bool explicit_promise_context(Checker::Checker* c, Ast::Node* node) {
    Ast::Node* cur = node;
    while (cur) {
        switch (cur->kind) {
            case Ast::KindVariableDeclaration:
            case Ast::KindPropertyDeclaration:
            case Ast::KindParameter:
                return explicit_promise_effect_type(c, cur->type());
            case Ast::KindAsExpression:
            case Ast::KindSatisfiesExpression:
                if (explicit_promise_effect_type(c, cur->type())) return true;
                break;
            case Ast::KindArrowFunction: {
                auto body = cur->body();
                if (body && body->kind != Ast::KindBlock) return explicit_promise_effect_return(c, cur);
                return false;
            }
            case Ast::KindFunctionExpression:
            case Ast::KindFunctionDeclaration:
            case Ast::KindMethodDeclaration: return false;
            case Ast::KindReturnStatement: {
                auto fn = Ast::find_ancestor(cur, [](Ast::Node* n) { return Ast::is_function_like(n); });
                return fn && explicit_promise_effect_return(c, fn);
            }
            default: break;
        }
        cur = cur->parent;
    }
    return false;
}
static bool has_type_ancestor(Ast::Node* node) {
    for (auto p = node->parent; p; p = p->parent)
        if (p->kind >= Ast::KindFirstTypeNode && p->kind <= Ast::KindLastTypeNode) return true;
    return false;
}
static bool type_equivalent_skip(Ast::Node* node) {
    auto parent = node->parent;
    if (!parent) return false;
    switch (node->kind) {
        case Ast::KindIdentifier:
            if (!parent->name() || parent->name() != node) return false;
            if (parent->kind == Ast::KindPropertyAccessExpression)
                return !Ast::is_part_of_type_node(parent);
            return parent->kind == Ast::KindVariableDeclaration || parent->kind == Ast::KindParameter ||
                   parent->kind == Ast::KindPropertyDeclaration || parent->kind == Ast::KindPropertyAssignment ||
                   parent->kind == Ast::KindShorthandPropertyAssignment;
        case Ast::KindParenthesizedExpression:
        case Ast::KindSatisfiesExpression: return true;
        default: return false;
    }
}

static Slice<Ast::Node*> collect_nodes(Ast::SourceFile* sf);
static void rule_promiseInEffectSuccess(RuleContext& ctx) {
    auto c = ctx.c;
    Slice<Ast::Node*> nodes = collect_nodes(ctx.sf);
    // Post-order: children before parents. The collected order is pre-order; process reversed.
    for (int i = len(nodes) - 1; i >= 0; --i) {
        auto node = nodes[i];
        bool m = false;
        if (auto [v, ok] = ctx.matched->find(node); ok) m = v;
        if (m) {
            if (!Ast::is_function_like(node) && node->parent) ctx.matched->set(node->parent, true);
            continue;
        }
        if (!Ast::is_expression(node) || Ast::is_part_of_type_node(node) || has_type_ancestor(node) ||
            Ast::is_declaration_name_or_import_property_name(node))
            continue;
        if (type_equivalent_skip(node)) continue;
        if (node_cannot_be_effect_library_type(node)) continue;
        Checker::Type* t = expression_type_for_effect_rule(c, node);
        EffectParts effect;
        if (!strict_effect_type(c, t, effect)) continue;
        if (!type_contains_promise(c, effect.a)) continue;
        if (explicit_promise_context(c, node)) continue;
        if (has_explicit_promise_success_type_args(c, node)) continue;
        if (node->kind == Ast::KindCallExpression &&
            is_effect_api(c, node->as_call_expression()->expression, "sync"))
            continue;
        ctx.add(error_start(ctx.sf, node), error_end(ctx.sf, node),
                "The Effect success channel contains a Promise that is not awaited. Use Effect.promise or "
                "Effect.tryPromise to represent async work. effect(promiseInEffectSuccess)", 377108);
        if (node->parent) ctx.matched->set(node->parent, true);
    }
}


struct CallSite {
    Ast::Node* node{};
    Ast::CallExpression* call{};
    bool in_effect{};
};

static Slice<Ast::Node*> collect_nodes(Ast::SourceFile* sf) {
    if (!sf) return {};
    u64 generation = g_shared_generation.load(std::memory_order_relaxed);
    if (g_nodes_generation == generation && g_nodes_file == sf) return g_nodes_for_file;
    // The list is only live while this file's rules run, so the buffer is
    // rewound and reused instead of allocating a fresh array for every file.
    Slice<Ast::Node*> nodes = g_nodes_for_file;
    if (g_nodes_generation != generation) nodes = {};
    nodes.n = 0;
    walk(sf, [&](Ast::Node* n) { nodes.push(n); });
    g_nodes_for_file = nodes;
    g_nodes_file = sf;
    g_nodes_generation = generation;
    return nodes;
}
static bool function_is_effect_callback(Ast::Node* fn) {
    // `Effect.gen(function*(){...})`, `Effect.fn(...)(function*(){...})` and
    // similar Effect combinators hand an immediate callback to an Effect API.
    auto parent = fn->parent;
    while (parent && Ast::is_parenthesized_expression(parent)) parent = parent->parent;
    if (!parent || !Ast::is_call_expression(parent)) return false;
    auto call = parent->as_call_expression();
    auto callee = call->expression;
    if (!callee) return false;
    if (Ast::is_call_expression(callee)) callee = callee->as_call_expression()->expression;
    if (!Ast::is_property_access_expression(callee)) return false;
    auto pa = callee->as_property_access_expression();
    if (!pa->name()) return false;
    Str n = pa->name()->text();
    if (n == "gen" || n == "fn" || n == "fnUntraced" || n == "fnUntracedEager" || n == "sync" ||
        n == "suspend" || n == "promise" ||
        n == "callback" || n == "try" || n == "tryPromise") {
        // A callback argument (not the receiver of a property method). Effect.gen and
        // Effect.fn also accept an options object before the callback.
        auto args = ((Ast::Node*)call)->arguments();
        bool direct = len(args) > 0 && skip_parens(args[0]) == fn;
        bool with_options = len(args) > 1 && skip_parens(args[1]) == fn && args[0] &&
                            args[0]->kind != Ast::KindArrowFunction &&
                            args[0]->kind != Ast::KindFunctionExpression;
        if (!direct && !with_options) return false;
        if (n == "fn" || n == "fnUntraced" || n == "fnUntracedEager") {
            // Only a generator passed to Effect.fn runs in an Effect context.
            return (fn->kind == Ast::KindFunctionExpression && fn->as_function_expression()->asterisk_token) ||
                   (fn->kind == Ast::KindFunctionDeclaration && fn->as_function_declaration()->asterisk_token);
        }
        return true;
    }
    return false;
}
static bool function_is_effect_try_object_thunk(Ast::Node* fn) {
    auto prop = fn->parent;
    while (prop && Ast::is_parenthesized_expression(prop)) prop = prop->parent;
    if (!prop || prop->kind != Ast::KindPropertyAssignment) return false;
    auto pa = prop->as_property_assignment();
    if (!pa->name() || pa->name()->kind != Ast::KindIdentifier || pa->name()->text() != "try") return false;
    auto obj = prop->parent;
    if (!obj || obj->kind != Ast::KindObjectLiteralExpression) return false;
    auto outer = obj->parent;
    while (outer && Ast::is_parenthesized_expression(outer)) outer = outer->parent;
    if (!outer || outer->kind != Ast::KindCallExpression) return false;
    auto call = outer->as_call_expression();
    if (!call->expression || !Ast::is_property_access_expression(call->expression)) return false;
    auto cname = call->expression->as_property_access_expression()->name();
    if (!cname || (cname->text() != "try" && cname->text() != "tryPromise")) return false;
    if (!call->arguments || len(call->arguments->nodes) == 0) return false;
    return skip_parens(call->arguments->nodes[0]) == obj;
}
static bool in_effect_context(Ast::Node* node) {
    // Function-like boundaries reset the Effect context; a nested ordinary
    // callback does not inherit the surrounding generator's context.
    for (auto cur = node; cur; cur = cur->parent) {
        if (Ast::is_function_like(cur)) {
            if (function_is_effect_callback(cur)) return true;
            return function_is_effect_try_object_thunk(cur);
        }
    }
    return false;
}
static Ast::Symbol* global_symbol(Checker::Checker* c, Str name) {
    return c->resolve_name(nullptr, name, Ast::SymbolFlagsValue, nullptr, false, false);
}
static bool same_symbol(Checker::Checker* c, Ast::Symbol* a, Ast::Symbol* b) {
    if (!a || !b) return false;
    if (a == b) return true;
    return c->get_symbol_if_same_reference(a, b) != nullptr;
}
static bool is_reference_to_global(Checker::Checker* c, Ast::Node* node, Str name) {
    if (!node) return false;
    auto g = global_symbol(c, name);
    if (!g) return false;
    auto sym = c->get_symbol_at_location(node);
    if (!sym) return false;
    sym = const_alias_target(c, alias_target_of(c, sym));
    return same_symbol(c, g, sym);
}
static bool is_global_member(Checker::Checker* c, Ast::Node* expr, Str global_name, Str member) {
    if (!expr) return false;
    if (expr->kind == Ast::KindElementAccessExpression) {
        auto ea = expr->as_element_access_expression();
        auto arg = skip_parens(ea->argument_expression);
        if (!arg || arg->kind != Ast::KindStringLiteral || arg->text() != member) return false;
        auto g = global_symbol(c, global_name);
        auto recv = const_alias_target(c, c->get_symbol_at_location(ea->expression));
        return g && recv && same_symbol(c, g, recv);
    }
    if (!Ast::is_property_access_expression(expr)) return false;
    auto pa = expr->as_property_access_expression();
    if (!pa->name() || pa->name()->text() != member) return false;
    auto g = global_symbol(c, global_name);
    if (!g) return false;
    auto recv_sym = const_alias_target(c, c->get_symbol_at_location(pa->expression));
    if (!recv_sym || !same_symbol(c, g, recv_sym)) return false;
    auto gt = c->get_type_of_symbol(g);
    if (!gt) return false;
    auto prop = c->get_property_of_type(gt, member);
    if (!prop) return false;
    auto actual = c->get_symbol_at_location(expr);
    if (!actual) return false;
    return same_symbol(c, prop, actual);
}
static bool is_global_member_identifier_alias(Checker::Checker* c, Ast::Node* expr, Str global_name, Str member) {
    if (!expr || expr->kind != Ast::KindIdentifier) return false;
    auto g = global_symbol(c, global_name);
    if (!g) return false;
    auto gt = c->get_type_of_symbol(g);
    if (!gt) return false;
    auto prop = c->get_property_of_type(gt, member);
    if (!prop) return false;
    auto actual = c->get_symbol_at_location(expr);
    if (!actual) return false;
    auto target = const_alias_target(c, alias_target_of(c, actual));
    return same_symbol(c, prop, target);
}
static Str sstr(const char* p) { return Str(p, int(strlen(p))); }
static Str cat3(Str a, Str b, Str c) {
    Strings::Builder out;
    out.write_string(a);
    out.write_string(b);
    out.write_string(c);
    return copy_str(out.view());
}
static Str cat2(Str a, Str b) {
    Strings::Builder out;
    out.write_string(a);
    out.write_string(b);
    return copy_str(out.view());
}

static void add_hit(RuleContext& ctx, Ast::Node* node, Str message, i32 code) {
    ctx.add(error_start(ctx.sf, node), error_end(ctx.sf, node), message, code);
}
static void add_hit_at(RuleContext& ctx, Ast::Node* node, Str message, i32 code) {
    ctx.add(error_start(ctx.sf, node), error_end(ctx.sf, node), message, code);
}

static void rule_asyncFunction(RuleContext& ctx) {
    for (auto node : collect_nodes(ctx.sf)) {
        switch (node->kind) {
            case Ast::KindFunctionDeclaration:
            case Ast::KindFunctionExpression:
            case Ast::KindArrowFunction:
            case Ast::KindMethodDeclaration:
                if (node->modifier_flags() & Ast::ModifierFlagsAsync) {
                    Ast::Node* loc = node->name();
                    if (!loc) loc = node;
                    add_hit(ctx, loc,
                            "This code declares an async function, consider representing this async control flow with "
                            "Effect values and `Effect.gen`. effect(asyncFunction)",
                            377081);
                }
                break;
            default: break;
        }
    }
}

static void rule_newPromise(RuleContext& ctx) {
    auto g = global_symbol(ctx.c, "Promise");
    if (!g) return;
    for (auto node : collect_nodes(ctx.sf)) {
        if (node->kind != Ast::KindNewExpression) continue;
        auto e = node->as_new_expression()->expression;
        auto sym = e ? ctx.c->get_symbol_at_location(e) : nullptr;
        sym = const_alias_target(ctx.c, alias_target_of(ctx.c, sym));
        if (same_symbol(ctx.c, g, sym))
            add_hit(ctx, node,
                    "This code constructs `new Promise(...)`, prefer Effect APIs such as `Effect.async`, "
                    "`Effect.promise`, or `Effect.tryPromise` instead of manual Promise construction. effect(newPromise)",
                    377080);
    }
}

static void rule_abortControllerInEffect(RuleContext& ctx) {
    auto g = global_symbol(ctx.c, "AbortController");
    if (!g) return;
    for (auto node : collect_nodes(ctx.sf)) {
        if (node->kind != Ast::KindNewExpression) continue;
        if (!can_yield_effect_context(ctx.c, node)) continue;
        auto e = node->as_new_expression()->expression;
        auto sym = e ? ctx.c->get_symbol_at_location(e) : nullptr;
        sym = const_alias_target(ctx.c, alias_target_of(ctx.c, sym));
        if (same_symbol(ctx.c, g, sym))
            add_hit(ctx, node,
                    "`AbortController` is manually constructed inside Effect code. Use `Effect.abortSignal` for "
                    "Effect-managed cancellation. effect(abortControllerInEffect)",
                    377111);
    }
}

static void run_global_console(RuleContext& ctx, bool in_effect) {
    static const char* methods[] = {"log", "warn", "error", "info", "debug", "trace"};
    static const char* alts[] = {"Effect.log or Logger", "Effect.logWarning or Logger", "Effect.logError or Logger",
                                 "Effect.logInfo or Logger", "Effect.logDebug or Logger", "Effect.logTrace or Logger"};
    for (auto node : collect_nodes(ctx.sf)) {
        if (node->kind != Ast::KindCallExpression) continue;
        if (in_effect_context(node) != in_effect) continue;
        auto call = node->as_call_expression();
        for (int i = 0; i < 6; ++i) {
            if (!is_global_member(ctx.c, call->expression, "console", sstr(methods[i])) &&
                !is_global_member_identifier_alias(ctx.c, call->expression, "console", sstr(methods[i])))
                continue;
            Str m;
            if (in_effect)
                m = "This Effect code uses `console." + sstr(methods[i]) +
                    "`, logging in Effect code is represented through `" + sstr(alts[i]) +
                    "`. effect(globalConsoleInEffect)";
            else
                m = "This code uses `console." + sstr(methods[i]) + "`, the corresponding Effect logging API is `" +
                    sstr(alts[i]) + "`. effect(globalConsole)";
            add_hit(ctx, node, m, in_effect ? 377065 : 377064);
            break;
        }
    }
}
static void rule_globalConsole(RuleContext& ctx) { run_global_console(ctx, false); }
static void rule_globalConsoleInEffect(RuleContext& ctx) { run_global_console(ctx, true); }

static void run_global_timers(RuleContext& ctx, bool in_effect) {
    static const char* names[] = {"setTimeout", "setInterval"};
    static const char* alts[] = {"Effect.sleep or Schedule", "Schedule or Effect.repeat"};
    for (auto node : collect_nodes(ctx.sf)) {
        if (node->kind != Ast::KindCallExpression) continue;
        if (in_effect_context(node) != in_effect) continue;
        auto call = node->as_call_expression();
        for (int i = 0; i < 2; ++i) {
            if (!is_reference_to_global(ctx.c, call->expression, sstr(names[i]))) continue;
            Str m = in_effect
                        ? "This Effect code uses `" + sstr(names[i]) +
                              "`, the corresponding timer API in this context is `" + sstr(alts[i]) +
                              "` from Effect. effect(globalTimersInEffect)"
                        : "This code uses `" + sstr(names[i]) + "`, the corresponding Effect timer API is `" +
                              sstr(alts[i]) + "` from Effect. effect(globalTimers)";
            add_hit(ctx, node, m, in_effect ? 377073 : 377072);
            break;
        }
    }
}
static void rule_globalTimers(RuleContext& ctx) { run_global_timers(ctx, false); }
static void rule_globalTimersInEffect(RuleContext& ctx) { run_global_timers(ctx, true); }

static void run_crypto_random_uuid(RuleContext& ctx, bool in_effect) {
    for (auto node : collect_nodes(ctx.sf)) {
        if (node->kind != Ast::KindCallExpression) continue;
        if (in_effect_context(node) != in_effect) continue;
        auto call = node->as_call_expression();
        if (!is_global_member(ctx.c, call->expression, "crypto", "randomUUID") &&
            !is_global_member_identifier_alias(ctx.c, call->expression, "crypto", "randomUUID"))
            continue;
        add_hit(ctx, node,
                sstr(in_effect ? "This Effect code uses `crypto.randomUUID()`, prefer `SecureRandom` from `effect/crypto` "
                            "instead. effect(cryptoRandomUUIDInEffect)" : "This code uses `crypto.randomUUID()`, prefer `SecureRandom` from `effect/crypto` instead. "
                            "effect(cryptoRandomUUID)"),
                in_effect ? 377079 : 377078);
    }
}
static void rule_cryptoRandomUUID(RuleContext& ctx) { run_crypto_random_uuid(ctx, false); }
static void rule_cryptoRandomUUIDInEffect(RuleContext& ctx) { run_crypto_random_uuid(ctx, true); }

static void run_global_fetch(RuleContext& ctx, bool in_effect) {
    auto g = global_symbol(ctx.c, "fetch");
    if (!g) return;
    Str pkg = is_effect_v4(ctx.c) ? sstr("effect/http") : sstr("@effect/platform");
    for (auto node : collect_nodes(ctx.sf)) {
        if (node->kind != Ast::KindCallExpression) continue;
        if (in_effect_context(node) != in_effect) continue;
        auto call = node->as_call_expression();
        if (!is_reference_to_global(ctx.c, call->expression, sstr("fetch"))) continue;
        Str m = in_effect
                    ? "This Effect code calls the global `fetch` function, HTTP requests in Effect code are represented "
                      "through `HttpClient` from `" + pkg + "`. effect(globalFetchInEffect)"
                    : "This code uses the global `fetch` function, HTTP requests are represented through `HttpClient` "
                      "from `" + pkg + "`. effect(globalFetch)";
        add_hit(ctx, call->expression ? call->expression : node, m, in_effect ? 377063 : 377061);
    }
}
static void rule_globalFetch(RuleContext& ctx) { run_global_fetch(ctx, false); }
static void rule_globalFetchInEffect(RuleContext& ctx) { run_global_fetch(ctx, true); }

static void run_global_random(RuleContext& ctx, bool in_effect) {
    for (auto node : collect_nodes(ctx.sf)) {
        if (node->kind != Ast::KindCallExpression) continue;
        if (in_effect_context(node) != in_effect) continue;
        auto call = node->as_call_expression();
        if (!is_global_member(ctx.c, call->expression, "Math", "random") &&
            !is_global_member_identifier_alias(ctx.c, call->expression, "Math", "random"))
            continue;
        add_hit(ctx, node,
                sstr(in_effect ? "This Effect code uses `Math.random()`, randomness is represented through the Effect "
                            "`Random` service. effect(globalRandomInEffect)" : "This code uses `Math.random()`, randomness is represented through the Effect `Random` "
                            "service. effect(globalRandom)"),
                in_effect ? 377071 : 377070);
    }
}
static void rule_globalRandom(RuleContext& ctx) { run_global_random(ctx, false); }
static void rule_globalRandomInEffect(RuleContext& ctx) { run_global_random(ctx, true); }

static void run_global_date(RuleContext& ctx, bool in_effect) {
    auto g = global_symbol(ctx.c, "Date");
    if (!g) return;
    for (auto node : collect_nodes(ctx.sf)) {
        if (node->kind != Ast::KindCallExpression && node->kind != Ast::KindNewExpression) continue;
        if (in_effect_context(node) != in_effect) continue;
        if (node->kind == Ast::KindCallExpression) {
            auto call = node->as_call_expression();
            if (!is_global_member(ctx.c, call->expression, "Date", "now") &&
                !is_global_member_identifier_alias(ctx.c, call->expression, "Date", "now"))
                continue;
            add_hit(ctx, node,
                    sstr(in_effect ? "This Effect code uses `Date.now()`, time access in Effect code is represented through "
                                "`Clock` from Effect. effect(globalDateInEffect)" : "This code uses `Date.now()`, time access is represented through `Clock` from Effect. "
                                "effect(globalDate)"),
                    in_effect ? 377067 : 377066);
        } else {
            auto e = node->as_new_expression()->expression;
            auto sym = e ? ctx.c->get_symbol_at_location(e) : nullptr;
            sym = const_alias_target(ctx.c, alias_target_of(ctx.c, sym));
            if (!same_symbol(ctx.c, g, sym)) continue;
            add_hit(ctx, node,
                    sstr(in_effect ? "This Effect code constructs `new Date()`, date values in Effect code are represented "
                                "through `DateTime` from Effect. effect(globalDateInEffect)" : "This code constructs `new Date()`, date values are represented through `DateTime` from "
                                "Effect. effect(globalDate)"),
                    in_effect ? 377069 : 377068);
        }
    }
}
static void rule_globalDate(RuleContext& ctx) { run_global_date(ctx, false); }
static void rule_globalDateInEffect(RuleContext& ctx) { run_global_date(ctx, true); }

static void run_process_env(RuleContext& ctx, bool in_effect) {
    auto g = global_symbol(ctx.c, "process");
    if (!g) return;
    for (auto node : collect_nodes(ctx.sf)) {
        if (node->kind != Ast::KindPropertyAccessExpression && node->kind != Ast::KindElementAccessExpression) continue;
        auto expr = node->expression();
        if (!expr || !Ast::is_property_access_expression(expr)) continue;
        auto env = expr->as_property_access_expression();
        if (!env->name() || env->name()->text() != "env") continue;
        auto base = env->expression;
        if (!base || base->kind != Ast::KindIdentifier || base->text() != "process") continue;
        if (in_effect_context(node) != in_effect) continue;
        // Skip writes and deletes of environment variables.
        auto parent = node->parent;
        bool write = parent && parent->kind == Ast::KindBinaryExpression &&
                     Ast::is_assignment_operator(parent->as_binary_expression()->operator_token->kind) &&
                     parent->as_binary_expression()->left == node;
        if (parent && parent->kind == Ast::KindDeleteExpression) write = true;
        if (write) continue;
        auto sym = ctx.c->get_symbol_at_location(base);
        if (!same_symbol(ctx.c, g, sym)) continue;
        add_hit(ctx, node,
                sstr(in_effect ? "This Effect code reads from `process.env`, environment configuration in Effect code is "
                            "represented through `Config` from Effect. effect(processEnvInEffect)" : "This code reads from `process.env`, environment configuration is represented through "
                            "`Config` from Effect. effect(processEnv)"),
                in_effect ? 377077 : 377076);
    }
}
static void rule_processEnv(RuleContext& ctx) { run_process_env(ctx, false); }
static void rule_processEnvInEffect(RuleContext& ctx) { run_process_env(ctx, true); }

static bool is_undefined_constant(Ast::Node* n) {
    n = skip_parens(n);
    if (!n) return false;
    if (n->kind == Ast::KindIdentifier && n->text() == "undefined") return true;
    if (n->kind == Ast::KindVoidExpression) {
        auto op = skip_parens(n->as_void_expression()->expression);
        return op && op->kind == Ast::KindNumericLiteral && op->text() == "0";
    }
    return false;
}
static bool is_never_type(Checker::Type* t) { return t && (t->flags_ & Checker::TypeFlagsNever); }
static bool is_void_type(Checker::Type* t) { return t && (t->flags_ & Checker::TypeFlagsVoid); }
static bool is_undefined_type(Checker::Type* t) { return t && (t->flags_ & Checker::TypeFlagsUndefined); }

static bool is_void_callback(Ast::Node* n) {
    n = skip_parens(n);
    if (!n || !Ast::is_function_like(n)) return false;
    if (len(n->parameters()) != 0 || len(n->type_parameters()) != 0) return false;
    auto body = n->body();
    if (!body) return false;
    if (body->kind == Ast::KindBlock) {
        return len(body->statements()) == 0;
    }
    return is_undefined_constant(body);
}
static bool is_effect_map_pipe(RuleContext& ctx, Ast::Node* call, Ast::Node*& callee_out) {
    // Effect.map(fn) used as an argument to `.pipe(...)` or `pipe(x, Effect.map(fn))`.
    if (!Ast::is_call_expression(call)) return false;
    auto c0 = call->as_call_expression();
    if (!is_effect_api(ctx.c, c0->expression, "map")) return false;
    if (len(call->arguments()) != 1) return false;
    if (!is_void_callback(call->arguments()[0])) return false;
    callee_out = c0->expression;
    return true;
}
static void rule_effectMapVoid(RuleContext& ctx) {
    for (auto node : collect_nodes(ctx.sf)) {
        if (node->kind != Ast::KindCallExpression) continue;
        auto call = node->as_call_expression();
        // Data-first Effect.map(effect, fn)
        if (is_effect_api(ctx.c, call->expression, "map") && len(node->arguments()) == 2 &&
            is_void_callback(node->arguments()[1])) {
            add_hit(ctx, node,
                    "This expression discards the success value through mapping. `Effect.asVoid` represents that form "
                    "directly. effect(effectMapVoid)",
                    377018);
            continue;
        }
        // effect.pipe(Effect.map(fn))
        if (Ast::is_property_access_expression(call->expression)) {
            auto pa = call->expression->as_property_access_expression();
            if (pa->name() && pa->name()->text() == "pipe") {
                for (auto arg : node->arguments()) {
                    Ast::Node* ignored = nullptr;
                    if (is_effect_map_pipe(ctx, arg, ignored)) {
                        add_hit(ctx, arg,
                                "This expression discards the success value through mapping. `Effect.asVoid` "
                                "represents that form directly. effect(effectMapVoid)",
                                377018);
                        break;
                    }
                }
            }
        }
    }
}

static bool is_finite_number_literal(Ast::Node* n, Str& text_out) {
    n = skip_parens(n);
    while (n && n->kind == Ast::KindPrefixUnaryExpression) {
        auto u = n->as_prefix_unary_expression();
        if (u->operator_ != Ast::KindMinusToken && u->operator_ != Ast::KindPlusToken) return false;
        n = skip_parens(u->operand);
    }
    if (!n) return false;
    if (n->kind == Ast::KindIdentifier)
        return n->text() == "NaN" || n->text() == "Infinity";
    if (n->kind == Ast::KindPropertyAccessExpression) {
        auto pa = n->as_property_access_expression();
        if (pa->expression && Ast::is_identifier(pa->expression) && pa->expression->text() == "Number" &&
            pa->name()) {
            Str nm = pa->name()->text();
            return nm == "NaN" || nm == "POSITIVE_INFINITY" || nm == "NEGATIVE_INFINITY";
        }
    }
    return false;
}
static void rule_schemaLiteralNonFinite(RuleContext& ctx) {
    if (!is_effect_v4(ctx.c)) return;
    for (auto node : collect_nodes(ctx.sf)) {
        if (node->kind != Ast::KindCallExpression) continue;
        auto call = node->as_call_expression();
        bool is_literals = is_effect_module_api(ctx.c, call->expression, "Schema", "Literals");
        bool is_literal = is_effect_module_api(ctx.c, call->expression, "Schema", "Literal") ||
                          is_effect_module_api(ctx.c, call->expression, "Schema", "tag");
        if (!is_literals && !is_literal) continue;
        if (!call->arguments || len(call->arguments->nodes) < 1) continue;
        Slice<Ast::Node*> values{};
        if (is_literals) {
            auto arg = skip_parens(call->arguments->nodes[0]);
            if (arg && arg->kind == Ast::KindArrayLiteralExpression) {
                auto arr = arg->as_array_literal_expression();
                for (auto el : arr->elements->nodes) values.push(el);
            }
        } else {
            values.push(call->arguments->nodes[0]);
        }
        for (auto v : values) {
            double n = 0;
            if (!pen_eval_number(ctx.c, v, n, 0) || (!Math::is_inf(n, 0) && !Math::is_na_n(n))) continue;
            Str shown = ctx.sf->text().sub(error_start(ctx.sf, v), error_end(ctx.sf, v));
            Str msg = "Schema literal values must be finite numbers; `" + shown + "` throws during schema "
                      "construction. Use a finite literal or model non-finite values with a refined "
                      "Schema.Number. effect(schemaLiteralNonFinite)";
            add_hit(ctx, v, msg, 377106);
        }
    }
}

static void rule_unnecessaryPipe(RuleContext& ctx) {
    for (auto node : collect_nodes(ctx.sf)) {
        if (node->kind != Ast::KindCallExpression) continue;
        auto call = node->as_call_expression();
        auto expr = call->expression;
        if (!expr) continue;
        Slice<Ast::Node*> args = call->arguments ? Slice<Ast::Node*>(call->arguments->nodes) : Slice<Ast::Node*>{};
        bool is_pipe_call = false;
        int transformation_count = 0;
        if (Ast::is_property_access_expression(expr)) {
            auto pa = expr->as_property_access_expression();
            if (pa->name() && pa->name()->text() == "pipe") {
                if (is_effect_pipe_namespace_export(ctx.c, expr)) {
                    if (len(args) >= 1) {
                        is_pipe_call = true;
                        transformation_count = len(args) - 1;
                    }
                } else {
                    is_pipe_call = true;
                    transformation_count = len(args);
                }
            }
        } else if (Ast::is_identifier(expr) && is_effect_package_export(ctx.c, expr, "pipe")) {
            if (len(args) >= 1) {
                is_pipe_call = true;
                transformation_count = len(args) - 1;
            }
        }
        if (is_pipe_call && transformation_count == 0)
            add_hit(ctx, node, "This pipe call contains no arguments. effect(unnecessaryPipe)", 377013);
    }
}


static bool is_generator_callback(Ast::Node* fn) {
    if (!fn) return false;
    if (fn->kind == Ast::KindFunctionExpression)
        return fn->as_function_expression()->asterisk_token != nullptr;
    if (fn->kind == Ast::KindFunctionDeclaration)
        return fn->as_function_declaration()->asterisk_token != nullptr;
    return false;
}
static bool function_arg_of_effect_api(Checker::Checker* c, Ast::Node* fn, const char** variant) {
    if (!is_generator_callback(fn)) return false;
    auto parent = fn->parent;
    while (parent && Ast::is_parenthesized_expression(parent)) parent = parent->parent;
    if (!parent || parent->kind != Ast::KindCallExpression) return false;
    auto call = parent->as_call_expression();
    auto callee = call->expression;
    auto args = parent->arguments();
    int fn_index = -1;
    for (int i = 0; i < len(args); ++i)
        if (skip_parens(args[i]) == fn) { fn_index = i; break; }
    if (fn_index < 0) return false;
    bool has_options_prefix = fn_index == 1 && args[0] &&
                              args[0]->kind != Ast::KindArrowFunction &&
                              args[0]->kind != Ast::KindFunctionExpression;
    if (fn_index != 0 && !has_options_prefix) return false;
    if (!callee) return false;
    // Effect.gen(cb) / Effect.gen({ self }, cb)
    if (is_effect_api(c, callee, "gen")) {
        if (variant && *variant) *variant = "gen";
        return true;
    }
    if (is_effect_api(c, callee, "fn") || is_effect_api(c, callee, "fnUntraced") ||
        is_effect_api(c, callee, "fnUntracedEager")) {
        if (variant && *variant) *variant = "fn";
        return true;
    }
    // Effect.fn("name")(cb): outer call's callee is the Effect.fn(...) call.
    if (Ast::is_call_expression(callee)) {
        auto inner = callee->as_call_expression();
        if (is_effect_api(c, inner->expression, "fn") || is_effect_api(c, inner->expression, "fnUntraced") ||
            is_effect_api(c, inner->expression, "fnUntracedEager")) {
            if (variant && *variant) *variant = "fn";
            return true;
        }
    }
    return false;
}
static bool within_node(Ast::Node* node, Ast::Node* ancestor) {
    for (auto n = node; n; n = n->parent)
        if (n == ancestor) return true;
    return false;
}

static void rule_missingStarInYieldEffectGen(RuleContext& ctx) {
    for (auto node : collect_nodes(ctx.sf)) {
        if (node->kind != Ast::KindYieldExpression) continue;
        auto y = node->as_yield_expression();
        if (!y->expression || y->asterisk_token) continue;
        Ast::Node* fn = nullptr;
        for (auto cur = node; cur; cur = cur->parent) {
            if (Ast::is_function_like(cur)) {
                if (function_arg_of_effect_api(ctx.c, cur, nullptr)) fn = cur;
                break;
            }
        }
        if (!fn) continue;
        auto t = ctx.c->get_type_of_expression(y->expression);
        EffectParts parts;
        if (!strict_effect_type(ctx.c, t, parts) && !is_stream_type(ctx.c, t)) continue;
        add_hit(ctx, node,
                "This uses `yield` for an `Effect` value. `yield*` is the Effect-aware form in this context. "
                "effect(missingStarInYieldEffectGen)",
                377008);
    }
}
static void rule_tryCatchInEffectGen(RuleContext& ctx) {
    for (auto node : collect_nodes(ctx.sf)) {
        if (node->kind != Ast::KindTryStatement) continue;
        if (!node->as_try_statement()->catch_clause) continue;
        Ast::Node* fn = nullptr;
        for (auto cur = node; cur; cur = cur->parent) {
            if (Ast::is_function_like(cur)) {
                if (function_arg_of_effect_api(ctx.c, cur, nullptr)) fn = cur;
                break;
            }
        }
        if (!fn) continue;
        add_hit(ctx, node,
                "This Effect generator contains `try/catch`; in this context, error handling is expressed with Effect "
                "APIs such as Effect.try, Effect.tryPromise, Effect.catch, Effect.catchTag). "
                "effect(tryCatchInEffectGen)",
                377012);
    }
}
static void rule_returnEffectInGen(RuleContext& ctx) {
    for (auto node : collect_nodes(ctx.sf)) {
        if (node->kind != Ast::KindReturnStatement) continue;
        auto r = node->as_return_statement();
        if (!r->expression || r->expression->kind == Ast::KindYieldExpression) continue;
        Ast::Node* fn = nullptr;
        for (auto cur = node; cur; cur = cur->parent) {
            if (Ast::is_function_like(cur)) {
                if (function_arg_of_effect_api(ctx.c, cur, nullptr)) fn = cur;
                break;
            }
        }
        if (!fn) continue;
        auto t = ctx.c->get_type_of_expression(r->expression);
        EffectParts parts;
        if (!strict_effect_type(ctx.c, t, parts)) continue;
        add_hit(ctx, node,
                "This generator returns an Effect-able value directly, which produces a nested `Effect<Effect<...>>`. "
                "If the intended result is the inner Effect value, `return yield*` represents that form. "
                "effect(returnEffectInGen)",
                377014);
    }
}
static void rule_missingReturnYieldStar(RuleContext& ctx) {
    for (auto node : collect_nodes(ctx.sf)) {
        if (node->kind != Ast::KindExpressionStatement) continue;
        auto expr = node->as_expression_statement()->expression;
        if (!expr) continue;
        auto unwrapped = Ast::skip_outer_expressions(expr, Ast::OEKAll);
        if (!unwrapped || unwrapped->kind != Ast::KindYieldExpression) continue;
        auto y = unwrapped->as_yield_expression();
        if (!y->asterisk_token || !y->expression) continue;
        Ast::Node* fn = nullptr;
        for (auto cur = node; cur; cur = cur->parent) {
            if (Ast::is_function_like(cur)) {
                if (function_arg_of_effect_api(ctx.c, cur, nullptr)) fn = cur;
                break;
            }
        }
        if (!fn) continue;
        auto t = ctx.c->get_type_of_expression(y->expression);
        EffectParts parts;
        if (!strict_effect_type(ctx.c, t, parts)) continue;
        if (!is_never_type(parts.a)) continue;
        add_hit(ctx, unwrapped,
                "This Effect never succeeds; using `return yield*` preserves a definitive generator exit point for "
                "type narrowing and tooling support. effect(missingReturnYieldStar)",
                377006);
    }
}
static void rule_unnecessaryEffectGen(RuleContext& ctx) {
    for (auto node : collect_nodes(ctx.sf)) {
        if (node->kind != Ast::KindCallExpression) continue;
        auto call = node->as_call_expression();
        if (!is_effect_api(ctx.c, call->expression, "gen")) continue;
        if (len(node->arguments()) != 1) continue;
        auto fn = skip_parens(node->arguments()[0]);
        if (!fn || !Ast::is_function_like(fn)) continue;
        auto body = fn->body();
        if (!body || body->kind != Ast::KindBlock) continue;
        if (len(body->statements()) != 1) continue;
        auto stmt = body->statements()[0];
        Ast::Node* expr = nullptr;
        if (stmt->kind == Ast::KindReturnStatement) expr = stmt->as_return_statement()->expression;
        else if (stmt->kind == Ast::KindExpressionStatement) expr = stmt->as_expression_statement()->expression;
        if (!expr || expr->kind != Ast::KindYieldExpression) continue;
        auto y = expr->as_yield_expression();
        if (!y->asterisk_token || !y->expression) continue;
        bool nested_yield = false;
        auto scan_nested = [&](auto&& self, Ast::Node* n) -> void {
            if (!n || nested_yield) return;
            if (Ast::is_function_like(n)) return;
            if (n->kind == Ast::KindYieldExpression && n->as_yield_expression()->asterisk_token) {
                nested_yield = true;
                return;
            }
            n->for_each_child([&](Ast::Node* child) -> bool {
                self(self, child);
                return nested_yield;
            });
        };
        scan_nested(scan_nested, y->expression);
        if (nested_yield) continue;
        add_hit(ctx, node, "This Effect.gen contains a single return statement. effect(unnecessaryEffectGen)", 377017);
    }
}
static void rule_effectFnIife(RuleContext& ctx) {
    for (auto node : collect_nodes(ctx.sf)) {
        if (node->kind != Ast::KindCallExpression) continue;
        auto outer = node->as_call_expression();
        if (!outer->expression || outer->expression->kind != Ast::KindCallExpression) continue;
        auto inner = outer->expression->as_call_expression();
        // The inner call must already have received the generator callback:
        // IIFE is Effect.fn(...)(function*(){...})(), not the normal curried form.
        bool has_generator = false;
        for (auto arg : inner->arguments ? Slice<Ast::Node*>(inner->arguments->nodes) : Slice<Ast::Node*>()) {
            auto a = skip_parens(arg);
            if (a && Ast::is_function_like(a)) has_generator = true;
        }
        if (!has_generator) continue;
        Ast::Node* api_callee = nullptr;
        Ast::Node* trace_arg = nullptr;
        if (Ast::is_property_access_expression(inner->expression)) {
            api_callee = inner->expression;
        } else if (Ast::is_call_expression(inner->expression)) {
            auto api_call = inner->expression->as_call_expression();
            api_callee = api_call->expression;
            if (api_call->arguments && len(api_call->arguments->nodes) > 0) trace_arg = api_call->arguments->nodes[0];
        } else {
            api_callee = inner->expression;
        }
        if (!api_callee) continue;
        bool is_fn = is_effect_api(ctx.c, api_callee, "fn");
        bool is_untraced = is_effect_api(ctx.c, api_callee, "fnUntraced");
        if (!is_fn && !is_untraced) continue;
        Str module_name = "Effect";
        if (Ast::is_property_access_expression(api_callee)) {
            auto pa = api_callee->as_property_access_expression();
            if (pa->expression && Ast::is_identifier(pa->expression)) module_name = pa->expression->text();
        }
        Str variant = sstr(is_untraced ? "fnUntraced" : "fn");
        Str trace_hint{};
        if (trace_arg && (trace_arg->kind == Ast::KindStringLiteral ||
                          trace_arg->kind == Ast::KindNoSubstitutionTemplateLiteral)) {
            Str txt = ctx.sf->text().sub(trace_arg->pos(), trace_arg->end());
            trace_hint = " with Effect.withSpan(" + txt + ") piped in the end to maintain tracing spans";
        }
        Str msg = "`" + module_name + "." + variant +
                  "` returns a reusable function that can take arguments, but it is invoked immediately here. "
                  "`Effect.gen` represents the immediate-use form for this pattern" + trace_hint +
                  ". effect(effectFnIife)";
        add_hit(ctx, node, msg, 377011);
    }
}
static Ast::Node* unwrap_duration_expr(Ast::Node* n) {
    return n ? Ast::skip_outer_expressions(n, Ast::OEKParentheses | Ast::OEKAssertions) : nullptr;
}
static bool is_ordinary_single_arg_call(Ast::Node* node) {
    if (!node || node->kind != Ast::KindCallExpression) return false;
    if (node->flags & Ast::NodeFlagsOptionalChain) return false;
    auto call = node->as_call_expression();
    if (call->type_arguments && len(call->type_arguments->nodes) > 0) return false;
    if (!call->arguments || len(call->arguments->nodes) != 1) return false;
    return call->arguments->nodes[0] && call->arguments->nodes[0]->kind != Ast::KindSpreadElement;
}
static bool is_zero_duration_number(Ast::Node* node, bool bigint) {
    node = unwrap_duration_expr(node);
    if (!node) return false;
    if (node->kind == Ast::KindPrefixUnaryExpression) {
        auto u = node->as_prefix_unary_expression();
        if (u->operator_ == Ast::KindMinusToken) {
            // allowed
        } else if (u->operator_ == Ast::KindPlusToken && !bigint) {
            // allowed
        } else {
            return false;
        }
        node = unwrap_duration_expr(u->operand);
        if (!node) return false;
    }
    if (bigint) {
        if (node->kind != Ast::KindBigIntLiteral) return false;
        Str raw = node->text();
        Strings::Builder b;
        for (int i = 0; i < raw.n; ++i)
            if (raw[i] != '_' && raw[i] != 'n') b.write_byte(raw[i]);
        Str t = copy_str(b.view());
        if (!t.n) return false;
        int i = 0;
        if (t[0] == '+' || t[0] == '-') ++i;
        if (i + 1 < t.n && t[i] == '0' &&
            (t[i + 1] == 'x' || t[i + 1] == 'X' || t[i + 1] == 'b' || t[i + 1] == 'B' ||
             t[i + 1] == 'o' || t[i + 1] == 'O'))
            i += 2;
        else if (i < t.n && t[i] == '0')
            ++i;
        if (i == t.n) return true;
        for (; i < t.n; ++i)
            if (t[i] != '0') return false;
        return true;
    }
    if (node->kind != Ast::KindNumericLiteral) return false;
    Str raw = node->text();
    Strings::Builder b;
    for (int i = 0; i < raw.n; ++i)
        if (raw[i] != '_') b.write_byte(raw[i]);
    Str t = copy_str(b.view());
    if (!t.n) return false;
    auto all_digits_zero = [](Str s) {
        if (!s.n) return false;
        for (int i = 0; i < s.n; ++i) {
            char c = s[i];
            if (!((c >= '0' && c <= '9') || (c >= 'a' && c <= 'f') || (c >= 'A' && c <= 'F'))) return false;
        }
        for (int i = 0; i < s.n; ++i)
            if (s[i] != '0') return false;
        return true;
    };
    if (t.n >= 2 && t[0] == '0' &&
        (t[1] == 'x' || t[1] == 'X' || t[1] == 'b' || t[1] == 'B' || t[1] == 'o' || t[1] == 'O'))
        return all_digits_zero(t.from(2));
    // Decimal numeric literal: it is zero iff every mantissa digit is zero
    // and the optional exponent is syntactically valid.
    int i = 0;
    if (i < t.n && (t[i] == '+' || t[i] == '-')) ++i;
    bool digit = false;
    while (i < t.n && t[i] >= '0' && t[i] <= '9') {
        digit = true;
        if (t[i] != '0') return false;
        ++i;
    }
    if (i < t.n && t[i] == '.') {
        ++i;
        while (i < t.n && t[i] >= '0' && t[i] <= '9') {
            digit = true;
            if (t[i] != '0') return false;
            ++i;
        }
    }
    if (!digit) return false;
    if (i < t.n && (t[i] == 'e' || t[i] == 'E')) {
        ++i;
        if (i < t.n && (t[i] == '+' || t[i] == '-')) ++i;
        bool exp_digit = false;
        while (i < t.n && t[i] >= '0' && t[i] <= '9') {
            exp_digit = true;
            ++i;
        }
        if (!exp_digit) return false;
    }
    return i == t.n;
}
static bool zero_duration_string(Str s) {
    int i = 0;
    if (i < s.n && s[i] == '-') ++i;
    int zeros = 0;
    while (i < s.n && s[i] == '0') {
        ++zeros;
        ++i;
    }
    if (!zeros) return false;
    if (i < s.n && s[i] == '.') {
        ++i;
        int frac = 0;
        while (i < s.n && s[i] == '0') {
            ++frac;
            ++i;
        }
        if (!frac) return false;
    }
    int ws = 0;
    while (i < s.n && (s[i] == ' ' || s[i] == '\t')) {
        ++ws;
        ++i;
    }
    if (!ws) return false;
    Str unit = s.from(i);
    static const char* units[] = {"nano", "nanos", "micro", "micros", "milli", "millis",
                                  "second", "seconds", "minute", "minutes", "hour", "hours",
                                  "day", "days", "week", "weeks"};
    for (auto u : units)
        if (unit == sstr(u)) return true;
    return false;
}
static bool is_imported_module_receiver(Checker::Checker* c, Ast::Node* receiver) {
    receiver = unwrap_duration_expr(receiver);
    if (!receiver) return false;
    if (receiver->kind == Ast::KindPropertyAccessExpression &&
        !(receiver->flags & Ast::NodeFlagsOptionalChain)) {
        auto pa = receiver->as_property_access_expression();
        auto root = unwrap_duration_expr(pa->expression);
        if (!root || root->kind != Ast::KindIdentifier) return false;
        auto sym = c->get_symbol_at_location(root);
        return sym && len(sym->declarations()) == 1 &&
               sym->declarations()[0]->kind == Ast::KindNamespaceImport;
    }
    if (receiver->kind != Ast::KindIdentifier) return false;
    auto sym = c->get_symbol_at_location(receiver);
    if (!sym || len(sym->declarations()) != 1) return false;
    auto k = sym->declarations()[0]->kind;
    return k == Ast::KindImportSpecifier || k == Ast::KindNamespaceImport;
}
static bool is_removable_zero_duration(Checker::Checker* c, Ast::Node* node) {
    node = unwrap_duration_expr(node);
    if (!node) return false;
    if (is_zero_duration_number(node, false) || is_zero_duration_number(node, true)) return true;
    if (node->kind == Ast::KindStringLiteral || node->kind == Ast::KindNoSubstitutionTemplateLiteral)
        return zero_duration_string(node->text());
    if (node->kind == Ast::KindArrayLiteralExpression) {
        auto elems = node->as_array_literal_expression()->elements;
        if (!elems || len(elems->nodes) != 2) return false;
        return is_zero_duration_number(elems->nodes[0], false) &&
               is_zero_duration_number(elems->nodes[1], false);
    }
    if (node->kind == Ast::KindPropertyAccessExpression) {
        if (node->flags & Ast::NodeFlagsOptionalChain) return false;
        auto pa = node->as_property_access_expression();
        return is_imported_module_receiver(c, pa->expression) &&
               is_effect_module_api(c, node, "Duration", "zero");
    }
    if (node->kind == Ast::KindCallExpression) {
        if (!is_ordinary_single_arg_call(node)) return false;
        auto call = node->as_call_expression();
        auto callee = unwrap_duration_expr(call->expression);
        if (!callee || callee->kind != Ast::KindPropertyAccessExpression) return false;
        if (callee->flags & Ast::NodeFlagsOptionalChain) return false;
        auto pa = callee->as_property_access_expression();
        if (!pa->name()) return false;
        Str unit = pa->name()->text();
        const char* unit_api = nullptr;
        if (unit == "nanos") unit_api = "nanos";
        else if (unit == "micros") unit_api = "micros";
        else if (unit == "millis") unit_api = "millis";
        else if (unit == "seconds") unit_api = "seconds";
        else if (unit == "minutes") unit_api = "minutes";
        else if (unit == "hours") unit_api = "hours";
        else if (unit == "days") unit_api = "days";
        else if (unit == "weeks") unit_api = "weeks";
        if (!unit_api) return false;
        bool bigint = unit == "nanos" || unit == "micros";
        return is_zero_duration_number(call->arguments->nodes[0], bigint) &&
               is_imported_module_receiver(c, pa->expression) &&
               is_effect_module_api(c, callee, "Duration", unit_api);
    }
    return false;
}
static void rule_effectSleepZeroToYieldNow(RuleContext& ctx) {
    if (!is_effect_v4(ctx.c)) return;
    for (auto node : collect_nodes(ctx.sf)) {
        if (!is_ordinary_single_arg_call(node)) continue;
        auto call = node->as_call_expression();
        auto callee = unwrap_duration_expr(call->expression);
        if (!callee || (callee->flags & Ast::NodeFlagsOptionalChain)) continue;
        if (!is_effect_module_api(ctx.c, callee, "Effect", "sleep")) continue;
        if (!is_removable_zero_duration(ctx.c, call->arguments->nodes[0])) continue;
        add_hit(ctx, call->expression,
                "Consider `Effect.yieldNow` for cooperative yielding instead of sleeping for zero duration. "
                "effect(effectSleepZeroToYieldNow)",
                377142);
    }
}

static bool is_string_literal_text(Ast::Node* n, Str want) {
    return n && n->kind == Ast::KindStringLiteral && n->text() == want;
}
static void rule_obsoleteImportKind(RuleContext& ctx, bool schema) {
    if (!is_effect_v4(ctx.c)) return;
    Str pkg = sstr(schema ? "@effect/schema" : "@effect/match");
    Str prefix = pkg + Str("/");
    i32 code = schema ? 377128 : 377129;
    Str advice = sstr(schema
                          ? "Schema is provided directly by `Schema` from `effect` (or `effect/Schema`). "
                            "effect(obsoleteSchemaImport)"
                          : "pattern matching is provided directly by `Match` from `effect` (or `effect/Match`). "
                            "effect(obsoleteMatchImport)");
    auto matches_pkg = [&](Str s) { return s == pkg || Strings::has_prefix(s, prefix); };
    auto add = [&](Ast::Node* node, Str spec) {
        Str m = Str("This module reference imports `") + spec +
                Str("`, which is obsolete in Effect v4. In Effect v4, ") + advice;
        add_hit(ctx, node, m, code);
    };
    Slice<Ast::Node*> stmts = ctx.sf->statements ? Slice<Ast::Node*>(ctx.sf->statements->nodes) : Slice<Ast::Node*>{};
    for (auto stmt : stmts) {
        if (!stmt) continue;
        if (stmt->kind == Ast::KindImportDeclaration) {
            auto spec = stmt->as_import_declaration()->module_specifier;
            if (spec && spec->kind == Ast::KindStringLiteral && matches_pkg(spec->text())) add(spec, spec->text());
        } else if (stmt->kind == Ast::KindExportDeclaration) {
            auto spec = stmt->as_export_declaration()->module_specifier;
            if (spec && spec->kind == Ast::KindStringLiteral && matches_pkg(spec->text())) add(spec, spec->text());
        } else if (stmt->kind == Ast::KindVariableStatement) {
            auto list = stmt->as_variable_statement()->declaration_list;
            if (!list || list->kind != Ast::KindVariableDeclarationList) continue;
            auto decls = list->as_variable_declaration_list()->declarations;
            if (!decls) continue;
            for (auto decl : decls->nodes) {
                if (!decl || decl->kind != Ast::KindVariableDeclaration) continue;
                auto init = decl->as_variable_declaration()->initializer;
                if (!init || init->kind != Ast::KindCallExpression) continue;
                auto call = init->as_call_expression();
                if (!call->expression || call->expression->kind != Ast::KindIdentifier ||
                    call->expression->text() != "require")
                    continue;
                if (!call->arguments || len(call->arguments->nodes) != 1) continue;
                auto arg = call->arguments->nodes[0];
                if (!arg || arg->kind != Ast::KindStringLiteral) continue;
                if (matches_pkg(arg->text())) add(arg, arg->text());
            }
        }
    }
}
static void rule_obsoleteMatchImport(RuleContext& ctx) { rule_obsoleteImportKind(ctx, false); }
static void rule_obsoleteSchemaImport(RuleContext& ctx) { rule_obsoleteImportKind(ctx, true); }

static void rule_nodeBuiltinImport(RuleContext& ctx) {
    static const struct { const char* spec; const char* alt; const char* mod; const char* pkg; } table[] = {
        {"fs", "FileSystem", "fs", "effect"}, {"node:fs", "FileSystem", "fs", "effect"},
        {"fs/promises", "FileSystem", "fs", "effect"}, {"node:fs/promises", "FileSystem", "fs", "effect"},
        {"path", "Path", "path", "effect"}, {"node:path", "Path", "path", "effect"},
        {"path/posix", "Path", "path", "effect"}, {"node:path/posix", "Path", "path", "effect"},
        {"path/win32", "Path", "path", "effect"}, {"node:path/win32", "Path", "path", "effect"},
        {"child_process", "ChildProcess", "child_process", "effect/process"},
        {"node:child_process", "ChildProcess", "child_process", "effect/process"},
        {"http", "HttpClient", "http", "effect/http"}, {"node:http", "HttpClient", "http", "effect/http"},
        {"https", "HttpClient", "https", "effect/http"}, {"node:https", "HttpClient", "https", "effect/http"},
        {"console", "Console", "console", "effect"}, {"node:console", "Console", "console", "effect"},
        {"timers", "Effect", "timers", "effect"}, {"node:timers", "Effect", "timers", "effect"},
        {"timers/promises", "Effect", "timers", "effect"}, {"node:timers/promises", "Effect", "timers", "effect"},
        {"stream", "Stream", "stream", "effect"}, {"node:stream", "Stream", "stream", "effect"},
        {"stream/promises", "Stream", "stream", "effect"}, {"node:stream/promises", "Stream", "stream", "effect"},
        {"stream/web", "Stream", "stream", "effect"}, {"node:stream/web", "Stream", "stream", "effect"},
        {"crypto", "crypto", "crypto", "effect"}, {"node:crypto", "crypto", "crypto", "effect"},
    };
    auto add = [&](Ast::Node* spec) {
        if (!spec || spec->kind != Ast::KindStringLiteral) return;
        for (auto& e : table) {
            if (spec->text() != sstr(e.spec)) continue;
            Str m = Str("This module reference uses the `") + sstr(e.mod) +
                    "` module, the corresponding Effect API is `" + sstr(e.alt) + "` from `" + sstr(e.pkg) +
                    "`. effect(nodeBuiltinImport)";
            add_hit(ctx, spec, m, 377057);
            return;
        }
    };
    for (auto node : collect_nodes(ctx.sf)) {
        if (node->kind == Ast::KindImportDeclaration) {
            add(node->as_import_declaration()->module_specifier);
        } else if (node->kind == Ast::KindCallExpression) {
            auto call = node->as_call_expression();
            if (call->expression && Ast::is_identifier(call->expression) && call->expression->text() == "require" &&
                len(node->arguments()) == 1)
                add(node->arguments()[0]);
        }
    }
}
static void rule_schemaStructWithTag(RuleContext& ctx) {
    for (auto node : collect_nodes(ctx.sf)) {
        if (node->kind != Ast::KindCallExpression) continue;
        auto call = node->as_call_expression();
        if (!is_effect_api(ctx.c, call->expression, "Struct")) continue;
        if (len(node->arguments()) != 1) continue;
        auto arg = skip_parens(node->arguments()[0]);
        if (!arg || arg->kind != Ast::KindObjectLiteralExpression) continue;
        for (auto prop : arg->properties()) {
            if (!prop || prop->kind != Ast::KindPropertyAssignment) continue;
            auto pa = prop->as_property_assignment();
            auto name = pa->name();
            if (!name || !Ast::is_identifier(name) || name->text() != "_tag") continue;
            auto init = pa->initializer;
            if (!init || init->kind != Ast::KindCallExpression) continue;
            auto lit = init->as_call_expression();
            if (!is_effect_api(ctx.c, lit->expression, "Literal")) continue;
            if (!lit->arguments || len(lit->arguments->nodes) != 1) continue;
            if (lit->arguments->nodes[0]->kind != Ast::KindStringLiteral) continue;
            add_hit(ctx, node,
                    "This `Schema.Struct` includes a `_tag` field. `Schema.TaggedStruct` is the tagged-struct form "
                    "for this pattern and makes the tag optional in the constructor. effect(schemaStructWithTag)",
                    377036);
            break;
        }
    }
}
static bool class_extends_expression(Checker::Checker* c, Ast::Node* class_decl, Str api_name, Str object_name) {
    auto elems = Ast::get_heritage_elements(class_decl, Ast::KindExtendsKeyword);
    for (auto el : elems) {
        if (!el) continue;
        if (el->kind != Ast::KindExpressionWithTypeArguments) continue;
        auto expr = el->as_expression_with_type_arguments()->expression;
        if (!expr) continue;
        // Walk the heritage expression looking for `Object.Api`.
        bool found = false;
        walk(expr, [&](Ast::Node* n) {
            if (found) return;
            if (Ast::is_property_access_expression(n)) {
                auto pa = n->as_property_access_expression();
                if (pa->name() && pa->name()->text() == api_name && pa->expression &&
                    Ast::is_identifier(pa->expression) && pa->expression->text() == object_name)
                    found = true;
            }
        });
        if (found) return true;
    }
    return false;
}
static Ast::Node* class_declaration_of(Checker::Checker* c, Ast::Node* expr) {
    auto sym = expr ? c->get_symbol_at_location(expr) : nullptr;
    if (!sym) return nullptr;
    for (auto d : sym->declarations())
        if (d && (d->kind == Ast::KindClassDeclaration || d->kind == Ast::KindClassExpression)) return d;
    return nullptr;
}
static void rule_newSchemaClass(RuleContext& ctx) {
    if (!is_effect_v4(ctx.c)) return;
    for (auto node : collect_nodes(ctx.sf)) {
        if (node->kind != Ast::KindNewExpression) continue;
        auto ne = node->as_new_expression();
        if (!ne->expression) continue;
        auto cls = class_declaration_of(ctx.c, ne->expression);
        if (!cls || !class_extends_expression(ctx.c, cls, "Class", "Schema")) continue;
        auto name = cls->name();
        Str cls_name = name && Ast::is_identifier(name)
                           ? name->text()
                           : ctx.sf->text().sub(error_start(ctx.sf, ne->expression), error_end(ctx.sf, ne->expression));
        Str m = Str("This Schema class is constructed with `new`. `") + cls_name +
                ".make(...)` can be used to construct the Schema class instance. effect(newSchemaClass)";
        add_hit(ctx, ne->expression, m, 377094);
    }
}
static void rule_extendsNativeError(RuleContext& ctx) {
    auto err_symbol = global_symbol(ctx.c, "Error");
    if (!err_symbol) return;
    for (auto node : collect_nodes(ctx.sf)) {
        if (node->kind != Ast::KindClassDeclaration) continue;
        auto elems = Ast::get_heritage_elements(node, Ast::KindExtendsKeyword);
        for (auto el : elems) {
            if (!el || el->kind != Ast::KindExpressionWithTypeArguments) continue;
            auto expr = el->as_expression_with_type_arguments()->expression;
            auto sym = expr ? ctx.c->get_symbol_at_location(expr) : nullptr;
            sym = const_alias_target(ctx.c, alias_target_of(ctx.c, sym));
            if (!same_symbol(ctx.c, err_symbol, sym)) continue;
            auto name = node->name();
            Ast::Node* name_node = name;
            if (!name_node) name_node = node;
            add_hit(ctx, name_node,
                    "This class extends the native `Error` type directly. Untagged native errors lose distinction in "
                    "the Effect failure channel. effect(extendsNativeError)",
                    377055);
            break;
        }
    }
}
static void rule_unnecessaryArrowBlock(RuleContext& ctx) {
    for (auto node : collect_nodes(ctx.sf)) {
        if (node->kind != Ast::KindArrowFunction) continue;
        auto body = node->body();
        if (!body || body->kind != Ast::KindBlock) continue;
        auto stmts = body->statements();
        if (len(stmts) != 1 || stmts[0]->kind != Ast::KindReturnStatement) continue;
        auto r = stmts[0]->as_return_statement();
        if (!r->expression) continue;
        add_hit(ctx, body,
                "This arrow function block only returns an expression and can use a concise body. "
                "effect(unnecessaryArrowBlock)",
                377084);
    }
}
struct SyncApi { const char* sync; const char* effect; };
static const SyncApi schema_sync_apis[] = {
    {"decodeSync", "decodeEffect"}, {"decodeUnknownSync", "decodeUnknownEffect"},
    {"encodeSync", "encodeEffect"}, {"encodeUnknownSync", "encodeUnknownEffect"},
};
static bool is_effect_module_api_via_type(Checker::Checker* c, Ast::Node* node, const char* module, const char* api) {
    auto t = type_at_node(c, node);
    if (!t) return false;
    auto prop = c->get_property_of_type(t, sstr(api));
    if (!prop) return false;
    Str mod = sstr(module);
    for (auto d : prop->declarations()) {
        auto f = Ast::get_source_file_of_node(d);
        if (is_effect_module_file(f, mod)) return true;
    }
    return false;
}
static bool schema_sync_module_method(Checker::Checker* c, Ast::Node* callee, const char* api) {
    auto reference = skip_parens(callee);
    if (!reference) return false;
    if (reference->kind == Ast::KindElementAccessExpression) {
        auto ea = reference->as_element_access_expression();
        auto arg = skip_parens(ea->argument_expression);
        if (!arg || arg->kind != Ast::KindStringLiteral || arg->text() != sstr(api)) return false;
        if (!ea->expression) return false;
        static const char* modules[] = {"Schema", "ParseResult", "SchemaParser"};
        for (auto m : modules)
            if (is_effect_module_api_via_type(c, ea->expression, m, api)) return true;
        return false;
    }
    static const char* modules[] = {"Schema", "ParseResult", "SchemaParser"};
    for (auto m : modules)
        if (is_effect_module_api(c, reference, m, api)) return true;
    return false;
}
static void run_schema_sync(RuleContext& ctx, bool in_effect) {
    for (auto node : collect_nodes(ctx.sf)) {
        if (node->kind != Ast::KindCallExpression) continue;
        if (in_effect && !in_effect_context(node)) continue;
        auto call = node->as_call_expression();
        auto callee = call->expression;
        if (!callee) continue;
        for (auto& api : schema_sync_apis) {
            if (!schema_sync_module_method(ctx.c, callee, api.sync)) continue;
            Str callee_text = ctx.sf->text().sub(error_start(ctx.sf, callee), error_end(ctx.sf, callee));
            Str m = in_effect
                        ? Str("`") + callee_text + "` is used inside an Effect generator. `Schema." +
                              sstr(api.effect) +
                              "` preserves the typed Effect error channel for this operation without throwing. "
                              "effect(schemaSyncInEffect)"
                        : Str("`") + callee_text + "` executes synchronously. Use `Schema." + sstr(api.effect) +
                              "` to compose this operation through Effect without throwing. effect(schemaSync)";
            add_hit(ctx, callee, m, in_effect ? 377037 : 377130);
            break;
        }
    }
}
static void rule_schemaSync(RuleContext& ctx) { run_schema_sync(ctx, false); }
static void rule_schemaSyncInEffect(RuleContext& ctx) { run_schema_sync(ctx, true); }
static Checker::Type* yieldable_error_type(Checker::Checker* c, Checker::Type* t) {
    if (!t || (t->flags() & (Checker::TypeFlagsNever | Checker::TypeFlagsAny))) return nullptr;
    for (auto f : c->files) {
        if (!f) continue;
        Str fn = f->file_name();
        if (!Strings::contains(fn, "/node_modules/effect/")) continue;
        auto mod = f->Ast::DeclarationBase::symbol;
        if (!mod) continue;
        auto exports = c->get_exports_of_module(mod);
        if (!exports) continue;
        auto cause = c->get_symbol(exports, sstr("Cause"), Ast::SymbolFlagsValue | Ast::SymbolFlagsType);
        if (!cause) continue;
        auto y = c->get_symbol(exports, sstr("YieldableError"), Ast::SymbolFlagsValue | Ast::SymbolFlagsType);
        if (!y) continue;
        y = const_alias_target(c, alias_target_of(c, y));
        auto yt = c->get_declared_type_of_symbol(y);
        if (yt && c->is_type_assignable_to(t, yt)) return t;
    }
    return nullptr;
}
static void rule_unnecessaryFailYieldableError(RuleContext& ctx) {
    for (auto node : collect_nodes(ctx.sf)) {
        if (node->kind != Ast::KindYieldExpression) continue;
        auto y = node->as_yield_expression();
        if (!y->asterisk_token || !y->expression) continue;
        auto expr = skip_parens(y->expression);
        if (!expr || expr->kind != Ast::KindCallExpression) continue;
        auto call = expr->as_call_expression();
        if (!is_effect_module_api(ctx.c, call->expression, "Effect", "fail")) continue;
        if (len(expr->arguments()) < 1) continue;
        auto arg = skip_parens(expr->arguments()[0]);
        if (!arg) continue;
        auto arg_type = type_at_node(ctx.c, arg);
        if (!yieldable_error_type(ctx.c, arg_type)) continue;
        add_hit(ctx, node,
                "This `yield* Effect.fail(...)` passes a yieldable error value. `yield*` represents that value "
                "directly without wrapping it in `Effect.fail`. effect(unnecessaryFailYieldableError)",
                377019);
    }
}

static Str json_recommendation() {
    return "Use `Schema.fromJsonString(Schema.Unknown)` for unknown shapes, `Schema.fromJsonString(schema)` for known "
           "ones, or `Schema.toCodecJson(schema)` when working with JSON values instead of strings.";
}
static void run_global_json(RuleContext& ctx, int mode) {
    // mode 0 = globalJson, 1 = globalJsonInEffect, 2 = preferSchemaOverJson
    for (auto node : collect_nodes(ctx.sf)) {
        if (node->kind != Ast::KindCallExpression) continue;
        auto call = node->as_call_expression();
        Str method{};
        if (is_global_member(ctx.c, call->expression, "JSON", "parse") ||
            is_global_member_identifier_alias(ctx.c, call->expression, "JSON", "parse"))
            method = "parse";
        else if (is_global_member(ctx.c, call->expression, "JSON", "stringify") ||
                 is_global_member_identifier_alias(ctx.c, call->expression, "JSON", "stringify"))
            method = "stringify";
        else continue;
        bool in_effect = in_effect_context(node);
        Str m;
        i32 code = 0;
        if (mode == 2) {
            if (!in_effect) continue;
            m = Str("This code uses `JSON.parse` or `JSON.stringify`. ") + json_recommendation() +
                " effect(preferSchemaOverJson)";
            code = 377026;
        } else {
            if (in_effect != (mode == 1)) continue;
            m = (mode == 1 ? Str("This Effect code uses `JSON.") : Str("This code uses `JSON.")) + method +
                Str("`, which throws instead of failing with a typed error. ") + json_recommendation() +
                sstr(mode == 1 ? " effect(globalJsonInEffect)" : " effect(globalJson)");
            code = mode == 1 ? 377157 : 377156;
        }
        add_hit(ctx, node, m, code);
    }
}
static void rule_globalJson(RuleContext& ctx) { run_global_json(ctx, 0); }
static void rule_globalJsonInEffect(RuleContext& ctx) { run_global_json(ctx, 1); }
static void rule_preferSchemaOverJson(RuleContext& ctx) { run_global_json(ctx, 2); }

static void rule_preferSchemaTaggedError(RuleContext& ctx) {
    for (auto node : collect_nodes(ctx.sf)) {
        if (node->kind != Ast::KindClassDeclaration) continue;
        auto elems = Ast::get_heritage_elements(node, Ast::KindExtendsKeyword);
        for (auto el : elems) {
            if (!el || el->kind != Ast::KindExpressionWithTypeArguments) continue;
            auto expr = el->as_expression_with_type_arguments()->expression;
            if (!expr || expr->kind != Ast::KindCallExpression) continue;
            auto call = expr->as_call_expression();
            if (!is_effect_module_api(ctx.c, call->expression, "Data", "TaggedError")) continue;
            Ast::Node* loc = node->name();
            if (!loc) loc = expr;
            add_hit(ctx, loc,
                    "Prefer `Schema.TaggedError` over `Data.TaggedError` for an explicit schema contract. "
                    "effect(preferSchemaTaggedError)",
                    377139);
            break;
        }
    }
}
static bool is_schema_class_symbol(Checker::Checker* c, Ast::Node* expr) {
    auto cls = class_declaration_of(c, expr);
    if (!cls) return false;
    auto elems = Ast::get_heritage_elements(cls, Ast::KindExtendsKeyword);
    for (auto el : elems) {
        if (!el || el->kind != Ast::KindExpressionWithTypeArguments) continue;
        auto ex = el->as_expression_with_type_arguments()->expression;
        bool found = false;
        walk(ex, [&](Ast::Node* n) {
            if (found) return;
            if (Ast::is_property_access_expression(n)) {
                auto pa = n->as_property_access_expression();
                if (pa->name() && pa->name()->text() == "Class") found = true;
            }
        });
        if (found) return true;
    }
    return false;
}
static void rule_instanceOfSchema(RuleContext& ctx) {
    for (auto node : collect_nodes(ctx.sf)) {
        if (node->kind != Ast::KindBinaryExpression) continue;
        auto b = node->as_binary_expression();
        if (!b->operator_token || b->operator_token->kind != Ast::KindInstanceOfKeyword) continue;
        if (!is_schema_class_symbol(ctx.c, b->right)) continue;
        add_hit(ctx, node,
                "This code uses `instanceof` with an Effect Schema type. `Schema.is` is the schema-aware runtime "
                "check for this case. effect(instanceOfSchema)",
                377042);
    }
}
static const char* lazy_effect_like_kind(Checker::Checker* c, Checker::Type* t) {
    if (!t) return nullptr;
    auto sigs = c->get_signatures_of_type(t, Checker::SignatureKindCall);
    if (len(sigs) != 1) return nullptr;
    auto sig = sigs[0];
    if (!sig || len(sig->type_parameters()) != 0) return nullptr;
    if (len(sig->parameters) != 0) return nullptr;
    auto rt = c->get_return_type_of_signature(sig);
    EffectParts parts;
    LayerParts lp;
    if (strict_effect_type(c, rt, parts)) return "Effect";
    if (layer_type(c, rt, lp)) return "Layer";
    if (is_stream_type(c, rt)) return "Stream";
    return nullptr;
}
static void lazy_effect_hit(RuleContext& ctx, Ast::Node* name_node, Str subject, const char* kind) {
    Str m = subject + sstr(" returns a lazy ") + sstr(kind) + sstr(". ") + sstr(kind) +
            sstr(" is already lazy, so wrapping it in a zero-argument function adds unnecessary indirection. "
                 "effect(lazyEffect)");
    add_hit(ctx, name_node, m, 377091);
}
static void lazy_effect_exported_decl(RuleContext& ctx, Ast::Node* name) {
    if (!name || name->kind != Ast::KindIdentifier) return;
    auto t = type_at_node(ctx.c, name);
    auto kind = lazy_effect_like_kind(ctx.c, t);
    if (!kind) return;
    lazy_effect_hit(ctx, name, Str("Exported declaration '") + name->text() + "'", kind);
}
static void rule_lazyEffect(RuleContext& ctx) {
    if (!is_effect_v4(ctx.c)) return;
    for (auto stmt : ctx.sf->statements->nodes) {
        if (!stmt) continue;
        if (Ast::has_syntactic_modifier(stmt, Ast::ModifierFlagsExport)) {
            if (stmt->kind == Ast::KindFunctionDeclaration) {
                auto fd = stmt->as_function_declaration();
                if (fd->BodyBase::body && fd->name()) lazy_effect_exported_decl(ctx, fd->name());
            } else if (stmt->kind == Ast::KindVariableStatement) {
                auto vs = stmt->as_variable_statement();
                if (vs->declaration_list && vs->declaration_list->kind == Ast::KindVariableDeclarationList) {
                    for (auto decl : vs->declaration_list->as_variable_declaration_list()->declarations->nodes)
                        if (decl && decl->kind == Ast::KindVariableDeclaration)
                            lazy_effect_exported_decl(ctx, decl->name());
                }
            }
        }
        if (stmt->kind == Ast::KindInterfaceDeclaration &&
            Ast::has_syntactic_modifier(stmt, Ast::ModifierFlagsExport)) {
            auto iface = stmt->as_interface_declaration();
            if (!iface->name() || !iface->members) continue;
            for (auto member : iface->members->nodes) {
                if (!member) continue;
                if (member->kind != Ast::KindPropertySignature && member->kind != Ast::KindMethodSignature) continue;
                auto mname = member->name();
                if (!mname) continue;
                auto t = type_at_node(ctx.c, mname);
                auto kind = lazy_effect_like_kind(ctx.c, t);
                if (!kind) continue;
                Str subject = Str("Interface '") + iface->name()->text() + "' member '" +
                              Scanner::get_text_of_node(mname) + "'";
                lazy_effect_hit(ctx, mname, subject, kind);
            }
        }
        if (stmt->kind == Ast::KindClassDeclaration) {
            Ast::Node* self = nullptr;
            Ast::Node* cname = nullptr;
            Ast::Node* key = nullptr;
            if (!match_context_service_class(ctx.c, stmt, self, cname, key) || !cname) continue;
            auto class_sym = ctx.c->get_symbol_at_location(cname);
            auto class_type = class_sym ? ctx.c->get_type_of_symbol(class_sym) : nullptr;
            ServiceParts svc{};
            if (!class_type || !service_type(ctx.c, class_type, svc)) continue;
            for (auto prop : ctx.c->get_properties_of_type(svc.shape)) {
                auto pt = ctx.c->get_type_of_symbol(prop);
                auto kind = lazy_effect_like_kind(ctx.c, pt);
                if (!kind) continue;
                Str subject = Str("Service '") + cname->text() + "' member '" + prop->name() + "'";
                lazy_effect_hit(ctx, cname, subject, kind);
            }
        }
    }
}
static void rule_errorPayloadShadowsName(RuleContext& ctx) {
    for (auto node : collect_nodes(ctx.sf)) {
        if (node->kind != Ast::KindClassDeclaration && node->kind != Ast::KindClassExpression) continue;
        auto elems = Ast::get_heritage_elements(node, Ast::KindExtendsKeyword);
        if (!len(elems)) continue;
        auto el = elems[0];
        if (!el || el->kind != Ast::KindExpressionWithTypeArguments) continue;
        auto ewa = el->as_expression_with_type_arguments();
        // A declared constructor body replaces the generated payload constructor.
        bool has_ctor_body = false;
        for (auto m : node->members()) {
            if (m && m->kind == Ast::KindConstructor && m->body()) {
                has_ctor_body = true;
                break;
            }
        }
        if (has_ctor_body) continue;
        // Subclassing a concrete error class does not introduce a new payload.
        auto base_sym = ewa->expression ? ctx.c->get_symbol_at_location(ewa->expression) : nullptr;
        base_sym = alias_target_of(ctx.c, base_sym);
        if (base_sym && (base_sym->flags() & Ast::SymbolFlagsClass)) continue;
        auto name_node = node->name();
        auto class_sym = name_node ? ctx.c->get_symbol_at_location(name_node) : nullptr;
        if (!class_sym && node->kind == Ast::KindClassExpression)
            class_sym = node->as_class_expression()->Ast::DeclarationBase::symbol;
        if (!class_sym) class_sym = ctx.c->get_symbol_at_location(node);
        if (!class_sym) continue;
        auto instance_t = ctx.c->get_declared_type_of_symbol(class_sym);
        if (!instance_t || !ctx.c->get_type_of_property_of_type(instance_t, "~effect/Effect")) continue;
        auto class_t = ctx.c->get_type_of_symbol(class_sym);
        Ast::Symbol* name_prop = nullptr;
        auto sigs = ctx.c->get_signatures_of_type(class_t, Checker::SignatureKindConstruct);
        for (auto sig : sigs) {
            if (!sig || len(sig->parameters) == 0) continue;
            auto payload_t = ctx.c->get_type_at_position(sig, 0);
            if (!payload_t) continue;
            for (auto payload : union_members(payload_t)) {
                auto prop = ctx.c->get_property_of_type(payload, "name");
                if (prop) { name_prop = prop; break; }
            }
            if (name_prop) break;
        }
        if (!name_prop) continue;
        // Compute the error's own name tag when it is directly identifiable;
        // a payload name whose literal type equals that tag does not shadow it.
        auto error_name = [&]() -> Str {
            Ast::Node* expr = skip_parens(ewa->expression);
            if (!expr) return {};
            if (expr->kind == Ast::KindCallExpression) {
                auto c0 = expr->as_call_expression();
                // Data.TaggedError("Tag")
                if (is_effect_module_api(ctx.c, c0->expression, "Data", "TaggedError") && c0->arguments &&
                    len(c0->arguments->nodes) >= 1 && Ast::is_string_literal(c0->arguments->nodes[0]))
                    return c0->arguments->nodes[0]->text();
                // Schema.<Kind><Self>()("Tag", fields)
                auto inner = skip_parens(c0->expression);
                if (inner && inner->kind == Ast::KindCallExpression) {
                    auto ic = inner->as_call_expression();
                    bool tagged = is_effect_module_api(ctx.c, ic->expression, "Schema", "TaggedError");
                    bool plain = is_effect_module_api(ctx.c, ic->expression, "Schema", "Error");
                    if (tagged) {
                        if (ic->arguments && len(ic->arguments->nodes) >= 1 &&
                            Ast::is_string_literal(ic->arguments->nodes[0]))
                            return ic->arguments->nodes[0]->text();
                        if (c0->arguments && len(c0->arguments->nodes) >= 1 &&
                            Ast::is_string_literal(c0->arguments->nodes[0]))
                            return c0->arguments->nodes[0]->text();
                    } else if (plain) {
                        if (ic->arguments && len(ic->arguments->nodes) >= 1 &&
                            Ast::is_string_literal(ic->arguments->nodes[0]))
                            return ic->arguments->nodes[0]->text();
                    }
                }
            }
            return {};
        }();
        if (error_name.n) {
            auto prop_t = ctx.c->get_type_of_symbol(name_prop);
            prop_t = prop_t ? ctx.c->get_non_nullable_type(prop_t) : nullptr;
            if (prop_t && (prop_t->flags() & Checker::TypeFlagsStringLiteral)) {
                auto lit = prop_t->as_literal_type();
                if (lit && lit->value.is<Str>() && as<Str>(lit->value) == error_name) continue;
            }
        }
        add_hit(ctx, ewa->expression,
                "The payload field `name` shadows this error's own `name`, so logs and `String(error)` "
                "show the field value instead of the error type. Consider renaming it. "
                "effect(errorPayloadShadowsName)",
                377145);
    }
}

static Str stability_module_name(Str file) {
    int nm = Strings::last_index(file, "/node_modules/");
    if (nm < 0) return {};
    Str rest = file.from(nm + 14);
    int slash = Strings::index_byte(rest, '/');
    if (slash < 0) return {};
    Str pkg = rest.to(slash);
    Str after = rest.from(slash + 1);
    if (Strings::has_prefix(pkg, "@")) {
        int s2 = Strings::index_byte(after, '/');
        if (s2 < 0) return {};
        pkg = rest.to(slash + 1 + s2);
        after = after.from(s2 + 1);
    }
    static const char* prefixes[] = {"dist/dts/", "dist/esm/", "dist/cjs/", "src/", "dist/"};
    for (auto p : prefixes) {
        Str ps = sstr(p);
        if (Strings::has_prefix(after, ps)) { after = after.from(ps.n); break; }
    }
    static const char* exts[] = {".d.ts", ".d.mts", ".d.cts", ".ts", ".mts", ".cts", ".tsx", ".js", ".mjs", ".cjs", ".jsx"};
    for (auto e : exts) {
        Str es = sstr(e);
        if (Strings::has_suffix(after, es)) { after = after.to(after.n - es.n); break; }
    }
    int last_slash = Strings::last_index_byte(after, '/');
    Str base = last_slash >= 0 ? after.from(last_slash + 1) : after;
    if (base == "index") after = last_slash >= 0 ? after.to(last_slash) : Str{};
    if (!after.n) return pkg;
    return pkg + Str("/") + after;
}
static Ast::Node* enclosing_variable_statement_of(Ast::Node* decl) {
    if (!decl || decl->kind != Ast::KindVariableDeclaration) return nullptr;
    auto list = decl->parent;
    if (!list || list->kind != Ast::KindVariableDeclarationList) return nullptr;
    auto stmt = list->parent;
    if (!stmt || stmt->kind != Ast::KindVariableStatement) return nullptr;
    return stmt;
}
static bool jsdoc_stability_value(Ast::Node* node, Str& out) {
    if (!node) return false;
    for (auto doc : node->jsdoc(nullptr)) {
        if (!doc || doc->kind != Ast::KindJSDoc) continue;
        auto tags = doc->as_jsdoc()->tags;
        if (!tags) continue;
        for (auto tag : tags->nodes) {
            if (!tag || tag->kind != Ast::KindJSDocUnknownTag) continue;
            auto ut = tag->as_jsdoc_unknown_tag();
            auto tn = ut->tag_name;
            if (!tn || tn->text() != "stability") continue;
            if (!ut->comment || len(ut->comment->nodes) == 0) continue;
            auto first = ut->comment->nodes[0];
            if (!first || first->kind != Ast::KindJSDocText) continue;
            Str v = Strings::trim_space(Strings::join(first->as_jsdoc_text()->text_, ""));
            if (v == "stable" || v == "unstable" || v == "experimental") {
                out = v;
                return true;
            }
        }
    }
    return false;
}
static bool jsdoc_has_tag(Ast::Node* node, const char* name) {
    if (!node) return false;
    for (auto doc : node->jsdoc(nullptr)) {
        if (!doc || doc->kind != Ast::KindJSDoc) continue;
        auto tags = doc->as_jsdoc()->tags;
        if (!tags) continue;
        for (auto tag : tags->nodes) {
            if (!tag || tag->kind != Ast::KindJSDocUnknownTag) continue;
            auto tn = tag->as_jsdoc_unknown_tag()->tag_name;
            if (tn && tn->text() == Str(name, int(strlen(name)))) return true;
        }
    }
    return false;
}
static Str declaration_stability_tag(Ast::SourceFile* sf, Ast::Node* decl) {
    if (!sf || !decl) return {};
    switch (decl->kind) {
        case Ast::KindSourceFile:
        case Ast::KindImportSpecifier:
        case Ast::KindNamespaceImport:
        case Ast::KindImportClause:
        case Ast::KindNamedImports:
        case Ast::KindNamedExports:
            return {};
        default: break;
    }
    Str v{};
    if (jsdoc_stability_value(decl, v)) return v;
    if (auto stmt = enclosing_variable_statement_of(decl))
        if (jsdoc_stability_value(stmt, v)) return v;
    return {};
}
static Str declaration_stability_tag_full(Ast::SourceFile* sf, Ast::Node* decl) {
    return declaration_stability_tag(sf, decl);
}
struct StabilityInfo {
    Str tag{};
    Ast::Node* decl{};
};
static bool symbol_has_alias_declaration(Ast::Symbol* sym) {
    if (!sym) return false;
    for (auto d : sym->declarations())
        if (d && Ast::is_alias_symbol_declaration(d)) return true;
    return false;
}
static StabilityInfo declared_stability_of_symbol(Checker::Checker* c, Ast::Symbol* sym) {
    StabilityInfo out{};
    Collections::Set<Ast::Symbol*> seen{};
    while (sym) {
        if (seen.has(sym)) break;
        seen.add(sym);
        for (auto d : sym->declarations()) {
            auto f = Ast::get_source_file_of_node(d);
            auto tag = declaration_stability_tag_full(f, d);
            if (tag.n) return StabilityInfo{tag, d};
        }
        if (!(sym->flags() & Ast::SymbolFlagsAlias)) break;
        if (!symbol_has_alias_declaration(sym)) break;
        Ast::Symbol* next = c->get_immediate_aliased_symbol(sym);
        if (!next || next == sym) break;
        sym = next;
    }
    return out;
}
static StabilityInfo stability_of_declaration(Ast::Node* decl) {
    if (!decl) return {};
    auto f = Ast::get_source_file_of_node(decl);
    auto tag = declaration_stability_tag_full(f, decl);
    return StabilityInfo{tag, tag.n ? decl : nullptr};
}
static Ast::Symbol* module_export_symbol(Checker::Checker* c, Ast::Symbol* module_symbol, Str name) {
    if (!module_symbol || !name.n) return nullptr;
    auto* exports = c->get_exports_of_module(module_symbol);
    if (!exports) return nullptr;
    return exports->get(name);
}
static Ast::Symbol* stability_resolve_alias(Checker::Checker* c, Ast::Symbol* sym) {
    Collections::Set<Ast::Symbol*> seen{};
    while (sym && (sym->flags() & Ast::SymbolFlagsAlias)) {
        if (seen.has(sym)) return nullptr;
        seen.add(sym);
        if (!symbol_has_alias_declaration(sym)) return nullptr;
        Ast::Symbol* next = c->get_immediate_aliased_symbol(sym);
        if (!next || next == sym) break;
        sym = next;
    }
    return sym;
}
static Ast::Symbol* stability_owning_export(Checker::Checker* c, Ast::Node* declaration, Ast::Symbol* module_symbol) {
    for (auto node = declaration->parent; node; node = node->parent) {
        auto sym = c->get_symbol_of_declaration(node);
        if (!sym) continue;
        if (auto ex = sym->export_symbol()) sym = ex;
        if (module_export_symbol(c, module_symbol, sym->name()) == sym) return sym;
    }
    return nullptr;
}
static void stability_api_decision(Checker::Checker* c, Ast::Node* declaration, Slice<Str> allowed,
                                   bool& allowed_out, Str& api_name_out) {
    allowed_out = false;
    api_name_out = {};
    if (!declaration) return;
    auto sf = Ast::get_source_file_of_node(declaration);
    if (!sf) return;
    Str mod = stability_module_name(sf->file_name());
    if (!mod.n) return;
    auto module_symbol = c->get_symbol_of_declaration(sf->as_node());
    auto symbol = c->get_symbol_of_declaration(declaration);
    if (symbol) {
        if (auto ex = symbol->export_symbol()) symbol = ex;
    }
    if (module_symbol && !(symbol && module_export_symbol(c, module_symbol, symbol->name()) == symbol)) {
        if (auto owner = stability_owning_export(c, declaration, module_symbol)) symbol = owner;
    }
    api_name_out = mod;
    if (module_symbol && symbol && module_export_symbol(c, module_symbol, symbol->name()) == symbol)
        api_name_out = api_name_out + Str("#") + symbol->name();
    for (auto entry : allowed) {
        int hash = Strings::index_byte(entry, '#');
        Str m = hash >= 0 ? entry.to(hash) : entry;
        Str mem = hash >= 0 ? entry.from(hash + 1) : Str{};
        if (hash < 0) {
            if (m.n && (mod == m || Strings::has_prefix(mod, m + Str("/")))) {
                allowed_out = true;
                break;
            }
        } else if (mem.n && m == mod && module_symbol && symbol) {
            auto exported = module_export_symbol(c, module_symbol, mem);
            if (exported &&
                (exported == symbol ||
                 same_symbol(c, stability_resolve_alias(c, exported), stability_resolve_alias(c, symbol)))) {
                allowed_out = true;
                break;
            }
        }
    }
}
static bool symbol_has_declaration(Ast::Symbol* sym, Ast::Node* decl) {
    if (!sym || !decl) return false;
    for (auto d : sym->declarations())
        if (d == decl) return true;
    return false;
}
static Ast::Symbol* stability_constant_alias_symbol(Checker::Checker* c, Ast::Symbol* sym) {
    Collections::Set<Ast::Symbol*> seen{};
    while (sym) {
        if (seen.has(sym)) return sym;
        seen.add(sym);
        auto decl = sym->value_declaration();
        if (!decl || decl->kind != Ast::KindVariableDeclaration || !decl->parent ||
            decl->parent->kind != Ast::KindVariableDeclarationList ||
            !(decl->parent->flags & Ast::NodeFlagsConst))
            return sym;
        auto init = decl->as_variable_declaration()->initializer;
        if (!init) return sym;
        auto next = c->get_symbol_at_location(skip_parens(init));
        if (!next) return sym;
        if (next->flags() & Ast::SymbolFlagsAlias) {
            auto r = stability_resolve_alias(c, next);
            if (!r) return sym;
            next = r;
        }
        sym = next;
    }
    return nullptr;
}
static Ast::Symbol* reference_symbol_at_node(Checker::Checker* c, Ast::Node* node);
static bool stability_report_stability(RuleContext& ctx, Ast::Node* range_node, Str fallback_name, StabilityInfo info,
                                      int mode) {
    if (!info.tag.n) return false;
    Str wanted = sstr(mode == 1 ? "experimental" : "unstable");
    if (info.tag != wanted) return false;
    Slice<Str>& allowed = mode == 1 ? ctx.opts->allowed_experimental : ctx.opts->allowed_unstable;
    bool allowed_here = false;
    Str api_name{};
    stability_api_decision(ctx.c, info.decl, allowed, allowed_here, api_name);
    if (allowed_here) return false;
    Str name = api_name.n ? api_name : fallback_name;
    Str msg = mode == 1
                  ? Str("`") + name + "` is an experimental API. effect(experimentalApiUsage)"
                  : Str("`") + name +
                        "` is an unstable API. Breaking changes may happen between versions. "
                        "effect(unstableApiUsage)";
    add_hit(ctx, range_node, msg, mode == 1 ? 377135 : 377136);
    return true;
}
static Ast::Node* st_containing_call(Ast::Node* node) {
    auto current = node;
    while (current && current->parent) {
        auto parent = current->parent;
        bool call_like =
            parent->kind == Ast::KindCallExpression || parent->kind == Ast::KindNewExpression ||
            parent->kind == Ast::KindTaggedTemplateExpression || parent->kind == Ast::KindDecorator ||
            Ast::is_jsx_opening_like_element(parent) || Ast::is_binary_expression(parent);
        if (!call_like) {
            current = parent;
            continue;
        }
        if ((parent->kind == Ast::KindCallExpression || parent->kind == Ast::KindNewExpression) &&
            current != parent->expression())
            return parent;
        if (parent->kind == Ast::KindTaggedTemplateExpression &&
            current != parent->as_tagged_template_expression()->tag)
            return parent;
        return nullptr;
    }
    return nullptr;
}
static bool st_containing_call_argument(Checker::Checker* c, Ast::Node* node, Ast::Node*& call_out,
                                        Slice<Ast::Node*>& args_out, int& index_out) {
    auto call = st_containing_call(node);
    if (!call) return false;
    auto arguments = c->get_effective_call_arguments(call);
    auto argument = Ast::find_ancestor(node, [&](Ast::Node* n) {
        return n == call || Slices::contains(arguments, n);
    });
    if (!argument) return false;
    int index = -1;
    for (int i = 0; i < len(arguments); ++i)
        if (arguments[i] == argument) {
            index = i;
            break;
        }
    if (index < 0) return false;
    for (int i = 0; i <= index; ++i)
        if (Ast::is_spread_element(arguments[i])) return false;
    call_out = call;
    args_out = arguments;
    index_out = index;
    return true;
}
struct StInferenceReplayLevel {
    Ast::Node* call{};
    Checker::Signature* target{};
    Slice<Ast::Node*> arguments{};
    int index{};
    Checker::Type* this_type{};
    Slice<Checker::Type*> argument_types{};
    Checker::Type* fixed{};
};
static void st_inference_replay_levels(Checker::Checker* c, Ast::Node* node, Slice<StInferenceReplayLevel>& out) {
    auto current = node;
    for (;;) {
        Ast::Node* call{};
        Slice<Ast::Node*> arguments{};
        int index = -1;
        if (!st_containing_call_argument(c, current, call, arguments, index)) return;
        auto sig = c->get_resolved_signature(call, nullptr, Checker::CheckModeNormal);
        if (!sig) return;
        auto target = sig->target;
        if (!target) return;
        auto type_parameters = target->type_parameters();
        if (len(type_parameters) == 0) return;
        if (len(call->type_arguments()) != 0) {
            StInferenceReplayLevel lvl;
            lvl.arguments = arguments;
            lvl.index = index;
            lvl.fixed = c->get_type_at_position(sig, index);
            out.push(lvl);
            return;
        }
        Checker::Type* this_type{};
        if (c->get_this_type_of_signature(target)) {
            auto this_argument = c->get_this_argument_of_call(call);
            this_type = c->get_this_argument_type(this_argument);
        }
        auto argument_types = make_slice<Checker::Type*>(len(arguments));
        for (int i = 0; i < len(arguments); ++i) {
            auto other = arguments[i];
            if (i != index && other && other->kind != Ast::KindOmittedExpression)
                argument_types[i] = c->check_expression_cached(other);
        }
        StInferenceReplayLevel lvl;
        lvl.call = call;
        lvl.target = target;
        lvl.arguments = arguments;
        lvl.index = index;
        lvl.this_type = this_type;
        lvl.argument_types = argument_types;
        out.push(lvl);
        current = call;
    }
}
static Checker::Type* st_argument_type_without_own_inferences(Checker::Checker* c, StInferenceReplayLevel& level) {
    if (level.fixed) return level.fixed;
    auto target = level.target;
    auto call = level.call;
    if (!target || !call) return nullptr;
    auto type_parameters = target->type_parameters();
    auto context = c->new_inference_context(type_parameters, target, Checker::InferenceFlagsNone, nullptr);
    auto inferences = context->inferences;
    bool skip_binding_patterns = true;
    for (auto tp : type_parameters)
        if (!c->get_default_from_type_parameter(tp)) {
            skip_binding_patterns = false;
            break;
        }
    auto context_flags =
        skip_binding_patterns ? Checker::ContextFlagsSkipBindingPatterns : Checker::ContextFlagsNone;
    if (auto contextual_type = c->get_contextual_type(call, context_flags)) {
        bool from_binding_pattern = false;
        if (!skip_binding_patterns)
            from_binding_pattern =
                c->get_contextual_type(call, Checker::ContextFlagsSkipBindingPatterns) != contextual_type;
        if (!from_binding_pattern) {
            auto source = contextual_type;
            if (auto contextual_signature = c->get_single_call_signature(contextual_type);
                contextual_signature && len(contextual_signature->type_parameters()) != 0) {
                auto instantiation = c->get_signature_instantiation_without_filling_in_type_arguments(
                    contextual_signature, contextual_signature->type_parameters());
                source = c->get_or_create_type_from_signature(instantiation);
            }
            auto return_type = c->get_return_type_of_signature(target);
            c->infer_types(inferences, source, return_type, Checker::InferencePriorityReturnType, false);
        }
    }
    if (level.this_type) {
        auto target_this_type = c->get_this_type_of_signature(target);
        c->infer_types(inferences, level.this_type, target_this_type, Checker::InferencePriorityNone, false);
    }
    for (int i = 0; i < len(level.argument_types); ++i) {
        auto argument_type = level.argument_types[i];
        if (!argument_type) continue;
        auto parameter_type = c->get_type_at_position(target, i);
        c->infer_types(inferences, argument_type, parameter_type, Checker::InferencePriorityNone, false);
    }
    auto parameter_type = c->get_type_at_position(target, level.index);
    auto mapper = c->get_mapper_from_context(context);
    return c->instantiate_type(parameter_type, mapper);
}
static Checker::Type* st_object_literal_constraint_contextual_type(Checker::Checker* c, Ast::Node* object_literal) {
    Slice<StInferenceReplayLevel> levels{};
    st_inference_replay_levels(c, object_literal, levels);
    if (len(levels) == 0) return nullptr;
    int pushed = 0;
    bool failed = false;
    for (int i = len(levels) - 1; i >= 0; --i) {
        auto argument_type = st_argument_type_without_own_inferences(c, levels[i]);
        if (!argument_type) {
            failed = true;
            break;
        }
        c->push_contextual_type(levels[i].arguments[levels[i].index], argument_type, false);
        ++pushed;
    }
    Checker::Type* result = nullptr;
    if (!failed) result = c->get_contextual_type(object_literal, Checker::ContextFlagsNone);
    for (int i = 0; i < pushed; ++i) c->pop_contextual_type();
    return result;
}
static Checker::Type* st_object_literal_bare_constraint_contextual_type(Checker::Checker* c, Ast::Node* object_literal) {
    Ast::Node* call{};
    Slice<Ast::Node*> arguments{};
    int index = -1;
    if (!st_containing_call_argument(c, object_literal, call, arguments, index)) return nullptr;
    auto sig = c->get_resolved_signature(call, nullptr, Checker::CheckModeNormal);
    if (!sig) return nullptr;
    auto target = sig->target;
    if (!target) return nullptr;
    auto type_parameters = target->type_parameters();
    if (len(type_parameters) == 0) return nullptr;
    Slice<Checker::Type*> type_arguments{};
    if (sig->mapper) {
        auto type_params = sig->target ? sig->target->type_parameters() : sig->type_parameters();
        if (len(type_params) != 0) {
            type_arguments = make_slice<Checker::Type*>(len(type_params));
            for (int i = 0; i < len(type_params); ++i) type_arguments[i] = sig->mapper->map(type_params[i]);
        }
    }
    if (len(type_arguments) != len(type_parameters)) return nullptr;
    auto inferred = new_type_mapper(type_parameters, type_arguments);
    auto constrained = make_slice<Checker::Type*>(len(type_parameters));
    bool has_constraint = false;
    for (int i = 0; i < len(type_parameters); ++i) {
        auto tp = type_parameters[i];
        if (auto constraint = c->get_constraint_of_type_parameter(tp)) {
            constrained[i] = c->instantiate_type(constraint, inferred);
            has_constraint = true;
        } else {
            constrained[i] = c->unknown_type;
        }
    }
    if (!has_constraint) return nullptr;
    auto parameter_type = c->get_type_at_position(target, index);
    auto argument_type = c->instantiate_type(parameter_type, new_type_mapper(type_parameters, constrained));
    c->push_contextual_type(arguments[index], argument_type, false);
    auto result = c->get_contextual_type(object_literal, Checker::ContextFlagsNone);
    c->pop_contextual_type();
    return result;
}
static void st_collect_contextual_props(Checker::Checker* c, Ast::Node* parent, Str pname, Checker::Type* ctype,
                                        Slice<Ast::Symbol*>& props) {
    props = {};
    auto add_prop = [&](Ast::Symbol* prop) {
        if (!prop) return;
        for (auto q : props)
            if (same_symbol(c, prop, q)) return;
        props.push(prop);
    };
    if (ctype->flags_ & Checker::TypeFlagsUnion) {
        if (auto* discriminated = c->discriminate_contextual_type_by_object_members(parent, ctype))
            ctype = discriminated;
    }
    if (ctype->flags_ & Checker::TypeFlagsUnion) {
        Slice<Checker::Type*> members = ctype->as_union_type()->types_;
        for (auto t : members)
            if (t) add_prop(c->get_property_of_type(t, pname));
    } else {
        add_prop(c->get_property_of_type(ctype, pname));
    }
}
static void stability_check_contextual_object_member(RuleContext& ctx, Ast::Node* node, int mode) {
    if (!Ast::is_object_literal_element(node)) return;
    auto parent = node->parent;
    if (!parent || parent->kind != Ast::KindObjectLiteralExpression) return;
    auto name_node = node->name();
    if (!name_node) return;
    Str pname = Ast::get_text_of_property_name(name_node);
    if (!pname.n) return;
    auto* ctype = ctx.c->get_contextual_type(parent, Checker::ContextFlagsNone);
    if (!ctype) return;
    Slice<Ast::Symbol*> props{};
    st_collect_contextual_props(ctx.c, parent, pname, ctype, props);
    bool has_own = false;
    for (auto prop : props)
        if (prop->value_declaration() == node) {
            has_own = true;
            break;
        }
    if (has_own) {
        for (int attempt = 0; attempt < 2; ++attempt) {
            Checker::Type* ct = attempt == 0 ? st_object_literal_constraint_contextual_type(ctx.c, parent)
                                             : st_object_literal_bare_constraint_contextual_type(ctx.c, parent);
            if (!ct) continue;
            Slice<Ast::Symbol*> candidate{};
            st_collect_contextual_props(ctx.c, parent, pname, ct, candidate);
            bool any_other = false;
            for (auto prop : candidate)
                if (prop->value_declaration() != node) {
                    any_other = true;
                    break;
                }
            if (any_other) {
                props = candidate;
                break;
            }
        }
    }
    for (auto prop : props) {
        if (prop->value_declaration() == node) continue;
        StabilityInfo info = declared_stability_of_symbol(ctx.c, prop);
        if (stability_report_stability(ctx, name_node, pname, info, mode)) break;
    }
}
static void run_stability_api(RuleContext& ctx, int mode) {
    Str wanted = sstr(mode == 1 ? "experimental" : "unstable");
    for (auto node : collect_nodes(ctx.sf)) {
        stability_check_contextual_object_member(ctx, node, mode);
        if (node->kind != Ast::KindIdentifier) continue;
        if (Ast::is_declaration_name_or_import_property_name(node)) continue;
        StabilityInfo info{};
        Ast::Symbol* raw_sym = ctx.c->get_symbol_at_location(node);
        Ast::Node* selected_decl = nullptr;
        Ast::Node* callee = node;
        if (auto p = node->parent; p && p->kind == Ast::KindPropertyAccessExpression &&
                                   p->as_property_access_expression()->name() == node)
            callee = p;
        if (auto p2 = callee->parent; p2 && (p2->kind == Ast::KindCallExpression || p2->kind == Ast::KindNewExpression) &&
                                      ((p2->kind == Ast::KindCallExpression)
                                           ? p2->as_call_expression()->expression
                                           : p2->as_new_expression()->expression) == callee) {
            auto sig = ctx.c->get_resolved_signature(p2, nullptr, Checker::CheckModeNormal);
            if (sig && sig->declaration()) {
                selected_decl = sig->declaration();
                info = stability_of_declaration(selected_decl);
            }
        }
        Ast::Symbol* resolved_sym = reference_symbol_at_node(ctx.c, node);
        if (!selected_decl || (!symbol_has_declaration(raw_sym, selected_decl) &&
                               !symbol_has_declaration(resolved_sym, selected_decl))) {
            if (!info.tag.n) info = declared_stability_of_symbol(ctx.c, raw_sym);
            if (!info.tag.n && resolved_sym && resolved_sym != raw_sym)
                info = declared_stability_of_symbol(ctx.c, resolved_sym);
        }
        if (info.tag != wanted) continue;
        stability_report_stability(ctx, node, node->text(), info, mode);
    }
}
static void rule_unstableApiUsage(RuleContext& ctx) { run_stability_api(ctx, 0); }
static void rule_experimentalApiUsage(RuleContext& ctx) { run_stability_api(ctx, 1); }

// ---------------------------------------------------------------------------
// Piping-flow and lazily evaluated callback helpers shared by the style rules.

enum LazyFlags {
    LZ_NONE = 0,
    LZ_THUNK = 1,
    LZ_ALLOW_TP = 2,
    LZ_ATMOST1 = 4,
    LZ_ATLEAST1 = 8,
    LZ_MULTI = 16,
    LZ_ALLOW_ASYNC = 32,
};
struct LazyFn {
    Ast::Node* node{};
    Ast::Node* expr{};
    Slice<Ast::Node*> params{};
};
static bool statement_has_own_return(Ast::Node* n) {
    if (!n || Ast::is_function_like(n)) return false;
    if (n->kind == Ast::KindReturnStatement) return true;
    bool found = false;
    n->for_each_child([&](Ast::Node* child) -> bool {
        if (statement_has_own_return(child)) {
            found = true;
            return true;
        }
        return false;
    });
    return found;
}
static bool parse_lazy_fn(Ast::Node* node, int flags, LazyFn& out) {
    node = skip_parens(node);
    if (!node || (node->kind != Ast::KindArrowFunction && node->kind != Ast::KindFunctionExpression)) return false;
    if (!(flags & LZ_ALLOW_ASYNC) && (Ast::combined_modifier_flags(node) & Ast::ModifierFlagsAsync)) return false;
    if (node->kind == Ast::KindFunctionExpression && node->as_function_expression()->asterisk_token) return false;
    if (!(flags & LZ_ALLOW_TP) && len(node->type_parameters()) > 0) return false;
    auto params = node->parameters();
    if ((flags & LZ_THUNK) && len(params) > 0) return false;
    if ((flags & LZ_ATMOST1) && len(params) > 1) return false;
    if ((flags & LZ_ATLEAST1) && len(params) == 0) return false;
    auto body = node->body();
    if (!body) return false;
    Ast::Node* expr = nullptr;
    if (body->kind == Ast::KindBlock) {
        auto stmts = body->statements();
        if (!len(stmts)) return false;
        if (!(flags & LZ_MULTI) && len(stmts) != 1) return false;
        auto last = stmts[len(stmts) - 1];
        if (!last || last->kind != Ast::KindReturnStatement) return false;
        if (flags & LZ_MULTI) {
            for (int i = 0; i < len(stmts) - 1; ++i)
                if (statement_has_own_return(stmts[i])) return false;
        }
        expr = last->as_return_statement()->expression;
    } else {
        expr = body;
    }
    if (!expr) return false;
    out = LazyFn{node, expr, params};
    return true;
}
static bool plain_parameter(Ast::Node* p, Ast::Symbol** sym, Str* name) {
    if (!p || p->kind != Ast::KindParameter) return false;
    auto pd = p->as_parameter_declaration();
    if (pd->dot_dot_dot_token || pd->initializer) return false;
    auto nm = pd->name();
    if (!nm || nm->kind != Ast::KindIdentifier) return false;
    if (sym) *sym = nullptr;
    if (name) *name = nm->text();
    return true;
}
static bool plain_parameter_symbol(Checker::Checker* c, Ast::Node* p, Ast::Symbol** sym, Str* name = nullptr) {
    if (!plain_parameter(p, sym, name)) return false;
    auto pd = p->as_parameter_declaration();
    if (sym) *sym = c->get_symbol_at_location(pd->name());
    return true;
}
static bool ignorable_param_list(Slice<Ast::Node*> params) {
    if (!len(params)) return true;
    auto p = params[0];
    if (!p || p->kind != Ast::KindParameter) return false;
    auto pd = p->as_parameter_declaration();
    return plain_parameter(p, nullptr, nullptr);
}
static bool is_effect_package_export(Checker::Checker* c, Ast::Node* node, const char* name) {
    if (!node) return false;
    auto sym = reference_symbol_at_node(c, node);
    if (!sym || sym->name() != sstr(name)) return false;
    for (auto d : sym->declarations()) {
        auto f = Ast::get_source_file_of_node(d);
        if (f && effect_file_class(f).effect_pkg) return true;
    }
    return false;
}
static bool is_effect_pipe_namespace_export(Checker::Checker* c, Ast::Node* node) {
    if (!node) return false;
    if (node->kind == Ast::KindIdentifier) return is_effect_package_export(c, node, "pipe");
    if (node->kind != Ast::KindPropertyAccessExpression) return false;
    auto pa = node->as_property_access_expression();
    if (!pa->name() || pa->name()->text() != sstr("pipe")) return false;
    auto base = skip_parens(pa->expression);
    auto base_sym = base ? c->get_symbol_at_location(base) : nullptr;
    auto base_target = base_sym ? alias_target_of(c, base_sym) : nullptr;
    if (!base_target || !(base_target->flags() & (Ast::SymbolFlagsModule | Ast::SymbolFlagsNamespace)))
        return false;
    return is_effect_package_export(c, node, "pipe");
}
static bool is_effect_module_api_uncached(Checker::Checker* c, Ast::Node* node, const char* module, const char* api) {
    if (!node) return false;
    node = skip_parens(node);
    if (!node) return false;
    auto target = reference_symbol_at_node(c, node);
    if (!target) return false;
    Str mod = sstr(module);
    Str api_name{api, int(strlen(api))};
    for (auto d : target->declarations()) {
        auto f = Ast::get_source_file_of_node(d);
        if (!is_effect_module_file(f, mod)) continue;
        if (target->name() == api_name) return true;
        // A renamed export carries the public name on its export symbol, which
        // is far cheaper than searching the module's export table.
        if (auto ex = target->export_symbol(); ex && ex->name() == api_name) return true;
        if (!f || !f->Ast::DeclarationBase::symbol) continue;
        auto exports = c->get_exports_of_module(f->Ast::DeclarationBase::symbol);
        if (!exports) continue;
        auto exported = c->get_symbol(exports, sstr(api), Ast::SymbolFlagsValue);
        auto exported_target = alias_target_of(c, exported);
        if (exported_target && same_symbol(c, exported_target, target)) return true;
    }
    return false;
}
struct ModApiEntry {
    Str module;
    Str api;
    bool result{};
};
// Almost every node is asked about exactly one (module, api) pair, so the first
// answer is stored inline and only nodes asked about a second pair spill into a
// side map. Keeping this path allocation-free matters: the rules ask about
// millions of identifiers per build.
static thread_local HashMap<Ast::Node*, ModApiEntry> g_modapi_first;
static thread_local HashMap<Ast::Node*, Slice<ModApiEntry>> g_modapi_rest;
static thread_local Ast::SourceFile* g_modapi_file;
static thread_local u64 g_modapi_generation;
static void reset_reference_symbol_for_file();
static void reset_data_first_for_file();
static void reset_modapi_for(Ast::SourceFile* sf) {
    u64 generation = g_shared_generation.load(std::memory_order_relaxed);
    if (g_modapi_file == sf && g_modapi_generation == generation) return;
    reset_reference_symbol_for_file();
    reset_data_first_for_file();
    if (g_modapi_first == nullptr) g_modapi_first = make_map<Ast::Node*, ModApiEntry>(256);
    else clear(g_modapi_first);
    if (g_modapi_rest != nullptr) clear(g_modapi_rest);
    g_modapi_file = sf;
    g_modapi_generation = generation;
}
static bool is_effect_module_api(Checker::Checker* c, Ast::Node* node, const char* module, const char* api) {
    if (!node) return false;
    node = skip_parens(node);
    if (!node) return false;
    Str api_name{api, int(strlen(api))};
    if (node->kind == Ast::KindPropertyAccessExpression) {
        auto pa = node->as_property_access_expression();
        if (pa->name() && pa->name()->text() != api_name) return false;
    }
    Str mod{module, int(strlen(module))};
    auto [first, first_ok] = g_modapi_first.find(node);
    if (first_ok) {
        if (first.module == mod && first.api == api_name) return first.result;
        if (g_modapi_rest != nullptr) {
            auto [more, more_ok] = g_modapi_rest.find(node);
            if (more_ok)
                for (auto& entry : more)
                    if (entry.module == mod && entry.api == api_name) return entry.result;
        }
    }
    bool result = is_effect_module_api_uncached(c, node, module, api);
    if (!first_ok) g_modapi_first.set(node, ModApiEntry{mod, api_name, result});
    else {
        if (g_modapi_rest == nullptr) g_modapi_rest = make_map<Ast::Node*, Slice<ModApiEntry>>(64);
        g_modapi_rest.ref(node).push(ModApiEntry{mod, api_name, result});
    }
    return result;
}
static bool is_option_api(Checker::Checker* c, Ast::Node* node, const char* api) {
    return is_effect_module_api(c, node, "Option", api);
}
static bool is_effect_api2(Checker::Checker* c, Ast::Node* node, const char* api) {
    return is_effect_module_api(c, node, "Effect", api);
}
static bool is_function_api(Checker::Checker* c, Ast::Node* node, const char* api) {
    return is_effect_module_api(c, node, "Function", api);
}
static bool direct_effect_function_api(Checker::Checker* c, Ast::Node* node, const char* api) {
    if (!node) return false;
    auto sym = c->get_symbol_at_location(node);
    sym = alias_target_of(c, sym);
    if (!sym) return false;
    bool in_function_module = false;
    for (auto d : sym->declarations()) {
        auto f = Ast::get_source_file_of_node(d);
        if (is_effect_module_file(f, "Function")) {
            in_function_module = true;
            break;
        }
    }
    if (!in_function_module) return false;
    return is_effect_module_api(c, node, "Function", api);
}
static bool is_exit_api(Checker::Checker* c, Ast::Node* node, const char* api) {
    return is_effect_module_api(c, node, "Exit", api);
}
static bool same_identifier_symbol(Checker::Checker* c, Ast::Node* a, Ast::Node* b) {
    if (!a || !b) return false;
    a = skip_parens(a);
    b = skip_parens(b);
    if (!a || !b || a->kind != Ast::KindIdentifier || b->kind != Ast::KindIdentifier) return false;
    auto sa = c->get_symbol_at_location(a);
    auto sb = c->get_symbol_at_location(b);
    return sa && sb && same_symbol(c, sa, sb);
}

struct FlowStep {
    Ast::Node* callee{};
    Ast::Node* call{};
    Ast::Node* raw{};
    Slice<Ast::Node*> args{};
    bool data_first{};
    bool curried{};
};
struct DataFirstEntry {
    u8 state{}; // 1 fresh, 2 yes, 3 no
    Checker::Checker* owner{};
    const char* module{};
    const char* api{};
    int min_args{};
};
static thread_local HashMap<Ast::Node*, DataFirstEntry> g_data_first_api;
static thread_local bool g_data_first_api_ready;
static thread_local u64 g_data_first_api_generation;
// Node-keyed memoization is only meaningful within one file: node pointers from
// other files never repeat. Clearing at the file boundary keeps the tables
// bounded and avoids rehashing one that would otherwise grow to millions of keys.
static void reset_data_first_for_file() {
    if (g_data_first_api_ready && g_data_first_api != nullptr) clear(g_data_first_api);
}
static bool data_first_api(Checker::Checker* c, Ast::Node* callee, const char*& module, const char*& api,
                           int& min_args) {
    if (!callee) return false;
    u64 generation = g_shared_generation.load(std::memory_order_relaxed);
    if (!g_data_first_api_ready || g_data_first_api_generation != generation) {
        if (g_data_first_api == nullptr) g_data_first_api = make_map<Ast::Node*, DataFirstEntry>(256);
        else clear(g_data_first_api);
        g_data_first_api_ready = true;
        g_data_first_api_generation = generation;
    }
    DataFirstEntry& entry = g_data_first_api.ref(callee);
    if (!entry.state || entry.owner != c) {
        entry.owner = c;
        entry.state = 1;
        entry.module = nullptr;
        entry.api = nullptr;
        entry.min_args = 0;
    }
    if (entry.state == 2) {
        module = entry.module;
        api = entry.api;
        min_args = entry.min_args;
        return true;
    }
    if (entry.state == 3) return false;
    static const struct { const char* module; const char* api; int min_args; } table[] = {
        {"Effect", "flatMap", 2}, {"Effect", "andThen", 2}, {"Effect", "map", 2},
        {"Effect", "mapError", 2}, {"Effect", "mapEager", 2}, {"Effect", "mapErrorEager", 2},
        {"Effect", "match", 2}, {"Effect", "matchEffect", 2},
        {"Effect", "matchEager", 2},
        {"Effect", "asSome", 1},
        {"Effect", "as", 2},
        {"Effect", "try", 1}, {"Effect", "tryPromise", 1}, {"Effect", "timeout", 2},
        {"Effect", "tap", 2}, {"Effect", "tapError", 2}, {"Effect", "tapDefect", 2},
        {"Effect", "provideService", 3}, {"Effect", "catchTag", 3}, {"Effect", "catch", 2},
        {"Effect", "catchAll", 2}, {"Effect", "onExit", 2}, {"Option", "match", 2},
    };
    // Most call expressions are not Effect APIs. Only a callee declared inside
    // an effect package can match, and that file check is memoized per source
    // file. The callee's own name cannot be used to reject: a renamed import or
    // a const alias (`import { try as attempt }`, `const t = Effect.try`)
    // resolves to the internal symbol name (`try_`), which is then matched
    // against the module's export table by name below.
    Ast::Symbol* callee_symbol = reference_symbol_at_node(c, callee);
    bool in_effect_package = false;
    if (callee_symbol)
        for (auto d : callee_symbol->declarations())
            if (is_effect_package_file(Ast::get_source_file_of_node(d))) {
                in_effect_package = true;
                break;
            }
    if (!in_effect_package) {
        entry.state = 3;
        return false;
    }
    // The declared name of an exported API is almost always its export name, so
    // the table can be matched against that name directly instead of asking the
    // module export tables about every entry in turn (`try` is the exception:
    // it is declared as `try_`, handled by the slow loop below).
    for (auto& e : table) {
        if (callee_symbol->name() != Str(e.api, int(strlen(e.api)))) continue;
        bool declared_here = false;
        for (auto d : callee_symbol->declarations())
            if (is_effect_module_file(Ast::get_source_file_of_node(d), Str(e.module, int(strlen(e.module))))) {
                declared_here = true;
                break;
            }
        if (!declared_here) continue;
        entry.state = 2;
        entry.module = module = e.module;
        entry.api = api = e.api;
        entry.min_args = min_args = e.min_args;
        return true;
    }
    for (auto& e : table) {
        if (is_effect_module_api(c, callee, e.module, e.api)) {
            entry.state = 2;
            entry.module = module = e.module;
            entry.api = api = e.api;
            entry.min_args = min_args = e.min_args;
            return true;
        }
    }
    entry.state = 3;
    return false;
}
static void append_pipe_step(Ast::Node* arg, Slice<FlowStep>& steps) {
    FlowStep st{};
    st.raw = arg;
    if (arg && arg->kind == Ast::KindParenthesizedExpression) {
        // Parenthesized transformation arguments are opaque to piping-flow
        // matching; they are not treated as recognized steps.
        steps.push(st);
        return;
    }
    auto a = skip_parens(arg);
    if (a && a->kind == Ast::KindCallExpression) {
        st.call = a;
        auto call = a->as_call_expression();
        st.callee = skip_parens(call->expression);
        if (call->arguments) st.args = call->arguments->nodes;
    } else {
        st.callee = a;
    }
    st.data_first = false;
    steps.push(st);
}
static void collect_flow_steps(Checker::Checker* c, Ast::Node* node, Slice<FlowStep>& steps, Ast::Node*& subject,
                               int depth) {
    node = skip_parens(node);
    if (!node || depth > 64) {
        subject = node;
        return;
    }
    if (node->kind == Ast::KindCallExpression) {
        auto call = node->as_call_expression();
        auto callee = call->expression ? skip_parens(call->expression) : nullptr;
        // Direct data-last application: `Option.match(handlers)(option)`.
        if (callee && callee->kind == Ast::KindCallExpression && call->arguments &&
            len(call->arguments->nodes) >= 1) {
            auto inner_call = callee->as_call_expression();
            auto inner_callee = inner_call->expression ? skip_parens(inner_call->expression) : nullptr;
            const char* module = nullptr;
            const char* api = nullptr;
            int min_args = 0;
            if (inner_callee && inner_call->arguments && len(inner_call->arguments->nodes) >= 1 &&
                data_first_api(c, inner_callee, module, api, min_args) &&
                len(inner_call->arguments->nodes) < min_args &&
                inner_call->arguments->nodes[0]->kind != Ast::KindSpreadElement &&
                call->arguments->nodes[0]->kind != Ast::KindSpreadElement) {
                collect_flow_steps(c, call->arguments->nodes[0], steps, subject, depth + 1);
                FlowStep st{};
                st.callee = inner_callee;
                st.call = callee;
                st.raw = node;
                st.args = inner_call->arguments->nodes;
                st.data_first = false;
                st.curried = true;
                steps.push(st);
                return;
            }
        }
        // Effect.fn / Effect.fnUntraced with trailing transformation arguments.
        bool effect_fn_callee = is_effect_api2(c, callee, "fn") || is_effect_api2(c, callee, "fnUntraced") ||
                                is_effect_api2(c, callee, "fnUntracedEager");
        if (!effect_fn_callee && callee && callee->kind == Ast::KindCallExpression) {
            auto inner = callee->as_call_expression();
            auto inner_callee = inner->expression ? skip_parens(inner->expression) : nullptr;
            effect_fn_callee = inner_callee &&
                               (is_effect_api2(c, inner_callee, "fn") || is_effect_api2(c, inner_callee, "fnUntraced") ||
                                is_effect_api2(c, inner_callee, "fnUntracedEager"));
        }
        if (effect_fn_callee && call->arguments && len(call->arguments->nodes) >= 1) {
            auto args = call->arguments->nodes;
            auto first = skip_parens(args[0]);
            if (first && (first->kind == Ast::KindFunctionExpression || first->kind == Ast::KindArrowFunction)) {
                subject = node;
                for (int i = 1; i < len(args); ++i) append_pipe_step(args[i], steps);
                return;
            }
        }
        if (callee && callee->kind == Ast::KindPropertyAccessExpression) {
            auto pa = callee->as_property_access_expression();
            if (pa->name() && pa->name()->text() == "pipe") {
                auto base = skip_parens(pa->expression);
                auto base_sym = base ? c->get_symbol_at_location(base) : nullptr;
                auto base_target = base_sym ? alias_target_of(c, base_sym) : nullptr;
                bool namespace_pipe = base_target && (base_target->flags() & Ast::SymbolFlagsModule) &&
                                      is_effect_package_export(c, callee, "pipe");
                if (namespace_pipe && call->arguments && len(call->arguments->nodes) >= 1) {
                    auto args = call->arguments->nodes;
                    collect_flow_steps(c, args[0], steps, subject, depth + 1);
                    for (int i = 1; i < len(args); ++i) append_pipe_step(args[i], steps);
                    return;
                }
                if (pa->expression) collect_flow_steps(c, pa->expression, steps, subject, depth + 1);
                else subject = pa->expression;
                if (call->arguments)
                    for (auto arg : call->arguments->nodes) append_pipe_step(arg, steps);
                return;
            }
        }
        if (callee && callee->kind == Ast::KindIdentifier && callee->text() == "pipe" &&
            is_effect_package_export(c, callee, "pipe") && call->arguments && len(call->arguments->nodes) >= 1) {
            auto args = call->arguments->nodes;
            collect_flow_steps(c, args[0], steps, subject, depth + 1);
            for (int i = 1; i < len(args); ++i) append_pipe_step(args[i], steps);
            return;
        }
        const char* module = nullptr;
        const char* api = nullptr;
        int min_args = 0;
        if (callee && call->arguments && data_first_api(c, callee, module, api, min_args) &&
            len(call->arguments->nodes) >= min_args) {
            auto args = call->arguments->nodes;
            if (args[0] && args[0]->kind == Ast::KindSpreadElement) {
                subject = node;
                return;
            }
            collect_flow_steps(c, args[0], steps, subject, depth + 1);
            FlowStep st{};
            st.callee = callee;
            st.call = node;
            st.raw = node;
            st.data_first = true;
            for (int i = 1; i < len(args); ++i) st.args.push(args[i]);
            steps.push(st);
            return;
        }
    }
    subject = node;
}
static bool step_has_explicit_type_args(FlowStep& st) {
    if (st.call && st.call->kind == Ast::KindCallExpression) {
        auto call = st.call->as_call_expression();
        if (call->type_arguments && len(call->type_arguments->nodes) > 0) return true;
    }
    return false;
}
static Slice<FlowStep> flows_at(Checker::Checker* c, Ast::Node* node, Ast::Node*& subject) {
    if (!node) {
        subject = nullptr;
        return {};
    }
    Slice<FlowStep> steps{};
    collect_flow_steps(c, node, steps, subject, 0);
    return steps;
}
static bool node_mentions_step(Ast::Node* node, const char* const* names, int count, int depth = 0) {
    if (!node || depth > 24) return false;
    if (node->kind == Ast::KindIdentifier) {
        Str t = node->text();
        for (int i = 0; i < count; ++i)
            if (t == sstr(names[i])) return true;
    } else if (node->kind == Ast::KindPropertyAccessExpression) {
        auto pa = node->as_property_access_expression();
        if (pa->name()) {
            Str t = pa->name()->text();
            for (int i = 0; i < count; ++i)
                if (t == sstr(names[i])) return true;
        }
    }
    bool found = false;
    node->for_each_child([&](Ast::Node* ch) -> bool {
        if (node_mentions_step(ch, names, count, depth + 1)) {
            found = true;
            return true;
        }
        return false;
    });
    return found;
}
static bool explicit_promise_success_api(Checker::Checker* c, Ast::Node* callee) {
    callee = skip_parens(callee);
    if (callee && callee->kind == Ast::KindCallExpression)
        callee = skip_parens(callee->as_call_expression()->expression);
    static const char* apis[] = {"succeed", "as", "map", "zipWith"};
    for (auto api : apis)
        if (is_effect_api2(c, callee, api)) return true;
    return false;
}
static bool call_explicit_promise_type_args(Checker::Checker* c, Ast::Node* n) {
    n = skip_parens(n);
    if (!n || n->kind != Ast::KindCallExpression) return false;
    auto call = n->as_call_expression();
    if (!call->type_arguments || len(call->type_arguments->nodes) == 0) return false;
    return explicit_promise_success_api(c, call->expression);
}
static bool flow_step_explicit_promise(Checker::Checker* c, FlowStep& st) {
    if (step_has_explicit_type_args(st) && explicit_promise_success_api(c, st.callee)) return true;
    // Parenthesized transformation arguments are opaque to the shared flow
    // collector, but explicit type arguments still annotate the success channel.
    auto raw = skip_parens(st.raw);
    if (raw && raw != st.call && call_explicit_promise_type_args(c, raw)) return true;
    return false;
}
static bool node_is_pipe_call(Checker::Checker* c, Ast::Node* n) {
    n = skip_parens(n);
    if (!n || n->kind != Ast::KindCallExpression) return false;
    auto call = n->as_call_expression();
    auto callee = skip_parens(call->expression);
    if (!callee) return false;
    if (callee->kind == Ast::KindIdentifier && callee->text() == "pipe" &&
        is_effect_package_export(c, callee, "pipe"))
        return true;
    if (callee->kind == Ast::KindPropertyAccessExpression) {
        auto pa = callee->as_property_access_expression();
        if (!pa->name() || pa->name()->text() != "pipe") return false;
        auto base = skip_parens(pa->expression);
        auto base_sym = base ? c->get_symbol_at_location(base) : nullptr;
        auto base_target = base_sym ? alias_target_of(c, base_sym) : nullptr;
        if (base_target && (base_target->flags() & Ast::SymbolFlagsModule) &&
            is_effect_package_export(c, callee, "pipe"))
            return true;
        return base != nullptr;
    }
    return false;
}
static bool has_explicit_promise_success_type_args(Checker::Checker* c, Ast::Node* node) {
    node = skip_parens(node);
    if (!node) return false;
    if (call_explicit_promise_type_args(c, node)) return true;
    if (node->kind != Ast::KindCallExpression) return false;
    Ast::Node* subject = nullptr;
    auto steps = flows_at(c, node, subject);
    if (len(steps) == 0) return false;
    bool pipe_rooted = node_is_pipe_call(c, node);
    int last = len(steps) - 1;
    if (pipe_rooted && call_explicit_promise_type_args(c, subject)) return true;
    for (int i = 0; i < len(steps); ++i) {
        if (!flow_step_explicit_promise(c, steps[i])) continue;
        if (pipe_rooted || i == last) return true;
    }
    return false;
}

static bool is_option_none_call_node(Checker::Checker* c, Ast::Node* node) {
    node = skip_parens(node);
    if (!node || node->kind != Ast::KindCallExpression) return false;
    auto call = node->as_call_expression();
    if (call->arguments && len(call->arguments->nodes) != 0) return false;
    if (call->type_arguments && len(call->type_arguments->nodes) != 0) return false;
    return is_option_api(c, call->expression, "none");
}
static bool is_option_some_call_node(Checker::Checker* c, Ast::Node* node) {
    node = skip_parens(node);
    if (!node || node->kind != Ast::KindCallExpression) return false;
    auto call = node->as_call_expression();
    if (!call->arguments || len(call->arguments->nodes) != 1) return false;
    if (call->arguments->nodes[0]->kind == Ast::KindSpreadElement) return false;
    return is_option_api(c, call->expression, "some");
}
static void prefer_succeed_report(RuleContext& ctx, Ast::Node* callee, const char* replacement) {
    add_hit(ctx, callee,
            Str("`Effect.") + sstr(replacement) +
                "` expresses this Option success value directly. effect(preferSucceedSomeOrNone)",
            377117);
}
static void rule_preferSucceedSomeOrNone(RuleContext& ctx) {
    for (auto node : collect_nodes(ctx.sf)) {
        if (node->kind != Ast::KindCallExpression) continue;
        auto call = node->as_call_expression();
        // Direct nested call: Effect.succeed(Option.none()) / Effect.succeed(Option.some(v)).
        if (is_effect_api2(ctx.c, call->expression, "succeed") &&
            !(call->type_arguments && len(call->type_arguments->nodes) > 0) && call->arguments &&
            len(call->arguments->nodes) == 1) {
            auto arg = call->arguments->nodes[0];
            if (is_option_none_call_node(ctx.c, arg)) prefer_succeed_report(ctx, call->expression, "succeedNone");
            else if (is_option_some_call_node(ctx.c, arg)) prefer_succeed_report(ctx, call->expression, "succeedSome");
        }
        // Pipe flows: Option.none().pipe(Effect.succeed), pipe(1, Option.some, Effect.succeed), ...
        static const char* const flow_names[] = {"pipe", "succeed"};
        if (!node_mentions_step(node, flow_names, 2)) continue;
        Ast::Node* subject = nullptr;
        auto steps = flows_at(ctx.c, node, subject);
        for (int k = 0; k < len(steps); ++k) {
            auto& st = steps[k];
            if (len(st.args) != 0 || step_has_explicit_type_args(st)) continue;
            if (!is_effect_api2(ctx.c, st.callee, "succeed")) continue;
            if (k == 0) {
                if (is_option_none_call_node(ctx.c, subject)) prefer_succeed_report(ctx, st.callee, "succeedNone");
                else if (is_option_some_call_node(ctx.c, subject)) prefer_succeed_report(ctx, st.callee, "succeedSome");
            } else {
                auto& prev = steps[k - 1];
                if (len(prev.args) == 0 && is_option_api(ctx.c, prev.callee, "some"))
                    prefer_succeed_report(ctx, st.callee, "succeedSome");
            }
        }
    }
}


// Option.match handler parsing
static bool step_input_type(Checker::Checker* c, FlowStep* steps, int count, int i, Ast::Node* subject,
                            Checker::Type*& out);
struct OptionHandlers {
    Ast::Node* on_none{};
    Ast::Node* on_some{};
};
static bool parse_option_handlers(Ast::Node* handlers_node, OptionHandlers& out, bool identifiers_only) {
    auto node = skip_parens(handlers_node);
    if (!node || node->kind != Ast::KindObjectLiteralExpression) return false;
    auto obj = node->as_object_literal_expression();
    if (!obj->properties || len(obj->properties->nodes) != 2) return false;
    Ast::Node* on_none = nullptr;
    Ast::Node* on_some = nullptr;
    for (auto prop : obj->properties->nodes) {
        if (!prop || prop->kind != Ast::KindPropertyAssignment) return false;
        auto pa = prop->as_property_assignment();
        auto name = pa->name();
        if (!name || !pa->initializer) return false;
        if (name->kind == Ast::KindComputedPropertyName) return false;
        auto [n, ok] = Ast::try_get_text_of_property_name(name);
        if (!ok) return false;
        (void)identifiers_only;
        if (n == "onNone") {
            if (on_none) return false;
            on_none = pa->initializer;
        } else if (n == "onSome") {
            if (on_some) return false;
            on_some = pa->initializer;
        } else {
            return false;
        }
    }
    if (!on_none || !on_some) return false;
    out = OptionHandlers{on_none, on_some};
    return true;
}
static bool option_match_step(Checker::Checker* c, FlowStep& st) {
    if (len(st.args) != 1 || step_has_explicit_type_args(st)) return false;
    return is_option_api(c, st.callee, "match");
}
static bool try_parse_match_handlers(Checker::Checker* c, FlowStep& st, OptionHandlers& handlers) {
    if (!option_match_step(c, st)) return false;
    return parse_option_handlers(st.args[0], handlers, true);
}
static bool bool_literal_handler(Ast::Node* handler, bool& value_out) {
    if (!handler) return false;
    LazyFn lazy{};
    if (!parse_lazy_fn(handler, LZ_ATMOST1, lazy)) return false;
    if (!ignorable_param_list(lazy.params)) return false;
    auto expr = skip_parens(lazy.expr);
    if (!expr) return false;
    if (expr->kind == Ast::KindTrueKeyword) {
        value_out = true;
        return true;
    }
    if (expr->kind == Ast::KindFalseKeyword) {
        value_out = false;
        return true;
    }
    return false;
}
static bool option_boolean_constant(Checker::Checker* c, Ast::Node* handler, bool& value_out) {
    auto h = skip_parens(handler);
    if (direct_effect_function_api(c, h, "constTrue")) {
        value_out = true;
        return true;
    }
    if (direct_effect_function_api(c, h, "constFalse")) {
        value_out = false;
        return true;
    }
    if (!bool_literal_handler(h, value_out)) return false;
    auto fn = skip_parens(h);
    if (fn && (fn->kind == Ast::KindArrowFunction || fn->kind == Ast::KindFunctionExpression) && fn->type())
        return false;
    return true;
}
static bool returns_wrapped_boolean_literal(Ast::Node* handler) {
    LazyFn lazy{};
    if (!parse_lazy_fn(handler, LZ_ATMOST1 | LZ_MULTI, lazy)) return false;
    auto e = Ast::skip_outer_expressions(lazy.expr, Ast::OEKAll);
    return e && (e->kind == Ast::KindTrueKeyword || e->kind == Ast::KindFalseKeyword);
}
static bool is_identity_callback(Checker::Checker* c, Ast::Node* callback) {
    auto cb = skip_parens(callback);
    if (is_effect_api2(c, cb, "identity")) return true;
    // Effect.identity re-exported from Function module.
    if (is_function_api(c, cb, "identity")) return true;
    LazyFn lazy{};
    if (!parse_lazy_fn(cb, LZ_ATMOST1 | LZ_ATLEAST1, lazy)) return false;
    if (lazy.node->type()) return false;
    auto p = lazy.params[0];
    auto pd = p->as_parameter_declaration();
    if (!plain_parameter(p, nullptr, nullptr) || pd->type || pd->question_token) return false;
    auto returned = skip_parens(lazy.expr);
    return same_identifier_symbol(c, returned, pd->name());
}
static Checker::Type* option_element_type(Checker::Checker* c, Checker::Type* option_type) {
    if (!option_type) return nullptr;
    Slice<Checker::Type*> members = (option_type->flags() & Checker::TypeFlagsUnion)
                                         ? option_type->types()
                                         : slice_of<Checker::Type*>(option_type);
    Checker::Type* some = nullptr;
    for (auto m : members) {
        if (!m) continue;
        auto tag = c->get_type_of_property_of_type(m, "_tag");
        if (!tag || !(tag->flags() & Checker::TypeFlagsStringLiteral)) continue;
        auto lit = tag->as_literal_type();
        if (!lit || !lit->value.is<Str>()) continue;
        if (as<Str>(lit->value) != "Some") continue;
        if (some) return nullptr;
        some = m;
    }
    if (!some) return nullptr;
    return c->get_type_of_property_of_type(some, "value");
}
static bool is_option_exists_predicate(Checker::Checker* c, FlowStep& st, Ast::Node* on_some, Checker::Type* input_t) {
    auto cb = skip_parens(on_some);
    if (cb && (cb->kind == Ast::KindArrowFunction || cb->kind == Ast::KindFunctionExpression)) {
        auto params = cb->parameters();
        if (len(params) > 1) return false;
        if (len(params) == 1) {
            auto p = params[0];
            if (!plain_parameter(p, nullptr, nullptr)) return false;
            auto pd = p->as_parameter_declaration();
            auto param_sym = c->get_symbol_at_location(pd->name());
            auto param_type = c->get_type_of_expression(pd->name());
            // Curried Option.match does not infer an unannotated callback's element type.
            if (st.curried &&
                (!param_type || (param_type->flags() & (Checker::TypeFlagsAny | Checker::TypeFlagsUnknown))))
                return false;
            if (pd->type) {
                auto element_type = option_element_type(c, input_t);
                if (!element_type || !param_type) return false;
                if (!c->is_type_identical_to(param_type, element_type)) return false;
            }
            (void)param_sym;
        }
    }
    auto pred_type = c->get_type_of_expression(on_some);
    if (!pred_type) return false;
    auto sigs = c->get_signatures_of_type(pred_type, Checker::SignatureKindCall);
    if (len(sigs) != 1) return false;
    auto ret = c->get_return_type_of_signature(sigs[0]);
    if (!ret) return false;
    Slice<Checker::Type*> members = (ret->flags() & Checker::TypeFlagsUnion) ? ret->types() : slice_of<Checker::Type*>(ret);
    for (auto m : members)
        if (!m || !(m->flags() & Checker::TypeFlagsBooleanLike)) return false;
    return true;
}

static void rule_optionMatchBooleanToPredicate(RuleContext& ctx) {
    for (auto node : collect_nodes(ctx.sf)) {
        if (node->kind != Ast::KindCallExpression) continue;
        Ast::Node* subject = nullptr;
        auto steps = flows_at(ctx.c, node, subject);
        for (int si = 0; si < len(steps); ++si) {
            auto& st = steps[si];
            if (st.call && st.call->kind == Ast::KindCallExpression) {
                auto tc = st.call->as_call_expression();
                if (tc->type_arguments && len(tc->type_arguments->nodes) > 0) continue;
            }
            OptionHandlers h{};
            if (!try_parse_match_handlers(ctx.c, st, h)) continue;
            bool none_value = false;
            if (!option_boolean_constant(ctx.c, h.on_none, none_value)) continue;
            bool some_value = false;
            bool some_is_constant = option_boolean_constant(ctx.c, h.on_some, some_value);
            const char* combinator = nullptr;
            if (some_is_constant && !none_value && some_value) combinator = "isSome";
            else if (some_is_constant && none_value && !some_value) combinator = "isNone";
            else if (!some_is_constant && !none_value && !returns_wrapped_boolean_literal(h.on_some) &&
                     !is_identity_callback(ctx.c, h.on_some)) {
                Checker::Type* input_t = nullptr;
                step_input_type(ctx.c, steps.p, len(steps), si, subject, input_t);
                if (is_option_exists_predicate(ctx.c, st, h.on_some, input_t)) combinator = "exists";
            }
            if (!combinator) continue;
            Str msg = Str("`Option.") + sstr(combinator) +
                      "` expresses this check more directly than `Option.match` folding to booleans. "
                      "effect(optionMatchBooleanToPredicate)";
            add_hit(ctx, st.callee, msg, 377246);
        }
    }
}

static bool omc_is_undefined_constant(Checker::Checker* c, Ast::Node* n) {
    n = skip_parens(n);
    if (!n) return false;
    if (n->kind == Ast::KindIdentifier && n->text() == "undefined") {
        auto sym = c->get_symbol_at_location(n);
        auto g = c->resolve_name(nullptr, sstr("undefined"), Ast::SymbolFlagsValue, nullptr, false, false);
        return sym && g && same_symbol(c, sym, g);
    }
    if (n->kind == Ast::KindVoidExpression) {
        auto op = skip_parens(n->as_void_expression()->expression);
        return op && op->kind == Ast::KindNumericLiteral && op->text() == "0";
    }
    return false;
}
static bool is_null_thunk(Checker::Checker* c, Ast::Node* node) {
    auto n = skip_parens(node);
    if (direct_effect_function_api(c, n, "constNull")) return true;
    LazyFn lazy{};
    if (!parse_lazy_fn(node, LZ_THUNK, lazy) || lazy.node->type()) return false;
    auto e = skip_parens(lazy.expr);
    return e && e->kind == Ast::KindNullKeyword;
}
static bool is_undefined_thunk(Checker::Checker* c, Ast::Node* node) {
    auto n = skip_parens(node);
    if (direct_effect_function_api(c, n, "constUndefined")) return true;
    LazyFn lazy{};
    if (!parse_lazy_fn(node, LZ_THUNK, lazy) || lazy.node->type()) return false;
    return omc_is_undefined_constant(c, lazy.expr);
}
static bool option_match_to_array_handlers(Checker::Checker* c, Ast::Node* on_none, Ast::Node* on_some) {
    LazyFn some{};
    if (!parse_lazy_fn(on_some, LZ_ATMOST1 | LZ_ATLEAST1, some) || some.node->type()) return false;
    auto p = some.params[0];
    auto pd = p->as_parameter_declaration();
    if (!plain_parameter(p, nullptr, nullptr) || pd->type || pd->question_token) return false;
    auto some_ret = skip_parens(some.expr);
    if (!some_ret || some_ret->kind != Ast::KindArrayLiteralExpression) return false;
    auto some_elems = some_ret->as_array_literal_expression()->elements;
    if (!some_elems || len(some_elems->nodes) != 1) return false;
    auto elem = skip_parens(some_elems->nodes[0]);
    if (!same_identifier_symbol(c, elem, pd->name())) return false;
    LazyFn none{};
    if (!parse_lazy_fn(on_none, LZ_THUNK, none) || none.node->type()) return false;
    auto none_ret = skip_parens(none.expr);
    if (!none_ret || none_ret->kind != Ast::KindArrayLiteralExpression) return false;
    auto none_elems = none_ret->as_array_literal_expression()->elements;
    if (none_elems && len(none_elems->nodes) > 0) return false;
    auto none_t = c->get_type_of_expression(none_ret);
    auto some_t = c->get_type_of_expression(some_ret);
    return none_t && some_t && !Checker::is_tuple_type(none_t) && !Checker::is_tuple_type(some_t);
}

static bool is_effect_succeed_handler(Checker::Checker* c, Ast::Node* handler) {
    auto h = skip_parens(handler);
    if (!h) return false;
    Ast::Node* target = h;
    LazyFn lazy{};
    if (parse_lazy_fn(h, LZ_ATMOST1 | LZ_ATLEAST1, lazy)) {
        if (len(lazy.params) != 1 || !plain_parameter(lazy.params[0], nullptr, nullptr)) return false;
        auto param_sym = c->get_symbol_at_location(lazy.params[0]->as_parameter_declaration()->name());
        if (!param_sym) return false;
        auto same_param = [&](Ast::Node* arg) -> bool {
            arg = skip_parens(arg);
            if (!arg || arg->kind != Ast::KindIdentifier) return false;
            auto arg_sym = c->get_symbol_at_location(arg);
            return arg_sym && same_symbol(c, arg_sym, param_sym);
        };
        auto expr = skip_parens(lazy.expr);
        if (!expr) return false;
        Ast::Node* forwarded = nullptr;
        if (expr->kind == Ast::KindCallExpression) {
            auto call = expr->as_call_expression();
            if (call->type_arguments && len(call->type_arguments->nodes) > 0) return false;
            if (!call->arguments) return false;
            auto args = call->arguments->nodes;
            auto callee = skip_parens(call->expression);
            if (!callee) return false;
            bool is_pipe_method = callee->kind == Ast::KindPropertyAccessExpression &&
                                  callee->as_property_access_expression()->name() &&
                                  callee->as_property_access_expression()->name()->text() == "pipe";
            if (is_pipe_method && len(args) == 1 &&
                same_param(callee->as_property_access_expression()->expression)) {
                // `value.pipe(fn)`
                forwarded = skip_parens(args[0]);
            } else if (len(args) == 2 && same_param(args[0]) &&
                       (is_effect_package_export(c, callee, "pipe") || is_pipe_method)) {
                // `pipe(value, fn)` / `Effect.pipe(value, fn)`
                forwarded = skip_parens(args[1]);
            } else if (len(args) == 1 && !is_pipe_method &&
                       same_param(args[0])) {
                // `fn(value)`
                forwarded = callee;
            }
        }
        if (!forwarded) return false;
        target = forwarded;
    }
    return is_effect_api2(c, target, "succeed");
}
static Ast::Node* analyze_effect_fail_handler(Checker::Checker* c, Ast::Node* handler) {
    LazyFn lazy{};
    if (!parse_lazy_fn(handler, LZ_THUNK, lazy)) return nullptr;
    auto expr = skip_parens(lazy.expr);
    if (!expr || expr->kind != Ast::KindCallExpression) return nullptr;
    auto call = expr->as_call_expression();
    if (!is_effect_api2(c, call->expression, "fail")) return nullptr;
    if (!call->arguments || len(call->arguments->nodes) != 1) return nullptr;
    if (call->type_arguments && len(call->type_arguments->nodes) > 0) return nullptr;
    return call->arguments->nodes[0];
}
static bool is_effect_fail_call(Checker::Checker* c, Ast::Node* node, Ast::Node*& failure_out) {
    auto expr = skip_parens(node);
    if (!expr || expr->kind != Ast::KindCallExpression) return false;
    auto call = expr->as_call_expression();
    if (!is_effect_api2(c, call->expression, "fail")) return false;
    if (!call->arguments || len(call->arguments->nodes) != 1) return false;
    if (call->type_arguments && len(call->type_arguments->nodes) > 0) return false;
    failure_out = call->arguments->nodes[0];
    return true;
}
static void rule_optionMatchToFromOption(RuleContext& ctx) {
    if (!is_effect_v4(ctx.c)) return;
    Str msg = sstr(
        "`Effect.fromOption` expresses this Option-to-Effect conversion more directly than `Option.match` or an "
        "Option tag conditional. effect(optionMatchToFromOption)");
    for (auto node : collect_nodes(ctx.sf)) {
        if (node->kind == Ast::KindCallExpression) {
            Ast::Node* subject = nullptr;
            auto steps = flows_at(ctx.c, node, subject);
            for (auto& st : steps) {
                if (!is_option_api(ctx.c, st.callee, "match")) continue;
                if (len(st.args) != 1) continue;
                OptionHandlers h{};
                if (!parse_option_handlers(st.args[0], h, true)) continue;
                if (!is_effect_succeed_handler(ctx.c, h.on_some)) continue;
                if (!analyze_effect_fail_handler(ctx.c, h.on_none)) continue;
                add_hit(ctx, st.callee, msg, 377118);
            }
        } else if (node->kind == Ast::KindConditionalExpression) {
            auto cond = node->as_conditional_expression();
            auto cond_expr = skip_parens(cond->condition);
            if (!cond_expr || cond_expr->kind != Ast::KindCallExpression) continue;
            auto call = cond_expr->as_call_expression();
            bool some = is_option_api(ctx.c, call->expression, "isSome");
            bool none = is_option_api(ctx.c, call->expression, "isNone");
            if (some == none) continue;
            if (!call->arguments || len(call->arguments->nodes) != 1) continue;
            if (call->type_arguments && len(call->type_arguments->nodes) > 0) continue;
            auto opt_node = skip_parens(call->arguments->nodes[0]);
            if (!opt_node || opt_node->kind != Ast::KindIdentifier) continue;
            auto succeed_node = some ? cond->when_true : cond->when_false;
            auto fail_node = some ? cond->when_false : cond->when_true;
            auto succeed_expr = skip_parens(succeed_node);
            if (!succeed_expr || succeed_expr->kind != Ast::KindCallExpression) continue;
            auto succeed_call = succeed_expr->as_call_expression();
            if (!is_effect_api2(ctx.c, succeed_call->expression, "succeed")) continue;
            if (!succeed_call->arguments || len(succeed_call->arguments->nodes) != 1) continue;
            if (succeed_call->type_arguments && len(succeed_call->type_arguments->nodes) > 0) continue;
            auto value_node = skip_parens(succeed_call->arguments->nodes[0]);
            if (!value_node || value_node->kind != Ast::KindPropertyAccessExpression) continue;
            auto value_pa = value_node->as_property_access_expression();
            if (value_pa->question_dot_token || !value_pa->name() || value_pa->name()->text() != "value") continue;
            if (!same_identifier_symbol(ctx.c, opt_node, value_pa->expression)) continue;
            Ast::Node* failure = nullptr;
            if (!is_effect_fail_call(ctx.c, fail_node, failure)) continue;
            add_hit(ctx, call->expression, msg, 377118);
        }
    }
}

// onExitFailureToOnError
static bool is_effect_void_reference(Checker::Checker* c, Ast::Node* node) {
    return is_effect_api2(c, node, "void");
}
// multipleCatchTag
static bool collect_error_tag_types(Checker::Checker* c, Checker::Type* error_type, Slice<Checker::Type*>& tags) {
    if (!error_type) return false;
    Slice<Checker::Type*> members = (error_type->flags() & Checker::TypeFlagsUnion) ? error_type->types()
                                                                                   : slice_of<Checker::Type*>(error_type);
    for (auto m : members) {
        if (!m || (m->flags() & Checker::TypeFlagsNever)) continue;
        auto tag = c->get_type_of_property_of_type(m, "_tag");
        if (tag) tags.push(tag);
    }
    return true;
}
static bool catch_tag_candidate(Checker::Checker* c, FlowStep& st, Checker::Type*& handled_tag,
                                Slice<Checker::Type*>& introduced) {
    handled_tag = nullptr;
    introduced = {};
    if (!is_effect_package_export(c, st.callee, "catchTag")) return false;
    if (len(st.args) != 2) return false;
    auto tag_arg = Ast::skip_outer_expressions(st.args[0], Ast::OEKAll);
    if (!tag_arg || tag_arg->kind != Ast::KindStringLiteral) return false;
    handled_tag = type_at_node(c, tag_arg);
    if (!handled_tag) return false;
    auto handler_type = type_at_node(c, st.args[1]);
    if (!handler_type) return false;
    auto sigs = c->get_signatures_of_type(handler_type, Checker::SignatureKindCall);
    if (len(sigs) != 1) return false;
    auto ret = c->get_return_type_of_signature(sigs[0]);
    if (!ret) return false;
    EffectParts parts{};
    if (!effect_type(c, ret, parts)) return false;
    if (!collect_error_tag_types(c, parts.e, introduced)) return false;
    return true;
}
static bool overlaps_tags(Checker::Checker* c, Checker::Type* current, Slice<Checker::Type*> previous) {
    if (!current) return false;
    for (auto prior : previous) {
        if (!prior) continue;
        if (c->is_type_assignable_to(current, prior) && c->is_type_assignable_to(prior, current)) return true;
    }
    return false;
}
static void rule_multipleCatchTag(RuleContext& ctx) {
    for (auto node : collect_nodes(ctx.sf)) {
        if (node->kind != Ast::KindCallExpression) continue;
        Ast::Node* subject = nullptr;
        auto steps = flows_at(ctx.c, node, subject);
        Slice<FlowStep*> chain{};
        Slice<Checker::Type*> introduced{};
        auto flush = [&]() {
            if (len(chain) >= 2) {
                Str msg = Str("These ") + Strconv::itoa(len(chain)) +
                          " consecutive `catchTag` transformations can be collapsed into a single `catchTags` call. "
                          "effect(multipleCatchTag)";
                add_hit(ctx, chain[0]->callee, msg, 377092);
            }
            chain = {};
            introduced = {};
        };
        for (auto& st : steps) {
            Checker::Type* handled = nullptr;
            Slice<Checker::Type*> new_tags{};
            if (!catch_tag_candidate(ctx.c, st, handled, new_tags)) {
                flush();
                continue;
            }
            if (overlaps_tags(ctx.c, handled, introduced)) flush();
            chain.push(&st);
            for (auto t : new_tags) introduced.push(t);
        }
        flush();
    }
}

// flatMapMapToZipWith
static bool is_stable_expression_at(Checker::Checker* c, Ast::Node* expression, Ast::Node* location) {
    expression = skip_parens(expression);
    if (!expression || !location) return false;
    switch (expression->kind) {
        case Ast::KindStringLiteral:
        case Ast::KindNumericLiteral:
        case Ast::KindBigIntLiteral:
        case Ast::KindNoSubstitutionTemplateLiteral:
        case Ast::KindTrueKeyword:
        case Ast::KindFalseKeyword:
        case Ast::KindNullKeyword:
            return true;
        case Ast::KindPrefixUnaryExpression: {
            auto u = expression->as_prefix_unary_expression();
            if (u->operator_ != Ast::KindMinusToken || !u->operand) return false;
            return u->operand->kind == Ast::KindNumericLiteral || u->operand->kind == Ast::KindBigIntLiteral;
        }
        case Ast::KindPropertyAccessExpression: {
            auto pa = expression->as_property_access_expression();
            if (!pa->expression || !Ast::is_entity_name_expression(pa->expression)) return false;
            auto enum_sym = c->get_symbol_at_location(pa->expression);
            auto member = pa->name() ? c->get_symbol_at_location(pa->name()) : nullptr;
            if (!enum_sym || !member || !(enum_sym->flags() & Ast::SymbolFlagsEnum) ||
                !(member->flags() & Ast::SymbolFlagsEnumMember))
                return false;
            auto decl = member->value_declaration();
            if (!decl || !Ast::is_enum_member(decl)) return false;
            auto parent = decl->parent;
            if (!parent) return false;
            auto df = Ast::get_source_file_of_node(parent);
            auto lf = Ast::get_source_file_of_node(location);
            return df && df == lf && parent->end() <= location->pos();
        }
        case Ast::KindIdentifier: {
            auto sym = c->get_symbol_at_location(expression);
            if (expression->text() == "undefined")
                return sym && sym == c->resolve_name(nullptr, "undefined", Ast::SymbolFlagsValue, nullptr, false, false);
            if (!sym || !c->is_constant_variable(sym)) return false;
            auto decl = sym->value_declaration();
            if (!decl || decl->kind != Ast::KindVariableDeclaration) return false;
            auto vd = decl->as_variable_declaration();
            if (!vd->initializer && !(Ast::get_combined_node_flags(decl) & Ast::NodeFlagsAmbient)) return false;
            auto df = Ast::get_source_file_of_node(decl);
            auto lf = Ast::get_source_file_of_node(location);
            if (!df || df != lf || decl->end() > location->pos()) return false;
            return c->is_block_scoped_name_declared_before_use(decl, location);
        }
        default: return false;
    }
}
static bool is_declaration_file_module_constant(Checker::Checker* c, Ast::Node* expression) {
    expression = skip_parens(expression);
    if (!expression || expression->kind != Ast::KindPropertyAccessExpression) return false;
    auto pa = expression->as_property_access_expression();
    if (!pa->expression || !Ast::is_entity_name_expression(pa->expression)) return false;
    auto module_sym = c->get_symbol_at_location(pa->expression);
    module_sym = alias_target_of(c, module_sym);
    if (!module_sym || !(module_sym->flags() & (Ast::SymbolFlagsValueModule | Ast::SymbolFlagsNamespaceModule)))
        return false;
    auto member = pa->name() ? alias_target_of(c, c->get_symbol_at_location(pa->name())) : nullptr;
    if (!member || !c->is_constant_variable(member)) return false;
    auto decl = member->value_declaration();
    if (!decl || decl->kind != Ast::KindVariableDeclaration) return false;
    auto sf = Ast::get_source_file_of_node(decl);
    return sf && sf->is_declaration_file;
}
static void collect_binding_symbols(Checker::Checker* c, Ast::Node* node, Slice<Ast::Symbol*>& out) {
    if (!node) return;
    if (node->kind == Ast::KindIdentifier) {
        auto sym = c->get_symbol_at_location(node);
        if (sym) out.push(sym);
        return;
    }
    walk(node, [&](Ast::Node* n) {
        if (n == node) return;
        if (n->kind == Ast::KindIdentifier) {
            auto sym = c->get_symbol_at_location(n);
            if (sym) out.push(sym);
        }
    });
}
static bool is_outer_symbol(Slice<Ast::Symbol*> outs, Ast::Symbol* sym) {
    if (!sym) return false;
    for (auto s : outs)
        if (s == sym) return true;
    return false;
}
// catchToOrElseSucceed
static void rule_catchToOrElseSucceed(RuleContext& ctx) {
    for (auto node : collect_nodes(ctx.sf)) {
        if (node->kind != Ast::KindCallExpression) continue;
        Ast::Node* subject = nullptr;
        auto steps = flows_at(ctx.c, node, subject);
        for (auto& st : steps) {
            const char* method = nullptr;
            if (is_effect_api2(ctx.c, st.callee, "catch")) method = "catch";
            else if (is_effect_api2(ctx.c, st.callee, "catchAll")) method = "catchAll";
            else continue;
            if (len(st.args) < 1) continue;
            LazyFn lazy{};
            if (!parse_lazy_fn(st.args[0], LZ_THUNK, lazy)) continue;
            auto expr = skip_parens(lazy.expr);
            if (!expr || expr->kind != Ast::KindCallExpression) continue;
            auto call = expr->as_call_expression();
            if (!is_effect_api2(ctx.c, call->expression, "succeed")) continue;
            if (!call->arguments || len(call->arguments->nodes) < 1) continue;
            Str msg = Str("`Effect.orElseSucceed` expresses the same recovery more directly than `Effect.") +
                      sstr(method) +
                      "` followed by `Effect.succeed`. effect(catchToOrElseSucceed)";
            add_hit(ctx, st.callee, msg, 377095);
        }
    }
}


// ---------------------------------------------------------------------------
// Additional native style and correctness rules.

static bool step_input_type(Checker::Checker* c, FlowStep* steps, int count, int i, Ast::Node* subject,
                            Checker::Type*& out) {
    out = nullptr;
    if (i == 0) {
        out = subject ? c->get_type_of_expression(subject) : nullptr;
    } else if (i - 1 < count && steps[i - 1].data_first && steps[i - 1].call) {
        out = c->get_type_of_expression(steps[i - 1].call);
    }
    return out != nullptr;
}
static bool type_is_void_like(Checker::Type* t) {
    if (!t) return false;
    if (t->flags() & (Checker::TypeFlagsVoidLike | Checker::TypeFlagsNever)) return true;
    if (t->flags() & Checker::TypeFlagsUnion) {
        auto members = t->types();
        if (!len(members)) return false;
        for (auto m : members)
            if (!type_is_void_like(m)) return false;
        return true;
    }
    return false;
}
static bool is_constant_expr(Ast::Node* n) {
    n = skip_parens(n);
    if (!n) return false;
    switch (n->kind) {
        case Ast::KindStringLiteral:
        case Ast::KindNumericLiteral:
        case Ast::KindBigIntLiteral:
        case Ast::KindNoSubstitutionTemplateLiteral:
        case Ast::KindTrueKeyword:
        case Ast::KindFalseKeyword:
        case Ast::KindNullKeyword:
            return true;
        case Ast::KindIdentifier:
            return n->text() == "undefined";
        case Ast::KindVoidExpression:
            return true;
        default: return false;
    }
}
static bool try_call_is_effect_module(Checker::Checker* c, Ast::Node* callee, const char* module, const char* api) {
    return is_effect_module_api(c, callee, module, api);
}
static void rule_effectTryWithoutCatch(RuleContext& ctx) {
    for (auto node : collect_nodes(ctx.sf)) {
        if (node->kind != Ast::KindCallExpression) continue;
        Ast::Node* subject = nullptr;
        auto steps = flows_at(ctx.c, node, subject);
        for (int i = 0; i < len(steps); ++i) {
            auto& st = steps[i];
            if (len(st.args) != 0) continue;
            const char* api = nullptr;
            if (is_effect_api2(ctx.c, st.callee, "try")) api = "try";
            else if (is_effect_api2(ctx.c, st.callee, "tryPromise")) api = "tryPromise";
            if (!api) continue;
            Checker::Type* input_t = nullptr;
            if (!step_input_type(ctx.c, steps.p, len(steps), i, subject, input_t) || !input_t) continue;
            if (input_t->flags() & Checker::TypeFlagsAny) continue;
            if (len(ctx.c->get_signatures_of_type(input_t, Checker::SignatureKindCall)) == 0) continue;
            Ast::Node* out_node = st.call;
            if (!out_node) out_node = node;
            auto t = ctx.c->get_type_of_expression(out_node);
            EffectParts parts{};
            if (!strict_effect_type(ctx.c, t, parts)) continue;
            Str err = ctx.c->type_to_string(parts.e);
            Str m = Str("Effect.") + sstr(api) +
                    " is called without a `catch` handler, so failures surface as the generic `" + err +
                    "`. The object form `{ try, catch }` maps the cause to a typed, domain-specific error. "
                    "effect(effectTryWithoutCatch)";
            add_hit(ctx, st.callee, m, 377169);
        }
    }
}

static void rule_flatMapIgnoredParamToAndThen(RuleContext& ctx) {
    for (auto node : collect_nodes(ctx.sf)) {
        if (node->kind != Ast::KindCallExpression) continue;
        Ast::Node* subject = nullptr;
        auto steps = flows_at(ctx.c, node, subject);
        for (auto& st : steps) {
            if (!is_effect_api2(ctx.c, st.callee, "flatMap") || len(st.args) != 1) continue;
            LazyFn lazy{};
            if (!parse_lazy_fn(st.args[0], LZ_THUNK, lazy)) continue;
            if (!is_stable_expression_at(ctx.c, lazy.expr, st.callee)) continue;
            Checker::Type* t = ctx.c->get_type_of_expression(lazy.expr);
            EffectParts parts{};
            if (!t || !effect_type(ctx.c, t, parts)) continue;
            add_hit(ctx, st.callee,
                    "`Effect.andThen` expresses this sequencing more directly than `Effect.flatMap` with a "
                    "zero-parameter callback. effect(flatMapIgnoredParamToAndThen)",
                    377132);
        }
    }
}

static void rule_flatMapToMap(RuleContext& ctx) {
    for (auto node : collect_nodes(ctx.sf)) {
        if (node->kind != Ast::KindCallExpression) continue;
        Ast::Node* subject = nullptr;
        auto steps = flows_at(ctx.c, node, subject);
        for (auto& st : steps) {
            if (!is_effect_api2(ctx.c, st.callee, "flatMap") || len(st.args) == 0) continue;
            LazyFn lazy{};
            if (!parse_lazy_fn(st.args[0], LZ_NONE, lazy)) continue;
            auto expr = skip_parens(lazy.expr);
            if (!expr || expr->kind != Ast::KindCallExpression) continue;
            auto call = expr->as_call_expression();
            if (!call->arguments || len(call->arguments->nodes) != 1) continue;
            if (!is_effect_api2(ctx.c, call->expression, "succeed")) continue;
            add_hit(ctx, st.callee,
                    "`Effect.map` expresses this success-value transformation more directly than `Effect.flatMap` "
                    "followed by `Effect.succeed`. effect(flatMapToMap)",
                    377100);
        }
    }
}

static void rule_flatMapToTap(RuleContext& ctx) {
    for (auto node : collect_nodes(ctx.sf)) {
        if (node->kind != Ast::KindCallExpression) continue;
        Ast::Node* subject = nullptr;
        auto steps = flows_at(ctx.c, node, subject);
        for (int si = 0; si < len(steps); ++si) {
            auto& st = steps[si];
            bool flat = is_effect_api2(ctx.c, st.callee, "flatMap");
            bool and_then = !flat && is_effect_api2(ctx.c, st.callee, "andThen");
            if (!flat && !and_then) continue;
            if (len(st.args) != 1 || step_has_explicit_type_args(st)) continue;
            LazyFn cb{};
            if (!parse_lazy_fn(st.args[0], LZ_MULTI | LZ_ATMOST1 | LZ_ATLEAST1, cb)) continue;
            if (cb.node->type()) continue;
            auto p = cb.params[0];
            if (!plain_parameter(p, nullptr, nullptr)) continue;
            auto pd = p->as_parameter_declaration();
            auto ps = ctx.c->get_symbol_at_location(pd->name());
            if (!ps) continue;
            if (len(ps->declarations()) != 1 || ctx.c->is_symbol_assigned(ps)) continue;
            Checker::Type* input_t = nullptr;
            bool curried_call = st.call && st.raw != st.call;
            if (curried_call && pd->type) continue;
            if (step_input_type(ctx.c, steps.p, len(steps), si, subject, input_t)) {
                EffectParts inp{};
                if (!strict_effect_type(ctx.c, input_t, inp)) continue;
                auto param_t = ctx.c->get_type_of_symbol(ps);
                if (param_t && inp.a) {
                    if (!ctx.c->is_type_assignable_to(param_t, inp.a) ||
                        !ctx.c->is_type_assignable_to(inp.a, param_t))
                        continue;
                }
            }
            auto returned = skip_parens(cb.expr);
            if (!returned) continue;
            Ast::Node* ret_subject = nullptr;
            Slice<FlowStep> ret_steps{};
            collect_flow_steps(ctx.c, returned, ret_steps, ret_subject, 0);
            if (!len(ret_steps)) continue;
            auto& terminal = ret_steps[len(ret_steps) - 1];
            if (len(terminal.args) != 1) continue;
            if (ret_subject) {
                auto rt = ctx.c->get_type_of_expression(ret_subject);
                if (rt) {
                    EffectParts rp{};
                    if (!strict_effect_type(ctx.c, rt, rp)) continue;
                }
            }
            Ast::Node* ref = terminal.args[0];
            if (is_effect_api2(ctx.c, terminal.callee, "as")) {
                // ref is the constant re-yield value
            } else if (is_effect_api2(ctx.c, terminal.callee, "map")) {
                LazyFn mapper{};
                if (!parse_lazy_fn(ref, LZ_ATMOST1, mapper)) continue;
                if (len(mapper.params) == 1) {
                    auto mp = mapper.params[0];
                    if (mp->kind != Ast::KindParameter || !plain_parameter(mp, nullptr, nullptr)) continue;
                    if (mp->as_parameter_declaration()->type) continue;
                }
                ref = mapper.expr;
            } else continue;
            ref = skip_parens(ref);
            if (!ref || ref->kind != Ast::KindIdentifier) continue;
            if (!same_symbol(ctx.c, ctx.c->get_symbol_at_location(ref), ps)) continue;
            Str msg = Str("`Effect.tap` expresses this observation more directly than `Effect.") +
                      (flat ? Str("flatMap") : Str("andThen")) + "` with a manual re-yield. effect(flatMapToTap)";
            add_hit(ctx, st.callee, msg, 377144);
        }
    }
}

static void rule_syncToSucceed(RuleContext& ctx) {
    for (auto node : collect_nodes(ctx.sf)) {
        if (node->kind != Ast::KindCallExpression) continue;
        auto call = node->as_call_expression();
        if (!is_effect_api2(ctx.c, call->expression, "sync")) continue;
        if (!call->arguments || len(call->arguments->nodes) != 1) continue;
        LazyFn lazy{};
        if (!parse_lazy_fn(call->arguments->nodes[0], LZ_THUNK, lazy)) continue;
        if (!is_stable_expression_at(ctx.c, lazy.expr, node)) continue;
        add_hit(ctx, call->expression,
                "`Effect.succeed` expresses this constant value more directly than `Effect.sync`. "
                "effect(syncToSucceed)",
                377103);
    }
}

static void rule_unnecessaryPipeChain(RuleContext& ctx) {
    struct PipeParts {
        Ast::Node* subject{};
        Slice<Ast::Node*> args{};
        bool standalone{};
    };
    auto parse_pipe = [&](Ast::Node* n, PipeParts& out) -> bool {
        if (!n || n->kind != Ast::KindCallExpression) return false;
        auto call = n->as_call_expression();
        auto expr = call->expression ? skip_parens(call->expression) : nullptr;
        if (!expr || !call->arguments || len(call->arguments->nodes) == 0) return false;
        auto args = call->arguments->nodes;
        if (expr->kind == Ast::KindPropertyAccessExpression) {
            auto pa = expr->as_property_access_expression();
            if (!pa->name() || pa->name()->text() != "pipe") return false;
            bool namespace_pipe = false;
            auto recv = skip_parens(pa->expression);
            if (recv) {
                auto sym = ctx.c->get_symbol_at_location(recv);
                auto target = alias_target_of(ctx.c, sym);
                namespace_pipe = target && (target->flags() & Ast::SymbolFlagsModule);
            }
            if (namespace_pipe && is_effect_package_export(ctx.c, expr, "pipe")) {
                out = {args[0], args.sub(1, len(args)), true};
            } else {
                out = {pa->expression, args, false};
            }
            return true;
        }
        if (expr->kind == Ast::KindIdentifier && is_effect_package_export(ctx.c, expr, "pipe")) {
            out = {args[0], args.sub(1, len(args)), true};
            return true;
        }
        return false;
    };
    auto has_spread = [](Slice<Ast::Node*> args) {
        for (auto a : args)
            if (a && a->kind == Ast::KindSpreadElement) return true;
        return false;
    };
    for (auto node : collect_nodes(ctx.sf)) {
        PipeParts outer{}, inner{};
        if (!parse_pipe(node, outer) || !parse_pipe(outer.subject, inner)) continue;
        if (has_spread(inner.args) || has_spread(outer.args)) continue;
        int argument_count = len(inner.args) + len(outer.args) + (inner.standalone ? 1 : 0);
        if (argument_count > 20) continue;
        add_hit(ctx, node,
                "This expression contains chained `pipe` calls that can be simplified to a single `pipe` call. "
                "effect(unnecessaryPipeChain)",
                377015);
    }
}

static bool vitest_type_in_package(Checker::Checker* c, Ast::Node* node, const char* api, const char* pkg) {
    if (!node) return false;
    auto sym = reference_symbol_at_node(c, node);
    if (!sym || sym->name() != sstr(api)) return false;
    Str needle = sstr("/node_modules/") + sstr(pkg) + sstr("/");
    for (auto d : sym->declarations()) {
        auto f = Ast::get_source_file_of_node(d);
        if (f && Strings::contains(f->file_name(), needle)) return true;
    }
    return false;
}
static bool vitest_any_module(Checker::Checker* c, Ast::Node* node) {
    if (!node) return false;
    auto sym = reference_symbol_at_node(c, node);
    if (!sym) return false;
    static const char* packages[] = {"vitest", "@vitest/runner", "@effect/vitest"};
    for (auto d : sym->declarations()) {
        auto f = Ast::get_source_file_of_node(d);
        if (!f) continue;
        Str fn = f->file_name();
        for (auto pkg : packages)
            if (Strings::contains(fn, sstr("/node_modules/") + sstr(pkg) + sstr("/"))) return true;
    }
    return false;
}
struct VitestRoot {
    const char* name{};
    bool effect_vitest{};
};
static VitestRoot match_vitest_root(Checker::Checker* c, Ast::Node* node) {
    static const char* hook_names[] = {"afterAll", "afterEach", "aroundAll", "aroundEach", "beforeAll", "beforeEach"};
    if (!vitest_any_module(c, node)) return {};
    for (auto name : {"it", "test"}) {
        if (vitest_type_in_package(c, node, name, "vitest") || vitest_type_in_package(c, node, name, "@vitest/runner"))
            return {name, false};
    }
    if (vitest_type_in_package(c, node, "it", "@effect/vitest")) return {"it", true};
    for (auto name : hook_names) {
        if (vitest_type_in_package(c, node, name, "vitest") || vitest_type_in_package(c, node, name, "@vitest/runner"))
            return {name, false};
    }
    return {};
}
static bool match_vitest_callee(Checker::Checker* c, Ast::Node* node, VitestRoot& root_out,
                                Slice<Str>& members_out) {
    Str members[64];
    int count = 0;
    while (node && count < 64) {
        node = skip_parens(node);
        if (!node) break;
        auto root = match_vitest_root(c, node);
        if (root.name) {
            root_out = root;
            Slice<Str> out{};
            for (int i = count - 1; i >= 0; --i) out.push(members[i]);
            members_out = out;
            return true;
        }
        if (node->kind == Ast::KindPropertyAccessExpression) {
            auto pa = node->as_property_access_expression();
            if (!pa->name()) return false;
            members[count++] = pa->name()->text();
            node = pa->expression;
            continue;
        }
        if (node->kind == Ast::KindCallExpression) {
            node = node->as_call_expression()->expression;
            continue;
        }
        if (node->kind == Ast::KindTaggedTemplateExpression) {
            node = node->as_tagged_template_expression()->tag;
            continue;
        }
        return false;
    }
    return false;
}
static int classify_vitest_callback(VitestRoot root, Slice<Str> members) {
    static const char* modifiers[] = {"concurrent", "each", "fails", "for", "only", "prop", "runIf", "sequential", "skip", "skipIf", "todo"};
    static const char* effect_aware[] = {"effect", "live", "scoped", "scopedLive"};
    static const char* hook_names[] = {"afterAll", "afterEach", "aroundAll", "aroundEach", "beforeAll", "beforeEach"};
    if (!root.name) return 0;
    Str root_name = sstr(root.name);
    for (auto h : hook_names)
        if (root_name == sstr(h)) return len(members) == 0 ? 2 : 0;
    if (root.effect_vitest && len(members) > 0)
        for (auto m : effect_aware)
            if (members[0] == sstr(m)) return 0;
    if (len(members) == 1)
        for (auto h : hook_names)
            if (members[0] == sstr(h)) return 2;
    for (int i = 0; i < len(members); ++i) {
        bool ok = false;
        for (auto m : modifiers)
            if (members[i] == sstr(m)) { ok = true; break; }
        if (!ok) return 0;
    }
    return 1;
}
static bool vitest_type_contains_effect(Checker::Checker* c, Checker::Type* t, int depth) {
    for (auto m : union_members(t)) {
        EffectParts parts{};
        if (strict_effect_type(c, m, parts)) return true;
        if (depth == 0 && is_reference_to_global_promise(c, m)) {
            for (auto arg : c->get_type_arguments(m))
                if (vitest_type_contains_effect(c, arg, depth + 1)) return true;
        }
    }
    return false;
}
static bool vitest_callback_returns_effect(Checker::Checker* c, Ast::Node* cb) {
    auto cb_type = type_at_node(c, cb);
    if (!cb_type) cb_type = c->get_type_of_expression(cb);
    for (auto m : union_members(cb_type)) {
        auto sigs = c->get_signatures_of_type(m, Checker::SignatureKindCall);
        for (auto sig : sigs) {
            auto rt = c->get_return_type_of_signature(sig);
            if (vitest_type_contains_effect(c, rt, 0)) return true;
        }
    }
    LazyFn lazy{};
    if (parse_lazy_fn(cb, LZ_ATMOST1 | LZ_ALLOW_ASYNC, lazy)) {
        auto et = type_at_node(c, lazy.expr);
        if (!et) et = c->get_type_of_expression(lazy.expr);
        return vitest_type_contains_effect(c, et, 0);
    }
    return false;
}
static void rule_floatingEffectInVitest(RuleContext& ctx) {
    for (auto node : collect_nodes(ctx.sf)) {
        if (node->kind != Ast::KindCallExpression) continue;
        auto call = node->as_call_expression();
        VitestRoot root{};
        Slice<Str> members{};
        if (!match_vitest_callee(ctx.c, call->expression, root, members)) continue;
        int kind = classify_vitest_callback(root, members);
        if (kind == 0) continue;
        if (!call->arguments) continue;
        int start = kind == 2 ? 0 : 1;
        int n = len(call->arguments->nodes);
        for (int i = start; i < n; ++i) {
            auto arg = call->arguments->nodes[i];
            if (!vitest_callback_returns_effect(ctx.c, arg)) continue;
            Ast::Node* range = arg;
            LazyFn lazy{};
            if (parse_lazy_fn(arg, LZ_ATMOST1, lazy)) range = lazy.expr;
            add_hit(ctx, range,
                    "This Vitest callback returns an Effect that Vitest does not run. Use an Effect-aware test API "
                    "or run the Effect with Effect.runPromise. effect(floatingEffectInVitest)",
                    377105);
            break;
        }
    }
}

static bool is_native_lib_symbol(Checker::Checker* c, Ast::Node* node) {
    auto sym = c->get_symbol_at_location(node);
    auto target = alias_target_of(c, sym);
    if (!target) return false;
    for (auto d : target->declarations()) {
        auto f = Ast::get_source_file_of_node(d);
        if (!f) continue;
        Str fn = f->file_name();
        if (Strings::contains(fn, "/typescript/lib/") || Strings::contains(fn, "/node_modules/typescript/")) return true;
    }
    return false;
}
static bool is_default_library_symbol(Checker::Checker* c, Ast::Symbol* sym) {
    if (!c || !c->program || !sym || len(sym->declarations()) == 0) return false;
    for (auto d : sym->declarations()) {
        auto f = Ast::get_source_file_of_node(d);
        if (!f || !c->program->is_source_file_default_library(f->path_key())) return false;
    }
    return true;
}
static bool native_member_access_parts(Ast::Node* node, Ast::Node*& name, Ast::Node*& receiver) {
    if (!node) return false;
    if (node->kind == Ast::KindPropertyAccessExpression) {
        auto pa = node->as_property_access_expression();
        name = pa->name();
        receiver = pa->expression;
        return name && receiver;
    }
    if (node->kind == Ast::KindElementAccessExpression) {
        auto ea = node->as_element_access_expression();
        name = ea->argument_expression;
        receiver = ea->expression;
        return name && receiver && Ast::is_string_literal_like(name);
    }
    return false;
}
static Ast::Symbol* native_member_symbol(Checker::Checker* c, Ast::Node* node, Ast::Node* name, Ast::Node* receiver) {
    Ast::Symbol* sym = nullptr;
    if (node->kind == Ast::KindPropertyAccessExpression && name) sym = c->get_symbol_at_location(name);
    if (!sym) sym = c->get_symbol_at_location(node);
    if (!sym && node->kind == Ast::KindElementAccessExpression && name) sym = c->get_symbol_at_location(name);
    if (!sym && receiver) {
        auto t = c->get_type_of_expression(receiver);
        if (t) sym = c->get_property_of_type(c->get_non_nullable_type(t), name->text());
    }
    return sym;
}
enum NativeMemberOwner { NativeOwnerArray, NativeOwnerString, NativeOwnerObject };
static bool native_symbol_has_owner(Ast::Symbol* sym, NativeMemberOwner kind) {
    if (!sym || !len(sym->declarations())) return false;
    for (auto d : sym->declarations()) {
        auto owner = d ? d->parent : nullptr;
        while (owner && owner->kind != Ast::KindInterfaceDeclaration &&
               owner->kind != Ast::KindClassDeclaration)
            owner = owner->parent;
        if (!owner) return false;
        Ast::Node* nm = nullptr;
        if (owner->kind == Ast::KindInterfaceDeclaration)
            nm = owner->as_interface_declaration()->name();
        else
            nm = owner->as_class_declaration()->name();
        if (!nm) return false;
        Str s = nm->text();
        bool ok = false;
        if (kind == NativeOwnerArray)
            ok = s == "Array" || s == "ReadonlyArray" || s == "ArrayConstructor";
        else if (kind == NativeOwnerString)
            ok = s == "String" || s == "StringConstructor";
        else
            ok = s == "Object" || s == "ObjectConstructor";
        if (!ok) return false;
    }
    return true;
}
static bool is_native_method_reference(Checker::Checker* c, Ast::Node* node, const char* method,
                                       NativeMemberOwner owner_kind) {
    Ast::Node* name = nullptr;
    Ast::Node* receiver = nullptr;
    if (!native_member_access_parts(node, name, receiver) || !name || name->text() != sstr(method)) return false;
    if (skip_parens(receiver) && skip_parens(receiver)->kind == Ast::KindSuperKeyword) return false;
    auto sym = native_member_symbol(c, node, name, receiver);
    for (int depth = 0; sym && depth < 32; ++depth) {
        sym = alias_target_of(c, sym);
        if (!sym || !(sym->check_flags() & Ast::CheckFlagsMapped)) break;
        auto links = c->mapped_symbol_links.get(c, sym);
        if (!links || !links->synthetic_origin || links->synthetic_origin == sym) break;
        sym = links->synthetic_origin;
    }
    return sym && sym->name() == sstr(method) && is_default_library_symbol(c, sym) &&
           native_symbol_has_owner(sym, owner_kind);
}
static void native_root_symbols_rec(Checker::Checker* c, Ast::Symbol* sym, Slice<Ast::Symbol*>& out, int depth,
                                    int limit) {
    if (!sym || depth > 24 || len(out) >= limit) return;
    Slice<Ast::Symbol*> immediate{};
    if (sym->check_flags() & Ast::CheckFlagsSynthetic) {
        auto links = c->value_symbol_links.try_get(sym);
        auto ct = links ? links->get_containing_type() : nullptr;
        if (ct && (ct->flags() & Checker::TypeFlagsUnionOrIntersection)) {
            for (auto t : ct->types()) {
                if (!t) continue;
                if (auto p = c->get_property_of_type(t, sym->name())) immediate.push(p);
            }
        }
    } else if (sym->flags() & Ast::SymbolFlagsTransient) {
        if (c->mapped_symbol_links.has(c, sym)) {
            auto origin = c->mapped_symbol_links.get(c, sym)->synthetic_origin;
            if (origin) immediate.push(origin);
        }
        if (!len(immediate)) {
            Ast::Symbol* next = sym;
            Ast::Symbol* target = nullptr;
            for (int i = 0; i < 32; ++i) {
                if (c->value_symbol_links.has(next))
                    next = c->value_symbol_links.get(next)->target;
                else if (c->export_type_links.has(next))
                    next = c->export_type_links.get(next)->target;
                else
                    next = nullptr;
                if (!next || next == sym) break;
                target = next;
            }
            if (target) immediate.push(target);
        }
    }
    if (!len(immediate)) {
        out.push(sym);
        return;
    }
    for (auto root : immediate) native_root_symbols_rec(c, root, out, depth + 1, limit);
}
static Slice<Ast::Symbol*> native_get_root_symbols(Checker::Checker* c, Ast::Symbol* sym) {
    Slice<Ast::Symbol*> out{};
    if (sym) native_root_symbols_rec(c, sym, out, 0, 64);
    return out;
}
struct NativeMemberRegistry {
    HashMap<Str, Arr<Ast::Symbol*>> instance{};
    HashMap<Str, Arr<Ast::Symbol*>> constructor{};
};
static void native_registry_add_members(Checker::Checker* c, Checker::Type* t,
                                        HashMap<Str, Arr<Ast::Symbol*>>& out) {
    if (!t) return;
    auto owner = t->symbol();
    if (!owner) return;
    auto table = c->get_members_of_symbol(owner);
    if (!table) return;
    for (auto symbol : Ast::SymbolMap::values(table)) {
        if (!symbol || !(symbol->flags() & Ast::SymbolFlagsValue)) continue;
        if (!is_default_library_symbol(c, symbol)) continue;
        auto roots = native_get_root_symbols(c, symbol);
        auto& dst = out.ref(symbol->name());
        dst.push_all(roots);
    }
}
static void native_build_registry(Checker::Checker* c, NativeMemberOwner kind, NativeMemberRegistry& reg) {
    reg.instance = make_map<Str, Arr<Ast::Symbol*>>();
    reg.constructor = make_map<Str, Arr<Ast::Symbol*>>();
    auto add_type = [&](const char* name, HashMap<Str, Arr<Ast::Symbol*>>& out) {
        auto s = c->resolve_name(nullptr, sstr(name), Ast::SymbolFlagsType, nullptr, false, false);
        if (!s) return;
        native_registry_add_members(c, c->get_declared_type_of_symbol(s), out);
    };
    auto add_value = [&](const char* name, HashMap<Str, Arr<Ast::Symbol*>>& out) {
        auto s = c->resolve_name(nullptr, sstr(name), Ast::SymbolFlagsValue, nullptr, false, false);
        if (!s) return;
        native_registry_add_members(c, c->get_type_of_symbol(s), out);
    };
    if (kind == NativeOwnerArray) {
        add_type("Array", reg.instance);
        add_type("ReadonlyArray", reg.instance);
        add_value("Array", reg.constructor);
    } else if (kind == NativeOwnerString) {
        add_type("String", reg.instance);
        add_value("String", reg.constructor);
    } else {
        add_type("Object", reg.instance);
        add_value("Object", reg.constructor);
    }
}
static Ast::Symbol* native_merged_resolved(Checker::Checker* c, Ast::Symbol* sym) {
    if (!sym) return nullptr;
    sym = c->get_merged_symbol(sym);
    sym = c->resolve_symbol(sym);
    return c->get_merged_symbol(sym);
}
static bool native_same_reference(Checker::Checker* c, Ast::Symbol* a, Ast::Symbol* b) {
    auto na = native_merged_resolved(c, a);
    auto nb = native_merged_resolved(c, b);
    return na && nb && na == nb;
}
static bool native_lookup_registry(Checker::Checker* c, NativeMemberRegistry& reg, Ast::Symbol* root, bool& out_ctor,
                                   Str& out_name) {
    if (!root) return false;
    Str rn = root->name();
    if (!rn.n) return false;
    auto lookup_map = [&](HashMap<Str, Arr<Ast::Symbol*>>& map, bool ctor) -> bool {
        if (!map.has(rn)) return false;
        for (auto canonical : map[rn]) {
            if (canonical && native_same_reference(c, root, canonical)) {
                out_ctor = ctor;
                out_name = rn;
                return true;
            }
        }
        return false;
    };
    return lookup_map(reg.instance, false) || lookup_map(reg.constructor, true);
}
static bool native_match_method_reference(Checker::Checker* c, Ast::Node* node, NativeMemberRegistry& reg,
                                          bool& out_ctor, Str& out_name) {
    Ast::Node* name = nullptr;
    Ast::Node* receiver = nullptr;
    if (!native_member_access_parts(node, name, receiver) || !name || !receiver) return false;
    if (skip_parens(receiver) && skip_parens(receiver)->kind == Ast::KindSuperKeyword) return false;
    auto sym = native_member_symbol(c, node, name, receiver);
    if (!sym) return false;
    auto roots = native_get_root_symbols(c, sym);
    if (!len(roots)) return false;
    bool have = false;
    bool ctor = false;
    Str mname{};
    for (auto root : roots) {
        bool rc = false;
        Str rn{};
        if (!native_lookup_registry(c, reg, root, rc, rn)) return false;
        if (have && (rc != ctor || rn != mname)) return false;
        have = true;
        ctor = rc;
        mname = rn;
    }
    if (!have) return false;
    out_ctor = ctor;
    out_name = mname;
    return true;
}
static bool reference_is_write_or_delete(Ast::Node* node) {
    Ast::Node* cur = node;
    while (cur && cur->parent) {
        Ast::Node* p = cur->parent;
        if (p->kind == Ast::KindParenthesizedExpression) {
            cur = p;
            continue;
        }
        if (p->kind == Ast::KindDeleteExpression) return true;
        if (p->kind == Ast::KindBinaryExpression && p->as_binary_expression()->left == cur) {
            auto op = p->as_binary_expression()->operator_token;
            if (op && Ast::is_assignment_operator(op->kind)) return true;
        }
        if ((p->kind == Ast::KindForInStatement || p->kind == Ast::KindForOfStatement) &&
            p->as_for_in_or_of_statement()->initializer == cur)
            return true;
        if (p->kind == Ast::KindPropertyAssignment && p->as_property_assignment()->initializer == cur) {
            cur = p;
            continue;
        }
        if (p->kind == Ast::KindShorthandPropertyAssignment || p->kind == Ast::KindSpreadAssignment ||
            p->kind == Ast::KindObjectLiteralExpression || p->kind == Ast::KindArrayLiteralExpression) {
            cur = p;
            continue;
        }
        break;
    }
    Ast::Node* p = node ? node->parent : nullptr;
    if (!p) return false;
    if (p && p->kind == Ast::KindPrefixUnaryExpression && p->as_prefix_unary_expression()->operand == node) {
        auto op = p->as_prefix_unary_expression()->operator_;
        if (op == Ast::KindPlusPlusToken || op == Ast::KindMinusMinusToken) return true;
    }
    if (p->kind == Ast::KindPostfixUnaryExpression && p->as_postfix_unary_expression()->operand == node) {
        auto op = p->as_postfix_unary_expression()->operator_;
        if (op == Ast::KindPlusPlusToken || op == Ast::KindMinusMinusToken) return true;
    }
    if (p->kind == Ast::KindBinaryExpression && p->as_binary_expression()->left == node) {
        auto op = p->as_binary_expression()->operator_token;
        if (op && Ast::is_assignment_operator(op->kind)) return true;
    }
    return false;
}
static void rule_preferEffectArray(RuleContext& ctx) {
    static const struct { const char* native; const char* api; const char* caveat; bool constructor; } prefs[] = {
        {"map", "map", "The callback type accepts (value, index), with no array parameter or thisArg.", false},
        {"filter", "filter", "The callback type accepts (value, index), with no array parameter or thisArg; sparse-array holes are visited.", false},
        {"every", "every", "The callback type accepts (value, index), with no array parameter or thisArg.", false},
        {"some", "some", "The callback type accepts (value, index), with no array parameter or thisArg.", false},
        {"forEach", "forEach", "The callback type accepts (value, index), with no array parameter or thisArg.", false},
        {"flatMap", "flatMap", "Callbacks must return arrays; the callback type accepts (value, index), with no array parameter or thisArg, and sparse-array holes are visited.", false},
        {"reduce", "reduce", "An initial value is required before the callback; the callback type omits the array parameter.", false},
        {"reduceRight", "reduceRight", "An initial value is required before the callback; the callback type omits the array parameter.", false},
        {"find", "findFirst", "Returns Option, with None replacing undefined; the callback type accepts (value, index), with no array parameter or thisArg.", false},
        {"findLast", "findLast", "Returns Option, with None replacing undefined; the callback type accepts (value, index), with no array parameter or thisArg.", false},
        {"findIndex", "findFirstIndex", "Returns Option<number>, with None replacing -1; the callback type accepts (value, index), with no array parameter or thisArg.", false},
        {"findLastIndex", "findLastIndex", "Returns Option<number>, with None replacing -1; the callback type accepts (value, index), with no array parameter or thisArg.", false},
        {"join", "join", "Accepts strings and requires an explicit separator.", false},
        {"toReversed", "reverse", "Returns a new array, like native toReversed.", false},
        {"toSorted", "sort", "Requires an explicit Order instead of native default ordering or a numeric comparator.", false},
        {"isArray", "isArray", "Narrows elements to unknown rather than any.", true},
    };
    NativeMemberRegistry reg{};
    native_build_registry(ctx.c, NativeOwnerArray, reg);
    for (auto node : collect_nodes(ctx.sf)) {
        Ast::Node* name = nullptr;
        Ast::Node* receiver = nullptr;
        if (!native_member_access_parts(node, name, receiver)) continue;
        if (!name || reference_is_write_or_delete(node) ||
            Ast::is_declaration_name_or_import_property_name(node)) continue;
        bool candidate = false;
        for (auto& p : prefs)
            if (name->text() == sstr(p.native)) {
                candidate = true;
                break;
            }
        if (!candidate) continue;
        bool ctor = false;
        Str mname{};
        if (!native_match_method_reference(ctx.c, node, reg, ctor, mname)) continue;
        for (auto& p : prefs) {
            if (sstr(p.native) != mname || p.constructor != ctor) continue;
            Str msg = Str("Consider effect/Array.") + sstr(p.api) + " instead of native Array." + sstr(p.native) +
                      ". " + sstr(p.caveat) + " effect(preferEffectArray)";
            add_hit(ctx, name, msg, 377140);
            break;
        }
    }
}
static void rule_preferEffectRecord(RuleContext& ctx) {
    static const struct { const char* native; const char* api; const char* caveat; bool constructor; } prefs[] = {
        {"keys", "keys", "Requires a record rather than arrays or primitives; types keys as the inferred key union, which does not guarantee exact runtime keys.", true},
        {"values", "values", "Requires a record rather than arrays or primitives; snapshots keys before reads, so getter or proxy mutations can change the result.", true},
        {"entries", "toEntries", "Requires a record rather than arrays or primitives; types entries with inferred keys and snapshots keys before reads, so getter or proxy mutations can change the result.", true},
        {"fromEntries", "fromEntries", "Requires typed string or symbol key tuples; native numeric keys and loose entry arrays need adaptation.", true},
        {"hasOwn", "has", "Requires a record rather than arrays or primitives and a string or symbol key of that record's key type; arbitrary strings may need narrowing.", true},
        {"hasOwnProperty", "has", "Pass the receiver explicitly; requires a record rather than arrays or primitives and a string or symbol key of that record's key type. Avoids instance binding and overrides.", false},
    };
    NativeMemberRegistry reg{};
    native_build_registry(ctx.c, NativeOwnerObject, reg);
    for (auto node : collect_nodes(ctx.sf)) {
        Ast::Node* name = nullptr;
        Ast::Node* receiver = nullptr;
        if (!native_member_access_parts(node, name, receiver)) continue;
        if (!name || reference_is_write_or_delete(node) ||
            Ast::is_declaration_name_or_import_property_name(node)) continue;
        bool candidate = false;
        for (auto& p : prefs)
            if (name->text() == sstr(p.native)) {
                candidate = true;
                break;
            }
        if (!candidate) continue;
        bool ctor = false;
        Str mname{};
        if (!native_match_method_reference(ctx.c, node, reg, ctor, mname)) continue;
        for (auto& p : prefs) {
            if (sstr(p.native) != mname || p.constructor != ctor) continue;
            Str label = p.constructor ? Str("Object.") + sstr(p.native)
                                      : Str("Object.prototype.") + sstr(p.native);
            Str msg = Str("Consider effect/Record.") + sstr(p.api) + " instead of native " + label + ". " +
                      sstr(p.caveat) + " effect(preferEffectRecord)";
            add_hit(ctx, name, msg, 377143);
            break;
        }
    }
}
static void rule_preferEffectString(RuleContext& ctx) {
    auto string_only = [&](auto&& self, Checker::Type* t) -> bool {
        if (!t) return false;
        if (t->flags() & Checker::TypeFlagsUnion) {
            for (auto part : t->types())
                if (!self(self, part)) return false;
            return true;
        }
        if (t->flags() & Checker::TypeFlagsIntersection) {
            for (auto part : t->types())
                if (self(self, part)) return true;
            return false;
        }
        if (t->flags() & (Checker::TypeFlagsStringLike | Checker::TypeFlagsStringLiteral)) return true;
        if (t->flags() & (Checker::TypeFlagsUndefined | Checker::TypeFlagsNull)) return true;
        if (auto constraint = ctx.c->get_base_constraint_of_type(t); constraint && constraint != t)
            return self(self, constraint);
        auto sym = t->symbol();
        return sym && sym->name() == "String";
    };
    static const struct { const char* native; const char* api; const char* caveat; } prefs[] = {
        {"at", "at", "Returns Option, with None replacing undefined."},
        {"charAt", "charAt", "Returns Option, with None replacing the empty string for an out-of-range index."},
        {"charCodeAt", "charCodeAt", "Returns Option<number>, with None replacing NaN."},
        {"codePointAt", "codePointAt", "Returns Option<number>, with None replacing undefined."},
        {"concat", "concat", "Accepts exactly one string argument; native concat accepts any number of arguments and converts non-strings."},
        {"endsWith", "endsWith", "Same runtime behavior."},
        {"includes", "includes", "Same runtime behavior."},
        {"indexOf", "indexOf", "Returns Option<number>, with None replacing -1; there is no position parameter."},
        {"lastIndexOf", "lastIndexOf", "Returns Option<number>, with None replacing -1; there is no position parameter."},
        {"localeCompare", "localeCompare", "Returns an Ordering of -1, 0, or 1; Effect v4 types locales as Array<string>, so a single locale string needs an array."},
        {"match", "match", "Returns Option, with None replacing null."},
        {"matchAll", "matchAll", "Requires a RegExp; string patterns are not accepted."},
        {"normalize", "normalize", "Same runtime behavior."},
        {"padEnd", "padEnd", "Same runtime behavior."},
        {"padStart", "padStart", "Same runtime behavior."},
        {"repeat", "repeat", "In Effect v4, a negative count returns an empty string instead of throwing RangeError."},
        {"replace", "replace", "Requires a string replacement; replacer callbacks are not accepted."},
        {"replaceAll", "replaceAll", "Requires a string replacement; replacer callbacks are not accepted."},
        {"search", "search", "Returns Option<number>, with None replacing -1."},
        {"slice", "slice", "Same runtime behavior."},
        {"split", "split", "Returns a NonEmptyArray, so splitting an empty string by \"\" returns [\"\"] instead of []; there is no limit parameter."},
        {"startsWith", "startsWith", "Same runtime behavior."},
        {"substring", "substring", "Same runtime behavior."},
        {"toLocaleLowerCase", "toLocaleLowerCase", "Same runtime behavior; Effect v4 types the locale as string or Array<string>, without Intl.Locale."},
        {"toLocaleUpperCase", "toLocaleUpperCase", "Same runtime behavior; Effect v4 types the locale as string or Array<string>, without Intl.Locale."},
        {"toLowerCase", "toLowerCase", "Same runtime behavior; literal inputs keep a Lowercase<T> type."},
        {"toUpperCase", "toUpperCase", "Same runtime behavior; literal inputs keep an Uppercase<T> type."},
        {"trim", "trim", "Same runtime behavior; the literal result type only removes spaces, \\n, \\t, and \\r."},
        {"trimStart", "trimStart", "Same runtime behavior; the literal result type only removes spaces, \\n, \\t, and \\r."},
        {"trimEnd", "trimEnd", "Same runtime behavior; the literal result type only removes spaces, \\n, \\t, and \\r."},
        {"trimLeft", "trimStart", "Deprecated alias of trimStart; the literal result type only removes spaces, \\n, \\t, and \\r."},
        {"trimRight", "trimEnd", "Deprecated alias of trimEnd; the literal result type only removes spaces, \\n, \\t, and \\r."},
    };
    for (auto node : collect_nodes(ctx.sf)) {
        Ast::Node* name = nullptr;
        Ast::Node* receiver = nullptr;
        if (!native_member_access_parts(node, name, receiver)) continue;
        if (!name) continue;
        Ast::Node* parent = node->parent;
        while (parent && parent->kind == Ast::KindParenthesizedExpression) parent = parent->parent;
        if (!parent || parent->kind != Ast::KindCallExpression ||
            skip_parens(parent->as_call_expression()->expression) != node)
            continue;
        auto receiver_t = ctx.c->get_type_of_expression(receiver);
        if (!string_only(string_only, receiver_t)) continue;
        for (auto& p : prefs) {
            if (name->text() != sstr(p.native)) continue;
            if (!is_native_method_reference(ctx.c, node, p.native, NativeOwnerString)) continue;
            Str msg = Str("Consider effect/String.") + sstr(p.api) + " instead of native String." + sstr(p.native) +
                      ". " + sstr(p.caveat) + " effect(preferEffectString)";
            add_hit(ctx, name, msg, 377150);
            break;
        }
    }
}
static bool is_global_member_symbol(Checker::Checker* c, Ast::Node* expr, const char* global_name, const char* member) {
    return is_global_member(c, expr, sstr(global_name), sstr(member));
}
/* preferEffectNumber is implemented after the piping-flow analysis helpers. */


static void rule_preferSchemaTypeProperty(RuleContext& ctx) {
    for (auto node : collect_nodes(ctx.sf)) {
        if (node->kind != Ast::KindTypeReference) continue;
        if (node->parent && node->parent->kind == Ast::KindHeritageClause) continue;
        auto ref = node->as_type_reference_node();
        if (!ref->type_arguments || len(ref->type_arguments->nodes) != 1) continue;
        if (!ref->type_name || ref->type_name->kind != Ast::KindQualifiedName) continue;
        auto outer = ref->type_name->as_qualified_name();
        if (!outer->right || outer->right->kind != Ast::KindIdentifier) continue;
        Str property = outer->right->text();
        static const char* helpers[] = {"Type", "Encoded", "Context", "DecodingServices", "EncodingServices"};
        bool known = false;
        for (auto h : helpers) if (property == sstr(h)) { known = true; break; }
        if (!known) continue;
        Ast::Node* ns = outer->left;
        if (ns && ns->kind == Ast::KindQualifiedName) ns = ns->as_qualified_name()->right;
        if (!ns || ns->kind != Ast::KindIdentifier) continue;
        Str ns_name = ns->text();
        const char* allowed_ns = nullptr;
        if (property == "Type" || property == "Context") {
            if (ns_name == "Schema") allowed_ns = "Schema";
        } else if (property == "Encoded") {
            if (ns_name == "Schema") allowed_ns = "Schema";
            else if (ns_name == "Codec") allowed_ns = "Codec";
        } else if (property == "DecodingServices" || property == "EncodingServices") {
            if (ns_name == "Codec") allowed_ns = "Codec";
        }
        if (!allowed_ns || !is_effect_module_api(ctx.c, ns, "Schema", allowed_ns)) continue;
        auto arg = ref->type_arguments->nodes[0];
        if (!arg || arg->kind != Ast::KindTypeQuery) continue;
        auto query = arg->as_type_query_node();
        if (query->type_arguments && len(query->type_arguments->nodes) > 0) continue;
        Str helper_text = ctx.sf->text().sub(error_start(ctx.sf, ref->type_name), error_end(ctx.sf, ref->type_name));
        Str msg = Str("Do not use `") + helper_text + "<typeof X>`. Use `typeof X." + property +
                  "` instead. effect(preferSchemaTypeProperty)";
        add_hit(ctx, node, msg, 377104);
    }
}
static void rule_preferUnsafeConstructor(RuleContext& ctx) {
    for (auto node : collect_nodes(ctx.sf)) {
        if (node->kind != Ast::KindCallExpression) continue;
        auto call = node->as_call_expression();
        if (!is_effect_api2(ctx.c, call->expression, "runSync")) continue;
        if (!call->arguments || len(call->arguments->nodes) != 1) continue;
        auto arg = skip_parens(call->arguments->nodes[0]);
        if (!arg || arg->kind != Ast::KindCallExpression) continue;
        auto inner = arg->as_call_expression();
        if (!is_effect_module_api(ctx.c, inner->expression, "Scope", "make")) continue;
        add_hit(ctx, call->expression,
                "`Effect.runSync(Scope.make(...))` starts a fiber to run a pure constructor. Use the synchronous "
                "variant `Scope.makeUnsafe(...)` instead. effect(preferUnsafeConstructor)",
                377109);
    }
}

static bool enclosing_effect_generator(Ast::Node* node, Ast::Node*& gen_out) {
    gen_out = nullptr;
    for (auto cur = node; cur; cur = cur->parent) {
        if (!Ast::is_function_like(cur) || !is_generator_callback(cur)) continue;
        if (!function_is_effect_callback(cur)) continue;
        gen_out = cur;
        return true;
    }
    return false;
}
static void run_effect_inside_effect_flows(RuleContext& ctx);
static bool platform_run_main_ref(Checker::Checker* c, Ast::Node* node) {
    node = skip_parens(node);
    if (!node) return false;
    auto sym = reference_symbol_at_node(c, node);
    if (!sym || sym->name() != "runMain") return false;
    for (auto d : sym->declarations()) {
        auto f = Ast::get_source_file_of_node(d);
        if (!f) continue;
        Str fn = f->file_name();
        if (Strings::contains(fn, "/node_modules/@effect/platform-node/") ||
            Strings::contains(fn, "/node_modules/@effect/platform-bun/") ||
            Strings::contains(fn, "/node_modules/@effect/platform-browser/"))
            return true;
    }
    return false;
}
static bool inside_effect_context_ancestor(Ast::Node* node) {
    for (auto cur = node; cur; cur = cur->parent)
        if (Ast::is_function_like(cur) && function_is_effect_callback(cur)) return true;
    return false;
}
static void rule_runEffectInsideEffect(RuleContext& ctx) {
    static const char* methods[] = {"runSync", "runSyncExit", "runPromise", "runPromiseExit", "runFork", "runCallback"};
    run_effect_inside_effect_flows(ctx);
    for (auto node : collect_nodes(ctx.sf)) {
        if (node->kind != Ast::KindCallExpression) continue;
        auto call = node->as_call_expression();
        const char* method = nullptr;
        for (auto m : methods)
            if (is_effect_api2(ctx.c, call->expression, m)) { method = m; break; }
        if (!method) continue;
        Ast::Node* gen = nullptr;
        bool has_gen = enclosing_effect_generator(node, gen);
        if (!has_gen) continue;
        Ast::Node* nearest_fn = nullptr;
        for (auto cur = node; cur; cur = cur->parent) {
            if (Ast::is_function_like(cur)) { nearest_fn = cur; break; }
        }
        Str callee_text = ctx.sf->text().sub(error_start(ctx.sf, call->expression), error_end(ctx.sf, call->expression));
        bool nested = nearest_fn && nearest_fn != gen;
        Str msg;
        i32 code = 0;
        if (nested) {
            msg = Str("`") + callee_text +
                  "` is called inside an Effect with a separate services invocation. In this context, child Effects "
                  "run with the surrounding services, which can be accessed through `Effect.context` and `Effect." +
                  sstr(method) + "With`. effect(runEffectInsideEffect)";
            code = 377074;
        } else {
            msg = Str("`") + callee_text +
                  "` is called inside an existing Effect context. Here, the inner Effect can be used directly. "
                  "effect(runEffectInsideEffect)";
            code = 377024;
        }
        add_hit(ctx, call->expression, msg, code);
    }
}

static bool ueta_parse_channels(Checker::Checker* c, Ast::Node* node, Checker::Type*& e, Checker::Type*& r) {
    auto t = type_at_node(c, node);
    if (!t) return false;
    auto sym = t->symbol();
    if (sym && sym->name() == "Effect") {
        EffectParts parts{};
        if (effect_type(c, t, parts)) {
            e = parts.e;
            r = parts.r;
            return true;
        }
    }
    if (sym && sym->name() == "Stream") {
        EffectParts parts{};
        if (effect_type(c, t, parts)) {
            e = parts.e;
            r = parts.r;
            return true;
        }
    }
    LayerParts lp{};
    if (layer_type(c, t, lp)) {
        e = lp.e;
        r = lp.r_in;
        return true;
    }
    EffectParts parts{};
    if (effect_type(c, t, parts)) {
        e = parts.e;
        r = parts.r;
        return true;
    }
    return false;
}
static bool ueta_is_any(Checker::Type* t) {
    return t && (t->flags() & Checker::TypeFlagsAny);
}
static void rule_unsafeEffectTypeAssertion(RuleContext& ctx) {
    for (auto node : collect_nodes(ctx.sf)) {
        if (node->kind != Ast::KindAsExpression && node->kind != Ast::KindTypeAssertionExpression) continue;
        Ast::Node* expr = nullptr;
        if (node->kind == Ast::KindAsExpression)
            expr = node->as_as_expression()->expression;
        else
            expr = node->as_type_assertion()->expression;
        if (!expr) continue;
        Checker::Type* original_e = nullptr;
        Checker::Type* original_r = nullptr;
        if (!ueta_parse_channels(ctx.c, expr, original_e, original_r)) continue;
        Checker::Type* asserted_e = nullptr;
        Checker::Type* asserted_r = nullptr;
        if (!ueta_parse_channels(ctx.c, node, asserted_e, asserted_r)) continue;
        bool unsound = false;
        if (!ueta_is_any(original_e) && !ctx.c->is_type_assignable_to(original_e, asserted_e)) unsound = true;
        if (!ueta_is_any(original_r) && !ctx.c->is_type_assignable_to(original_r, asserted_r)) unsound = true;
        if (!unsound) continue;
        add_hit(ctx, node,
                "This type assertion unsafely narrows the error or requirements channels. "
                "effect(unsafeEffectTypeAssertion)",
                377075);
    }
}
static void rule_yieldInCallArgument(RuleContext& ctx) {
    for (auto node : collect_nodes(ctx.sf)) {
        if (node->kind != Ast::KindYieldExpression) continue;
        auto y = node->as_yield_expression();
        if (!y->asterisk_token || !y->expression) continue;
        if (!can_yield_effect_context(ctx.c, node)) continue;
        Ast::Node* p = node->parent;
        while (p && Ast::is_parenthesized_expression(p)) p = p->parent;
        if (!p || (p->kind != Ast::KindCallExpression && p->kind != Ast::KindNewExpression)) continue;
        bool is_arg = false;
        auto arguments = p->arguments();
        if (len(arguments)) {
            for (auto a : arguments)
                if (a == node || skip_parens(a) == node) is_arg = true;
        }
        if (!is_arg) continue;
        add_hit(ctx, node,
                "This `yield*` is used as a call argument; yield it into a const first, or map the effect, so running "
                "the effect and building the call stay separate steps. effect(yieldInCallArgument)",
                377171);
    }
}

static void rule_effectInFailure(RuleContext& ctx) {
    Slice<Ast::Node*> nodes = collect_nodes(ctx.sf);
    HashMap<Ast::Node*, bool> skip = make_map<Ast::Node*, bool>();
    for (int k = len(nodes) - 1; k >= 0; --k) {
        auto node = nodes[k];
        bool m = false;
        if (auto [v, ok] = skip.find(node); ok) m = v;
        if (m) {
            if (node->parent) skip.set(node->parent, true);
            continue;
        }
        if (!Ast::is_expression(node) || Ast::is_part_of_type_node(node) || has_type_ancestor(node) ||
            Ast::is_declaration_name_or_import_property_name(node))
            continue;
        if (type_equivalent_skip(node)) continue;
        if (!node->parent) continue;
        if (node_cannot_be_effect_library_type(node)) continue;
        Checker::Type* t = expression_type_for_effect_rule(ctx.c, node);
        EffectParts parts{};
        if (!t || !strict_effect_type(ctx.c, t, parts) || !parts.e) continue;
        Slice<Checker::Type*> members = (parts.e->flags() & Checker::TypeFlagsUnion)
                                             ? parts.e->types()
                                             : slice_of<Checker::Type*>(parts.e);
        Checker::Type* found = nullptr;
        for (auto mem : members) {
            EffectParts sub{};
            if (strict_effect_type(ctx.c, mem, sub)) { found = mem; break; }
        }
        if (!found) continue;
        Str msg = Str("The error channel contains an Effect (") + ctx.c->type_to_string(found) +
                  "). Putting Effect computations in the failure channel is not intended; keep only failure types "
                  "there. effect(effectInFailure)";
        add_hit(ctx, node, msg, 377054);
        if (node->parent) skip.set(node->parent, true);
    }
}

static void effect_in_void_check(RuleContext& ctx, Ast::Node* diag_node, Checker::Type* expected_t,
                                 Ast::Node* real_node) {
    if (!diag_node || !expected_t || !real_node) return;
    auto real_t = type_at_node(ctx.c, real_node);
    EffectParts real_effect{};
    if (!real_t || !effect_type(ctx.c, real_t, real_effect)) return;
    if (expected_t == real_t) return;
    EffectParts expected_effect{};
    if (!effect_type(ctx.c, expected_t, expected_effect)) return;
    if (!expected_effect.a || !(expected_effect.a->flags() & Checker::TypeFlagsVoid)) return;
    Checker::Type* found = nullptr;
    for (auto member : union_members(real_effect.a)) {
        EffectParts sub{};
        if (strict_effect_type(ctx.c, member, sub)) {
            found = member;
            break;
        }
    }
    if (!found) return;
    Str msg = Str("There is a nested '") + ctx.c->type_to_string(found) +
              "' in the 'void' success channel, beware that this could lead to nested Effect<Effect<...>> that "
              "won't be executed. effect(effectInVoidSuccess)";
    add_hit(ctx, diag_node, msg, 377020);
}
static void rule_effectInVoidSuccess(RuleContext& ctx) {
    for (auto node : collect_nodes(ctx.sf)) {
        if (node->kind == Ast::KindVariableDeclaration) {
            auto vd = node->as_variable_declaration();
            if (!vd->initializer || !vd->name_) continue;
            auto expected_t = type_at_node(ctx.c, vd->name_);
            effect_in_void_check(ctx, vd->name_, expected_t, vd->initializer);
        } else if (node->kind == Ast::KindReturnStatement) {
            auto r = node->as_return_statement();
            if (!r->expression) continue;
            Ast::Node* fn = nullptr;
            for (auto cur = node->parent; cur; cur = cur->parent)
                if (Ast::is_function_like(cur)) {
                    fn = cur;
                    break;
                }
            if (!fn) continue;
            auto sig = ctx.c->get_signature_from_declaration(fn);
            auto expected_t = sig ? ctx.c->get_return_type_of_signature(sig) : nullptr;
            effect_in_void_check(ctx, node, expected_t, r->expression);
        } else if (node->kind == Ast::KindArrowFunction) {
            auto body = node->body();
            if (!body || body->kind == Ast::KindBlock) continue;
            Checker::Type* expected_t = nullptr;
            if (len(node->type_parameters()) > 0) {
                auto sig = ctx.c->get_signature_from_declaration(node);
                expected_t = sig ? ctx.c->get_return_type_of_signature(sig) : nullptr;
            } else {
                expected_t = ctx.c->get_contextual_type(body, Checker::ContextFlagsNone);
            }
            effect_in_void_check(ctx, body, expected_t, body);
        }
    }
}

static bool finite_predicate(Checker::Checker* c, Ast::Node* node) {
    node = skip_parens(node);
    if (!node || node->kind != Ast::KindCallExpression) return false;
    auto call = node->as_call_expression();
    if (!call->expression) return false;
    if (call->expression->kind == Ast::KindPropertyAccessExpression) {
        auto pa = call->expression->as_property_access_expression();
        if (pa->name()) {
            Str nm = pa->name()->text();
            if (nm == "annotate" || nm == "abort") return finite_predicate(c, pa->expression);
            if (nm == "and") {
                if (finite_predicate(c, pa->expression)) return true;
                return call->arguments && len(call->arguments->nodes) > 0 &&
                       finite_predicate(c, call->arguments->nodes[0]);
            }
        }
    }
    return is_effect_module_api(c, call->expression, "Schema", "isFinite") ||
           is_effect_module_api(c, call->expression, "Schema", "isInt");
}
static bool schema_number_has_finite_check(Checker::Checker* c, Ast::Node* ref) {
    Ast::Node* expr = ref;
    if (ref->kind == Ast::KindIdentifier && ref->parent && ref->parent->kind == Ast::KindPropertyAccessExpression &&
        ref->parent->as_property_access_expression()->name() == ref)
        expr = ref->parent;
    while (expr->parent && expr->parent->kind == Ast::KindPropertyAccessExpression) {
        auto access = expr->parent->as_property_access_expression();
        if (access->expression != expr || !access->name()) return false;
        auto call_node = access->parent;
        if (!call_node || call_node->kind != Ast::KindCallExpression) return false;
        auto call = call_node->as_call_expression();
        if (call->expression != access) return false;
        Str nm = access->name()->text();
        if (nm == "annotate") {
            expr = call_node;
        } else if (nm == "check") {
            if (!call->arguments) return false;
            for (auto ar : call->arguments->nodes)
                if (finite_predicate(c, ar)) return true;
            return false;
        } else return false;
    }
    (void)expr;
    return false;
}
static void rule_schemaNumber(RuleContext& ctx) {
    if (!is_effect_v4(ctx.c)) return;
    for (auto node : collect_nodes(ctx.sf)) {
        bool in_import = false;
        for (auto p = node->parent; p; p = p->parent)
            if (p->kind == Ast::KindImportDeclaration || p->kind == Ast::KindImportEqualsDeclaration) {
                in_import = true;
                break;
            }
        if (in_import) continue;
        Ast::Node* ref = nullptr;
        const char* repl = nullptr;
        if (node->kind == Ast::KindPropertyAccessExpression) {
            auto pa = node->as_property_access_expression();
            if (!pa->name()) continue;
            if (is_effect_module_api(ctx.c, node, "Schema", "Number")) {
                ref = pa->name();
                repl = "Schema.Finite";
            } else if (is_effect_module_api(ctx.c, node, "Schema", "NumberFromString")) {
                ref = pa->name();
                repl = "Schema.FiniteFromString";
            }
            else continue;
        } else if (node->kind == Ast::KindIdentifier) {
            if (node->parent && node->parent->kind == Ast::KindPropertyAccessExpression &&
                node->parent->as_property_access_expression()->name() == node)
                continue;
            if (is_effect_module_api(ctx.c, node, "Schema", "Number")) {
                ref = node;
                repl = "Schema.Finite";
            } else if (is_effect_module_api(ctx.c, node, "Schema", "NumberFromString")) {
                ref = node;
                repl = "Schema.FiniteFromString";
            }
            else continue;
        } else continue;
        if (schema_number_has_finite_check(ctx.c, ref)) continue;
        // Finite pipe check on the enclosing schema expression: `X.pipe(Schema.check(Schema.isFinite()))`.
        bool finite_pipe = false;
        auto base = ref;
        if (ref->kind == Ast::KindPropertyAccessExpression) base = ref->parent;
        for (auto cur = base->parent; cur && !finite_pipe;) {
            if (cur->kind == Ast::KindPropertyAccessExpression) {
                cur = cur->parent;
                continue;
            }
            if (cur->kind != Ast::KindCallExpression) break;
            auto call = cur->as_call_expression();
            if (call->expression && call->expression->kind == Ast::KindPropertyAccessExpression) {
                auto pa = call->expression->as_property_access_expression();
                if (pa->name() && pa->name()->text() == "pipe" && call->arguments) {
                    for (auto step : call->arguments->nodes) {
                        auto s = skip_parens(step);
                        if (!s || s->kind != Ast::KindCallExpression) continue;
                        auto sc = s->as_call_expression();
                        if (is_effect_module_api(ctx.c, sc->expression, "Schema", "check") && sc->arguments) {
                            for (auto a : sc->arguments->nodes)
                                if (finite_predicate(ctx.c, a)) finite_pipe = true;
                        }
                    }
                }
            }
            break;
        }
        if (finite_pipe) continue;
        Str msg = Str("This Schema number API accepts `NaN`, `Infinity`, and `-Infinity`. Use `") + sstr(repl) +
                  "` for finite domain numbers. If non-finite values are intentional, disable this diagnostic for "
                  "that line. effect(schemaNumber)";
        add_hit(ctx, ref, msg, 377098);
    }
}

static Str node_text_trimmed(Ast::SourceFile* sf, Ast::Node* node) {
    if (!sf || !node) return {};
    int st = error_start(sf, node);
    int en = error_end(sf, node);
    return sf->text().sub(st, en);
}
static void rule_serviceNotAsClass(RuleContext& ctx) {
    if (!is_effect_v4(ctx.c)) return;
    for (auto node : collect_nodes(ctx.sf)) {
        if (node->kind != Ast::KindVariableDeclaration) continue;
        auto vd = node->as_variable_declaration();
        if (!vd->initializer || vd->initializer->kind != Ast::KindCallExpression) continue;
        auto call = vd->initializer->as_call_expression();
        if (!call->type_arguments || !len(call->type_arguments->nodes)) continue;
        auto pp = node->parent;
        if (!pp || pp->kind != Ast::KindVariableDeclarationList) continue;
        if (!(pp->flags & Ast::NodeFlagsConst)) continue;
        if (!is_effect_module_api(ctx.c, call->expression, "Context", "Service")) continue;
        Str var_name = vd->name() ? node_text_trimmed(ctx.sf, vd->name()) : Str{};
        Strings::Builder targs;
        for (int i = 0; i < len(call->type_arguments->nodes); ++i) {
            if (i) targs.write_string(sstr(", "));
            targs.write_string(node_text_trimmed(ctx.sf, call->type_arguments->nodes[i]));
        }
        Strings::Builder args;
        if (call->arguments)
            for (int i = 0; i < len(call->arguments->nodes); ++i) {
                if (i) args.write_string(sstr(", "));
                args.write_string(node_text_trimmed(ctx.sf, call->arguments->nodes[i]));
            }
        Str args_text = copy_str(args.view());
        Strings::Builder b;
        b.write_string(sstr("`Context.Service` is assigned to a variable here, but this API is intended for a class "
                            "declaration shape such as `class "));
        b.write_string(var_name);
        b.write_string(sstr(" extends Context.Service<"));
        b.write_string(var_name);
        b.write_string(sstr(", "));
        b.write_string(copy_str(targs.view()));
        b.write_string(sstr(">()"));
        if (args_text.n) {
            b.write_string(sstr("("));
            b.write_string(args_text);
            b.write_string(sstr(")"));
        }
        b.write_string(sstr(" {}`. effect(serviceNotAsClass)"));
        add_hit(ctx, vd->initializer, copy_str(b.view()), 377056);
    }
}
static Ast::Symbol* utt_resolve_alias_symbol(Checker::Checker* c, Ast::Symbol* symbol) {
    int guard = 0;
    while (symbol && (symbol->flags() & Ast::SymbolFlagsAlias) && guard++ < 32) {
        auto target = c->resolve_alias(symbol);
        if (!target || target == symbol) break;
        symbol = target;
    }
    return symbol;
}
static Checker::Type* utt_resolved_symbol_type(Checker::Checker* c, Ast::Symbol* symbol, Ast::Node* location) {
    if (!symbol || !location) return nullptr;
    if (symbol->flags() & Ast::SymbolFlagsType) return c->get_declared_type_of_symbol(symbol);
    return c->get_type_of_symbol(symbol);
}
static Ast::Symbol* utt_resolve_qualified_type_member(Checker::Checker* c, Ast::Node* location,
                                                      Ast::Symbol* left_symbol, Checker::Type* left_type,
                                                      Str member_name) {
    if (!location || !member_name.n) return nullptr;
    if (left_symbol) {
        if (auto exports = c->get_exports_of_module(left_symbol)) {
            if (auto member = exports->get(member_name)) return member;
        }
        auto declared = c->get_declared_type_of_symbol(left_symbol);
        if (declared) {
            if (auto member = c->get_property_of_type(declared, member_name)) return member;
        }
    }
    if (left_type) {
        if (auto member = c->get_property_of_type(left_type, member_name)) return member;
    }
    return nullptr;
}
static void utt_resolve_entity_name_as_type(Checker::Checker* c, Ast::Node* location, Ast::Node* entity_node,
                                            Ast::Symbol*& out_symbol, Checker::Type*& out_type) {
    out_symbol = nullptr;
    out_type = nullptr;
    if (!location || !entity_node) return;
    if (entity_node->kind == Ast::KindIdentifier) {
        auto symbol = c->resolve_name(location, entity_node->text(),
                                      Ast::SymbolFlagsType | Ast::SymbolFlagsNamespace, nullptr, false, false);
        symbol = utt_resolve_alias_symbol(c, symbol);
        out_symbol = symbol;
        out_type = utt_resolved_symbol_type(c, symbol, location);
        return;
    }
    if (entity_node->kind == Ast::KindQualifiedName) {
        auto qn = entity_node->as_qualified_name();
        Ast::Symbol* left_symbol = nullptr;
        Checker::Type* left_type = nullptr;
        utt_resolve_entity_name_as_type(c, location, qn->left, left_symbol, left_type);
        auto member = utt_resolve_qualified_type_member(c, location, left_symbol, left_type,
                                                        qn->right ? qn->right->text() : Str{});
        member = utt_resolve_alias_symbol(c, member);
        out_symbol = member;
        out_type = utt_resolved_symbol_type(c, member, location);
    }
}
static bool utt_symbol_has_declaration(Ast::Symbol* symbol, Ast::Node* declaration) {
    if (!symbol || !declaration) return false;
    for (auto d : symbol->declarations())
        if (d == declaration) return true;
    return false;
}
static bool utt_is_self_referential_type_reference(Ast::Symbol* symbol, Ast::Node* location) {
    if (!symbol || !location) return false;
    bool in_heritage_clause = false;
    for (auto current = location->parent; current; current = current->parent) {
        switch (current->kind) {
            case Ast::KindHeritageClause: in_heritage_clause = true; break;
            case Ast::KindTypeAliasDeclaration:
                if (utt_symbol_has_declaration(symbol, current)) return true;
                break;
            case Ast::KindInterfaceDeclaration:
                if (in_heritage_clause && utt_symbol_has_declaration(symbol, current)) return true;
                in_heritage_clause = false;
                break;
            default: break;
        }
    }
    return false;
}
static void rule_unnecessaryTypeofType(RuleContext& ctx) {
    for (auto node : collect_nodes(ctx.sf)) {
        if (node->kind != Ast::KindTypeQuery) continue;
        auto tq = node->as_type_query_node();
        if (tq->type_arguments && len(tq->type_arguments->nodes) > 0) continue;
        auto expr_name = tq->expr_name;
        if (!expr_name || expr_name->kind != Ast::KindQualifiedName) continue;
        auto qn = expr_name->as_qualified_name();
        if (!qn->right || qn->right->text() != "Type") continue;
        auto inner_entity = qn->left;
        if (!inner_entity) continue;
        auto query_type = type_at_node(ctx.c, node);
        if (!query_type) continue;
        Ast::Symbol* inner_symbol = nullptr;
        Checker::Type* inner_type = nullptr;
        utt_resolve_entity_name_as_type(ctx.c, node, inner_entity, inner_symbol, inner_type);
        if (!inner_type) continue;
        if (utt_is_self_referential_type_reference(inner_symbol, node)) continue;
        if (!ctx.c->is_type_assignable_to(query_type, inner_type) ||
            !ctx.c->is_type_assignable_to(inner_type, query_type))
            continue;
        Str inner_text = Scanner::get_text_of_node(inner_entity);
        Str msg = Str("This `typeof ... .Type` query can be replaced with `") + inner_text +
                  "`. effect(unnecessaryTypeofType)";
        add_hit(ctx, node, msg, 377090);
    }
}
static void rule_emptySchemaStructInTool(RuleContext& ctx) {
    for (auto node : collect_nodes(ctx.sf)) {
        if (node->kind != Ast::KindCallExpression) continue;
        auto call = node->as_call_expression();
        bool matched = false;
        if (is_effect_module_api(ctx.c, call->expression, "Schema", "Struct")) {
            if (!call->arguments || len(call->arguments->nodes) != 1) continue;
            auto arg = skip_parens(call->arguments->nodes[0]);
            if (!arg || arg->kind != Ast::KindObjectLiteralExpression) continue;
            auto obj = arg->as_object_literal_expression();
            if (obj->properties && len(obj->properties->nodes) != 0) continue;
            matched = true;
        } else if (is_effect_pipe_namespace_export(ctx.c, call->expression) &&
                   call->arguments && len(call->arguments->nodes) == 2) {
            auto subject = skip_parens(call->arguments->nodes[0]);
            auto step = skip_parens(call->arguments->nodes[1]);
            if (!subject || subject->kind != Ast::KindObjectLiteralExpression) continue;
            auto obj = subject->as_object_literal_expression();
            if (obj->properties && len(obj->properties->nodes) != 0) continue;
            if (!step || step->kind == Ast::KindCallExpression) continue;
            if (!is_effect_module_api(ctx.c, step, "Schema", "Struct")) continue;
            matched = true;
        }
        if (!matched) continue;
        // parameters property of Tool.make / Tool.dynamic options object.
        auto prop = node->parent;
        if (!prop || prop->kind != Ast::KindPropertyAssignment) continue;
        auto pa = prop->as_property_assignment();
        if (pa->initializer != node || !pa->name() || !Ast::is_identifier(pa->name()) ||
            pa->name()->text() != "parameters")
            continue;
        auto opts = prop->parent;
        if (!opts || opts->kind != Ast::KindObjectLiteralExpression) continue;
        auto tc = opts->parent;
        if (!tc || tc->kind != Ast::KindCallExpression) continue;
        auto tool_call = tc->as_call_expression();
        if (!tool_call->arguments || len(tool_call->arguments->nodes) != 2 ||
            tool_call->arguments->nodes[1] != opts)
            continue;
        bool is_tool = is_effect_module_api(ctx.c, tool_call->expression, "Tool", "make") ||
                       is_effect_module_api(ctx.c, tool_call->expression, "Tool", "dynamic");
        if (!is_tool) continue;
        add_hit(ctx, call->expression,
                "`Schema.Struct({})` as tool parameters breaks structured-output schema generation for some "
                "providers. Use `Tool.EmptyParams` instead. effect(emptySchemaStructInTool)",
                377237);
    }
}

static void rule_effectFnImplicitAny(RuleContext& ctx) {
    for (auto node : collect_nodes(ctx.sf)) {
        if (node->kind != Ast::KindCallExpression) continue;
        auto call = node->as_call_expression();
        if (!call->arguments || len(call->arguments->nodes) == 0) continue;
        bool is_fn_outer = false;
        auto callee = call->expression ? skip_parens(call->expression) : nullptr;
        if (is_effect_api2(ctx.c, callee, "fn") || is_effect_api2(ctx.c, callee, "fnUntraced") ||
            is_effect_api2(ctx.c, callee, "fnUntracedEager"))
            is_fn_outer = true;
        else if (callee && callee->kind == Ast::KindCallExpression) {
            auto inner = callee->as_call_expression();
            if (is_effect_api2(ctx.c, inner->expression, "fn") ||
                is_effect_api2(ctx.c, inner->expression, "fnUntraced") ||
                is_effect_api2(ctx.c, inner->expression, "fnUntracedEager"))
                is_fn_outer = true;
        }
        if (!is_fn_outer) continue;
        if (!ctx.c->no_implicit_any) continue;
        // An outer contextual function type supplies the callback parameter types.
        bool has_contextual_fn = false;
        auto outer_ctx = ctx.c->get_contextual_type(node, Checker::ContextFlagsNone);
        if (outer_ctx) {
            Slice<Checker::Type*> members = (outer_ctx->flags() & Checker::TypeFlagsUnion)
                                                 ? outer_ctx->types()
                                                 : slice_of<Checker::Type*>(outer_ctx);
            for (auto m : members) {
                if (len(ctx.c->get_signatures_of_type(m, Checker::SignatureKindCall)) > 0) {
                    has_contextual_fn = true;
                    break;
                }
            }
        }
        if (has_contextual_fn) continue;
        auto cb = skip_parens(call->arguments->nodes[0]);
        if (!cb || (cb->kind != Ast::KindArrowFunction && cb->kind != Ast::KindFunctionExpression)) continue;
        auto params = cb->parameters();
        for (auto p : params) {
            if (!p || p->kind != Ast::KindParameter) continue;
            auto pd = p->as_parameter_declaration();
            if (pd->type || pd->initializer || !pd->name() || !Ast::is_identifier(pd->name())) continue;
            Str m = Str("Parameter `") + pd->name()->text() +
                    "` implicitly has type `any` in `Effect.fn`, `Effect.fnUntraced`, or "
                    "`Effect.fnUntracedEager`. No parameter type is available from an explicit annotation or "
                    "contextual function type. effect(effectFnImplicitAny)";
            add_hit(ctx, pd->name(), m, 377062);
        }
    }
}


static bool is_new_global_error(Checker::Checker* c, Ast::Node* expr) {
    expr = skip_parens(expr);
    if (!expr || expr->kind != Ast::KindNewExpression) return false;
    auto ne = expr->as_new_expression();
    auto g = global_symbol(c, "Error");
    auto sym = ne->expression ? c->get_symbol_at_location(ne->expression) : nullptr;
    return g && sym && same_symbol(c, g, sym);
}
static bool lambda_returns_new_error(Checker::Checker* c, Ast::Node* fn, int flags) {
    LazyFn lazy{};
    if (!parse_lazy_fn(fn, flags, lazy)) return false;
    return is_new_global_error(c, lazy.expr);
}
static bool object_has_property_assignment(Ast::Node* node, Str name, Ast::Node*& init_out) {
    node = skip_parens(node);
    if (!node || node->kind != Ast::KindObjectLiteralExpression) return false;
    auto obj = node->as_object_literal_expression();
    if (!obj->properties) return false;
    for (auto prop : obj->properties->nodes) {
        if (!prop || prop->kind != Ast::KindPropertyAssignment) continue;
        auto pa = prop->as_property_assignment();
        auto nm = pa->name();
        if (!nm) continue;
        auto [text, ok] = Ast::try_get_text_of_property_name(nm);
        if (!ok || text != name) continue;
        init_out = pa->initializer;
        return true;
    }
    return false;
}
static void rule_acquireReleaseDisposable(RuleContext& ctx) {
    if (!is_effect_v4(ctx.c)) return;
    auto sym_disposable =
        ctx.c->resolve_name(nullptr, sstr("Disposable"), Ast::SymbolFlagsType, nullptr, false, false);
    auto sym_async_disposable =
        ctx.c->resolve_name(nullptr, sstr("AsyncDisposable"), Ast::SymbolFlagsType, nullptr, false, false);
    Slice<Checker::Type*> disposable_members{};
    if (sym_disposable) disposable_members.push(ctx.c->get_declared_type_of_symbol(sym_disposable));
    if (sym_async_disposable) disposable_members.push(ctx.c->get_declared_type_of_symbol(sym_async_disposable));
    if (len(disposable_members) == 0) return;
    Checker::Type* disposable = disposable_members[0];
    if (len(disposable_members) > 1) disposable = ctx.c->get_union_type(disposable_members);
    auto global_symbol = global_symbol(ctx.c, "Symbol");
    if (!disposable || !global_symbol) return;
    for (auto node : collect_nodes(ctx.sf)) {
        if (node->kind != Ast::KindCallExpression) continue;
        auto call = node->as_call_expression();
        if (call->question_dot_token) continue;
        if (!call->arguments || len(call->arguments->nodes) != 2) continue;
        if (call->arguments->nodes[0]->kind == Ast::KindSpreadElement ||
            call->arguments->nodes[1]->kind == Ast::KindSpreadElement)
            continue;
        if (!is_effect_module_api(ctx.c, call->expression, "Effect", "acquireRelease")) continue;
        EffectParts result_parts{};
        if (!strict_effect_type(ctx.c, type_at_node(ctx.c, node), result_parts) || !result_parts.a) continue;
        bool definitely_disposable = true;
        for (auto member : union_members(result_parts.a)) {
            if (!member || (member->flags() & (Checker::TypeFlagsAnyOrUnknown | Checker::TypeFlagsNever))) {
                definitely_disposable = false;
                break;
            }
        }
        if (!definitely_disposable || !ctx.c->is_type_assignable_to(result_parts.a, disposable)) continue;
        LazyFn finalizer{};
        if (!parse_lazy_fn(call->arguments->nodes[1], LZ_ATLEAST1, finalizer)) continue;
        if (len(finalizer.params) > 2) continue;
        auto param0 = finalizer.params[0];
        auto pd0 = param0 && param0->kind == Ast::KindParameter ? param0->as_parameter_declaration() : nullptr;
        if (!pd0 || !plain_parameter(param0, nullptr, nullptr) || pd0->question_token) continue;
        if (len(finalizer.params) == 2) {
            auto param1 = finalizer.params[1];
            auto pd1 = param1 && param1->kind == Ast::KindParameter ? param1->as_parameter_declaration() : nullptr;
            if (!pd1 || !plain_parameter(param1, nullptr, nullptr) || pd1->question_token) continue;
        }
        auto resource_symbol = ctx.c->get_symbol_at_location(pd0->name());
        if (!resource_symbol) continue;
        auto expression = skip_parens(finalizer.expr);
        if (!expression || expression->kind != Ast::KindCallExpression) continue;
        auto wrapper = expression->as_call_expression();
        if (wrapper->question_dot_token || !wrapper->arguments || len(wrapper->arguments->nodes) != 1) continue;
        if (wrapper->arguments->nodes[0]->kind == Ast::KindSpreadElement) continue;
        const char* wrapper_name = nullptr;
        if (is_effect_module_api(ctx.c, wrapper->expression, "Effect", "sync")) wrapper_name = "sync";
        else if (is_effect_module_api(ctx.c, wrapper->expression, "Effect", "promise")) wrapper_name = "promise";
        else continue;
        LazyFn thunk{};
        int thunk_flags = LZ_THUNK | (wrapper_name[0] == 'p' ? LZ_ALLOW_ASYNC : 0);
        if (!parse_lazy_fn(wrapper->arguments->nodes[0], thunk_flags, thunk)) continue;
        auto disposal = skip_parens(thunk.expr);
        if (!disposal || disposal->kind != Ast::KindCallExpression) continue;
        auto dc = disposal->as_call_expression();
        if (dc->question_dot_token) continue;
        if (dc->type_arguments && len(dc->type_arguments->nodes) > 0) continue;
        if (dc->arguments && len(dc->arguments->nodes) > 0) continue;
        if (!dc->expression || dc->expression->kind != Ast::KindElementAccessExpression) continue;
        auto element = dc->expression->as_element_access_expression();
        if (element->question_dot_token) continue;
        auto key = skip_parens(element->argument_expression);
        if (!key || key->kind != Ast::KindPropertyAccessExpression) continue;
        auto access = key->as_property_access_expression();
        if (access->question_dot_token || !access->name()) continue;
        auto actual_resource = ctx.c->get_symbol_at_location(skip_parens(element->expression));
        if (!actual_resource || !same_symbol(ctx.c, actual_resource, resource_symbol)) continue;
        auto access_symbol = ctx.c->get_symbol_at_location(access->expression);
        access_symbol = const_alias_target(ctx.c, alias_target_of(ctx.c, access_symbol));
        if (!same_symbol(ctx.c, access_symbol, global_symbol)) continue;
        Str protocol = access->name()->text();
        bool ok = (protocol == "dispose" && wrapper_name[0] == 's') ||
                  (protocol == "asyncDispose" && wrapper_name[0] == 'p');
        if (!ok) continue;
        add_hit(ctx, call->expression,
                "`Effect.acquireDisposable` expresses this disposable resource acquisition more directly than "
                "`Effect.acquireRelease` with a manual disposal finalizer. effect(acquireReleaseDisposable)",
                377119);
    }
}
static void rule_effectMapFlatten(RuleContext& ctx) {
    for (auto node : collect_nodes(ctx.sf)) {
        if (node->kind != Ast::KindCallExpression) continue;
        Ast::Node* subject = nullptr;
        auto steps = flows_at(ctx.c, node, subject);
        for (int i = 0; i + 1 < len(steps); ++i) {
            if (!is_effect_api2(ctx.c, steps[i].callee, "map")) continue;
            if (!is_effect_api2(ctx.c, steps[i + 1].callee, "flatten")) continue;
            if (len(steps[i + 1].args) != 0) continue;
            add_hit(ctx, steps[i + 1].callee,
                    "`Effect.map` + `Effect.flatten` is the same as `Effect.flatMap` that expresses the same steps "
                    "more directly. effect(effectMapFlatten)",
                    377086);
        }
    }
}
static const char* cause_constructor_name(Checker::Checker* c, Ast::Node* callee_expression,
                                          Ast::Node* call_node) {
    if (!callee_expression || !is_effect_module_api(c, callee_expression, "Cause", "fail"))
        if (!callee_expression || !is_effect_module_api(c, callee_expression, "Cause", "die"))
            return nullptr;
    if (call_node && call_node->kind == Ast::KindCallExpression) {
        auto call = call_node->as_call_expression();
        if (!call->arguments || len(call->arguments->nodes) != 1) return nullptr;
        if (call->arguments->nodes[0]->kind == Ast::KindSpreadElement) return nullptr;
    }
    if (is_effect_module_api(c, callee_expression, "Cause", "die")) return "die";
    return "fail";
}
static const char* cause_constructor_call_name(Checker::Checker* c, Ast::Node* node) {
    node = skip_parens(node);
    if (!node || node->kind != Ast::KindCallExpression) return nullptr;
    auto call = node->as_call_expression();
    return cause_constructor_name(c, call->expression, node);
}
static void add_fail_cause_hit(RuleContext& ctx, Ast::Node* anchor, const char* cause, bool sync) {
    Str repl = sstr(cause) + sstr(sync ? "Sync" : "");
    Str source = sstr(sync ? "failCauseSync" : "failCause");
    Str msg = Str("`Effect.") + repl + "` expresses this failure directly instead of wrapping `Cause." + sstr(cause) +
              "` in `Effect." + source + "`. effect(failCauseToConstructor)";
    add_hit(ctx, anchor, msg, 377155);
}
static const char* lazy_body_cause_constructor(Checker::Checker* c, Ast::Node* body) {
    body = skip_parens(body);
    if (!body) return nullptr;
    if (const char* direct = cause_constructor_call_name(c, body)) return direct;
    Ast::Node* subject = nullptr;
    auto steps = flows_at(c, body, subject);
    if (!len(steps)) return nullptr;
    auto& last = steps[len(steps) - 1];
    if (len(last.args) != 0) return nullptr;
    return cause_constructor_name(c, last.callee, last.call);
}
static bool is_v4_lazy_fail_thunk(Checker::Checker* c, Ast::Node* node, const char*& cause_out) {
    node = skip_parens(node);
    LazyFn lazy{};
    if (!parse_lazy_fn(node, LZ_THUNK, lazy)) return false;
    if (lazy.node->type()) return false;
    const char* cause = lazy_body_cause_constructor(c, lazy.expr);
    if (!cause || std::strcmp(cause, "fail") != 0) return false;
    cause_out = cause;
    return true;
}
static void rule_failCauseToConstructor(RuleContext& ctx) {
    if (!is_effect_v4(ctx.c)) return;
    for (auto node : collect_nodes(ctx.sf)) {
        if (node->kind != Ast::KindCallExpression) continue;
        auto call = node->as_call_expression();
        bool no_outer_type_args = !call->type_arguments || len(call->type_arguments->nodes) == 0;
        // Direct Effect.failCause(Cause.fail(...) / Cause.die(...)).
        if (no_outer_type_args && call->arguments && len(call->arguments->nodes) == 1 &&
            is_effect_module_api(ctx.c, call->expression, "Effect", "failCause")) {
            if (const char* cause = cause_constructor_call_name(ctx.c, call->arguments->nodes[0]))
                add_fail_cause_hit(ctx, call->expression, cause, false);
        }
        // Direct Effect.failCauseSync(() => Cause.fail(...)).
        if (no_outer_type_args && call->arguments && len(call->arguments->nodes) == 1 &&
            is_effect_module_api(ctx.c, call->expression, "Effect", "failCauseSync")) {
            const char* cause = nullptr;
            if (is_v4_lazy_fail_thunk(ctx.c, call->arguments->nodes[0], cause))
                add_fail_cause_hit(ctx, call->expression, cause, true);
        }
        Ast::Node* subject = nullptr;
        auto steps = flows_at(ctx.c, node, subject);
        for (int i = 0; i < len(steps); ++i) {
            auto& st = steps[i];
            if (len(st.args) != 0) continue;
            if (is_effect_module_api(ctx.c, st.callee, "Effect", "failCause")) {
                if (step_has_explicit_type_args(st)) continue;
                const char* cause = nullptr;
                if (i > 0 && len(steps[i - 1].args) == 0)
                    cause = cause_constructor_name(ctx.c, steps[i - 1].callee, steps[i - 1].call);
                if (!cause && i == 0)
                    cause = cause_constructor_call_name(ctx.c, subject);
                if (cause) add_fail_cause_hit(ctx, st.callee, cause, false);
            } else if (is_effect_module_api(ctx.c, st.callee, "Effect", "failCauseSync")) {
                if (step_has_explicit_type_args(st)) continue;
                if (i != 0) continue;
                const char* cause = nullptr;
                if (is_v4_lazy_fail_thunk(ctx.c, subject, cause))
                    add_fail_cause_hit(ctx, st.callee, cause, true);
            }
        }
    }
}
static bool is_global_error_type(Checker::Checker* c, Checker::Type* t) {
    if (!t || (t->flags_ & (Checker::TypeFlagsAny | Checker::TypeFlagsUnknown))) return false;
    auto error_symbol = c->resolve_name(nullptr, sstr("Error"), Ast::SymbolFlagsType, nullptr, false, false);
    if (!error_symbol) return false;
    auto global_error_type = c->get_declared_type_of_symbol(error_symbol);
    if (!global_error_type) return false;
    return c->is_type_assignable_to(t, global_error_type) && c->is_type_assignable_to(global_error_type, t);
}
static void rule_globalErrorInEffectFailure(RuleContext& ctx) {
    for (auto node : collect_nodes(ctx.sf)) {
        if (node->kind != Ast::KindNewExpression) continue;
        auto new_type = type_at_node(ctx.c, node);
        if (!new_type || !is_global_error_type(ctx.c, new_type)) continue;
        bool report = false;
        for (auto cur = node->parent; cur; cur = cur->parent) {
            auto ancestor_type = type_at_node(ctx.c, cur);
            EffectParts parts{};
            if (!ancestor_type || !effect_type(ctx.c, ancestor_type, parts)) continue;
            for (auto m : union_members(parts.e))
                if (is_global_error_type(ctx.c, m)) {
                    report = true;
                    break;
                }
            break;
        }
        if (report)
            add_hit(ctx, node,
                    "Global 'Error' loses type safety as untagged errors merge together in the Effect failure "
                    "channel. Consider using a tagged error and optionally wrapping the original in a 'cause' "
                    "property. effect(globalErrorInEffectFailure)",
                    377023);
    }
}
static void rule_globalErrorInEffectCatch(RuleContext& ctx) {
    static const char* apis[] = {"tryPromise", "try", "tryMap", "tryMapPromise"};
    for (auto node : collect_nodes(ctx.sf)) {
        if (node->kind != Ast::KindCallExpression) continue;
        auto call = node->as_call_expression();
        bool is_api = false;
        for (auto api : apis)
            if (is_effect_api2(ctx.c, call->expression, api)) {
                is_api = true;
                break;
            }
        if (!is_api) continue;
        auto sig = ctx.c->get_resolved_signature(node, nullptr, Checker::CheckModeNormal);
        if (!sig || !len(sig->parameters)) continue;
        auto param_type = ctx.c->get_type_of_symbol(sig->parameters[0]);
        if (!param_type) continue;
        bool reported = false;
        for (auto object_type : union_members(param_type)) {
            auto catch_symbol = ctx.c->get_property_of_type(object_type, sstr("catch"));
            if (!catch_symbol) continue;
            auto catch_type = ctx.c->get_type_of_symbol(catch_symbol);
            if (!catch_type) continue;
            auto signatures = ctx.c->get_signatures_of_type(catch_type, Checker::SignatureKindCall);
            if (!len(signatures)) continue;
            auto return_type = ctx.c->get_return_type_of_signature(signatures[0]);
            if (!is_global_error_type(ctx.c, return_type)) continue;
            Str callee_text =
                ctx.sf->text().sub(error_start(ctx.sf, call->expression), error_end(ctx.sf, call->expression));
            Strings::Builder b;
            b.write_string(sstr("The `catch` callback in `"));
            b.write_string(callee_text);
            b.write_string(sstr("` returns the global `Error` type. Untagged errors merge together in the Effect "
                                "error channel and lose type-level distinction; a tagged error preserves that "
                                "distinction and can wrap the original error in a `cause` property. "
                                "effect(globalErrorInEffectCatch)"));
            add_hit(ctx, call->expression, copy_str(b.view()), 377022);
            reported = true;
            break;
        }
        (void)reported;
    }
}
static bool thunk_type_returns_promise(Checker::Checker* c, Checker::Type* t) {
    for (auto m : union_members(t))
        for (auto sig : c->get_signatures_of_type(m, Checker::SignatureKindCall)) {
            auto rt = c->get_return_type_of_signature(sig);
            if (rt && is_reference_to_global_promise(c, rt)) return true;
        }
    return false;
}
static void rule_lazyPromiseInEffectSync(RuleContext& ctx) {
    auto report = [&](Ast::Node* location) {
        add_hit(ctx, location,
                "This `Effect.sync` thunk returns a Promise. Use `Effect.promise` or `Effect.tryPromise` to represent "
                "async work. effect(lazyPromiseInEffectSync)",
                377082);
    };
    for (auto node : collect_nodes(ctx.sf)) {
        if (node->kind != Ast::KindCallExpression) continue;
        auto call = node->as_call_expression();
        if (is_effect_api2(ctx.c, call->expression, "sync") && call->arguments &&
            len(call->arguments->nodes) == 1) {
            auto arg = call->arguments->nodes[0];
            auto t = type_at_node(ctx.c, arg);
            if (!t) t = ctx.c->get_type_of_expression(arg);
            if (thunk_type_returns_promise(ctx.c, t)) report(arg);
        }
        static const char* const flow_names[] = {"pipe", "sync"};
        if (!node_mentions_step(node, flow_names, 2)) continue;
        Ast::Node* subject = nullptr;
        auto steps = flows_at(ctx.c, node, subject);
        for (int i = 0; i < len(steps); ++i) {
            auto& st = steps[i];
            if (len(st.args) != 0 || step_has_explicit_type_args(st)) continue;
            if (!is_effect_api2(ctx.c, st.callee, "sync")) continue;
            Checker::Type* t = nullptr;
            Ast::Node* location = st.callee;
            if (i == 0) {
                location = subject;
                t = type_at_node(ctx.c, subject);
                if (!t) t = ctx.c->get_type_of_expression(subject);
            } else {
                auto& prev = steps[i - 1];
                if (prev.call) {
                    t = ctx.c->get_type_of_expression(prev.call);
                } else if (prev.callee) {
                    auto pt = ctx.c->get_type_of_expression(prev.callee);
                    auto sigs = pt ? ctx.c->get_signatures_of_type(pt, Checker::SignatureKindCall) : Slice<Checker::Signature*>{};
                    if (len(sigs) > 0) t = ctx.c->get_return_type_of_signature(sigs[0]);
                }
            }
            if (thunk_type_returns_promise(ctx.c, t)) report(location);
        }
    }
}
static bool metric_update_call(Checker::Checker* c, Ast::Node* node, Ast::Node*& metric, Ast::Node*& input) {
    node = skip_parens(node);
    if (!node || node->kind != Ast::KindCallExpression) return false;
    if (node->flags & Ast::NodeFlagsOptionalChain) return false;
    auto call = node->as_call_expression();
    if (call->type_arguments && len(call->type_arguments->nodes) > 0) return false;
    if (!call->arguments || len(call->arguments->nodes) != 2) return false;
    for (auto a : call->arguments->nodes)
        if (!a || a->kind == Ast::KindSpreadElement) return false;
    if (!is_effect_module_api(c, call->expression, "Metric", "update")) return false;
    metric = call->arguments->nodes[0];
    input = call->arguments->nodes[1];
    return true;
}
static bool stable_metric_at(Checker::Checker* c, Ast::Node* metric, Ast::Node* location) {
    metric = skip_parens(metric);
    if (!metric || metric->kind != Ast::KindIdentifier) return false;
    auto sym = c->get_symbol_at_location(metric);
    if (!sym) return false;
    auto target = alias_target_of(c, sym);
    if (target) {
        for (auto d : target->declarations()) {
            if (!d) continue;
            if (d->kind == Ast::KindImportSpecifier || d->kind == Ast::KindNamespaceImport) return true;
        }
        auto decl = target->value_declaration();
        if (decl && decl->kind == Ast::KindVariableDeclaration && decl->parent &&
            decl->parent->kind == Ast::KindVariableDeclarationList &&
            (decl->parent->flags & Ast::NodeFlagsConst)) {
            auto df = Ast::get_source_file_of_node(decl);
            auto lf = Ast::get_source_file_of_node(location);
            if (df && df == lf && decl->end() <= location->pos()) return true;
        }
    }
    return false;
}
static bool function_uses_own_bindings(Checker::Checker* c, Ast::Node* fn, Ast::Node* root) {
    if (!fn || !root || fn->kind == Ast::KindArrowFunction) return false;
    if (fn->kind == Ast::KindFunctionExpression && fn->name()) {
        auto nsym = c->get_symbol_at_location(fn->name());
        if (nsym && node_references_symbol(c, root, nsym)) return true;
    }
    Ast::Symbol* args_sym = c->arguments_symbol;
    bool found = false;
    walk(root, [&](Ast::Node* n) {
        if (found) return;
        if (n->kind == Ast::KindThisKeyword || n->kind == Ast::KindSuperKeyword) {
            if (Ast::get_this_container(n, false, false) == fn) found = true;
            return;
        }
        if (n->kind == Ast::KindMetaProperty) {
            if (n->as_meta_property()->keyword_token == Ast::KindNewKeyword &&
                Ast::get_new_target_container(n) == fn)
                found = true;
            return;
        }
        if (n->kind == Ast::KindShorthandPropertyAssignment) {
            auto value_sym = shorthand_value_symbol(c, n);
            if (value_sym && args_sym && same_symbol(c, value_sym, args_sym) &&
                Ast::get_this_container(n, false, false) == fn)
                found = true;
            return;
        }
        if (n->kind == Ast::KindIdentifier && args_sym) {
            if (n->parent && n->parent->kind == Ast::KindShorthandPropertyAssignment && n->parent->name() == n)
                return;
            auto s = c->get_symbol_at_location(n);
            if (s && same_symbol(c, s, args_sym) && Ast::get_this_container(n, false, false) == fn)
                found = true;
        }
    });
    return found;
}
static void rule_manualMetricTapToTrack(RuleContext& ctx) {
    if (!is_effect_v4(ctx.c)) return;
    for (auto node : collect_nodes(ctx.sf)) {
        if (node->kind != Ast::KindCallExpression) continue;
        Ast::Node* subject = nullptr;
        auto steps = flows_at(ctx.c, node, subject);
        for (auto& st : steps) {
            if (len(st.args) != 1 || step_has_explicit_type_args(st)) continue;
            const char* track = nullptr;
            const char* channel = nullptr;
            bool is_tap = false;
            if (is_effect_api2(ctx.c, st.callee, "tap")) { track = "trackSuccesses"; channel = "success"; is_tap = true; }
            else if (is_effect_api2(ctx.c, st.callee, "tapError")) { track = "trackErrors"; channel = "error"; }
            else if (is_effect_api2(ctx.c, st.callee, "tapDefect")) { track = "trackDefects"; channel = "defect"; }
            if (!track) continue;
            Ast::Node *metric = nullptr, *input = nullptr;
            LazyFn cb{};
            bool is_lazy = parse_lazy_fn(st.args[0], LZ_NONE, cb);
            if (!is_lazy) {
                if (!is_tap || !metric_update_call(ctx.c, st.args[0], metric, input)) continue;
            } else {
                if (!metric_update_call(ctx.c, cb.expr, metric, input)) continue;
                if (!stable_metric_at(ctx.c, metric, st.callee)) continue;
                bool has_this = false;
                for (auto p : cb.params)
                    if (!p || p->kind != Ast::KindParameter || Ast::is_this_parameter(p)) { has_this = true; break; }
                if (has_this) continue;
                if (cb.node->kind == Ast::KindFunctionExpression) {
                    bool own = function_uses_own_bindings(ctx.c, cb.node, input);
                    if (!own)
                        for (auto p : cb.params)
                            if (function_uses_own_bindings(ctx.c, cb.node, p)) { own = true; break; }
                    if (own) continue;
                }
            }
            Str msg = Str("`Effect.") + sstr(track) +
                      "` expresses recording a metric on every " + sstr(channel) +
                      " directly. effect(manualMetricTapToTrack)";
            add_hit(ctx, st.callee, msg, 377154);
        }
    }
}
static bool is_void_expression_node(Ast::Node* n) {
    n = skip_parens(n);
    if (!n) return false;
    if (n->kind == Ast::KindIdentifier && n->text() == "undefined") return true;
    if (n->kind == Ast::KindVoidExpression) {
        auto operand = skip_parens(n->as_void_expression()->expression);
        return operand && operand->kind == Ast::KindNumericLiteral && operand->text() == "0";
    }
    return false;
}
static void rule_mapConstToAs(RuleContext& ctx) {
    for (auto node : collect_nodes(ctx.sf)) {
        if (node->kind != Ast::KindCallExpression) continue;
        static const char* const flow_names[] = {"pipe", "map"};
        if (!node_mentions_step(node, flow_names, 2)) continue;
        Ast::Node* subject = nullptr;
        auto steps = flows_at(ctx.c, node, subject);
        for (auto& st : steps) {
            if (len(st.args) != 1 || step_has_explicit_type_args(st)) continue;
            if (!is_effect_api2(ctx.c, st.callee, "map")) continue;
            LazyFn cb{};
            if (!parse_lazy_fn(st.args[0], LZ_ATMOST1, cb)) continue;
            if (cb.node->type()) continue;
            if (len(cb.params) == 1) {
                auto p = cb.params[0];
                if (!p || p->kind != Ast::KindParameter || Ast::is_this_parameter(p) ||
                    !plain_parameter(p, nullptr, nullptr))
                    continue;
            }
            auto value = skip_parens(cb.expr);
            if (is_void_expression_node(value)) continue;
            if (!is_stable_expression_at(ctx.c, value, st.callee)) continue;
            add_hit(ctx, st.callee,
                    "`Effect.as` expresses replacing the success value with a constant directly. "
                    "effect(mapConstToAs)",
                    377152);
        }
    }
}
static void rule_mapMapErrorToMapBoth(RuleContext& ctx) {
    for (auto node : collect_nodes(ctx.sf)) {
        if (node->kind != Ast::KindCallExpression) continue;
        Ast::Node* subject = nullptr;
        auto steps = flows_at(ctx.c, node, subject);
        struct MapStep { const char* name; bool failure; bool eager; };
        auto classify = [&](FlowStep& st, MapStep& out) -> bool {
            if (len(st.args) != 1 || st.args[0]->kind == Ast::KindSpreadElement) return false;
            static const MapStep candidates[] = {
                {"map", false, false}, {"mapError", true, false},
                {"mapEager", false, true}, {"mapErrorEager", true, true},
            };
            for (auto& c : candidates) {
                if (is_effect_api2(ctx.c, st.callee, c.name)) {
                    out = c;
                    return true;
                }
            }
            return false;
        };
        int next = 0;
        for (int i = 0; i + 1 < len(steps); ++i) {
            if (i < next) continue;
            MapStep a{}, b{};
            if (!classify(steps[i], a) || !classify(steps[i + 1], b)) continue;
            if (a.failure == b.failure || a.eager != b.eager) continue;
            next = i + 2;
            const char* replacement = a.eager ? "mapBothEager" : "mapBoth";
            Str msg = Str("`Effect.") + sstr(a.name) + "` + `Effect." + sstr(b.name) +
                      "` transform the success and failure channels one step at a time; `Effect." +
                      sstr(replacement) +
                      "` expresses both transformations in a single step. effect(mapMapErrorToMapBoth)";
            add_hit(ctx, steps[i + 1].callee, msg, 377153);
        }
    }
}
static void rule_matchBooleanToIsSuccess(RuleContext& ctx) {
    for (auto node : collect_nodes(ctx.sf)) {
        if (node->kind != Ast::KindCallExpression) continue;
        Ast::Node* subject = nullptr;
        auto steps = flows_at(ctx.c, node, subject);
        for (auto& st : steps) {
            if (len(st.args) != 1) continue;
            const char* match_name = nullptr;
            if (is_effect_api2(ctx.c, st.callee, "match")) match_name = "match";
            else if (is_effect_api2(ctx.c, st.callee, "matchEager")) match_name = "matchEager";
            if (!match_name) continue;
            auto on_failure = object_literal_property_initializer(st.args[0], "onFailure");
            auto on_success = object_literal_property_initializer(st.args[0], "onSuccess");
            if (!on_failure || !on_success) continue;
            bool fail_v = false, succ_v = false;
            if (!bool_literal_handler(on_failure, fail_v) || !bool_literal_handler(on_success, succ_v)) continue;
            if (succ_v == fail_v) continue;
            bool is_success = succ_v;
            const char* api = is_success ? "isSuccess" : "isFailure";
            Str msg = Str("`Effect.") + sstr(api) +
                      "` expresses this check more directly than `Effect." + sstr(match_name) +
                      "` folding to complementary boolean literals. effect(matchBooleanToIsSuccess)";
            add_hit(ctx, st.callee, msg, is_success ? 377173 : 377174);
        }
    }
}
struct ReifyingKind {
    const char* replacement{};
    bool failure{};
};
static bool reifying_constructor(Checker::Checker* c, Ast::Node* node, ReifyingKind& out) {
    if (!node) return false;
    if (is_effect_module_api(c, node, "Result", "succeed")) out = {"result", false};
    else if (is_effect_module_api(c, node, "Result", "fail")) out = {"result", true};
    else if (is_effect_module_api(c, node, "Option", "some")) out = {"option", false};
    else if (is_effect_module_api(c, node, "Option", "none")) out = {"option", true};
    else if (is_effect_module_api(c, node, "Either", "right")) out = {"either", false};
    else if (is_effect_module_api(c, node, "Either", "left")) out = {"either", true};
    else return false;
    return true;
}
static bool is_reifying_none_call(Checker::Checker* c, Ast::Node* node) {
    node = skip_parens(node);
    if (!node || node->kind != Ast::KindCallExpression) return false;
    auto call = node->as_call_expression();
    if (call->arguments && len(call->arguments->nodes) != 0) return false;
    ReifyingKind k{};
    return reifying_constructor(c, call->expression, k) && k.failure && strcmp(k.replacement, "option") == 0;
}
static bool unwrap_identity_forwarder(Checker::Checker* c, Ast::Node* node, Ast::Node*& target) {
    node = skip_parens(node);
    if (!node) return false;
    LazyFn lazy{};
    if (!parse_lazy_fn(node, LZ_ATMOST1 | LZ_ATLEAST1, lazy)) {
        target = node;
        return true;
    }
    if (len(lazy.params) != 1 || !plain_parameter(lazy.params[0], nullptr, nullptr)) return false;
    auto param_sym = c->get_symbol_at_location(lazy.params[0]->as_parameter_declaration()->name());
    if (!param_sym) return false;
    auto same_param = [&](Ast::Node* arg) -> bool {
        arg = skip_parens(arg);
        if (!arg || arg->kind != Ast::KindIdentifier) return false;
        auto s = c->get_symbol_at_location(arg);
        return s && same_symbol(c, s, param_sym);
    };
    auto expr = skip_parens(lazy.expr);
    if (!expr || expr->kind != Ast::KindCallExpression) return false;
    auto call = expr->as_call_expression();
    if (call->type_arguments && len(call->type_arguments->nodes) > 0) return false;
    if (!call->arguments) return false;
    auto args = call->arguments->nodes;
    auto callee = skip_parens(call->expression);
    if (!callee) return false;
    bool is_pipe_method = callee->kind == Ast::KindPropertyAccessExpression &&
                          callee->as_property_access_expression()->name() &&
                          callee->as_property_access_expression()->name()->text() == "pipe";
    if (is_pipe_method && len(args) == 1 && same_param(callee->as_property_access_expression()->expression)) {
        target = skip_parens(args[0]);
    } else if (len(args) == 2 && same_param(args[0]) &&
               (is_effect_package_export(c, callee, "pipe") || is_pipe_method)) {
        target = skip_parens(args[1]);
    } else if (len(args) == 1 && !is_pipe_method && same_param(args[0])) {
        target = callee;
    } else {
        return false;
    }
    return target != nullptr;
}
static bool has_plain_handler_parameters(LazyFn& lazy) {
    return len(lazy.params) == 0 || plain_parameter(lazy.params[0], nullptr, nullptr);
}
static bool reifying_handler(Checker::Checker* c, Ast::Node* node, ReifyingKind& out) {
    node = skip_parens(node);
    if (!node) return false;
    Ast::Node* target = nullptr;
    if (unwrap_identity_forwarder(c, node, target) && reifying_constructor(c, target, out)) return true;
    LazyFn lazy{};
    if (!parse_lazy_fn(node, LZ_ATMOST1, lazy) || !has_plain_handler_parameters(lazy)) return false;
    if (!is_reifying_none_call(c, lazy.expr)) return false;
    out = {"option", true};
    return true;
}
static bool reifying_success_constructor(Checker::Checker* c, Ast::Node* node, ReifyingKind& out) {
    if (!node || node->kind != Ast::KindCallExpression) return false;
    auto call = node->as_call_expression();
    if (!call->arguments || len(call->arguments->nodes) != 1 ||
        call->arguments->nodes[0]->kind == Ast::KindSpreadElement)
        return false;
    ReifyingKind k{};
    if (!reifying_constructor(c, call->expression, k)) return false;
    if (strcmp(k.replacement, "option") == 0 && k.failure) return false;
    out = k;
    return true;
}
static bool match_handler_uses_param(Checker::Checker* c, LazyFn& lazy, Ast::Node* node) {
    if (len(lazy.params) != 1) return false;
    auto pd = lazy.params[0]->as_parameter_declaration();
    return same_identifier_symbol(c, pd->name(), node);
}
static bool succeed_reifying_handler(Checker::Checker* c, Ast::Node* node, ReifyingKind& out) {
    LazyFn lazy{};
    if (!parse_lazy_fn(node, LZ_ATMOST1, lazy) || !has_plain_handler_parameters(lazy)) return false;
    auto expr = skip_parens(lazy.expr);
    if (!expr) return false;
    // Effect.succeed(<constructor>(...)) or Effect.succeed(Option.none()).
    if (expr->kind == Ast::KindCallExpression) {
        auto call = expr->as_call_expression();
        if (is_effect_api2(c, call->expression, "succeed") &&
            (!call->type_arguments || len(call->type_arguments->nodes) == 0) &&
            call->arguments && len(call->arguments->nodes) == 1 &&
            call->arguments->nodes[0]->kind != Ast::KindSpreadElement) {
            auto arg = skip_parens(call->arguments->nodes[0]);
            if (is_reifying_none_call(c, arg)) {
                out = {"option", true};
                return true;
            }
            ReifyingKind k{};
            if (reifying_success_constructor(c, arg, k)) {
                auto inner = arg->as_call_expression();
                auto val = skip_parens(inner->arguments->nodes[0]);
                if (match_handler_uses_param(c, lazy, val)) {
                    out = k;
                    return true;
                }
            }
        }
    }
    Ast::Node* subject = nullptr;
    auto steps = flows_at(c, expr, subject);
    auto is_succeed_step = [&](FlowStep& st) -> bool {
        return len(st.args) == 0 && !step_has_explicit_type_args(st) &&
               is_effect_api2(c, st.callee, "succeed");
    };
    if (len(steps) == 1 && is_succeed_step(steps[0]) && is_reifying_none_call(c, subject)) {
        out = {"option", true};
        return true;
    }
    if (len(steps) == 1 && is_succeed_step(steps[0]) && len(lazy.params) == 1) {
        auto subj = skip_parens(subject);
        if (subj && subj->kind == Ast::KindCallExpression) {
            auto sc = subj->as_call_expression();
            if (sc->arguments && len(sc->arguments->nodes) == 1 &&
                sc->arguments->nodes[0]->kind != Ast::KindSpreadElement) {
                ReifyingKind k{};
                if (reifying_constructor(c, sc->expression, k) &&
                    !(strcmp(k.replacement, "option") == 0 && k.failure) &&
                    match_handler_uses_param(c, lazy, skip_parens(sc->arguments->nodes[0]))) {
                    out = k;
                    return true;
                }
            }
        }
    }
    if (len(steps) == 2 && is_succeed_step(steps[1]) && len(steps[0].args) == 0 &&
        !step_has_explicit_type_args(steps[0]) && len(lazy.params) == 1 &&
        same_identifier_symbol(c, lazy.params[0]->as_parameter_declaration()->name(), subject)) {
        ReifyingKind k{};
        if (reifying_constructor(c, steps[0].callee, k) &&
            !(strcmp(k.replacement, "option") == 0 && k.failure)) {
            out = k;
            return true;
        }
    }
    return false;
}
static bool match_handlers_valid(ReifyingKind on_failure, ReifyingKind on_success) {
    return on_failure.failure && !on_success.failure &&
           strcmp(on_failure.replacement, on_success.replacement) == 0;
}
static void rule_matchToResultOrOption(RuleContext& ctx) {
    for (auto node : collect_nodes(ctx.sf)) {
        if (node->kind != Ast::KindCallExpression) continue;
        Ast::Node* subject = nullptr;
        auto steps = flows_at(ctx.c, node, subject);
        for (int i = 0; i < len(steps); ++i) {
            auto& st = steps[i];
            bool is_match = is_effect_api2(ctx.c, st.callee, "match");
            bool is_match_effect = is_effect_api2(ctx.c, st.callee, "matchEffect");
            if ((is_match || is_match_effect) && len(st.args) == 1) {
                auto options = skip_parens(st.args[0]);
                if (!options || options->kind != Ast::KindObjectLiteralExpression) continue;
                auto props = options->as_object_literal_expression()->properties;
                if (!props || len(props->nodes) != 2) continue;
                Ast::Node *on_failure = nullptr, *on_success = nullptr;
                if (!object_has_property_assignment(options, "onFailure", on_failure) ||
                    !object_has_property_assignment(options, "onSuccess", on_success))
                    continue;
                ReifyingKind f{}, s{};
                bool ok = is_match_effect ? (succeed_reifying_handler(ctx.c, on_failure, f) &&
                                             succeed_reifying_handler(ctx.c, on_success, s))
                                          : (reifying_handler(ctx.c, on_failure, f) &&
                                             reifying_handler(ctx.c, on_success, s));
                if (!ok || !match_handlers_valid(f, s)) continue;
                const char* source = is_match_effect ? "matchEffect" : "match";
                Str msg = Str("`Effect.") + sstr(s.replacement) +
                          "` reifies the outcome directly; these `Effect." + sstr(source) +
                          "` handlers only wrap the value and the error. effect(matchToResultOrOption)";
                add_hit(ctx, st.callee, msg, 377175);
                continue;
            }
            if (i + 1 >= len(steps)) continue;
            if (!is_effect_api2(ctx.c, st.callee, "map") || len(st.args) != 1) continue;
            auto& catch_step = steps[i + 1];
            const char* catch_name = nullptr;
            if (is_effect_api2(ctx.c, catch_step.callee, "catch")) catch_name = "catch";
            else if (is_effect_api2(ctx.c, catch_step.callee, "catchAll")) catch_name = "catchAll";
            if (!catch_name || len(catch_step.args) != 1) continue;
            ReifyingKind s{}, f{};
            if (!reifying_handler(ctx.c, st.args[0], s) ||
                !succeed_reifying_handler(ctx.c, catch_step.args[0], f) ||
                !match_handlers_valid(f, s))
                continue;
            Str source = Str("map/") + sstr(catch_name);
            Str msg = Str("`Effect.") + sstr(s.replacement) +
                      "` reifies the outcome directly; these `Effect." + source +
                      "` handlers only wrap the value and the error. effect(matchToResultOrOption)";
            add_hit(ctx, catch_step.callee, msg, 377175);
        }
    }
}
static void rule_nestedEffectGenYield(RuleContext& ctx) {
    for (auto node : collect_nodes(ctx.sf)) {
        if (node->kind != Ast::KindYieldExpression) continue;
        auto y = node->as_yield_expression();
        if (!y->asterisk_token || !y->expression) continue;
        bool in_gen = false;
        for (auto cur = node; cur; cur = cur->parent) {
            if (!Ast::is_function_like(cur)) continue;
            if (function_arg_of_effect_api(ctx.c, cur, nullptr)) in_gen = true;
            break;
        }
        if (!in_gen) continue;
        auto expr = skip_parens(y->expression);
        if (!expr || expr->kind != Ast::KindCallExpression) continue;
        auto call = expr->as_call_expression();
        if (!is_effect_api2(ctx.c, call->expression, "gen")) continue;
        add_hit(ctx, expr,
                "This `yield*` is applied to a nested `Effect.gen(...)` that can be inlined in the parent Effect "
                "generator context. effect(nestedEffectGenYield)",
                377083);
    }
}
static bool tuple_has_variable_element(Checker::Type* t) {
    if (!t) return false;
    auto target = t->target();
    auto tuple = target ? target->as_tuple_type() : nullptr;
    if (!tuple) return false;
    for (int i = 0; i < len(tuple->element_infos); ++i)
        if (tuple->element_infos[i].flags & Checker::ElementFlagsVariable) return true;
    return false;
}
static bool is_fixed_length_tuple(Checker::Type* t) {
    return t && Checker::is_tuple_type(t) && !tuple_has_variable_element(t);
}
static bool is_global_array_type(Checker::Checker* c, Checker::Type* t) {
    if (!t) return false;
    if (c->global_array_type && c->is_reference_to_type(t, c->global_array_type)) return true;
    if (c->global_readonly_array_type && c->is_reference_to_type(t, c->global_readonly_array_type)) return true;
    return false;
}
static bool is_variable_length_array_type_impl(Checker::Checker* c, Checker::Type* t, int depth) {
    if (!t || depth > 32) return false;
    if (t->flags() & Checker::TypeFlagsUnion) {
        auto members = t->types();
        for (auto m : members)
            if (!is_variable_length_array_type_impl(c, m, depth + 1)) return false;
        return true;
    }
    if (t->flags() & Checker::TypeFlagsIntersection) {
        auto members = t->types();
        for (auto m : members)
            if (is_fixed_length_tuple(m)) return false;
        for (auto m : members)
            if (is_variable_length_array_type_impl(c, m, depth + 1)) return true;
        return false;
    }
    if (t->flags() & Checker::TypeFlagsInstantiable) {
        auto constraint = c->get_base_constraint_of_type(t);
        return constraint && constraint != t && is_variable_length_array_type_impl(c, constraint, depth + 1);
    }
    if (is_global_array_type(c, t)) return true;
    return Checker::is_tuple_type(t) && tuple_has_variable_element(t);
}
static bool is_variable_length_array_type(Checker::Checker* c, Checker::Type* t) {
    return is_variable_length_array_type_impl(c, t, 0);
}
static bool constraint_members(Checker::Checker* c, Checker::Type* t, Slice<Checker::Type*>& out) {
    if (t && (t->flags() & Checker::TypeFlagsInstantiable)) {
        auto constraint = c->get_base_constraint_of_type(t);
        if (constraint) t = constraint;
    }
    out = union_members(t);
    return len(out) > 0;
}
static bool is_variable_length_list_type(Checker::Checker* c, Checker::Type* t, int depth = 0) {
    if (!t || depth > 32) return false;
    Slice<Checker::Type*> members{};
    if (!constraint_members(c, t, members)) return false;
    for (auto m : members) {
        Slice<Checker::Type*> constrained{};
        if (!constraint_members(c, m, constrained)) return false;
        for (auto cm : constrained) {
            if (cm->flags() & Checker::TypeFlagsInstantiable) return false;
            if (!is_global_array_type(c, cm) &&
                !(Checker::is_tuple_type(cm) && tuple_has_variable_element(cm)))
                return false;
        }
    }
    return true;
}
static bool in_effect_object_try_callback(Checker::Checker* c, Ast::Node* node) {
    for (auto cur = node; cur; cur = cur->parent) {
        if (!Ast::is_function_like(cur)) continue;
        auto p = cur->parent;
        while (p && Ast::is_parenthesized_expression(p)) p = p->parent;
        if (!p || p->kind != Ast::KindPropertyAssignment) return false;
        auto obj = p->parent;
        if (!obj || obj->kind != Ast::KindObjectLiteralExpression) return false;
        auto call = obj->parent;
        if (!call || call->kind != Ast::KindCallExpression) return false;
        auto cc = call->as_call_expression();
        if (!cc->arguments || len(cc->arguments->nodes) < 1 || cc->arguments->nodes[0] != obj) return false;
        return is_effect_api2(c, cc->expression, "try") || is_effect_api2(c, cc->expression, "tryPromise");
    }
    return false;
}
static void rule_promiseInEffect(RuleContext& ctx, bool any) {
    for (auto node : collect_nodes(ctx.sf)) {
        if (node->kind != Ast::KindCallExpression) continue;
        auto call = node->as_call_expression();
        const char* method = nullptr;
        if (any) {
            if (is_global_member(ctx.c, call->expression, "Promise", "race")) method = "race";
            else if (is_global_member(ctx.c, call->expression, "Promise", "any")) method = "any";
        } else {
            if (is_global_member(ctx.c, call->expression, "Promise", "all")) method = "all";
            else if (is_global_member(ctx.c, call->expression, "Promise", "allSettled")) method = "allSettled";
        }
        if (!method) continue;
        if (!in_effect_context(node) && !in_effect_object_try_callback(ctx.c, node)) continue;
        if (!call->arguments || len(call->arguments->nodes) < 1) continue;
        auto arg0 = call->arguments->nodes[0];
        if (!arg0 || arg0->kind == Ast::KindSpreadElement) continue;
        auto input = ctx.c->get_type_of_expression(arg0);
        Str msg;
        if (any) {
            if (!is_variable_length_list_type(ctx.c, input)) continue;
            if (strcmp(method, "race") == 0)
                msg = sstr("This Effect code races promises with `Promise.race`; the losing promises keep running and "
                           "are not interrupted. Use `Effect.raceAllFirst` over Effect values instead. "
                           "effect(promiseRaceInEffect)");
            else
                msg = sstr("This Effect code races promises with `Promise.any`; the losing promises keep running and "
                           "are not interrupted. Use `Effect.raceAll` over Effect values instead. "
                           "effect(promiseRaceInEffect)");
        } else {
            if (!is_variable_length_array_type(ctx.c, input)) continue;
            if (strcmp(method, "all") == 0)
                msg = sstr("`Promise.all` starts every promise at once with no concurrency bound, and they keep "
                           "running when the fiber is interrupted. Use `Effect.forEach` with a concurrency option "
                           "instead. effect(promiseAllInEffect)");
            else
                msg = sstr("`Promise.allSettled` starts every promise at once with no concurrency bound, and they "
                           "keep running when the fiber is interrupted. Use `Effect.all(..., { mode: \"result\" })` "
                           "with a concurrency option instead. effect(promiseAllInEffect)");
        }
        add_hit(ctx, call->expression, msg, any ? 377212 : 377198);
    }
}
static void rule_promiseAllInEffect(RuleContext& ctx) { rule_promiseInEffect(ctx, false); }
static void rule_promiseRaceInEffect(RuleContext& ctx) { rule_promiseInEffect(ctx, true); }
static bool suspend_thunk_ends_in_fail(RuleContext& ctx, Ast::Node* thunk_arg) {
    LazyFn lazy{};
    if (!parse_lazy_fn(thunk_arg, LZ_THUNK, lazy)) return false;
    if (lazy.node->type()) return false;
    auto expr = skip_parens(lazy.expr);
    if (!expr) return false;
    if (expr->kind == Ast::KindCallExpression) {
        auto inner = expr->as_call_expression();
        if (is_effect_api2(ctx.c, inner->expression, "fail") && inner->arguments &&
            len(inner->arguments->nodes) > 0 && inner->arguments->nodes[0]->kind != Ast::KindSpreadElement)
            return true;
    }
    Ast::Node* subject = nullptr;
    auto steps = flows_at(ctx.c, expr, subject);
    if (len(steps) == 0) return false;
    auto& last = steps[len(steps) - 1];
    if (len(last.args) != 0) return false;
    return is_effect_api2(ctx.c, last.callee, "fail");
}
static void rule_suspendFailToFailSync(RuleContext& ctx) {
    for (auto node : collect_nodes(ctx.sf)) {
        if (node->kind != Ast::KindCallExpression) continue;
        auto call = node->as_call_expression();
        if (is_effect_api2(ctx.c, call->expression, "suspend") && call->arguments &&
            len(call->arguments->nodes) == 1 && !(call->type_arguments && len(call->type_arguments->nodes) > 0)) {
            if (suspend_thunk_ends_in_fail(ctx, call->arguments->nodes[0]))
                add_hit(ctx, call->expression,
                        "`Effect.failSync` builds this error lazily directly instead of wrapping `Effect.fail` in "
                        "`Effect.suspend`. effect(suspendFailToFailSync)",
                        377163);
        }
        static const char* const flow_names[] = {"pipe", "suspend"};
        if (!node_mentions_step(node, flow_names, 2)) continue;
        Ast::Node* subject = nullptr;
        auto steps = flows_at(ctx.c, node, subject);
        if (len(steps) == 0) continue;
        auto& st = steps[0];
        if (len(st.args) != 0 || step_has_explicit_type_args(st)) continue;
        if (!is_effect_api2(ctx.c, st.callee, "suspend")) continue;
        if (subject == node) continue;
        if (suspend_thunk_ends_in_fail(ctx, subject))
            add_hit(ctx, st.callee,
                    "`Effect.failSync` builds this error lazily directly instead of wrapping `Effect.fail` in "
                    "`Effect.suspend`. effect(suspendFailToFailSync)",
                    377163);
    }
}
static bool node_references_symbol(Checker::Checker* c, Ast::Node* node, Ast::Symbol* sym) {
    if (!node || !sym) return false;
    bool found = false;
    walk(node, [&](Ast::Node* n) {
        if (found) return;
        if (n->kind == Ast::KindShorthandPropertyAssignment) {
            auto value_sym = shorthand_value_symbol(c, n);
            if (value_sym && same_symbol(c, value_sym, sym)) found = true;
            return;
        }
        if (n->kind == Ast::KindIdentifier) {
            if (n->parent && n->parent->kind == Ast::KindShorthandPropertyAssignment && n->parent->name() == n)
                return;
            auto s = c->get_symbol_at_location(n);
            if (s && same_symbol(c, s, sym)) found = true;
        }
    });
    return found;
}
static bool catch_handler_ignores_error(Checker::Checker* c, Ast::Node* handler) {
    handler = skip_parens(handler);
    if (!handler || handler->kind != Ast::KindArrowFunction) return false;
    if (Ast::has_syntactic_modifier(handler, Ast::ModifierFlagsAsync)) return false;
    if (len(handler->type_parameters())) return false;
    auto params = handler->parameters();
    if (!len(params)) return true;
    if (len(params) != 1) return false;
    auto pd = params[0]->kind == Ast::KindParameter ? params[0]->as_parameter_declaration() : nullptr;
    if (!pd || !pd->name() || pd->name()->kind != Ast::KindIdentifier || pd->dot_dot_dot_token || pd->initializer)
        return false;
    auto sym = c->get_symbol_at_location(pd->name());
    if (!sym) return false;
    auto body = handler->body();
    return body && !node_references_symbol(c, body, sym) && !node_references_symbol(c, pd->type, sym);
}
static bool catch_handler_returns_succeed_none(Checker::Checker* c, Ast::Node* handler) {
    handler = skip_parens(handler);
    if (!handler) return false;
    auto expr = handler->body();
    if (!expr) return false;
    if (expr->kind == Ast::KindBlock) {
        auto stmts = expr->as_block()->statements;
        if (!stmts || len(stmts->nodes) != 1 || stmts->nodes[0]->kind != Ast::KindReturnStatement) return false;
        expr = stmts->nodes[0]->as_return_statement()->expression;
    }
    expr = skip_parens(expr);
    if (!expr) return false;
    if (is_effect_api2(c, expr, "succeedNone")) return true;
    auto succeed_step = [&](Ast::Node* arg) -> bool {
        if (!arg) return false;
        if (arg->kind == Ast::KindCallExpression) {
            auto ac = arg->as_call_expression();
            if (ac->arguments && len(ac->arguments->nodes) != 0) return false;
            if (ac->type_arguments && len(ac->type_arguments->nodes) != 0) return false;
            return is_effect_api2(c, ac->expression, "succeed");
        }
        return is_effect_api2(c, arg, "succeed");
    };
    // Option.none().pipe(Effect.succeed) / pipe(Option.none(), Effect.succeed) / Function.pipe(...)
    if (expr->kind == Ast::KindCallExpression) {
        auto pc = expr->as_call_expression();
        Slice<Ast::Node*> args = pc->arguments ? Slice<Ast::Node*>(pc->arguments->nodes) : Slice<Ast::Node*>{};
        Ast::Node* subject = nullptr;
        Slice<Ast::Node*> transforms{};
        if (pc->expression && Ast::is_property_access_expression(pc->expression)) {
            auto pa = pc->expression->as_property_access_expression();
            if (pa->name() && pa->name()->text() == "pipe") {
                if (is_effect_pipe_namespace_export(c, pc->expression)) {
                    if (len(args) >= 1) {
                        subject = args[0];
                        for (int i = 1; i < len(args); ++i) transforms.push(args[i]);
                    }
                } else {
                    subject = pa->expression;
                    for (auto a : args) transforms.push(a);
                }
            }
        } else if (pc->expression && pc->expression->kind == Ast::KindIdentifier &&
                   pc->expression->text() == "pipe" && is_effect_package_export(c, pc->expression, "pipe")) {
            if (len(args) >= 1) {
                subject = args[0];
                for (int i = 1; i < len(args); ++i) transforms.push(args[i]);
            }
        }
        if (subject && is_option_none_call_node(c, subject) && len(transforms) == 1 &&
            succeed_step(transforms[0]))
            return true;
    }
    if (expr->kind != Ast::KindCallExpression) return false;
    auto call = expr->as_call_expression();
    if (is_effect_api2(c, call->expression, "succeed") && call->arguments && len(call->arguments->nodes) == 1) {
        if (call->type_arguments && len(call->type_arguments->nodes) != 0) return false;
        if (is_option_none_call_node(c, call->arguments->nodes[0])) return true;
    }
    return false;
}
static bool timeout_error_excluded(Checker::Checker* c, Checker::Type* err) {
    if (!err) return false;
    if (err->flags() & Checker::TypeFlagsNever) return true;
    for (auto m : union_members(err)) {
        auto tag = c->get_type_of_property_of_type(m, "_tag");
        if (!tag) return false;
        for (auto v : union_members(tag)) {
            if (!(v->flags() & Checker::TypeFlagsStringLiteral)) return false;
            auto lit = v->as_literal_type();
            if (!lit || !lit->value.is<Str>() || as<Str>(lit->value) == "TimeoutError") return false;
        }
    }
    return true;
}
static Ast::Node* fn_body_expr(Ast::Node* cb) {
    if (!cb) return nullptr;
    cb = skip_parens(cb);
    if (!cb || (cb->kind != Ast::KindArrowFunction && cb->kind != Ast::KindFunctionExpression)) return nullptr;
    auto body = cb->body();
    if (!body) return nullptr;
    if (body->kind == Ast::KindBlock) {
        auto stmts = body->statements();
        if (len(stmts) == 1 && stmts[0]->kind == Ast::KindReturnStatement)
            return stmts[0]->as_return_statement()->expression;
        return nullptr;
    }
    return body;
}
static Ast::Symbol* plain_param_symbol_at(Checker::Checker* c, Ast::Node* fn, Ast::Node** name_out = nullptr,
                                          Ast::Node** type_out = nullptr) {
    if (!fn) return nullptr;
    fn = skip_parens(fn);
    if (!fn || (fn->kind != Ast::KindArrowFunction && fn->kind != Ast::KindFunctionExpression)) return nullptr;
    auto params = fn->parameters();
    if (len(params) != 1 || !plain_parameter(params[0], nullptr, nullptr)) return nullptr;
    auto pd = params[0]->as_parameter_declaration();
    if (name_out) *name_out = pd->name();
    if (type_out) *type_out = pd->type;
    return c->get_symbol_at_location(pd->name());
}
static bool is_param_identifier(Checker::Checker* c, Ast::Node* expr, Ast::Symbol* ps) {
    expr = skip_parens(expr);
    if (!expr || expr->kind != Ast::KindIdentifier) return false;
    auto sym = c->get_symbol_at_location(expr);
    return sym && ps && same_symbol(c, sym, ps);
}
static bool is_effect_fail_of_param(Checker::Checker* c, Ast::Node* expr, Ast::Symbol* ps) {
    expr = skip_parens(expr);
    if (!expr || expr->kind != Ast::KindCallExpression) return false;
    auto call = expr->as_call_expression();
    if (!is_effect_api2(c, call->expression, "fail")) return false;
    if (!call->arguments || len(call->arguments->nodes) != 1) return false;
    return is_param_identifier(c, call->arguments->nodes[0], ps);
}
static void rule_catchAllToMapError(RuleContext& ctx) {
    for (auto node : collect_nodes(ctx.sf)) {
        if (node->kind != Ast::KindCallExpression) continue;
        Ast::Node* subject = nullptr;
        auto steps = flows_at(ctx.c, node, subject);
        for (auto& st : steps) {
            bool is_catch = is_effect_api2(ctx.c, st.callee, "catch") || is_effect_api2(ctx.c, st.callee, "catchAll");
            if (!is_catch || len(st.args) != 1) continue;
            auto cb = skip_parens(st.args[0]);
            auto ps = plain_param_symbol_at(ctx.c, cb);
            if (!ps) continue;
            auto expr = fn_body_expr(cb);
            if (!expr || expr->kind != Ast::KindCallExpression) continue;
            auto call = expr->as_call_expression();
            if (!is_effect_api2(ctx.c, call->expression, "fail")) continue;
            if (!call->arguments || len(call->arguments->nodes) != 1) continue;
            if (is_param_identifier(ctx.c, call->arguments->nodes[0], ps)) continue;
            add_hit(ctx, st.callee,
                    "`Effect.mapError` expresses the same error-type transformation more directly than `Effect.catch` "
                    "followed by `Effect.fail`. effect(catchAllToMapError)",
                    377010);
        }
    }
}
static bool effect_succeed_option_none(Checker::Checker* c, Ast::Node* expr) {
    expr = skip_parens(expr);
    if (!expr || expr->kind != Ast::KindCallExpression) return false;
    auto call = expr->as_call_expression();
    if (!is_effect_api2(c, call->expression, "succeed")) return false;
    if (!call->arguments || len(call->arguments->nodes) != 1) return false;
    auto arg = skip_parens(call->arguments->nodes[0]);
    if (!arg || arg->kind != Ast::KindCallExpression) return false;
    auto oc = arg->as_call_expression();
    return is_option_api(c, oc->expression, "none");
}
static void rule_mapSomeCatchNoSuchElement(RuleContext& ctx) {
    if (!is_effect_v4(ctx.c)) return;
    auto no_such_catchable = [&](Checker::Type* err) -> bool {
        if (!err || (err->flags() & Checker::TypeFlagsNever)) return false;
        bool found = false;
        for (auto member : union_members(err)) {
            bool branded = ctx.c->get_type_of_property_of_type(member, "~effect/Cause/NoSuchElementError") != nullptr;
            found = found || branded;
            auto tag = ctx.c->get_type_of_property_of_type(member, "_tag");
            if (!tag) return false;
            for (auto value : union_members(tag)) {
                if (!(value->flags() & Checker::TypeFlagsStringLiteral)) return false;
                auto lit = value->as_literal_type();
                if (!lit || !lit->value.is<Str>()) return false;
                if (as<Str>(lit->value) == "NoSuchElementError" && !branded) return false;
            }
        }
        return found;
    };
    auto is_some_mapper = [&](Ast::Node* mapper) -> bool {
        mapper = skip_parens(mapper);
        if (!mapper) return false;
        LazyFn lazy{};
        bool is_fn = parse_lazy_fn(mapper, LZ_ATMOST1 | LZ_ATLEAST1, lazy);
        if (is_fn) {
            if (lazy.node->type()) return false;
            if (len(lazy.params) != 1) return false;
            auto pd = lazy.params[0]->as_parameter_declaration();
            if (!plain_parameter(lazy.params[0], nullptr, nullptr) || pd->question_token || pd->type) return false;
        }
        Ast::Node* target = nullptr;
        if (!unwrap_identity_forwarder(ctx.c, mapper, target)) return false;
        return target && is_option_api(ctx.c, target, "some");
    };
    auto returns_none = [&](Ast::Node* handler, bool& plain) -> bool {
        handler = skip_parens(handler);
        plain = false;
        LazyFn lazy{};
        if (!parse_lazy_fn(handler, LZ_NONE, lazy)) return false;
        if (lazy.node->type()) return false;
        bool params_ok = true;
        for (int i = 0; i < len(lazy.params); ++i) {
            auto p = lazy.params[i];
            if (!p || p->kind != Ast::KindParameter) { params_ok = false; break; }
            auto pd = p->as_parameter_declaration();
            if (!pd->name() || pd->name()->kind != Ast::KindIdentifier) { params_ok = false; break; }
        }
        plain = params_ok;
        auto expr = skip_parens(lazy.expr);
        if (!expr) return false;
        if (is_effect_api2(ctx.c, expr, "succeedNone")) return true;
        if (expr->kind == Ast::KindCallExpression) {
            auto call = expr->as_call_expression();
            if (is_effect_api2(ctx.c, call->expression, "succeed") &&
                (!call->type_arguments || len(call->type_arguments->nodes) == 0) &&
                call->arguments && len(call->arguments->nodes) == 1 &&
                call->arguments->nodes[0]->kind != Ast::KindSpreadElement) {
                auto arg = skip_parens(call->arguments->nodes[0]);
                if (arg && arg->kind == Ast::KindCallExpression) {
                    auto nc = arg->as_call_expression();
                    if (is_option_api(ctx.c, nc->expression, "none") &&
                        (!nc->arguments || len(nc->arguments->nodes) == 0) &&
                        (!nc->type_arguments || len(nc->type_arguments->nodes) == 0))
                        return true;
                }
            }
        }
        Ast::Node* subj = nullptr;
        auto flow = flows_at(ctx.c, expr, subj);
        if (len(flow) == 1 && len(flow[0].args) == 0 && !step_has_explicit_type_args(flow[0]) &&
            is_effect_api2(ctx.c, flow[0].callee, "succeed")) {
            subj = skip_parens(subj);
            if (subj && subj->kind == Ast::KindCallExpression) {
                auto nc = subj->as_call_expression();
                if (is_option_api(ctx.c, nc->expression, "none") &&
                    (!nc->arguments || len(nc->arguments->nodes) == 0) &&
                    (!nc->type_arguments || len(nc->type_arguments->nodes) == 0))
                    return true;
            }
        }
        return false;
    };
    for (auto node : collect_nodes(ctx.sf)) {
        if (node->kind != Ast::KindCallExpression) continue;
        Ast::Node* subject = nullptr;
        auto steps = flows_at(ctx.c, node, subject);
        for (int i = 1; i < len(steps); ++i) {
            auto& st = steps[i];
            if (!is_effect_api2(ctx.c, st.callee, "catchTag") || len(st.args) != 2) continue;
            auto tag = skip_parens(st.args[0]);
            if (!tag || tag->kind != Ast::KindStringLiteral || tag->text() != "NoSuchElementError") continue;
            auto& prev = steps[i - 1];
            bool wraps_some = false;
            if (len(prev.args) == 0 && is_effect_api2(ctx.c, prev.callee, "asSome")) wraps_some = true;
            else if (len(prev.args) == 1 && is_effect_api2(ctx.c, prev.callee, "map"))
                wraps_some = is_some_mapper(prev.args[0]);
            if (!wraps_some || step_has_explicit_type_args(prev) || step_has_explicit_type_args(st)) continue;
            bool plain = false;
            if (!returns_none(st.args[1], plain) || !plain) continue;
            // Check that the failure channel at the wrap step is catchable by
            // the branded Effect.catchNoSuchElement combinator.
            auto subject_t = type_at_node(ctx.c, subject);
            EffectParts parts{};
            if (subject_t && strict_effect_type(ctx.c, subject_t, parts)) {
                bool catchable = no_such_catchable(parts.e);
                if (!catchable) {
                    for (int j = 0; j < i; ++j)
                        if (is_effect_api2(ctx.c, steps[j].callee, "head") ||
                            is_effect_api2(ctx.c, steps[j].callee, "first") ||
                            is_effect_api2(ctx.c, steps[j].callee, "last"))
                            catchable = true;
                }
                if (!catchable) continue;
            }
            add_hit(ctx, st.callee,
                    "Use Effect.catchNoSuchElement instead of wrapping successes in Option.some and catching "
                    "NoSuchElementError into Option.none. effect(mapSomeCatchNoSuchElement)",
                    377167);
        }
    }
}
static void effect_do_notation_visit(RuleContext& ctx, Ast::Node* node) {
    if (!node) return;
    if ((node->kind == Ast::KindIdentifier || node->kind == Ast::KindPropertyAccessExpression ||
         node->kind == Ast::KindElementAccessExpression) &&
        is_effect_module_api(ctx.c, node, "Effect", "Do")) {
        add_hit(ctx, node,
                "This uses the Effect do emulation. `Effect.gen` or `Effect.fn` achieve the same result with native "
                "JS scopes. effect(effectDoNotation)",
                377085);
        return;
    }
    node->for_each_child([&](Ast::Node* child) -> bool {
        effect_do_notation_visit(ctx, child);
        return false;
    });
}
static void rule_effectDoNotation(RuleContext& ctx) {
    effect_do_notation_visit(ctx, ctx.sf->as_node());
}
static Ast::Node* skip_outer_exprs(Ast::Node* n) {
    for (int guard = 0; n && guard < 64; ++guard) {
        switch (n->kind) {
            case Ast::KindParenthesizedExpression: n = n->as_parenthesized_expression()->expression; break;
            case Ast::KindAsExpression: n = n->as_as_expression()->expression; break;
            case Ast::KindSatisfiesExpression: n = n->as_satisfies_expression()->expression; break;
            case Ast::KindNonNullExpression: n = n->as_non_null_expression()->expression; break;
            case Ast::KindTypeAssertionExpression: n = n->as_type_assertion()->expression; break;
            default: return n;
        }
    }
    return n;
}
static bool concurrency_definitely_absent(Ast::Node* arg) {
    auto n = skip_outer_exprs(arg);
    if (!n || n->kind != Ast::KindObjectLiteralExpression) return false;
    auto obj = n->as_object_literal_expression();
    if (!obj->properties) return true;
    for (auto prop : obj->properties->nodes) {
        if (!prop) continue;
        if (prop->kind == Ast::KindSpreadAssignment) return false;
        auto name = prop->name();
        if (!name) return false;
        if (name->kind == Ast::KindComputedPropertyName) return false;
        auto [text, ok] = Ast::try_get_text_of_property_name(name);
        if (!ok) return false;
        if (text == "concurrency") return false;
    }
    return true;
}
static void rule_missingConcurrencyOption(RuleContext& ctx) {
    for (auto node : collect_nodes(ctx.sf)) {
        if (node->kind != Ast::KindCallExpression) continue;
        auto call = node->as_call_expression();
        if (!call->expression || !call->arguments) continue;
        const char* api = nullptr;
        if (is_effect_api2(ctx.c, call->expression, "forEach")) api = "forEach";
        else if (is_effect_api2(ctx.c, call->expression, "all")) api = "all";
        if (!api) continue;
        auto args = call->arguments->nodes;
        int nargs = len(args);
        if (nargs == 0) continue;
        bool report = false;
        if (strcmp(api, "all") == 0) {
            Ast::Node* options = nargs == 1 ? args[0] : args[1];
            if (concurrency_definitely_absent(options)) report = true;
            else if (nargs == 1) {
                auto o = skip_outer_exprs(options);
                if (!o || o->kind != Ast::KindObjectLiteralExpression) report = true;
            } else {
                auto o = skip_outer_exprs(options);
                if (!o || o->kind != Ast::KindObjectLiteralExpression) report = false;
            }
        } else {
            if (nargs == 1) {
                report = true;
            } else if (nargs == 2) {
                auto o = skip_outer_exprs(args[1]);
                if (o && o->kind == Ast::KindObjectLiteralExpression) report = concurrency_definitely_absent(args[1]);
                else report = true;
            } else {
                report = concurrency_definitely_absent(args[2]);
            }
        }
        if (!report) continue;
        Str msg = Str("`Effect.") + sstr(api) +
                  "` runs sequentially unless `concurrency` is set; pass `{ concurrency: 1 }` to keep sequential "
                  "execution or set the concurrency you intend. effect(missingConcurrencyOption)";
        add_hit(ctx, call->expression, msg, 377188);
    }
}
static void rule_strictBooleanExpressions(RuleContext& ctx) {
    Collections::Set<Ast::Node*> condition_checks{};
    auto is_check = [&](Ast::Node* n) -> bool { return n && condition_checks.has(n); };
    Slice<Ast::Node*> queue{};
    ctx.sf->as_node()->for_each_child([&](Ast::Node* child) -> bool {
        queue.push(child);
        return false;
    });
    auto append_children = [&](Ast::Node* node) {
        node->for_each_child([&](Ast::Node* child) -> bool {
            queue.push(child);
            return false;
        });
    };
    auto check_nodes = [&](Slice<Ast::Node*> nodes) {
        for (auto node : nodes) {
            if (!is_check(node ? node->parent : nullptr)) continue;
            auto node_type = type_at_node(ctx.c, node);
            if (!node_type) continue;
            Slice<Checker::Type*> work{};
            auto constrained = ctx.c->get_base_constraint_of_type(node_type);
            if (constrained) work.push(constrained);
            else work.push(node_type);
            Collections::Set<Str> seen{};
            while (len(work)) {
                auto t = work[len(work) - 1];
                work.pop();
                if (!t) continue;
                if (t->flags_ & Checker::TypeFlagsUnion) {
                    for (auto member : t->types()) work.push(member);
                    continue;
                }
                if (t->flags_ & (Checker::TypeFlagsBoolean | Checker::TypeFlagsBooleanLiteral |
                                 Checker::TypeFlagsNever))
                    continue;
                Str type_name = ctx.c->type_to_string(t);
                if (seen.has(type_name)) continue;
                seen.add(type_name);
                Str msg = Str("Unexpected `") + type_name +
                          "` type in condition, expected strictly a boolean instead. "
                          "effect(strictBooleanExpressions)";
                add_hit(ctx, node, msg, 377029);
            }
        }
    };
    for (int qi = 0; qi < len(queue); ++qi) {
        auto node = queue[qi];
        append_children(node);
        Slice<Ast::Node*> to_check{};
        switch (node->kind) {
            case Ast::KindIfStatement:
                condition_checks.add(node);
                to_check.push(node->as_if_statement()->expression);
                break;
            case Ast::KindWhileStatement:
                condition_checks.add(node);
                to_check.push(node->as_while_statement()->expression);
                break;
            case Ast::KindConditionalExpression:
                condition_checks.add(node);
                to_check.push(node->as_conditional_expression()->condition);
                break;
            case Ast::KindPrefixUnaryExpression: {
                auto prefix = node->as_prefix_unary_expression();
                if (prefix->operator_ == Ast::KindExclamationToken) {
                    condition_checks.add(node);
                    to_check.push(prefix->operand);
                }
                break;
            }
            case Ast::KindBinaryExpression: {
                auto binary = node->as_binary_expression();
                auto op = binary->operator_token->kind;
                if (op == Ast::KindBarBarToken || op == Ast::KindAmpersandAmpersandToken) {
                    if (is_check(node->parent)) condition_checks.add(node);
                    to_check.push(binary->left);
                    to_check.push(binary->right);
                }
                break;
            }
            default: break;
        }
        check_nodes(to_check);
    }
}
static void rule_unknownInEffectCatch(RuleContext& ctx) {
    static const char* apis[] = {"tryPromise", "try", "tryMap", "tryMapPromise"};
    for (auto node : collect_nodes(ctx.sf)) {
        if (node->kind != Ast::KindCallExpression) continue;
        auto call = node->as_call_expression();
        bool is_api = false;
        for (auto api : apis)
            if (is_effect_module_api(ctx.c, call->expression, "Effect", api)) {
                is_api = true;
                break;
            }
        if (!is_api) continue;
        auto sig = ctx.c->get_resolved_signature(node, nullptr, Checker::CheckModeNormal);
        if (!sig || !len(sig->parameters)) continue;
        auto param_type = ctx.c->get_type_of_symbol(sig->parameters[0]);
        if (!param_type) continue;
        for (auto object_type : union_members(param_type)) {
            auto catch_symbol = ctx.c->get_property_of_type(object_type, sstr("catch"));
            if (!catch_symbol) continue;
            auto catch_type = ctx.c->get_type_of_symbol(catch_symbol);
            if (!catch_type) continue;
            auto signatures = ctx.c->get_signatures_of_type(catch_type, Checker::SignatureKindCall);
            if (!len(signatures)) continue;
            auto return_type = ctx.c->get_return_type_of_signature(signatures[0]);
            if (!return_type ||
                !(return_type->flags() & (Checker::TypeFlagsUnknown | Checker::TypeFlagsAny)))
                continue;
            Str callee_text =
                ctx.sf->text().sub(error_start(ctx.sf, call->expression), error_end(ctx.sf, call->expression));
            Strings::Builder b;
            b.write_string(sstr("The `catch` callback in `"));
            b.write_string(callee_text);
            b.write_string(sstr("` returns `unknown`, so the Effect error type stays untyped. A specific typed "
                                "error preserves error-channel information, for example by narrowing the value or "
                                "wrapping it in `Data.TaggedError`. effect(unknownInEffectCatch)"));
            add_hit(ctx, call->expression, copy_str(b.view()), 377021);
            break;
        }
    }
}
static bool can_yield_effect_context(Checker::Checker* c, Ast::Node* node) {
    for (auto cur = node; cur; cur = cur->parent) {
        if (Ast::is_function_like(cur)) return function_arg_of_effect_api(c, cur, nullptr);
    }
    return false;
}
static void rule_forLoopPushToForEach(RuleContext& ctx) {
    for (auto node : collect_nodes(ctx.sf)) {
        if (node->kind != Ast::KindForOfStatement) continue;
        auto loop = node->as_for_in_or_of_statement();
        if (loop->await_modifier) continue;
        if (!loop->initializer || loop->initializer->kind != Ast::KindVariableDeclarationList) continue;
        auto list = loop->initializer->as_variable_declaration_list();
        if (!Ast::is_var_const(loop->initializer)) continue;
        if (!list->declarations || len(list->declarations->nodes) != 1) continue;
        auto binding_decl = list->declarations->nodes[0];
        if (!binding_decl || binding_decl->kind != Ast::KindVariableDeclaration) continue;
        auto binding = binding_decl->as_variable_declaration();
        if (!binding->name_ || binding->initializer) continue;
        if (!loop->expression || !loop->statement) continue;
        Ast::Node* push_expr = nullptr;
        auto body = loop->statement;
        if (body->kind == Ast::KindBlock) {
            auto stmts = body->as_block()->statements;
            if (!stmts || len(stmts->nodes) != 1) continue;
            if (stmts->nodes[0]->kind != Ast::KindExpressionStatement) continue;
            push_expr = stmts->nodes[0]->as_expression_statement()->expression;
        } else if (body->kind == Ast::KindExpressionStatement) {
            push_expr = body->as_expression_statement()->expression;
        } else {
            continue;
        }
        if (!push_expr || push_expr->kind != Ast::KindCallExpression) continue;
        if (Ast::is_optional_chain(push_expr)) continue;
        auto push_call = push_expr->as_call_expression();
        if (!push_call->expression || push_call->expression->kind != Ast::KindPropertyAccessExpression) continue;
        auto pa = push_call->expression->as_property_access_expression();
        if (!pa->name() || pa->name()->text() != "push" || !pa->expression ||
            pa->expression->kind != Ast::KindIdentifier)
            continue;
        if (Ast::is_optional_chain(push_call->expression)) continue;
        if (!push_call->arguments || len(push_call->arguments->nodes) != 1) continue;
        auto y = skip_parens(push_call->arguments->nodes[0]);
        if (!y || y->kind != Ast::KindYieldExpression) continue;
        auto ye = y->as_yield_expression();
        if (!ye->asterisk_token || !ye->expression) continue;
        auto receiver = pa->expression;
        auto loop_parent = loop->parent;
        if (!loop_parent || loop_parent->kind != Ast::KindBlock) continue;
        auto stmts = loop_parent->as_block()->statements;
        if (!stmts) continue;
        int idx = -1;
        for (int i = 0; i < len(stmts->nodes); ++i)
            if (stmts->nodes[i] == node) {
                idx = i;
                break;
            }
        if (idx <= 0) continue;
        Slice<Ast::Node*> between{};
        Ast::Node* declaration_stmt = nullptr;
        Ast::VariableDeclaration* accumulator = nullptr;
        for (int i = idx - 1; i >= 0; --i) {
            auto statement = stmts->nodes[i];
            if (!statement || statement->kind != Ast::KindVariableStatement) break;
            auto vstmt = statement->as_variable_statement();
            auto dl = vstmt->declaration_list ? vstmt->declaration_list->as_variable_declaration_list() : nullptr;
            if (!dl || !dl->declarations) break;
            Ast::VariableDeclaration* matched = nullptr;
            for (auto dnode : dl->declarations->nodes) {
                if (!dnode || dnode->kind != Ast::KindVariableDeclaration) continue;
                auto vd = dnode->as_variable_declaration();
                if (vd->name_ && vd->name_->kind == Ast::KindIdentifier &&
                    vd->name_->text() == receiver->text()) {
                    matched = vd;
                    break;
                }
            }
            if (!matched) {
                between.push(statement);
                continue;
            }
            if (len(dl->declarations->nodes) != 1 || !Ast::is_var_const(vstmt->declaration_list) ||
                !matched->initializer ||
                matched->initializer->kind != Ast::KindArrayLiteralExpression)
                break;
            auto arr = matched->initializer->as_array_literal_expression();
            if (arr->elements && len(arr->elements->nodes) != 0) break;
            declaration_stmt = statement;
            accumulator = matched;
            break;
        }
        if (!declaration_stmt || !accumulator) continue;
        if (!can_yield_effect_context(ctx.c, node)) continue;
        auto accumulator_symbol = ctx.c->get_symbol_at_location(accumulator->name());
        if (!accumulator_symbol) continue;
        if (!same_symbol(ctx.c, ctx.c->get_symbol_at_location(receiver), accumulator_symbol)) continue;
        if (node_references_symbol(ctx.c, loop->expression, accumulator_symbol)) continue;
        if (node_references_symbol(ctx.c, binding->name_, accumulator_symbol)) continue;
        if (node_references_symbol(ctx.c, ye->expression, accumulator_symbol)) continue;
        bool captured = false;
        for (auto statement : between)
            if (node_references_symbol(ctx.c, statement, accumulator_symbol)) {
                captured = true;
                break;
            }
        if (captured) continue;
        EffectParts yielded_parts{};
        auto yielded_type = type_at_node(ctx.c, skip_parens(ye->expression));
        if (!effect_type(ctx.c, yielded_type, yielded_parts)) continue;
        auto receiver_type = type_at_node(ctx.c, receiver);
        if (!receiver_type) continue;
        if (!ctx.c->get_element_type_of_array_type(receiver_type)) continue;
        add_hit(ctx, node,
                "`Effect.forEach` expresses this for-of loop that pushes yielded results into an accumulator more "
                "directly, and makes ordering and concurrency explicit. effect(forLoopPushToForEach)",
                377170);
    }
}

using RuleFn = void (*)(RuleContext&);

static void rule_anyUnknownInErrorContext(RuleContext& ctx) {
    struct MatchEntry {
        Ast::Node* node;
        Str message;
        int rflag;
        int eflag;
        int start;
        int end;
    };
    Slice<MatchEntry> matches{};
    // Match the reference rule's stack traversal: skipped declarations take their
    // whole subtree with them, so an explicitly Effect/Layer-typed variable does
    // not expose Effect calls inside its initializer to this rule.
    Func<void(Ast::Node*)> visit;
    visit = [&](Ast::Node* node) {
        if (!node) return;
        switch (node->kind) {
            case Ast::KindStringLiteral:
            case Ast::KindNumericLiteral:
            case Ast::KindBigIntLiteral:
            case Ast::KindNoSubstitutionTemplateLiteral:
            case Ast::KindRegularExpressionLiteral:
            case Ast::KindTrueKeyword:
            case Ast::KindFalseKeyword:
            case Ast::KindNullKeyword: return;
            default: break;
        }
        if (Ast::is_type_node(node)) {
            if (Ast::is_expression_with_type_arguments_in_class_extends_clause(node)) {
                if (auto expr = node->as_expression_with_type_arguments()->expression) visit(expr);
            }
            return;
        }
        if (node->kind == Ast::KindTypeAliasDeclaration || node->kind == Ast::KindInterfaceDeclaration) return;
        if (node->kind == Ast::KindAsExpression) {
            auto as = node->as_as_expression();
            if (as->type && as->type->kind == Ast::KindAnyKeyword) return;
        }
        if (node->kind == Ast::KindParenthesizedExpression || node->kind == Ast::KindSatisfiesExpression) {
            node->for_each_child([&](Ast::Node* child) -> bool { visit(child); return false; });
            return;
        }
        if (node->kind == Ast::KindIdentifier && node->parent && node->parent->name() == node) {
            auto pk = node->parent->kind;
            if (pk == Ast::KindVariableDeclaration || pk == Ast::KindParameter ||
                pk == Ast::KindPropertyDeclaration || pk == Ast::KindPropertyAssignment ||
                pk == Ast::KindShorthandPropertyAssignment)
                return;
            if (pk == Ast::KindPropertyAccessExpression &&
                !Ast::is_part_of_type_node(node->parent))
                return;
        }
        if (node->kind == Ast::KindParameter || node->kind == Ast::KindPropertyDeclaration ||
            node->kind == Ast::KindVariableDeclaration) {
            Ast::Node* tn = nullptr;
            if (node->kind == Ast::KindParameter) tn = node->as_parameter_declaration()->type;
            else if (node->kind == Ast::KindPropertyDeclaration) tn = node->as_property_declaration()->type;
            else tn = node->as_variable_declaration()->type;
            if (tn) {
                auto t = ctx.c->get_type_from_type_node(tn);
                EffectParts ep;
                LayerParts lp;
                if (t && (strict_effect_type(ctx.c, t, ep) || layer_type(ctx.c, t, lp))) return;
            }
        }
        if (!Ast::is_expression_node(node)) {
            node->for_each_child([&](Ast::Node* child) -> bool { visit(child); return false; });
            return;
        }
        if (node_cannot_be_effect_library_type(node)) {
            node->for_each_child([&](Ast::Node* child) -> bool { visit(child); return false; });
            return;
        }
        EffectParts eff{};
        LayerParts lay{};
        bool has_eff = false, has_lay = false;
        if (node->kind == Ast::KindCallExpression) {
            // A call's type is its resolved signature's return type, which the
            // main check already cached; asking for the full flow type instead
            // re-runs contextual inference for every expression in the tree.
            auto sig = ctx.c->get_resolved_signature(node, nullptr, Checker::CheckModeNormal);
            auto rt = sig ? ctx.c->get_return_type_of_signature(sig) : nullptr;
            if (rt && strict_effect_type(ctx.c, rt, eff)) has_eff = true;
            else if (rt && layer_type(ctx.c, rt, lay)) has_lay = true;
        } else {
            auto t = type_at_node(ctx.c, node);
            if (t && strict_effect_type(ctx.c, t, eff)) has_eff = true;
            else if (t && layer_type(ctx.c, t, lay)) has_lay = true;
        }
        Checker::Type* e_type = nullptr;
        Checker::Type* r_type = nullptr;
        if (has_eff) { e_type = eff.e; r_type = eff.r; }
        else if (has_lay) { e_type = lay.e; r_type = lay.r_in; }
        if (!e_type || !r_type) {
            node->for_each_child([&](Ast::Node* child) -> bool { visit(child); return false; });
            return;
        }
        int rf = 0, ef = 0;
        if (r_type->flags() & Checker::TypeFlagsAny) rf = 1;
        else if (r_type->flags() & Checker::TypeFlagsUnknown) rf = 2;
        if (e_type->flags() & Checker::TypeFlagsAny) ef = 1;
        else if (e_type->flags() & Checker::TypeFlagsUnknown) ef = 2;
        if (!rf && !ef) {
            node->for_each_child([&](Ast::Node* child) -> bool { visit(child); return false; });
            return;
        }
        bool has_r = rf != 0, has_e = ef != 0;
        Strings::Builder msg;
        msg.write_string(sstr("This has "));
        bool first = true;
        if (has_r) {
            msg.write_string(sstr(rf == 1 ? "any" : "unknown"));
            msg.write_string(sstr(" in the requirements channel"));
            first = false;
        }
        if (has_e) {
            if (!first) msg.write_string(sstr(" and "));
            msg.write_string(sstr(ef == 1 ? "any" : "unknown"));
            msg.write_string(sstr(" in the error channel"));
        }
        msg.write_string(sstr(" which is not recommended."));
        if (has_r) msg.write_string(sstr("\nOnly service identifiers should appear in the requirements channel."));
        if (has_e)
            msg.write_string(sstr("\nHaving an unknown or any error type is not useful. Consider instead using specific error types baked by Data.TaggedError for example."));
        msg.write_string(sstr(" effect(anyUnknownInErrorContext)"));
        matches.push(MatchEntry{node, copy_str(msg.view()), rf, ef, error_start(ctx.sf, node), error_end(ctx.sf, node)});
        node->for_each_child([&](Ast::Node* child) -> bool { visit(child); return false; });
    };
    ctx.sf->as_node()->for_each_child([&](Ast::Node* child) -> bool { visit(child); return false; });
    for (int i = 0; i < len(matches); ++i) {
        bool covered = false;
        for (int j = 0; j < len(matches); ++j) {
            if (i == j) continue;
            auto& a = matches[i];
            auto& b = matches[j];
            if (a.start <= b.start && a.end >= b.end && (a.start < b.start || a.end > b.end) &&
                (a.rflag == 0 || b.rflag == a.rflag) && (a.eflag == 0 || b.eflag == a.eflag)) {
                covered = true;
                break;
            }
        }
        if (!covered) add_hit(ctx, matches[i].node, matches[i].message, 377030);
    }
}

static void rule_missingEffectError(RuleContext& ctx) {
    for (auto re : ctx.relation_errors) {
        EffectParts src{}, tgt{};
        if (!effect_type(ctx.c, re.source, src) || !effect_type(ctx.c, re.target, tgt)) continue;
        if (src.e->flags() & Checker::TypeFlagsNever) continue;
        Slice<Checker::Type*> unhandled{};
        for (auto m : union_members(src.e))
            if (!ctx.c->is_type_assignable_to(m, tgt.e)) unhandled.push(m);
        if (!len(unhandled)) continue;
        Str types = join_types(ctx.c, unhandled, " | ");
        Str msg = cat3(sstr("Missing errors "), types, sstr(" in the expected Effect type. effect(missingEffectError)"));
        add_hit(ctx, re.error_node, msg, 377003);
    }
}

static void rule_missingLayerContext(RuleContext& ctx) {
    for (auto re : ctx.relation_errors) {
        LayerParts src{}, tgt{};
        if (!layer_type(ctx.c, re.source, src) || !layer_type(ctx.c, re.target, tgt)) continue;
        Slice<Checker::Type*> unhandled{};
        for (auto m : union_members(src.r_in))
            if (!ctx.c->is_type_assignable_to(m, tgt.r_in)) unhandled.push(m);
        if (!len(unhandled)) continue;
        Slices::sort_func(unhandled, [&](Checker::Type* a, Checker::Type* b) {
            return Cmp::compare(ctx.c->type_to_string(a), ctx.c->type_to_string(b)) < 0;
        });
        Str types = join_types(ctx.c, unhandled, " | ");
        Str msg = cat3(sstr("Missing '"), types, sstr("' in the expected Layer context. effect(missingLayerContext)"));
        add_hit(ctx, re.error_node, msg, 377034);
    }
}

static void rule_missingEffectContext(RuleContext& ctx) {
    for (auto re : ctx.relation_errors) {
        EffectParts src{}, tgt{};
        if (!effect_type(ctx.c, re.source, src) || !effect_type(ctx.c, re.target, tgt)) continue;
        Slice<Checker::Type*> unhandled{};
        for (auto m : union_members(src.r))
            if (!ctx.c->is_type_assignable_to(m, tgt.r)) unhandled.push(m);
        if (!len(unhandled)) continue;
        Str types = join_types(ctx.c, unhandled, " | ");
        Str msg = cat3(sstr("This Effect requires a service that is missing from the expected Effect context: `"), types,
                       sstr("`. effect(missingEffectContext)"));
        add_hit(ctx, re.error_node, msg, 377004);
    }
}

static bool is_sql_statement_constructor_interface(Checker::Checker* c, Checker::Type* t) {
    if (!t) return false;
    if (t->object_flags() & Checker::ObjectFlagsReference) {
        auto tgt = t->target();
        if (tgt) t = tgt;
    }
    if (!t->symbol()) return false;
    for (auto d : t->symbol()->declarations()) {
        if (!d || d->kind != Ast::KindInterfaceDeclaration) continue;
        auto nm = d->name();
        if (!nm) continue;
        auto sym = c->get_symbol_at_location(nm);
        if (!sym) continue;
        for (auto sd : sym->declarations()) {
            auto f = Ast::get_source_file_of_node(sd);
            if (!f) continue;
            Str fn = f->file_name();
            if (Strings::contains(fn, "/node_modules/effect/") && Strings::contains(fn, "/sql/Statement") &&
                sym->name() == "Constructor")
                return true;
        }
    }
    return false;
}
static bool sql_tag_candidate(Checker::Checker* c, Checker::Type* t,
                              HashMap<Checker::Type*, int>& checks) {
    if (!t) return false;
    t = c->get_apparent_type(t);
    if (!t) return false;
    if (t->flags() & Checker::TypeFlagsUnion) {
        auto types = t->types();
        if (!len(types)) return false;
        for (auto m : types)
            if (!sql_tag_candidate(c, m, checks)) return false;
        return true;
    }
    if (t->flags() & Checker::TypeFlagsIntersection) {
        for (auto m : t->types())
            if (sql_tag_candidate(c, m, checks)) return true;
        return false;
    }
    if (!(t->flags() & Checker::TypeFlagsObject)) return false;
    if (t->object_flags() & Checker::ObjectFlagsReference) {
        auto tgt = t->target();
        if (tgt) t = tgt;
    }
    if (!(t->object_flags() & (Checker::ObjectFlagsClass | Checker::ObjectFlagsInterface))) return false;
    if (checks.has(t)) return checks[t] == 2;
    checks.set(t, 1);
    if (is_sql_statement_constructor_interface(c, t)) {
        checks.set(t, 2);
        return true;
    }
    for (auto b : c->get_base_types(t))
        if (sql_tag_candidate(c, b, checks)) {
            checks.set(t, 2);
            return true;
        }
    checks.set(t, 3);
    return false;
}
static void rule_sqlTaggedRowTypeToSqlSchema(RuleContext& ctx) {
    for (auto node : collect_nodes(ctx.sf)) {
        if (node->kind != Ast::KindTaggedTemplateExpression) continue;
        auto tagged = node->as_tagged_template_expression();
        if (!tagged->type_arguments || !len(tagged->type_arguments->nodes)) continue;
        auto tt = type_at_node(ctx.c, tagged->tag);
        if (!tt) continue;
        auto checks = make_map<Checker::Type*, int>();
        if (!sql_tag_candidate(ctx.c, tt, checks)) continue;
        auto row = ctx.c->get_type_from_type_node(tagged->type_arguments->nodes[0]);
        if (!row) continue;
        Str row_type = ctx.c->type_to_string(row);
        Str msg = cat3(sstr("The sql tagged template only asserts its row type "), row_type,
                       sstr(" and does not validate it at runtime; use SqlSchema (findAll, findOne, findOneOption, "
                            "findNonEmpty, void) with a Schema for Result to decode rows. effect(sqlTaggedRowTypeToSqlSchema)"));
        add_hit(ctx, tagged->tag, msg, 377224);
    }
}


struct SchemaClassMatch {
    Ast::Node* class_name{};
    Ast::Node* self_type{};
    Ast::Node* brand{};
    Ast::Node* key_literal{};
    Ast::Node* fields{};
    Ast::Node* tag_literal{};
};
static bool extends_schema_double_call(Checker::Checker* c, Ast::Node* cls, const char* member,
                                       SchemaClassMatch& out, bool tagged) {
    if (!cls) return false;
    auto name = cls->name();
    if (!name) return false;
    auto elems = Ast::get_heritage_elements(cls, Ast::KindExtendsKeyword);
    for (auto el : elems) {
        if (!el || el->kind != Ast::KindExpressionWithTypeArguments) continue;
        auto ewa = el->as_expression_with_type_arguments();
        if (!ewa->expression || ewa->expression->kind != Ast::KindCallExpression) continue;
        auto outer_node = ewa->expression;
        auto outer = outer_node->as_call_expression();
        if (!outer->expression || outer->expression->kind != Ast::KindCallExpression) continue;
        auto inner = outer->expression->as_call_expression();
        if (!inner->type_arguments || !len(inner->type_arguments->nodes)) continue;
        auto targs = inner->type_arguments->nodes;
        if (!is_effect_module_api(c, inner->expression, "Schema", member)) continue;
        SchemaClassMatch m{};
        m.class_name = name;
        m.self_type = targs[0];
        bool brand_kind = tagged ? (strcmp(member, "TaggedClass") == 0 || strcmp(member, "TaggedError") == 0)
                                 : (strcmp(member, "Class") == 0 || strcmp(member, "Error") == 0);
        if (brand_kind && len(targs) > 1) m.brand = targs[1];
        if (inner->arguments && len(inner->arguments->nodes) && Ast::is_string_literal(inner->arguments->nodes[0]))
            m.key_literal = inner->arguments->nodes[0];
        auto oargs = outer->arguments;
        if (tagged) {
            if (oargs && len(oargs->nodes) && Ast::is_string_literal(oargs->nodes[0])) m.tag_literal = oargs->nodes[0];
            if (oargs && len(oargs->nodes) > 1) m.fields = oargs->nodes[1];
        } else {
            if (oargs && len(oargs->nodes)) m.fields = oargs->nodes[0];
        }
        out = m;
        return true;
    }
    return false;
}
static bool extends_schema_opaque(Checker::Checker* c, Ast::Node* cls, Ast::Node*& self_out, Ast::Node*& brand_out) {
    if (!cls) return false;
    auto elems = Ast::get_heritage_elements(cls, Ast::KindExtendsKeyword);
    for (auto el : elems) {
        if (!el || el->kind != Ast::KindExpressionWithTypeArguments) continue;
        auto ewa = el->as_expression_with_type_arguments();
        if (!ewa->expression || ewa->expression->kind != Ast::KindCallExpression) continue;
        auto outer = ewa->expression->as_call_expression();
        if (!outer->expression || outer->expression->kind != Ast::KindCallExpression) continue;
        auto inner = outer->expression->as_call_expression();
        if (!inner->type_arguments || !len(inner->type_arguments->nodes)) continue;
        auto targs = inner->type_arguments->nodes;
        if (len(targs) > 2) continue;
        if (!is_effect_module_api(c, inner->expression, "Schema", "Opaque")) continue;
        self_out = targs[0];
        brand_out = len(targs) == 2 ? targs[1] : nullptr;
        return true;
    }
    return false;
}
static bool schema_class_instance_self_and_brand(Checker::Checker* c, Ast::Node* cls, SchemaClassMatch& out,
                                                 const char*& kind) {
    if (extends_schema_double_call(c, cls, "Class", out, false)) { kind = "Class"; return true; }
    if (extends_schema_double_call(c, cls, "TaggedClass", out, true)) { kind = "TaggedClass"; return true; }
    if (extends_schema_double_call(c, cls, "Error", out, false)) { kind = "Error"; return true; }
    if (extends_schema_double_call(c, cls, "TaggedError", out, true)) { kind = "TaggedError"; return true; }
    return false;
}
struct SchemaParts {
    Checker::Type* a{};
    Checker::Type* e{};
};
static bool schema_types(Checker::Checker* c, Checker::Type* t, SchemaParts& out) {
    if (!t) return false;
    if (!c->get_type_of_property_of_type(t, "~effect/Schema/Schema")) return false;
    auto a = c->get_type_of_property_of_type(t, "Type");
    auto e = c->get_type_of_property_of_type(t, "Encoded");
    if (!a || !e) return false;
    out = SchemaParts{a, e};
    return true;
}
static bool schema_types_at_location(Checker::Checker* c, Ast::Node* node, SchemaParts& out) {
    return schema_types(c, type_at_node(c, node), out);
}
static void rule_schemaOpaqueInstanceMember(RuleContext& ctx) {
    for (auto node : collect_nodes(ctx.sf)) {
        if (node->kind != Ast::KindClassDeclaration && node->kind != Ast::KindClassExpression) continue;
        Ast::Node *self = nullptr, *brand = nullptr;
        if (!extends_schema_opaque(ctx.c, node, self, brand)) continue;
        for (auto member : node->members()) {
            if (!member) continue;
            if (Ast::has_syntactic_modifier(member, Ast::ModifierFlagsStatic)) continue;
            switch (member->kind) {
                case Ast::KindPropertyDeclaration:
                case Ast::KindMethodDeclaration:
                case Ast::KindGetAccessor:
                case Ast::KindSetAccessor:
                case Ast::KindConstructor: {
                    Ast::Node* anchor = member;
                    if ((member->kind == Ast::KindGetAccessor || member->kind == Ast::KindSetAccessor) &&
                        member->name())
                        anchor = member->name();
                    add_hit(ctx, anchor,
                            "Classes extending `Schema.Opaque` must not declare instance members. "
                            "effect(schemaOpaqueInstanceMember)",
                            377102);
                    break;
                }
                default: break;
            }
        }
    }
}
static void rule_schemaClassMissingBrand(RuleContext& ctx) {
    if (!is_effect_v4(ctx.c)) return;
    for (auto node : collect_nodes(ctx.sf)) {
        if (node->kind != Ast::KindClassDeclaration && node->kind != Ast::KindClassExpression) continue;
        SchemaClassMatch m{};
        const char* kind = nullptr;
        bool matched = schema_class_instance_self_and_brand(ctx.c, node, m, kind);
        if (!matched) {
            Ast::Node *self = nullptr, *brand = nullptr;
            if (extends_schema_opaque(ctx.c, node, self, brand)) {
                m = SchemaClassMatch{};
                m.self_type = self;
                m.brand = brand;
                kind = "Opaque";
                matched = true;
            }
        }
        if (!matched || !m.self_type || m.brand) continue;
        bool branded = true;
        if (ctx.opts && ctx.opts->has_branded_schema_classes) {
            branded = false;
            for (auto configured : ctx.opts->branded_schema_classes)
                if (configured == sstr(kind)) { branded = true; break; }
        }
        if (!branded) continue;
        add_hit(ctx, m.self_type,
                "Add `{ readonly brand: unique symbol }` as the second type argument. Without a brand, TypeScript "
                "may accept structurally compatible values where this class instance type is expected. "
                "effect(schemaClassMissingBrand)",
                377141);
    }
}
static bool is_constructor_allowed(Ast::Node* ctor) {
    if (!ctor) return false;
    auto body = ctor->body();
    if (!body || body->kind != Ast::KindBlock) return false;
    auto stmts = body->as_block()->statements;
    if (!stmts || len(stmts->nodes) != 1) return false;
    auto stmt = stmts->nodes[0];
    if (!stmt || stmt->kind != Ast::KindExpressionStatement) return false;
    auto expr = stmt->as_expression_statement()->expression;
    if (!expr || expr->kind != Ast::KindCallExpression) return false;
    auto call = expr->as_call_expression();
    if (!call->expression || call->expression->kind != Ast::KindSuperKeyword) return false;
    auto params = ctor->parameters();
    if (len(params) != 2) return false;
    Str names[2];
    for (int i = 0; i < 2; ++i) {
        auto p = params[i];
        if (!p || p->kind != Ast::KindParameter) return false;
        auto pd = p->as_parameter_declaration();
        if (!pd->name() || pd->name()->kind != Ast::KindIdentifier) return false;
        names[i] = pd->name()->text();
    }
    if (!call->arguments || len(call->arguments->nodes) != 2) return false;
    for (int i = 0; i < 2; ++i) {
        auto a = call->arguments->nodes[i];
        if (!a || a->kind != Ast::KindIdentifier || a->text() != names[i]) return false;
    }
    return true;
}
static void rule_overriddenSchemaConstructor(RuleContext& ctx) {
    for (auto node : collect_nodes(ctx.sf)) {
        if (node->kind != Ast::KindClassDeclaration) continue;
        auto elems = Ast::get_heritage_elements(node, Ast::KindExtendsKeyword);
        if (!len(elems)) continue;
        bool extends_schema = false;
        for (auto el : elems) {
            if (!el || el->kind != Ast::KindExpressionWithTypeArguments) continue;
            auto expr = el->as_expression_with_type_arguments()->expression;
            SchemaParts sp;
            if (expr && schema_types_at_location(ctx.c, expr, sp)) {
                extends_schema = true;
                break;
            }
        }
        if (!extends_schema) continue;
        for (auto member : node->members()) {
            if (member && member->kind == Ast::KindConstructor) {
                if (is_constructor_allowed(member)) continue;
                add_hit(ctx, member,
                        "This Schema subclass defines its own constructor. For Schema classes, constructor overrides "
                        "break decoding behavior for the class shape. Custom construction can be expressed through a "
                        "static `new` method instead. effect(overriddenSchemaConstructor)",
                        377044);
                break;
            }
        }
    }
}
static bool is_schema_class_instance_type(Checker::Checker* c, Checker::Type* t, Collections::Set<Checker::Type*>& seen) {
    if (!t) return false;
    if (!(t->object_flags() & (Checker::ObjectFlagsClass | Checker::ObjectFlagsReference))) return false;
    auto sym = t->symbol();
    if (!sym || !(sym->flags() & Ast::SymbolFlagsClass)) return false;
    if (seen.has(t)) return false;
    seen.add(t);
    for (auto d : sym->declarations()) {
        if (!d) continue;
        if (d->kind == Ast::KindClassDeclaration || d->kind == Ast::KindClassExpression) {
            SchemaClassMatch m{};
            const char* kind = nullptr;
            if (schema_class_instance_self_and_brand(c, d, m, kind)) return true;
        }
    }
    auto declared = c->get_declared_type_of_symbol(sym);
    if (declared) {
        for (auto b : c->get_base_types(declared))
            if (is_schema_class_instance_type(c, b, seen)) return true;
    }
    return false;
}
static bool node_is_argument_of(Ast::Node* parent, Ast::Node* child) {
    if (!parent) return false;
    auto arguments = parent->arguments();
    for (auto a : arguments)
        if (a == child) return true;
    return false;
}
static bool schema_class_object_literal_in_v4_constructor(RuleContext& ctx, Ast::Node* node) {
    auto cur = node;
    auto parent = node ? node->parent : nullptr;
    while (parent) {
        switch (parent->kind) {
            case Ast::KindObjectLiteralExpression:
            case Ast::KindPropertyAssignment:
            case Ast::KindArrayLiteralExpression:
            case Ast::KindParenthesizedExpression: break;
            case Ast::KindCallExpression: {
                if (!node_is_argument_of(parent, cur)) return false;
                auto call = parent->as_call_expression();
                if (!call->expression || call->expression->kind != Ast::KindPropertyAccessExpression) return false;
                auto acc = call->expression->as_property_access_expression();
                if (!acc->name()) return false;
                Str n = acc->name()->text();
                if (n != "make" && n != "makeOption" && n != "makeEffect") return false;
                SchemaParts sp;
                return acc->expression && schema_types_at_location(ctx.c, acc->expression, sp);
            }
            case Ast::KindNewExpression: {
                if (!node_is_argument_of(parent, cur)) return false;
                SchemaParts sp;
                return schema_types_at_location(ctx.c, parent->as_new_expression()->expression, sp);
            }
            default: return false;
        }
        cur = parent;
        parent = parent->parent;
    }
    return false;
}
static void rule_schemaClassObjectLiteral(RuleContext& ctx) {
    for (auto node : collect_nodes(ctx.sf)) {
        if (node->kind != Ast::KindObjectLiteralExpression) continue;
        auto ct = ctx.c->get_contextual_type(node, Checker::ContextFlagsNone);
        if (!ct) continue;
        auto members = union_members(ct);
        Str cls_name{};
        bool ok = true, any = false;
        Collections::Set<Checker::Type*> seen{};
        for (auto m : members) {
            if (!m) continue;
            if (m->flags() & (Checker::TypeFlagsNull | Checker::TypeFlagsUndefined)) continue;
            any = true;
            if (!is_schema_class_instance_type(ctx.c, m, seen)) { ok = false; break; }
            if (!cls_name.n && m->symbol()) cls_name = m->symbol()->name();
        }
        if (!ok || !any || !cls_name.n) continue;
        if (schema_class_object_literal_in_v4_constructor(ctx, node)) continue;
        Str msg = cat3(sstr("This object literal is checked as an instance of Schema class '"), cls_name,
                       sstr("' but has no class prototype. instanceof checks, methods, and Schema encoding can fail. "
                            "Use '"));
        Str msg2 = cat3(msg, cls_name, sstr(".make(...)' or 'new "));
        Str msg3 = cat3(msg2, cls_name, sstr("(...)' instead. effect(schemaClassObjectLiteral)"));
        add_hit(ctx, node, msg3, 377149);
    }
}
static bool static_layer_returns_layer(Checker::Checker* c, Ast::Node* decl) {
    auto sig = c->get_signature_from_declaration(decl);
    if (!sig) return false;
    auto rt = c->get_return_type_of_signature(sig);
    LayerParts lp;
    return layer_type(c, rt, lp);
}
static bool static_layer_is_layer_member(Checker::Checker* c, Ast::Node* member) {
    if (!member) return false;
    if (member->kind == Ast::KindPropertyDeclaration) {
        auto pd = member->as_property_declaration();
        auto init = pd->initializer;
        if (!init) return false;
        auto stored = Ast::skip_outer_expressions(init, Ast::OEKAll);
        if (stored && (stored->kind == Ast::KindArrowFunction || stored->kind == Ast::KindFunctionExpression))
            return static_layer_returns_layer(c, stored);
        auto expr = skip_parens(init);
        auto t = type_at_node(c, expr);
        LayerParts lp;
        return layer_type(c, t, lp);
    }
    if (member->kind == Ast::KindMethodDeclaration) {
        if (!member->body()) return false;
        return static_layer_returns_layer(c, member);
    }
    if (member->kind == Ast::KindGetAccessor) return static_layer_returns_layer(c, member);
    return false;
}
static void rule_noStaticLayerOnService(RuleContext& ctx) {
    for (auto node : collect_nodes(ctx.sf)) {
        if (node->kind != Ast::KindClassDeclaration) continue;
        auto name = node->name();
        if (!name) continue;
        bool has_static = false;
        for (auto m : node->members())
            if (m && Ast::has_syntactic_modifier(m, Ast::ModifierFlagsStatic)) { has_static = true; break; }
        if (!has_static) continue;
        auto elems = Ast::get_heritage_elements(node, Ast::KindExtendsKeyword);
        if (!len(elems)) continue;
        auto sym = ctx.c->get_symbol_at_location(name);
        auto ct = sym ? ctx.c->get_type_of_symbol(sym) : nullptr;
        if (!ct) continue;
        ServiceParts svc{};
        if (!service_type(ctx.c, ct, svc) && !context_tag(ctx.c, ct, svc)) continue;
        Str class_name = name->text();
        for (auto member : node->members()) {
            if (!member || !Ast::has_syntactic_modifier(member, Ast::ModifierFlagsStatic)) continue;
            if (!static_layer_is_layer_member(ctx.c, member)) continue;
            auto mname = member->name();
            if (!mname) continue;
            Str mn = Scanner::get_text_of_node(mname);
            Strings::Builder b;
            b.write_string(sstr("This layer is a static member of the service class '"));
            b.write_string(class_name);
            b.write_string(sstr("', so bundlers cannot tree-shake it and it is bundled wherever the service is imported. "
                                "Move it to a module-level declaration (e.g. 'export const "));
            b.write_string(mn);
            b.write_string(sstr(" = ...'). effect(noStaticLayerOnService)"));
            add_hit(ctx, mname, copy_str(b.view()), 377236);
        }
    }
}
static bool is_effect_v4(Checker::Checker* c) {
    if (!c) return false;
    static thread_local Checker::Checker* cached_checker = nullptr;
    static thread_local bool cached_value = false;
    if (c == cached_checker) return cached_value;
    bool saw_v4 = false;
    bool saw_v3_root = false;
    for (auto f : c->files) {
        if (!f) continue;
        Str fn = f->file_name();
        if (!Strings::contains(fn, "/node_modules/effect/")) continue;
        if (Strings::has_suffix(fn, "/node_modules/effect/index.d.ts") &&
            !Strings::contains(f->text(), "~effect/Effect"))
            saw_v3_root = true;
        if (Strings::contains(f->text(), "~effect/Effect")) saw_v4 = true;
    }
    cached_checker = c;
    cached_value = saw_v4 && !saw_v3_root;
    return cached_value;
}
static bool is_effect_module_expression(Checker::Checker* c, Ast::Node* node) {
    if (!node) return false;
    node = skip_parens(node);
    if (!node) return false;
    if (node->kind == Ast::KindIdentifier) {
        // Ensure the identifier names the Effect module.
        if (node->text() != "Effect") return false;
    }
    auto sym = c->get_symbol_at_location(node);
    if (!sym) return false;
    auto target = alias_target_of(c, sym);
    if (!target) return false;
    Str effect_module = sstr("Effect");
    for (auto d : target->declarations())
        if (is_effect_module_file(Ast::get_source_file_of_node(d), effect_module)) return true;
    return false;
}
struct MigrationEntry {
    const char* name;
    int tag; // 1 removed, 2 renamed, 3 renamed with options note
    const char* text;
    const char* options{};
};
static const MigrationEntry k_migrations[] = {
    {"async", 3, "callback", "Note: in v4 the callback receives a Scheduler as 'this' context."},
    {"either", 3, "result", "Note: returns Result.Result<A, E> instead of Either<E, A>. Use the Result module to work with the result."},
    {"makeLatch", 1, "Use Latch.make instead of Effect.makeLatch."},
    {"makeSemaphore", 1, "Use Semaphore.make instead of Effect.makeSemaphore."},
    {"catchAll", 2, "catch"},
    {"catchAllCause", 2, "catchCause"},
    {"catchAllDefect", 2, "catchDefect"},
    {"catchSome", 1, "Use Effect.catchIf instead. Note: the API shape changed from returning Option<Effect> to taking a predicate and handler separately."},
    {"catchSomeCause", 1, "Use Effect.catchCauseIf instead. Note: the API shape changed from returning Option<Effect> to taking a predicate and handler separately."},
    {"ensureErrorType", 2, "satisfiesErrorType"},
    {"ensureRequirementsType", 2, "satisfiesServicesType"},
    {"ensureSuccessType", 2, "satisfiesSuccessType"},
    {"fork", 2, "forkChild"},
    {"forkDaemon", 2, "forkDetach"},
    {"scopeWith", 2, "scopedWith"},
    {"serviceOptional", 2, "serviceOption"},
    {"tapErrorCause", 2, "tapCause"},
    {"catchSomeDefect", 1, "Use Effect.catchDefect or Effect.matchCause to handle specific defects."},
    {"forkAll", 1, "Fork effects individually with Effect.forEach and Effect.forkChild, or use Effect.all with concurrency options."},
    {"forkWithErrorHandler", 1, "Fork the effect with Effect.forkChild and observe the fiber result via Fiber.join or Fiber.await."},
    {"Tag", 1, "Use Context.Service instead of Effect.Tag."},
    {"Service", 1, "Use Context.Service instead of Effect.Service."},
    {"runtime", 1, "Runtime has been removed in Effect v4. Use Effect.context to grab services and then run using Effect.runPromiseWith."},
    {"bindAll", 1, "Use Effect.gen instead of Effect.bindAll."},
    {"EffectTypeId", 1, "EffectTypeId has been removed in Effect v4."},
    {"acquireReleaseInterruptible", 1, "Use Effect.acquireRelease instead."},
    {"allSuccesses", 1, "Use Effect.all with the { mode: 'either' } option and filter successes."},
    {"allWith", 1, "Use Effect.all with options instead."},
    {"allowInterrupt", 1, "Use Effect.yieldNow instead."},
    {"ap", 1, "Use Effect.map and Effect.flatMap to apply functions instead."},
    {"asSomeError", 1, "Use Effect.mapError(Option.some) instead."},
    {"asyncEffect", 1, "Use Effect.suspend combined with Effect.promise instead."},
    {"blocked", 1, "The request batching API has been reworked in Effect v4."},
    {"cacheRequestResult", 1, "The request batching API has been reworked in Effect v4."},
    {"cachedFunction", 1, "Use Effect.cached or implement caching with a Ref instead."},
    {"cause", 1, "Use Effect.matchCause or Effect.sandbox to access the cause."},
    {"checkInterruptible", 1, "Interruption checking has been removed in Effect v4."},
    {"clock", 1, "Use Effect.clockWith instead."},
    {"configProviderWith", 1, "ConfigProvider access has been reworked in Effect v4."},
    {"console", 1, "Use Effect.consoleWith or the Console service directly."},
    {"consoleWith", 1, "Console access has been reworked in Effect v4."},
    {"contextWithEffect", 1, "Use Effect.flatMap with service access instead."},
    {"custom", 1, "Use Effect.suspend or Effect.sync to create custom effects."},
    {"daemonChildren", 1, "Use Effect.forkDetach to fork detached fibers instead."},
    {"descriptor", 1, "Fiber descriptor access has been removed in Effect v4."},
    {"descriptorWith", 1, "Fiber descriptor access has been removed in Effect v4."},
    {"dieMessage", 1, "Use Effect.die(new Error(message)) instead."},
    {"dieSync", 1, "Use Effect.die with a lazily evaluated value instead."},
    {"diffFiberRefs", 1, "FiberRef has been replaced by Context.Reference in Effect v4."},
    {"disconnect", 1, "Fiber disconnect has been removed in Effect v4."},
    {"dropUntil", 1, "Use Array.dropUntil and Effect.forEach instead."},
    {"dropWhile", 1, "Use Array.dropWhile and Effect.forEach instead."},
    {"ensuringChild", 1, "Use Effect.onExit to manage child fiber cleanup instead."},
    {"ensuringChildren", 1, "Use Effect.onExit to manage child fiber cleanup instead."},
    {"every", 1, "Use Effect.forEach with a predicate check instead."},
    {"exists", 1, "Use Effect.forEach with a predicate check instead."},
    {"fiberIdWith", 1, "Use Effect.fiberId instead."},
    {"filterEffectOrElse", 1, "Use Effect.filterOrElse with an effectful predicate instead."},
    {"filterEffectOrFail", 1, "Use Effect.filterOrFail with an effectful predicate instead."},
    {"filterOrDie", 1, "Use Effect.filterOrFail and Effect.orDie instead."},
    {"filterOrDieMessage", 1, "Use Effect.filterOrFail and Effect.orDie instead."},
    {"finalizersMask", 1, "Finalizer masking has been removed in Effect v4."},
    {"flipWith", 1, "Use Effect.flip combined with the desired transformation instead."},
    {"fromFiber", 1, "Use Fiber.join instead."},
    {"fromFiberEffect", 1, "Use Effect.flatMap with Fiber.join instead."},
    {"fromNullable", 1, "Use Effect.suspend with null checks instead."},
    {"functionWithSpan", 1, "Use Effect.withSpan instead."},
    {"getFiberRefs", 1, "FiberRef has been replaced by Context.Reference in Effect v4."},
    {"getRuntimeFlags", 1, "Runtime flags have been removed in Effect v4."},
    {"head", 1, "Use Array.head and Effect.flatMap instead."},
    {"if", 1, "Use Effect.when instead of Effect.if."},
    {"ignoreLogged", 1, "Logging configuration has been reworked in Effect v4."},
    {"inheritFiberRefs", 1, "FiberRef has been replaced by Context.Reference in Effect v4."},
    {"interruptWith", 1, "Use Effect.interrupt instead."},
    {"intoDeferred", 1, "Use Deferred.complete instead."},
    {"iterate", 1, "Use Effect.whileLoop or recursion with Effect.suspend instead."},
    {"labelMetrics", 1, "Metric labeling has been reworked in Effect v4."},
    {"labelMetricsScoped", 1, "Metric labeling has been reworked in Effect v4."},
    {"liftPredicate", 1, "Use Effect.filterOrFail instead."},
    {"linkSpanCurrent", 1, "Use Effect.linkSpans instead."},
    {"locally", 1, "FiberRef.locally has been removed. Use Effect.provideService with Context.Reference instead."},
    {"locallyScoped", 1, "FiberRef.locally has been removed. Use Effect.provideService with Context.Reference instead."},
    {"locallyScopedWith", 1, "FiberRef.locally has been removed. Use Effect.provideService with Context.Reference instead."},
    {"locallyWith", 1, "FiberRef.locally has been removed. Use Effect.provideService with Context.Reference instead."},
    {"logAnnotations", 1, "Use Effect.annotateLogs instead."},
    {"loop", 1, "Use Effect.whileLoop or recursion with Effect.suspend instead."},
    {"mapAccum", 1, "Use Effect.gen with a mutable accumulator instead."},
    {"mapErrorCause", 1, "Use Effect.sandbox and Effect.mapError instead."},
    {"mapInputContext", 1, "Use Effect.provide with a layer instead."},
    {"merge", 1, "Use Effect.match or Effect.exit instead."},
    {"mergeAll", 1, "Use Effect.forEach with a mutable accumulator instead."},
    {"metricLabels", 1, "Metric labeling has been reworked in Effect v4."},
    {"negate", 1, "Use Effect.map with boolean negation instead."},
    {"none", 1, "Use Effect.filterOrFail or Effect.option instead."},
    {"once", 1, "Use Effect.cached instead."},
    {"optionFromOptional", 1, "Use Effect.option instead."},
    {"orDieWith", 1, "Use Effect.orDie or Effect.mapError combined with Effect.orDie instead."},
    {"orElse", 1, "Use Effect.catch or Effect.matchEffect instead."},
    {"orElseFail", 1, "Use Effect.mapError instead."},
    {"parallelErrors", 1, "Use Effect.all with concurrency options instead."},
    {"parallelFinalizers", 1, "Finalizer ordering configuration has been removed in Effect v4."},
    {"patchFiberRefs", 1, "FiberRef has been replaced by Context.Reference in Effect v4."},
    {"patchRuntimeFlags", 1, "Runtime flags have been removed in Effect v4."},
    {"raceWith", 1, "Use Effect.race or Effect.raceFirst instead."},
    {"random", 1, "Use Effect.randomWith instead."},
    {"randomWith", 1, "Random access has been reworked in Effect v4."},
    {"reduce", 1, "Use Effect.forEach with a mutable accumulator or Effect.gen instead."},
    {"reduceEffect", 1, "Use Effect.forEach with a mutable accumulator or Effect.gen instead."},
    {"reduceRight", 1, "Use Effect.forEach with a mutable accumulator or Effect.gen instead."},
    {"reduceWhile", 1, "Use Effect.gen with early return instead."},
    {"repeatN", 1, "Use Effect.repeat with a schedule instead."},
    {"runRequestBlock", 1, "The request batching API has been reworked in Effect v4."},
    {"scheduleForked", 1, "Use Effect.schedule combined with Effect.forkChild instead."},
    {"sequentialFinalizers", 1, "Finalizer ordering configuration has been removed in Effect v4."},
    {"serviceConstants", 1, "Service helpers have been removed. Use Context.Service and yield* to access services."},
    {"serviceFunction", 1, "Service helpers have been removed. Use Context.Service and yield* to access services."},
    {"serviceFunctionEffect", 1, "Service helpers have been removed. Use Context.Service and yield* to access services."},
    {"serviceFunctions", 1, "Service helpers have been removed. Use Context.Service and yield* to access services."},
    {"serviceMembers", 1, "Service helpers have been removed. Use Context.Service and yield* to access services."},
    {"setFiberRefs", 1, "FiberRef has been replaced by Context.Reference in Effect v4."},
    {"step", 1, "The request batching API has been reworked in Effect v4."},
    {"summarized", 1, "Use Effect.gen to capture before/after state instead."},
    {"supervised", 1, "Supervision has been reworked in Effect v4."},
    {"tagMetrics", 1, "Metric labeling has been reworked in Effect v4."},
    {"tagMetricsScoped", 1, "Metric labeling has been reworked in Effect v4."},
    {"takeUntil", 1, "Use Array.takeUntil and Effect.forEach instead."},
    {"takeWhile", 1, "Use Array.takeWhile and Effect.forEach instead."},
    {"tapBoth", 1, "Use Effect.tap and Effect.tapError instead."},
    {"timedWith", 1, "Use Effect.timed instead."},
    {"timeoutFail", 1, "Use Effect.timeout combined with Effect.catchTag for TimeoutException instead."},
    {"timeoutFailCause", 1, "Use Effect.timeout combined with Effect.sandbox instead."},
    {"timeoutTo", 1, "Use Effect.timeoutOption and Effect.map instead."},
    {"tracerWith", 1, "Use Effect.tracer instead."},
    {"transplant", 1, "Fiber transplanting has been removed in Effect v4."},
    {"transposeMapOption", 1, "Use Effect.map with Option operations instead."},
    {"transposeOption", 1, "Use Effect.option instead."},
    {"tryMap", 1, "Use Effect.map inside Effect.try instead."},
    {"tryMapPromise", 1, "Use Effect.tryPromise instead."},
    {"unless", 1, "Use Effect.when with a negated condition instead."},
    {"unlessEffect", 1, "Use Effect.when with a negated effectful condition instead."},
    {"unsafeMakeLatch", 1, "Use Effect.makeLatch instead."},
    {"unsafeMakeSemaphore", 1, "Use Effect.makeSemaphore instead."},
    {"unsandbox", 1, "Use Effect.catchCause instead."},
    {"updateFiberRefs", 1, "FiberRef has been replaced by Context.Reference in Effect v4."},
    {"using", 1, "Use Effect.scoped instead."},
    {"validateAll", 1, "Use Effect.all with { mode: 'validate' } instead."},
    {"validateFirst", 1, "Use Effect.all with { mode: 'validate' } instead."},
    {"validateWith", 1, "Use Effect.all with { mode: 'validate' } instead."},
    {"whenEffect", 1, "Use Effect.when with an effectful condition via Effect.flatMap instead."},
    {"whenFiberRef", 1, "FiberRef has been replaced by Context.Reference in Effect v4."},
    {"whenLogLevel", 1, "Log level checking has been reworked in Effect v4."},
    {"whenRef", 1, "Use Ref.get and Effect.when instead."},
    {"withClock", 1, "Clock configuration has been reworked in Effect v4."},
    {"withClockScoped", 1, "Clock configuration has been reworked in Effect v4."},
    {"withConfigProvider", 1, "ConfigProvider configuration has been reworked in Effect v4."},
    {"withConfigProviderScoped", 1, "ConfigProvider configuration has been reworked in Effect v4."},
    {"withConsole", 1, "Console configuration has been reworked in Effect v4."},
    {"withConsoleScoped", 1, "Console configuration has been reworked in Effect v4."},
    {"withEarlyRelease", 1, "Use Effect.scoped with manual resource management instead."},
    {"withMaxOpsBeforeYield", 1, "Use Context.Reference for MaxOpsBeforeYield configuration instead."},
    {"withMetric", 1, "Metric configuration has been reworked in Effect v4."},
    {"withRandom", 1, "Random configuration has been reworked in Effect v4."},
    {"withRandomFixed", 1, "Random configuration has been reworked in Effect v4."},
    {"withRandomScoped", 1, "Random configuration has been reworked in Effect v4."},
    {"withRequestBatching", 1, "Request batching configuration has been reworked in Effect v4."},
    {"withRequestCache", 1, "Request caching configuration has been reworked in Effect v4."},
    {"withRequestCaching", 1, "Request caching configuration has been reworked in Effect v4."},
    {"withRuntimeFlagsPatch", 1, "Runtime flags have been removed in Effect v4."},
    {"withRuntimeFlagsPatchScoped", 1, "Runtime flags have been removed in Effect v4."},
    {"withScheduler", 1, "Use Context.Reference for Scheduler configuration instead."},
    {"withSchedulingPriority", 1, "Scheduling priority configuration has been removed in Effect v4."},
    {"withTracerScoped", 1, "Use Effect.withTracer instead."},
    {"withUnhandledErrorLogLevel", 1, "Use Context.Reference for UnhandledLogLevel configuration instead."},
    {"zipLeft", 1, "Use Effect.tap instead of Effect.zipLeft."},
    {"zipRight", 1, "Use Effect.andThen instead of Effect.zipRight."},
};

static const MigrationEntry* migration_entry(Str name) {
    // 175 entries scanned for every property access is measurable; the index is
    // built once (thread-safe static init) and then only read.
    static const HashMap<Str, const MigrationEntry*>* index = [] {
        auto* m = create(make_map<Str, const MigrationEntry*>(512));
        for (auto& e : k_migrations) m->set(Str(e.name, int(strlen(e.name))), &e);
        return m;
    }();
    auto [found, ok] = index->find(name);
    return ok ? found : nullptr;
}
static void rule_outdatedApi(RuleContext& ctx) {
    if (!is_effect_v4(ctx.c)) return;
    int matches = 0;
    for (auto node : collect_nodes(ctx.sf)) {
        if (node->kind != Ast::KindPropertyAccessExpression) continue;
        auto pa = node->as_property_access_expression();
        if (!pa->name() || !pa->name()->text().n) continue;
        Str nm = pa->name()->text();
        auto me = migration_entry(nm);
        if (!me) continue;
        if (!pa->expression || !is_effect_module_expression(ctx.c, pa->expression)) continue;
        auto target_type = type_at_node(ctx.c, pa->expression);
        if (!target_type) continue;
        if (ctx.c->get_property_of_type(target_type, nm)) continue;
        Strings::Builder b;
        b.write_string(sstr("This project targets Effect v4, but this code uses the Effect v3 API `"));
        b.write_string(nm);
        b.write_string(sstr("`. The referenced API belongs to the v3 surface rather than the configured v4 surface. "));
        if (me->tag == 2 || me->tag == 3) {
            b.write_string(sstr("Renamed to "));
            b.write_string(sstr(me->text));
            b.write_string(sstr("."));
            if (me->tag == 3 && me->options) {
                b.write_string(sstr(" "));
                b.write_string(sstr(me->options));
            }
        } else {
            b.write_string(sstr(me->text));
        }
        b.write_string(sstr(" effect(outdatedApi)"));
        add_hit(ctx, pa->name(), copy_str(b.view()), 377052);
        ++matches;
    }
    if (matches > 0)
        ctx.add(0, 0,
                sstr("This project targets Effect v4, but this code uses Effect v3 APIs. The referenced API belongs to "
                     "the v3 surface rather than the configured v4 surface. effect(outdatedApi)"),
                377053);
}
static void flatten_type_union_members(Ast::Node* node, Slice<Ast::Node*>& out) {
    if (!node) return;
    node = Ast::skip_type_parentheses(node);
    if (!node) return;
    if (node->kind != Ast::KindUnionType) {
        out.push(node);
        return;
    }
    auto u = node->as_union_type_node();
    if (u->types)
        for (auto m : u->types->nodes) flatten_type_union_members(m, out);
}
static bool identifier_rooted_entity_name(Ast::Node* node) {
    while (node && node->kind == Ast::KindQualifiedName) node = node->as_qualified_name()->left;
    return node && node->kind == Ast::KindIdentifier;
}
static Ast::Symbol* type_union_entity_symbol(Checker::Checker* c, Ast::Node* node, int depth = 0) {
    if (!node || depth > 32) return nullptr;
    if (node->kind == Ast::KindIdentifier) {
        auto sym = c->get_symbol_at_location(node);
        if (!sym)
            sym = c->resolve_name(node, node->text(),
                                  Ast::SymbolFlagsValue | Ast::SymbolFlagsType | Ast::SymbolFlagsNamespace, nullptr,
                                  false, false);
        return alias_target_of(c, sym);
    }
    if (node->kind == Ast::KindQualifiedName) {
        auto qn = node->as_qualified_name();
        auto left = type_union_entity_symbol(c, qn->left, depth + 1);
        if (!left) return nullptr;
        Str member_name = qn->right ? qn->right->text() : Str{};
        Ast::Symbol* member = nullptr;
        if (auto exports = c->get_exports_of_module(left)) member = exports->get(member_name);
        return alias_target_of(c, member);
    }
    return nullptr;
}
static Ast::Node* parse_type_union_leaf(Ast::Node* node, Str* side_out, Ast::Node** helper_out,
                                      Ast::Node** helper_name_out) {
    if (!node) return nullptr;
    *helper_out = nullptr;
    if (helper_name_out) *helper_name_out = nullptr;
    if (node->kind == Ast::KindTypeQuery) {
        auto q = node->as_type_query_node();
        if (q->type_arguments && len(q->type_arguments->nodes)) return nullptr;
        if (!q->expr_name || q->expr_name->kind != Ast::KindQualifiedName) return nullptr;
        auto qn = q->expr_name->as_qualified_name();
        if (!qn->right || qn->right->kind != Ast::KindIdentifier) return nullptr;
        Str s = qn->right->text();
        if (s != "Type" && s != "Encoded") return nullptr;
        if (!identifier_rooted_entity_name(qn->left)) return nullptr;
        *side_out = s;
        return qn->left;
    }
    if (node->kind == Ast::KindTypeReference) {
        auto r = node->as_type_reference_node();
        if (!r->type_arguments || len(r->type_arguments->nodes) != 1) return nullptr;
        if (!r->type_name || r->type_name->kind != Ast::KindQualifiedName) return nullptr;
        auto qn = r->type_name->as_qualified_name();
        if (!qn->right || qn->right->kind != Ast::KindIdentifier) return nullptr;
        Str s = qn->right->text();
        if (s != "Type" && s != "Encoded") return nullptr;
        Ast::Node* helper = qn->left;
        if (helper && helper->kind == Ast::KindQualifiedName) helper = helper->as_qualified_name()->right;
        if (!helper || helper->kind != Ast::KindIdentifier) return nullptr;
        auto arg = r->type_arguments->nodes[0];
        if (!arg || arg->kind != Ast::KindTypeQuery) return nullptr;
        auto q = arg->as_type_query_node();
        if (q->type_arguments && len(q->type_arguments->nodes)) return nullptr;
        if (!identifier_rooted_entity_name(q->expr_name)) return nullptr;
        *side_out = s;
        *helper_out = helper;
        if (helper_name_out) *helper_name_out = r->type_name;
        return q->expr_name;
    }
    return nullptr;
}
static void rule_typeUnionToSchemaUnion(RuleContext& ctx) {
    if (ctx.sf->is_declaration_file) return;
    for (auto node : collect_nodes(ctx.sf)) {
        if (node->kind != Ast::KindTypeAliasDeclaration) continue;
        if (node->flags & Ast::NodeFlagsReparsed) continue;
        auto alias = node->as_type_alias_declaration();
        if (node->flags & Ast::NodeFlagsAmbient) continue;
        if (alias->type_parameters && len(alias->type_parameters->nodes)) continue;
        auto root = Ast::skip_type_parentheses(alias->type);
        if (!root || root->kind != Ast::KindUnionType) continue;
        Slice<Ast::Node*> types{};
        flatten_type_union_members(root, types);
        if (len(types) < 2) continue;
        bool ok = true;
        Str common_side{};
        for (int i = 0; i < len(types); ++i) {
            Str side{};
            Ast::Node* helper = nullptr;
            Ast::Node* helper_name = nullptr;
            auto name = parse_type_union_leaf(types[i], &side, &helper, &helper_name);
            if (!name) { ok = false; break; }
            if (i > 0 && side != common_side) { ok = false; break; }
            if (i == 0) common_side = side;
            if (helper) {
                bool helper_ok = false;
                if (common_side == sstr("Type")) {
                    helper_ok = is_effect_module_api(ctx.c, helper, "Schema", "Schema");
                } else if (common_side == sstr("Encoded")) {
                    helper_ok = is_effect_module_api(ctx.c, helper, "Schema", "Schema") ||
                                is_effect_module_api(ctx.c, helper, "Schema", "Codec");
                }
                if (!helper_ok) { ok = false; break; }
                auto hsym = type_union_entity_symbol(ctx.c, helper_name ? helper_name : helper);
                if (!hsym || !len(hsym->declarations())) { ok = false; break; }
            }
            auto sym = type_union_entity_symbol(ctx.c, name);
            if (!sym) { ok = false; break; }
            auto st = ctx.c->get_type_of_symbol(sym);
            SchemaParts sp;
            if (!schema_types(ctx.c, st, sp)) { ok = false; break; }
        }
        if (!ok) continue;
        Str msg = cat3(sstr("This type alias unions Schema `."), common_side,
                       sstr("` types without a runtime schema; compose them with `Schema.Union` and derive the type "
                            "from it. effect(typeUnionToSchemaUnion)"));
        add_hit(ctx, alias->name(), msg, 377159);
    }
}


static void rule_layerMergeAllWithDependencies(RuleContext& ctx) {
    for (auto node : collect_nodes(ctx.sf)) {
        if (node->kind != Ast::KindCallExpression) continue;
        auto call = node->as_call_expression();
        if (!call->arguments || len(call->arguments->nodes) < 2) continue;
        if (!is_effect_module_api(ctx.c, call->expression, "Layer", "mergeAll")) continue;
        auto args = call->arguments->nodes;
        struct LayerInfo {
            Ast::Node* arg;
            Checker::Type* requirements;
        };
        Slice<LayerInfo> infos{};
        struct Provided {
            Checker::Type* t;
            Ast::Node* provider;
        };
        Slice<Provided> provided{};
        for (auto arg : args) {
            auto lt = type_at_node(ctx.c, arg);
            LayerParts lp{};
            if (!lt || !layer_type(ctx.c, lt, lp)) continue;
            for (auto pt : union_members(lp.r_out)) {
                if (!pt || (pt->flags() & Checker::TypeFlagsNever)) continue;
                if (ctx.c->is_type_assignable_to(pt, lp.r_in)) continue;
                bool found = false;
                for (auto& e : provided)
                    if (e.t == pt) { e.provider = arg; found = true; break; }
                if (!found) provided.push(Provided{pt, arg});
            }
            infos.push(LayerInfo{arg, lp.r_in});
        }
        // provider arg -> consumed types
        Slice<Ast::Node*> providers{};
        Slice<Slice<Checker::Type*>> consumers{};
        for (auto& li : infos) {
            for (auto& pr : provided) {
                if (pr.provider == li.arg) continue;
                if (!ctx.c->is_type_assignable_to(pr.t, li.requirements)) continue;
                int idx = -1;
                for (int i = 0; i < len(providers); ++i)
                    if (providers[i] == pr.provider) { idx = i; break; }
                if (idx < 0) {
                    idx = len(providers);
                    providers.push(pr.provider);
                    consumers.push(Slice<Checker::Type*>{});
                }
                consumers[idx].push(pr.t);
            }
        }
        for (int i = 0; i < len(args); ++i) {
            auto arg = args[i];
            int idx = -1;
            for (int p = 0; p < len(providers); ++p)
                if (providers[p] == arg) { idx = p; break; }
            if (idx < 0) continue;
            Slice<Str> names{};
            for (auto t : consumers[idx]) {
                Str n = ctx.c->type_to_string(t);
                bool dup = false;
                for (auto e : names) if (e == n) { dup = true; break; }
                if (!dup) names.push(n);
            }
            if (!len(names)) continue;
            Strings::Builder joined;
            for (int k = 0; k < len(names); ++k) {
                if (k) joined.write_string(sstr(", "));
                joined.write_string(names[k]);
            }
            Str types = copy_str(joined.view());
            Strings::Builder b;
            b.write_string(sstr("This layer provides "));
            b.write_string(types);
            b.write_string(sstr(" which is required by another layer in the same Layer.mergeAll call. Layer.mergeAll "
                                "creates layers in parallel, so dependencies between layers will not be satisfied. "
                                "Consider moving this layer into a Layer.provideMerge after the Layer.mergeAll. "
                                "effect(layerMergeAllWithDependencies)"));
            add_hit(ctx, arg, copy_str(b.view()), 377035);
        }
    }
}

static bool equal_fold(Str a, Str b) {
    return Strings::to_lower(a) == Strings::to_lower(b);
}
static Str package_name_for(Compiler::Program* prog, Ast::SourceFile* sf) {
    if (!prog || !sf) return {};
    auto meta = prog->get_source_file_meta_data(sf->path_key());
    if (meta.package_json_directory == "") return {};
    auto pkg_path = meta.package_json_directory.resolve_file("package.json");
    auto info = prog->get_package_json_info(pkg_path);
    if (info && info->contents) return info->contents->name.text;
    return {};
}
static Str key_root_directory(Compiler::Program* prog, Ast::SourceFile* sf) {
    if (!prog || !sf) return {};
    auto meta = prog->get_source_file_meta_data(sf->path_key());
    if (meta.package_json_directory != "") return meta.package_json_directory.as_string();
    if (prog->options()->config_file_path != "")
        return TsPath::get_directory_path(prog->options()->config_file_path.as_string());
    return prog->common_source_directory().as_string();
}
static bool extends_heritage_calls(Checker::Checker* c, Ast::Node* cls) {
    return len(Ast::get_heritage_elements(cls, Ast::KindExtendsKeyword)) > 0;
}
static bool match_context_tag_key(Checker::Checker* c, Ast::Node* cls, Ast::Node*& key_out, Str& class_name_out) {
    auto name = cls ? cls->name() : nullptr;
    if (!name) return false;
    for (auto el : Ast::get_heritage_elements(cls, Ast::KindExtendsKeyword)) {
        if (!el || el->kind != Ast::KindExpressionWithTypeArguments) continue;
        auto ewa = el->as_expression_with_type_arguments();
        if (!ewa->expression || ewa->expression->kind != Ast::KindCallExpression) continue;
        auto outer = ewa->expression->as_call_expression();
        if (!outer->type_arguments || len(outer->type_arguments->nodes) == 0) continue;
        if (!outer->expression || outer->expression->kind != Ast::KindCallExpression) continue;
        auto inner = outer->expression->as_call_expression();
        if (!is_effect_module_api(c, inner->expression, "Context", "Tag")) continue;
        key_out = nullptr;
        if (inner->arguments && len(inner->arguments->nodes) && Ast::is_string_literal(inner->arguments->nodes[0]))
            key_out = inner->arguments->nodes[0];
        class_name_out = name->text();
        return true;
    }
    return false;
}
static bool match_data_tagged_key(Checker::Checker* c, Ast::Node* cls, const char* member, Ast::Node*& key_out,
                                  Str& class_name_out) {
    auto name = cls ? cls->name() : nullptr;
    if (!name) return false;
    for (auto el : Ast::get_heritage_elements(cls, Ast::KindExtendsKeyword)) {
        if (!el || el->kind != Ast::KindExpressionWithTypeArguments) continue;
        auto ewa = el->as_expression_with_type_arguments();
        if (!ewa->expression || ewa->expression->kind != Ast::KindCallExpression) continue;
        auto call = ewa->expression->as_call_expression();
        if (!is_effect_module_api(c, call->expression, "Data", member)) continue;
        key_out = nullptr;
        if (call->arguments && len(call->arguments->nodes) && Ast::is_string_literal(call->arguments->nodes[0]))
            key_out = call->arguments->nodes[0];
        class_name_out = name->text();
        return true;
    }
    return false;
}
static bool match_schema_tagged_key(Checker::Checker* c, Ast::Node* cls, const char* member, Ast::Node*& key_out,
                                    Str& class_name_out) {
    auto name = cls ? cls->name() : nullptr;
    if (!name) return false;
    for (auto el : Ast::get_heritage_elements(cls, Ast::KindExtendsKeyword)) {
        if (!el || el->kind != Ast::KindExpressionWithTypeArguments) continue;
        auto ewa = el->as_expression_with_type_arguments();
        if (!ewa->expression || ewa->expression->kind != Ast::KindCallExpression) continue;
        auto outer = ewa->expression->as_call_expression();
        if (!outer->expression || outer->expression->kind != Ast::KindCallExpression) continue;
        auto inner = outer->expression->as_call_expression();
        if (!inner->type_arguments || len(inner->type_arguments->nodes) == 0) continue;
        if (!is_effect_module_api(c, inner->expression, "Schema", member)) continue;
        key_out = nullptr;
        if (outer->arguments && len(outer->arguments->nodes) && Ast::is_string_literal(outer->arguments->nodes[0]))
            key_out = outer->arguments->nodes[0];
        class_name_out = name->text();
        return true;
    }
    return false;
}
static bool match_custom_identifier_key(Checker::Checker* c, Ast::Node* cls, Ast::Node*& key_out,
                                        Str& class_name_out) {
    auto name = cls ? cls->name() : nullptr;
    if (!name) return false;
    auto clauses = Ast::get_heritage_elements(cls, Ast::KindExtendsKeyword);
    Slice<Ast::Node*> queue{};
    for (auto el : clauses) queue.push(el);
    for (int qi = 0; qi < len(queue); ++qi) {
        auto current = queue[qi];
        if (!current) continue;
        if (current->kind == Ast::KindCallExpression) {
            auto call = current->as_call_expression();
            auto sig = c->get_resolved_signature(current, nullptr, Checker::CheckModeNormal);
            if (sig && call->arguments) {
                auto args = call->arguments->nodes;
                auto params = sig->parameters;
                for (int i = 0; i < len(args); ++i) {
                    if (!args[i] || !Ast::is_string_literal(args[i])) continue;
                    if (i >= len(params)) continue;
                    auto param = params[i];
                    if (!param) continue;
                    for (auto decl : param->declarations()) {
                        if (!decl) continue;
                        auto param_sf = Ast::get_source_file_of_node(decl);
                        if (!param_sf) continue;
                        Str dt = param_sf->text().sub(decl->pos(), decl->end());
                        if (Strings::contains(Strings::to_lower(dt), "@effect-identifier")) {
                            key_out = args[i];
                            class_name_out = name->text();
                            return true;
                        }
                    }
                }
            }
        }
        current->for_each_child([&](Ast::Node* child) -> bool {
            queue.push(child);
            return false;
        });
    }
    return false;
}
static uint32_t imul32(uint32_t a, uint32_t b) {
    return uint32_t(uint64_t(a) * uint64_t(b));
}
static Str cyrb53_key(Str text) {
    uint32_t h1 = 0xdeadbeefu, h2 = 0x41c6ce57u;
    for (int i = 0; i < text.n; ++i) {
        uint32_t ch = (unsigned char)text[i];
        h1 = imul32(h1 ^ ch, 2654435761u);
        h2 = imul32(h2 ^ ch, 1597334677u);
    }
    h1 = imul32(h1 ^ (h1 >> 16), 2246822507u);
    h1 ^= imul32(h2 ^ (h2 >> 13), 3266489909u);
    h2 = imul32(h2 ^ (h2 >> 16), 2246822507u);
    h2 ^= imul32(h1 ^ (h1 >> 13), 3266489909u);
    char buf[24];
    int n = snprintf(buf, sizeof(buf), "%08x%08x", h2, h1);
    return copy_str(Str(buf, n));
}
static Slice<KeyPattern> effective_key_patterns(Options* opts) {
    if (opts && len(opts->key_patterns)) return opts->key_patterns;
    Slice<KeyPattern> defs{};
    Slice<Str> skip{};
    skip.push(sstr("src/"));
    defs.push(KeyPattern{sstr("service"), sstr("default"), skip});
    defs.push(KeyPattern{sstr("custom"), sstr("default"), skip});
    return defs;
}
static Str create_key_string(Str file_name, Str package_name, Str package_directory, Str class_name, const char* target,
                             Slice<KeyPattern> patterns) {
    Str target_s = sstr(target);
    for (auto& kp : patterns) {
        if (kp.target != target_s) continue;
        int slash = -1;
        for (int i = file_name.n - 1; i >= 0; --i)
            if (file_name[i] == '/') { slash = i; break; }
        Str only = slash >= 0 ? file_name.from(slash + 1) : file_name;
        int dot = -1;
        for (int i = only.n - 1; i >= 0; --i)
            if (only[i] == '.') { dot = i; break; }
        if (dot >= 0) only = only.to(dot);
        if (Strings::to_lower(only) == "index") only = Str{};
        if (only.n && only[0] == '/') only = only.from(1);
        Str sub = slash >= 0 ? file_name.to(slash) : Str{};
        if (!Strings::has_prefix(sub, package_directory)) continue;
        sub = sub.from(package_directory.n);
        if (!Strings::has_suffix(sub, "/")) {
            Strings::Builder sb;
            sb.write_string(sub);
            sb.write_string(sstr("/"));
            sub = copy_str(sb.view());
        }
        if (sub.n && sub[0] == '/') sub = sub.from(1);
        for (auto prefix : kp.skip_leading_path) {
            if (Strings::has_prefix(sub, prefix)) {
                sub = sub.from(prefix.n);
                break;
            }
        }
        bool class_matches = equal_fold(only, class_name);
        Slice<Str> parts{};
        if (kp.pattern == "package-identifier") {
            parts.push(package_name);
            parts.push(only);
            if (!class_matches) parts.push(class_name);
        } else if (kp.pattern == "identifier") {
            parts.push(class_name);
        } else {
            parts.push(package_name);
            parts.push(sub);
            parts.push(only);
            if (!class_matches) parts.push(class_name);
        }
        Slice<Str> filtered{};
        for (auto part : parts) {
            while (part.n && part[0] == '/') part = part.from(1);
            while (part.n && part[part.n - 1] == '/') part = part.to(part.n - 1);
            if (Strings::trim_space(part).n) filtered.push(part);
        }
        Strings::Builder out;
        for (int i = 0; i < len(filtered); ++i) {
            if (i) out.write_string(sstr("/"));
            out.write_string(filtered[i]);
        }
        Str full = copy_str(out.view());
        if (kp.pattern == "default-hashed") return cyrb53_key(full);
        return full;
    }
    return {};
}
static void rule_deterministicKeys(RuleContext& ctx) {
    if (!ctx.opts) return;
    Compiler::Program* prog = ctx.c->program;
    auto patterns = effective_key_patterns(ctx.opts);
    bool extended = ctx.opts->extended_key_detection;
    for (auto node : collect_nodes(ctx.sf)) {
        if (node->kind != Ast::KindClassDeclaration || !node->name()) continue;
        Ast::Node* key_node = nullptr;
        Str class_name{};
        const char* target = nullptr;
        if (match_context_tag_key(ctx.c, node, key_node, class_name)) target = "service";
        if (!target) {
            Ast::Node* self = nullptr;
            Ast::Node* cname = nullptr;
            Ast::Node* key = nullptr;
            if (match_context_service_class(ctx.c, node, self, cname, key) && cname) {
                key_node = key;
                class_name = cname->text();
                target = "service";
            }
        }
        if (!target && match_data_tagged_key(ctx.c, node, "TaggedError", key_node, class_name)) target = "error";
        if (!target && match_schema_tagged_key(ctx.c, node, "TaggedError", key_node, class_name)) target = "error";
        if (!target && match_schema_tagged_key(ctx.c, node, "TaggedClass", key_node, class_name)) target = "taggedClass";
        if (!target && match_data_tagged_key(ctx.c, node, "TaggedClass", key_node, class_name)) target = "taggedClass";
        if (!target && match_schema_tagged_key(ctx.c, node, "TaggedRequest", key_node, class_name)) target = "taggedClass";
        if (!target && extended && match_custom_identifier_key(ctx.c, node, key_node, class_name)) target = "custom";
        if (!target || !key_node) continue;
        Str root = key_root_directory(prog, ctx.sf);
        if (!root.n) continue;
        Str pkg = package_name_for(prog, ctx.sf);
        Str expected = create_key_string(ctx.sf->file_name(), pkg, root, class_name, target, patterns);
        if (!expected.n) continue;
        Str actual = key_node->text();
        if (actual == expected) continue;
        Str msg = cat3(sstr("This key does not match the deterministic key for this declaration. The expected key is `"),
                       expected, sstr("`. effect(deterministicKeys)"));
        add_hit(ctx, key_node, msg, 377049);
    }
}

struct LeakedLeak {
    Str key;
    Checker::Type* type;
};
static bool type_is_scope(Checker::Checker* c, Checker::Type* t) {
    if (!t) return false;
    if (is_effect_v4(c)) return c->get_type_of_property_of_type(t, "~effect/Scope") != nullptr;
    // v3 Scope is a pipeable interface tagged with a required ScopeTypeId key.
    auto pipe_type = c->get_type_of_property_of_type(t, "pipe");
    if (!pipe_type || !len(c->get_signatures_of_type(pipe_type, Checker::SignatureKindCall))) return false;
    for (auto prop : c->get_properties_of_type(t)) {
        if (!(prop->flags() & Ast::SymbolFlagsProperty) || (prop->flags() & Ast::SymbolFlagsOptional)) continue;
        if (!prop->value_declaration()) continue;
        if (Strings::contains(prop->name(), "ScopeTypeId")) return true;
    }
    return false;
}
static bool has_leakable_annotation(Checker::Checker* c, Checker::Type* t) {
    if (!t) return false;
    auto sym = t->symbol();
    if (!sym) return false;
    while (sym->flags() & Ast::SymbolFlagsAlias) {
        auto next = c->get_immediate_aliased_symbol(sym);
        if (!next || next == sym) break;
        sym = next;
    }
    for (auto d : sym->declarations()) {
        auto sf = Ast::get_source_file_of_node(d);
        if (!sf || d->pos() < 0 || d->end() < d->pos() || d->end() > sf->text().n) continue;
        Str snippet = Strings::to_lower(sf->text().sub(d->pos(), d->end()));
        if (Strings::contains(snippet, "@effect-leakable-service")) return true;
    }
    return false;
}
static bool trivia_expects_leaking(RuleContext& ctx, Ast::Node* node, Str name) {
    int start = node->pos();
    int end = error_start(ctx.sf, node);
    if (start < 0) start = 0;
    if (end < start) end = start;
    Str text = ctx.sf->text();
    if (end > text.n) end = text.n;
    Str trivia = text.sub(start, end);
    int from = 0;
    while (from < trivia.n) {
        int nl = Strings::index_byte(trivia.from(from), '\n');
        int stop = nl >= 0 ? from + nl : trivia.n;
        Str line = trivia.sub(from, stop);
        int at = Strings::index(line, "@effect-expect-leaking");
        if (at >= 0) {
            Str suffix = line.from(at + int(sizeof("@effect-expect-leaking") - 1));
            if (Strings::contains(suffix, name)) return true;
        }
        if (nl < 0) break;
        from = stop + 1;
    }
    return false;
}
static bool has_expect_leaking_comment(RuleContext& ctx, Ast::Node* report_node, Str name) {
    if (!report_node || !name.n) return false;
    for (auto cur = report_node; cur; cur = cur->parent) {
        if (trivia_expects_leaking(ctx, cur, name)) return true;
        if (cur->kind == Ast::KindClassDeclaration || cur->kind == Ast::KindVariableStatement ||
            cur->kind == Ast::KindExpressionStatement || Ast::is_statement(cur))
            break;
    }
    return false;
}
static Slice<Checker::Type*> parse_leaked_requirements(RuleContext& ctx, Checker::Type* shape) {
    Slice<Checker::Type*> out{};
    if (!shape) return out;
    auto props = ctx.c->get_properties_of_type(shape);
    if (!len(props)) return out;
    Slice<Checker::Type*> memory{};
    bool shared_init = false;
    Slice<int> shared{};
    int effect_members = 0;
    for (auto prop : props) {
        auto pt = ctx.c->get_type_of_symbol(prop);
        if (!pt) continue;
        EffectParts ep{};
        Checker::Type* r_type = nullptr;
        if (effect_type(ctx.c, pt, ep)) {
            r_type = ep.r;
        } else {
            auto sigs = ctx.c->get_signatures_of_type(pt, Checker::SignatureKindCall);
            if (len(sigs) == 1) {
                auto rt = ctx.c->get_return_type_of_signature(sigs[0]);
                if (rt && effect_type(ctx.c, rt, ep)) r_type = ep.r;
            }
        }
        if (!r_type) continue;
        effect_members++;
        Slice<int> ids{};
        Slice<Checker::Type*> work{};
        for (auto m : union_members(r_type)) work.push(m);
        while (len(work)) {
            auto m = work[len(work) - 1];
            work.pop();
            if (!m) continue;
            if (m->flags() & Checker::TypeFlagsUnion) {
                for (auto mm : m->types()) work.push(mm);
                continue;
            }
            if (m->flags() & Checker::TypeFlagsConditional) {
                Checker::Checker* mc = m->checker;
                if (mc) {
                    auto true_type = mc->get_reduced_type(mc->get_true_type_from_conditional_type(m));
                    auto false_type = mc->get_reduced_type(mc->get_false_type_from_conditional_type(m));
                    if (true_type && false_type && (true_type->flags() & Checker::TypeFlagsNever) &&
                        (false_type->flags() & Checker::TypeFlagsNever))
                        continue;
                }
            }
            if ((m->flags() & Checker::TypeFlagsNever) || type_is_scope(ctx.c, m)) continue;
            int found = -1;
            for (int k = 0; k < len(memory); ++k) {
                auto known = memory[k];
                if (ctx.c->is_type_assignable_to(known, m) && ctx.c->is_type_assignable_to(m, known)) {
                    found = k;
                    break;
                }
            }
            if (found < 0) {
                found = len(memory);
                memory.push(m);
            }
            bool dup = false;
            for (auto id : ids) if (id == found) { dup = true; break; }
            if (!dup) ids.push(found);
        }
        if (!shared_init) {
            shared = ids;
            shared_init = true;
        } else {
            Slice<int> next{};
            for (auto id : shared) {
                bool in = false;
                for (auto id2 : ids) if (id == id2) { in = true; break; }
                if (in) next.push(id);
            }
            shared = next;
            if (!len(shared)) return out;
        }
    }
    if (!shared_init || !len(shared) || effect_members < 2) return out;
    for (auto id : shared) {
        if (id < 0 || id >= len(memory)) continue;
        auto t = memory[id];
        if (has_leakable_annotation(ctx.c, t)) continue;
        out.push(t);
    }
    return out;
}
static void rule_leakingRequirements(RuleContext& ctx) {
    for (auto node : collect_nodes(ctx.sf)) {
        Checker::Type* shape = nullptr;
        Ast::Node* report_node = nullptr;
        if (node->kind == Ast::KindCallExpression) {
            auto call = node->as_call_expression();
            if (!call->expression || call->expression->kind != Ast::KindPropertyAccessExpression) continue;
            auto pa = call->expression->as_property_access_expression();
            if (!pa->name() || pa->name()->kind != Ast::KindIdentifier) continue;
            Str nm = pa->name()->text();
            if (nm != "GenericTag" && nm != "Service") continue;
            report_node = node;
            auto t = type_at_node(ctx.c, node);
            ServiceParts sp{};
            if (t && service_type(ctx.c, t, sp)) shape = sp.shape;
            else if (t && context_tag(ctx.c, t, sp)) shape = sp.shape;
        } else if (node->kind == Ast::KindClassDeclaration) {
            auto name = node->name();
            if (!name) continue;
            auto elems = Ast::get_heritage_elements(node, Ast::KindExtendsKeyword);
            if (!len(elems)) continue;
            report_node = name;
            auto sym = ctx.c->get_symbol_at_location(name);
            auto t = sym ? ctx.c->get_type_of_symbol(sym) : nullptr;
            ServiceParts sp{};
            if (t && service_type(ctx.c, t, sp)) shape = sp.shape;
            else if (t && context_tag(ctx.c, t, sp)) shape = sp.shape;
        } else continue;
        if (!shape) continue;
        Slice<Checker::Type*> leaked = parse_leaked_requirements(ctx, shape);
        // Filter expected leaking comments.
        Slice<Checker::Type*> filtered{};
        for (auto t : leaked) {
            if (!has_expect_leaking_comment(ctx, report_node, ctx.c->type_to_string(t))) filtered.push(t);
        }
        leaked = filtered;
        if (!len(leaked)) continue;
        Slices::sort_func(leaked, [&](Checker::Type* a, Checker::Type* b) {
            return Cmp::compare(ctx.c->type_to_string(a), ctx.c->type_to_string(b)) < 0;
        });
        Str names = join_types(ctx.c, leaked, " | ");
        Strings::Builder b;
        b.write_string(sstr("Methods of this Service require `"));
        b.write_string(names);
        b.write_string(sstr("` from every caller.\n\nThe requirement becomes part of the public service surface instead "
                            "of remaining internal to Layer implementation.\n\nResolve these dependencies at Layer "
                            "creation and provide them to each method, so the service's type reflects its purpose, not "
                            "its implementation.\n\nTo suppress this diagnostic for specific dependency types that are "
                            "intentionally passed through (e.g., HttpServerRequest), add `@effect-leakable-service` JSDoc "
                            "to their interface declarations, or to this service by adding a `@effect-expect-leaking "));
        b.write_string(names);
        b.write_string(sstr("` JSDoc.\n\nMore info and examples at "
                            "https://effect.website/docs/requirements-management/layers/#avoiding-requirement-leakage "
                            "effect(leakingRequirements)"));
        add_hit(ctx, report_node, copy_str(b.view()), 377041);
        // Mark matched so we do not descend into children like Rust (matched true).
    }
}


static bool is_narrowable_reference(Ast::Node* node) {
    if (!node) return false;
    switch (node->kind) {
        case Ast::KindIdentifier:
        case Ast::KindThisKeyword:
        case Ast::KindSuperKeyword:
        case Ast::KindMetaProperty: return true;
        case Ast::KindPropertyAccessExpression:
            return is_narrowable_reference(node->as_property_access_expression()->expression);
        case Ast::KindParenthesizedExpression:
            return is_narrowable_reference(node->as_parenthesized_expression()->expression);
        case Ast::KindNonNullExpression:
            return is_narrowable_reference(node->as_non_null_expression()->expression);
        case Ast::KindElementAccessExpression: {
            auto ea = node->as_element_access_expression();
            if (!ea->argument_expression) return false;
            return Ast::is_string_or_numeric_literal_like(ea->argument_expression) ||
                   (Ast::is_entity_name_expression(ea->argument_expression) &&
                    is_narrowable_reference(ea->expression));
        }
        case Ast::KindBinaryExpression: {
            auto b = node->as_binary_expression();
            if (!b->operator_token) return false;
            if (b->operator_token->kind == Ast::KindCommaToken) return is_narrowable_reference(b->right);
            return Ast::is_assignment_operator(b->operator_token->kind) &&
                   Ast::is_left_hand_side_expression(b->left);
        }
        default: return false;
    }
}
// ---------------------------------------------------------------------------
// Native port of Effect's piping-flow analysis and missedPipeableOpportunity.

static bool pflow_ref_react_hook_name(Str name) {
    if (name.n < 4 || name[0] != 'u' || name[1] != 's' || name[2] != 'e') return false;
    char c = name[3];
    return (c >= 'A' && c <= 'Z') || (c >= '0' && c <= '9');
}
static Str pflow_reference_node_name(Ast::Node* node) {
    node = skip_parens(node);
    if (!node) return {};
    if (node->kind == Ast::KindIdentifier) return node->text();
    if (node->kind == Ast::KindPropertyAccessExpression) {
        auto pa = node->as_property_access_expression();
        return pa->name() ? pa->name()->text() : Str{};
    }
    return {};
}
static bool pflow_references_react(Checker::Checker* c) {
    static thread_local Checker::Checker* cached_checker = nullptr;
    static thread_local bool cached_value = false;
    if (cached_checker == c) return cached_value;
    bool result = false;
    if (c && c->program) {
        auto dep_has = [](PackageJson::JSONValue& v, Str key) {
            return v.type == PackageJson::JSONValueTypeObject && v.members && v.members->has(key);
        };
        Str react = sstr("react");
        Str types_react = sstr("@types/react");
        for (auto sf : c->program->get_source_files()) {
            if (!sf) continue;
            auto meta = c->program->get_source_file_meta_data(sf->path_key());
            if (meta.package_json_directory == "") continue;
            auto pkg_path = meta.package_json_directory.resolve_file("package.json");
            auto info = c->program->get_package_json_info(pkg_path);
            if (!info || !info->contents) continue;
            auto* pkg = info->contents;
            if (pkg->name.type != PackageJson::JSONValueTypeString) continue;
            Str name = pkg->name.text;
            bool installed = Strings::contains(sf->file_name(), "/node_modules/");
            if (name == react || name == types_react || dep_has(pkg->dependencies, react) ||
                dep_has(pkg->peer_dependencies, react) || dep_has(pkg->optional_dependencies, react) ||
                (!installed && dep_has(pkg->dev_dependencies, react))) {
                result = true;
                break;
            }
        }
    }
    cached_checker = c;
    cached_value = result;
    return result;
}
static bool pflow_is_fixed_binding(Checker::Checker* c, Ast::Symbol* sym) {
    if (!sym) return false;
    sym = alias_target_of(c, sym);
    if (!sym) return false;
    if (sym->flags() & (Ast::SymbolFlagsFunction | Ast::SymbolFlagsClass | Ast::SymbolFlagsEnum |
                        Ast::SymbolFlagsValueModule))
        return true;
    return c->is_constant_variable(sym);
}
static bool pflow_is_side_effect_free(Ast::Node* node) {
    if (!node) return false;
    switch (node->kind) {
        case Ast::KindIdentifier:
        case Ast::KindThisKeyword:
        case Ast::KindStringLiteral:
        case Ast::KindNumericLiteral:
        case Ast::KindBigIntLiteral:
        case Ast::KindNoSubstitutionTemplateLiteral:
        case Ast::KindTrueKeyword:
        case Ast::KindFalseKeyword:
        case Ast::KindNullKeyword:
        case Ast::KindArrowFunction:
        case Ast::KindFunctionExpression: return true;
        case Ast::KindPropertyAccessExpression:
            return pflow_is_side_effect_free(node->as_property_access_expression()->expression);
        case Ast::KindParenthesizedExpression:
            return pflow_is_side_effect_free(node->as_parenthesized_expression()->expression);
        default: return false;
    }
}
static bool pflow_has_fixed_value(Checker::Checker* c, Ast::Node* node);
static bool pflow_has_fixed_value(Checker::Checker* c, Ast::Node* node) {
    node = skip_parens(node);
    if (!node) return false;
    switch (node->kind) {
        case Ast::KindStringLiteral:
        case Ast::KindNumericLiteral:
        case Ast::KindBigIntLiteral:
        case Ast::KindNoSubstitutionTemplateLiteral:
        case Ast::KindTrueKeyword:
        case Ast::KindFalseKeyword:
        case Ast::KindNullKeyword:
        case Ast::KindArrowFunction:
        case Ast::KindFunctionExpression: return true;
        case Ast::KindIdentifier:
            return pflow_is_fixed_binding(c, c->get_symbol_at_location(node));
        case Ast::KindPropertyAccessExpression: {
            auto pa = node->as_property_access_expression();
            if ((node->flags & Ast::NodeFlagsOptionalChain) || !Ast::is_entity_name_expression(pa->expression))
                return false;
            auto sym = c->get_symbol_at_location(pa->expression);
            auto ns = alias_target_of(c, sym);
            if (!ns || !(ns->flags() & (Ast::SymbolFlagsValueModule | Ast::SymbolFlagsNamespaceModule))) return false;
            auto member = pa->name() ? c->get_symbol_at_location(pa->name()) : nullptr;
            return pflow_is_fixed_binding(c, member);
        }
        case Ast::KindObjectLiteralExpression: {
            auto obj = node->as_object_literal_expression();
            if (!obj->properties) return true;
            for (auto property : obj->properties->nodes) {
                if (!property) continue;
                auto name = property->name();
                if (name && name->kind == Ast::KindComputedPropertyName) return false;
                switch (property->kind) {
                    case Ast::KindPropertyAssignment: {
                        auto pa = property->as_property_assignment();
                        if (!pa->initializer || !pflow_has_fixed_value(c, pa->initializer)) return false;
                        break;
                    }
                    case Ast::KindShorthandPropertyAssignment: {
                        auto sym = name ? c->get_symbol_at_location(name) : nullptr;
                        if (!pflow_is_fixed_binding(c, sym)) return false;
                        break;
                    }
                    case Ast::KindMethodDeclaration: break;
                    default: return false;
                }
            }
            return true;
        }
        default: return false;
    }
}

enum PFlowKind { PF_Pipe, PF_Pipeable, PF_DataFirst, PF_DataLast, PF_Call, PF_CallWithOptionals, PF_EffectFn };
static bool split_effect_fn_args(Slice<Ast::Node*> args, Ast::Node*& body, Slice<Ast::Node*>& pipe_args);
static bool pflow_is_nested_call_kind(PFlowKind k) {
    return k == PF_Call || k == PF_DataFirst || k == PF_DataLast;
}

struct PFlowStep {
    PFlowKind kind{};
    Ast::Node* callee{};
    Ast::Node* call{};       // call node for Call/DataFirst/DataLast/CallWithOptionals
    Ast::Node* pipe_call{};  // enclosing pipe call for Pipe/Pipeable steps
    int pipe_index{};
    Slice<Ast::Node*> args{};
    bool has_args{};
    bool out_resolved{};
    Checker::Type* out_type{};
};
struct PFlow {
    Ast::Node* node{};
    Ast::Node* subject{};
    Slice<PFlowStep> steps{};
    Checker::Type* subject_type{};
};
static thread_local Ast::SourceFile* g_flows_file;
static thread_local Slice<PFlow> g_flows_for_file;
static thread_local bool g_flows_valid;
static thread_local u64 g_flows_generation;


static Checker::Signature* pflow_raw_signature(Checker::Signature* sig) {
    while (sig && sig->target) sig = sig->target;
    return sig;
}
static bool pflow_same_symbol_reference(Checker::Checker* c, Ast::Symbol* a, Ast::Symbol* b) {
    return a && b && c->get_symbol_if_same_reference(a, b) != nullptr;
}
static Slice<Checker::Type*> pflow_type_arguments_for_resolved_signature(Checker::Checker* c,
                                                                          Checker::Signature* sig) {
    Slice<Checker::Type*> out{};
    if (!sig || !sig->mapper) return out;
    auto type_params = sig->target ? sig->target->type_parameters() : sig->type_parameters();
    if (!len(type_params)) return out;
    for (auto tp : type_params) out.push(sig->mapper->map(tp));
    return out;
}
static bool pflow_symbol_is_optional(Ast::Symbol* sym) {
    return sym && (sym->flags() & Ast::SymbolFlagsOptional);
}
static bool pflow_is_likely_self_parameter(Ast::Symbol* sym) {
    if (!sym) return false;
    Str name = sym->name();
    // lowercase prefix check (Go strings.ToLower on ASCII names)
    char buf[8];
    int n = name.n < (int)sizeof(buf) - 1 ? name.n : (int)sizeof(buf) - 1;
    for (int i = 0; i < n; ++i) {
        char ch = name[i];
        if (ch >= 'A' && ch <= 'Z') ch = char(ch - 'A' + 'a');
        buf[i] = ch;
    }
    buf[n] = 0;
    Str lower(buf, n);
    if (lower == sstr("this")) return true;
    if (lower.n >= 4 && lower[0] == 's' && lower[1] == 'e' && lower[2] == 'l' && lower[3] == 'f') return true;
    return false;
}

// --- signature shape comparison (ported from ets_typeparser pipeable_signature_shape) ---

static bool pflow_is_no_infer_type(Checker::Type* t) {
    if (!t || !(t->flags_ & Checker::TypeFlagsSubstitution)) return false;
    auto st = t->as_substitution_type();
    return st->constraint && (st->constraint->flags_ & Checker::TypeFlagsUnknown);
}
static bool pflow_is_type_parameter_type_node(Checker::Checker* c, Ast::Node* node, Ast::Symbol* binder) {
    if (!node || node->kind != Ast::KindTypeReference) return false;
    auto reference = node->as_type_reference_node();
    if (reference->type_arguments) return false;
    auto symbol = reference->type_name ? c->get_symbol_at_location(reference->type_name) : nullptr;
    return pflow_same_symbol_reference(c, symbol, binder);
}
static bool pflow_is_numeric_literal_type_node(Ast::Node* node, const char* value) {
    if (!node || node->kind != Ast::KindLiteralType) return false;
    auto literal = node->as_literal_type_node()->literal;
    return literal && literal->kind == Ast::KindNumericLiteral && literal->text() == sstr(value);
}
static bool pflow_is_no_infer_alias_declaration(Checker::Checker* c, Ast::Node* decl) {
    if (!decl || decl->kind != Ast::KindTypeAliasDeclaration) return false;
    auto alias_decl = decl->as_type_alias_declaration();
    if (!alias_decl->type_parameters || len(alias_decl->type_parameters->nodes) != 1) return false;
    auto body = alias_decl->type;
    if (!body) return false;
    if (body->kind == Ast::KindIntrinsicKeyword) return true;
    if (body->kind != Ast::KindIndexedAccessType) return false;
    auto indexed = body->as_indexed_access_type_node();
    auto object_type = indexed->object_type;
    auto index_type = indexed->index_type;
    if (!object_type || object_type->kind != Ast::KindTupleType || !index_type ||
        index_type->kind != Ast::KindConditionalType)
        return false;
    auto tuple = object_type->as_tuple_type_node();
    if (!tuple->elements || len(tuple->elements->nodes) != 1) return false;
    auto type_parameter = alias_decl->type_parameters->nodes[0];
    auto builder_name = type_parameter ? type_parameter->name() : nullptr;
    auto binder = builder_name ? c->get_symbol_at_location(builder_name) : nullptr;
    auto conditional = index_type->as_conditional_type_node();
    return binder && conditional->extends_type && conditional->extends_type->kind == Ast::KindAnyKeyword &&
           pflow_is_numeric_literal_type_node(conditional->true_type, "0") && conditional->false_type &&
           conditional->false_type->kind == Ast::KindNeverKeyword &&
           pflow_is_type_parameter_type_node(c, tuple->elements->nodes[0], binder) &&
           pflow_is_type_parameter_type_node(c, conditional->check_type, binder);
}
static Checker::Type* pflow_no_infer_base_type(Checker::Checker* c, Checker::Type* t) {
    if (!t) return nullptr;
    if (pflow_is_no_infer_type(t)) return t->as_substitution_type()->base_type;
    if (t->alias && len(t->alias->type_arguments_) == 1) {
        auto sym = t->alias->symbol_;
        if (sym) {
            for (auto decl : sym->declarations()) {
                if (pflow_is_no_infer_alias_declaration(c, decl)) return t->alias->type_arguments_[0];
            }
        }
    }
    return nullptr;
}
static Checker::Type* pflow_non_distributed_type_parameter(Checker::Type* t) {
    if (t && (t->flags_ & Checker::TypeFlagsTypeParameter)) {
        auto tp = t->as_type_parameter();
        if (tp->is_distributed) return tp->constraint;
    }
    return t;
}
static Checker::Type* pflow_self_type_ignoring_guard(Checker::Checker* c, Checker::Type* t) {
    if (t && (t->flags_ & Checker::TypeFlagsConditional) && !t->alias) {
        return c->get_false_type_from_conditional_type(t);
    }
    return t;
}

struct PFlowTypePair { Checker::Type* left{}; Checker::Type* right{}; };

struct PFlowShapeMatcher {
    Checker::Checker* c{};
    Slice<PFlowTypePair> l2r{};
    Slice<PFlowTypePair> r2l{};
    Slice<Checker::Type*> left_binders{};
    Slice<Checker::Type*> right_binders{};
    Slice<PFlowTypePair> active{};
    int work{};
    int union_search{};
    bool self_dual{};
    bool instantiated{};
    Checker::Type* extra_binder{};
    Checker::Type* extra_binder_target{};
    bool extra_binder_matches_any{};

    bool has_binder(Slice<Checker::Type*> list, Checker::Type* t) {
        for (auto x : list)
            if (x == t) return true;
        return false;
    }
    Checker::Type* find_map(Slice<PFlowTypePair> list, Checker::Type* k) {
        for (auto& p : list)
            if (p.left == k) return p.right;
        return nullptr;
    }
    bool has_pair(Slice<PFlowTypePair> list, Checker::Type* a, Checker::Type* b) {
        for (auto& p : list)
            if (p.left == a && p.right == b) return true;
        return false;
    }
    PFlowShapeMatcher clone() {
        PFlowShapeMatcher m;
        m.c = c;
        for (auto p : l2r) m.l2r.push(p);
        for (auto p : r2l) m.r2l.push(p);
        for (auto p : left_binders) m.left_binders.push(p);
        for (auto p : right_binders) m.right_binders.push(p);
        for (auto p : active) m.active.push(p);
        m.work = work;
        m.union_search = union_search;
        m.self_dual = self_dual;
        m.instantiated = instantiated;
        m.extra_binder = extra_binder;
        m.extra_binder_target = extra_binder_target;
        m.extra_binder_matches_any = extra_binder_matches_any;
        return m;
    }
    void commit(PFlowShapeMatcher& b) {
        l2r = b.l2r;
        r2l = b.r2l;
        left_binders = b.left_binders;
        right_binders = b.right_binders;
        extra_binder = b.extra_binder;
        extra_binder_target = b.extra_binder_target;
    }
    void register_binders(Slice<Checker::Type*> types, bool left) {
        for (auto t : types) {
            if (!t || !(t->flags_ & Checker::TypeFlagsTypeParameter)) continue;
            auto& list = left ? left_binders : right_binders;
            if (!has_binder(list, t)) list.push(t);
        }
    }
    bool compare_type(Checker::Checker* c, Checker::Type* left, Checker::Type* right, int depth);
    bool compare_type_active(Checker::Checker* c, Checker::Type* left, Checker::Type* right, int depth);
    bool compare_parameter(Checker::Checker* c, Ast::Symbol* left, bool left_rest, Ast::Symbol* right,
                           bool right_rest, int depth);
    bool compare_subject_parameter(Checker::Checker* c, Ast::Symbol* left, Ast::Symbol* right);
    bool compare_type_list(Checker::Checker* c, Slice<Checker::Type*> left, Slice<Checker::Type*> right, int depth);
    bool compare_union(Checker::Checker* c, Slice<Checker::Type*> left, Slice<Checker::Type*> right, int depth);
    bool compare_union_at(Checker::Checker* c, Slice<Checker::Type*> left, Slice<Checker::Type*> right,
                          Slice<bool> used, int index, int depth);
    bool compare_object(Checker::Checker* c, Checker::Type* left, Checker::Type* right, int depth);
    bool compare_anonymous_object(Checker::Checker* c, Checker::Type* left, Checker::Type* right, int depth);
    bool compare_signature(Checker::Checker* c, Checker::Signature* left, Checker::Signature* right, int depth);
    bool compare_type_parameter(Checker::Checker* c, Checker::Type* left, Checker::Type* right);
    bool validate_binders(Checker::Checker* c);
    bool compare_optional_type(Checker::Checker* c, Checker::Type* left, Checker::Type* right);
    bool compare_optional_type_at(Checker::Checker* c, Checker::Type* left, Checker::Type* right, int depth);
};

static bool pflow_same_optional_symbol(Checker::Checker* c, Ast::Symbol* left, Ast::Symbol* right) {
    if (!left || !right) return left == right;
    return pflow_same_symbol_reference(c, left, right);
}

bool PFlowShapeMatcher::compare_optional_type_at(Checker::Checker* c, Checker::Type* left, Checker::Type* right, int depth) {
    if (!left || !right) return left == right;
    return compare_type(c, left, right, depth + 1);
}
bool PFlowShapeMatcher::compare_optional_type(Checker::Checker* c, Checker::Type* left, Checker::Type* right) {
    return compare_optional_type_at(c, left, right, 0);
}

bool PFlowShapeMatcher::compare_type_parameter(Checker::Checker* c, Checker::Type* left, Checker::Type* right) {
    if (right == extra_binder) return false;
    bool left_local = has_binder(left_binders, left);
    bool right_local = has_binder(right_binders, right);
    if (left_local || right_local) {
        if (!left_local || !right_local) return false;
        if (auto mapped = find_map(l2r, left)) return mapped == right;
        if (auto mapped = find_map(r2l, right)) return mapped == left;
        l2r.push(PFlowTypePair{left, right});
        r2l.push(PFlowTypePair{right, left});
        return true;
    }
    return left == right || pflow_same_symbol_reference(c, left->symbol(), right->symbol());
}

bool PFlowShapeMatcher::compare_parameter(Checker::Checker* c, Ast::Symbol* left, bool left_rest, Ast::Symbol* right,
                                          bool right_rest, int depth) {
    if (!left || !right) return false;
    if (left_rest != right_rest || pflow_symbol_is_optional(left) != pflow_symbol_is_optional(right)) return false;
    return compare_type(c, c->get_type_of_symbol(left), c->get_type_of_symbol(right), depth + 1);
}

bool PFlowShapeMatcher::compare_subject_parameter(Checker::Checker* c, Ast::Symbol* left, Ast::Symbol* right) {
    if (!self_dual) return compare_parameter(c, left, false, right, false, 0);
    if (!left || !right) return false;
    if (pflow_symbol_is_optional(left) != pflow_symbol_is_optional(right))
        return compare_parameter(c, left, false, right, false, 0);
    auto right_symbol_type = c->get_type_of_symbol(right);
    auto right_type = pflow_self_type_ignoring_guard(c, right_symbol_type);
    auto left_type = c->get_type_of_symbol(left);
    return compare_type(c, left_type, right_type, 1);
}

bool PFlowShapeMatcher::compare_type_list(Checker::Checker* c, Slice<Checker::Type*> left, Slice<Checker::Type*> right,
                                          int depth) {
    if (len(left) != len(right)) return false;
    for (int i = 0; i < len(left); ++i)
        if (!compare_type(c, left[i], right[i], depth + 1)) return false;
    return true;
}

bool PFlowShapeMatcher::compare_union_at(Checker::Checker* c, Slice<Checker::Type*> left, Slice<Checker::Type*> right,
                                         Slice<bool> used, int index, int depth) {
    if (index == len(left)) return true;
    for (int ri = 0; ri < len(right); ++ri) {
        if (used[ri]) continue;
        if (++union_search > 128) return false;
        PFlowShapeMatcher branch = clone();
        if (!branch.compare_type(c, left[index], right[ri], depth + 1)) continue;
        Slice<bool> next_used{};
        for (int k = 0; k < len(used); ++k) next_used.push(used[k]);
        next_used[ri] = true;
        if (branch.compare_union_at(c, left, right, next_used, index + 1, depth + 1)) {
            commit(branch);
            return true;
        }
    }
    return false;
}

bool PFlowShapeMatcher::compare_union(Checker::Checker* c, Slice<Checker::Type*> left, Slice<Checker::Type*> right,
                                      int depth) {
    if (len(left) != len(right)) return false;
    Slice<bool> used{};
    for (int i = 0; i < len(right); ++i) used.push(false);
    return compare_union_at(c, left, right, used, 0, depth + 1);
}

bool PFlowShapeMatcher::compare_signature(Checker::Checker* c, Checker::Signature* left, Checker::Signature* right,
                                          int depth) {
    if (!left || !right) return false;
    if (Checker::signature_has_rest_parameter(left) != Checker::signature_has_rest_parameter(right) ||
        left->min_argument_count != right->min_argument_count ||
        (c->get_type_predicate_of_signature(left) || c->get_type_predicate_of_signature(right)))
        return false;
    register_binders(left->type_parameters(), true);
    register_binders(right->type_parameters(), false);
    auto lp = left->parameters;
    auto rp = right->parameters;
    if (len(lp) != len(rp)) return false;
    auto lthis = left->this_parameter();
    auto rthis = right->this_parameter();
    if ((lthis != nullptr) != (rthis != nullptr)) return false;
    if (lthis && !compare_parameter(c, lthis, false, rthis, false, depth + 1)) return false;
    for (int i = 0; i < len(lp); ++i) {
        if (!compare_parameter(c, lp[i], i == len(lp) - 1 && Checker::signature_has_rest_parameter(left), rp[i],
                               i == len(rp) - 1 && Checker::signature_has_rest_parameter(right), depth + 1))
            return false;
    }
    auto lret = c->get_return_type_of_signature(left);
    auto rret = c->get_return_type_of_signature(right);
    return compare_type(c, lret, rret, depth + 1);
}

bool PFlowShapeMatcher::compare_anonymous_object(Checker::Checker* c, Checker::Type* left, Checker::Type* right,
                                                 int depth) {
    auto lp = c->get_properties_of_type(left);
    auto rp = c->get_properties_of_type(right);
    if (len(lp) != len(rp)) return false;
    for (auto lprop : lp) {
        if (!lprop) continue;
        Ast::Symbol* rprop = nullptr;
        for (auto cand : rp) {
            if (!cand) continue;
            if (cand->name() == lprop->name()) {
                if (rprop) return false;
                rprop = cand;
            }
        }
        if (!rprop) return false;
        if (pflow_symbol_is_optional(lprop) != pflow_symbol_is_optional(rprop) ||
            c->is_readonly_symbol(lprop) != c->is_readonly_symbol(rprop))
            return false;
        if (!compare_type(c, c->get_type_of_symbol(lprop), c->get_type_of_symbol(rprop), depth + 1)) return false;
    }
    auto li = c->get_index_infos_of_type(left);
    auto ri = c->get_index_infos_of_type(right);
    if (len(li) != len(ri)) return false;
    for (int i = 0; i < len(li); ++i) {
        if (!li[i] || !ri[i]) return false;
        if (li[i]->is_readonly != ri[i]->is_readonly ||
            !compare_type(c, li[i]->key_type, ri[i]->key_type, depth + 1) ||
            !compare_type(c, li[i]->value_type, ri[i]->value_type, depth + 1))
            return false;
    }
    if (len(c->get_signatures_of_type(left, Checker::SignatureKindConstruct)) != 0 ||
        len(c->get_signatures_of_type(right, Checker::SignatureKindConstruct)) != 0)
        return false;
    auto lc = c->get_signatures_of_type(left, Checker::SignatureKindCall);
    auto rc = c->get_signatures_of_type(right, Checker::SignatureKindCall);
    if (len(lc) != len(rc)) return false;
    for (int i = 0; i < len(lc); ++i) {
        if (!instantiated && (lc[i]->target || rc[i]->target)) return false;
        if (!compare_signature(c, lc[i], rc[i], depth + 1)) return false;
    }
    return true;
}

bool PFlowShapeMatcher::compare_object(Checker::Checker* c, Checker::Type* left, Checker::Type* right, int depth) {
    auto lf = left->object_flags();
    auto rf = right->object_flags();
    bool lmapped = (lf & Checker::ObjectFlagsMapped) != 0;
    bool rmapped = (rf & Checker::ObjectFlagsMapped) != 0;
    if (lmapped || rmapped) {
        if (!lmapped || !rmapped) return false;
        auto lmap = left->as_mapped_type();
        auto rmap = right->as_mapped_type();
        return lmap && rmap && lmap->declaration == rmap->declaration;
    }
    if ((lf & (Checker::ObjectFlagsReverseMapped | Checker::ObjectFlagsEvolvingArray |
               Checker::ObjectFlagsInstantiationExpressionType)) ||
        (rf & (Checker::ObjectFlagsReverseMapped | Checker::ObjectFlagsEvolvingArray |
               Checker::ObjectFlagsInstantiationExpressionType)))
        return false;
    bool lref = (lf & Checker::ObjectFlagsReference) != 0;
    bool rref = (rf & Checker::ObjectFlagsReference) != 0;
    if (lref || rref) {
        if (!lref || !rref) return false;
        auto lt = left->target();
        auto rt = right->target();
        if (!(lt == rt || pflow_same_symbol_reference(c, lt ? lt->symbol() : nullptr, rt ? rt->symbol() : nullptr)))
            return false;
        return compare_type_list(c, c->get_type_arguments(left), c->get_type_arguments(right), depth + 1);
    }
    bool lanon = (lf & Checker::ObjectFlagsAnonymous) != 0;
    bool ranon = (rf & Checker::ObjectFlagsAnonymous) != 0;
    if (!lanon || !ranon)
        return !lanon && !ranon && pflow_same_symbol_reference(c, left->symbol(), right->symbol());
    return compare_anonymous_object(c, left, right, depth + 1);
}

bool PFlowShapeMatcher::compare_type_active(Checker::Checker* c, Checker::Type* left, Checker::Type* right, int depth) {
    if (left->alias || right->alias) {
        if (!left->alias || !right->alias) return false;
        return pflow_same_symbol_reference(c, left->alias->symbol_, right->alias->symbol_) &&
               compare_type_list(c, Slice<Checker::Type*>(left->alias->type_arguments_),
                                 Slice<Checker::Type*>(right->alias->type_arguments_), depth + 1);
    }
    bool lb = (left->flags_ & Checker::TypeFlagsTypeParameter) != 0;
    bool rb = (right->flags_ & Checker::TypeFlagsTypeParameter) != 0;
    if (lb || rb) return lb && rb && compare_type_parameter(c, left, right);
    if (left->flags_ != right->flags_) return false;
    auto flags = left->flags();
    if (flags & Checker::TypeFlagsUnion) return compare_union(c, left->types(), right->types(), depth + 1);
    if (flags & Checker::TypeFlagsIntersection)
        return compare_type_list(c, left->types(), right->types(), depth + 1);
    if (flags & Checker::TypeFlagsConditional) {
        auto lc = left->as_conditional_type();
        auto rc = right->as_conditional_type();
        if (!lc || !rc) return false;
        return compare_type(c, lc->check_type, rc->check_type, depth + 1) &&
               compare_type(c, lc->extends_type, rc->extends_type, depth + 1) &&
               compare_type(c, c->get_true_type_from_conditional_type(left),
                            c->get_true_type_from_conditional_type(right), depth + 1) &&
               compare_type(c, c->get_false_type_from_conditional_type(left),
                            c->get_false_type_from_conditional_type(right), depth + 1);
    }
    if (flags & Checker::TypeFlagsIndexedAccess) {
        auto li = left->as_indexed_access_type();
        auto ri = right->as_indexed_access_type();
        return li && ri && compare_type(c, li->object_type, ri->object_type, depth + 1) &&
               compare_type(c, li->index_type, ri->index_type, depth + 1);
    }
    if (flags & Checker::TypeFlagsIndex) {
        auto li = left->as_index_type();
        auto ri = right->as_index_type();
        return li && ri && compare_type(c, li->target_, ri->target_, depth + 1);
    }
    if (flags & Checker::TypeFlagsTemplateLiteral) {
        auto lt = left->as_template_literal_type();
        auto rt = right->as_template_literal_type();
        if (!lt || !rt || len(lt->texts) != len(rt->texts) || len(lt->types_) != len(rt->types_)) return false;
        for (int i = 0; i < len(lt->texts); ++i)
            if (lt->texts[i] != rt->texts[i]) return false;
        return compare_type_list(c, Slice<Checker::Type*>(lt->types_), Slice<Checker::Type*>(rt->types_), depth + 1);
    }
    if (flags & Checker::TypeFlagsStringMapping) {
        auto ls = left->as_string_mapping_type();
        auto rs = right->as_string_mapping_type();
        return ls && rs && pflow_same_symbol_reference(c, left->symbol(), right->symbol()) &&
               compare_type(c, ls->target_, rs->target_, depth + 1);
    }
    if (flags & Checker::TypeFlagsSubstitution) {
        auto ls = left->as_substitution_type();
        auto rs = right->as_substitution_type();
        return ls && rs && compare_type(c, ls->base_type, rs->base_type, depth + 1) &&
               compare_type(c, ls->constraint, rs->constraint, depth + 1);
    }
    if (flags & Checker::TypeFlagsObject) return compare_object(c, left, right, depth + 1);
    if (flags & Checker::TypeFlagsLiteral) {
        auto ll = left->as_literal_type();
        auto rl = right->as_literal_type();
        return ll && rl && ll->value == rl->value &&
               pflow_same_optional_symbol(c, left->symbol(), right->symbol());
    }
    if ((flags & Checker::TypeFlagsUniqueESSymbol) || (flags & Checker::TypeFlagsEnum))
        return pflow_same_symbol_reference(c, left->symbol(), right->symbol());
    return (flags & Checker::TypeFlagsSingleton) != 0;
}

bool PFlowShapeMatcher::compare_type(Checker::Checker* c, Checker::Type* left, Checker::Type* right, int depth) {
    left = pflow_non_distributed_type_parameter(left);
    right = pflow_non_distributed_type_parameter(right);
    if (left == right) return left != nullptr;
    if (!left || !right) return false;
    if (depth > 64) return false;
    if (++work > 4096) return false;
    if (auto base = pflow_no_infer_base_type(c, left)) return compare_type(c, base, right, depth + 1);
    if (auto base = pflow_no_infer_base_type(c, right)) return compare_type(c, left, base, depth + 1);
    if (self_dual && !(left->flags_ & Checker::TypeFlagsTypeParameter) &&
        (right->flags_ & Checker::TypeFlagsTypeParameter) && has_binder(right_binders, right) &&
        !find_map(r2l, right)) {
        if (extra_binder_matches_any) return extra_binder == right;
        if (extra_binder) return extra_binder == right && extra_binder_target == left;
        extra_binder = right;
        extra_binder_target = left;
        return true;
    }
    PFlowTypePair pair{left, right};
    if (has_pair(active, left, right)) return true;
    active.push(pair);
    bool result = compare_type_active(c, left, right, depth);
    for (int i = len(active) - 1; i >= 0; --i)
        if (active[i].left == left && active[i].right == right) {
            for (int j = i; j < len(active) - 1; ++j) active[j] = active[j + 1];
            active.pop();
            break;
        }
    return result;
}

bool PFlowShapeMatcher::validate_binders(Checker::Checker* c) {
    int extra_count = extra_binder ? 1 : 0;
    if (len(left_binders) != len(right_binders) - extra_count || len(l2r) != len(left_binders)) return false;
    if (self_dual) {
        if (!extra_binder) return false;
        if (c->get_constraint_of_type_parameter(extra_binder) || c->get_default_from_type_parameter(extra_binder))
            return false;
    }
    PFlowShapeMatcher bounds = clone();
    bounds.extra_binder_matches_any = true;
    for (auto& pair : l2r) {
        auto l = pair.left;
        auto r = pair.right;
        auto lmods = c->get_type_parameter_modifiers(l) & (Ast::ModifierFlagsIn | Ast::ModifierFlagsOut | Ast::ModifierFlagsConst);
        auto rmods = c->get_type_parameter_modifiers(r) & (Ast::ModifierFlagsIn | Ast::ModifierFlagsOut | Ast::ModifierFlagsConst);
        if (lmods != rmods) return false;
        auto lcon = c->get_constraint_of_type_parameter(l);
        auto rcon = c->get_constraint_of_type_parameter(r);
        if (!bounds.compare_optional_type(c, lcon, rcon)) return false;
        auto ldef = c->get_default_from_type_parameter(l);
        auto rdef = c->get_default_from_type_parameter(r);
        if ((ldef != nullptr) != (rdef != nullptr)) {
            if (!self_dual) continue;
            if (!ldef) ldef = lcon;
            if (!rdef) rdef = rcon;
        }
        if (!bounds.compare_optional_type(c, ldef, rdef)) return false;
    }
    return true;
}

// --- signature match helpers ---

struct PFlowWitness {
    Slice<Checker::Type*> argument_types{};
    Checker::Type* subject_type{};
};

static bool pflow_has_compatible_call_shape(Checker::Checker* c, Checker::Type* left, Checker::Type* right) {
    if (!left || !right) return false;
    bool left_callable = len(c->get_signatures_of_type(left, Checker::SignatureKindCall)) > 0;
    bool right_callable = len(c->get_signatures_of_type(right, Checker::SignatureKindCall)) > 0;
    return left_callable == right_callable;
}
static bool pflow_same_shallow_type_origin(Checker::Checker* c, Checker::Type* left, Checker::Type* right) {
    if (left == right) return true;
    if (!left || !right) return false;
    if ((left->object_flags() & Checker::ObjectFlagsReference) ||
        (right->object_flags() & Checker::ObjectFlagsReference)) {
        if (!(left->object_flags() & Checker::ObjectFlagsReference) ||
            !(right->object_flags() & Checker::ObjectFlagsReference))
            return false;
        auto lt = left->target();
        auto rt = right->target();
        return lt == rt || pflow_same_symbol_reference(c, lt ? lt->symbol() : nullptr, rt ? rt->symbol() : nullptr);
    }
    if (left->alias || right->alias) {
        if (!left->alias || !right->alias) return false;
        return pflow_same_symbol_reference(c, left->alias->symbol_, right->alias->symbol_);
    }
    if (left->symbol() || right->symbol())
        return pflow_same_symbol_reference(c, left->symbol(), right->symbol());
    return left->flags() == right->flags() && (left->flags() & Checker::TypeFlagsSingleton);
}
static bool pflow_type_accepts_argument(Checker::Checker* c, Checker::Type* argument, Checker::Type* parameter) {
    if (!argument || !parameter) return false;
    if (parameter->flags_ & Checker::TypeFlagsTypeParameter) {
        auto constraint = c->get_constraint_of_type_parameter(parameter);
        return !constraint || pflow_type_accepts_argument(c, argument, constraint);
    }
    return pflow_same_shallow_type_origin(c, argument, parameter) || c->is_type_assignable_to(argument, parameter);
}
static bool pflow_argument_types_match_parameters(Checker::Checker* c, Slice<Checker::Type*> args,
                                                  Checker::Signature* sig) {
    if (!sig) return false;
    if (len(args) < sig->min_argument_count) return false;
    auto params = sig->parameters;
    if (!len(params)) return len(args) == 0;
    if (len(args) > len(params) && !Checker::signature_has_rest_parameter(sig)) return false;
    for (int i = 0; i < len(args); ++i) {
        int pi = i;
        if (pi >= len(params)) pi = len(params) - 1;
        auto param_type = c->get_type_of_symbol(params[pi]);
        if (!pflow_type_accepts_argument(c, args[i], param_type) &&
            (len(sig->type_parameters()) == 0 || !pflow_has_compatible_call_shape(c, args[i], param_type)))
            return false;
    }
    return true;
}
static bool pflow_candidate_accepts_subject(Checker::Checker* c, Checker::Signature* candidate, Checker::Type* subject_type) {
    if (!candidate || !subject_type) return false;
    auto candidate_return = c->get_return_type_of_signature(candidate);
    for (auto returned : c->get_signatures_of_type(candidate_return, Checker::SignatureKindCall)) {
        if (!returned || len(returned->parameters) != 1 || Checker::signature_has_rest_parameter(returned)) continue;
        auto parameter_type = c->get_type_of_symbol(returned->parameters[0]);
        if (pflow_type_accepts_argument(c, subject_type, parameter_type) ||
            ((len(candidate->type_parameters()) > 0 || len(returned->type_parameters()) > 0) &&
             pflow_has_compatible_call_shape(c, subject_type, parameter_type)))
            return true;
    }
    return false;
}

static bool pflow_compare_signature_types(Checker::Checker* c, Checker::Signature* data_first, Checker::Signature* candidate,
                                          int subject_index, bool self_dual) {
    if (!data_first || !candidate) return false;
    auto left_parameters = data_first->parameters;
    if (subject_index < 0 || subject_index >= len(left_parameters)) return false;
    if (self_dual && !pflow_is_likely_self_parameter(left_parameters[subject_index])) return false;
    auto right_parameters = candidate->parameters;
    if (len(right_parameters) != len(left_parameters) - 1) return false;
    auto candidate_return = c->get_return_type_of_signature(candidate);
    auto returned_signatures = c->get_signatures_of_type(candidate_return, Checker::SignatureKindCall);
    if (len(returned_signatures) != 1 || returned_signatures[0]->target) return false;
    auto returned = returned_signatures[0];
    if (len(returned->parameters) != 1 || Checker::signature_has_rest_parameter(returned)) return false;
    if (self_dual && !pflow_is_likely_self_parameter(returned->parameters[0])) return false;
    PFlowShapeMatcher m;
    m.c = c;
    m.self_dual = self_dual;
    m.register_binders(data_first->type_parameters(), true);
    m.register_binders(candidate->type_parameters(), false);
    m.register_binders(returned->type_parameters(), false);
    if (self_dual) {
        if (len(m.right_binders) != len(m.left_binders) + 1) return false;
    } else if (len(m.left_binders) != len(m.right_binders)) {
        return false;
    }
    int ri = 0;
    for (int li = 0; li < len(left_parameters); ++li) {
        if (li == subject_index) continue;
        if (!m.compare_parameter(c, left_parameters[li],
                                 li == len(left_parameters) - 1 && Checker::signature_has_rest_parameter(data_first),
                                 right_parameters[ri],
                                 ri == len(right_parameters) - 1 && Checker::signature_has_rest_parameter(candidate), 0))
            return false;
        ++ri;
    }
    if (!m.compare_subject_parameter(c, left_parameters[subject_index], returned->parameters[0])) return false;
    auto left_return = c->get_return_type_of_signature(data_first);
    auto right_return = c->get_return_type_of_signature(returned);
    if (!m.compare_type(c, left_return, right_return, 0)) return false;
    return m.validate_binders(c);
}

static bool pflow_contains_type(Slice<Checker::Type*> list, Checker::Type* t) {
    for (auto x : list)
        if (x == t) return true;
    return false;
}
static bool pflow_substitutes_container_binder(Checker::Checker* c, Slice<Checker::Type*> df_binders,
                                               Slice<Checker::Type*> binders, P<Checker::TypeMapper> mapper) {
    bool container = false;
    Slice<Checker::Type*> renamed{};
    for (auto binder : binders) {
        auto target = c->instantiate_type(binder, mapper);
        auto constraint = c->get_constraint_of_type_parameter(binder);
        if (constraint && pflow_contains_type(binders, constraint) &&
            target == c->instantiate_type(constraint, mapper))
            continue;
        if (!pflow_contains_type(df_binders, target)) {
            container = container || constraint != nullptr;
            continue;
        }
        if (pflow_contains_type(renamed, target)) return false;
        renamed.push(target);
    }
    return container;
}
static bool pflow_visit_recursive_type_alias(Checker::Checker* c, HashMap<Ast::Symbol*, bool>& visiting,
                                              Ast::Node* node) {
    if (!node) return false;
    if (node->kind != Ast::KindIdentifier) {
        bool found = false;
        node->for_each_child([&](Ast::Node* child) -> bool {
            if (pflow_visit_recursive_type_alias(c, visiting, child)) {
                found = true;
                return true;
            }
            return false;
        });
        return found;
    }
    auto symbol = c->get_symbol_at_location(node);
    if (!symbol) return false;
    symbol = alias_target_of(c, symbol);
    if (!symbol || !(symbol->flags() & Ast::SymbolFlagsTypeAlias)) return false;
    auto [active, has_active] = visiting.find(symbol);
    if (has_active) return active;
    visiting.set(symbol, true);
    for (auto alias_declaration : symbol->declarations()) {
        if (alias_declaration && alias_declaration->kind == Ast::KindTypeAliasDeclaration) {
            auto type_node = alias_declaration->as_type_alias_declaration()->type;
            if (type_node && pflow_visit_recursive_type_alias(c, visiting, type_node)) return true;
        }
    }
    visiting.set(symbol, false);
    return false;
}
static bool pflow_uses_recursive_type_alias(Checker::Checker* c, Ast::Node* declaration) {
    if (!declaration) return true;
    auto return_type = declaration->type();
    if (!return_type) return true;
    HashMap<Ast::Symbol*, bool> visiting = make_map<Ast::Symbol*, bool>();
    for (auto type_parameter : declaration->type_parameters())
        if (pflow_visit_recursive_type_alias(c, visiting, type_parameter)) return true;
    for (auto parameter : declaration->parameters()) {
        if (!parameter) continue;
        auto pd = parameter->kind == Ast::KindParameter ? parameter->as_parameter_declaration() : nullptr;
        if (pd && pd->type && pflow_visit_recursive_type_alias(c, visiting, pd->type)) return true;
    }
    return pflow_visit_recursive_type_alias(c, visiting, return_type);
}
static bool pflow_instantiates_to_data_first(Checker::Checker* c, Checker::Signature* data_first,
                                             Checker::Signature* candidate, int subject_index) {
    auto left_parameters = data_first->parameters;
    auto right_parameters = candidate->parameters;
    if (subject_index < 0 || subject_index >= len(left_parameters) ||
        len(right_parameters) != len(left_parameters) - 1 || Checker::signature_has_rest_parameter(data_first) ||
        Checker::signature_has_rest_parameter(candidate) || c->get_type_predicate_of_signature(data_first))
        return false;
    auto candidate_return = c->get_return_type_of_signature(candidate);
    auto returned_signatures = c->get_signatures_of_type(candidate_return, Checker::SignatureKindCall);
    if (len(returned_signatures) != 1 || returned_signatures[0]->target) return false;
    auto returned = returned_signatures[0];
    if (len(returned->parameters) != 1 || Checker::signature_has_rest_parameter(returned) ||
        c->get_type_predicate_of_signature(returned))
        return false;
    if (!pflow_is_likely_self_parameter(left_parameters[subject_index]) ||
        !pflow_is_likely_self_parameter(returned->parameters[0]))
        return false;
    Slice<Checker::Type*> binders{};
    for (auto tp : candidate->type_parameters()) binders.push(tp);
    for (auto tp : returned->type_parameters()) binders.push(tp);
    auto self_type = c->get_type_of_symbol(returned->parameters[0]);
    if (!pflow_contains_type(binders, self_type) || !c->get_constraint_of_type_parameter(self_type)) return false;
    if (!candidate->declaration()) return false;
    if (pflow_uses_recursive_type_alias(c, candidate->declaration())) return false;
    Slice<Ast::Symbol*> paired{};
    for (int i = 0; i < len(right_parameters); ++i) {
        if (i == subject_index) paired.push(returned->parameters[0]);
        paired.push(right_parameters[i]);
    }
    if (subject_index == len(right_parameters)) paired.push(returned->parameters[0]);
    if (len(paired) != len(left_parameters)) return false;
    auto context = c->new_inference_context(binders, nullptr, Checker::InferenceFlagsNone, nullptr);
    auto inferences = context->inferences;
    for (int i = 0; i < len(left_parameters); ++i) {
        if (pflow_symbol_is_optional(left_parameters[i]) != pflow_symbol_is_optional(paired[i])) return false;
        auto source = c->get_type_of_symbol(left_parameters[i]);
        auto target = c->get_type_of_symbol(paired[i]);
        c->infer_types(inferences, source, target, Checker::InferencePriorityNone, false);
    }
    auto mapper = c->get_mapper_from_context(context);
    if (!pflow_substitutes_container_binder(c, data_first->type_parameters(), binders, mapper)) return false;
    PFlowShapeMatcher m;
    m.c = c;
    m.instantiated = true;
    for (int i = 0; i < len(left_parameters); ++i) {
        auto left_type = c->get_type_of_symbol(left_parameters[i]);
        auto right_type = c->instantiate_type(c->get_type_of_symbol(paired[i]), mapper);
        if (!m.compare_type(c, left_type, right_type, 0)) return false;
    }
    auto left_return = c->get_return_type_of_signature(data_first);
    auto right_return = c->instantiate_type(c->get_return_type_of_signature(returned), mapper);
    return m.compare_type(c, left_return, right_return, 0);
}

static bool pflow_matches_pipeable_signature(Checker::Checker* c, Checker::Signature* data_first,
                                             Checker::Signature* candidate, int subject_index,
                                             PFlowWitness* witness) {
    if (!data_first || !candidate || subject_index < 0 || subject_index >= len(data_first->parameters)) return false;
    if (!witness) return false;
    if (!pflow_argument_types_match_parameters(c, witness->argument_types, candidate)) return false;
    if (!pflow_candidate_accepts_subject(c, candidate, witness->subject_type)) return false;
    auto df = pflow_raw_signature(data_first);
    auto cand = pflow_raw_signature(candidate);
    if (!df || !cand) return false;
    if (pflow_compare_signature_types(c, df, cand, subject_index, false)) return true;
    if (pflow_instantiates_to_data_first(c, df, cand, subject_index)) return true;
    if (pflow_compare_signature_types(c, df, cand, subject_index, true)) return true;
    return false;
}

static bool pflow_matches_pipeable_signature_by_declaration(Checker::Checker* c, Checker::Signature* data_first,
                                                            Checker::Signature* candidate, int subject_index) {
    if (!data_first || !candidate || subject_index < 0 || subject_index >= len(data_first->parameters)) return false;
    Slice<Checker::Type*> args{};
    Checker::Type* subject_type = nullptr;
    for (int i = 0; i < len(data_first->parameters); ++i) {
        if (i == subject_index) {
            subject_type = c->get_type_of_symbol(data_first->parameters[i]);
            continue;
        }
        args.push(c->get_type_of_symbol(data_first->parameters[i]));
    }
    if (!pflow_argument_types_match_parameters(c, args, candidate)) return false;
    if (!pflow_candidate_accepts_subject(c, candidate, subject_type)) return false;
    auto df = pflow_raw_signature(data_first);
    auto cand = pflow_raw_signature(candidate);
    if (!df || !cand) return false;
    if (pflow_compare_signature_types(c, df, cand, subject_index, false)) return true;
    if (pflow_instantiates_to_data_first(c, df, cand, subject_index)) return true;
    return false;
}
static void rule_missingPipeableSignature(RuleContext& ctx) {
    auto module_symbol = ctx.c->get_symbol_of_declaration(ctx.sf->as_node());
    if (!module_symbol) return;
    auto* exports = ctx.c->get_exports_of_module(module_symbol);
    if (!exports) return;
    for (auto [export_name, export_symbol] : Ast::SymbolMap::all(exports)) {
        if (!export_symbol) continue;
        auto target = export_symbol;
        if (target->flags() & Ast::SymbolFlagsAlias) {
            auto next = ctx.c->resolve_alias(target);
            if (next && next != ctx.c->unknown_symbol) target = next;
        }
        Ast::Node* target_declaration = nullptr;
        for (auto d : target->declarations()) {
            if (Ast::get_source_file_of_node(d) == ctx.sf) {
                target_declaration = d;
                break;
            }
        }
        if (!target_declaration) continue;
        Ast::Node* location = nullptr;
        if (target->value_declaration()) location = target->value_declaration()->name();
        if (!location) location = target_declaration->name();
        if (!location) location = target_declaration;
        auto export_type = ctx.c->get_type_of_symbol(target);
        if (!export_type) continue;
        auto signatures = ctx.c->get_signatures_of_type(export_type, Checker::SignatureKindCall);
        if (!len(signatures)) continue;
        Slice<Checker::Signature*> pipeable_targets{};
        Slice<Checker::Signature*> has_pipeable{};
        auto contains_sig = [](Slice<Checker::Signature*>& list, Checker::Signature* sig) {
            for (auto x : list)
                if (x == sig) return true;
            return false;
        };
        for (auto data_first : signatures) {
            if (!data_first || Checker::signature_has_rest_parameter(data_first) ||
                len(data_first->parameters) < 2)
                continue;
            int n = len(data_first->parameters);
            int indices[2] = {0, n - 1};
            for (int k = 0; k < 2; ++k) {
                int subject_index = indices[k];
                for (auto candidate : signatures) {
                    if (!candidate || candidate == data_first) continue;
                    if (pflow_matches_pipeable_signature_by_declaration(ctx.c, data_first, candidate, subject_index)) {
                        if (!contains_sig(has_pipeable, data_first)) has_pipeable.push(data_first);
                        if (!contains_sig(pipeable_targets, candidate)) pipeable_targets.push(candidate);
                    }
                }
            }
        }
        for (auto signature : signatures) {
            if (!signature || Checker::signature_has_rest_parameter(signature) || len(signature->parameters) < 2)
                continue;
            if (contains_sig(pipeable_targets, signature) || contains_sig(has_pipeable, signature)) continue;
            bool declared_local =
                signature->declaration() && Ast::get_source_file_of_node(signature->declaration()) == ctx.sf;
            bool local_syntax = false;
            if (!declared_local) {
                auto vd = target->value_declaration();
                if (vd && Ast::get_source_file_of_node(vd) == ctx.sf) {
                    Ast::Node* expr = nullptr;
                    if (vd->kind == Ast::KindVariableDeclaration)
                        expr = vd->as_variable_declaration()->initializer;
                    else if (vd->kind == Ast::KindExportAssignment)
                        expr = vd->as_export_assignment()->expression;
                    if (expr) {
                        auto e = Ast::skip_outer_expressions(expr, Ast::OEKAll);
                        if (e && (e->kind == Ast::KindArrowFunction || e->kind == Ast::KindFunctionExpression)) {
                            local_syntax = true;
                        } else if (e && e->kind == Ast::KindCallExpression) {
                            auto callee = Ast::skip_outer_expressions(e->as_call_expression()->expression, Ast::OEKAll);
                            if (callee && is_effect_module_api(ctx.c, callee, "Function", "dual"))
                                local_syntax = true;
                        }
                    }
                }
            }
            if (!declared_local && !local_syntax) continue;
            Str sig_text = ctx.c->signature_to_arrow_string(signature, location);
            Strings::Builder b;
            b.write_string(sstr("Exported function `"));
            b.write_string(export_name);
            b.write_string(sstr("` has no pipeable overload corresponding to its signature `"));
            b.write_string(sig_text);
            b.write_string(sstr("`. effect(missingPipeableSignature)"));
            add_hit(ctx, location, copy_str(b.view()), 377101);
        }
    }
}

static bool pflow_is_sibling_intersection_constituent(Ast::Node* left, Ast::Node* right) {
    auto owner = [](Ast::Node* decl) -> Ast::Node* {
        if (!decl || decl->kind != Ast::KindFunctionType) return nullptr;
        auto parent = decl->parent;
        while (parent && parent->kind == Ast::KindParenthesizedType) parent = parent->parent;
        if (!parent || parent->kind != Ast::KindIntersectionType) return nullptr;
        return parent;
    };
    auto lo = owner(left);
    return lo && lo == owner(right);
}

struct PDataFirstResult {
    Ast::Node* subject{};
    Slice<Ast::Node*> args{};
    int subject_index{};
    Ast::Node* callee{};
};
static bool pflow_parse_data_first_or_last_call(Checker::Checker* c, Ast::Node* node, PDataFirstResult& out) {
    if (!node || node->kind != Ast::KindCallExpression) return false;
    auto call = node->as_call_expression();
    Slice<Ast::Node*> arguments = call->arguments ? Slice<Ast::Node*>(call->arguments->nodes) : Slice<Ast::Node*>{};
    if (len(arguments) < 2) return false;
    for (auto arg : arguments)
        if (arg && arg->kind == Ast::KindSpreadElement) return false;
    auto resolved = c->get_resolved_signature(node, nullptr, Checker::CheckModeNormal);
    if (!resolved) return false;
    if (len(arguments) < resolved->min_argument_count ||
        (len(arguments) > len(resolved->parameters) && !Checker::signature_has_rest_parameter(resolved)))
        return false;
    auto resolved_raw_sig = pflow_raw_signature(resolved);
    auto resolved_declaration = resolved_raw_sig ? resolved_raw_sig->declaration() : nullptr;
    Ast::Symbol* resolved_symbol = nullptr;
    if (resolved_declaration) resolved_symbol = c->get_symbol_of_declaration(resolved_declaration);
    if (resolved_declaration && !resolved_symbol) return false;
    auto callee_type = type_at_node(c, call->expression);
    if (!callee_type) return false;
    auto candidates = c->get_signatures_of_type(callee_type, Checker::SignatureKindCall);
    Slice<int> subject_indexes{};
    subject_indexes.push(0);
    if (len(arguments) == 2) {
        int last = len(arguments) - 1;
        bool prefer_first = false;
        if (len(resolved->parameters) > 0) prefer_first = pflow_is_likely_self_parameter(resolved->parameters[0]);
        subject_indexes = Slice<int>{};
        if (prefer_first) {
            subject_indexes.push(0);
            subject_indexes.push(last);
        } else {
            subject_indexes.push(last);
            subject_indexes.push(0);
        }
    }
    auto same_dual = [&](Checker::Signature* candidate) -> bool {
        if (!resolved_symbol) return true;
        auto cr = pflow_raw_signature(candidate);
        auto cd = cr ? cr->declaration() : nullptr;
        if (!cd) return false;
        auto cs = c->get_symbol_of_declaration(cd);
        if (cs && c->get_symbol_if_same_reference(resolved_symbol, cs)) return true;
        return pflow_is_sibling_intersection_constituent(resolved_declaration, cd);
    };
    struct PMatchOutcome {
        bool found{};
        bool decided{};
        PDataFirstResult res{};
    };
    auto match_with = [&](Checker::Signature* data_first) -> PMatchOutcome {
        PMatchOutcome outcome{};
        for (int si : subject_indexes) {
            Slice<Ast::Node*> args{};
            for (int k = 0; k < len(arguments); ++k)
                if (k != si) args.push(arguments[k]);
            PFlowWitness witness{};
            witness.subject_type = type_at_node(c, arguments[si]);
            for (auto a : args) witness.argument_types.push(type_at_node(c, a));
            if (!witness.subject_type) break;
            for (auto cand : candidates) {
                if (!same_dual(cand)) continue;
                if (!pflow_matches_pipeable_signature(c, data_first, cand, si, &witness)) continue;
                if (outcome.found && outcome.res.subject_index != si) {
                    auto prev_param = len(data_first->parameters) > outcome.res.subject_index
                                          ? data_first->parameters[outcome.res.subject_index]
                                          : nullptr;
                    if (prev_param && pflow_is_likely_self_parameter(prev_param)) {
                        outcome.decided = true;
                        return outcome;
                    }
                    return PMatchOutcome{false, true, {}};
                }
                outcome.found = true;
                outcome.res = PDataFirstResult{arguments[si], args, si, call->expression};
                break;
            }
        }
        return outcome;
    };
    auto m = match_with(resolved);
    if (m.found || m.decided) {
        if (m.found) out = m.res;
        return m.found;
    }
    if (!len(resolved->parameters) || !pflow_is_likely_self_parameter(resolved->parameters[0])) return false;
    for (auto alternative : candidates) {
        if (pflow_raw_signature(alternative) == resolved_raw_sig || !same_dual(alternative) ||
            len(alternative->parameters) != len(resolved->parameters) ||
            Checker::signature_has_rest_parameter(alternative) != Checker::signature_has_rest_parameter(resolved) ||
            !pflow_is_likely_self_parameter(alternative->parameters[0]))
            continue;
        auto m2 = match_with(alternative);
        if (m2.found || m2.decided) {
            if (m2.found) out = m2.res;
            return m2.found;
        }
    }
    return false;
}

struct PCallWithOptionalsResult {
    Ast::Node* subject{};
    Slice<Ast::Node*> args{};
};
static bool pflow_parse_call_with_optionals(Checker::Checker* c, Ast::Node* node, PCallWithOptionalsResult& out) {
    if (!node || node->kind != Ast::KindCallExpression) return false;
    auto call = node->as_call_expression();
    Slice<Ast::Node*> arguments = call->arguments ? Slice<Ast::Node*>(call->arguments->nodes) : Slice<Ast::Node*>{};
    if (len(arguments) < 2) return false;
    for (auto arg : arguments)
        if (arg && arg->kind == Ast::KindSpreadElement) return false;
    auto callee_type = type_at_node(c, call->expression);
    if (!callee_type) return false;
    if (len(c->get_signatures_of_type(callee_type, Checker::SignatureKindCall)) != 1) return false;
    auto signature = c->get_resolved_signature(node, nullptr, Checker::CheckModeNormal);
    if (!signature || signature->min_argument_count != 1 || Checker::signature_has_rest_parameter(signature) ||
        len(arguments) > len(signature->parameters))
        return false;
    out.subject = arguments[0];
    out.args = Slice<Ast::Node*>{};
    for (int i = 1; i < len(arguments); ++i) out.args.push(arguments[i]);
    return true;
}

struct PSingleArgResult {
    Ast::Node* node{};
    Ast::Node* callee{};
    Slice<Ast::Node*> args{};
    bool has_args{};
    Ast::Node* type_args_src{};
    Ast::Node* subject{};
};
static bool pflow_parse_single_arg_call(Checker::Checker* c, Ast::Node* node, PSingleArgResult& out) {
    if (!node || node->kind != Ast::KindCallExpression) return false;
    auto call = node->as_call_expression();
    Slice<Ast::Node*> arguments = call->arguments ? Slice<Ast::Node*>(call->arguments->nodes) : Slice<Ast::Node*>{};
    if (len(arguments) != 1) return false;
    if (!arguments[0] || arguments[0]->kind == Ast::KindSpreadElement) return false;
    out = PSingleArgResult{node, call->expression, Slice<Ast::Node*>{}, false, node, arguments[0]};
    auto factory = skip_parens(call->expression);
    if (!factory || factory->kind != Ast::KindCallExpression) return true;
    auto factory_call = factory->as_call_expression();
    auto factory_arguments = factory_call->arguments ? Slice<Ast::Node*>(factory_call->arguments->nodes)
                                                     : Slice<Ast::Node*>{};
    if (!len(factory_arguments)) return true;
    auto pipeable = c->get_resolved_signature(factory, nullptr, Checker::CheckModeNormal);
    auto pipeable_raw = pipeable ? pflow_raw_signature(pipeable) : nullptr;
    auto pipeable_declaration = pipeable_raw ? pipeable_raw->declaration() : nullptr;
    auto pipeable_symbol = pipeable_declaration ? c->get_symbol_of_declaration(pipeable_declaration) : nullptr;
    if (!pipeable_symbol) return true;
    auto callee_type = type_at_node(c, factory_call->expression);
    auto subject_type = type_at_node(c, out.subject);
    if (!callee_type || !subject_type) return true;
    PFlowWitness witness{};
    witness.subject_type = subject_type;
    for (auto argument : factory_arguments) witness.argument_types.push(type_at_node(c, argument));
    for (auto data_first : c->get_signatures_of_type(callee_type, Checker::SignatureKindCall)) {
        if (data_first == pipeable) continue;
        auto dfr = pflow_raw_signature(data_first);
        auto declaration = dfr ? dfr->declaration() : nullptr;
        auto symbol = declaration ? c->get_symbol_of_declaration(declaration) : nullptr;
        if (!symbol || !c->get_symbol_if_same_reference(pipeable_symbol, symbol)) continue;
        int np = len(data_first->parameters);
        int indices[2] = {0, np - 1};
        for (int k = 0; k < 2; ++k) {
            if (k == 1 && indices[1] == indices[0]) continue;
            if (pflow_matches_pipeable_signature(c, data_first, pipeable, indices[k], &witness)) {
                out.callee = factory_call->expression;
                out.args = Slice<Ast::Node*>{};
                for (auto a : factory_arguments) out.args.push(a);
                out.has_args = true;
                out.type_args_src = factory;
                return true;
            }
        }
    }
    return true;
}

// --- pipe calls, transformations, flow builder ---

struct PPipeCallResult {
    Ast::Node* node{};
    Ast::Node* subject{};
    Slice<Ast::Node*> args{};
    PFlowKind kind{};
};
static bool pflow_parse_pipe_call(Checker::Checker* c, Ast::Node* node, PPipeCallResult& out) {
    if (!node || node->kind != Ast::KindCallExpression) return false;
    auto call = node->as_call_expression();
    Slice<Ast::Node*> arguments = call->arguments ? Slice<Ast::Node*>(call->arguments->nodes) : Slice<Ast::Node*>{};
    auto expression = call->expression;
    if (!expression) return false;
    if (expression->kind == Ast::KindPropertyAccessExpression) {
        auto pa = expression->as_property_access_expression();
        if (!pa->name() || pa->name()->text() != sstr("pipe")) return false;
        if (is_effect_pipe_namespace_export(c, expression)) {
            if (!len(arguments)) return false;
            out = PPipeCallResult{node, arguments[0], arguments.from(1), PF_Pipe};
            return true;
        }
        Slice<Ast::Node*> args{};
        for (auto a : arguments) args.push(a);
        out = PPipeCallResult{node, pa->expression, args, PF_Pipeable};
        return true;
    }
    if (expression->kind == Ast::KindIdentifier) {
        if (!len(arguments)) return false;
        if (!is_effect_pipe_namespace_export(c, expression)) return false;
        out = PPipeCallResult{node, arguments[0], arguments.from(1), PF_Pipe};
        return true;
    }
    return false;
}
static Slice<PFlowStep> pflow_build_pipe_transformations(Checker::Checker* c, PPipeCallResult& result) {
    Slice<PFlowStep> steps{};
    for (int i = 0; i < len(result.args); ++i) {
        auto arg = result.args[i];
        PFlowStep t{};
        t.kind = result.kind;
        t.pipe_call = result.node;
        t.pipe_index = i;
        if (arg && arg->kind == Ast::KindCallExpression) {
            auto call = arg->as_call_expression();
            t.callee = call->expression;
            t.call = arg;
            if (call->arguments && len(call->arguments->nodes)) {
                t.args = call->arguments->nodes;
                t.has_args = true;
            }
        } else {
            t.callee = arg;
        }
        steps.push(t);
    }
    return steps;
}
static Ast::Node* pflow_transformation_call(PFlowStep& t) {
    if (!t.callee) return nullptr;
    auto parent = t.callee->parent;
    if (!parent || parent->kind != Ast::KindCallExpression) return nullptr;
    auto call = parent->as_call_expression();
    if (call->expression != t.callee) return nullptr;
    return parent;
}
static Ast::Node* pflow_applied_call_expression(Ast::Node* call) {
    while (call) {
        Ast::Node* callee = call;
        while (callee->parent && callee->parent->kind == Ast::KindParenthesizedExpression) callee = callee->parent;
        auto parent = callee->parent;
        if (!parent || parent->kind != Ast::KindCallExpression) break;
        if (parent->as_call_expression()->expression != callee) break;
        call = parent;
    }
    return call;
}
static Ast::Node* pflow_transformation_input_node(PFlow& flow, int index) {
    if (index < 0 || index >= len(flow.steps)) return nullptr;
    auto& t = flow.steps[index];
    auto call = pflow_transformation_call(t);
    if (t.kind == PF_Call) call = pflow_applied_call_expression(call);
    if (call && call->kind == Ast::KindCallExpression) {
        auto ce = call->as_call_expression();
        Slice<Ast::Node*> arguments = ce->arguments ? Slice<Ast::Node*>(ce->arguments->nodes) : Slice<Ast::Node*>{};
        if (t.kind == PF_Call) {
            if (len(arguments) == 1) return arguments[0];
        } else if (t.kind == PF_DataFirst || t.kind == PF_CallWithOptionals) {
            if (len(arguments) >= 1) return arguments[0];
        } else if (t.kind == PF_DataLast) {
            if (len(arguments) >= 1) return arguments[len(arguments) - 1];
        }
    }
    if (index == 0) return flow.subject;
    return nullptr;
}
static Checker::Type* pflow_step_out_type(Checker::Checker* c, PFlowStep& st) {
    if (st.out_resolved) return st.out_type;
    st.out_resolved = true;
    if (st.kind == PF_Pipe || st.kind == PF_Pipeable) {
        auto sig = c->get_resolved_signature(st.pipe_call, nullptr, Checker::CheckModeNormal);
        auto targs = pflow_type_arguments_for_resolved_signature(c, sig);
        st.out_type = (st.pipe_index + 1 < len(targs)) ? targs[st.pipe_index + 1] : nullptr;
    } else {
        auto sig = c->get_resolved_signature(st.call, nullptr, Checker::CheckModeNormal);
        st.out_type = sig ? c->get_return_type_of_signature(sig) : nullptr;
    }
    return st.out_type;
}
static Slice<PFlowStep> pflow_prepend_steps(Slice<PFlowStep> front, Slice<PFlowStep> rest) {
    Slice<PFlowStep> out{};
    for (auto& s : front) out.push(s);
    for (auto& s : rest) out.push(s);
    return out;
}
struct PFlowDraft {
    Ast::Node* node{};
    Slice<PFlowStep> steps{};
};
struct PFlowWork {
    Ast::Node* node{};
    PFlowDraft* parent{};
};
static void pflow_enqueue_children(Slice<PFlowWork>& queue, Ast::Node* node) {
    if (!node) return;
    node->for_each_child([&](Ast::Node* child) -> bool {
        queue.push(PFlowWork{child, nullptr});
        return false;
    });
}
static bool pflow_build_effect_fn_flow(Checker::Checker* c, Ast::Node* node, PFlow& out, Ast::Node*& body_out,
                                             Slice<Ast::Node*>& trailing_out) {
    if (!node || node->kind != Ast::KindCallExpression) return false;
    auto call = node->as_call_expression();
    auto args = call->arguments ? Slice<Ast::Node*>(call->arguments->nodes) : Slice<Ast::Node*>{};
    if (!len(args)) return false;
    Ast::Node* target = call->expression;
    if (target && target->kind == Ast::KindCallExpression) target = target->as_call_expression()->expression;
    if (!(is_effect_module_api(c, target, "Effect", "fn") ||
          is_effect_module_api(c, target, "Effect", "fnUntraced") ||
          is_effect_module_api(c, target, "Effect", "fnUntracedEager")))
        return false;
    Ast::Node* body = nullptr;
    Slice<Ast::Node*> pipe_args{};
    if (!split_effect_fn_args(args, body, pipe_args) || !len(pipe_args)) return false;
    int trailing_start = len(args) - len(pipe_args);
    Slice<PFlowStep> steps{};
    for (int i = 0; i < len(pipe_args); ++i) {
        auto arg = pipe_args[i];
        PFlowStep t{};
        t.kind = PF_EffectFn;
        t.pipe_call = node;
        t.pipe_index = i;
        if (arg && arg->kind == Ast::KindCallExpression) {
            auto ac = arg->as_call_expression();
            t.callee = ac->expression;
            t.call = arg;
            if (ac->arguments && len(ac->arguments->nodes)) {
                t.args = ac->arguments->nodes;
                t.has_args = true;
            }
        } else {
            t.callee = arg;
        }
        auto contextual = c->get_contextual_type_for_argument_at_index(node, trailing_start + i);
        if (contextual) {
            auto sigs = c->get_signatures_of_type(contextual, Checker::SignatureKindCall);
            if (len(sigs)) {
                t.out_type = c->get_return_type_of_signature(sigs[0]);
                t.out_resolved = true;
            }
        }
        steps.push(t);
    }
    Checker::Type* subject_type = nullptr;
    auto contextual0 = c->get_contextual_type_for_argument_at_index(node, trailing_start);
    if (contextual0) {
        auto sigs = c->get_signatures_of_type(contextual0, Checker::SignatureKindCall);
        if (len(sigs) && len(sigs[0]->parameters))
            subject_type = c->get_type_of_symbol(sigs[0]->parameters[0]);
    }
    out = PFlow{node, node, steps, subject_type};
    body_out = body;
    trailing_out = pipe_args;
    return true;
}
static Slice<PFlow> pflow_build_flows(Checker::Checker* c, Ast::SourceFile* sf) {
    u64 generation = g_shared_generation.load(std::memory_order_relaxed);
    if (sf && g_flows_valid && g_flows_generation == generation && g_flows_file == sf) return g_flows_for_file;
    Slice<PFlow> result{};
    Slice<PFlowDraft*> owned{};
    Slice<PFlowWork> queue{};
    pflow_enqueue_children(queue, sf->as_node());
    auto new_draft = [&](Ast::Node* node, Slice<PFlowStep> steps) -> PFlowDraft* {
        auto* d = new PFlowDraft{node, steps};
        owned.push(d);
        return d;
    };
    while (len(queue)) {
        PFlowWork item = queue[len(queue) - 1];
        queue.pop();
        Ast::Node* node = item.node;
        PFlowDraft* parent_flow = item.parent;
        if (!node) continue;
        auto unwrapped = skip_parens(node);
        if (unwrapped != node) {
            queue.push(PFlowWork{unwrapped, parent_flow});
            continue;
        }
        if (node->kind == Ast::KindCallExpression) {
            if (!parent_flow) {
                PFlow efn{};
                Ast::Node* efn_body = nullptr;
                Slice<Ast::Node*> efn_trailing{};
                if (pflow_build_effect_fn_flow(c, node, efn, efn_body, efn_trailing)) {
                    result.push(efn);
                    if (efn_body) pflow_enqueue_children(queue, efn_body);
                    for (auto arg : efn_trailing) pflow_enqueue_children(queue, arg);
                    continue;
                }
            }
            PPipeCallResult pipe{};
            if (pflow_parse_pipe_call(c, node, pipe)) {
                auto transformations = pflow_build_pipe_transformations(c, pipe);
                if (parent_flow) {
                    parent_flow->steps = pflow_prepend_steps(transformations, parent_flow->steps);
                    queue.push(PFlowWork{pipe.subject, parent_flow});
                } else {
                    auto* d = new_draft(node, transformations);
                    queue.push(PFlowWork{pipe.subject, d});
                }
                for (auto arg : pipe.args) pflow_enqueue_children(queue, arg);
                continue;
            }
            PDataFirstResult df{};
            if (pflow_parse_data_first_or_last_call(c, node, df)) {
                PFlowStep t{};
                t.kind = df.subject_index != 0 ? PF_DataLast : PF_DataFirst;
                t.callee = df.callee;
                t.call = node;
                t.args = df.args;
                t.has_args = true;
                Slice<PFlowStep> one{};
                one.push(t);
                if (parent_flow) {
                    parent_flow->steps = pflow_prepend_steps(one, parent_flow->steps);
                    queue.push(PFlowWork{df.subject, parent_flow});
                } else {
                    auto* d = new_draft(node, one);
                    queue.push(PFlowWork{df.subject, d});
                }
                pflow_enqueue_children(queue, df.callee);
                for (auto arg : df.args) queue.push(PFlowWork{arg, nullptr});
                continue;
            }
            PCallWithOptionalsResult cwo{};
            if (pflow_parse_call_with_optionals(c, node, cwo)) {
                PFlowStep t{};
                t.kind = PF_CallWithOptionals;
                t.callee = node->as_call_expression()->expression;
                t.call = node;
                t.args = cwo.args;
                t.has_args = true;
                Slice<PFlowStep> one{};
                one.push(t);
                if (parent_flow) {
                    parent_flow->steps = pflow_prepend_steps(one, parent_flow->steps);
                    queue.push(PFlowWork{cwo.subject, parent_flow});
                } else {
                    auto* d = new_draft(node, one);
                    queue.push(PFlowWork{cwo.subject, d});
                }
                pflow_enqueue_children(queue, t.callee);
                for (auto arg : cwo.args) queue.push(PFlowWork{arg, nullptr});
                continue;
            }
            PSingleArgResult sr{};
            if (pflow_parse_single_arg_call(c, node, sr)) {
                PFlowStep t{};
                t.kind = PF_Call;
                t.callee = sr.callee;
                t.call = node;
                t.args = sr.args;
                t.has_args = sr.has_args;
                Slice<PFlowStep> one{};
                one.push(t);
                if (parent_flow) {
                    parent_flow->steps = pflow_prepend_steps(one, parent_flow->steps);
                    queue.push(PFlowWork{sr.subject, parent_flow});
                } else {
                    auto* d = new_draft(node, one);
                    queue.push(PFlowWork{sr.subject, d});
                }
                if (sr.has_args) {
                    queue.push(PFlowWork{sr.callee, nullptr});
                    for (auto arg : sr.args) queue.push(PFlowWork{arg, nullptr});
                } else {
                    pflow_enqueue_children(queue, sr.callee);
                }
                continue;
            }
        }
        if (parent_flow) result.push(PFlow{parent_flow->node, node, parent_flow->steps});
        pflow_enqueue_children(queue, node);
    }
    Slices::sort_func(result, [](const PFlow& a, const PFlow& b) { return a.node->pos() < b.node->pos(); });
    for (auto d : owned) delete d.get();
    if (sf) {
        g_flows_for_file = result;
        g_flows_valid = true;
        g_flows_file = sf;
        g_flows_generation = generation;
    }
    return result;
}

static bool all_of_map_effectful(Checker::Checker* c, Ast::Node* map_node, Ast::Node* options) {
    map_node = skip_parens(map_node);
    if (!map_node || map_node->kind != Ast::KindCallExpression) return false;
    auto map_call = map_node->as_call_expression();
    if (!map_call->expression || map_call->expression->kind != Ast::KindPropertyAccessExpression) return false;
    if (!map_call->arguments || len(map_call->arguments->nodes) != 1) return false;
    if (map_call->arguments->nodes[0]->kind == Ast::KindSpreadElement) return false;
    auto map_access = map_call->expression->as_property_access_expression();
    if (!map_access->name() || map_access->name()->text() != "map") return false;
    auto receiver_type = type_at_node(c, map_access->expression);
    if (!receiver_type || !c->get_element_type_of_array_type(receiver_type)) return false;
    auto map_result_type = type_at_node(c, map_node);
    if (!map_result_type) return false;
    auto number_index_type = c->get_index_type_of_type(map_result_type, c->number_type);
    if (!number_index_type) return false;
    EffectParts parts{};
    if (!effect_type(c, number_index_type, parts)) return false;
    if (options) {
        auto options_type = type_at_node(c, options);
        if (options_type && c->get_property_of_type(options_type, sstr("mode"))) return false;
    }
    return true;
}
static void rule_allOfMapToForEach(RuleContext& ctx) {
    for (auto node : collect_nodes(ctx.sf)) {
        if (node->kind != Ast::KindCallExpression) continue;
        auto call = node->as_call_expression();
        if (!is_effect_module_api(ctx.c, call->expression, "Effect", "all")) continue;
        if (!call->arguments) continue;
        auto args = call->arguments->nodes;
        if (len(args) == 0 || len(args) > 2) continue;
        bool spread = false;
        for (auto arg : args)
            if (arg && arg->kind == Ast::KindSpreadElement) spread = true;
        if (spread) continue;
        Ast::Node* options = len(args) == 2 ? args[1] : nullptr;
        if (!all_of_map_effectful(ctx.c, args[0], options)) continue;
        add_hit(ctx, call->expression,
                "`Effect.forEach` expresses this effectful array mapping more directly than `Effect.all` over "
                "`Array#map`. effect(allOfMapToForEach)",
                377113);
    }
    auto flows = pflow_build_flows(ctx.c, ctx.sf);
    for (auto& flow : flows) {
        for (int i = 0; i + 1 < len(flow.steps); ++i) {
            auto& next = flow.steps[i + 1];
            if (next.kind != PF_Pipe && next.kind != PF_Pipeable) continue;
            if (len(next.args) != 0) continue;
            if (!is_effect_module_api(ctx.c, next.callee, "Effect", "all")) continue;
            auto& first = flow.steps[i];
            if (!first.call) continue;
            if (!all_of_map_effectful(ctx.c, first.call, nullptr)) continue;
            add_hit(ctx, next.callee,
                    "`Effect.forEach` expresses this effectful array mapping more directly than `Effect.all` over "
                    "`Array#map`. effect(allOfMapToForEach)",
                    377113);
        }
    }
}

static void rule_multipleEffectProvide(RuleContext& ctx) {
    bool is_v4 = is_effect_v4(ctx.c);
    auto flows = pflow_build_flows(ctx.c, ctx.sf);
    for (auto& flow : flows) {
        Slice<Ast::Node*> chunk{};
        auto finalize = [&]() {
            if (len(chunk) >= 2) {
                add_hit(ctx, chunk[0],
                        "This expression chains multiple `Effect.provide` calls. Providing Layers in multiple "
                        "calls in a chain can break service lifecycle behavior compared with a single combined "
                        "provide with merged layers. effect(multipleEffectProvide)",
                        377033);
            }
            chunk = {};
        };
        for (auto& step : flow.steps) {
            if (len(step.args) == 0) {
                finalize();
                continue;
            }
            if (!is_effect_module_api(ctx.c, step.callee, "Effect", "provide")) {
                finalize();
                continue;
            }
            bool local = false;
            if (is_v4 && len(step.args) > 1) {
                auto options = step.args[1];
                if (options && options->kind == Ast::KindObjectLiteralExpression) {
                    auto obj = options->as_object_literal_expression();
                    if (obj->properties)
                        for (auto prop : obj->properties->nodes) {
                            if (!prop || prop->kind != Ast::KindPropertyAssignment) continue;
                            auto pa = prop->as_property_assignment();
                            auto name = pa->name();
                            if (name && name->kind == Ast::KindIdentifier && name->text() == "local" &&
                                pa->initializer && pa->initializer->kind == Ast::KindTrueKeyword) {
                                local = true;
                                break;
                            }
                        }
                }
            }
            if (local) {
                finalize();
                continue;
            }
            auto arg = step.args[0];
            LayerParts layer{};
            if (!arg || !layer_type(ctx.c, type_at_node(ctx.c, arg), layer)) {
                finalize();
                continue;
            }
            if (!step.call) {
                finalize();
                continue;
            }
            chunk.push(step.call);
        }
        finalize();
    }
}

struct RedundantGenCandidate {
    Ast::Node* yield_node{};
    Ast::Node* callee{};
    Ast::Node* mapper{};
    Str mapper_text{};
};
struct RedundantGenGroup {
    Ast::Node* fn{};
    Ast::Node* call{};
    Slice<RedundantGenCandidate> candidates{};
};
static Ast::Node* closest_function_like(Ast::Node* node) {
    for (auto cur = node; cur; cur = cur->parent)
        if (Ast::is_function_like(cur)) return cur;
    return nullptr;
}
static void collect_generator_yield_stars(Ast::Node* node, Ast::Node* fn, Slice<Ast::Node*>& out) {
    if (!node) return;
    if (node != fn && Ast::is_function_like(node)) return;
    if (node->kind == Ast::KindYieldExpression) {
        auto y = node->as_yield_expression();
        if (y->asterisk_token && y->expression) out.push(node);
    }
    node->for_each_child([&](Ast::Node* child) -> bool {
        collect_generator_yield_stars(child, fn, out);
        return false;
    });
}
static bool hoist_sensitive_value_reference(Ast::Node* node) {
    if (!node || node->kind != Ast::KindIdentifier || Ast::is_declaration_name_or_import_property_name(node))
        return false;
    auto parent = node->parent;
    if (!parent) return true;
    switch (parent->kind) {
        case Ast::KindPropertyAccessExpression:
            return parent->as_property_access_expression()->name() != node;
        case Ast::KindQualifiedName:
            return parent->as_qualified_name()->right != node;
        case Ast::KindPropertyAssignment: {
            auto pa = parent->as_property_assignment();
            if (pa->name() == node && pa->initializer != node) return false;
            break;
        }
        default: break;
    }
    return true;
}
static bool all_symbol_declarations_inside(Ast::Symbol* sym, Ast::Node* node) {
    if (!sym || !node || len(sym->declarations()) == 0) return false;
    for (auto d : sym->declarations())
        if (!within_node(d, node)) return false;
    return true;
}
static bool all_symbol_declarations_outside(Ast::Symbol* sym, Ast::Node* node) {
    if (!sym || !node) return false;
    for (auto d : sym->declarations())
        if (within_node(d, node)) return false;
    return true;
}
static bool redundant_mapper_can_be_hoisted(Checker::Checker* c, Ast::Node* fn, Ast::Node* call,
                                            Ast::Node* mapper) {
    if (!fn || !call || !mapper) return false;
    bool can = true;
    walk(mapper, [&](Ast::Node* n) {
        if (!can || n->kind != Ast::KindIdentifier || !hoist_sensitive_value_reference(n)) return;
        Ast::Symbol* sym = nullptr;
        if (n->parent && n->parent->kind == Ast::KindShorthandPropertyAssignment &&
            n->parent->as_shorthand_property_assignment()->name() == n)
            sym = shorthand_value_symbol(c, n->parent);
        else
            sym = c->get_symbol_at_location(n);
        if (!sym) return;
        if (all_symbol_declarations_inside(sym, mapper)) return;
        if (!all_symbol_declarations_outside(sym, fn) || !c->is_past_last_assignment(sym, call)) {
            can = false;
            return;
        }
    });
    return can;
}
static void rule_redundantGeneratorOp(RuleContext& ctx, bool or_die) {
    auto flows = pflow_build_flows(ctx.c, ctx.sf);
    Slice<RedundantGenGroup> groups{};
    auto group_for = [&](Ast::Node* fn, Ast::Node* call) -> RedundantGenGroup* {
        for (auto& group : groups)
            if (group.fn == fn) return &group;
        RedundantGenGroup group{};
        group.fn = fn;
        group.call = call;
        groups.push(group);
        return &groups[len(groups) - 1];
    };
    for (auto& flow : flows) {
        if (len(flow.steps) == 0) continue;
        auto& last = flow.steps[len(flow.steps) - 1];
        if (!last.callee || !flow.node) continue;
        Ast::Node* yield_node = nullptr;
        for (auto cur = flow.node->parent; cur; cur = cur->parent)
            if (cur->kind == Ast::KindYieldExpression) {
                yield_node = cur;
                break;
            }
        if (!yield_node) continue;
        auto y = yield_node->as_yield_expression();
        if (!y->asterisk_token || !y->expression || skip_parens(y->expression) != flow.node) continue;
        if (!can_yield_effect_context(ctx.c, yield_node)) continue;
        RedundantGenCandidate candidate{};
        candidate.yield_node = yield_node;
        candidate.callee = last.callee;
        if (or_die) {
            if (!is_effect_module_api(ctx.c, last.callee, "Effect", "orDie")) continue;
        } else {
            if (len(last.args) == 0 ||
                !is_effect_module_api(ctx.c, last.callee, "Effect", "mapError"))
                continue;
            auto mapper = Ast::skip_outer_expressions(last.args[0], Ast::OEKAll);
            if (!mapper) continue;
            auto text = ctx.sf->text().sub(error_start(ctx.sf, mapper), error_end(ctx.sf, mapper));
            if (!text.n) continue;
            candidate.mapper = mapper;
            candidate.mapper_text = text;
        }
        auto fn = closest_function_like(yield_node);
        if (!fn || !function_arg_of_effect_api(ctx.c, fn, nullptr)) continue;
        Ast::Node* generator_call = nullptr;
        for (auto cur = fn; cur; cur = cur->parent)
            if (cur->kind == Ast::KindCallExpression) {
                generator_call = cur;
                break;
            }
        if (!generator_call) continue;
        auto* group = group_for(fn, generator_call);
        bool replaced = false;
        for (auto& existing : group->candidates)
            if (existing.yield_node == yield_node) {
                existing = candidate;
                replaced = true;
                break;
            }
        if (!replaced) group->candidates.push(candidate);
    }
    for (auto& group : groups) {
        if (len(group.candidates) < 2) continue;
        Slice<Ast::Node*> yields{};
        if (auto body = group.fn->body()) collect_generator_yield_stars(body, group.fn, yields);
        bool valid = true;
        Str first_text{};
        int matched = 0;
        for (auto ynode : yields) {
            RedundantGenCandidate* candidate = nullptr;
            for (auto& c : group.candidates)
                if (c.yield_node == ynode) {
                    candidate = &c;
                    break;
                }
            if (!candidate) {
                valid = false;
                break;
            }
            if (!or_die) {
                if (!first_text.n) first_text = candidate->mapper_text;
                else if (first_text != candidate->mapper_text) {
                    valid = false;
                    break;
                }
                if (!redundant_mapper_can_be_hoisted(ctx.c, group.fn, group.call, candidate->mapper)) {
                    valid = false;
                    break;
                }
            }
            matched++;
        }
        if (!valid || matched < 2 || matched != len(group.candidates)) continue;
        int start = error_start(ctx.sf, group.fn), end = error_end(ctx.sf, group.fn);
        if (group.fn->kind == Ast::KindFunctionExpression) {
            auto star = group.fn->as_function_expression()->asterisk_token;
            if (star) end = error_end(ctx.sf, star);
        }
        Str msg;
        if (or_die)
            msg = sstr("This generator applies `Effect.orDie` to every yielded effect. Hoist it once to the generator "
                       "result: `Effect.gen(...).pipe(Effect.orDie)`, or `Effect.fn(function*(){ ... }, "
                       "Effect.orDie)`. effect(redundantOrDie)");
        else
            msg = sstr("This generator applies the same inline `Effect.mapError(...)` to every yielded effect. Keep "
                       "that `Effect.mapError(...)` inline and hoist it once to the generator result: "
                       "`Effect.gen(...).pipe(Effect.mapError(...))`, or `Effect.fn(function*(){ ... }, "
                       "Effect.mapError(...))`. effect(redundantMapError)");
        ctx.add(start, end, msg, or_die ? 377096 : 377088);
    }
}
static void rule_redundantMapError(RuleContext& ctx) { rule_redundantGeneratorOp(ctx, false); }
static void rule_redundantOrDie(RuleContext& ctx) { rule_redundantGeneratorOp(ctx, true); }

struct CatchChainCandidate {
    PFlowStep* step{};
    Checker::Type* error_type{};
};
static void rule_catchChainToFirstSuccessOf(RuleContext& ctx) {
    auto flows = pflow_build_flows(ctx.c, ctx.sf);
    for (auto& flow : flows) {
        Slice<CatchChainCandidate> chain{};
        Checker::Type* initial_error = nullptr;
        Checker::Type* output_error = nullptr;
        auto flush = [&]() {
            bool report = false;
            if (initial_error && output_error && len(chain) >= 2) {
                bool any_bad = (initial_error->flags() & Checker::TypeFlagsAny) ||
                               (output_error->flags() & Checker::TypeFlagsAny);
                report = !any_bad;
                if (report) {
                    auto final_error = chain[len(chain) - 1].error_type;
                    if (!final_error || (final_error->flags() & Checker::TypeFlagsAny) ||
                        !ctx.c->is_type_assignable_to(final_error, output_error) ||
                        !ctx.c->is_type_assignable_to(output_error, final_error) ||
                        !ctx.c->is_type_assignable_to(initial_error, output_error))
                        report = false;
                }
                if (report) {
                    for (int i = 0; i + 1 < len(chain); ++i) {
                        auto error = chain[i].error_type;
                        if (!error || (error->flags() & Checker::TypeFlagsAny) ||
                            !ctx.c->is_type_assignable_to(error, output_error)) {
                            report = false;
                            break;
                        }
                    }
                }
            }
            if (report) {
                auto outermost = chain[len(chain) - 1].step;
                add_hit(ctx, outermost->callee,
                        "Chained Effect.catch fallbacks that ignore the error can be written with "
                        "Effect.firstSuccessOf. Wrap each lazy fallback with Effect.suspend to preserve when it is "
                        "constructed. effect(catchChainToFirstSuccessOf)",
                        377107);
            }
            chain = {};
            initial_error = nullptr;
            output_error = nullptr;
        };
        for (int i = 0; i < len(flow.steps); ++i) {
            auto& step = flow.steps[i];
            bool candidate = false;
            Checker::Type* fallback_error = nullptr;
            if (len(step.args) == 1 && is_effect_module_api(ctx.c, step.callee, "Effect", "catch")) {
                LazyFn lazy{};
                if (parse_lazy_fn(step.args[0], LZ_THUNK, lazy)) {
                    auto handler_type = type_at_node(ctx.c, step.args[0]);
                    if (handler_type) {
                        auto sigs = ctx.c->get_signatures_of_type(handler_type, Checker::SignatureKindCall);
                        if (len(sigs) == 1) {
                            auto return_type = ctx.c->get_return_type_of_signature(sigs[0]);
                            EffectParts fallback{};
                            if (return_type && strict_effect_type(ctx.c, return_type, fallback)) {
                                candidate = true;
                                fallback_error = fallback.e;
                            }
                        }
                    }
                }
            }
            if (!candidate) {
                flush();
                continue;
            }
            if (len(chain) == 0) {
                Checker::Type* input_type = nullptr;
                if (i > 0)
                    input_type = pflow_step_out_type(ctx.c, flow.steps[i - 1]);
                else
                    input_type = flow.subject_type ? flow.subject_type : type_at_node(ctx.c, flow.subject);
                EffectParts input_effect{};
                if (!input_type || !strict_effect_type(ctx.c, input_type, input_effect)) {
                    flush();
                    continue;
                }
                initial_error = input_effect.e;
            }
            EffectParts output_effect{};
            if (!strict_effect_type(ctx.c, pflow_step_out_type(ctx.c, step), output_effect)) {
                flush();
                continue;
            }
            chain.push(CatchChainCandidate{&step, fallback_error});
            output_error = output_effect.e;
        }
        flush();
    }
}

static void rule_catchToIgnore(RuleContext& ctx) {
    if (!is_effect_v4(ctx.c)) return;
    auto flows = pflow_build_flows(ctx.c, ctx.sf);
    for (auto& flow : flows) {
        for (auto& st : flow.steps) {
            if (len(st.args) < 1) continue;
            const char* catch_method = nullptr;
            const char* ignore_method = nullptr;
            if (is_effect_module_api(ctx.c, st.callee, "Effect", "catch")) {
                catch_method = "catch";
                ignore_method = "ignore";
            } else if (is_effect_module_api(ctx.c, st.callee, "Effect", "catchCause")) {
                catch_method = "catchCause";
                ignore_method = "ignoreCause";
            } else {
                continue;
            }
            LazyFn lazy{};
            if (!parse_lazy_fn(st.args[0], LZ_NONE, lazy)) continue;
            if (!is_effect_void_reference(ctx.c, lazy.expr)) continue;
            EffectParts parts{};
            if (!strict_effect_type(ctx.c, pflow_step_out_type(ctx.c, st), parts)) continue;
            if (!type_is_void_like(parts.a)) continue;
            Str msg = Str("`Effect.") + sstr(ignore_method) +
                      "` expresses ignored failure more directly than `Effect." + sstr(catch_method) +
                      "` returning `Effect.void`. effect(catchToIgnore)";
            add_hit(ctx, st.callee, msg, 377099);
        }
    }
}

static Checker::Type* pflow_transformation_input_type(Checker::Checker* c, PFlow& flow, int index) {
    if (index < 0 || index >= len(flow.steps)) return nullptr;
    if (index == 0) return flow.subject_type ? flow.subject_type : type_at_node(c, flow.subject);
    return pflow_step_out_type(c, flow.steps[index - 1]);
}
static bool pflow_joined_strict_effect_channels(Checker::Checker* c, Checker::Type* t, EffectParts& out) {
    if (!t) return false;
    if (!(t->flags() & Checker::TypeFlagsUnion)) return strict_effect_type(c, t, out);
    Slice<Checker::Type*> a{};
    Slice<Checker::Type*> e{};
    Slice<Checker::Type*> r{};
    for (auto m : t->types()) {
        EffectParts p{};
        if (!strict_effect_type(c, m, p)) return false;
        a.push(p.a);
        e.push(p.e);
        r.push(p.r);
    }
    out = EffectParts{c->get_union_type(a), c->get_union_type(e), c->get_union_type(r)};
    return true;
}
static bool pflow_references_symbol_other_than(Checker::Checker* c, Ast::Node* root, Ast::Symbol* sym,
                                               Ast::Node* skip) {
    if (!root || !sym) return false;
    bool found = false;
    walk(root, [&](Ast::Node* n) {
        if (found) return;
        if (n->kind == Ast::KindShorthandPropertyAssignment) {
            auto value_sym = shorthand_value_symbol(c, n);
            if (value_sym && same_symbol(c, value_sym, sym) && n != skip) found = true;
            return;
        }
        if (n->kind == Ast::KindIdentifier) {
            if (n->parent && n->parent->kind == Ast::KindShorthandPropertyAssignment && n->parent->name() == n)
                return;
            auto s = c->get_symbol_at_location(n);
            if (s && same_symbol(c, s, sym) && n != skip) found = true;
        }
    });
    return found;
}
static bool flat_map_provide_service_service_at(Checker::Checker* c, Ast::Node* key, ServiceParts& out) {
    auto t = type_at_node(c, key);
    if (!t) return false;
    if (service_type(c, t, out)) return true;
    return context_tag(c, t, out);
}
static bool pflow_step_has_type_arguments(PFlowStep& st);
static bool flat_map_provide_service_step_matches_result(Checker::Checker* c, PFlowStep& step,
                                                         PFlowStep& provide, EffectParts& acquired) {
    if (pflow_step_has_type_arguments(provide)) return false;
    EffectParts step_ch{};
    EffectParts provide_ch{};
    if (!pflow_joined_strict_effect_channels(c, pflow_step_out_type(c, step), step_ch)) return false;
    if (!pflow_joined_strict_effect_channels(c, pflow_step_out_type(c, provide), provide_ch)) return false;
    if (!c->is_type_identical_to(step_ch.a, provide_ch.a)) return false;
    Slice<Checker::Type*> errors{};
    errors.push(acquired.e);
    errors.push(provide_ch.e);
    if (!c->is_type_identical_to(step_ch.e, c->get_union_type(errors))) return false;
    Slice<Checker::Type*> requirements{};
    requirements.push(acquired.r);
    requirements.push(provide_ch.r);
    return c->is_type_identical_to(step_ch.r, c->get_union_type(requirements));
}
static void rule_flatMapProvideServiceToProvideServiceEffect(RuleContext& ctx) {
    auto flows = pflow_build_flows(ctx.c, ctx.sf);
    for (auto& flow : flows) {
        int n = len(flow.steps);
        for (int i = 0; i < n; ++i) {
            auto& st = flow.steps[i];
            if (st.callee && (st.callee->flags & Ast::NodeFlagsOptionalChain)) continue;
            bool flat = is_effect_module_api(ctx.c, st.callee, "Effect", "flatMap");
            bool and_then = !flat && is_effect_module_api(ctx.c, st.callee, "Effect", "andThen");
            if (!flat && !and_then) continue;
            if (len(st.args) != 1) continue;
            LazyFn cb{};
            if (!parse_lazy_fn(st.args[0], LZ_ATMOST1 | LZ_ATLEAST1, cb)) continue;
            auto p = cb.params[0];
            if (!plain_parameter(p, nullptr, nullptr)) continue;
            auto pd = p->as_parameter_declaration();
            auto p_sym = ctx.c->get_symbol_at_location(pd->name());
            if (!p_sym) continue;
            auto returned = skip_parens(cb.expr);
            if (!returned) continue;
            PFlow* inner = nullptr;
            for (auto& f : flows)
                if (f.node == returned) {
                    inner = &f;
                    break;
                }
            if (!inner || len(inner->steps) == 0) continue;
            int last = len(inner->steps) - 1;
            auto& provide = inner->steps[last];
            if (provide.callee && (provide.callee->flags & Ast::NodeFlagsOptionalChain)) continue;
            if (len(provide.args) != 2) continue;
            if (!is_effect_module_api(ctx.c, provide.callee, "Effect", "provideService")) continue;
            auto implementation = skip_parens(provide.args[1]);
            if (!implementation || implementation->kind != Ast::KindIdentifier) continue;
            if (!same_symbol(ctx.c, p_sym, ctx.c->get_symbol_at_location(implementation))) continue;
            if (pflow_references_symbol_other_than(ctx.c, returned, p_sym, implementation)) continue;
            if (function_uses_own_bindings(ctx.c, cb.node, returned)) continue;
            EffectParts acquired{};
            if (!pflow_joined_strict_effect_channels(
                    ctx.c, pflow_transformation_input_type(ctx.c, flow, i), acquired))
                continue;
            EffectParts provided_input{};
            if (!pflow_joined_strict_effect_channels(
                    ctx.c, pflow_transformation_input_type(ctx.c, *inner, last), provided_input))
                continue;
            (void)provided_input;
            ServiceParts svc{};
            if (!flat_map_provide_service_service_at(ctx.c, provide.args[0], svc)) continue;
            if (!ctx.c->is_type_assignable_to(acquired.a, svc.shape)) continue;
            if (!flat_map_provide_service_step_matches_result(ctx.c, st, provide, acquired)) continue;
            Str msg = Str("`Effect.provideServiceEffect` provides this service from the acquiring effect directly "
                          "instead of `Effect.") +
                      (flat ? Str("flatMap") : Str("andThen")) +
                      "` forwarding its parameter to `Effect.provideService`. "
                      "effect(flatMapProvideServiceToProvideServiceEffect)";
            add_hit(ctx, st.callee, msg, 377194);
        }
    }
}

static bool map_zip_plain_parameter(Ast::Node* param) {
    if (!param || param->kind != Ast::KindParameter) return false;
    auto pd = param->as_parameter_declaration();
    if (pd->dot_dot_dot_token || pd->initializer || !pd->name()) return false;
    Ast::Kind k = pd->name()->kind;
    return k == Ast::KindIdentifier || k == Ast::KindObjectBindingPattern || k == Ast::KindArrayBindingPattern;
}
static void rule_flatMapMapToZipWith(RuleContext& ctx) {
    auto flows = pflow_build_flows(ctx.c, ctx.sf);
    for (auto& flow : flows) {
        for (int i = 0; i < len(flow.steps); ++i) {
            auto& step = flow.steps[i];
            if (step.callee && (step.callee->flags & Ast::NodeFlagsOptionalChain)) continue;
            if (len(step.args) != 1 || !is_effect_module_api(ctx.c, step.callee, "Effect", "flatMap")) continue;
            LazyFn flat_cb{};
            if (!parse_lazy_fn(step.args[0], LZ_ALLOW_TP | LZ_ATMOST1 | LZ_ATLEAST1, flat_cb)) continue;
            if (!map_zip_plain_parameter(flat_cb.params[0])) continue;
            auto pd = flat_cb.params[0]->as_parameter_declaration();
            auto pname = pd->name();
            Slice<Ast::Symbol*> outer_symbols{};
            collect_binding_symbols(ctx.c, pname, outer_symbols);
            if (len(outer_symbols) == 0) continue;
            auto returned = skip_parens(flat_cb.expr);
            if (!returned) continue;
            PFlow* inner = nullptr;
            for (auto& f : flows)
                if (f.node == returned) {
                    inner = &f;
                    break;
                }
            if (!inner || len(inner->steps) == 0) continue;
            int last = len(inner->steps) - 1;
            auto& map_step = inner->steps[last];
            if (map_step.callee && (map_step.callee->flags & Ast::NodeFlagsOptionalChain)) continue;
            if (len(map_step.args) != 1 || !is_effect_module_api(ctx.c, map_step.callee, "Effect", "map")) continue;
            LazyFn map_cb{};
            if (!parse_lazy_fn(map_step.args[0], LZ_ALLOW_TP | LZ_ATMOST1, map_cb)) continue;
            if (len(map_cb.params) == 1 && !map_zip_plain_parameter(map_cb.params[0])) continue;
            auto map_result = skip_parens(map_cb.expr);
            if (!map_result) continue;
            bool used = false, bad_use = false;
            walk(returned, [&](Ast::Node* n) {
                if (bad_use) return;
                Ast::Symbol* sym = nullptr;
                Ast::Node* ref = n;
                if (n->kind == Ast::KindShorthandPropertyAssignment) {
                    sym = shorthand_value_symbol(ctx.c, n);
                    ref = n;
                } else if (n->kind == Ast::KindIdentifier) {
                    if (Ast::is_declaration_name_or_import_property_name(n)) return;
                    if (n->parent && n->parent->kind == Ast::KindShorthandPropertyAssignment &&
                        n->parent->as_shorthand_property_assignment()->name() == n)
                        return;
                    sym = ctx.c->get_symbol_at_location(n);
                } else {
                    return;
                }
                if (!sym || !is_outer_symbol(outer_symbols, sym)) return;
                if (ref->pos() < map_cb.node->pos() || ref->end() > map_cb.node->end()) {
                    bad_use = true;
                    return;
                }
                used = true;
            });
            if (!used || bad_use) continue;
            if (function_uses_own_bindings(ctx.c, flat_cb.node, returned)) continue;
            if (map_result->kind == Ast::KindIdentifier && pname->kind == Ast::KindIdentifier &&
                same_symbol(ctx.c, ctx.c->get_symbol_at_location(map_result),
                            ctx.c->get_symbol_at_location(pname)))
                continue;
            if (len(inner->steps) != 1) continue;
            if (!is_stable_expression_at(ctx.c, inner->subject, step.callee) &&
                !is_declaration_file_module_constant(ctx.c, inner->subject))
                continue;
            EffectParts outer_parts{}, inner_parts{};
            auto outer_input = pflow_transformation_input_type(ctx.c, flow, i);
            if (!outer_input || !strict_effect_type(ctx.c, outer_input, outer_parts)) continue;
            auto inner_input = pflow_transformation_input_type(ctx.c, *inner, last);
            if (!inner_input || !strict_effect_type(ctx.c, inner_input, inner_parts)) continue;
            add_hit(ctx, step.callee,
                    "`Effect.zipWith` combines these two independent effects directly instead of `Effect.flatMap` "
                    "nesting an `Effect.map` over an effect that does not use the outer result. "
                    "effect(flatMapMapToZipWith)",
                    377218);
        }
    }
}

static bool timeout_step_has_explicit_type_args(PFlowStep& st) {
    if (st.call && st.call->kind == Ast::KindCallExpression) {
        auto call = st.call->as_call_expression();
        if (call->type_arguments && len(call->type_arguments->nodes) > 0) return true;
    }
    if (st.kind == PF_Call && st.callee && st.callee->parent &&
        st.callee->parent->kind == Ast::KindCallExpression) {
        auto call = st.callee->parent->as_call_expression();
        if (call->expression == st.callee && call->type_arguments && len(call->type_arguments->nodes) > 0)
            return true;
    }
    return false;
}
static void rule_timeoutCatchTagToTimeoutOrElse(RuleContext& ctx) {
    if (!is_effect_v4(ctx.c)) return;
    auto flows = pflow_build_flows(ctx.c, ctx.sf);
    for (auto& flow : flows) {
        int n = len(flow.steps);
        for (int i = 0; i + 1 < n; ++i) {
            auto& timeout = flow.steps[i];
            if (len(timeout.args) != 1 || !is_effect_api2(ctx.c, timeout.callee, "timeout")) continue;
            int end = i + 1;
            bool option = false;
            auto& next = flow.steps[end];
            if ((len(next.args) == 0 && is_effect_api2(ctx.c, next.callee, "asSome")) ||
                (len(next.args) == 1 && is_effect_api2(ctx.c, next.callee, "map") &&
                 is_option_api(ctx.c, next.args[0], "some"))) {
                option = true;
                end++;
            }
            if (end >= n) continue;
            auto& catch_step = flow.steps[end];
            if (len(catch_step.args) != 2 || !is_effect_api2(ctx.c, catch_step.callee, "catchTag")) continue;
            auto tag = skip_parens(catch_step.args[0]);
            if (!tag || tag->kind != Ast::KindStringLiteral || tag->text() != "TimeoutError") continue;
            bool has_type_args = false;
            for (int j = i + 1; j <= end; ++j)
                if (timeout_step_has_explicit_type_args(flow.steps[j])) has_type_args = true;
            if (has_type_args) continue;
            auto handler = skip_parens(catch_step.args[1]);
            if (!catch_handler_ignores_error(ctx.c, handler)) continue;
            if (option && !catch_handler_returns_succeed_none(ctx.c, handler)) continue;
            Checker::Type* input_type = nullptr;
            if (i == 0)
                input_type = flow.subject_type ? flow.subject_type : type_at_node(ctx.c, flow.subject);
            else
                input_type = pflow_step_out_type(ctx.c, flow.steps[i - 1]);
            if (!input_type) continue;
            EffectParts inp{};
            if (!strict_effect_type(ctx.c, input_type, inp)) continue;
            if (!timeout_error_excluded(ctx.c, inp.e)) continue;
            add_hit(ctx, catch_step.callee,
                    option ? sstr("Use `Effect.timeoutOption` to handle this timeout directly. "
                                  "effect(timeoutCatchTagToTimeoutOrElse)")
                           : sstr("Use `Effect.timeoutOrElse` to handle this timeout directly. "
                                  "effect(timeoutCatchTagToTimeoutOrElse)"),
                    377127);
        }
    }
}

static bool pflow_step_has_type_arguments(PFlowStep& st) {
    if (st.call && st.call->kind == Ast::KindCallExpression) {
        auto call = st.call->as_call_expression();
        if (call->type_arguments && len(call->type_arguments->nodes) > 0) return true;
    }
    if (st.callee && st.callee->parent && st.callee->parent->kind == Ast::KindCallExpression) {
        auto call = st.callee->parent->as_call_expression();
        if (call->expression == st.callee && call->type_arguments && len(call->type_arguments->nodes) > 0) return true;
    }
    return false;
}
static bool pflow_unwrap_identity_forwarder(RuleContext& ctx, Slice<PFlow>& flows, Ast::Node* node,
                                            Ast::Node*& mapper_out, bool& has_type_args_out,
                                            Ast::Node*& parameter_out) {
    node = skip_parens(node);
    mapper_out = node;
    has_type_args_out = false;
    parameter_out = nullptr;
    if (!node) return false;
    LazyFn lazy{};
    if (!parse_lazy_fn(node, LZ_ATMOST1 | LZ_ATLEAST1, lazy)) return true;
    if (len(lazy.params) != 1) return true;
    auto parameter = lazy.params[0];
    if (!parameter || parameter->kind != Ast::KindParameter) return true;
    auto pd = parameter->as_parameter_declaration();
    if (!pd || !pd->name() || pd->name()->kind != Ast::KindIdentifier || pd->dot_dot_dot_token || pd->initializer)
        return true;
    auto parameter_symbol = ctx.c->get_symbol_at_location(pd->name());
    if (!parameter_symbol) return true;
    auto expr = skip_parens(lazy.expr);
    if (!expr) return true;
    PFlow* flow = nullptr;
    for (auto& f : flows)
        if (f.node == expr) {
            flow = &f;
            break;
        }
    if (!flow || len(flow->steps) != 1) return true;
    auto subject = skip_parens(flow->subject);
    if (!subject || subject->kind != Ast::KindIdentifier) return true;
    auto subject_symbol = ctx.c->get_symbol_at_location(subject);
    if (!subject_symbol || !same_symbol(ctx.c, subject_symbol, parameter_symbol)) return true;
    auto& step = flow->steps[0];
    if (len(step.args) != 0) return true;
    mapper_out = skip_parens(step.callee);
    has_type_args_out = pflow_step_has_type_arguments(step);
    parameter_out = parameter;
    return true;
}
static bool pflow_is_option_some_mapper(RuleContext& ctx, Slice<PFlow>& flows, Ast::Node* node) {
    Ast::Node* mapper = nullptr;
    Ast::Node* parameter = nullptr;
    bool has_type_args = false;
    if (!pflow_unwrap_identity_forwarder(ctx, flows, node, mapper, has_type_args, parameter)) return false;
    if (has_type_args) return false;
    if (parameter) {
        auto pd = parameter->as_parameter_declaration();
        if (pd && (pd->question_token || pd->type)) return false;
    }
    if (!mapper) return false;
    return is_option_api(ctx.c, mapper, "some");
}
static void rule_mapSomeToAsSome(RuleContext& ctx) {
    if (!is_effect_v4(ctx.c)) return;
    auto flows = pflow_build_flows(ctx.c, ctx.sf);
    for (auto& flow : flows) {
        for (auto& step : flow.steps) {
            if (len(step.args) != 1 || !is_effect_api2(ctx.c, step.callee, "map")) continue;
            if (pflow_step_has_type_arguments(step) || !pflow_is_option_some_mapper(ctx, flows, step.args[0])) continue;
            add_hit(ctx, step.callee,
                    "`Effect.asSome` expresses wrapping the success value in `Option.some` directly. "
                    "effect(mapSomeToAsSome)",
                    377114);
        }
    }
}

static void rule_provideMergeAllToArray(RuleContext& ctx) {
    auto flows = pflow_build_flows(ctx.c, ctx.sf);
    for (auto& flow : flows) {
        for (auto& step : flow.steps) {
            if (len(step.args) == 0) continue;
            auto argument = step.args[0];
            auto merge_all = skip_parens(argument);
            if (!merge_all || merge_all->kind != Ast::KindCallExpression) continue;
            auto mc = merge_all->as_call_expression();
            if (mc->question_dot_token) continue;
            if (!mc->arguments || len(mc->arguments->nodes) == 0) continue;
            if (!is_effect_api2(ctx.c, step.callee, "provide")) continue;
            if (!is_effect_module_api(ctx.c, mc->expression, "Layer", "mergeAll")) continue;
            add_hit(ctx, merge_all,
                    "Effect.provide accepts an array of layers and merges them itself; pass the layers as an array "
                    "instead of wrapping them in Layer.mergeAll. effect(provideMergeAllToArray)",
                    377161);
        }
    }
}

static bool rft_timer_trailing(Checker::Checker* c, Slice<PFlowStep> steps, int from) {
    for (int j = from; j < len(steps); ++j) {
        auto callee = steps[j].callee;
        if (!is_effect_api2(c, callee, "flatMap") && !is_effect_api2(c, callee, "andThen") &&
            !is_effect_api2(c, callee, "as") && !is_effect_api2(c, callee, "map"))
            return false;
    }
    return true;
}
static bool rft_is_timer_steps(Checker::Checker* c, Slice<PFlowStep> steps) {
    if (len(steps) == 0) return false;
    for (int i = 0; i < len(steps); ++i) {
        auto callee = steps[i].callee;
        if (is_effect_api2(c, callee, "sleep")) return i == 0 && rft_timer_trailing(c, steps, i + 1);
        if (is_effect_api2(c, callee, "delay")) return rft_timer_trailing(c, steps, i + 1);
    }
    return false;
}
static PFlow* rft_flow_at(Slice<PFlow>& flows, Ast::Node* node) {
    node = skip_parens(node);
    if (!node) return nullptr;
    for (auto& f : flows)
        if (f.node == node) return &f;
    return nullptr;
}
static void rule_raceFirstWithSleepToTimeout(RuleContext& ctx) {
    if (!is_effect_v4(ctx.c)) return;
    auto flows = pflow_build_flows(ctx.c, ctx.sf);
    for (auto& flow : flows) {
        for (int i = 0; i < len(flow.steps); ++i) {
            auto& step = flow.steps[i];
            bool left_timer = false;
            bool right_timer = false;
            if (is_effect_api2(ctx.c, step.callee, "raceFirst")) {
                if (len(step.args) != 1) continue;
                Slice<PFlowStep> prefix{};
                for (int j = 0; j < i; ++j) prefix.push(flow.steps[j]);
                left_timer = rft_is_timer_steps(ctx.c, prefix);
                auto* right_flow = rft_flow_at(flows, step.args[0]);
                right_timer = right_flow && rft_is_timer_steps(ctx.c, right_flow->steps);
            } else if (is_effect_api2(ctx.c, step.callee, "raceAllFirst")) {
                if (len(step.args) != 0) continue;
                auto array = skip_parens(flow.subject);
                if (!array || array->kind != Ast::KindArrayLiteralExpression) continue;
                auto al = array->as_array_literal_expression();
                if (!al->elements || len(al->elements->nodes) != 2) continue;
                auto elements = al->elements->nodes;
                auto* left_flow = rft_flow_at(flows, elements[0]);
                auto* right_flow = rft_flow_at(flows, elements[1]);
                left_timer = left_flow && rft_is_timer_steps(ctx.c, left_flow->steps);
                right_timer = right_flow && rft_is_timer_steps(ctx.c, right_flow->steps);
            } else {
                continue;
            }
            if (left_timer == right_timer) continue;
            add_hit(ctx, step.callee,
                    "This Effect first-completion race has exactly one sleep- or delay-based timer arm. "
                    "`Effect.timeoutOrElse` expresses the timeout and fallback directly. "
                    "effect(raceFirstWithSleepToTimeout)",
                    377121);
        }
    }
}

static void rule_provideLayerSucceedToProvideService(RuleContext& ctx) {
    if (!is_effect_v4(ctx.c)) return;
    auto flows = pflow_build_flows(ctx.c, ctx.sf);
    for (auto& flow : flows) {
        for (int i = 0; i < len(flow.steps); ++i) {
            auto& step = flow.steps[i];
            if (len(step.args) != 1 || !is_effect_api2(ctx.c, step.callee, "provide")) continue;
            auto arg = skip_parens(step.args[0]);
            if (!arg) continue;
            PFlow* layer_flow = nullptr;
            for (auto& f : flows)
                if (f.node == arg) {
                    layer_flow = &f;
                    break;
                }
            if (!layer_flow || len(layer_flow->steps) != 1) continue;
            auto& layer_step = layer_flow->steps[0];
            if (len(layer_step.args) != 1) continue;
            const char* replacement = nullptr;
            if (is_effect_module_api(ctx.c, layer_step.callee, "Layer", "succeed"))
                replacement = "provideService";
            else if (is_effect_module_api(ctx.c, layer_step.callee, "Layer", "effect"))
                replacement = "provideServiceEffect";
            else
                continue;
            auto service = layer_step.args[0];
            auto service_t = type_at_node(ctx.c, service);
            ServiceParts sp{};
            if (!service_t || (!service_type(ctx.c, service_t, sp) && !context_tag(ctx.c, service_t, sp)))
                continue;
            Str msg = Str("`Effect.") + sstr(replacement) +
                      "` provides this inline single-service layer directly. "
                      "effect(provideLayerSucceedToProvideService)";
            add_hit(ctx, step.callee, msg, 377124);
        }
    }
}

static void rule_catchUnfailableEffect(RuleContext& ctx) {
    static const char* catches[] = {"catch", "catchAll", "catchIf", "catchSome", "catchTag", "catchTags"};
    auto flows = pflow_build_flows(ctx.c, ctx.sf);
    for (auto& flow : flows) {
        for (int i = 0; i < len(flow.steps); ++i) {
            auto& st = flow.steps[i];
            bool is_catch = false;
            for (auto name : catches)
                if (is_effect_api2(ctx.c, st.callee, name)) {
                    is_catch = true;
                    break;
                }
            if (!is_catch) continue;
            Checker::Type* input = nullptr;
            if (i == 0)
                input = flow.subject_type ? flow.subject_type : type_at_node(ctx.c, flow.subject);
            else
                input = pflow_step_out_type(ctx.c, flow.steps[i - 1]);
            if (!input) continue;
            EffectParts parts{};
            if (!effect_type(ctx.c, input, parts)) continue;
            if (!parts.e || !(parts.e->flags() & Checker::TypeFlagsNever)) continue;
            add_hit(ctx, st.callee,
                    "The previous Effect does not fail, so this error-handling branch will never run. "
                    "effect(catchUnfailableEffect)",
                    377009);
        }
    }
}

static Ast::Node* omc_call_expression_of_callee(Ast::Node* callee) {
    auto c = callee;
    while (c && c->kind == Ast::KindParenthesizedExpression) c = c->as_parenthesized_expression()->expression;
    if (!c || !c->parent || c->parent->kind != Ast::KindCallExpression) return nullptr;
    auto call = c->parent->as_call_expression();
    if (call->expression != c) return nullptr;
    return c->parent;
}
static Ast::Node* omc_result_call(PFlowStep& st) {
    if (st.kind == PF_DataFirst) return omc_call_expression_of_callee(st.callee);
    if (st.kind == PF_Call) {
        auto call = omc_call_expression_of_callee(st.callee);
        return omc_call_expression_of_callee(call);
    }
    if (st.kind == PF_Pipe || st.kind == PF_Pipeable) {
        auto call = omc_call_expression_of_callee(st.callee);
        auto arg = call;
        while (arg && arg->kind == Ast::KindParenthesizedExpression) arg = arg->as_parenthesized_expression()->expression;
        if (!arg || !arg->parent || arg->parent->kind != Ast::KindCallExpression) return nullptr;
        auto pipe = arg->parent->as_call_expression();
        Slice<Ast::Node*> args = pipe->arguments ? Slice<Ast::Node*>(pipe->arguments->nodes) : Slice<Ast::Node*>{};
        if ((pipe->type_arguments && len(pipe->type_arguments->nodes) > 0) || len(args) == 0 ||
            args[len(args) - 1] != arg)
            return nullptr;
        return arg->parent;
    }
    return nullptr;
}
static bool option_match_result_may_be_contextually_typed(Checker::Checker* c, PFlowStep& st) {
    auto result = omc_result_call(st);
    if (!result) return true;
    return c->get_contextual_type(result, Checker::ContextFlagsNone) != nullptr;
}
static void rule_optionMatchToCombinator(RuleContext& ctx) {
    auto flows = pflow_build_flows(ctx.c, ctx.sf);
    for (auto& flow : flows) {
        for (int i = 0; i < len(flow.steps); ++i) {
            auto& st = flow.steps[i];
            if (len(st.args) != 1 || pflow_step_has_type_arguments(st)) continue;
            if (!is_option_api(ctx.c, st.callee, "match")) continue;
            OptionHandlers h{};
            if (!parse_option_handlers(st.args[0], h, true)) continue;
            const char* combinator = nullptr;
            if (fmif_is_identity_callback(ctx.c, h.on_some)) {
                if (is_null_thunk(ctx.c, h.on_none))
                    combinator = "getOrNull";
                else if (is_undefined_thunk(ctx.c, h.on_none))
                    combinator = "getOrUndefined";
                else if (!option_match_result_may_be_contextually_typed(ctx.c, st))
                    combinator = "getOrElse";
            } else if (option_match_to_array_handlers(ctx.c, h.on_none, h.on_some)) {
                combinator = "toArray";
            }
            if (!combinator) continue;
            if (st.kind == PF_Call) {
                auto callback = skip_parens(h.on_some);
                if (callback && (callback->kind == Ast::KindArrowFunction ||
                                 callback->kind == Ast::KindFunctionExpression)) {
                    auto params = callback->parameters();
                    if (len(params) == 0) continue;
                    auto pd = params[0] && params[0]->kind == Ast::KindParameter
                                  ? params[0]->as_parameter_declaration()
                                  : nullptr;
                    auto parameter_type = pd && pd->name() ? type_at_node(ctx.c, pd->name()) : nullptr;
                    if (!parameter_type ||
                        (parameter_type->flags() & (Checker::TypeFlagsAny | Checker::TypeFlagsUnknown)))
                        continue;
                }
            }
            Str msg = Str("`Option.") + sstr(combinator) +
                      "` expresses this `Option.match` more directly, since its handlers only unwrap the Option or "
                      "convert it to an array. effect(optionMatchToCombinator)";
            add_hit(ctx, st.callee, msg, 377241);
        }
    }
}

static bool fmif_direct_function_identity(Checker::Checker* c, Ast::Node* node) {
    return direct_effect_function_api(c, node, "identity");
}
static bool fmif_is_identity_callback(Checker::Checker* c, Ast::Node* callback) {
    callback = skip_parens(callback);
    if (!callback) return false;
    if (fmif_direct_function_identity(c, callback)) return true;
    LazyFn lazy{};
    if (!parse_lazy_fn(callback, LZ_ATMOST1 | LZ_ATLEAST1, lazy)) return false;
    if (lazy.node && lazy.node->type()) return false;
    if (len(lazy.params) != 1) return false;
    auto parameter = lazy.params[0];
    if (!parameter || parameter->kind != Ast::KindParameter) return false;
    auto pd = parameter->as_parameter_declaration();
    if (!pd->name() || pd->name()->kind != Ast::KindIdentifier || pd->dot_dot_dot_token || pd->initializer)
        return false;
    if (pd->type || pd->question_token) return false;
    auto returned = skip_parens(lazy.expr);
    if (!returned || returned->kind != Ast::KindIdentifier) return false;
    auto symbol = c->get_symbol_at_location(pd->name());
    return symbol && c->get_symbol_at_location(returned) == symbol;
}
static void rule_flatMapIdentityToFlatten(RuleContext& ctx) {
    auto flows = pflow_build_flows(ctx.c, ctx.sf);
    for (auto& flow : flows) {
        for (int i = 0; i < len(flow.steps); ++i) {
            auto& st = flow.steps[i];
            if (len(st.args) != 1) continue;
            if (pflow_step_has_type_arguments(st)) continue;
            if (st.callee && (st.callee->flags & Ast::NodeFlagsOptionalChain)) continue;
            if (!is_effect_api2(ctx.c, st.callee, "flatMap")) continue;
            if (!fmif_is_identity_callback(ctx.c, st.args[0])) continue;
            Checker::Type* input = nullptr;
            if (i == 0)
                input = flow.subject_type ? flow.subject_type : type_at_node(ctx.c, flow.subject);
            else
                input = pflow_step_out_type(ctx.c, flow.steps[i - 1]);
            if (!input) continue;
            EffectParts outer{};
            if (!effect_type(ctx.c, input, outer)) continue;
            if (!outer.a || (outer.a->flags() & (Checker::TypeFlagsAny | Checker::TypeFlagsNever))) continue;
            EffectParts inner{};
            if (!effect_type(ctx.c, outer.a, inner)) continue;
            add_hit(ctx, st.callee,
                    "`Effect.flatten` expresses this unwrapping more directly than `Effect.flatMap` with an identity "
                    "callback. effect(flatMapIdentityToFlatten)",
                    377151);
        }
    }
}








// --- rule analysis helpers ---

static bool pflow_global_interface_has_pipe(Checker::Checker* c, const char* name) {
    auto symbol = c->get_global_symbol(sstr(name), Ast::SymbolFlagsType, nullptr);
    if (!symbol) return false;
    auto declared = c->get_declared_type_of_symbol(symbol);
    return declared && c->get_property_of_type(declared, sstr("pipe")) != nullptr;
}
static bool pflow_literal_cannot_be_pipeable(Checker::Checker* c, Ast::Node* node) {
    node = skip_parens(node);
    if (!node) return false;
    if (node->kind == Ast::KindObjectLiteralExpression) {
        auto obj = node->as_object_literal_expression();
        if (obj->properties) {
            for (auto member : obj->properties->nodes) {
                if (!member) continue;
                if (member->kind == Ast::KindSpreadAssignment) return false;
                auto name = member->name();
                if (!name) return false;
                if (name->kind == Ast::KindComputedPropertyName ||
                    Ast::get_text_of_property_name(name) == sstr("pipe"))
                    return false;
            }
        }
        return !pflow_global_interface_has_pipe(c, "Object");
    }
    if (node->kind == Ast::KindArrayLiteralExpression) {
        return !pflow_global_interface_has_pipe(c, "Object") && !pflow_global_interface_has_pipe(c, "Array") &&
               !pflow_global_interface_has_pipe(c, "ReadonlyArray");
    }
    return false;
}
static bool pflow_pipe_accepts_functions(Checker::Checker* c, Checker::Type* t, int count) {
    if (!t) return false;
    auto pt = c->get_type_of_property_of_type(t, sstr("pipe"));
    if (!pt) return false;
    for (auto sig : c->get_signatures_of_type(pt, Checker::SignatureKindCall)) {
        if (!sig) continue;
        if (!Checker::signature_has_rest_parameter(sig) && len(sig->parameters) < count) continue;
        bool ok = true;
        for (int i = 0; i < count; ++i) {
            auto param = c->get_type_at_position(sig, i);
            if (param && (param->flags_ & Checker::TypeFlagsInstantiable)) param = c->get_base_constraint_of_type(param);
            if (!param || !len(c->get_signatures_of_type(param, Checker::SignatureKindCall))) {
                ok = false;
                break;
            }
        }
        if (ok) return true;
    }
    return false;
}
static bool is_safely_pipeable_callee(Checker::Checker* c, Ast::Node* callee) {
    if (!callee) return false;
    if (pflow_ref_react_hook_name(pflow_reference_node_name(callee)) && pflow_references_react(c)) return false;
    if (callee->kind == Ast::KindCallExpression || callee->kind == Ast::KindArrowFunction ||
        callee->kind == Ast::KindFunctionExpression)
        return true;
    if (callee->kind == Ast::KindParenthesizedExpression)
        return is_safely_pipeable_callee(c, callee->as_parenthesized_expression()->expression);
    if (callee->kind == Ast::KindIdentifier) {
        auto sym = c->get_symbol_at_location(callee);
        if (!sym) return false;
        if (sym->flags() & (Ast::SymbolFlagsModule | Ast::SymbolFlagsNamespace | Ast::SymbolFlagsValueModule)) return true;
        for (auto d : sym->declarations()) {
            if (!d) continue;
            switch (d->kind) {
                case Ast::KindFunctionDeclaration:
                case Ast::KindVariableDeclaration:
                case Ast::KindImportSpecifier:
                case Ast::KindImportClause:
                case Ast::KindNamespaceImport: return true;
                default: break;
            }
            break;
        }
        return false;
    }
    if (callee->kind == Ast::KindPropertyAccessExpression) {
        auto pa = callee->as_property_access_expression();
        if (!pa->expression) return false;
        auto sym = c->get_symbol_at_location(pa->expression);
        if (!sym) return false;
        sym = alias_target_of(c, sym);
        if (!sym) return false;
        if (sym->flags() & (Ast::SymbolFlagsModule | Ast::SymbolFlagsNamespace | Ast::SymbolFlagsValueModule)) return true;
        for (auto d : sym->declarations()) {
            if (!d) continue;
            if (d->kind == Ast::KindNamespaceImport || d->kind == Ast::KindSourceFile ||
                d->kind == Ast::KindModuleDeclaration)
                return true;
            break;
        }
        return false;
    }
    return false;
}
static bool pflow_is_overloaded_point_free_call(Checker::Checker* c, PFlowStep& t) {
    if (t.kind != PF_Call || len(t.args) != 0) return false;
    auto callee_type = t.callee ? type_at_node(c, t.callee) : nullptr;
    if (!callee_type) return false;
    return len(c->get_signatures_of_type(callee_type, Checker::SignatureKindCall)) > 1;
}
static bool pflow_dual_call_changes_when_piped(Checker::Checker* c, PFlow& flow, int index) {
    auto& t = flow.steps[index];
    if (t.kind != PF_DataFirst && t.kind != PF_DataLast) return false;
    auto input = pflow_transformation_input_node(flow, index);
    Ast::Node* call = nullptr;
    if (input) {
        call = input->parent;
        while (call && call->kind == Ast::KindParenthesizedExpression) call = call->parent;
        if (call && call->kind != Ast::KindCallExpression) call = nullptr;
    }
    if (!call) return true;
    auto ce = call->as_call_expression();
    if (ce->type_arguments && len(ce->type_arguments->nodes) > 0) return true;
    if (t.kind == PF_DataLast) {
        for (auto arg : t.args)
            if (!pflow_is_side_effect_free(arg)) return true;
    }
    return false;
}
static bool pflow_data_first_arguments_change_when_piped(Checker::Checker* c, PFlowStep& t) {
    if (t.kind != PF_DataFirst) return false;
    for (auto arg : t.args)
        if (!pflow_has_fixed_value(c, arg)) return true;
    return false;
}
static bool pflow_is_non_empty_array_type(Checker::Type* t) {
    if (!t || !Checker::is_tuple_type(t) || !tuple_has_variable_element(t)) return false;
    auto target = t->target();
    auto tuple = target ? target->as_tuple_type() : nullptr;
    if (!tuple || len(tuple->element_infos) == 0) return false;
    return (tuple->element_infos[0].flags & Checker::ElementFlagsRequired) != 0;
}
static bool pflow_loses_non_empty_array_literal(Checker::Checker* c, PFlowStep& t) {
    if (t.kind != PF_DataFirst) return false;
    auto out = pflow_step_out_type(c, t);
    if (!pflow_is_non_empty_array_type(out)) return false;
    for (auto arg : t.args) {
        auto literal = arg;
        LazyFn lazy{};
        if (parse_lazy_fn(arg, LZ_MULTI, lazy)) literal = lazy.expr;
        literal = skip_parens(literal);
        if (!literal || literal->kind != Ast::KindArrayLiteralExpression) continue;
        auto lt = type_at_node(c, literal);
        if (lt && Checker::is_tuple_type(lt)) return true;
    }
    return false;
}
static bool pflow_loses_array_element_inference(Checker::Checker* c, PFlowStep& t) {
    if (t.kind != PF_DataFirst) return false;
    auto out = pflow_step_out_type(c, t);
    if (!out || !(out->flags_ & Checker::TypeFlagsUnion)) return false;
    for (auto member : out->types()) {
        auto elem = c->get_element_type_of_array_type(member);
        if (elem && (elem->flags_ & Checker::TypeFlagsNever)) return true;
    }
    return false;
}

struct PFlowSafeRun {
    int length{};
    int call_count{};
};
static Slice<PFlowSafeRun> pflow_safely_pipeable_runs(Checker::Checker* c, PFlow& flow) {
    int n = len(flow.steps);
    Slice<PFlowSafeRun> runs = make_slice<PFlowSafeRun>(n + 1);
    for (int i = n - 1; i >= 0; --i) {
        auto& t = flow.steps[i];
        bool skip = t.kind == PF_CallWithOptionals || !is_safely_pipeable_callee(c, t.callee) ||
                    pflow_is_overloaded_point_free_call(c, t) || pflow_dual_call_changes_when_piped(c, flow, i) ||
                    pflow_loses_non_empty_array_literal(c, t) ||
                    (runs[i + 1].length > 0 && pflow_loses_array_element_inference(c, t));
        if (skip) continue;
        PFlowSafeRun next = runs[i + 1];
        if (next.length > 0 && pflow_data_first_arguments_change_when_piped(c, flow.steps[i + 1])) next = {};
        runs[i].length = next.length + 1;
        runs[i].call_count = next.call_count + (pflow_is_nested_call_kind(t.kind) ? 1 : 0);
    }
    return runs;
}
static int pflow_reportable_transformation_count(Checker::Checker* c, PFlow& flow, Ast::Node*& node_out) {
    int count = len(flow.steps);
    Ast::Node* node = flow.node;
    node_out = nullptr;
    while (count > 0) {
        auto out = pflow_step_out_type(c, flow.steps[count - 1]);
        if (!out || len(c->get_signatures_of_type(out, Checker::SignatureKindCall)) == 0) {
            node_out = node;
            return count;
        }
        --count;
        while (count >= 0 && flow.steps[count].kind != PF_CallWithOptionals) --count;
        if (count < 0) return 0;
        auto input = pflow_transformation_input_node(flow, count);
        if (!input) return 0;
        node = input;
    }
    return 0;
}
static bool pflow_pipe_accepts_steps_at_index(Checker::Checker* c, PFlow& flow, int index, int step_count) {
    if (index == 0) {
        if (pflow_literal_cannot_be_pipeable(c, flow.subject)) return false;
        auto subject_type = type_at_node(c, flow.subject);
        if (!subject_type) return false;
        return pflow_pipe_accepts_functions(c, subject_type, step_count);
    }
    auto out = pflow_step_out_type(c, flow.steps[index - 1]);
    if (!out) return false;
    return pflow_pipe_accepts_functions(c, out, step_count);
}
static bool pflow_transformation_narrows_input(Checker::Checker* c, PFlow& flow, int index) {
    auto input = pflow_transformation_input_node(flow, index);
    if (!input || !is_narrowable_reference(input)) return false;
    auto call = input->parent;
    while (call && call->kind == Ast::KindParenthesizedExpression) call = call->parent;
    if (!call || call->kind != Ast::KindCallExpression) return false;
    auto signature = c->get_resolved_signature(call, nullptr, Checker::CheckModeNormal);
    return signature && c->get_type_predicate_of_signature(signature) != nullptr;
}

// ---------------------------------------------------------------------------
// Result dispatch decoding shared by the tagged-dispatch rules.
struct PFlow; struct PFlowStep;
static Slice<PFlow> pflow_build_flows(Checker::Checker* c, Ast::SourceFile* sf);
static bool pen_same_symbol(Checker::Checker* c, Ast::Symbol* a, Ast::Symbol* b);

static Ast::Node* pen_unwrap_dispatch(Ast::Node* n) {
    for (int depth = 0; n && depth < 32; ++depth) {
        switch (n->kind) {
            case Ast::KindParenthesizedExpression: n = n->as_parenthesized_expression()->expression; break;
            case Ast::KindSatisfiesExpression: n = n->as_satisfies_expression()->expression; break;
            case Ast::KindAsExpression: n = n->as_as_expression()->expression; break;
            case Ast::KindNonNullExpression: n = n->as_non_null_expression()->expression; break;
            case Ast::KindTypeAssertionExpression: n = n->as_type_assertion()->expression; break;
            default: return n;
        }
    }
    return nullptr;
}
static bool pen_string_literal_node(Ast::Node* n, Str& out) {
    n = pen_unwrap_dispatch(n);
    if (!n || n->kind != Ast::KindStringLiteral) return false;
    out = n->text();
    return true;
}
enum PDCondKind { PD_Predicate, PD_SwitchCase };
struct PDCondition {
    PDCondKind kind{};
    Ast::Node* source{};
    Ast::Node* subject{};
    Ast::Node* value{};
    Ast::Node* tag_subject{};
    Ast::Node* tag_value{};
};
struct PDBranch { PDCondition condition{}; Ast::Node* result{}; };
struct PDispatch { Ast::Node* node{}; Slice<PDBranch> branches{}; Ast::Node* fallback{}; };
struct PDParsed { Ast::Node* node{}; Slice<Ast::Node*> params{}; Ast::Node* body{}; PDispatch dispatch{}; };

static bool pen_dispatch_tag_subject(Ast::Node* n, Ast::Node*& out) {
    n = pen_unwrap_dispatch(n);
    if (!n || n->kind != Ast::KindPropertyAccessExpression) return false;
    auto pa = n->as_property_access_expression();
    if (!pa->name() || pa->name()->text() != "_tag") return false;
    out = pen_unwrap_dispatch(pa->expression);
    return out != nullptr;
}
static bool pen_parse_tag_equality(Ast::Node* n, Ast::Node*& subject, Ast::Node*& value) {
    n = pen_unwrap_dispatch(n);
    if (!n || n->kind != Ast::KindBinaryExpression) return false;
    auto b = n->as_binary_expression();
    auto op = b->operator_token->kind;
    if (op != Ast::KindEqualsEqualsToken && op != Ast::KindEqualsEqualsEqualsToken) return false;
    if (pen_dispatch_tag_subject(b->left, subject)) {
        value = pen_unwrap_dispatch(b->right);
        return true;
    }
    if (pen_dispatch_tag_subject(b->right, subject)) {
        value = pen_unwrap_dispatch(b->left);
        return true;
    }
    return false;
}
static bool pen_result_dispatch_call(Checker::Checker* c, Ast::Node* node, Ast::Node*& out) {
    node = pen_unwrap_dispatch(node);
    if (!node || node->kind != Ast::KindCallExpression || Ast::is_optional_chain(node)) return false;
    auto call = node->as_call_expression();
    if (!pen_unwrap_dispatch(call->expression) || Ast::is_optional_chain(call->expression)) return false;
    auto args = call->arguments ? Slice<Ast::Node*>(call->arguments->nodes) : Slice<Ast::Node*>{};
    for (auto arg : args) {
        auto a = pen_unwrap_dispatch(arg);
        if (!a || a->kind == Ast::KindSpreadElement) return false;
    }
    (void)c;
    out = node;
    return true;
}
static bool pen_parse_tag_match(Checker::Checker* c, Ast::Node* node, Ast::Node*& subject, Ast::Node*& value) {
    auto predicate = pen_unwrap_dispatch(node);
    if (!predicate) return false;
    if (predicate->kind == Ast::KindBinaryExpression) return pen_parse_tag_equality(predicate, subject, value);
    Ast::Node* call_node = nullptr;
    if (!pen_result_dispatch_call(c, predicate, call_node)) return false;
    auto call = call_node->as_call_expression();
    auto args = call->arguments ? Slice<Ast::Node*>(call->arguments->nodes) : Slice<Ast::Node*>{};
    auto callee = pen_unwrap_dispatch(call->expression);
    if (len(args) == 2 && callee && is_effect_module_api(c, callee, "Predicate", "isTagged")) {
        subject = pen_unwrap_dispatch(args[0]);
        value = pen_unwrap_dispatch(args[1]);
        return subject && value;
    }
    if (len(args) == 1) {
        Ast::Node* inner = nullptr;
        if (!pen_result_dispatch_call(c, callee, inner)) return false;
        auto ic = inner->as_call_expression();
        auto iargs = ic->arguments ? Slice<Ast::Node*>(ic->arguments->nodes) : Slice<Ast::Node*>{};
        auto inner_callee = pen_unwrap_dispatch(ic->expression);
        if (len(iargs) == 1 && inner_callee &&
            is_effect_module_api(c, inner_callee, "Predicate", "isTagged")) {
            subject = pen_unwrap_dispatch(args[0]);
            value = pen_unwrap_dispatch(iargs[0]);
            return subject && value;
        }
    }
    return false;
}
static bool pen_single_dispatch_return(Slice<Ast::Node*> statements, Ast::Node*& out) {
    if (len(statements) != 1 || statements[0]->kind != Ast::KindReturnStatement) return false;
    out = statements[0]->as_return_statement()->expression;
    return out != nullptr;
}
static bool pen_switch_clause_result(Ast::Node* clause, Ast::Node*& out) {
    auto list = clause->statement_list();
    if (!list) return false;
    return pen_single_dispatch_return(Slice<Ast::Node*>(list->nodes), out);
}
static bool pen_single_embedded_return(Ast::Node* stmt, Ast::Node*& out) {
    if (!stmt) return false;
    if (stmt->kind == Ast::KindReturnStatement) {
        out = stmt->as_return_statement()->expression;
        return out != nullptr;
    }
    if (stmt->kind == Ast::KindBlock) {
        auto list = stmt->as_block()->statements;
        if (!list) return false;
        return pen_single_dispatch_return(Slice<Ast::Node*>(list->nodes), out);
    }
    return false;
}
static bool pen_parse_dispatch_conditional(Ast::Node* node, PDispatch& out) {
    node = pen_unwrap_dispatch(node);
    if (!node || node->kind != Ast::KindConditionalExpression) return false;
    auto current = node;
    while (current && current->kind == Ast::KindConditionalExpression) {
        auto cond = current->as_conditional_expression();
        auto when_true = pen_unwrap_dispatch(cond->when_true);
        if (!when_true || when_true->kind == Ast::KindConditionalExpression) return false;
        PDBranch br{};
        br.condition.kind = PD_Predicate;
        br.condition.source = cond->condition;
        br.condition.subject = cond->condition;
        br.result = cond->when_true;
        out.branches.push(br);
        auto when_false = pen_unwrap_dispatch(cond->when_false);
        if (when_false && when_false->kind == Ast::KindConditionalExpression) {
            current = when_false;
            continue;
        }
        out.fallback = cond->when_false;
        current = nullptr;
    }
    return len(out.branches) > 0 && out.fallback != nullptr;
}
static bool pen_parse_dispatch_switch(Ast::Node* node, PDispatch& out) {
    if (!node || node->kind != Ast::KindSwitchStatement) return false;
    auto sw = node->as_switch_statement();
    if (!sw->case_block || sw->case_block->kind != Ast::KindCaseBlock) return false;
    auto clauses = sw->case_block->as_case_block()->clauses;
    if (!clauses) return false;
    Ast::Node* fallback = nullptr;
    int default_count = 0;
    for (auto clause : clauses->nodes) {
        if (!clause) return false;
        if (clause->kind == Ast::KindDefaultClause) {
            if (++default_count > 1) return false;
            if (!pen_switch_clause_result(clause, fallback)) return false;
        }
    }
    out.fallback = fallback;
    for (auto clause : clauses->nodes) {
        if (clause->kind != Ast::KindCaseClause && clause->kind != Ast::KindDefaultClause) return false;
        if (clause->kind == Ast::KindDefaultClause) continue;
        Ast::Node* result = nullptr;
        if (!pen_switch_clause_result(clause, result)) return false;
        auto cc = clause->as_case_clause();
        if (!cc->expression) return false;
        PDBranch br{};
        br.condition.kind = PD_SwitchCase;
        br.condition.source = clause;
        br.condition.subject = sw->expression;
        br.condition.value = cc->expression;
        br.result = result;
        out.branches.push(br);
    }
    return len(out.branches) > 0;
}
static bool pen_parse_dispatch_if_else(Ast::Node* node, PDispatch& out) {
    if (!node || node->kind != Ast::KindIfStatement) return false;
    auto current = node;
    while (current && current->kind == Ast::KindIfStatement) {
        auto st = current->as_if_statement();
        Ast::Node* result = nullptr;
        if (!pen_single_embedded_return(st->then_statement, result)) return false;
        PDBranch br{};
        br.condition.kind = PD_Predicate;
        br.condition.source = st->expression;
        br.condition.subject = st->expression;
        br.result = result;
        out.branches.push(br);
        if (!st->else_statement) { current = nullptr; continue; }
        if (st->else_statement->kind == Ast::KindIfStatement) { current = st->else_statement; continue; }
        out.fallback = nullptr;
        if (!pen_single_embedded_return(st->else_statement, out.fallback)) return false;
        current = nullptr;
    }
    return len(out.branches) > 0;
}
static bool pen_parse_dispatch_sequential_ifs(Slice<Ast::Node*> statements, PDispatch& out) {
    if (!len(statements)) return false;
    int stop = len(statements);
    auto last = statements[stop - 1];
    if (last->kind == Ast::KindReturnStatement) {
        out.fallback = last->as_return_statement()->expression;
        if (!out.fallback) return false;
        --stop;
    }
    if (stop == 0) return false;
    for (int i = 0; i < stop; ++i) {
        auto stmt = statements[i];
        if (!stmt || stmt->kind != Ast::KindIfStatement) return false;
        auto st = stmt->as_if_statement();
        if (st->else_statement) return false;
        Ast::Node* result = nullptr;
        if (!pen_single_embedded_return(st->then_statement, result)) return false;
        PDBranch br{};
        br.condition.kind = PD_Predicate;
        br.condition.source = st->expression;
        br.condition.subject = st->expression;
        br.result = result;
        out.branches.push(br);
    }
    return len(out.branches) > 0;
}
static bool pen_parse_result_dispatch(Checker::Checker* c, Ast::Node* node, PDispatch& out) {
    node = pen_unwrap_dispatch(node);
    if (!node) return false;
    out.node = node;
    if (node->kind == Ast::KindConditionalExpression) return pen_parse_dispatch_conditional(node, out);
    if (node->kind != Ast::KindBlock) return false;
    auto list = node->as_block()->statements;
    if (!list) return false;
    auto statements = Slice<Ast::Node*>(list->nodes);
    if (!len(statements)) return false;
    if (len(statements) == 1) {
        auto only = statements[0];
        if (only->kind == Ast::KindSwitchStatement) return pen_parse_dispatch_switch(only, out);
        if (only->kind == Ast::KindIfStatement) return pen_parse_dispatch_if_else(only, out);
        if (only->kind == Ast::KindReturnStatement) {
            auto ret = only->as_return_statement();
            return ret->expression && pen_parse_dispatch_conditional(ret->expression, out);
        }
    }
    return pen_parse_dispatch_sequential_ifs(statements, out);
}
static bool pen_parse_returning_dispatch(Checker::Checker* c, Ast::Node* node, PDParsed& out,
                                         bool allow_type_parameters = false) {
    node = pen_unwrap_dispatch(node);
    if (!node || (node->kind != Ast::KindArrowFunction && node->kind != Ast::KindFunctionExpression))
        return false;
    if (!allow_type_parameters && len(node->type_parameters()) > 0) return false;
    auto body = node->body();
    if (!body) return false;
    PDispatch dispatch{};
    if (!pen_parse_result_dispatch(c, body, dispatch)) return false;
    Slice<Ast::Node*> params{};
    for (auto p : node->parameters()) params.push(p);
    out = PDParsed{node, params, body, dispatch};
    for (int i = 0; i < len(dispatch.branches); ++i) {
        auto& cond = dispatch.branches[i].condition;
        if (cond.kind == PD_Predicate) {
            pen_parse_tag_match(c, cond.subject, cond.tag_subject, cond.tag_value);
        } else {
            Ast::Node* subj = nullptr;
            if (pen_dispatch_tag_subject(cond.subject, subj)) {
                cond.tag_subject = subj;
                cond.tag_value = cond.value;
            }
        }
    }
    return true;
}
static bool pen_same_dispatch_ref(Checker::Checker* c, Ast::Node* a, Ast::Node* b) {
    a = pen_unwrap_dispatch(a);
    b = pen_unwrap_dispatch(b);
    if (!a || !b || a->kind != b->kind) return false;
    if (a == b) return true;
    if (a->kind == Ast::KindIdentifier)
        return pen_same_symbol(c, c->get_symbol_at_location(a), c->get_symbol_at_location(b));
    if (a->kind == Ast::KindPropertyAccessExpression) {
        auto ap = a->as_property_access_expression(), bp = b->as_property_access_expression();
        return pen_same_symbol(c, c->get_symbol_at_location(a), c->get_symbol_at_location(b)) &&
               pen_same_dispatch_ref(c, ap->expression, bp->expression);
    }
    if (a->kind == Ast::KindThisKeyword || a->kind == Ast::KindSuperKeyword) return true;
    return false;
}

static Slice<Checker::Type*> pen_unroll_union(Checker::Type* t) {
    Slice<Checker::Type*> out{};
    if (!t) return out;
    if (t->flags() & Checker::TypeFlagsUnion) {
        for (auto part : t->types())
            for (auto leaf : pen_unroll_union(part)) out.push(leaf);
    } else {
        out.push(t);
    }
    return out;
}
static bool pen_collect_literal_tag_values(Checker::Checker* c, Checker::Type* t, Slice<Str>& tags) {
    if (!t || !(t->flags() & Checker::TypeFlagsUnion)) return false;
    for (auto member : pen_unroll_union(t)) {
        if (!member || (member->flags() & Checker::TypeFlagsNever)) continue;
        auto tag_type = c->get_type_of_property_of_type(member, "_tag");
        if (!tag_type || !(tag_type->flags() & Checker::TypeFlagsStringLiteral)) return false;
        auto lit = tag_type->as_literal_type();
        if (!lit || !lit->value.is<Str>()) return false;
        tags.push(as<Str>(lit->value));
    }
    return len(tags) > 0;
}
static bool pen_tags_contains(Slice<Str> tags, Str value) {
    for (auto tag : tags) if (tag == value) return true;
    return false;
}
static bool pen_is_effect_expression(Checker::Checker* c, Ast::Node* node) {
    EffectParts parts{};
    return strict_effect_type(c, type_at_node(c, node), parts);
}

static bool pcff_is_identity_succeed(Checker::Checker* c, Ast::Node* expression, Ast::Symbol* parameter_symbol) {
    expression = skip_parens(expression);
    if (!expression || expression->kind != Ast::KindCallExpression) return false;
    auto call = expression->as_call_expression();
    Slice<Ast::Node*> arguments = call->arguments ? Slice<Ast::Node*>(call->arguments->nodes) : Slice<Ast::Node*>{};
    if (len(arguments) != 1) return false;
    if (call->type_arguments && len(call->type_arguments->nodes) > 0) return false;
    if (!is_effect_api2(c, call->expression, "succeed")) return false;
    auto argument = skip_parens(arguments[0]);
    if (!argument || argument->kind != Ast::KindIdentifier) return false;
    auto actual_symbol = c->get_symbol_at_location(argument);
    return actual_symbol && parameter_symbol &&
           c->get_symbol_if_same_reference(actual_symbol, parameter_symbol) != nullptr;
}
static Ast::Node* pcff_effect_fail_argument(Checker::Checker* c, Ast::Node* expression) {
    expression = skip_parens(expression);
    if (!expression || expression->kind != Ast::KindCallExpression) return nullptr;
    auto call = expression->as_call_expression();
    Slice<Ast::Node*> arguments = call->arguments ? Slice<Ast::Node*>(call->arguments->nodes) : Slice<Ast::Node*>{};
    if (len(arguments) != 1) return nullptr;
    if (call->type_arguments && len(call->type_arguments->nodes) > 0) return nullptr;
    if (!is_effect_api2(c, call->expression, "fail")) return nullptr;
    return arguments[0];
}
static bool pcff_is_synchronous_function(Ast::Node* node) {
    if (!node) return false;
    if (Ast::combined_modifier_flags(node) & Ast::ModifierFlagsAsync) return false;
    if (node->kind == Ast::KindFunctionExpression) return node->as_function_expression()->asterisk_token == nullptr;
    return node->kind == Ast::KindArrowFunction;
}
static void rule_flatMapConditionalToFilterOrFail(RuleContext& ctx) {
    auto flows = pflow_build_flows(ctx.c, ctx.sf);
    for (auto& flow : flows) {
        for (auto& step : flow.steps) {
            if (len(step.args) != 1 || !is_effect_api2(ctx.c, step.callee, "flatMap")) continue;
            PDParsed parsed{};
            if (!pen_parse_returning_dispatch(ctx.c, step.args[0], parsed)) continue;
            auto& dispatch = parsed.dispatch;
            if (len(parsed.params) != 1 || len(dispatch.branches) != 1 || !dispatch.fallback) continue;
            if (dispatch.branches[0].condition.kind != PD_Predicate) continue;
            if (!pcff_is_synchronous_function(parsed.node)) continue;
            auto parameter = parsed.params[0];
            if (!parameter || parameter->kind != Ast::KindParameter) continue;
            auto pd = parameter->as_parameter_declaration();
            if (!pd->name() || pd->name()->kind != Ast::KindIdentifier || pd->dot_dot_dot_token || pd->initializer)
                continue;
            auto parameter_symbol = ctx.c->get_symbol_at_location(pd->name());
            if (!parameter_symbol || ctx.c->is_symbol_assigned(parameter_symbol)) continue;
            auto& branch = dispatch.branches[0];
            bool branch_identity = pcff_is_identity_succeed(ctx.c, branch.result, parameter_symbol);
            bool fallback_identity = pcff_is_identity_succeed(ctx.c, dispatch.fallback, parameter_symbol);
            if (branch_identity == fallback_identity) continue;
            auto fallback = branch_identity ? dispatch.fallback : branch.result;
            bool is_fail = pcff_effect_fail_argument(ctx.c, fallback) != nullptr;
            if (!is_fail) {
                EffectParts parts{};
                if (!effect_type(ctx.c, type_at_node(ctx.c, fallback), parts)) continue;
            }
            Str msg = Str("`Effect.") + sstr(is_fail ? "filterOrFail" : "filterOrElse") +
                      "` expresses this conditional validation more directly than `Effect.flatMap` with an "
                      "identity `Effect.succeed` branch. effect(flatMapConditionalToFilterOrFail)";
            add_hit(ctx, step.callee, msg, 377120);
        }
    }
}

static bool pen_result_dispatch_common_tag_subject(Checker::Checker* c, PDispatch& dispatch, Ast::Node*& out) {
    if (!len(dispatch.branches)) return false;
    auto& first = dispatch.branches[0].condition;
    if (!first.tag_subject || !first.tag_value) return false;
    auto common = first.tag_subject;
    for (int i = 1; i < len(dispatch.branches); ++i) {
        auto& cond = dispatch.branches[i].condition;
        if (!cond.tag_subject || !cond.tag_value) return false;
        if (!pen_same_dispatch_ref(c, common, cond.tag_subject)) return false;
    }
    out = common;
    return true;
}
static bool pen_is_bare_parameter_tag_reference(Checker::Checker* c, Ast::Node* node, Ast::Symbol* sym) {
    node = pen_unwrap_dispatch(node);
    if (!node || node->kind != Ast::KindIdentifier) return false;
    return pen_same_symbol(c, c->get_symbol_at_location(node), sym);
}
static bool pen_catch_reason_tag_reference(Checker::Checker* c, Ast::Node* node, Ast::Symbol* sym, Ast::Node*& root_out) {
    node = pen_unwrap_dispatch(node);
    if (!node || node->kind != Ast::KindPropertyAccessExpression) return false;
    auto pa = node->as_property_access_expression();
    if (!pa->name() || pa->name()->text() != "reason") return false;
    auto root = pen_unwrap_dispatch(pa->expression);
    if (!root || root->kind != Ast::KindIdentifier) return false;
    if (!pen_same_symbol(c, c->get_symbol_at_location(root), sym)) return false;
    root_out = root;
    return true;
}
static bool pen_catch_tag_refail_parameter(Checker::Checker* c, Ast::Node* node, Ast::Symbol* sym, Ast::Node*& out) {
    auto expr = pen_unwrap_dispatch(node);
    if (!expr || expr->kind != Ast::KindCallExpression) return false;
    auto call = expr->as_call_expression();
    auto args = call->arguments ? Slice<Ast::Node*>(call->arguments->nodes) : Slice<Ast::Node*>{};
    if (len(args) != 1 || !is_effect_module_api(c, call->expression, "Effect", "fail")) return false;
    auto arg = pen_unwrap_dispatch(args[0]);
    if (!arg || arg->kind != Ast::KindIdentifier || !pen_same_symbol(c, c->get_symbol_at_location(arg), sym))
        return false;
    out = arg;
    return true;
}

struct PDCatchReasonBranch { Str tag; Ast::Node* result{}; };
static bool pen_validate_catch_reason_parameter_uses(Checker::Checker* c, Ast::Node* body, Ast::Symbol* sym,
                                                     Slice<PDCatchReasonBranch> branches, Ast::Node* fallback_param,
                                                     Slice<Ast::Node*> dispatch_roots) {
    Slice<Ast::Node*> nodes = collect_nodes(Ast::get_source_file_of_node(body));
    // Only inspect nodes within this handler body.
    for (auto node : nodes) {
        if (!node || node->kind != Ast::KindIdentifier) continue;
        if (node->pos() < body->pos() || node->end() > body->end()) continue;
        if (!pen_same_symbol(c, c->get_symbol_at_location(node), sym)) continue;
        bool allowed = node == fallback_param;
        for (auto root : dispatch_roots) if (node == root) { allowed = true; break; }
        if (!allowed) {
            for (auto& br : branches)
                if (br.result && node->pos() >= br.result->pos() && node->end() <= br.result->end()) {
                    allowed = true;
                    break;
                }
        }
        if (!allowed) return false;
    }
    return true;
}
static bool pen_analyze_catch_reason_handler(Checker::Checker* c, Ast::Node* handler) {
    PDParsed parsed{};
    if (!pen_parse_returning_dispatch(c, handler, parsed)) return false;
    if (len(parsed.params) != 1) return false;
    auto param = parsed.params[0];
    auto pd = param ? param->as_parameter_declaration() : nullptr;
    if (!param || param->kind != Ast::KindParameter || !pd->name() || pd->name()->kind != Ast::KindIdentifier)
        return false;
    auto param_sym = c->get_symbol_at_location(pd->name());
    if (!param_sym) return false;
    if (!len(parsed.dispatch.branches)) return false;
    Ast::Node* fallback = parsed.dispatch.fallback;
    if (!fallback) return false;
    auto param_type = type_at_node(c, pd->name());
    if (!param_type) return false;
    auto reason_type = c->get_type_of_property_of_type(param_type, "reason");
    if (!reason_type) return false;
    Slice<Str> reason_tags{};
    if (!pen_collect_literal_tag_values(c, reason_type, reason_tags)) return false;
    Ast::Node* common = nullptr;
    if (!pen_result_dispatch_common_tag_subject(c, parsed.dispatch, common)) return false;
    Slice<PDCatchReasonBranch> reason_branches{};
    Slice<Ast::Node*> dispatch_roots{};
    for (auto& br : parsed.dispatch.branches) {
        Str tag{};
        if (!pen_string_literal_node(br.condition.tag_value, tag)) return false;
        if (!pen_tags_contains(reason_tags, tag)) return false;
        for (auto& prev : reason_branches) if (prev.tag == tag) return false;
        if (!pen_is_effect_expression(c, br.result)) return false;
        Ast::Node* root = nullptr;
        if (!pen_catch_reason_tag_reference(c, br.condition.tag_subject, param_sym, root)) return false;
        dispatch_roots.push(root);
        reason_branches.push(PDCatchReasonBranch{tag, br.result});
    }
    Ast::Node* fallback_param = nullptr;
    if (!pen_catch_tag_refail_parameter(c, fallback, param_sym, fallback_param)) return false;
    if (!pen_validate_catch_reason_parameter_uses(c, parsed.body, param_sym, reason_branches, fallback_param,
                                                   dispatch_roots))
        return false;
    return true;
}

static void rule_catchAllTagDispatchToCatchTag(RuleContext& ctx) {
    auto flows = pflow_build_flows(ctx.c, ctx.sf);
    for (auto& flow : flows) {
        for (auto& step : flow.steps) {
            if (len(step.args) != 1) continue;
            const char* method = nullptr;
            if (is_effect_module_api(ctx.c, step.callee, "Effect", "catch")) method = "catch";
            else if (is_effect_module_api(ctx.c, step.callee, "Effect", "catchAll")) method = "catchAll";
            if (!method) continue;
            auto handler = step.args[0];
            PDParsed parsed{};
            if (!pen_parse_returning_dispatch(ctx.c, handler, parsed)) continue;
            if (len(parsed.params) != 1) continue;
            auto param = parsed.params[0];
            if (!param || param->kind != Ast::KindParameter) continue;
            auto pd = param->as_parameter_declaration();
            if (!pd->name() || pd->name()->kind != Ast::KindIdentifier) continue;
            auto param_sym = ctx.c->get_symbol_at_location(pd->name());
            if (!param_sym) continue;
            auto param_type = type_at_node(ctx.c, pd->name());
            Slice<Str> tags{};
            if (!pen_collect_literal_tag_values(ctx.c, param_type, tags)) continue;
            Ast::Node* tag_subject = nullptr;
            if (!pen_result_dispatch_common_tag_subject(ctx.c, parsed.dispatch, tag_subject)) continue;
            if (!pen_is_bare_parameter_tag_reference(ctx.c, tag_subject, param_sym)) continue;
            Slice<Str> seen{};
            bool ok = true;
            for (auto& br : parsed.dispatch.branches) {
                Str tag{};
                if (!pen_string_literal_node(br.condition.tag_value, tag) || !pen_tags_contains(tags, tag) ||
                    pen_tags_contains(seen, tag) || !pen_is_effect_expression(ctx.c, br.result)) {
                    ok = false;
                    break;
                }
                seen.push(tag);
            }
            if (!ok || !parsed.dispatch.fallback) continue;
            Ast::Node* fail_param = nullptr;
            if (!pen_catch_tag_refail_parameter(ctx.c, parsed.dispatch.fallback, param_sym, fail_param)) continue;
            Str param_name = pd->name()->text();
            Str msg = Str("Branching on `") + param_name + "._tag` inside `Effect." + sstr(method) +
                      "` hand-rolls tagged error dispatch; use `Effect.catchTag` or `Effect.catchTags`, which re-fail "
                      "unmatched errors automatically. effect(catchAllTagDispatchToCatchTag)";
            add_hit(ctx, step.callee, msg, 377122);
        }
    }
}

static void rule_catchTagToCatchReason(RuleContext& ctx) {
    if (!is_effect_v4(ctx.c)) return;
    auto flows = pflow_build_flows(ctx.c, ctx.sf);
    for (auto& flow : flows) {
        for (auto& step : flow.steps) {
            bool catch_tag = is_effect_module_api(ctx.c, step.callee, "Effect", "catchTag");
            bool catch_tags = is_effect_module_api(ctx.c, step.callee, "Effect", "catchTags");
            if (!catch_tag && !catch_tags) continue;
            Ast::Node* handler = nullptr;
            if (catch_tag) {
                if (len(step.args) != 2) continue;
                Str outer_tag{};
                if (!pen_string_literal_node(step.args[0], outer_tag)) continue;
                handler = step.args[1];
            } else {
                if (len(step.args) != 1) continue;
                auto cases = pen_unwrap_dispatch(step.args[0]);
                if (!cases || cases->kind != Ast::KindObjectLiteralExpression) continue;
                auto props = cases->as_object_literal_expression()->properties;
                if (!props) continue;
                for (auto prop_node : props->nodes) {
                    if (!prop_node || prop_node->kind != Ast::KindPropertyAssignment) continue;
                    auto prop = prop_node->as_property_assignment();
                    auto prop_name = prop->name();
                    if (!prop_name || (prop_name->kind != Ast::KindIdentifier &&
                                       prop_name->kind != Ast::KindStringLiteral))
                        continue;
                    if (!pen_analyze_catch_reason_handler(ctx.c, prop->initializer)) continue;
                    handler = prop->initializer;
                    break;
                }
                if (!handler) continue;
            }
            if (catch_tag && !pen_analyze_catch_reason_handler(ctx.c, handler)) continue;
            // Recover the handler parameter name for the message.
            Str param_name = "error";
            auto h = pen_unwrap_dispatch(handler);
            if (h && len(h->parameters()) > 0) {
                auto p = h->parameters()[0];
                if (p && p->kind == Ast::KindParameter && p->as_parameter_declaration()->name())
                    param_name = p->as_parameter_declaration()->name()->text();
            }
            Str msg = Str("Branching on `") + param_name + ".reason._tag` inside `Effect." +
                      sstr(catch_tag ? "catchTag" : "catchTags") +
                      "` hand-rolls reason dispatch; use `Effect.catchReason` or `Effect.catchReasons`, which re-fail "
                      "unmatched reasons automatically. effect(catchTagToCatchReason)";
            add_hit(ctx, step.callee, msg, 377110);
        }
    }
}

static void rule_catchIfTagToCatchTag(RuleContext& ctx) {
    auto flows = pflow_build_flows(ctx.c, ctx.sf);
    for (auto& flow : flows) {
        for (auto& step : flow.steps) {
            if (len(step.args) != 2 || !is_effect_module_api(ctx.c, step.callee, "Effect", "catchIf")) continue;
            LazyFn lazy{};
            if (!parse_lazy_fn(step.args[0], LZ_ATMOST1 | LZ_ATLEAST1, lazy)) continue;
            auto param = lazy.params[0];
            if (!param || param->kind != Ast::KindParameter) continue;
            auto pd = param->as_parameter_declaration();
            if (!pd->name() || pd->name()->kind != Ast::KindIdentifier) continue;
            auto param_sym = ctx.c->get_symbol_at_location(pd->name());
            if (!param_sym || ctx.c->is_symbol_assigned(param_sym)) continue;
            Ast::Node *tag_subject = nullptr, *tag_value = nullptr;
            if (!pen_parse_tag_match(ctx.c, lazy.expr, tag_subject, tag_value)) continue;
            Str tag{};
            if (!pen_string_literal_node(tag_value, tag)) continue;
            if (!pen_is_bare_parameter_tag_reference(ctx.c, tag_subject, param_sym)) continue;
            Slice<Str> tags{};
            if (!pen_collect_literal_tag_values(ctx.c, type_at_node(ctx.c, pd->name()), tags)) continue;
            if (!pen_tags_contains(tags, tag)) continue;
            add_hit(ctx, step.callee,
                    "Effect.catchTag expresses tagged error recovery more directly than Effect.catchIf with a "
                    "`_tag` equality predicate. effect(catchIfTagToCatchTag)",
                    377131);
        }
    }
}

static void run_effect_inside_effect_flows(RuleContext& ctx) {
    static const char* methods[] = {"runSync", "runSyncExit", "runPromise", "runPromiseExit", "runFork", "runCallback"};
    auto flows = pflow_build_flows(ctx.c, ctx.sf);
    for (auto& flow : flows) {
        Ast::Node* gen = nullptr;
        bool has_gen = enclosing_effect_generator(flow.node, gen);
        Ast::Node* nearest_fn = nullptr;
        for (auto cur = flow.node; cur; cur = cur->parent)
            if (Ast::is_function_like(cur)) { nearest_fn = cur; break; }
        for (auto& step : flow.steps) {
            const char* method = nullptr;
            for (auto m : methods)
                if (is_effect_module_api(ctx.c, step.callee, "Effect", m)) { method = m; break; }
            if (method && has_gen) {
                Str callee_text = ctx.sf->text().sub(error_start(ctx.sf, step.callee), error_end(ctx.sf, step.callee));
                bool nested = nearest_fn && nearest_fn != gen;
                Str msg;
                i32 code = 0;
                if (nested) {
                    msg = Str("`") + callee_text +
                          "` is called inside an Effect with a separate services invocation. In this context, child "
                          "Effects run with the surrounding services, which can be accessed through `Effect.context` "
                          "and `Effect." + sstr(method) + "With`. effect(runEffectInsideEffect)";
                    code = 377074;
                } else {
                    msg = Str("`") + callee_text +
                          "` is called inside an existing Effect context. Here, the inner Effect can be used "
                          "directly. effect(runEffectInsideEffect)";
                    code = 377024;
                }
                add_hit(ctx, step.callee, msg, code);
            }
            if (platform_run_main_ref(ctx.c, step.callee) && inside_effect_context_ancestor(flow.node)) {
                Str callee_text = ctx.sf->text().sub(error_start(ctx.sf, step.callee), error_end(ctx.sf, step.callee));
                Str msg = Str("`") + callee_text +
                          "` is called inside an existing Effect context and starts a separate root runtime that the "
                          "surrounding Effect does not own. Return the Effect instead and call `" + callee_text +
                          "` once at the application entry point. effect(runEffectInsideEffect)";
                add_hit(ctx, step.callee, msg, 377160);
            }
        }
    }
}

static bool effect_succeed_undefined_subject(RuleContext& ctx, Ast::Node* node) {
    node = skip_parens(node);
    if (!node) return false;
    if (node->kind == Ast::KindIdentifier)
        return node->text() == "undefined" && is_stable_expression_at(ctx.c, node, node);
    if (node->kind == Ast::KindVoidExpression) {
        auto op = skip_parens(node->as_void_expression()->expression);
        return op && op->kind == Ast::KindNumericLiteral && op->text() == "0";
    }
    return false;
}
static const char* effect_succeed_constant_member(RuleContext& ctx, Checker::Type* t) {
    EffectParts parts{};
    if (!strict_effect_type(ctx.c, t, parts) || !parts.a) return "";
    if (is_void_type(parts.a)) return "void";
    if (is_undefined_type(parts.a)) return is_effect_v4(ctx.c) ? "undefined" : "void";
    return "";
}
static void run_effect_succeed_constant(RuleContext& ctx, bool want_undefined) {
    auto flows = pflow_build_flows(ctx.c, ctx.sf);
    for (auto& flow : flows) {
        if (!len(flow.steps)) continue;
        if (!effect_succeed_undefined_subject(ctx, flow.subject)) continue;
        auto& step = flow.steps[0];
        if (len(step.args) != 0) continue;
        if (!is_effect_module_api(ctx.c, step.callee, "Effect", "succeed")) continue;
        const char* member = effect_succeed_constant_member(ctx, pflow_step_out_type(ctx.c, step));
        if (!member[0]) continue;
        if (want_undefined != (strcmp(member, "undefined") == 0)) continue;
        if (want_undefined) {
            add_hit(ctx, step.callee,
                    "`Effect.undefined` represents the same outcome as `Effect.succeed(undefined)` or "
                    "`Effect.succeed(void 0)`. effect(effectSucceedWithUndefined)",
                    377162);
        } else {
            add_hit(ctx, step.callee,
                    "`Effect.void` represents the same outcome as `Effect.succeed(undefined)` or "
                    "`Effect.succeed(void 0)`. effect(effectSucceedWithVoid)",
                    377016);
        }
    }
}
static void rule_effectSucceedWithVoid(RuleContext& ctx) { run_effect_succeed_constant(ctx, false); }
static void rule_effectSucceedWithUndefined(RuleContext& ctx) { run_effect_succeed_constant(ctx, true); }

static bool run_of_exit_runner(Checker::Checker* c, Ast::Node* callee, Ast::Node*& target, const char*& runner,
                               const char*& replacement) {
    if (!callee) return false;
    target = callee;
    if (callee->kind == Ast::KindCallExpression) target = callee->as_call_expression()->expression;
    static const char* pairs[][2] = {
        {"runPromise", "runPromiseExit"},
        {"runPromiseWith", "runPromiseExitWith"},
    };
    for (auto& p : pairs) {
        if (!is_effect_module_api(c, target, "Effect", p[0])) continue;
        runner = p[0];
        replacement = p[1];
        return true;
    }
    return false;
}
static void rule_runOfExitToRunExit(RuleContext& ctx) {
    auto flows = pflow_build_flows(ctx.c, ctx.sf);
    for (auto& flow : flows) {
        for (int i = 0; i + 1 < len(flow.steps); ++i) {
            auto& exit_step = flow.steps[i];
            if (len(exit_step.args) != 0 || !is_effect_module_api(ctx.c, exit_step.callee, "Effect", "exit")) continue;
            Ast::Node* target = nullptr;
            const char *runner = nullptr, *replacement = nullptr;
            if (!run_of_exit_runner(ctx.c, flow.steps[i + 1].callee, target, runner, replacement)) continue;
            Str msg = Str("`Effect.") + sstr(runner) + "` of `Effect.exit` re-implements `Effect." +
                      sstr(replacement) + "`. Use the dedicated Exit runner directly. effect(runOfExitToRunExit)";
            add_hit(ctx, target, msg, 377123);
        }
    }
}
static bool catch_die_identity_handler(RuleContext& ctx, Slice<PFlow>& flows, Ast::Node* arg, Ast::Node*& handler) {
    auto h = skip_parens(arg);
    if (!h) return false;
    LazyFn lazy{};
    if (!parse_lazy_fn(h, LZ_ATMOST1 | LZ_ATLEAST1, lazy)) {
        handler = h;
        return true;
    }
    if (len(lazy.params) != 1) return false;
    auto p = lazy.params[0];
    if (!p || p->kind != Ast::KindParameter || Ast::is_this_parameter(p)) return false;
    auto pd = p->as_parameter_declaration();
    if (pd->dot_dot_dot_token || pd->initializer || pd->question_token) return false;
    if (!pd->name() || pd->name()->kind != Ast::KindIdentifier) return false;
    auto sym = ctx.c->get_symbol_at_location(pd->name());
    if (!sym) return false;
    auto expr = skip_parens(lazy.expr);
    PFlow* flow = nullptr;
    for (auto& candidate : flows)
        if (candidate.node == expr && (!flow || len(candidate.steps) > len(flow->steps))) flow = &candidate;
    if (!flow || len(flow->steps) != 1) return false;
    auto& step = flow->steps[0];
    if (len(step.args) != 0) return false;
    auto subj = skip_parens(flow->subject);
    if (!subj || subj->kind != Ast::KindIdentifier) return false;
    if (!same_symbol(ctx.c, ctx.c->get_symbol_at_location(subj), sym)) return false;
    handler = skip_parens(step.callee);
    return handler != nullptr;
}
static void rule_catchDieToOrDie(RuleContext& ctx) {
    auto flows = pflow_build_flows(ctx.c, ctx.sf);
    const char* method = is_effect_v4(ctx.c) ? "catch" : "catchAll";
    for (auto& flow : flows) {
        for (int i = 0; i < len(flow.steps); ++i) {
            auto& step = flow.steps[i];
            if (len(step.args) != 1 || !is_effect_module_api(ctx.c, step.callee, "Effect", method)) continue;
            Ast::Node* handler = nullptr;
            if (!catch_die_identity_handler(ctx, flows, step.args[0], handler)) continue;
            if (!is_effect_module_api(ctx.c, handler, "Effect", "die")) continue;
            Checker::Type* input_type = nullptr;
            if (i == 0) input_type = flow.subject_type ? flow.subject_type : type_at_node(ctx.c, flow.subject);
            else input_type = pflow_step_out_type(ctx.c, flow.steps[i - 1]);
            EffectParts input{};
            if (!strict_effect_type(ctx.c, input_type, input) || !input.e || is_never_type(input.e)) continue;
            Str msg = Str("`Effect.orDie` expresses escalating every typed failure into a defect more directly than "
                          "`Effect.") + sstr(method) +
                      "` with an identity-forwarding `Effect.die` handler. effect(catchDieToOrDie)";
            add_hit(ctx, step.callee, msg, 377115);
        }
    }
}

static bool exit_tag_failure_value(Str tag, bool& is_failure) {
    if (tag == "Failure") { is_failure = true; return true; }
    if (tag == "Success") { is_failure = false; return true; }
    return false;
}
static bool exit_dispatch_tag_value(Checker::Checker* c, PDCondition& condition, bool& is_failure) {
    auto value = pen_unwrap_dispatch(condition.tag_value);
    if (!value || value->kind != Ast::KindStringLiteral) return false;
    return exit_tag_failure_value(value->text(), is_failure);
}
static bool decode_on_exit_failure_predicate(RuleContext& ctx, Slice<PFlow>& flows, Ast::Node* node,
                                             Ast::Symbol* param_sym, bool negated, bool& is_failure) {
    auto pred = pen_unwrap_dispatch(node);
    if (!pred) return false;
    if (pred->kind == Ast::KindPrefixUnaryExpression) {
        auto unary = pred->as_prefix_unary_expression();
        if (unary->operator_ != Ast::KindExclamationToken) return false;
        return decode_on_exit_failure_predicate(ctx, flows, unary->operand, param_sym, !negated, is_failure);
    }
    if (pred->kind == Ast::KindBinaryExpression) {
        auto binary = pred->as_binary_expression();
        if (binary->operator_token->kind != Ast::KindEqualsEqualsEqualsToken) return false;
        auto right = pen_unwrap_dispatch(binary->right);
        if (right && right->kind == Ast::KindTrueKeyword)
            return decode_on_exit_failure_predicate(ctx, flows, binary->left, param_sym, negated, is_failure);
        if (right && right->kind == Ast::KindFalseKeyword)
            return decode_on_exit_failure_predicate(ctx, flows, binary->left, param_sym, !negated, is_failure);
        Ast::Node *subject = nullptr, *value = nullptr;
        if (!pen_parse_tag_match(ctx.c, pred, subject, value)) return false;
        value = pen_unwrap_dispatch(value);
        if (!value || !pen_is_bare_parameter_tag_reference(ctx.c, subject, param_sym)) return false;
        bool failure = false;
        PDCondition condition{};
        condition.kind = PD_Predicate;
        condition.subject = pred;
        condition.tag_subject = subject;
        condition.tag_value = value;
        if (!exit_dispatch_tag_value(ctx.c, condition, failure)) return false;
        is_failure = failure != negated;
        return true;
    }
    if (pred->kind == Ast::KindCallExpression) {
        PFlow* flow = nullptr;
        for (auto& candidate : flows)
            if (candidate.node == pred && (!flow || len(candidate.steps) > len(flow->steps))) flow = &candidate;
        if (!flow || len(flow->steps) != 1 || len(flow->steps[0].args) != 0) return false;
        auto subj = pen_unwrap_dispatch(flow->subject);
        if (!subj || !pen_is_bare_parameter_tag_reference(ctx.c, subj, param_sym)) return false;
        bool failure = false;
        if (is_effect_module_api(ctx.c, flow->steps[0].callee, "Exit", "isFailure")) failure = true;
        else if (is_effect_module_api(ctx.c, flow->steps[0].callee, "Exit", "isSuccess")) failure = false;
        else return false;
        is_failure = failure != negated;
        return true;
    }
    return false;
}
static bool analyze_on_exit_failure_callback(RuleContext& ctx, Slice<PFlow>& flows, Ast::Node* callback) {
    callback = pen_unwrap_dispatch(callback);
    if (!callback || (callback->kind != Ast::KindArrowFunction && callback->kind != Ast::KindFunctionExpression))
        return false;
    if (Ast::combined_modifier_flags(callback) & Ast::ModifierFlagsAsync) return false;
    if (callback->kind == Ast::KindFunctionExpression && callback->as_function_expression()->asterisk_token)
        return false;
    PDParsed parsed{};
    if (!pen_parse_returning_dispatch(ctx.c, callback, parsed, true)) return false;
    if (len(parsed.params) != 1) return false;
    auto param = parsed.params[0];
    if (!param || param->kind != Ast::KindParameter || Ast::is_this_parameter(param)) return false;
    auto pd = param->as_parameter_declaration();
    if (pd->dot_dot_dot_token || pd->initializer || pd->question_token || !pd->name() ||
        pd->name()->kind != Ast::KindIdentifier)
        return false;
    auto param_sym = ctx.c->get_symbol_at_location(pd->name());
    if (!param_sym || ctx.c->is_symbol_assigned(param_sym)) return false;
    if (len(parsed.dispatch.branches) != 1 || !parsed.dispatch.fallback) return false;
    auto& branch = parsed.dispatch.branches[0];
    bool failure_when_true = false;
    if (branch.condition.kind == PD_SwitchCase) {
        if (!pen_is_bare_parameter_tag_reference(ctx.c, branch.condition.tag_subject, param_sym)) return false;
        if (!exit_dispatch_tag_value(ctx.c, branch.condition, failure_when_true)) return false;
    } else {
        if (!decode_on_exit_failure_predicate(ctx, flows, branch.condition.subject, param_sym, false,
                                              failure_when_true))
            return false;
    }
    auto noop = failure_when_true ? parsed.dispatch.fallback : branch.result;
    return is_effect_void_reference(ctx.c, noop);
}
static void rule_onExitFailureToOnError(RuleContext& ctx) {
    auto flows = pflow_build_flows(ctx.c, ctx.sf);
    for (auto& flow : flows) {
        for (auto& step : flow.steps) {
            if (len(step.args) != 1 || !is_effect_module_api(ctx.c, step.callee, "Effect", "onExit")) continue;
            auto callback = skip_parens(step.args[0]);
            if (!callback || (callback->kind != Ast::KindArrowFunction &&
                              callback->kind != Ast::KindFunctionExpression))
                continue;
            if (!analyze_on_exit_failure_callback(ctx, flows, callback)) continue;
            add_hit(ctx, step.callee,
                    "Effect.onError expresses this failure-only Effect.onExit callback more directly. "
                    "effect(onExitFailureToOnError)",
                    377184);
        }
    }
}

static Ast::Node* provide_application_node(PFlowStep& step) {
    auto callee = step.callee;
    if (!callee) return nullptr;
    auto parent = callee->parent;
    if (!parent || parent->kind != Ast::KindCallExpression) return nullptr;
    if (parent->as_call_expression()->expression != callee) return nullptr;
    return parent;
}
static bool strict_provide_entry_runner(RuleContext& ctx, Ast::Node* callee) {
    static const char* runners[] = {"runPromise", "runSync", "runFork", "runPromiseExit", "runSyncExit",
                                    "runCallback"};
    for (auto name : runners)
        if (is_effect_module_api(ctx.c, callee, "Effect", name)) return true;
    return platform_run_main_ref(ctx.c, callee);
}
static void rule_strictEffectProvide(RuleContext& ctx) {
    auto flows = pflow_build_flows(ctx.c, ctx.sf);
    for (auto& flow : flows) {
        for (int i = 0; i < len(flow.steps); ++i) {
            auto& step = flow.steps[i];
            if (!len(step.args) || !is_effect_module_api(ctx.c, step.callee, "Effect", "provide")) continue;
            bool has_layer = false;
            for (auto arg : step.args) {
                auto t = type_at_node(ctx.c, arg);
                LayerParts parts{};
                if (t && layer_type(ctx.c, t, parts)) { has_layer = true; break; }
            }
            if (!has_layer) continue;
            if (i + 1 < len(flow.steps) && strict_provide_entry_runner(ctx, flow.steps[i + 1].callee)) continue;
            auto location = provide_application_node(step);
            if (!location) continue;
            add_hit(ctx, location,
                    "Effect.provide with a Layer should only be used at application entry points. If this is an "
                    "entry point, you can safely disable this diagnostic. Otherwise, using Effect.provide may break "
                    "scope lifetimes. Compose all layers at your entry point and provide them at once. "
                    "effect(strictEffectProvide)",
                    377032);
        }
    }
}

static bool conditional_refail_expression(RuleContext& ctx, Ast::Node* expr, Ast::Symbol* param_sym,
                                           const char* fail_method) {
    expr = skip_parens(expr);
    if (!expr || expr->kind != Ast::KindCallExpression) return false;
    auto call = expr->as_call_expression();
    auto args = call->arguments ? Slice<Ast::Node*>(call->arguments->nodes) : Slice<Ast::Node*>{};
    if (len(args) != 1 || !is_effect_module_api(ctx.c, call->expression, "Effect", fail_method)) return false;
    auto argument = skip_parens(args[0]);
    if (!argument || argument->kind != Ast::KindIdentifier) return false;
    return same_symbol(ctx.c, ctx.c->get_symbol_at_location(argument), param_sym);
}
static bool conditional_refail_predicate(RuleContext& ctx, Ast::Node* node, Ast::Symbol* param_sym) {
    auto n = pen_unwrap_dispatch(node);
    if (!n) return false;
    switch (n->kind) {
        case Ast::KindCallExpression:
        case Ast::KindPropertyAccessExpression:
        case Ast::KindElementAccessExpression:
        case Ast::KindTypeOfExpression:
            return node_references_symbol(ctx.c, n, param_sym);
        case Ast::KindPrefixUnaryExpression: {
            auto prefix = n->as_prefix_unary_expression();
            return prefix->operator_ == Ast::KindExclamationToken &&
                   conditional_refail_predicate(ctx, prefix->operand, param_sym);
        }
        case Ast::KindBinaryExpression: {
            auto binary = n->as_binary_expression();
            auto op = binary->operator_token->kind;
            if (op == Ast::KindAmpersandAmpersandToken || op == Ast::KindBarBarToken)
                return conditional_refail_predicate(ctx, binary->left, param_sym) ||
                       conditional_refail_predicate(ctx, binary->right, param_sym);
            if (op == Ast::KindInstanceOfKeyword)
                return node_references_symbol(ctx.c, binary->left, param_sym);
            if (op == Ast::KindInKeyword)
                return node_references_symbol(ctx.c, binary->right, param_sym);
            if (op == Ast::KindEqualsEqualsToken || op == Ast::KindEqualsEqualsEqualsToken ||
                op == Ast::KindExclamationEqualsToken || op == Ast::KindExclamationEqualsEqualsToken ||
                op == Ast::KindLessThanToken || op == Ast::KindLessThanEqualsToken ||
                op == Ast::KindGreaterThanToken || op == Ast::KindGreaterThanEqualsToken)
                return node_references_symbol(ctx.c, n, param_sym);
            return false;
        }
        default: return false;
    }
}
static bool analyze_conditional_refail_handler(RuleContext& ctx, Ast::Node* handler, const char* method,
                                               const char* fail_method) {
    PDParsed parsed{};
    if (!pen_parse_returning_dispatch(ctx.c, handler, parsed)) return false;
    if (len(parsed.params) != 1 || len(parsed.dispatch.branches) != 1 || !parsed.dispatch.fallback) return false;
    auto param = parsed.params[0];
    if (!param || param->kind != Ast::KindParameter || Ast::is_this_parameter(param)) return false;
    auto pd = param->as_parameter_declaration();
    if (pd->dot_dot_dot_token || pd->initializer || pd->question_token || !pd->name() ||
        pd->name()->kind != Ast::KindIdentifier)
        return false;
    auto param_sym = ctx.c->get_symbol_at_location(pd->name());
    if (!param_sym || ctx.c->is_symbol_assigned(param_sym)) return false;
    auto& branch = parsed.dispatch.branches[0];
    auto fallback = parsed.dispatch.fallback;
    Ast::Node* tag_subject = nullptr;
    if (pen_result_dispatch_common_tag_subject(ctx.c, parsed.dispatch, tag_subject) &&
        branch.condition.tag_value &&
        pen_is_bare_parameter_tag_reference(ctx.c, tag_subject, param_sym)) {
        bool branch_refails = conditional_refail_expression(ctx, branch.result, param_sym, fail_method);
        bool fallback_refails = conditional_refail_expression(ctx, fallback, param_sym, fail_method);
        if (branch_refails == fallback_refails) return false;
        auto recovery = branch_refails ? fallback : branch.result;
        if (strcmp(method, "catch") == 0 && pen_is_bare_parameter_tag_reference(ctx.c, tag_subject, param_sym))
            return false;
        return pen_is_effect_expression(ctx.c, recovery);
    }
    if (!conditional_refail_predicate(ctx, branch.condition.subject, param_sym)) return false;
    bool true_refails = conditional_refail_expression(ctx, branch.result, param_sym, fail_method);
    bool false_refails = conditional_refail_expression(ctx, fallback, param_sym, fail_method);
    if (true_refails == false_refails) return false;
    auto recovery = true_refails ? fallback : branch.result;
    return pen_is_effect_expression(ctx.c, recovery);
}
static void rule_catchConditionalRefailToCatchIf(RuleContext& ctx) {
    if (!is_effect_v4(ctx.c)) return;
    auto flows = pflow_build_flows(ctx.c, ctx.sf);
    for (auto& flow : flows) {
        for (int i = 0; i < len(flow.steps); ++i) {
            auto& step = flow.steps[i];
            if (len(step.args) != 1) continue;
            const char *method = nullptr, *fail_method = nullptr, *preferred = nullptr;
            if (is_effect_module_api(ctx.c, step.callee, "Effect", "catch")) {
                method = "catch"; fail_method = "fail"; preferred = "catchIf";
            } else if (is_effect_module_api(ctx.c, step.callee, "Effect", "catchCause")) {
                method = "catchCause"; fail_method = "failCause"; preferred = "catchCauseIf";
            } else continue;
            Checker::Type* input_type = i == 0 ? (flow.subject_type ? flow.subject_type : type_at_node(ctx.c, flow.subject))
                                               : pflow_step_out_type(ctx.c, flow.steps[i - 1]);
            EffectParts input{};
            if (!strict_effect_type(ctx.c, input_type, input)) continue;
            if (!analyze_conditional_refail_handler(ctx, step.args[0], method, fail_method)) continue;
            Str msg = Str("`Effect.") + sstr(preferred) +
                      "` expresses selective recovery more directly than `Effect." + sstr(method) +
                      "` with a conditional `Effect." + sstr(fail_method) +
                      "` passthrough. effect(catchConditionalRefailToCatchIf)";
            add_hit(ctx, step.callee, msg, 377116);
        }
    }
}

static PFlow* catch_refail_find_flow(Slice<PFlow>& flows, Ast::Node* node) {
    node = skip_parens(node);
    if (!node) return nullptr;
    PFlow* best = nullptr;
    for (auto& flow : flows)
        if (flow.node == node && (!best || len(flow.steps) > len(best->steps))) best = &flow;
    return best;
}
static bool catch_handler_refails_original_error(RuleContext& ctx, Slice<PFlow>& flows, Ast::Node* handler) {
    LazyFn lazy{};
    if (!parse_lazy_fn(handler, LZ_ATMOST1 | LZ_ATLEAST1, lazy)) return false;
    auto param = lazy.params[0];
    if (!param || param->kind != Ast::KindParameter || Ast::is_this_parameter(param)) return false;
    auto pd = param->as_parameter_declaration();
    if (pd->dot_dot_dot_token || pd->initializer || pd->question_token || !pd->name() ||
        pd->name()->kind != Ast::KindIdentifier)
        return false;
    auto error_symbol = ctx.c->get_symbol_at_location(pd->name());
    if (!error_symbol || ctx.c->is_symbol_assigned(error_symbol)) return false;
    PFlow* flow = catch_refail_find_flow(flows, lazy.expr);
    if (!flow || !len(flow->steps)) return false;
    int last = len(flow->steps) - 1;
    auto& step = flow->steps[last];
    if (len(step.args) != 1) return false;
    Checker::Type* input_type = last == 0 ? (flow->subject_type ? flow->subject_type : type_at_node(ctx.c, flow->subject))
                                          : pflow_step_out_type(ctx.c, flow->steps[last - 1]);
    EffectParts input{};
    if (!strict_effect_type(ctx.c, input_type, input)) return false;
    Ast::Node* refail = step.args[0];
    bool and_then = is_effect_module_api(ctx.c, step.callee, "Effect", "andThen");
    bool flat_map = is_effect_module_api(ctx.c, step.callee, "Effect", "flatMap");
    if (!and_then && !flat_map) return false;
    LazyFn thunk{};
    if (parse_lazy_fn(refail, LZ_THUNK, thunk)) refail = thunk.expr;
    else if (flat_map) return false;
    PFlow* inner = catch_refail_find_flow(flows, refail);
    if (!inner || len(inner->steps) != 1 || len(inner->steps[0].args) != 0) return false;
    auto subj = skip_parens(inner->subject);
    if (!subj || subj->kind != Ast::KindIdentifier ||
        !same_symbol(ctx.c, ctx.c->get_symbol_at_location(subj), error_symbol))
        return false;
    return is_effect_module_api(ctx.c, inner->steps[0].callee, "Effect", "fail");
}
static void rule_catchRefailToTapError(RuleContext& ctx) {
    if (!is_effect_v4(ctx.c)) return;
    auto flows = pflow_build_flows(ctx.c, ctx.sf);
    for (auto& flow : flows) {
        for (int i = 0; i < len(flow.steps); ++i) {
            auto& step = flow.steps[i];
            if (len(step.args) != 1 || !is_effect_module_api(ctx.c, step.callee, "Effect", "catch")) continue;
            Checker::Type* input_type = i == 0 ? (flow.subject_type ? flow.subject_type : type_at_node(ctx.c, flow.subject))
                                               : pflow_step_out_type(ctx.c, flow.steps[i - 1]);
            EffectParts input{};
            if (!strict_effect_type(ctx.c, input_type, input) || !input.e || is_never_type(input.e)) continue;
            if (!catch_handler_refails_original_error(ctx, flows, step.args[0])) continue;
            add_hit(ctx, step.callee,
                    "Use Effect.tapError to observe the error and preserve the original failure without having to "
                    "re-fail it. effect(catchRefailToTapError)",
                    377133);
        }
    }
}

static void rule_missedPipeableOpportunity(RuleContext& ctx) {
    int min_arg_count = 2;
    if (ctx.opts && ctx.opts->pipeable_min_arg_count > 0) min_arg_count = ctx.opts->pipeable_min_arg_count;
    auto flows = pflow_build_flows(ctx.c, ctx.sf);
    for (auto& flow : flows) {
        if (len(flow.steps) < min_arg_count) continue;
        Ast::Node* reported_node = nullptr;
        int reported_count = pflow_reportable_transformation_count(ctx.c, flow, reported_node);
        if (!reported_node) continue;
        auto runs = pflow_safely_pipeable_runs(ctx.c, flow);
        for (int first = 0; first <= reported_count; ++first) {
            auto run = runs[first];
            if (run.call_count < min_arg_count) continue;
            if (!pflow_pipe_accepts_steps_at_index(ctx.c, flow, first, run.length)) continue;
            if (pflow_transformation_narrows_input(ctx.c, flow, first)) continue;
            auto input = pflow_transformation_input_node(flow, first);
            Str subject_text{};
            if (input) {
                int start = error_start(ctx.sf, input);
                int end = input->end();
                subject_text = Strings::trim_space(ctx.sf->text().sub(start, end));
            }
            Strings::Builder b;
            b.write_string(sstr("This nested call structure has a pipeable form. `"));
            b.write_string(subject_text);
            b.write_string(sstr(".pipe(...)` represents the same call sequence in pipe style and may be easier to read. "
                                "effect(missedPipeableOpportunity)"));
            add_hit(ctx, reported_node, copy_str(b.view()), 377050);
            break;
        }
    }
}

// ---------------------------------------------------------------------------
// preferEffectNumber: native port of the upstream numeric-rewrite analysis.

enum PenShape {
    PEN_Clamp, PEN_Round, PEN_SumAll, PEN_MultiplyAll, PEN_Increment, PEN_Decrement,
    PEN_Order, PEN_Between, PEN_Divide, PEN_UnchangedStep, PEN_ExtremeMin, PEN_ExtremeMax, PEN_Parse,
};
struct PenMatch {
    PenShape shape{};
    Ast::Node* node{};
};
struct PenPrecision {
    bool is_constant{};
    int digits{};
    Ast::Node* exponent{};
};

static double pen_parse_literal(Ast::Node* node) {
    if (!node || node->kind != Ast::KindNumericLiteral) return Math::nan();
    return JsNum::from_string(node->text());
}
static bool pen_numeric_literal_value(Ast::Node* node, double& out) {
    node = skip_parens(node);
    if (!node) return false;
    double sign = 1.0;
    if (node->kind == Ast::KindPrefixUnaryExpression) {
        auto p = node->as_prefix_unary_expression();
        if (p->operator_ == Ast::KindMinusToken && p->operand) {
            sign = -1.0;
            node = skip_parens(p->operand);
        }
    }
    if (!node || node->kind != Ast::KindNumericLiteral) return false;
    double v = pen_parse_literal(node);
    if (Math::is_na_n(v)) return false;
    out = sign * v;
    return true;
}
static bool pen_unsigned_literal_is(Ast::Node* node, double want) {
    node = skip_parens(node);
    if (!node || node->kind != Ast::KindNumericLiteral) return false;
    double v = pen_parse_literal(node);
    return !Math::is_na_n(v) && v == want;
}
static bool pen_eval_number(Checker::Checker* c, Ast::Node* node, double& out, int depth) {
    if (!node || depth > 24) return false;
    node = skip_parens(node);
    if (!node) return false;
    double v = 0;
    if (node->kind == Ast::KindPropertyAccessExpression || node->kind == Ast::KindElementAccessExpression) {
        if (is_global_member(c, node, sstr("Number"), sstr("POSITIVE_INFINITY"))) { out = Math::inf(1); return true; }
        if (is_global_member(c, node, sstr("Number"), sstr("NEGATIVE_INFINITY"))) { out = Math::inf(-1); return true; }
        if (is_global_member(c, node, sstr("Number"), sstr("NaN"))) { out = Math::nan(); return true; }
        return false;
    }
    if (node->kind == Ast::KindNumericLiteral) {
        v = pen_parse_literal(node);
        if (Math::is_na_n(v)) return false;
        out = v;
        return true;
    }
    if (node->kind == Ast::KindPrefixUnaryExpression) {
        auto p = node->as_prefix_unary_expression();
        if (!pen_eval_number(c, p->operand, v, depth + 1)) return false;
        if (p->operator_ == Ast::KindMinusToken) { out = -v; return true; }
        if (p->operator_ == Ast::KindPlusToken) { out = v; return true; }
        return false;
    }
    if (node->kind == Ast::KindBinaryExpression) {
        auto b = node->as_binary_expression();
        double l = 0, r = 0;
        if (!pen_eval_number(c, b->left, l, depth + 1) || !pen_eval_number(c, b->right, r, depth + 1)) return false;
        switch (b->operator_token->kind) {
            case Ast::KindPlusToken: out = l + r; return true;
            case Ast::KindMinusToken: out = l - r; return true;
            case Ast::KindAsteriskToken: out = l * r; return true;
            case Ast::KindSlashToken: out = l / r; return true;
            case Ast::KindAsteriskAsteriskToken: out = JsNum::number_exponentiate(l, r); return true;
            default: return false;
        }
    }
    if (node->kind == Ast::KindIdentifier) {
        if (node->text() == "Infinity" && is_reference_to_global(c, node, sstr("Infinity"))) {
            out = Math::inf(1);
            return true;
        }
        if (node->text() == "NaN" && is_reference_to_global(c, node, sstr("NaN"))) {
            out = Math::nan();
            return true;
        }
        auto sym = c->get_symbol_at_location(node);
        if (!sym) return false;
        auto decl = sym->value_declaration();
        if (!decl || decl->kind != Ast::KindVariableDeclaration) return false;
        auto parent = decl->parent;
        if (!parent || parent->kind != Ast::KindVariableDeclarationList || !(parent->flags & Ast::NodeFlagsConst)) return false;
        auto init = decl->as_variable_declaration()->initializer;
        return pen_eval_number(c, init, out, depth + 1);
    }
    return false;
}
static bool pen_is_js(Ast::Node* node) { return node && Ast::is_in_js_file(node); }
static bool pen_number_like_type(Checker::Type* t) {
    if (!t) return false;
    if (t->flags_ & Checker::TypeFlagsNumberLike) return true;
    if (t->flags_ & Checker::TypeFlagsUnion) {
        auto members = t->types();
        if (!len(members)) return false;
        for (auto member : members)
            if (!(member->flags_ & Checker::TypeFlagsNumberLike)) return false;
        return true;
    }
    return false;
}
static bool pen_numeric_type(Checker::Type* t, Ast::Node* location, bool& untyped) {
    if (pen_is_js(location)) { untyped = true; return true; }
    if (!t) return false;
    if (t->flags_ & Checker::TypeFlagsAny) { untyped = true; return true; }
    return pen_number_like_type(t);
}
static bool pen_numeric_operand(Checker::Checker* c, Ast::Node* node, bool& untyped, bool& ok) {
    untyped = false;
    ok = false;
    if (!node) return false;
    if (pen_is_js(node)) { untyped = true; ok = true; return true; }
    auto t = type_at_node(c, node);
    ok = pen_numeric_type(t, node, untyped);
    return ok;
}
static bool pen_numeric_operands(Checker::Checker* c, std::initializer_list<Ast::Node*> operands, bool& untyped) {
    untyped = false;
    for (auto node : operands) {
        bool u = false, ok = false;
        pen_numeric_operand(c, node, u, ok);
        if (!ok) return false;
        untyped = untyped || u;
    }
    return true;
}
static bool pen_same_symbol(Checker::Checker* c, Ast::Symbol* a, Ast::Symbol* b) {
    return a && b && same_symbol(c, a, b);
}
static bool pen_refers_to_parameter(Checker::Checker* c, Ast::Node* node, Ast::Node* param) {
    node = skip_parens(node);
    if (!node || node->kind != Ast::KindIdentifier || !param || param->kind != Ast::KindParameter) return false;
    auto pd = param->as_parameter_declaration();
    if (!pd->name() || pd->name()->kind != Ast::KindIdentifier) return false;
    return pen_same_symbol(c, c->get_symbol_at_location(node), c->get_symbol_at_location(pd->name()));
}
static bool pen_plain_callback_param(Ast::Node* p) {
    if (!p || p->kind != Ast::KindParameter || Ast::is_this_parameter(p)) return false;
    auto pd = p->as_parameter_declaration();
    if (pd->dot_dot_dot_token || pd->initializer || pd->question_token) return false;
    return pd->name() && pd->name()->kind == Ast::KindIdentifier;
}
static bool pen_same_expression(Checker::Checker* c, Ast::Node* a, Ast::Node* b, int depth = 0) {
    if (depth > 40) return false;
    a = skip_parens(a);
    b = skip_parens(b);
    if (!a || !b || a->kind != b->kind) return false;
    switch (a->kind) {
        case Ast::KindIdentifier: return pen_same_symbol(c, c->get_symbol_at_location(a), c->get_symbol_at_location(b));
        case Ast::KindThisKeyword: return true;
        case Ast::KindNumericLiteral: {
            double av = 0, bv = 0;
            bool ao = pen_numeric_literal_value(a, av), bo = pen_numeric_literal_value(b, bv);
            return ao && bo && av == bv;
        }
        case Ast::KindPropertyAccessExpression: {
            auto ap = a->as_property_access_expression(), bp = b->as_property_access_expression();
            bool aq = ap->question_dot_token != nullptr, bq = bp->question_dot_token != nullptr;
            if (aq != bq || !ap->name() || !bp->name() || ap->name()->text() != bp->name()->text()) return false;
            return pen_same_expression(c, ap->expression, bp->expression, depth + 1);
        }
        case Ast::KindElementAccessExpression: {
            auto ae = a->as_element_access_expression(), be = b->as_element_access_expression();
            bool aq = ae->question_dot_token != nullptr, bq = be->question_dot_token != nullptr;
            if (aq != bq) return false;
            return pen_same_expression(c, ae->expression, be->expression, depth + 1) &&
                   pen_same_expression(c, ae->argument_expression, be->argument_expression, depth + 1);
        }
        case Ast::KindCallExpression: {
            auto ac = a->as_call_expression(), bc = b->as_call_expression();
            bool aq = ac->question_dot_token != nullptr, bq = bc->question_dot_token != nullptr;
            if (aq != bq || ac->type_arguments || bc->type_arguments) return false;
            auto aa = ac->arguments ? Slice<Ast::Node*>(ac->arguments->nodes) : Slice<Ast::Node*>{};
            auto ba = bc->arguments ? Slice<Ast::Node*>(bc->arguments->nodes) : Slice<Ast::Node*>{};
            if (len(aa) != len(ba) || !pen_same_expression(c, ac->expression, bc->expression, depth + 1)) return false;
            for (int i = 0; i < len(aa); ++i)
                if (!pen_same_expression(c, aa[i], ba[i], depth + 1)) return false;
            return true;
        }
        case Ast::KindBinaryExpression: {
            auto ab = a->as_binary_expression(), bb = b->as_binary_expression();
            return ab->operator_token->kind == bb->operator_token->kind &&
                   pen_same_expression(c, ab->left, bb->left, depth + 1) &&
                   pen_same_expression(c, ab->right, bb->right, depth + 1);
        }
        case Ast::KindPrefixUnaryExpression: {
            auto ap = a->as_prefix_unary_expression(), bp = b->as_prefix_unary_expression();
            return ap->operator_ == bp->operator_ &&
                   pen_same_expression(c, ap->operand, bp->operand, depth + 1);
        }
        default: return false;
    }
}
static PFlow* pen_flow_at(Slice<PFlow>& flows, Ast::Node* node) {
    node = skip_parens(node);
    if (!node) return nullptr;
    PFlow* best = nullptr;
    for (auto& flow : flows) {
        if (flow.node != node) continue;
        if (!best || len(flow.steps) > len(best->steps)) best = &flow;
    }
    return best;
}
static Ast::Node* pen_node_applying_steps_through(PFlow& flow, int index) {
    if (index + 1 < len(flow.steps)) {
        auto input = pflow_transformation_input_node(flow, index + 1);
        if (input) return input;
    }
    return flow.node;
}
static bool pen_empty_clamp_range(bool inner_is_max, Ast::Node* first, Ast::Node* second, Ast::Node* outer_bound) {
    double outer = 0;
    if (!pen_numeric_literal_value(outer_bound, outer)) return false;
    double a = 0, b = 0;
    bool ao = pen_numeric_literal_value(first, a), bo = pen_numeric_literal_value(second, b);
    if (ao == bo) return false;
    double inner = bo ? b : a;
    double minimum = outer, maximum = inner;
    if (inner_is_max) { minimum = inner; maximum = outer; }
    return minimum > maximum;
}
static bool pen_flow_num_min_max(Checker::Checker* c, PFlowStep& step, bool& is_max) {
    if (len(step.args) != 1) return false;
    if (is_effect_module_api(c, step.callee, "Number", "max")) { is_max = true; return true; }
    if (is_effect_module_api(c, step.callee, "Number", "min")) { is_max = false; return true; }
    return false;
}
static bool pen_global_fn(Checker::Checker* c, Ast::Node* node, const char* name) {
    return is_reference_to_global(c, skip_parens(node), sstr(name));
}
static bool pen_is_conversion(Checker::Checker* c, PFlowStep& step) {
    if (len(step.args) != 0) return false;
    return pen_global_fn(c, step.callee, "Number") || pen_global_fn(c, step.callee, "parseFloat") ||
           is_global_member(c, skip_parens(step.callee), sstr("Number"), sstr("parseFloat"));
}
static bool pen_is_nan_check(Checker::Checker* c, PFlowStep& step) {
    if (len(step.args) != 0) return false;
    return pen_global_fn(c, step.callee, "isNaN") ||
           is_global_member(c, skip_parens(step.callee), sstr("Number"), sstr("isNaN"));
}
static bool pen_is_parsed_const_subject(Checker::Checker* c, Slice<PFlow>& flows, Ast::Node* subject) {
    subject = skip_parens(subject);
    if (!subject || subject->kind != Ast::KindIdentifier) return false;
    auto sym = c->get_symbol_at_location(subject);
    if (!sym) return false;
    auto decl = sym->value_declaration();
    if (!decl || decl->kind != Ast::KindVariableDeclaration) return false;
    auto parent = decl->parent;
    if (!parent || parent->kind != Ast::KindVariableDeclarationList || !(parent->flags & Ast::NodeFlagsConst)) return false;
    auto init = decl->as_variable_declaration()->initializer;
    auto flow = pen_flow_at(flows, init);
    if (!flow || !len(flow->steps)) return false;
    return pen_is_conversion(c, flow->steps[len(flow->steps) - 1]);
}
static bool pen_power_of_ten(Checker::Checker* c, Ast::Node* node, PenPrecision& out) {
    node = skip_parens(node);
    if (!node) return false;
    Ast::Node* exponent = nullptr;
    if (node->kind == Ast::KindBinaryExpression) {
        auto b = node->as_binary_expression();
        if (b->operator_token->kind == Ast::KindAsteriskAsteriskToken) {
            double left = 0;
            if (pen_eval_number(c, b->left, left) && left == 10.0) exponent = b->right;
        }
    } else if (node->kind == Ast::KindCallExpression) {
        auto call = node->as_call_expression();
        auto args = call->arguments ? Slice<Ast::Node*>(call->arguments->nodes) : Slice<Ast::Node*>{};
        double first = 0;
        if (len(args) == 2 && is_global_member(c, skip_parens(call->expression), sstr("Math"), sstr("pow")) &&
            args[1]->kind != Ast::KindSpreadElement && pen_eval_number(c, args[0], first) && first == 10.0)
            exponent = args[1];
    }
    if (exponent) {
        double value = 0;
        if (pen_eval_number(c, exponent, value)) {
            if (value >= 1.0 && value <= 22.0 && value == Math::trunc(value)) {
                out = PenPrecision{true, int(value), nullptr};
                return true;
            }
            return false;
        }
        out = PenPrecision{false, 0, skip_parens(exponent)};
        return true;
    }
    double value = 0;
    if (!pen_eval_number(c, node, value)) return false;
    double power = 10.0;
    for (int n = 1; n <= 22; ++n) {
        if (value == power) { out = PenPrecision{true, n, nullptr}; return true; }
        power *= 10.0;
    }
    return false;
}
static bool pen_same_precision(Checker::Checker* c, PenPrecision& a, PenPrecision& b) {
    if (!a.is_constant && !b.is_constant) return pen_same_expression(c, a.exponent, b.exponent);
    return a.is_constant && b.is_constant && a.digits == b.digits;
}
static bool pen_sum_or_product_reduce(Checker::Checker* c, Ast::Node* start, Ast::Node* reducer, PenShape& shape) {
    Ast::Kind op{};
    reducer = skip_parens(reducer);
    if (is_effect_module_api(c, reducer, "Number", "sum")) {
        op = Ast::KindPlusToken;
    } else if (is_effect_module_api(c, reducer, "Number", "multiply")) {
        op = Ast::KindAsteriskToken;
    } else {
        LazyFn lazy{};
        if (!parse_lazy_fn(reducer, LZ_NONE, lazy) || len(lazy.params) != 2) return false;
        auto left = lazy.params[0], right = lazy.params[1];
        if (!pen_plain_callback_param(left) || !pen_plain_callback_param(right)) return false;
        auto body = skip_parens(lazy.expr);
        if (!body || body->kind != Ast::KindBinaryExpression) return false;
        auto binary = body->as_binary_expression();
        op = binary->operator_token->kind;
        if (op != Ast::KindPlusToken && op != Ast::KindAsteriskToken) return false;
        auto first = skip_parens(binary->left), second = skip_parens(binary->right);
        bool in_order = pen_refers_to_parameter(c, first, left) && pen_refers_to_parameter(c, second, right);
        bool swapped = pen_refers_to_parameter(c, first, right) && pen_refers_to_parameter(c, second, left);
        if (!in_order && !swapped) return false;
        for (auto param : {left, right}) {
            auto pd = param->as_parameter_declaration();
            bool u = false, ok = false;
            pen_numeric_operand(c, pd->name(), u, ok);
            if (!ok) return false;
        }
    }
    double value = 0;
    if (!pen_eval_number(c, start, value)) return false;
    if (op == Ast::KindPlusToken && value == 0.0 && !std::signbit(value)) { shape = PEN_SumAll; return true; }
    if (op == Ast::KindAsteriskToken && value == 1.0) { shape = PEN_MultiplyAll; return true; }
    return false;
}
static bool pen_step_shape(Checker::Checker* c, Ast::Node* body, Ast::Node* param, PenShape& shape) {
    body = skip_parens(body);
    if (!body) return false;
    if (body->kind == Ast::KindBinaryExpression) {
        auto b = body->as_binary_expression();
        if (!pen_refers_to_parameter(c, b->left, param) || !pen_unsigned_literal_is(b->right, 1.0)) return false;
        if (b->operator_token->kind == Ast::KindPlusToken) { shape = PEN_Increment; return true; }
        if (b->operator_token->kind == Ast::KindMinusToken || b->operator_token->kind == Ast::KindMinusEqualsToken) {
            shape = PEN_Decrement;
            return true;
        }
        return false;
    }
    if (body->kind == Ast::KindPrefixUnaryExpression) {
        auto p = body->as_prefix_unary_expression();
        if (!pen_refers_to_parameter(c, p->operand, param)) return false;
        if (p->operator_ == Ast::KindPlusPlusToken) { shape = PEN_Increment; return true; }
        if (p->operator_ == Ast::KindMinusMinusToken) { shape = PEN_Decrement; return true; }
        return false;
    }
    if (body->kind == Ast::KindPostfixUnaryExpression) {
        auto p = body->as_postfix_unary_expression();
        if (p->operator_ == Ast::KindPlusPlusToken && pen_refers_to_parameter(c, p->operand, param)) {
            shape = PEN_UnchangedStep;
            return true;
        }
    }
    return false;
}

struct PenAnalyzer {
    Checker::Checker* c{};
    Ast::SourceFile* sf{};
    Slice<PFlow> flows{};
    Slice<PenMatch> matches{};

    void add(PenShape shape, Ast::Node* node) {
        if (!node) return;
        for (auto& m : matches)
            if (m.shape == shape && m.node == node) return;
        matches.push(PenMatch{shape, node});
    }

    void match_num_clamp(PFlow& flow, int index, PFlowStep& step) {
        bool outer_is_max = false;
        if (!pen_flow_num_min_max(c, step, outer_is_max)) return;
        if (!len(step.args)) return;
        auto inner = pen_flow_at(flows, step.args[0]);
        if (!inner || len(inner->steps) != 1) return;
        bool inner_is_max = false;
        if (!pen_flow_num_min_max(c, inner->steps[0], inner_is_max) || inner_is_max == outer_is_max) return;
        auto first = pflow_transformation_input_node(*inner, 0);
        auto second = len(inner->steps[0].args) ? inner->steps[0].args[0] : nullptr;
        if (!first || !second) return;
        auto outer_bound = pflow_transformation_input_node(flow, index);
        if (!outer_bound) return;
        bool untyped = false;
        if (!pen_numeric_operands(c, {first, second}, untyped)) return;
        bool bound_untyped = false;
        auto input_type = type_at_node(c, outer_bound);
        if (!pen_numeric_type(input_type, outer_bound, bound_untyped)) return;
        if (pen_empty_clamp_range(inner_is_max, first, second, outer_bound)) return;
        add(PEN_Clamp, pen_node_applying_steps_through(flow, index));
    }

    void match_arr_reduce(PFlow& flow, int index, PFlowStep& step) {
        if (len(step.args) != 2) return;
        if (!is_effect_module_api(c, step.callee, "Array", "reduce")) return;
        PenShape shape{};
        if (!pen_sum_or_product_reduce(c, step.args[0], step.args[1], shape)) return;
        add(shape, pen_node_applying_steps_through(flow, index));
    }

    void match_callback(PFlow& flow, int index, PFlowStep& step, int arg_index, Ast::Node* callback,
                        bool is_step_subject) {
        callback = skip_parens(callback);
        if (!callback || (callback->kind != Ast::KindArrowFunction && callback->kind != Ast::KindFunctionExpression))
            return;
        LazyFn lazy{};
        if (!parse_lazy_fn(callback, LZ_NONE, lazy)) return;
        if (len(lazy.params) < 1 || len(lazy.params) > 2) return;
        for (auto p : lazy.params)
            if (!pen_plain_callback_param(p)) return;
        auto body = skip_parens(lazy.expr);
        PenShape shape{};
        bool descending = false;
        if (len(lazy.params) == 1) {
            if (!pen_step_shape(c, body, lazy.params[0], shape)) return;
        } else {
            if (!body || body->kind != Ast::KindBinaryExpression) return;
            auto binary = body->as_binary_expression();
            if (binary->operator_token->kind != Ast::KindMinusToken) return;
            auto left = lazy.params[0], right = lazy.params[1];
            bool in_order = pen_refers_to_parameter(c, binary->left, left) &&
                            pen_refers_to_parameter(c, binary->right, right);
            bool swapped = pen_refers_to_parameter(c, binary->left, right) &&
                           pen_refers_to_parameter(c, binary->right, left);
            if (!in_order && !swapped) return;
            descending = swapped;
            (void)descending;
            bool sort_api = is_native_method_reference(c, step.callee, "sort", NativeOwnerArray) ||
                            is_native_method_reference(c, step.callee, "toSorted", NativeOwnerArray) ||
                            is_effect_module_api(c, step.callee, "Array", "sort");
            if (!sort_api) return;
            shape = PEN_Order;
        }
        for (auto p : lazy.params) {
            auto pd = p->as_parameter_declaration();
            bool u = false, ok = false;
            pen_numeric_operand(c, pd->name(), u, ok);
            if (!ok) return;
        }
        (void)flow; (void)index; (void)step; (void)arg_index; (void)is_step_subject;
        add(shape, callback);
    }

    void match_callbacks(PFlow& flow, int index, PFlowStep& step) {
        for (int i = 0; i < len(step.args); ++i)
            match_callback(flow, index, step, i, step.args[i], false);
        if (index == 0 && step.kind == PF_Call && len(step.args) == 0)
            match_callback(flow, index, step, 0, flow.subject, true);
    }

    void match_parse(PFlow& flow) {
        bool matched = false;
        for (int i = 0; i + 1 < len(flow.steps); ++i) {
            if (pen_is_conversion(c, flow.steps[i]) && pen_is_nan_check(c, flow.steps[i + 1])) {
                matched = true;
                break;
            }
        }
        if (!matched && len(flow.steps) && pen_is_parsed_const_subject(c, flows, flow.subject) &&
            pen_is_nan_check(c, flow.steps[0]))
            matched = true;
        if (matched) add(PEN_Parse, flow.node);
    }

    void match_flows() {
        for (auto& flow : flows) {
            for (int i = 0; i < len(flow.steps); ++i) {
                match_num_clamp(flow, i, flow.steps[i]);
                match_arr_reduce(flow, i, flow.steps[i]);
                match_callbacks(flow, i, flow.steps[i]);
            }
            match_parse(flow);
        }
    }

    bool math_min_max(Ast::Node* node, Ast::Node*& out_call, bool& is_max) {
        auto n = skip_parens(node);
        if (!n || n->kind != Ast::KindCallExpression) return false;
        auto call = n->as_call_expression();
        if (is_global_member(c, skip_parens(call->expression), sstr("Math"), sstr("max"))) {
            out_call = n; is_max = true; return true;
        }
        if (is_global_member(c, skip_parens(call->expression), sstr("Math"), sstr("min"))) {
            out_call = n; is_max = false; return true;
        }
        return false;
    }

    void match_math_call(Ast::Node* node) {
        Ast::Node* outer = nullptr;
        bool outer_is_max = false;
        if (!math_min_max(node, outer, outer_is_max)) return;
        auto outer_args = outer->as_call_expression()->arguments
                              ? Slice<Ast::Node*>(outer->as_call_expression()->arguments->nodes)
                              : Slice<Ast::Node*>{};
        if (len(outer_args) == 1 && outer_args[0]->kind == Ast::KindSpreadElement) {
            add(outer_is_max ? PEN_ExtremeMax : PEN_ExtremeMin, outer);
            return;
        }
        if (len(outer_args) != 2 || outer_args[0]->kind == Ast::KindSpreadElement ||
            outer_args[1]->kind == Ast::KindSpreadElement)
            return;
        int inner_index = -1;
        Ast::Node* inner = nullptr;
        for (int i = 0; i < 2; ++i) {
            Ast::Node* candidate = nullptr;
            bool inner_is_max = false;
            if (!math_min_max(outer_args[i], candidate, inner_is_max)) continue;
            auto ca = candidate->as_call_expression()->arguments
                          ? Slice<Ast::Node*>(candidate->as_call_expression()->arguments->nodes)
                          : Slice<Ast::Node*>{};
            if (inner_is_max == outer_is_max || len(ca) != 2 || ca[0]->kind == Ast::KindSpreadElement ||
                ca[1]->kind == Ast::KindSpreadElement)
                continue;
            if (inner) return;
            inner_index = i;
            inner = candidate;
        }
        if (!inner) return;
        auto inner_args = inner->as_call_expression()->arguments->nodes;
        auto outer_bound = outer_args[1 - inner_index];
        if (pen_empty_clamp_range(!outer_is_max, inner_args[0], inner_args[1], outer_bound)) return;
        bool untyped = false;
        if (!pen_numeric_operands(c, {inner_args[0], inner_args[1], outer_bound}, untyped)) return;
        add(PEN_Clamp, outer);
    }

    void match_native_reduce(Ast::Node* node) {
        if (Ast::is_optional_chain(node)) return;
        auto call = node->as_call_expression();
        auto args = call->arguments ? Slice<Ast::Node*>(call->arguments->nodes) : Slice<Ast::Node*>{};
        if (len(args) != 2) return;
        auto callee = skip_parens(call->expression);
        if (!callee || callee->kind != Ast::KindPropertyAccessExpression) return;
        if (!is_native_method_reference(c, callee, "reduce", NativeOwnerArray)) return;
        PenShape shape{};
        if (!pen_sum_or_product_reduce(c, args[1], args[0], shape)) return;
        add(shape, node);
    }

    void match_round(Ast::Node* node) {
        auto binary = node->as_binary_expression();
        if (binary->operator_token->kind != Ast::KindSlashToken) return;
        auto rounded = skip_parens(binary->left);
        if (!rounded || rounded->kind != Ast::KindCallExpression) return;
        auto rc = rounded->as_call_expression();
        if (!is_global_member(c, skip_parens(rc->expression), sstr("Math"), sstr("round"))) return;
        auto rargs = rc->arguments ? Slice<Ast::Node*>(rc->arguments->nodes) : Slice<Ast::Node*>{};
        if (len(rargs) != 1) return;
        auto product = skip_parens(rargs[0]);
        if (!product || product->kind != Ast::KindBinaryExpression) return;
        auto factors = product->as_binary_expression();
        if (factors->operator_token->kind != Ast::KindAsteriskToken) return;
        PenPrecision divisor{};
        if (!pen_power_of_ten(c, binary->right, divisor)) return;
        Ast::Node* values[2] = {factors->left, factors->right};
        Ast::Node* scales[2] = {factors->right, factors->left};
        for (int i = 0; i < 2; ++i) {
            PenPrecision scale{};
            if (!pen_power_of_ten(c, scales[i], scale)) continue;
            if (!pen_same_precision(c, scale, divisor)) continue;
            bool untyped = false;
            bool ok = scale.is_constant
                          ? pen_numeric_operands(c, {values[i]}, untyped)
                          : pen_numeric_operands(c, {values[i], scale.exponent}, untyped);
            if (!ok) return;
            add(PEN_Round, node);
            return;
        }
    }

    struct RangeComparison { Ast::Node* low{}; Ast::Node* high{}; };
    bool normalized_comparison(Ast::Node* node, bool inclusive, RangeComparison& out) {
        node = skip_parens(node);
        if (!node || node->kind != Ast::KindBinaryExpression) return false;
        auto b = node->as_binary_expression();
        Ast::Kind lt = inclusive ? Ast::KindLessThanEqualsToken : Ast::KindLessThanToken;
        Ast::Kind gt = inclusive ? Ast::KindGreaterThanEqualsToken : Ast::KindGreaterThanToken;
        auto op = b->operator_token->kind;
        if (op == lt) { out = RangeComparison{b->left, b->right}; return true; }
        if (op == gt) { out = RangeComparison{b->right, b->left}; return true; }
        return false;
    }
    void match_between(Ast::Node* node) {
        auto binary = node->as_binary_expression();
        bool negated = false;
        if (binary->operator_token->kind == Ast::KindAmpersandAmpersandToken) negated = false;
        else if (binary->operator_token->kind == Ast::KindBarBarToken) negated = true;
        else return;
        RangeComparison first{}, second{};
        if (!normalized_comparison(binary->left, !negated, first) ||
            !normalized_comparison(binary->right, !negated, second))
            return;
        Ast::Node *value = nullptr, *minimum = nullptr, *maximum = nullptr;
        if (negated) {
            if (pen_same_expression(c, first.low, second.high)) {
                value = first.low; minimum = first.high; maximum = second.low;
            } else if (pen_same_expression(c, second.low, first.high)) {
                value = second.low; minimum = second.high; maximum = first.low;
            } else return;
        } else if (pen_same_expression(c, first.high, second.low)) {
            value = first.high; minimum = first.low; maximum = second.high;
        } else if (pen_same_expression(c, second.high, first.low)) {
            value = second.high; minimum = second.low; maximum = first.high;
        } else return;
        bool untyped = false;
        if (!pen_numeric_operands(c, {value, minimum, maximum}, untyped)) return;
        add(PEN_Between, node);
    }

    void match_divide(Ast::Node* node) {
        auto cond = node->as_conditional_expression();
        auto condition = skip_parens(cond->condition);
        if (!condition || condition->kind != Ast::KindBinaryExpression) return;
        auto check = condition->as_binary_expression();
        Ast::Node *division = nullptr, *fallback = nullptr;
        if (check->operator_token->kind == Ast::KindEqualsEqualsEqualsToken) {
            division = cond->when_false; fallback = cond->when_true;
        } else if (check->operator_token->kind == Ast::KindExclamationEqualsEqualsToken) {
            division = cond->when_true; fallback = cond->when_false;
        } else return;
        Ast::Node* divisor = nullptr;
        if (pen_unsigned_literal_is(check->right, 0.0)) divisor = check->left;
        else if (pen_unsigned_literal_is(check->left, 0.0)) divisor = check->right;
        else return;
        division = skip_parens(division);
        if (!division || division->kind != Ast::KindBinaryExpression) return;
        auto div = division->as_binary_expression();
        if (div->operator_token->kind != Ast::KindSlashToken ||
            !pen_same_expression(c, div->right, divisor))
            return;
        bool untyped = false;
        if (!pen_numeric_operands(c, {div->left, divisor}, untyped)) return;
        (void)fallback;
        add(PEN_Divide, node);
    }

    void match_expressions() {
        for (auto node : collect_nodes(sf)) {
            if (Ast::is_type_node(node)) continue;
            switch (node->kind) {
                case Ast::KindCallExpression:
                    match_math_call(node);
                    match_native_reduce(node);
                    break;
                case Ast::KindBinaryExpression:
                    match_round(node);
                    match_between(node);
                    break;
                case Ast::KindConditionalExpression:
                    match_divide(node);
                    break;
                default: break;
            }
        }
    }

    void analyze() {
        match_flows();
        match_expressions();
        Slices::sort_func(matches, [](const PenMatch& a, const PenMatch& b) {
            return error_start(sf, a.node) < error_start(sf, b.node);
        });
    }
};

static void rule_preferEffectNumber(RuleContext& ctx) {
    PenAnalyzer analyzer{};
    analyzer.c = ctx.c;
    analyzer.sf = ctx.sf;
    analyzer.flows = pflow_build_flows(ctx.c, ctx.sf);
    analyzer.analyze();
    for (auto& m : analyzer.matches) {
        const char* api = "";
        const char* native = "";
        const char* caveat = "";
        switch (m.shape) {
            case PEN_Clamp:
                api = "effect/Number.clamp";
                native = "nested min and max calls";
                caveat = "It takes the value and a { minimum, maximum } range; a NaN value is clamped to the minimum, while nested Math.min and Math.max return NaN.";
                break;
            case PEN_Round:
                api = "effect/Number.round";
                native = "Math.round(x * 10 ** n) / 10 ** n";
                caveat = "It scales by 10 ** precision the same way.";
                break;
            case PEN_SumAll:
                api = "effect/Number.sumAll";
                native = "a reduce that adds from 0";
                caveat = "Same result for numbers.";
                break;
            case PEN_MultiplyAll:
                api = "effect/Number.multiplyAll";
                native = "a reduce that multiplies from 1";
                caveat = "It returns 0 at the first 0, so a later NaN is ignored.";
                break;
            case PEN_Increment:
                api = "effect/Number.increment";
                native = "a callback that adds 1";
                caveat = "Same result for numbers.";
                break;
            case PEN_Decrement:
                api = "effect/Number.decrement";
                native = "a callback that subtracts 1";
                caveat = "Same result for numbers.";
                break;
            case PEN_Order:
                api = "effect/Number.Order";
                native = "a subtraction comparator";
                caveat = "Wrap it in Order.flip for descending order.";
                break;
            case PEN_Between:
                api = "effect/Number.between";
                native = "a range check";
                caveat = "A NaN minimum counts as satisfied, while a comparison with NaN is false.";
                break;
            case PEN_Divide:
                api = "effect/Number.divide";
                native = "a zero check before a division";
                caveat = "It returns an Option, None for a 0 divisor; Option.getOrElse supplies the fallback.";
                break;
            case PEN_UnchangedStep:
                api = "effect/Number.increment";
                native = "a callback returning n++";
                caveat = "n++ returns n before the increment, so the callback returns its input unchanged.";
                break;
            case PEN_ExtremeMax:
                api = "effect/Array.max with effect/Number.Order";
                native = "Math.max(...values)";
                caveat = "Spreading a large array can exceed the argument limit, and an empty array gives -Infinity.";
                break;
            case PEN_ExtremeMin:
                api = "effect/Array.min with effect/Number.Order";
                native = "Math.min(...values)";
                caveat = "Spreading a large array can exceed the argument limit, and an empty array gives Infinity.";
                break;
            case PEN_Parse:
                api = "effect/Number.parse";
                native = "a Number() or parseFloat conversion checked with isNaN";
                caveat = "It returns an Option, with None replacing NaN.";
                break;
        }
        Str msg = Str("Consider ") + sstr(api) + " instead of " + sstr(native) + ". " + sstr(caveat) +
                  " effect(preferEffectNumber)";
        add_hit(ctx, m.node, msg, 377230);
    }
}

static Str typed_schema_decoder_name(Checker::Checker* c, Ast::Node* callee, Str& unknown_out) {
    static const char* pairs[][2] = {
        {"decodeUnknownEffect", "decodeEffect"}, {"decodeUnknownSync", "decodeSync"},
        {"decodeUnknownExit", "decodeExit"},     {"decodeUnknownOption", "decodeOption"},
        {"decodeUnknownResult", "decodeResult"}, {"decodeUnknownPromise", "decodePromise"},
    };
    if (!callee) return {};
    for (auto& pr : pairs) {
        if (is_effect_module_api(c, callee, "Schema", pr[0]) || is_effect_module_api(c, callee, "SchemaParser", pr[0])) {
            unknown_out = sstr(pr[0]);
            return sstr(pr[1]);
        }
    }
    return {};
}
static bool ptd_schema_decoder_transformation(Checker::Checker* c, PFlowStep& st, Ast::Node*& callee,
                                              Ast::Node*& schema) {
    callee = nullptr;
    schema = nullptr;
    if (st.kind == PF_Pipe || st.kind == PF_Pipeable || st.kind == PF_DataFirst || st.kind == PF_DataLast) {
        if (len(st.args) > 0) {
            callee = st.callee;
            schema = st.args[0];
            return true;
        }
        return false;
    }
    if (st.kind == PF_Call || st.kind == PF_CallWithOptionals) {
        if (st.kind == PF_Call && len(st.args) > 0) {
            callee = st.callee;
            schema = st.args[0];
            return true;
        }
        if (st.callee && st.callee->kind == Ast::KindCallExpression) {
            auto factory = st.callee->as_call_expression();
            if (factory->arguments && len(factory->arguments->nodes) > 0) {
                callee = factory->expression;
                schema = factory->arguments->nodes[0];
                return true;
            }
        }
    }
    return false;
}
static void rule_preferTypedSchemaDecoder(RuleContext& ctx) {
    if (!is_effect_v4(ctx.c)) return;
    auto flows = pflow_build_flows(ctx.c, ctx.sf);
    for (auto& flow : flows) {
        bool effect_fn = false;
        for (auto& st : flow.steps)
            if (st.kind == PF_EffectFn) effect_fn = true;
        if (effect_fn) continue;
        for (int i = 0; i < len(flow.steps); ++i) {
            auto& st = flow.steps[i];
            Ast::Node* callee = nullptr;
            Ast::Node* schema = nullptr;
            if (!ptd_schema_decoder_transformation(ctx.c, st, callee, schema)) continue;
            Ast::Node* name_node = nullptr;
            if (callee && callee->kind == Ast::KindPropertyAccessExpression)
                name_node = callee->as_property_access_expression()->name();
            else if (callee && callee->kind == Ast::KindIdentifier)
                name_node = callee;
            if (!name_node) continue;
            Str unknown{};
            Str typed = typed_schema_decoder_name(ctx.c, callee, unknown);
            if (!typed.n) continue;
            SchemaParts sp{};
            if (!schema_types_at_location(ctx.c, schema, sp)) continue;
            Ast::Node* input_node = pflow_transformation_input_node(flow, i);
            Checker::Type* input_type = nullptr;
            if (i == 0)
                input_type = flow.subject_type ? flow.subject_type : type_at_node(ctx.c, flow.subject);
            else
                input_type = pflow_step_out_type(ctx.c, flow.steps[i - 1]);
            if (!input_type && input_node) input_type = type_at_node(ctx.c, input_node);
            if (!input_type) continue;
            if (input_type->flags() & (Checker::TypeFlagsAny | Checker::TypeFlagsUnknown)) continue;
            Collections::Set<Checker::Type*> seen{};
            if (contains_unresolved_type_variable(ctx.c, input_type, seen)) continue;
            auto assignable = input_type;
            if (input_node) {
                auto literal = skip_parens(input_node);
                if (literal && (literal->kind == Ast::KindObjectLiteralExpression ||
                                literal->kind == Ast::KindArrayLiteralExpression))
                    assignable =
                        ctx.c->check_expression_with_contextual_type(literal, sp.e, nullptr, Checker::CheckModeTypeOnly);
            }
            if (!assignable || !ctx.c->is_type_assignable_to(assignable, sp.e)) continue;
            Strings::Builder b;
            b.write_string(sstr("This input is already assignable to the schema's Encoded type. Use `"));
            b.write_string(typed);
            b.write_string(sstr("` to preserve compile-time type checking instead of discarding the input type through `"));
            b.write_string(unknown);
            b.write_string(sstr("`. effect(preferTypedSchemaDecoder)"));
            add_hit(ctx, name_node, copy_str(b.view()), 377112);
        }
    }
}

static bool is_effect_module_file(Ast::SourceFile* f, Str module) {
    if (!f) return false;
    EffectFileClass& entry = effect_file_class(f);
    return entry.effect_pkg && entry.module == module;
}
static Ast::Symbol* const_alias_target(Checker::Checker* c, Ast::Symbol* sym) {
    Ast::Symbol* seen[32];
    int nseen = 0;
    while (sym) {
        bool dup = false;
        for (int i = 0; i < nseen; ++i)
            if (seen[i] == sym) { dup = true; break; }
        if (dup) break;
        if (nseen < 32) seen[nseen++] = sym;
        auto decl = sym->value_declaration();
        if (!decl || decl->kind != Ast::KindVariableDeclaration || !decl->parent ||
            decl->parent->kind != Ast::KindVariableDeclarationList || !(decl->parent->flags & Ast::NodeFlagsConst))
            break;
        auto init = decl->as_variable_declaration()->initializer;
        if (!init) break;
        auto next = c->get_symbol_at_location(skip_parens(init));
        if (!next) break;
        next = alias_target_of(c, next);
        if (!next || next == sym) break;
        sym = next;
    }
    return sym;
}
static bool can_have_symbol_at_location(Ast::Kind kind) {
    switch (kind) {
        case Ast::KindSourceFile:
        case Ast::KindIdentifier:
        case Ast::KindPrivateIdentifier:
        case Ast::KindStringLiteral:
        case Ast::KindNumericLiteral:
        case Ast::KindBigIntLiteral:
        case Ast::KindNoSubstitutionTemplateLiteral:
        case Ast::KindComputedPropertyName:
        case Ast::KindPropertyAccessExpression:
        case Ast::KindElementAccessExpression:
        case Ast::KindQualifiedName:
        case Ast::KindThisKeyword:
        case Ast::KindThisType:
        case Ast::KindSuperKeyword:
        case Ast::KindConstructorKeyword:
        case Ast::KindDefaultKeyword:
        case Ast::KindFunctionKeyword:
        case Ast::KindEqualsGreaterThanToken:
        case Ast::KindClassKeyword:
        case Ast::KindImportType:
        case Ast::KindExportKeyword:
        case Ast::KindImportKeyword:
        case Ast::KindNewKeyword:
        case Ast::KindInstanceOfKeyword:
        case Ast::KindMetaProperty:
        case Ast::KindJsxNamespacedName: return true;
        default: return false;
    }
}
struct ReferenceSymbolEntry {
    u8 state{};
    Checker::Checker* owner{};
    Ast::Symbol* symbol{};
};
static thread_local HashMap<Ast::Node*, ReferenceSymbolEntry> g_reference_symbol;
static thread_local bool g_reference_symbol_ready;
static thread_local u64 g_reference_symbol_generation;
static void reset_reference_symbol_for_file() {
    if (g_reference_symbol_ready && g_reference_symbol != nullptr) clear(g_reference_symbol);
}
static Ast::Symbol* reference_symbol_at_node(Checker::Checker* c, Ast::Node* node) {
    if (!c || !node) return nullptr;
    u64 generation = g_shared_generation.load(std::memory_order_relaxed);
    if (!g_reference_symbol_ready || g_reference_symbol_generation != generation) {
        if (g_reference_symbol == nullptr) g_reference_symbol = make_map<Ast::Node*, ReferenceSymbolEntry>(256);
        else clear(g_reference_symbol);
        g_reference_symbol_ready = true;
        g_reference_symbol_generation = generation;
    }
    ReferenceSymbolEntry& entry = g_reference_symbol.ref(node);
    if (entry.state && entry.owner == c) {
        return entry.symbol;
    }
    entry.state = 1;
    entry.owner = c;
    if (!(node->flags & Ast::NodeFlagsJSDoc) && !can_have_symbol_at_location(node->kind)) return nullptr;
    Ast::Symbol* sym = c->get_symbol_at_location(node);
    if (!sym && node->kind == Ast::KindPropertyAccessExpression) {
        auto pa = node->as_property_access_expression();
        if (pa->name()) sym = c->get_symbol_at_location(pa->name());
    }
    sym = alias_target_of(c, sym);
    if (node->kind == Ast::KindIdentifier && !Ast::is_declaration_name(node)) sym = const_alias_target(c, sym);
    entry.symbol = sym;
    return sym;
}
static bool is_effect_api_ref(Checker::Checker* c, Ast::Node* node, const char* module, const char* api) {
    if (!node) return false;
    node = skip_parens(node);
    if (!node) return false;
    auto sym = reference_symbol_at_node(c, node);
    if (!sym || sym->name() != sstr(api)) return false;
    Str mod = sstr(module);
    for (auto d : sym->declarations())
        if (is_effect_module_file(Ast::get_source_file_of_node(d), mod)) return true;
    return false;
}
static bool is_result_api_ref(Checker::Checker* c, Ast::Node* node, const char* api) {
    return is_effect_api_ref(c, node, "Result", api);
}
static Ast::Node* object_literal_property_initializer(Ast::Node* node, const char* name) {
    if (!node) return nullptr;
    node = Ast::skip_outer_expressions(node, Ast::OEKAll);
    if (!node || node->kind != Ast::KindObjectLiteralExpression) return nullptr;
    Ast::Node* initializer = nullptr;
    for (auto property : node->as_object_literal_expression()->properties->nodes) {
        if (!property) continue;
        if (property->kind == Ast::KindSpreadAssignment) {
            initializer = nullptr;
            continue;
        }
        auto prop_name = property->name();
        if (!prop_name) continue;
        auto [text, ok] = Ast::try_get_text_of_property_name(prop_name);
        if (!ok) {
            initializer = nullptr;
            continue;
        }
        if (text != sstr(name)) continue;
        if (property->kind == Ast::KindPropertyAssignment)
            initializer = property->as_property_assignment()->initializer;
        else
            initializer = nullptr;
    }
    return initializer;
}

// effectGenUsesAdapter: 377027
static bool split_effect_fn_args(Slice<Ast::Node*> args, Ast::Node*& body, Slice<Ast::Node*>& pipe_args) {
    int start = 0;
    if (len(args) && args[0] && args[0]->kind != Ast::KindArrowFunction && args[0]->kind != Ast::KindFunctionExpression)
        start = 1;
    for (int i = start; i < len(args); ++i) {
        auto arg = args[i];
        if (arg && (arg->kind == Ast::KindArrowFunction || arg->kind == Ast::KindFunctionExpression)) {
            body = arg;
            if (i + 1 < len(args)) pipe_args = args.from(i + 1);
            return true;
        }
    }
    return false;
}
static void rule_effectGenUsesAdapter(RuleContext& ctx) {
    for (auto node : collect_nodes(ctx.sf)) {
        if (node->kind != Ast::KindCallExpression) continue;
        auto call = node->as_call_expression();
        if (!call->arguments || len(call->arguments->nodes) == 0) continue;
        if (!is_effect_api_ref(ctx.c, call->expression, "Effect", "gen")) continue;
        Ast::Node* body = nullptr;
        Slice<Ast::Node*> pipe_args{};
        if (!split_effect_fn_args(call->arguments->nodes, body, pipe_args)) continue;
        if (!body || body->kind != Ast::KindFunctionExpression) continue;
        if (!body->as_function_expression()->asterisk_token) continue;
        auto params = body->parameters();
        if (!len(params)) continue;
        add_hit(ctx, params[0],
                "The adapter of Effect.gen is not required anymore, it is now just an alias of pipe. "
                "effect(effectGenUsesAdapter)",
                377027);
    }
}

// Shared helper for matchEffectToMatch / matchEffectToMapBoth.
struct SingleStepFlow {
    Ast::Node* subject{};
    Ast::Node* callee{};
    bool no_type_args{true};
    bool bare{};
};
static bool single_step_flow(Checker::Checker* c, Ast::Node* expr, SingleStepFlow& out) {
    auto e = skip_parens(expr);
    if (!e) return false;
    Ast::Node* subject = nullptr;
    Slice<FlowStep> steps{};
    collect_flow_steps(c, e, steps, subject, 0);
    if (len(steps) == 1) {
        auto& st = steps[0];
        if (len(st.args) != 0) return false;
        out = SingleStepFlow{skip_parens(subject), skip_parens(st.callee), !step_has_explicit_type_args(st), true};
        return true;
    }
    if (len(steps) != 0) return false;
    if (e->kind != Ast::KindCallExpression) return false;
    auto call = e->as_call_expression();
    if (!call->arguments || len(call->arguments->nodes) != 1) return false;
    if (call->arguments->nodes[0]->kind == Ast::KindSpreadElement) return false;
    bool no_type_args = !(call->type_arguments && len(call->type_arguments->nodes) > 0);
    out = SingleStepFlow{skip_parens(call->arguments->nodes[0]), skip_parens(call->expression), no_type_args, true};
    return true;
}
static bool match_effect_constructor_handler(Checker::Checker* c, Ast::Node* handler, const char* constructor_name,
                                             Ast::Node*& result_out, Ast::Node*& arg_out) {
    LazyFn lazy{};
    if (!parse_lazy_fn(handler, LZ_NONE, lazy)) return false;
    SingleStepFlow flow{};
    if (!single_step_flow(c, lazy.expr, flow)) return false;
    if (!is_effect_api_ref(c, flow.callee, "Effect", constructor_name)) return false;
    result_out = skip_parens(lazy.expr);
    arg_out = flow.subject;
    return arg_out != nullptr;
}
static bool effect_lift_handler(Checker::Checker* c, Ast::Node* node, const char* api) {
    auto n = skip_parens(node);
    if (!n) return false;
    LazyFn lazy{};
    if (!parse_lazy_fn(n, LZ_ATMOST1 | LZ_ATLEAST1, lazy)) {
        return is_effect_api_ref(c, n, "Effect", api);
    }
    if (len(lazy.params) != 1 || !plain_parameter(lazy.params[0], nullptr, nullptr)) {
        return is_effect_api_ref(c, n, "Effect", api);
    }
    auto pd = lazy.params[0]->as_parameter_declaration();
    auto param_sym = c->get_symbol_at_location(pd->name());
    if (!param_sym) return is_effect_api_ref(c, n, "Effect", api);
    SingleStepFlow flow{};
    if (!single_step_flow(c, lazy.expr, flow) || !flow.bare) return is_effect_api_ref(c, n, "Effect", api);
    if (!flow.no_type_args) return false;
    if (!flow.subject || flow.subject->kind != Ast::KindIdentifier) return false;
    auto subj_sym = c->get_symbol_at_location(flow.subject);
    if (!subj_sym || !same_symbol(c, subj_sym, param_sym)) return false;
    return is_effect_api_ref(c, flow.callee, "Effect", api);
}
static void match_effect_rule(RuleContext& ctx, bool map_both) {
    auto visit = [&](Ast::Node* callee_expr, Slice<Ast::Node*> args, Ast::Node* location) {
        if (len(args) != 1) return;
        auto on_failure = object_literal_property_initializer(args[0], "onFailure");
        auto on_success = object_literal_property_initializer(args[0], "onSuccess");
        if (!on_failure || !on_success) return;
        const char* match_name = nullptr;
        const char* replacement = nullptr;
        if (!map_both) {
            if (is_effect_api_ref(ctx.c, callee_expr, "Effect", "matchEffect")) {
                match_name = "matchEffect";
                replacement = "match";
            } else if (is_effect_api_ref(ctx.c, callee_expr, "Effect", "matchCauseEffect")) {
                match_name = "matchCauseEffect";
                replacement = "matchCause";
            } else return;
        } else {
            if (!is_effect_api_ref(ctx.c, callee_expr, "Effect", "matchEffect")) return;
            match_name = "matchEffect";
            replacement = "mapBoth";
        }
        Ast::Node *fr = nullptr, *fa = nullptr, *sr = nullptr, *sa = nullptr;
        if (!match_effect_constructor_handler(ctx.c, on_failure, map_both ? "fail" : "succeed", fr, fa)) return;
        if (!match_effect_constructor_handler(ctx.c, on_success, "succeed", sr, sa)) return;
        if (map_both) {
            add_hit(ctx, location,
                    "`Effect.mapBoth` expresses these failure and success transformations more directly than "
                    "`Effect.matchEffect`. effect(matchEffectToMapBoth)",
                    377126);
        } else {
            Str msg = Str("`Effect.") + sstr(replacement) +
                      "` expresses this non-effectful fold more directly than `Effect." + sstr(match_name) +
                      "` with `Effect.succeed` handlers. effect(matchEffectToMatch)";
            add_hit(ctx, location, msg, 377125);
        }
    };
    for (auto node : collect_nodes(ctx.sf)) {
        if (node->kind != Ast::KindCallExpression) continue;
        Ast::Node* subject = nullptr;
        auto steps = flows_at(ctx.c, node, subject);
        for (auto& st : steps) {
            if (len(st.args) != 1) continue;
            visit(st.callee, st.args, st.callee);
        }
    }
    for (auto node : collect_nodes(ctx.sf)) {
        if (node->kind != Ast::KindCallExpression) continue;
        auto call = node->as_call_expression();
        if (!call->arguments || len(call->arguments->nodes) != 2) continue;
        if (!is_effect_api_ref(ctx.c, call->expression, "Effect", "matchEffect") &&
            !is_effect_api_ref(ctx.c, call->expression, "Effect", "matchCauseEffect"))
            continue;
        visit(call->expression, call->arguments->nodes.from(1), call->expression);
    }
}
static void rule_matchEffectToMatch(RuleContext& ctx) { match_effect_rule(ctx, false); }
static void rule_matchEffectToMapBoth(RuleContext& ctx) { match_effect_rule(ctx, true); }

// resultMatchToFromResult: 377165 (v4)
static bool result_match_handler_lift(Checker::Checker* c, Ast::Node* handlers, Ast::Node*& on_failure,
                                      Ast::Node*& on_success) {
    auto h = skip_parens(handlers);
    if (!h || h->kind != Ast::KindObjectLiteralExpression) return false;
    if (len(h->as_object_literal_expression()->properties->nodes) != 2) return false;
    on_failure = object_literal_property_initializer(h, "onFailure");
    on_success = object_literal_property_initializer(h, "onSuccess");
    if (!on_failure || !on_success) return false;
    return effect_lift_handler(c, on_success, "succeed") && effect_lift_handler(c, on_failure, "fail");
}
static void rule_resultMatchToFromResult(RuleContext& ctx) {
    if (!is_effect_v4(ctx.c)) return;
    auto report = [&](Ast::Node* location) {
        add_hit(ctx, location,
                "`Effect.fromResult` expresses this Result-to-Effect conversion more directly than `Result.match` or a "
                "Result guard conditional. effect(resultMatchToFromResult)",
                377165);
    };
    auto check_match_transformation = [&](Ast::Node* callee_expr, Slice<Ast::Node*> args, bool no_type_args,
                                          Ast::Node* location) {
        if (len(args) != 1 || !no_type_args) return;
        if (!is_result_api_ref(ctx.c, callee_expr, "match")) return;
        Ast::Node *on_failure = nullptr, *on_success = nullptr;
        if (!result_match_handler_lift(ctx.c, args[0], on_failure, on_success)) return;
        report(location);
    };
    for (auto node : collect_nodes(ctx.sf)) {
        if (node->kind != Ast::KindCallExpression) continue;
        auto call = node->as_call_expression();
        if (!call->arguments) continue;
        auto args = call->arguments->nodes;
        // Data-first Result.match(result, handlers)
        if (len(args) == 2 && is_result_api_ref(ctx.c, call->expression, "match")) {
            bool no_type_args = !(call->type_arguments && len(call->type_arguments->nodes) > 0);
            check_match_transformation(call->expression, args.from(1), no_type_args, call->expression);
        }
        // Pipe step: result.pipe(Result.match(handlers)) / pipe(result, Result.match(handlers))
        if (len(args) == 1 && is_result_api_ref(ctx.c, call->expression, "match")) {
            bool no_type_args = !(call->type_arguments && len(call->type_arguments->nodes) > 0);
            auto parent = node->parent;
            while (parent && Ast::is_parenthesized_expression(parent)) parent = parent->parent;
            bool in_pipe = false;
            if (parent && parent->kind == Ast::KindCallExpression) {
                auto pc = parent->as_call_expression();
                if (pc->expression && pc->expression->kind == Ast::KindPropertyAccessExpression) {
                    auto pa = pc->expression->as_property_access_expression();
                    if (pa->name() && pa->name()->text() == "pipe") in_pipe = true;
                } else if (pc->expression && is_effect_api_ref(ctx.c, pc->expression, "Function", "pipe")) {
                    in_pipe = true;
                } else if (pc->arguments && len(pc->arguments->nodes) >= 2 &&
                           is_effect_package_export(ctx.c, pc->expression, "pipe")) {
                    in_pipe = true;
                } else if (pc->expression && pc->expression->kind == Ast::KindPropertyAccessExpression) {
                    // Effect.fn(...)(function*(){...}, step1, step2)
                    auto pa = pc->expression->as_property_access_expression();
                    (void)pa;
                }
                // Effect.fn trailing arguments: the outer call's first argument is a function
                if (!in_pipe && pc->arguments && len(pc->arguments->nodes) >= 2) {
                    auto first = skip_parens(pc->arguments->nodes[0]);
                    if (first && (first->kind == Ast::KindFunctionExpression || first->kind == Ast::KindArrowFunction)) {
                        auto eff_fn = [&]() {
                            auto callee = skip_parens(pc->expression);
                            if (!callee) return false;
                            if (is_effect_api_ref(ctx.c, callee, "Effect", "fn") ||
                                is_effect_api_ref(ctx.c, callee, "Effect", "fnUntraced") ||
                                is_effect_api_ref(ctx.c, callee, "Effect", "fnUntracedEager"))
                                return true;
                            if (callee->kind == Ast::KindCallExpression) {
                                auto inner = callee->as_call_expression();
                                return is_effect_api_ref(ctx.c, inner->expression, "Effect", "fn") ||
                                       is_effect_api_ref(ctx.c, inner->expression, "Effect", "fnUntraced") ||
                                       is_effect_api_ref(ctx.c, inner->expression, "Effect", "fnUntracedEager");
                            }
                            return false;
                        };
                        if (eff_fn()) in_pipe = true;
                    }
                }
            }
            if (in_pipe) check_match_transformation(call->expression, args, no_type_args, call->expression);
            // Curried: Result.match(handlers)(result)
            if (parent && parent->kind == Ast::KindCallExpression) {
                auto outer = parent->as_call_expression();
                if (skip_parens(outer->expression) == node && outer->arguments && len(outer->arguments->nodes) == 1)
                    check_match_transformation(call->expression, args, no_type_args, call->expression);
            }
        }
    }
    // Result.isSuccess(result) / Result.isFailure(result) guard ternaries.
    for (auto node : collect_nodes(ctx.sf)) {
        if (node->kind != Ast::KindCallExpression) continue;
        auto call = node->as_call_expression();
        if (!call->arguments || len(call->arguments->nodes) != 1) continue;
        bool is_success = is_result_api_ref(ctx.c, call->expression, "isSuccess");
        bool is_failure = !is_success && is_result_api_ref(ctx.c, call->expression, "isFailure");
        if (!is_success && !is_failure) continue;
        bool no_type_args = !(call->type_arguments && len(call->type_arguments->nodes) > 0);
        if (!no_type_args) continue;
        auto arg = skip_parens(call->arguments->nodes[0]);
        if (!arg || arg->kind != Ast::KindIdentifier) continue;
        auto parent = node->parent;
        while (parent && Ast::is_parenthesized_expression(parent)) parent = parent->parent;
        if (!parent || parent->kind != Ast::KindConditionalExpression) continue;
        auto cond = parent->as_conditional_expression();
        if (skip_parens(cond->condition) != skip_parens(node)) continue;
        Ast::Node* succeed_node = is_failure ? cond->when_false : cond->when_true;
        Ast::Node* fail_node = is_failure ? cond->when_true : cond->when_false;
        auto member_lift = [&](Ast::Node* branch, const char* api, const char* property) {
            SingleStepFlow flow{};
            if (!single_step_flow(ctx.c, branch, flow) || !flow.bare || !flow.no_type_args) return false;
            if (!flow.subject || flow.subject->kind != Ast::KindPropertyAccessExpression) return false;
            auto pa = flow.subject->as_property_access_expression();
            if (pa->question_dot_token) return false;
            if (!pa->name() || pa->name()->text() != sstr(property)) return false;
            auto base = skip_parens(pa->expression);
            if (!base || base->kind != Ast::KindIdentifier) return false;
            if (!same_identifier_symbol(ctx.c, base, arg)) return false;
            return is_effect_api_ref(ctx.c, flow.callee, "Effect", api);
        };
        if (!member_lift(succeed_node, "succeed", "success")) continue;
        if (!member_lift(fail_node, "fail", "failure")) continue;
        report(call->expression);
    }
}

static Sync_::Mutex g_effect_mu;

struct EffectNativeLock {
    Sync_::Mutex& mu;
    EffectNativeLock(Sync_::Mutex& m) : mu(m) { mu.lock(); }
    ~EffectNativeLock() { mu.unlock(); }
};
struct ServiceClassMatch {
    Ast::Node* class_name{};
    Ast::Node* self_type{};
    Ast::Node* options{};
    Ast::Node* key_literal{};
};
static bool match_v3_effect_service(Checker::Checker* c, Ast::Node* cls, ServiceClassMatch& out) {
    if (!cls || cls->kind != Ast::KindClassDeclaration) return false;
    if (is_effect_v4(c)) return false;
    auto name = cls->name();
    if (!name) return false;
    for (auto el : Ast::get_heritage_elements(cls, Ast::KindExtendsKeyword)) {
        if (!el || el->kind != Ast::KindExpressionWithTypeArguments) continue;
        auto ewa = el->as_expression_with_type_arguments();
        auto outer_node = ewa->expression;
        if (!outer_node || outer_node->kind != Ast::KindCallExpression) continue;
        auto outer = outer_node->as_call_expression();
        auto inner_node = outer->expression;
        if (!inner_node || inner_node->kind != Ast::KindCallExpression) continue;
        auto inner = inner_node->as_call_expression();
        if (!inner->type_arguments || !len(inner->type_arguments->nodes)) continue;
        if (!is_effect_api_ref(c, inner->expression, "Effect", "Service")) continue;
        ServiceClassMatch m{};
        m.class_name = name;
        m.self_type = inner->type_arguments->nodes[0];
        auto oargs = outer->arguments;
        if (oargs && len(oargs->nodes) >= 1 && Ast::is_string_literal(oargs->nodes[0])) m.key_literal = oargs->nodes[0];
        if (oargs && len(oargs->nodes) >= 2) m.options = oargs->nodes[1];
        out = m;
        return true;
    }
    return false;
}
static bool match_context_service_class(Checker::Checker* c, Ast::Node* cls, Ast::Node*& self_out,
                                        Ast::Node*& name_out, Ast::Node*& key_out) {
    if (!cls || cls->kind != Ast::KindClassDeclaration) return false;
    auto name = cls->name();
    if (!name) return false;
    for (auto el : Ast::get_heritage_elements(cls, Ast::KindExtendsKeyword)) {
        if (!el || el->kind != Ast::KindExpressionWithTypeArguments) continue;
        auto ewa = el->as_expression_with_type_arguments();
        auto outer_node = ewa->expression;
        if (!outer_node || outer_node->kind != Ast::KindCallExpression) continue;
        auto outer = outer_node->as_call_expression();
        auto inner_node = outer->expression;
        if (!inner_node || inner_node->kind != Ast::KindCallExpression) continue;
        auto inner = inner_node->as_call_expression();
        if (!inner->type_arguments || !len(inner->type_arguments->nodes)) continue;
        if (!is_effect_api_ref(c, inner->expression, "Context", "Service")) continue;
        self_out = inner->type_arguments->nodes[0];
        name_out = name;
        key_out = nullptr;
        if (outer->arguments && len(outer->arguments->nodes) >= 1 && Ast::is_string_literal(outer->arguments->nodes[0]))
            key_out = outer->arguments->nodes[0];
        return true;
    }
    return false;
}
static bool match_tag_class(Checker::Checker* c, Ast::Node* cls, const char* module, const char* api, Ast::Node*& self_out,
                            Ast::Node*& name_out, Ast::Node*& key_out) {
    if (!cls || cls->kind != Ast::KindClassDeclaration) return false;
    auto name = cls->name();
    if (!name) return false;
    for (auto el : Ast::get_heritage_elements(cls, Ast::KindExtendsKeyword)) {
        if (!el || el->kind != Ast::KindExpressionWithTypeArguments) continue;
        auto ewa = el->as_expression_with_type_arguments();
        auto outer_node = ewa->expression;
        if (!outer_node || outer_node->kind != Ast::KindCallExpression) continue;
        auto outer = outer_node->as_call_expression();
        if (!outer->type_arguments || !len(outer->type_arguments->nodes)) continue;
        auto inner_node = outer->expression;
        if (!inner_node || inner_node->kind != Ast::KindCallExpression) continue;
        auto inner = inner_node->as_call_expression();
        if (!is_effect_api_ref(c, inner->expression, module, api)) continue;
        self_out = outer->type_arguments->nodes[0];
        name_out = name;
        key_out = nullptr;
        if (inner->arguments && len(inner->arguments->nodes) >= 1 && Ast::is_string_literal(inner->arguments->nodes[0]))
            key_out = inner->arguments->nodes[0];
        return true;
    }
    return false;
}
static bool module_exports_member(Checker::Checker* c, Ast::SourceFile* f, const char* name) {
    if (!c || !f) return false;
    auto module_sym = c->get_symbol_of_declaration(f->as_node());
    if (!module_sym) return false;
    auto* exports = c->get_exports_of_module(module_sym);
    return exports && exports->get(sstr(name)) != nullptr;
}
static bool is_effect_model_api_ref(Checker::Checker* c, Ast::Node* node, const char* api) {
    if (!node) return false;
    node = skip_parens(node);
    auto sym = reference_symbol_at_node(c, node);
    if (!sym || sym->name() != sstr(api)) return false;
    for (auto d : sym->declarations()) {
        auto f = Ast::get_source_file_of_node(d);
        if (!f || !Strings::contains(f->file_name(), "/node_modules/effect/")) continue;
        if (!module_exports_member(c, f, "Class") || !module_exports_member(c, f, "FieldOption")) continue;
        if (module_exports_member(c, f, "Generated") || module_exports_member(c, f, "GeneratedByDb") ||
            module_exports_member(c, f, "GeneratedByApp"))
            return true;
    }
    return false;
}
static bool is_sql_model_api_ref(Checker::Checker* c, Ast::Node* node, const char* api) {
    if (!node) return false;
    node = skip_parens(node);
    auto sym = reference_symbol_at_node(c, node);
    if (!sym || sym->name() != sstr(api)) return false;
    for (auto d : sym->declarations()) {
        auto f = Ast::get_source_file_of_node(d);
        if (!f || !Strings::contains(f->file_name(), "/node_modules/@effect/sql/")) continue;
        if (module_exports_member(c, f, "Class") && module_exports_member(c, f, "makeRepository") &&
            module_exports_member(c, f, "makeDataLoaders"))
            return true;
    }
    return false;
}
static bool match_class_self_model(Checker::Checker* c, Ast::Node* cls, bool sql, Ast::Node*& self_out) {
    if (!cls || cls->kind != Ast::KindClassDeclaration) return false;
    for (auto el : Ast::get_heritage_elements(cls, Ast::KindExtendsKeyword)) {
        if (!el || el->kind != Ast::KindExpressionWithTypeArguments) continue;
        auto ewa = el->as_expression_with_type_arguments();
        auto outer_node = ewa->expression;
        if (!outer_node || outer_node->kind != Ast::KindCallExpression) continue;
        auto outer = outer_node->as_call_expression();
        auto inner_node = outer->expression;
        if (!inner_node || inner_node->kind != Ast::KindCallExpression) continue;
        auto inner = inner_node->as_call_expression();
        if (!inner->type_arguments || !len(inner->type_arguments->nodes)) continue;
        bool match = sql ? is_sql_model_api_ref(c, inner->expression, "Class")
                         : is_effect_model_api_ref(c, inner->expression, "Class");
        if (!match) continue;
        self_out = inner->type_arguments->nodes[0];
        return true;
    }
    return false;
}
static Str extract_self_type_name(Ast::SourceFile* sf, Ast::Node* self_type_node) {
    if (self_type_node && self_type_node->kind == Ast::KindTypeReference) {
        auto tr = self_type_node->as_type_reference_node();
        auto tn = tr->type_name;
        if (tn) {
            if (tn->kind == Ast::KindIdentifier) return tn->text();
            if (tn->kind == Ast::KindQualifiedName) {
                auto qn = tn->as_qualified_name();
                if (qn->right) return qn->right->text();
            }
        }
    }
    int s = error_start(sf, self_type_node), e = error_end(sf, self_type_node);
    return sf->text().sub(s, e);
}
static void rule_classSelfMismatch(RuleContext& ctx) {
    for (auto node : collect_nodes(ctx.sf)) {
        if (node->kind != Ast::KindClassDeclaration) continue;
        auto cname = node->name();
        if (!cname) continue;
        Ast::Node* self = nullptr;
        Ast::Node* got_name = nullptr;
        Ast::Node* got_key = nullptr;
        ServiceClassMatch sm{};
        if (match_v3_effect_service(ctx.c, node, sm))
            self = sm.self_type;
        else if (match_context_service_class(ctx.c, node, self, got_name, got_key)) {}
        else if (match_tag_class(ctx.c, node, "Context", "Tag", self, got_name, got_key)) {}
        else if (match_tag_class(ctx.c, node, "Effect", "Tag", self, got_name, got_key)) {}
        else {
            SchemaClassMatch m{};
            if (extends_schema_double_call(ctx.c, node, "Class", m, false) ||
                extends_schema_double_call(ctx.c, node, "Error", m, false) ||
                extends_schema_double_call(ctx.c, node, "RequestClass", m, false) ||
                extends_schema_double_call(ctx.c, node, "TaggedClass", m, true) ||
                extends_schema_double_call(ctx.c, node, "TaggedError", m, true) ||
                extends_schema_double_call(ctx.c, node, "TaggedRequest", m, true))
                self = m.self_type;
            else if (match_class_self_model(ctx.c, node, false, self)) {}
            else if (match_class_self_model(ctx.c, node, true, self)) {}
        }
        if (!self) continue;
        Str actual = extract_self_type_name(ctx.sf, self);
        Str expected = cname->text();
        if (actual == expected) continue;
        Str msg = Str("The `Self` type parameter for this class should be `") + expected +
                  "`. effect(classSelfMismatch)";
        add_hit(ctx, self, msg, 377046);
    }
}

static void rule_redundantSchemaTagIdentifier(RuleContext& ctx) {
    for (auto node : collect_nodes(ctx.sf)) {
        if (node->kind != Ast::KindClassDeclaration) continue;
        SchemaClassMatch m{};
        bool matched = extends_schema_double_call(ctx.c, node, "TaggedClass", m, true) ||
                       extends_schema_double_call(ctx.c, node, "TaggedError", m, true) ||
                       extends_schema_double_call(ctx.c, node, "TaggedRequest", m, true);
        if (!matched || !m.key_literal || !m.tag_literal) continue;
        if (!Ast::is_string_literal(m.key_literal) || !Ast::is_string_literal(m.tag_literal)) continue;
        if (m.key_literal->text() != m.tag_literal->text()) continue;
        Str msg = Str("Identifier '") + m.key_literal->text() +
                  "' is redundant since it equals the _tag value. effect(redundantSchemaTagIdentifier)";
        add_hit(ctx, m.key_literal, msg, 377045);
    }
}

static void rule_schemaUnionOfLiterals(RuleContext& ctx) {
    if (is_effect_v4(ctx.c)) return;
    for (auto node : collect_nodes(ctx.sf)) {
        if (node->kind != Ast::KindCallExpression) continue;
        auto call = node->as_call_expression();
        if (!call->arguments || len(call->arguments->nodes) < 2) continue;
        if (!is_effect_api_ref(ctx.c, call->expression, "Schema", "Union")) continue;
        bool all_literal = true;
        for (auto arg : call->arguments->nodes) {
            if (!arg || arg->kind != Ast::KindCallExpression) {
                all_literal = false;
                break;
            }
            auto ac = arg->as_call_expression();
            if (!is_effect_api_ref(ctx.c, ac->expression, "Schema", "Literal")) {
                all_literal = false;
                break;
            }
        }
        if (!all_literal) continue;
        add_hit(ctx, node,
                "This `Schema.Union` contains multiple `Schema.Literal` members and can be simplified to a single "
                "`Schema.Literal` call. effect(schemaUnionOfLiterals)",
                377038);
    }
}

static bool type_is_scope_union(Checker::Checker* c, Checker::Type* t) {
    for (auto m : union_members(t))
        if (m && type_is_scope(c, m)) return true;
    return false;
}
static void rule_scopeInLayerEffect(RuleContext& ctx) {
    if (is_effect_v4(ctx.c)) return;
    static const char* layer_apis[] = {"effect", "effectDiscard", "effectContext"};
    for (auto node : collect_nodes(ctx.sf)) {
        if (node->kind != Ast::KindCallExpression) continue;
        auto call = node->as_call_expression();
        auto callee = skip_parens(call->expression);
        if (!callee) continue;
        bool is_layer_ctor = false;
        for (auto api : layer_apis)
            if (is_effect_api_ref(ctx.c, callee, "Layer", api)) {
                is_layer_ctor = true;
                break;
            }
        if (!is_layer_ctor) continue;
        // Outermost application: climbs curried applications `Layer.effect(tag)(effect)`.
        Ast::Node* location = node;
        for (auto p = node->parent; p && p->kind == Ast::KindCallExpression; p = p->parent) {
            auto pc = p->as_call_expression();
            if (skip_parens(pc->expression) != location) break;
            location = p;
        }
        Ast::Node* layer_expr = location;
        // If the constructor call is a pipe step, the resulting Layer is the pipe expression.
        auto parent = node->parent;
        while (parent && Ast::is_parenthesized_expression(parent)) parent = parent->parent;
        if (parent && parent->kind == Ast::KindCallExpression && skip_parens(parent->as_call_expression()->expression) != node) {
            auto pc = parent->as_call_expression();
            auto pce = skip_parens(pc->expression);
            bool is_pipe = false;
            if (pce && pce->kind == Ast::KindPropertyAccessExpression) {
                auto pa = pce->as_property_access_expression();
                if (pa->name() && pa->name()->text() == "pipe") is_pipe = true;
            } else if (pce && (is_effect_api_ref(ctx.c, pce, "Function", "pipe") ||
                               is_effect_package_export(ctx.c, pce, "pipe"))) {
                is_pipe = true;
            }
            if (is_pipe) {
                location = node;
                layer_expr = parent;
            }
        }
        auto t = type_at_node(ctx.c, layer_expr);
        LayerParts lp{};
        if (!t || !layer_type(ctx.c, t, lp)) continue;
        if (!type_is_scope_union(ctx.c, lp.r_in)) continue;
        add_hit(ctx, location,
                "This layer construction leaves `Scope` in the requirement set. The scoped API removes `Scope` "
                "from the resulting requirements. effect(scopeInLayerEffect)",
                377031);
    }
    // Class declarations with a `Default` layer property whose RIn includes Scope.
    for (auto node : collect_nodes(ctx.sf)) {
        if (node->kind != Ast::KindClassDeclaration) continue;
        auto name = node->name();
        if (!name) continue;
        auto elems = Ast::get_heritage_elements(node, Ast::KindExtendsKeyword);
        if (!len(elems)) continue;
        auto class_sym = ctx.c->get_symbol_at_location(name);
        auto class_type = class_sym ? ctx.c->get_type_of_symbol(class_sym) : nullptr;
        if (!class_type) continue;
        auto default_prop = ctx.c->get_property_of_type(class_type, "Default");
        if (!default_prop) continue;
        auto default_type = ctx.c->get_type_of_symbol(default_prop);
        LayerParts lp{};
        if (!default_type || !layer_type(ctx.c, default_type, lp)) continue;
        if (!type_is_scope_union(ctx.c, lp.r_in)) continue;
        add_hit(ctx, name,
                "This layer construction leaves `Scope` in the requirement set. The scoped API removes `Scope` "
                "from the resulting requirements. effect(scopeInLayerEffect)",
                377031);
    }
}

static void rule_genericEffectServices(RuleContext& ctx) {
    if (is_effect_v4(ctx.c)) return;
    for (auto node : collect_nodes(ctx.sf)) {
        if (node->kind != Ast::KindClassDeclaration) continue;
        auto name = node->name();
        if (!name) continue;
        auto tparams = node->type_parameters();
        if (!len(tparams)) continue;
        auto elems = Ast::get_heritage_elements(node, Ast::KindExtendsKeyword);
        if (!len(elems)) continue;
        auto sym = ctx.c->get_symbol_at_location(name);
        auto t = sym ? ctx.c->get_type_of_symbol(sym) : nullptr;
        ServiceParts sp{};
        if (!t || !context_tag(ctx.c, t, sp)) continue;
        add_hit(ctx, name,
                "Effect Services with type parameters are not supported because they cannot be properly discriminated "
                "at runtime, which may cause unexpected behavior. effect(genericEffectServices)",
                377043);
    }
}

static bool effect_service_primitive_type(Checker::Checker* c, Checker::Type* t) {
    if (!t) return false;
    static const u32 primitive_flags =
        Checker::TypeFlagsString | Checker::TypeFlagsNumber | Checker::TypeFlagsBoolean |
        Checker::TypeFlagsStringLiteral | Checker::TypeFlagsNumberLiteral | Checker::TypeFlagsBooleanLiteral |
        Checker::TypeFlagsUndefined | Checker::TypeFlagsNull;
    for (auto m : union_members(t))
        if (m && (m->flags() & primitive_flags)) return true;
    return false;
}
static void rule_nonObjectEffectServiceType(RuleContext& ctx) {
    if (is_effect_v4(ctx.c)) return;
    for (auto node : collect_nodes(ctx.sf)) {
        if (node->kind != Ast::KindClassDeclaration) continue;
        ServiceClassMatch sm{};
        if (!match_v3_effect_service(ctx.c, node, sm)) continue;
        auto options = sm.options;
        if (!options || options->kind != Ast::KindObjectLiteralExpression) continue;
        for (auto prop : options->as_object_literal_expression()->properties->nodes) {
            if (!prop || prop->kind != Ast::KindPropertyAssignment) continue;
            auto pa = prop->as_property_assignment();
            auto pname = pa->name();
            if (!pname || pname->kind != Ast::KindIdentifier) continue;
            auto init = pa->initializer;
            if (!init) continue;
            Str prop_name = pname->text();
            bool report = false;
            if (prop_name == "succeed") {
                auto vt = type_at_node(ctx.c, init);
                report = effect_service_primitive_type(ctx.c, vt);
            } else if (prop_name == "sync") {
                auto vt = type_at_node(ctx.c, init);
                if (vt) {
                    auto sigs = ctx.c->get_signatures_of_type(vt, Checker::SignatureKindCall);
                    for (auto sig : sigs) {
                        auto rt = ctx.c->get_return_type_of_signature(sig);
                        if (effect_service_primitive_type(ctx.c, rt)) {
                            report = true;
                            break;
                        }
                    }
                }
            } else if (prop_name == "effect" || prop_name == "scoped") {
                auto vt = type_at_node(ctx.c, init);
                if (vt) {
                    EffectParts ep{};
                    if (effect_type(ctx.c, vt, ep)) {
                        report = effect_service_primitive_type(ctx.c, ep.a);
                    } else {
                        auto sigs = ctx.c->get_signatures_of_type(vt, Checker::SignatureKindCall);
                        for (auto sig : sigs) {
                            auto rt = ctx.c->get_return_type_of_signature(sig);
                            EffectParts rep{};
                            if (rt && effect_type(ctx.c, rt, rep) &&
                                effect_service_primitive_type(ctx.c, rep.a)) {
                                report = true;
                                break;
                            }
                        }
                    }
                }
            }
            if (report) {
                add_hit(ctx, pname,
                        "`Effect.Service` is declared with a primitive service type. `Effect.Service` models "
                        "object-shaped services; primitive values use `Context.Tag` or `Effect.Tag` directly. "
                        "effect(nonObjectEffectServiceType)",
                        377048);
                break;
            }
        }
    }
}

struct UniqueTypeMemory {
    Slice<Checker::Type*> memory{};
    Slice<int> ids{};
};
static void append_unique_types(Checker::Checker* c, UniqueTypeMemory& set, Checker::Type* t) {
    if (!t) return;
    Slice<Checker::Type*> work{};
    work.push(t);
    while (len(work)) {
        auto m = work[len(work) - 1];
        work.pop();
        if (!m) continue;
        if (m->flags() & Checker::TypeFlagsNever) continue;
        if (m->flags() & Checker::TypeFlagsUnion) {
            for (auto mm : m->types()) work.push(mm);
            continue;
        }
        if (m->flags() & Checker::TypeFlagsIntersection) {
            for (auto mm : m->types()) work.push(mm);
            continue;
        }
        int found = -1;
        for (int i = 0; i < len(set.memory); ++i) {
            if (c->is_type_assignable_to(set.memory[i], m) && c->is_type_assignable_to(m, set.memory[i])) {
                found = i;
                break;
            }
        }
        if (found < 0) {
            found = len(set.memory);
            set.memory.push(m);
        }
        bool dup = false;
        for (auto id : set.ids)
            if (id == found) {
                dup = true;
                break;
            }
        if (!dup) set.ids.push(found);
    }
}
static void rule_missingEffectServiceDependency(RuleContext& ctx) {
    if (is_effect_v4(ctx.c)) return;
    for (auto node : collect_nodes(ctx.sf)) {
        if (node->kind != Ast::KindClassDeclaration) continue;
        ServiceClassMatch sm{};
        if (!match_v3_effect_service(ctx.c, node, sm)) continue;
        auto class_name = sm.class_name;
        if (!class_name) continue;
        auto class_sym = ctx.c->get_symbol_at_location(class_name);
        auto class_type = class_sym ? ctx.c->get_type_of_symbol(class_sym) : nullptr;
        if (!class_type) continue;
        auto default_prop = ctx.c->get_property_of_type(class_type, "DefaultWithoutDependencies");
        if (!default_prop) default_prop = ctx.c->get_property_of_type(class_type, "Default");
        if (!default_prop) continue;
        auto default_type = ctx.c->get_type_of_symbol(default_prop);
        LayerParts lp{};
        if (!default_type || !layer_type(ctx.c, default_type, lp)) continue;
        UniqueTypeMemory memory{};
        append_unique_types(ctx.c, memory, lp.r_in);
        if (!len(memory.ids)) continue;
        Slice<int> required_ids = memory.ids;
        Slice<int> provided{};
        if (sm.options) {
            auto options_type = type_at_node(ctx.c, sm.options);
            if (options_type) {
                auto deps_prop = ctx.c->get_property_of_type(options_type, "dependencies");
                if (deps_prop) {
                    auto deps_type = ctx.c->get_type_of_symbol(deps_prop);
                    if (deps_type) {
                        auto number_index = ctx.c->get_index_type_of_type(deps_type, ctx.c->number_type);
                        for (auto dep_type : union_members(number_index)) {
                            LayerParts dep_layer{};
                            if (!dep_type || !layer_type(ctx.c, dep_type, dep_layer)) continue;
                            UniqueTypeMemory dep_set{};
                            append_unique_types(ctx.c, dep_set, dep_layer.r_out);
                            for (auto dep_id : dep_set.ids) {
                                if (dep_id < 0 || dep_id >= len(dep_set.memory)) continue;
                                auto dt = dep_set.memory[dep_id];
                                int found = -1;
                                for (int i = 0; i < len(memory.memory); ++i) {
                                    if (ctx.c->is_type_assignable_to(memory.memory[i], dt) &&
                                        ctx.c->is_type_assignable_to(dt, memory.memory[i])) {
                                        found = i;
                                        break;
                                    }
                                }
                                if (found < 0) {
                                    found = len(memory.memory);
                                    memory.memory.push(dt);
                                }
                                bool dup = false;
                                for (auto p : provided)
                                    if (p == found) {
                                        dup = true;
                                        break;
                                    }
                                if (!dup) provided.push(found);
                            }
                        }
                    }
                }
            }
        }
        Slice<Str> missing_names{};
        for (int id : required_ids) {
            if (id < 0 || id >= len(memory.memory)) continue;
            bool is_provided = false;
            for (auto p : provided)
                if (p == id) {
                    is_provided = true;
                    break;
                }
            if (!is_provided) missing_names.push(ctx.c->type_to_string(memory.memory[id]));
        }
        if (!len(missing_names)) continue;
        if (len(missing_names) == 1) {
            Str msg = Str("Service '") + missing_names[0] +
                      "' is required but not provided by dependencies. effect(missingEffectServiceDependency)";
            add_hit(ctx, class_name, msg, 377039);
        } else {
            Strings::Builder quoted;
            for (int i = 0; i < len(missing_names); ++i) {
                if (i) quoted.write_string(sstr(", "));
                quoted.write_string(sstr("'"));
                quoted.write_string(missing_names[i]);
                quoted.write_string(sstr("'"));
            }
            Str msg = Str("Services ") + copy_str(quoted.view()) +
                      " are required but not provided by dependencies. effect(missingEffectServiceDependency)";
            add_hit(ctx, class_name, msg, 377040);
        }
    }
}

static Str package_name_of(Str specifier) {
    if (!specifier.n || specifier[0] == '.' || specifier[0] == '/') return {};
    if (specifier[0] == '@') {
        int s1 = Strings::index_byte(specifier, '/');
        if (s1 < 0) return specifier;
        Str rest = specifier.from(s1 + 1);
        int s2 = Strings::index_byte(rest, '/');
        if (s2 < 0) return specifier;
        return specifier.to(s1 + 1 + s2);
    }
    int s = Strings::index_byte(specifier, '/');
    return s < 0 ? specifier : specifier.to(s);
}
static Str namespace_name_of(Str specifier) {
    int s = Strings::last_index_byte(specifier, '/');
    return s < 0 ? specifier : specifier.from(s + 1);
}
static int import_style_for(Options& o, Str specifier, Str& package_out) {
    Str pkg = package_name_of(specifier);
    package_out = pkg;
    if (!pkg.n) return 0;
    for (auto p : o.namespace_packages)
        if (equal_fold(p, pkg)) return 1;
    for (auto p : o.barrel_packages)
        if (equal_fold(p, pkg)) return 2;
    return 0;
}
static bool is_barrel_file_name(Str file_name) {
    Str base = TsPath::get_base_file_name(file_name);
    static const char* exts[] = {".d.ts", ".d.mts", ".d.cts", ".ts", ".mts", ".cts", ".js", ".mjs", ".cjs", ".tsx", ".jsx"};
    Str stem = base;
    for (auto e : exts) {
        Str es = sstr(e);
        if (Strings::has_suffix(stem, es)) {
            stem = stem.to(stem.n - es.n);
            break;
        }
    }
    return stem == "index";
}
static Str reexport_specifier_of(Str barrel, Str relative) {
    if (!Strings::has_prefix(relative, "./")) return {};
    if (!barrel.n) return {};
    Str name = relative.from(2);
    static const char* exts[] = {".d.ts", ".d.mts", ".d.cts", ".ts", ".mts", ".cts", ".js", ".mjs", ".cjs"};
    for (auto e : exts) {
        Str es = sstr(e);
        if (Strings::has_suffix(name, es)) {
            name = name.to(name.n - es.n);
            break;
        }
    }
    if (!name.n || name == "index" || Strings::contains(name, "/") || Strings::contains(name, ".")) return {};
    return barrel + Str("/") + name;
}
static Ast::Symbol* member_in_module_exports(Checker::Checker* c, Ast::Symbol* module_symbol, Str name) {
    if (!c || !module_symbol || !name.n) return nullptr;
    auto* exports = c->get_exports_of_module(module_symbol);
    return exports ? exports->get(name) : nullptr;
}
static Ast::SourceFile* symbol_source_file_of(Ast::Symbol* sym) {
    if (!sym) return nullptr;
    for (auto d : sym->declarations()) {
        if (!d) continue;
        if (d->kind == Ast::KindSourceFile) return d->as_source_file();
    }
    auto vd = sym->value_declaration();
    return vd ? Ast::get_source_file_of_node(vd) : nullptr;
}
static Str reexport_target_of(Ast::Node* export_decl, Str specifier) {
    if (!export_decl || export_decl->kind != Ast::KindExportDeclaration) return {};
    auto sf = Ast::get_source_file_of_node(export_decl);
    if (!sf || !is_barrel_file_name(sf->file_name())) return {};
    auto ms = export_decl->as_export_declaration()->module_specifier;
    if (!ms || ms->kind != Ast::KindStringLiteral) return {};
    return reexport_specifier_of(specifier, ms->text());
}
struct NamespaceImportTarget {
    Str name{};
    Str specifier{};
    bool is_reexport{true};
};
static void resolve_namespace_import_target(Checker::Checker* c, Ast::Symbol* export_symbol, Ast::SourceFile* module_file,
                                            Str specifier, Str local_name, NamespaceImportTarget& out, int depth = 0) {
    out = NamespaceImportTarget{{}, {}, true};
    if (!export_symbol || depth > 8) return;
    auto decls = export_symbol->declarations();
    if (!(export_symbol->flags() & Ast::SymbolFlagsAlias)) {
        for (auto d : decls)
            if (Ast::get_source_file_of_node(d) == module_file) {
                out = NamespaceImportTarget{namespace_name_of(specifier), specifier, false};
                return;
            }
        return;
    }
    if (!len(decls) || Ast::get_source_file_of_node(decls[0]) != module_file) return;
    auto decl = decls[0];
    if (decl->kind == Ast::KindNamespaceExport) {
        out = NamespaceImportTarget{local_name, reexport_target_of(decl->parent, specifier), false};
        return;
    }
    if (decl->kind == Ast::KindExportSpecifier) {
        auto p = decl->parent;
        auto export_decl = p ? p->parent : nullptr;
        if (export_decl && export_decl->kind == Ast::KindExportDeclaration &&
            export_decl->as_export_declaration()->module_specifier) {
            Str target = reexport_target_of(export_decl, specifier);
            out = NamespaceImportTarget{namespace_name_of(target), target, true};
            return;
        }
    }
    auto aliased = c->get_immediate_aliased_symbol(export_symbol);
    if (aliased && !(aliased->flags() & Ast::SymbolFlagsAlias))
        resolve_namespace_import_target(c, aliased, module_file, specifier, local_name, out, depth + 1);
}
static Str namespace_import_text(Str name, Str specifier, bool type_only) {
    Strings::Builder b;
    b.write_string(type_only ? sstr("import type * as ") : sstr("import * as "));
    b.write_string(name);
    b.write_string(sstr(" from \""));
    b.write_string(specifier);
    b.write_string(sstr("\""));
    return copy_str(b.view());
}
static void rule_preferNamespaceImport(RuleContext& ctx) {
    Options& o = *ctx.opts;
    if (!len(o.namespace_packages)) return;
    for (auto stmt : ctx.sf->statements->nodes) {
        if (!stmt || stmt->kind != Ast::KindImportDeclaration) continue;
        auto decl = stmt->as_import_declaration();
        auto spec = decl->module_specifier;
        if (!spec || spec->kind != Ast::KindStringLiteral) continue;
        auto clause_node = decl->import_clause;
        if (!clause_node || clause_node->kind != Ast::KindImportClause) continue;
        auto clause = clause_node->as_import_clause();
        auto named = clause->named_bindings;
        if (!named || named->kind != Ast::KindNamedImports) continue;
        Str specifier = spec->text();
        Str pkg{};
        if (import_style_for(o, specifier, pkg) != 1) continue;
        auto* resolved = ctx.c->program->get_resolved_module_from_module_specifier(ctx.sf, spec);
        if (!resolved) continue;
        auto module_file = ctx.c->program->get_source_file_for_resolved_module(resolved);
        if (!module_file) continue;
        auto module_symbol = ctx.c->get_symbol_of_declaration(module_file->as_node());
        if (!module_symbol) continue;
        for (auto element : named->as_named_imports()->elements->nodes) {
            if (!element || element->kind != Ast::KindImportSpecifier) continue;
            auto is = element->as_import_specifier();
            Ast::Node* imported_name = is->name();
            if (is->property_name) imported_name = is->property_name;
            if (!imported_name || imported_name->kind != Ast::KindIdentifier) continue;
            auto export_symbol = member_in_module_exports(ctx.c, module_symbol, imported_name->text());
            if (!export_symbol) continue;
            NamespaceImportTarget target{};
            resolve_namespace_import_target(ctx.c, export_symbol, module_file, specifier, is->name()->text(), target);
            if (target.is_reexport && !o.follow_reexports) continue;
            bool type_only = clause_node->is_type_only() || is->is_type_only;
            if (!target.specifier.n) {
                Str msg = Str("'") + imported_name->text() + "' is imported by name from '" + specifier +
                            "', but namespaceImportPackages expects a namespace import of the module that declares '" +
                            imported_name->text() + "'. effect(preferNamespaceImport)";
                add_hit(ctx, element, msg, 377147);
                continue;
            }
            Str text = namespace_import_text(target.name, target.specifier, type_only);
            Str msg = Str("'") + imported_name->text() + "' is imported by name from '" + specifier +
                        "', but namespaceImportPackages expects a namespace import. Use '" + text +
                        "' instead. effect(preferNamespaceImport)";
            add_hit(ctx, element, msg, 377146);
        }
    }
}
static void collect_namespace_forwards(Ast::SourceFile* barrel, HashMap<Str, Str>& forwards) {
    Str dir = TsPath::get_directory_path(barrel->file_name());
    for (auto statement : barrel->statements->nodes) {
        if (!statement || statement->kind != Ast::KindExportDeclaration) continue;
        auto decl = statement->as_export_declaration();
        auto clause = decl->export_clause;
        auto ms = decl->module_specifier;
        if (!clause || !ms) continue;
        if (clause->kind != Ast::KindNamespaceExport || ms->kind != Ast::KindStringLiteral) continue;
        Str relative = ms->text();
        if (!Strings::has_prefix(relative, "./") && !Strings::has_prefix(relative, "../")) continue;
        auto name = clause->as_namespace_export()->name();
        if (!name || name->kind != Ast::KindIdentifier) continue;
        Str abs = TsPath::get_normalized_absolute_path(relative, TsPath::RootedDirectoryPath(dir));
        forwards.set(TsPath::remove_file_extension(abs), name->text());
    }
}
static bool find_barrel(Checker::Checker* c, Str specifier, Str module_file_name, Str& barrel_spec,
                        Str& export_name) {
    Str package = package_name_of(specifier);
    if (!package.n || !module_file_name.n || is_barrel_file_name(module_file_name)) return false;
    Str module_path = TsPath::remove_file_extension(module_file_name);
    Str dir = TsPath::get_directory_path(module_file_name);
    Str spec = specifier;
    static const char* index_exts[] = {".d.ts", ".ts", ".tsx", ".d.mts", ".mts",
                                       ".d.cts", ".cts", ".js", ".mjs", ".cjs", ".jsx"};
    while (spec.n > package.n) {
        int slash = Strings::last_index_byte(spec, '/');
        if (slash < 0) break;
        spec = spec.to(slash);
        for (auto ext : index_exts) {
            Str file_name = Str("index") + sstr(ext);
            Str index_file = TsPath::combine_paths(dir, slice_of<Str>(file_name));
            Ast::SourceFile* barrel =
                c->program ? c->program->get_source_file(TsPath::RootedFilePath(index_file)) : nullptr;
            if (!barrel && c->program && c->program->host()) {
                auto [content, ok] = c->program->host()->fs()->read_file(TsPath::RootedFilePath(index_file));
                if (ok) {
                    Ast::SourceFileParseOptions po{};
                    po.file_name = TsPath::RootedFilePath(index_file);
                    barrel = Parser::parse_source_file(po, content, Core::ensure_script_kind_from_file_name(po.file_name));
                }
            }
            if (!barrel) continue;
            HashMap<Str, Str> forwards = make_map<Str, Str>();
            collect_namespace_forwards(barrel, forwards);
            if (auto [name, ok] = forwards.find(module_path); ok) {
                barrel_spec = spec;
                export_name = name;
                return true;
            }
            break;
        }
        dir = TsPath::get_directory_path(dir);
    }
    return false;
}
static void rule_preferBarrelImport(RuleContext& ctx) {
    Options& o = *ctx.opts;
    if (!len(o.barrel_packages)) return;
    for (auto stmt : ctx.sf->statements->nodes) {
        if (!stmt || stmt->kind != Ast::KindImportDeclaration) continue;
        auto decl = stmt->as_import_declaration();
        auto clause_node = decl->import_clause;
        if (!clause_node || clause_node->kind != Ast::KindImportClause) continue;
        auto spec = decl->module_specifier;
        if (!spec || spec->kind != Ast::KindStringLiteral) continue;
        auto clause = clause_node->as_import_clause();
        auto named = clause->named_bindings;
        if (!named) continue;
        Str specifier = spec->text();
        Str pkg{};
        if (import_style_for(o, specifier, pkg) != 2) continue;
        auto* resolved = ctx.c->program ? ctx.c->program->get_resolved_module_from_module_specifier(ctx.sf, spec) : nullptr;
        if (!resolved) continue;
        Str barrel_spec{}, export_name{};
        if (!find_barrel(ctx.c, specifier, resolved->resolved_file_name, barrel_spec, export_name)) continue;
        Str binding = export_name;
        if (named->kind == Ast::KindNamespaceImport) {
            auto ni = named->as_namespace_import();
            if (ni->name() && ni->name()->text() != export_name)
                binding = export_name + Str(" as ") + ni->name()->text();
        }
        bool type_only = clause_node->is_type_only();
        Strings::Builder b;
        b.write_string(type_only ? sstr("import type ") : sstr("import "));
        b.write_string(sstr("{ "));
        b.write_string(binding);
        b.write_string(sstr(" } from \""));
        b.write_string(barrel_spec);
        b.write_string(sstr("\""));
        Str msg = Str("'") + specifier +
                  "' is imported directly, but barrelImportPackages expects named imports from the barrel '" +
                  barrel_spec + "'. Use '" + copy_str(b.view()) + "' instead. effect(preferBarrelImport)";
        add_hit(ctx, spec, msg, 377148);
    }
}

struct PackageDiscovery {
    Str name{};
    bool has_version{};
    Str version{};
    Str directory{};
    bool depends_on_effect{};
};
static void discover_effect_packages(Compiler::Program* prog, Slice<PackageDiscovery>& out) {
    if (!prog) return;
    Collections::Set<Str> seen{};
    for (auto sf : prog->get_source_files()) {
        if (!sf) continue;
        auto meta = prog->get_source_file_meta_data(sf->path_key());
        if (meta.package_json_directory == "") continue;
        auto pkg_path = meta.package_json_directory.resolve_file("package.json");
        auto info = prog->get_package_json_info(pkg_path);
        if (!info || !info->contents) continue;
        auto* pkg = info->contents;
        if (pkg->name.type != PackageJson::JSONValueTypeString) continue;
        Str name = pkg->name.text;
        bool has_version = pkg->version.type == PackageJson::JSONValueTypeString;
        Str version = has_version ? pkg->version.text : Str{};
        Str key = name + Str(has_version ? "\x01" : "\x00") + version;
        if (seen.has(key)) continue;
        seen.add(key);
        bool depends_on_effect = false;
        if (pkg->peer_dependencies.type == PackageJson::JSONValueTypeObject && pkg->peer_dependencies.members &&
            pkg->peer_dependencies.members->has("effect"))
            depends_on_effect = true;
        out.push(PackageDiscovery{name, has_version, version, meta.package_json_directory.as_string(), depends_on_effect});
    }
}
static Str json_quote(Str s) {
    Strings::Builder b;
    b.write_string(sstr("\""));
    for (int i = 0; i < s.n; ++i) {
        unsigned char ch = (unsigned char)s[i];
        if (ch == '"') b.write_string(sstr("\\\""));
        else if (ch == '\\') b.write_string(sstr("\\\\"));
        else if (ch == '\n') b.write_string(sstr("\\n"));
        else if (ch == '\r') b.write_string(sstr("\\r"));
        else if (ch == '\t') b.write_string(sstr("\\t"));
        else if (ch == '<') b.write_string(sstr("\\u003c"));
        else if (ch == '>') b.write_string(sstr("\\u003e"));
        else if (ch == '&') b.write_string(sstr("\\u0026"));
        else if (ch < 0x20) {
            char buf[8];
            snprintf(buf, sizeof buf, "\\u%04x", ch);
            b.write_string(Str(buf, int(strlen(buf))));
        } else b.write_string(s.sub(i, i + 1));
    }
    b.write_string(sstr("\""));
    return copy_str(b.view());
}
struct DuplicatePkg {
    Str name{};
    Str details{};
    Str config_value{};
};
static Slice<DuplicatePkg> compute_duplicate_packages(Compiler::Program* prog, Options& opts) {
    Slice<DuplicatePkg> out{};
    Slice<PackageDiscovery> pkgs{};
    discover_effect_packages(prog, pkgs);
    Slice<Str> names{};
    Slice<Slice<PackageDiscovery>> groups{};
    for (auto& pkg : pkgs) {
        if (pkg.name != "effect" && !pkg.depends_on_effect) continue;
        int idx = -1;
        for (int i = 0; i < len(names); ++i)
            if (names[i] == pkg.name) {
                idx = i;
                break;
            }
        if (idx < 0) {
            idx = len(names);
            names.push(pkg.name);
            groups.push(Slice<PackageDiscovery>{});
        }
        groups[idx].push(pkg);
    }
    // Sort by name for determinism.
    for (int i = 0; i < len(names); ++i)
        for (int j = i + 1; j < len(names); ++j)
            if (Cmp::compare(names[j], names[i]) < 0) {
                Str tn = names[i];
                names[i] = names[j];
                names[j] = tn;
                auto tg = groups[i];
                groups[i] = groups[j];
                groups[j] = tg;
            }
    for (int i = 0; i < len(names); ++i) {
        auto& entries = groups[i];
        if (len(entries) <= 1) continue;
        bool allowed = false;
        for (auto a : opts.allowed_duplicated)
            if (a == names[i]) {
                allowed = true;
                break;
            }
        if (allowed) continue;
        Strings::Builder parts;
        for (int k = 0; k < len(entries); ++k) {
            if (k) parts.write_string(sstr(", "));
            if (entries[k].has_version) parts.write_string(entries[k].version);
            else parts.write_string(sstr("(unknown)"));
            parts.write_string(sstr(" @ "));
            parts.write_string(entries[k].directory);
        }
        Strings::Builder cfg;
        cfg.write_string(sstr("["));
        bool first = true;
        for (auto a : opts.allowed_duplicated) {
            if (!first) cfg.write_string(sstr(", "));
            first = false;
            cfg.write_string(json_quote(a));
        }
        if (!first) cfg.write_string(sstr(", "));
        cfg.write_string(json_quote(names[i]));
        cfg.write_string(sstr("]"));
        out.push(DuplicatePkg{names[i], copy_str(parts.view()), copy_str(cfg.view())});
    }
    return out;
}
struct DupCacheState {
    Compiler::Program* prog{};
    Slice<DuplicatePkg> items{};
    Slice<Str> allowed{};
    bool ready{};
};
static DupCacheState g_dup_cache;
static bool str_slices_equal(Slice<Str> a, Slice<Str> b) {
    if (len(a) != len(b)) return false;
    for (int i = 0; i < len(a); ++i)
        if (a[i] != b[i]) return false;
    return true;
}
static Slice<DuplicatePkg> duplicate_packages_for(Compiler::Program* prog, Options& opts) {
    {
        EffectNativeLock lock(g_effect_mu);
        if (g_dup_cache.ready && g_dup_cache.prog == prog &&
            str_slices_equal(g_dup_cache.allowed, opts.allowed_duplicated))
            return g_dup_cache.items;
    }
    auto items = compute_duplicate_packages(prog, opts);
    EffectNativeLock lock(g_effect_mu);
    g_dup_cache.prog = prog;
    g_dup_cache.items = items;
    g_dup_cache.allowed = opts.allowed_duplicated;
    g_dup_cache.ready = true;
    return items;
}
static void rule_duplicatePackage(RuleContext& ctx) {
    auto entries = duplicate_packages_for(ctx.c->program, *ctx.opts);
    if (!len(entries)) return;
    Ast::Node* target = ctx.sf->as_node();
    if (ctx.sf->statements && len(ctx.sf->statements->nodes)) target = ctx.sf->statements->nodes[0];
    for (auto& e : entries) {
        Str msg = Str("Multiple versions of package `") + e.name + "` were detected: " + e.details +
                  ". Package duplication can change runtime identity and type equality across Effect modules.\nIf "
                  "this is intentional, set the LSP config `allowedDuplicatedPackages` to " +
                  e.config_value + ". effect(duplicatePackage)";
        add_hit(ctx, target, msg, 377051);
    }
}

struct EffectFnOpp {
    Ast::Node* target{};
    Ast::Node* name_identifier{};
    Ast::Node* generator_function{};
    Slice<Ast::Node*> pipe_arguments{};
    Ast::Node* explicit_trace_expression{};
    Str suggested_trace_name{};
    Str inferred_trace_name{};
    Ast::Node* effect_module{};
    bool has_gen_body{};
    bool is_layer_member{};
};
static bool effect_fn_includes(Options& o, const char* variant) {
    for (auto v : o.effect_fn)
        if (v == sstr(variant)) return true;
    return false;
}
static bool is_inside_effect_fn_call(Checker::Checker* c, Ast::Node* fn_node) {
    auto parent = fn_node ? fn_node->parent : nullptr;
    while (parent && Ast::is_parenthesized_expression(parent)) parent = parent->parent;
    if (!parent || parent->kind != Ast::KindCallExpression) return false;
    auto call = parent->as_call_expression();
    if (!call->arguments || len(call->arguments->nodes) == 0 || call->arguments->nodes[0] != fn_node) return false;
    auto callee = skip_parens(call->expression);
    if (!callee) return false;
    if (is_effect_api_ref(c, callee, "Effect", "fn") || is_effect_api_ref(c, callee, "Effect", "fnUntraced") ||
        is_effect_api_ref(c, callee, "Effect", "fnUntracedEager") || is_effect_api_ref(c, callee, "Effect", "fnGen"))
        return true;
    if (callee->kind == Ast::KindCallExpression) {
        auto inner = callee->as_call_expression();
        if (is_effect_api_ref(c, inner->expression, "Effect", "fn") ||
            is_effect_api_ref(c, inner->expression, "Effect", "fnUntraced") ||
            is_effect_api_ref(c, inner->expression, "Effect", "fnUntracedEager") ||
            is_effect_api_ref(c, inner->expression, "Effect", "fnGen"))
            return true;
    }
    return false;
}
static Ast::Node* effect_fn_body_expression(Ast::Node* fn) {
    if (!fn) return nullptr;
    Ast::Node* body = fn->body();
    if (!body) return nullptr;
    if (fn->kind == Ast::KindArrowFunction && body->kind != Ast::KindBlock) return body;
    if (body->kind != Ast::KindBlock) return nullptr;
    auto stmts = body->statements();
    if (len(stmts) != 1 || stmts[0]->kind != Ast::KindReturnStatement) return nullptr;
    return stmts[0]->as_return_statement()->expression;
}
static Ast::Node* try_extract_with_span_expression(Checker::Checker* c, Ast::Node* expr) {
    if (!expr || expr->kind != Ast::KindCallExpression) return nullptr;
    auto call = expr->as_call_expression();
    if (!call->arguments || len(call->arguments->nodes) == 0) return nullptr;
    if (!is_effect_api_ref(c, call->expression, "Effect", "withSpan")) return nullptr;
    return call->arguments->nodes[0];
}
static Ast::Symbol* shorthand_value_symbol(Checker::Checker* c, Ast::Node* shorthand) {
    if (!shorthand || shorthand->kind != Ast::KindShorthandPropertyAssignment) return nullptr;
    auto name = shorthand->as_shorthand_property_assignment()->name();
    if (!name) return nullptr;
    return c->resolve_name(name, name->text(), Ast::SymbolFlagsValue, nullptr, false, false);
}
static bool symbol_declared_in_range(Ast::Symbol* sym, int start, int end) {
    if (!sym) return false;
    for (auto d : sym->declarations())
        if (d && d->pos() >= start && d->end() <= end) return true;
    return false;
}
static bool effect_fn_params_referenced_in(Checker::Checker* c, Ast::Node* fn_node, Slice<Ast::Node*> nodes) {
    if (!len(nodes)) return false;
    auto params = fn_node->parameters();
    if (!len(params)) return false;
    int param_start = params[0]->pos();
    int param_end = params[len(params) - 1]->end();
    bool found = false;
    for (auto root : nodes) {
        walk(root, [&](Ast::Node* current) {
            if (found || !current) return;
            if (current->kind == Ast::KindShorthandPropertyAssignment) {
                if (symbol_declared_in_range(shorthand_value_symbol(c, current), param_start, param_end)) found = true;
                return;
            }
            if (current->kind == Ast::KindIdentifier) {
                auto sym = c->get_symbol_at_location(current);
                if (symbol_declared_in_range(sym, param_start, param_end)) found = true;
            }
        });
    }
    return found;
}
static bool effect_fn_regular_opportunity(Ast::Node* fn, bool layer_member) {
    if (!fn) return false;
    auto body = fn->body();
    if (!body) return false;
    if (fn->kind == Ast::KindArrowFunction) {
        if (body->kind != Ast::KindBlock) return layer_member;
        if (layer_member) return true;
        return body->kind == Ast::KindBlock && len(body->statements()) > 5;
    }
    if (fn->kind == Ast::KindFunctionExpression || fn->kind == Ast::KindFunctionDeclaration) {
        if (body->kind != Ast::KindBlock) return false;
        if (layer_member) return true;
        return len(body->statements()) > 5;
    }
    return false;
}
static bool efo_visit_before(Checker::Checker* c, Ast::Node* current, Ast::Node* fn, Str name_text,
                             Ast::Symbol* symbol) {
    if (!current || current->pos() >= fn->pos() || current->kind == Ast::KindExportDeclaration) return false;
    if (Ast::is_type_node(current)) return false;
    if (current->kind == Ast::KindShorthandPropertyAssignment) {
        auto cur_name = current->name();
        if (cur_name && cur_name->text() == name_text) {
            auto val_sym = shorthand_value_symbol(c, current);
            if (val_sym && same_symbol(c, val_sym, symbol)) return true;
        }
    }
    if (current->kind == Ast::KindIdentifier && current->text() == name_text) {
        auto cur_sym = c->get_symbol_at_location(current);
        if (same_symbol(c, cur_sym, symbol)) return true;
    }
    bool found = false;
    current->for_each_child([&](Ast::Node* child) -> bool {
        if (efo_visit_before(c, child, fn, name_text, symbol)) {
            found = true;
            return true;
        }
        return false;
    });
    return found;
}
static bool effect_fn_referenced_before(Checker::Checker* c, Ast::Node* fn) {
    auto name = fn ? fn->name() : nullptr;
    if (!name) return false;
    auto scope = fn->parent;
    if (!scope) return false;
    if (scope->kind == Ast::KindCaseClause || scope->kind == Ast::KindDefaultClause) {
        scope = scope->parent;
        if (!scope) return false;
    }
    auto symbol = c->get_symbol_at_location(name);
    if (!symbol) return false;
    bool found = false;
    scope->for_each_child([&](Ast::Node* child) -> bool {
        if (efo_visit_before(c, child, fn, name->text(), symbol)) {
            found = true;
            return true;
        }
        return false;
    });
    return found;
}
static Ast::Node* efo_find_ancestor_class(Ast::Node* node) {
    for (auto p = node ? node->parent : nullptr; p; p = p->parent)
        if (p->kind == Ast::KindClassDeclaration) return p;
    return nullptr;
}
static Str efo_service_name(Checker::Checker* c, Ast::Node* expr) {
    if (!expr) return {};
    if (expr->kind == Ast::KindThisKeyword) {
        auto cls = efo_find_ancestor_class(expr);
        if (cls && cls->name()) return cls->name()->text();
    }
    auto sf = Ast::get_source_file_of_node(expr);
    if (!sf) return {};
    return sf->text().sub(error_start(sf, expr), expr->end());
}
static const char* efo_layer_method(Checker::Checker* c, Ast::Node* node) {
    if (is_effect_api_ref(c, node, "Layer", "effect")) return "effect";
    if (is_effect_api_ref(c, node, "Layer", "succeed")) return "succeed";
    if (is_effect_api_ref(c, node, "Layer", "sync")) return "sync";
    return "";
}
static Str efo_verify_layer_call(Checker::Checker* c, Ast::Node* call_expr, const char* method, Ast::Node* impl) {
    if (!call_expr || call_expr->kind != Ast::KindCallExpression) return {};
    auto call = call_expr->as_call_expression();
    Slice<Ast::Node*> args{};
    if (call->arguments) args = call->arguments->nodes;
    if (len(args) >= 2 && args[1] == impl) {
        const char* m = efo_layer_method(c, skip_parens(call->expression));
        if (m && strcmp(m, method) == 0) return efo_service_name(c, args[0]);
    }
    auto callee = skip_parens(call->expression);
    if (callee && callee->kind == Ast::KindCallExpression) {
        auto inner = callee->as_call_expression();
        Slice<Ast::Node*> iargs{};
        if (inner->arguments) iargs = inner->arguments->nodes;
        if (len(iargs) > 0 && len(args) > 0 && args[0] == impl) {
            const char* m = efo_layer_method(c, skip_parens(inner->expression));
            if (m && strcmp(m, method) == 0) return efo_service_name(c, iargs[0]);
        }
    }
    return {};
}
static Str efo_layer_inferred_name(Checker::Checker* c, Ast::Node* node, Str suggested) {
    if (!suggested.n || !node || !node->parent || node->parent->kind != Ast::KindPropertyAssignment) return {};
    auto pa = node->parent->as_property_assignment();
    if (pa->initializer != node) return {};
    auto obj_parent = node->parent->parent;
    if (!obj_parent || obj_parent->kind != Ast::KindObjectLiteralExpression) return {};
    auto obj = obj_parent;
    // succeed: Layer.succeed(tag, obj)
    if (obj->parent && obj->parent->kind == Ast::KindCallExpression) {
        auto svc = efo_verify_layer_call(c, obj->parent, "succeed", obj);
        if (svc.n) return svc + Str(".") + suggested;
    }
    // of: Service.of(obj)
    if (obj->parent && obj->parent->kind == Ast::KindCallExpression) {
        auto call = obj->parent->as_call_expression();
        Slice<Ast::Node*> args{};
    if (call->arguments) args = call->arguments->nodes;
        if (len(args) && args[0] == obj) {
            auto callee = skip_parens(call->expression);
            if (callee && callee->kind == Ast::KindPropertyAccessExpression) {
                auto pa2 = callee->as_property_access_expression();
                if (pa2->name() && pa2->name()->text() == "of" && pa2->expression) {
                    auto t = type_at_node(c, pa2->expression);
                    ServiceParts sp{};
                    if (t && (context_tag(c, t, sp) || service_type(c, t, sp))) {
                        auto svc = efo_service_name(c, pa2->expression);
                        if (svc.n) return svc + Str(".") + suggested;
                    }
                }
            }
        }
    }
    // sync: obj -> ReturnStatement -> Block -> lazy fn -> CallExpression
    auto ret = obj->parent;
    if (ret && ret->kind == Ast::KindReturnStatement) {
        auto block = ret->parent;
        if (block && block->kind == Ast::KindBlock) {
            auto lazy_fn = block->parent;
            if (lazy_fn && (lazy_fn->kind == Ast::KindArrowFunction || lazy_fn->kind == Ast::KindFunctionExpression)) {
                auto call_node = lazy_fn->parent;
                if (call_node && call_node->kind == Ast::KindCallExpression) {
                    auto svc = efo_verify_layer_call(c, call_node, "sync", lazy_fn);
                    if (svc.n) return svc + Str(".") + suggested;
                }
                // effect: lazy_fn is generator inside Effect.gen(...) inside Layer.effect(...)
                if (lazy_fn->kind == Ast::KindFunctionExpression &&
                    lazy_fn->as_function_expression()->asterisk_token) {
                    auto gen_call = lazy_fn->parent;
                    if (gen_call && gen_call->kind == Ast::KindCallExpression) {
                        auto gen_c = gen_call->as_call_expression();
                        if (gen_c->arguments && len(gen_c->arguments->nodes) > 0 &&
                            is_effect_api_ref(c, gen_c->expression, "Effect", "gen")) {
                            auto layer_call = gen_call->parent;
                            if (layer_call && layer_call->kind == Ast::KindCallExpression) {
                                auto svc = efo_verify_layer_call(c, layer_call, "effect", gen_call);
                                if (svc.n) return svc + Str(".") + suggested;
                            }
                        }
                        // service make: Effect.gen(...) is initializer of `make` property in class
                        auto make_pa = gen_call->parent;
                        if (make_pa && make_pa->kind == Ast::KindPropertyAssignment) {
                            auto mp = make_pa->as_property_assignment();
                            if (mp->initializer == gen_call && mp->name() && mp->name()->kind == Ast::KindIdentifier &&
                                mp->name()->text() == "make") {
                                auto cls = efo_find_ancestor_class(make_pa);
                                if (cls && cls->name()) {
                                    Ast::Node* self = nullptr, *cname = nullptr, *key = nullptr;
                                    if (match_context_service_class(c, cls, self, cname, key) && cname) {
                                        return cname->text() + Str(".") + suggested;
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
    }
    return {};
}
static bool effect_fn_inferred_export_name(Checker::Checker* c, Ast::Node* node, Str suggested, Str& out) {
    out = {};
    if (!node || !suggested.n) return false;
    if (Str layer = efo_layer_inferred_name(c, node, suggested); layer.n) {
        out = layer;
        return true;
    }
    if (node->kind == Ast::KindFunctionDeclaration &&
        Ast::has_syntactic_modifier(node, Ast::ModifierFlagsExport)) {
        out = suggested;
        return true;
    }
    if (node->kind == Ast::KindClassDeclaration && Ast::has_syntactic_modifier(node, Ast::ModifierFlagsExport)) {
        // handled elsewhere
    }
    auto parent = node->parent;
    while (parent && Ast::is_parenthesized_expression(parent)) parent = parent->parent;
    if (parent && parent->kind == Ast::KindVariableDeclaration) {
        auto vd = parent->as_variable_declaration();
        if (vd->initializer == node && vd->name_ && vd->name_->kind == Ast::KindIdentifier) {
            auto dl = parent->parent;
            auto vs = dl ? dl->parent : nullptr;
            if (dl && dl->kind == Ast::KindVariableDeclarationList && (dl->flags & Ast::NodeFlagsConst) && vs &&
                vs->kind == Ast::KindVariableStatement &&
                Ast::has_syntactic_modifier(vs, Ast::ModifierFlagsExport)) {
                out = suggested;
                return true;
            }
        }
    }
    return false;
}
static bool parse_effect_fn_opportunity(Checker::Checker* c, Ast::Node* node, Options& o, EffectFnOpp& out) {
    if (!node) return false;
    if (node->kind == Ast::KindFunctionExpression) {
        auto f = node->as_function_expression();
        if (f->asterisk_token || f->name()) return false;
    } else if (node->kind == Ast::KindFunctionDeclaration) {
        if (node->as_function_declaration()->asterisk_token) return false;
    } else if (node->kind != Ast::KindArrowFunction) {
        return false;
    }
    if (node->type()) return false;
    Ast::Node* name_identifier = Ast::get_name_of_declaration(node);
    if (!name_identifier && node->parent && node->parent->kind == Ast::KindPropertyDeclaration)
        name_identifier = node->parent->as_property_declaration()->name();
    if (!name_identifier && node->parent && node->parent->kind == Ast::KindPropertyAssignment) {
        auto pa = node->parent->as_property_assignment();
        if (pa->initializer == node) name_identifier = pa->name();
    }
    if (name_identifier && name_identifier->kind != Ast::KindIdentifier &&
        name_identifier->kind != Ast::KindStringLiteral)
        name_identifier = nullptr;
    if (!name_identifier) return false;
    Str trace_name = name_identifier->text();
    if (!trace_name.n) return false;
    if (is_inside_effect_fn_call(c, node)) return false;
    auto function_type = type_at_node(c, node);
    if (!function_type) return false;
    auto sigs = c->get_signatures_of_type(function_type, Checker::SignatureKindCall);
    if (len(sigs) != 1) return false;
    auto return_type = c->get_return_type_of_signature(sigs[0]);
    auto members = union_members(return_type);
    if (!len(members)) return false;
    for (auto m : members) {
        EffectParts ep{};
        if (!strict_effect_type(c, m, ep)) return false;
    }
    Str suggested = trace_name;
    Str inferred{};
    effect_fn_inferred_export_name(c, node, suggested, inferred);
    bool layer_member = inferred.n && inferred != suggested;
    if (node->kind == Ast::KindFunctionDeclaration && effect_fn_referenced_before(c, node)) return false;
    // Gen opportunity
    auto body_expr = effect_fn_body_expression(node);
    if (body_expr) {
        Ast::Node* subject = body_expr;
        Slice<Ast::Node*> outer_args{};
        auto be = skip_parens(body_expr);
        if (be && be->kind == Ast::KindCallExpression) {
            // Only treat as pipe call when it is a pipe invocation.
            Ast::Node* pipe_subject = nullptr;
            Slice<FlowStep> steps{};
            collect_flow_steps(c, be, steps, pipe_subject, 0);
            bool is_pipe = false;
            auto ccall = be->as_call_expression();
            auto ccallee = skip_parens(ccall->expression);
            if (ccallee && ccallee->kind == Ast::KindPropertyAccessExpression &&
                ccallee->as_property_access_expression()->name() &&
                ccallee->as_property_access_expression()->name()->text() == "pipe")
                is_pipe = true;
            if (ccallee && (is_effect_api_ref(c, ccallee, "Function", "pipe") ||
                            is_effect_package_export(c, ccallee, "pipe")))
                is_pipe = true;
            if (is_pipe && pipe_subject != nullptr) {
                subject = pipe_subject;
                for (auto& st : steps) outer_args.push(st.raw);
            }
        }
        // Effect.gen(...) subject
        auto subj = skip_parens(subject);
        if (subj && subj->kind == Ast::KindCallExpression) {
            auto gcall = subj->as_call_expression();
            if (gcall->arguments && len(gcall->arguments->nodes) > 0 && is_effect_api_ref(c, gcall->expression, "Effect", "gen")) {
                Ast::Node* gbody = nullptr;
                Slice<Ast::Node*> gpipe{};
                if (split_effect_fn_args(gcall->arguments->nodes, gbody, gpipe) && gbody &&
                    gbody->kind == Ast::KindFunctionExpression && gbody->as_function_expression()->asterisk_token) {
                    // options node present?
                    bool has_options = gcall->arguments->nodes[0] != gbody;
                    if (!has_options) {
                        Slice<Ast::Node*> pipe_args{};
                        pipe_args.push_all(gpipe);
                        pipe_args.push_all(outer_args);
                        bool bad = false;
                        for (auto arg : pipe_args)
                            if (!arg || arg->kind == Ast::KindSpreadElement) bad = true;
                        Ast::Node* explicit_trace = nullptr;
                        if (!bad && len(pipe_args))
                            explicit_trace = try_extract_with_span_expression(c, skip_parens(pipe_args[len(pipe_args) - 1]));
                        if (!bad && !(len(pipe_args) && effect_fn_params_referenced_in(c, node, pipe_args))) {
                            Ast::Node* eff_mod = nullptr;
                            auto gcallee = skip_parens(gcall->expression);
                            if (gcallee && gcallee->kind == Ast::KindPropertyAccessExpression)
                                eff_mod = gcallee->as_property_access_expression()->expression;
                            out = EffectFnOpp{node, name_identifier, gbody, pipe_args, explicit_trace, suggested,
                                              inferred, eff_mod, true, layer_member};
                            return true;
                        }
                    }
                }
            }
        }
    }
    if (effect_fn_regular_opportunity(node, layer_member)) {
        out = EffectFnOpp{node, name_identifier, nullptr, {}, nullptr, suggested, inferred, nullptr, false, layer_member};
        return true;
    }
    return false;
}
static Str efo_type_param_string(Ast::Node* fn) {
    auto tps = fn ? fn->type_parameters() : nullptr;
    if (!len(tps)) return {};
    Strings::Builder b;
    b.write_string(sstr("<"));
    bool first = true;
    for (auto tp : tps) {
        if (!tp || tp->kind != Ast::KindTypeParameter) continue;
        auto nm = tp->name();
        if (!nm) continue;
        if (!first) b.write_string(sstr(", "));
        first = false;
        b.write_string(nm->text());
    }
    if (first) return {};
    b.write_string(sstr(">"));
    return copy_str(b.view());
}
static Str efo_param_names(Ast::Node* fn) {
    auto params = fn ? fn->parameters() : nullptr;
    if (!len(params)) return {};
    Strings::Builder b;
    for (int i = 0; i < len(params); ++i) {
        if (i) b.write_string(sstr(", "));
        auto nm = params[i] ? params[i]->name() : nullptr;
        if (nm && nm->kind == Ast::KindIdentifier) b.write_string(nm->text());
        else b.write_string(sstr("_"));
    }
    return copy_str(b.view());
}
static Str efo_expected_signature(RuleContext& ctx, EffectFnOpp& r, const char* fix_name) {
    Str effect_module_name = "Effect";
    if (r.effect_module && r.effect_module->kind == Ast::KindIdentifier) effect_module_name = r.effect_module->text();
    Str tps = efo_type_param_string(r.target);
    Str params = efo_param_names(r.target);
    Strings::Builder fsb;
    if (r.has_gen_body) {
        fsb.write_string(sstr("function*"));
        fsb.write_string(tps);
    } else if (r.target->kind == Ast::KindArrowFunction) {
        fsb.write_string(tps);
    } else {
        fsb.write_string(sstr("function"));
        fsb.write_string(tps);
    }
    fsb.write_string(sstr("("));
    fsb.write_string(params);
    if (r.has_gen_body || r.target->kind != Ast::KindArrowFunction)
        fsb.write_string(sstr(") { ... }"));
    else
        fsb.write_string(sstr(") => { ... }"));
    Str fn_sig = copy_str(fsb.view());
    auto suffix = [&](int count) -> Str {
        return count > 0 ? sstr(", ...pipeTransformations") : Str{};
    };
    Str variant = sstr(fix_name);
    Strings::Builder b;
    if (variant == "withSpan") {
        auto trace = r.explicit_trace_expression;
        Str trace_text{};
        if (trace) trace_text = ctx.sf->text().sub(trace->pos(), trace->end());
        // The trace expression is trimmed of surrounding whitespace by the reference.
        trace_text = Strings::trim_space(trace_text);
        int count = len(r.pipe_arguments) > 0 ? len(r.pipe_arguments) - 1 : 0;
        b.write_string(effect_module_name);
        b.write_string(sstr(".fn("));
        b.write_string(trace_text);
        b.write_string(sstr(")("));
        b.write_string(fn_sig);
        b.write_string(suffix(count));
        b.write_string(sstr(")"));
    } else if (variant == "untraced") {
        b.write_string(effect_module_name);
        b.write_string(sstr(".fnUntraced("));
        b.write_string(fn_sig);
        b.write_string(suffix(len(r.pipe_arguments)));
        b.write_string(sstr(")"));
    } else if (variant == "noSpan") {
        b.write_string(effect_module_name);
        b.write_string(sstr(".fn("));
        b.write_string(fn_sig);
        b.write_string(suffix(len(r.pipe_arguments)));
        b.write_string(sstr(")"));
    } else if (variant == "inferred") {
        b.write_string(effect_module_name);
        b.write_string(sstr(".fn(\""));
        b.write_string(r.inferred_trace_name);
        b.write_string(sstr("\")("));
        b.write_string(fn_sig);
        b.write_string(suffix(len(r.pipe_arguments)));
        b.write_string(sstr(")"));
    } else if (variant == "suggested") {
        b.write_string(effect_module_name);
        b.write_string(sstr(".fn(\""));
        b.write_string(r.suggested_trace_name);
        b.write_string(sstr("\")("));
        b.write_string(fn_sig);
        b.write_string(suffix(len(r.pipe_arguments)));
        b.write_string(sstr(")"));
    } else {
        b.write_string(effect_module_name);
        b.write_string(sstr(".fn("));
        b.write_string(fn_sig);
        b.write_string(sstr(")"));
    }
    return copy_str(b.view());
}
static void rule_effectFnOpportunity(RuleContext& ctx) {
    Options& o = *ctx.opts;
    bool has_span = effect_fn_includes(o, "span");
    bool has_untraced = effect_fn_includes(o, "untraced");
    bool has_no_span = effect_fn_includes(o, "no-span");
    bool has_inferred = effect_fn_includes(o, "inferred-span");
    bool has_suggested = effect_fn_includes(o, "suggested-span");
    if (!has_span && !has_untraced && !has_no_span && !has_inferred && !has_suggested) return;
    for (auto node : collect_nodes(ctx.sf)) {
        if (node->kind != Ast::KindFunctionExpression && node->kind != Ast::KindFunctionDeclaration &&
            node->kind != Ast::KindArrowFunction)
            continue;
        EffectFnOpp r{};
        if (!parse_effect_fn_opportunity(ctx.c, node, o, r)) continue;
        const char* fix = nullptr;
        if (has_span && r.explicit_trace_expression) fix = "withSpan";
        else if (has_untraced && r.generator_function) fix = "untraced";
        else if (has_no_span) fix = "noSpan";
        else if (!r.explicit_trace_expression) {
            if (has_inferred && r.inferred_trace_name.n) fix = "inferred";
            else if (has_suggested && r.suggested_trace_name.n &&
                     (!has_inferred || r.suggested_trace_name != r.inferred_trace_name))
                fix = "suggested";
        }
        if (!fix) continue;
        Str expected = efo_expected_signature(ctx, r, fix);
        Str msg = Str("This expression can be rewritten in the reusable function form `") + expected +
                  "`. effect(effectFnOpportunity)";
        add_hit(ctx, r.name_identifier, msg, 377047);
    }
}


// apiStabilityLeak: 377137 (v4, maintainers)
struct StabilityDep {
    Str name{};
    Ast::Node* decl{};
    int level{};
};
static int stability_level_of_tag(Str tag) {
    if (tag == "experimental") return 2;
    if (tag == "unstable") return 1;
    return 0;
}
static const char* stability_level_name(int level) { return level >= 2 ? "experimental" : "unstable"; }
static bool declaration_internal_tag(Ast::SourceFile* sf, Ast::Node* decl) {
    if (!decl) return false;
    if (jsdoc_has_tag(decl, "internal")) return true;
    if (auto stmt = enclosing_variable_statement_of(decl))
        if (jsdoc_has_tag(stmt, "internal")) return true;
    return false;
}
static bool stability_symbol_internal(Ast::Symbol* sym) {
    if (!sym) return false;
    bool any = false;
    for (auto d : sym->declarations()) {
        if (!d || d->kind == Ast::KindSourceFile) continue;
        auto f = Ast::get_source_file_of_node(d);
        if (!f) continue;
        any = true;
        if (!declaration_internal_tag(f, d)) return false;
    }
    if (!any) {
        auto vd = sym->value_declaration();
        if (vd) {
            auto f = Ast::get_source_file_of_node(vd);
            any = true;
            if (!declaration_internal_tag(f, vd)) return false;
        }
    }
    return any;
}
static Ast::Symbol* st_module_of_specifier(Checker::Checker* c, Ast::Node* from_node, Ast::Node* specifier) {
    if (!c || !c->program || !from_node || !specifier) return nullptr;
    auto sf = Ast::get_source_file_of_node(from_node);
    if (!sf) return nullptr;
    auto* resolved = c->program->get_resolved_module_from_module_specifier(sf, specifier);
    if (!resolved) return nullptr;
    auto* msf = c->program->get_source_file_for_resolved_module(resolved);
    if (!msf) return nullptr;
    return c->get_symbol_of_declaration(msf->as_node());
}
static Ast::Node* st_forwarding_statement(Ast::Node* decl) {
    auto parent = decl ? decl->parent : nullptr;
    if (!parent) return nullptr;
    if (parent->kind == Ast::KindExportDeclaration) return parent;
    auto gp = parent->parent;
    if (gp && gp->kind == Ast::KindExportDeclaration) return gp;
    return nullptr;
}
struct StModuleSym {
    Ast::Symbol* module{};
    Ast::Symbol* symbol{};
};
static bool st_visit_has(Slice<StModuleSym>& visiting, Ast::Symbol* module, Ast::Symbol* symbol) {
    for (auto& v : visiting)
        if (v.module == module && v.symbol == symbol) return true;
    return false;
}
static bool stability_export_internal(Checker::Checker* c, Ast::Symbol* module, Ast::Symbol* symbol,
                                      Slice<StModuleSym>& visiting);
static bool st_aliased_target_internal(Checker::Checker* c, Ast::Symbol* module, Ast::Symbol* symbol,
                                       Slice<StModuleSym>& visiting) {
    if (!symbol || !(symbol->flags() & Ast::SymbolFlagsAlias)) return false;
    if (!symbol_has_alias_declaration(symbol)) return false;
    auto* target = c->get_immediate_aliased_symbol(symbol);
    if (!target || target == symbol) return false;
    return stability_export_internal(c, module, target, visiting);
}
static bool st_decl_path_internal(Checker::Checker* c, Ast::Symbol* module, Ast::Symbol* symbol, Ast::Node* decl,
                                  Slice<StModuleSym>& visiting) {
    auto sf = Ast::get_source_file_of_node(decl);
    if (declaration_internal_tag(sf, decl)) return true;
    auto stmt = st_forwarding_statement(decl);
    if (stmt) {
        auto ssf = Ast::get_source_file_of_node(stmt);
        if (declaration_internal_tag(ssf, stmt)) return true;
    }
    switch (decl->kind) {
        case Ast::KindExportSpecifier: {
            Ast::Symbol* target_module = module;
            if (stmt && stmt->kind == Ast::KindExportDeclaration) {
                auto ed = stmt->as_export_declaration();
                if (ed->module_specifier) {
                    target_module = st_module_of_specifier(c, stmt, ed->module_specifier);
                    if (!target_module) return false;
                }
            }
            return st_aliased_target_internal(c, target_module, symbol, visiting);
        }
        case Ast::KindExportAssignment:
            return st_aliased_target_internal(c, module, symbol, visiting);
        case Ast::KindImportSpecifier:
        case Ast::KindImportClause: {
            Ast::Node* cur = decl;
            Ast::Symbol* target_module = nullptr;
            while (cur) {
                if (cur->kind == Ast::KindImportDeclaration) {
                    auto id = cur->as_import_declaration();
                    if (id->module_specifier)
                        target_module = st_module_of_specifier(c, cur, id->module_specifier);
                    break;
                }
                if (cur->kind == Ast::KindSourceFile || cur->kind == Ast::KindModuleBlock) break;
                cur = cur->parent;
            }
            if (!target_module) return false;
            return st_aliased_target_internal(c, target_module, symbol, visiting);
        }
        case Ast::KindImportEqualsDeclaration: {
            if (!(symbol->flags() & Ast::SymbolFlagsAlias) || !symbol_has_alias_declaration(symbol)) return false;
            auto* target = c->get_immediate_aliased_symbol(symbol);
            if (!target || target == symbol) return false;
            bool any_module = false;
            for (auto d : target->declarations()) {
                auto f = Ast::get_source_file_of_node(d);
                if (!f) continue;
                auto msym = c->get_symbol_of_declaration(f->as_node());
                if (!msym) continue;
                any_module = true;
                if (!stability_export_internal(c, msym, target, visiting)) return false;
            }
            return any_module;
        }
        default: return false;
    }
}
static bool stability_export_internal(Checker::Checker* c, Ast::Symbol* module, Ast::Symbol* symbol,
                                      Slice<StModuleSym>& visiting) {
    if (!c || !module || !symbol) return false;
    if (st_visit_has(visiting, module, symbol)) return true;
    visiting.push(StModuleSym{module, symbol});
    Slice<Ast::SourceFile*> files{};
    Slice<Ast::Node*> export_statements{};
    auto add_file = [&](Ast::SourceFile* f) {
        if (!f) return;
        for (auto x : files)
            if (x == f) return;
        files.push(f);
    };
    for (auto d : module->declarations()) {
        if (!d) continue;
        if (d->kind == Ast::KindSourceFile) {
            add_file(d->as_source_file());
            if (d->as_source_file()->statements)
                for (auto st : d->as_source_file()->statements->nodes) export_statements.push(st);
        } else if (d->kind == Ast::KindModuleDeclaration) {
            add_file(Ast::get_source_file_of_node(d));
            Ast::Node* block = d;
            while (block && block->kind == Ast::KindModuleDeclaration) {
                auto body = block->body();
                if (!body) {
                    block = nullptr;
                    break;
                }
                if (body->kind == Ast::KindModuleBlock) {
                    block = body;
                    break;
                }
                block = body;
            }
            if (block && block->kind == Ast::KindModuleBlock)
                for (auto st : block->as_module_block()->statements->nodes) export_statements.push(st);
        }
    }
    bool result = false;
    if (len(files) == 0) goto done;
    {
        bool found = false;
        for (auto d : symbol->declarations()) {
            auto f = Ast::get_source_file_of_node(d);
            if (!f) continue;
            bool in_files = false;
            for (auto ff : files)
                if (ff == f) {
                    in_files = true;
                    break;
                }
            if (!in_files) continue;
            found = true;
            if (!st_decl_path_internal(c, module, symbol, d, visiting)) {
                result = false;
                goto done;
            }
        }
        if (found) {
            auto* exported = member_in_module_exports(c, module, symbol->name());
            if (exported && native_same_reference(c, exported, symbol)) {
                result = true;
                goto done;
            }
        }
        for (auto stmt : export_statements) {
            if (!stmt || stmt->kind != Ast::KindExportDeclaration) continue;
            auto ed = stmt->as_export_declaration();
            if (ed->export_clause) continue;
            auto ms = ed->module_specifier;
            if (!ms) continue;
            auto* target_module = st_module_of_specifier(c, stmt, ms);
            if (!target_module) continue;
            auto* exported = member_in_module_exports(c, target_module, symbol->name());
            if (!exported || !same_symbol(c, exported, symbol)) continue;
            found = true;
            if (jsdoc_has_tag(stmt, "internal")) continue;
            if (!stability_export_internal(c, target_module, exported, visiting)) {
                result = false;
                goto done;
            }
        }
        result = found;
    }
done:
    visiting.pop();
    return result;
}
static bool st_optional_tagged_base(Checker::Checker* c, Ast::Symbol* symbol);
static Str st_boundary_name(Ast::Node* n);

enum class StTypeInspect { Shallow, Expand };

struct StTypeWalker {
    Checker::Checker* c{};
    int ceiling{};
    Slice<StabilityDep>* out{};
    Ast::Symbol* root{};
    Collections::Set<Checker::Type*> active_types{};
    Collections::Set<Ast::Symbol*> active_symbols{};
    Collections::Set<Checker::Signature*> active_sigs{};
    int work{};
    int max_work{24000};
};

static bool st_decl_is_non_public(Ast::Node* decl) {
    if (!decl) return false;
    if (Ast::has_syntactic_modifier(decl, Ast::ModifierFlagsPrivate | Ast::ModifierFlagsProtected)) return true;
    auto name = Ast::get_name_of_declaration(decl);
    if (name && name->kind == Ast::KindPrivateIdentifier) return true;
    return false;
}

static bool st_symbol_is_non_public(Checker::Checker* c, Ast::Symbol* sym) {
    if (!sym) return true;
    if (stability_symbol_internal(sym)) return true;
    for (auto d : sym->declarations()) {
        if (!d) continue;
        if (st_decl_is_non_public(d)) return true;
        auto name = Ast::get_name_of_declaration(d);
        if (name && name->kind == Ast::KindPrivateIdentifier) return true;
    }
    return false;
}

static bool st_should_inspect_symbol(Checker::Checker* c, Ast::Symbol* sym) {
    if (!c || !sym) return false;
    if (len(sym->declarations()) == 0) return false;
    return !is_default_library_symbol(c, sym);
}

static void st_type_add_dep(StTypeWalker& w, Str name, Ast::Node* decl, int level) {
    if (level <= w.ceiling || !name.n) return;
    for (auto& dep : *w.out) {
        if (dep.name == name) {
            if (level > dep.level) {
                dep.level = level;
                dep.decl = decl;
            }
            return;
        }
    }
    w.out->push(StabilityDep{name, decl, level});
}

static bool st_type_record_symbol_tag(StTypeWalker& w, Ast::Symbol* sym) {
    if (!w.c || !sym) return false;
    Ast::Symbol* resolved = stability_resolve_alias(w.c, sym);
    if (!resolved) resolved = sym;
    StabilityInfo info = declared_stability_of_symbol(w.c, sym);
    if (!info.decl) return false;
    if (same_symbol(w.c, sym, w.root) || same_symbol(w.c, resolved, w.root)) return true;
    int level = stability_level_of_tag(info.tag);
    Str name = resolved->name();
    if (!name.n && info.decl) name = st_boundary_name(info.decl);
    if (!name.n) name = sym->name();
    st_type_add_dep(w, name, info.decl, level);
    return true;
}

static bool st_type_record_decl_tag(StTypeWalker& w, Ast::Node* decl, Str fallback_name) {
    if (!decl) return false;
    Str tag = declaration_stability_tag_full(Ast::get_source_file_of_node(decl), decl);
    if (!tag.n) return false;
    int level = stability_level_of_tag(tag);
    Str name = st_boundary_name(decl);
    if (!name.n) name = fallback_name;
    st_type_add_dep(w, name, decl, level);
    return true;
}

static Ast::Symbol* st_declaring_class_of_decl(Checker::Checker* c, Ast::Node* decl) {
    if (!c || !decl) return nullptr;
    auto parent = decl->parent;
    if (!parent) return nullptr;
    if (parent->kind == Ast::KindInterfaceDeclaration || parent->kind == Ast::KindClassDeclaration ||
        parent->kind == Ast::KindClassExpression)
        return c->get_symbol_of_declaration(parent);
    return nullptr;
}

static Ast::Symbol* st_member_declaring_symbol(Checker::Checker* c, Ast::Symbol* member) {
    if (!c || !member) return nullptr;
    for (auto d : member->declarations()) {
        if (auto owner = st_declaring_class_of_decl(c, d)) return owner;
    }
    return nullptr;
}

static bool st_declaration_belongs_to_symbol(Checker::Checker* c, Ast::Node* decl, Ast::Symbol* sym) {
    if (!c || !decl || !sym) return false;
    for (auto d : sym->declarations())
        if (d == decl) return true;
    return false;
}

static Ast::Symbol* st_type_child_boundary_symbol(Checker::Checker* c, Checker::Type* t) {
    if (!c || !t) return nullptr;
    if (t->alias && t->alias->symbol_) {
        StabilityInfo info = declared_stability_of_symbol(c, t->alias->symbol_);
        if (info.decl) return t->alias->symbol_;
    }
    Ast::Symbol* sym = t->symbol();
    if (!sym && (t->object_flags() & Checker::ObjectFlagsReference) && t->target()) sym = t->target()->symbol();
    if (sym && declared_stability_of_symbol(c, sym).decl) return sym;
    return nullptr;
}

static Str st_signature_display_name(Checker::Signature* raw) {
    if (!raw) return {};
    Ast::Node* decl = raw->declaration_;
    if (decl) {
        auto name = Ast::get_name_of_declaration(decl);
        if (name) {
            Str n = Scanner::get_text_of_node(name);
            if (n.n) return n;
        }
        if (decl->kind == Ast::KindCallSignature) return sstr("call signature");
        if (decl->kind == Ast::KindConstructSignature) return sstr("construct signature");
        if (decl->kind == Ast::KindIndexSignature) return sstr("index signature");
    }
    if (raw->flags & Checker::SignatureFlagsConstruct) return sstr("constructor");
    return sstr("call signature");
}

static Str st_member_display_name(Ast::Symbol* member) {
    if (!member) return {};
    Str name = member->name();
    if (name.n) return name;
    for (auto d : member->declarations()) {
        Str n = st_boundary_name(d);
        if (n.n) return n;
    }
    return sstr("call signature");
}

static Checker::Signature* st_raw_signature(Checker::Signature* sig) {
    Checker::Signature* current = sig;
    for (int i = 0; current && current->target && current->target != current && i < 64; ++i)
        current = current->target;
    return current ? current : sig;
}

static void st_type_walk(StTypeWalker& w, Checker::Type* t, StTypeInspect inspect,
                         Ast::Symbol* sig_owner = nullptr);
static void st_type_walk_member(StTypeWalker& w, Checker::Type* owner_type, Ast::Symbol* member,
                                Ast::Symbol* owner_sym);

static void st_type_walk_child_args(StTypeWalker& w, Checker::Type* t) {
    if (!w.c || !t) return;
    if (t->alias) {
        for (auto arg : t->alias->type_arguments_) {
            if (arg && arg != t) st_type_walk(w, arg, StTypeInspect::Shallow);
        }
    }
    if (t->object_flags() & Checker::ObjectFlagsReference) {
        auto args = w.c->get_type_arguments(t);
        for (auto arg : args) {
            if (arg && arg != t) st_type_walk(w, arg, StTypeInspect::Shallow);
        }
    }
}

static bool st_signature_boundary(StTypeWalker& w, Checker::Signature* raw, Ast::Symbol* owner) {
    if (!w.c || !raw) return false;
    Ast::Node* decl = raw->declaration_;
    if (!decl) return false;
    if (st_decl_is_non_public(decl)) return true;
    Str tag = declaration_stability_tag_full(Ast::get_source_file_of_node(decl), decl);
    if (tag.n) {
        bool belongs = owner && st_declaration_belongs_to_symbol(w.c, decl, owner);
        if (!belongs) {
            st_type_add_dep(w, st_signature_display_name(raw), decl, stability_level_of_tag(tag));
        }
        return !belongs;
    }
    if (owner && st_declaration_belongs_to_symbol(w.c, decl, owner)) return false;
    Ast::Symbol* declaring = st_declaring_class_of_decl(w.c, decl);
    if (declaring && (!owner || !same_symbol(w.c, declaring, owner))) {
        if (st_type_record_symbol_tag(w, declaring)) return true;
    }
    return false;
}

static void st_type_walk_signature(StTypeWalker& w, Checker::Signature* sig, Ast::Symbol* owner) {
    if (!w.c || !sig) return;
    Checker::Signature* raw = st_raw_signature(sig);
    if (!raw) return;
    if (w.active_sigs.has(raw)) return;
    if (++w.work > w.max_work) return;
    w.active_sigs.add(raw);
    if (st_signature_boundary(w, raw, owner)) {
        w.active_sigs.delete_(raw);
        return;
    }
    for (auto tp : raw->type_parameters()) st_type_walk(w, tp, StTypeInspect::Shallow);
    if (auto this_param = sig->this_parameter()) {
        if (auto tt = w.c->get_type_of_symbol(this_param)) st_type_walk(w, tt, StTypeInspect::Shallow);
    } else if (auto this_param = raw->this_parameter()) {
        if (auto tt = w.c->get_type_of_symbol(this_param)) st_type_walk(w, tt, StTypeInspect::Shallow);
    }
    auto concrete_params = sig->parameters;
    auto raw_params = raw->parameters;
    int count = len(concrete_params) ? len(concrete_params) : len(raw_params);
    for (int i = 0; i < count; ++i) {
        Ast::Symbol* ps = i < len(concrete_params) ? concrete_params[i] : raw_params[i];
        if (!ps) continue;
        if (auto pt = w.c->get_type_of_symbol(ps)) st_type_walk(w, pt, StTypeInspect::Shallow);
    }
    Checker::Type* ret = w.c->get_return_type_of_signature(sig);
    if (!ret && raw != sig) ret = w.c->get_return_type_of_signature(raw);
    if (ret) st_type_walk(w, ret, StTypeInspect::Shallow);
    w.active_sigs.delete_(raw);
}

static void st_type_walk_member(StTypeWalker& w, Checker::Type* owner_type, Ast::Symbol* member,
                                Ast::Symbol* owner_sym) {
    if (!w.c || !member) return;
    if (member->flags() & Ast::SymbolFlagsTypeParameter) return;
    if (st_symbol_is_non_public(w.c, member)) return;
    Ast::Symbol* declaring = st_member_declaring_symbol(w.c, member);
    if (declaring && owner_sym && !same_symbol(w.c, declaring, owner_sym)) {
        if (st_optional_tagged_base(w.c, declaring)) return;
        if (st_type_record_symbol_tag(w, declaring)) return;
    }
    for (auto d : member->declarations()) {
        if (st_type_record_decl_tag(w, d, st_member_display_name(member))) return;
    }
    Checker::Type* member_type = nullptr;
    if (owner_type) {
        Str name = member->name();
        if (name.n) member_type = w.c->get_type_of_property_of_type(owner_type, name);
    }
    if (!member_type) member_type = w.c->get_type_of_symbol(member);
    if (member_type) st_type_walk(w, member_type, StTypeInspect::Shallow, member);
}

static void st_type_walk_index_info(StTypeWalker& w, Checker::IndexInfo* info, Ast::Symbol* owner) {
    if (!w.c || !info) return;
    Ast::Node* decl = info->declaration;
    if (decl) {
        if (st_decl_is_non_public(decl)) return;
        if (st_type_record_decl_tag(w, decl, sstr("index signature"))) return;
        Ast::Symbol* declaring = st_declaring_class_of_decl(w.c, decl);
        if (declaring && owner && !same_symbol(w.c, declaring, owner)) {
            if (st_optional_tagged_base(w.c, declaring)) return;
            if (st_type_record_symbol_tag(w, declaring)) return;
        }
    }
    if (info->key_type) st_type_walk(w, info->key_type, StTypeInspect::Shallow);
    if (info->value_type) st_type_walk(w, info->value_type, StTypeInspect::Shallow);
}

static void st_type_walk_heritage_base(StTypeWalker& w, Checker::Type* base, StTypeInspect inspect);

static void st_collect_declaration_surface(StTypeWalker& w, Checker::Type* t, StTypeInspect inspect,
                                           Ast::Symbol* owner_sym) {
    if (!w.c || !t) return;
    if (!owner_sym) owner_sym = t->symbol();
    if (!st_should_inspect_symbol(w.c, owner_sym)) return;
    st_type_record_symbol_tag(w, owner_sym);
    if (w.active_symbols.has(owner_sym)) return;
    w.active_symbols.add(owner_sym);
    if (inspect == StTypeInspect::Shallow) {
        for (int kind = 0; kind < 2; ++kind) {
            auto sigs = w.c->get_signatures_of_type(t, (Checker::SignatureKind)kind);
            for (auto sig : sigs) st_type_walk_signature(w, sig, owner_sym);
        }
        auto bases = w.c->get_base_types(t);
        for (auto base : bases) st_type_walk_heritage_base(w, base, StTypeInspect::Shallow);
        w.active_symbols.delete_(owner_sym);
        return;
    }
    if (t->object_flags() & Checker::ObjectFlagsInterface) {
        auto it = t->as_interface_type();
        for (auto tp : it->local_type_parameters()) st_type_walk(w, tp, StTypeInspect::Shallow);
    }
    auto props = w.c->get_properties_of_type(t);
    for (auto prop : props) st_type_walk_member(w, t, prop, owner_sym);
    for (int kind = 0; kind < 2; ++kind) {
        auto sigs = w.c->get_signatures_of_type(t, (Checker::SignatureKind)kind);
        for (auto sig : sigs) st_type_walk_signature(w, sig, owner_sym);
    }
    auto infos = w.c->get_index_infos_of_type(t);
    for (auto info : infos) st_type_walk_index_info(w, info, owner_sym);
    auto bases = w.c->get_base_types(t);
    for (auto base : bases) st_type_walk_heritage_base(w, base, StTypeInspect::Expand);
    w.active_symbols.delete_(owner_sym);
}

static void st_type_walk_tagged_heritage(StTypeWalker& w, Checker::Type* target,
                                         Collections::Set<Checker::Type*>& seen) {
    if (!w.c || !target || seen.has(target)) return;
    if (!(target->object_flags() & (Checker::ObjectFlagsClass | Checker::ObjectFlagsInterface))) return;
    seen.add(target);
    auto bases = w.c->get_base_types(target);
    for (auto base : bases) {
        if (!base) continue;
        Checker::Type* base_target = base;
        if ((base->object_flags() & Checker::ObjectFlagsReference) && base->target()) base_target = base->target();
        if (!(base_target->object_flags() & (Checker::ObjectFlagsClass | Checker::ObjectFlagsInterface))) continue;
        Ast::Symbol* ts = base_target->symbol();
        if (st_optional_tagged_base(w.c, ts)) continue;
        Ast::Symbol* boundary = nullptr;
        if (base->alias && base->alias->symbol_ &&
            declared_stability_of_symbol(w.c, base->alias->symbol_).decl)
            boundary = base->alias->symbol_;
        else if (ts && declared_stability_of_symbol(w.c, ts).decl)
            boundary = ts;
        if (boundary) {
            st_type_record_symbol_tag(w, boundary);
            st_type_walk_child_args(w, base);
            continue;
        }
        st_type_walk_tagged_heritage(w, base_target, seen);
    }
}

static void st_type_walk_concrete_reference(StTypeWalker& w, Checker::Type* t) {
    if (!w.c || !t) return;
    Checker::Type* target = t->target();
    Ast::Symbol* target_sym = target ? target->symbol() : nullptr;
    Ast::Symbol* owner_sym = target_sym ? target_sym : t->symbol();
    if (!st_should_inspect_symbol(w.c, target_sym ? target_sym : owner_sym)) return;
    auto props = w.c->get_properties_of_type(t);
    for (auto prop : props) st_type_walk_member(w, t, prop, owner_sym);
    for (int kind = 0; kind < 2; ++kind) {
        auto sigs = w.c->get_signatures_of_type(t, (Checker::SignatureKind)kind);
        for (auto sig : sigs) st_type_walk_signature(w, sig, owner_sym);
    }
    auto infos = w.c->get_index_infos_of_type(t);
    for (auto info : infos) st_type_walk_index_info(w, info, owner_sym);
    Collections::Set<Checker::Type*> seen{};
    st_type_walk_tagged_heritage(w, target, seen);
}

static void st_type_walk_heritage_base(StTypeWalker& w, Checker::Type* base, StTypeInspect inspect) {
    if (!w.c || !base) return;
    if (base->flags() & Checker::TypeFlagsIntersection) {
        bool boundary = false;
        if (base->alias && base->alias->symbol_ &&
            declared_stability_of_symbol(w.c, base->alias->symbol_).decl)
            boundary = true;
        else if (base->symbol() && declared_stability_of_symbol(w.c, base->symbol()).decl)
            boundary = true;
        if (boundary) {
            Ast::Symbol* b = base->alias && base->alias->symbol_ ? (Ast::Symbol*)base->alias->symbol_
                                                                 : base->symbol();
            st_type_record_symbol_tag(w, b);
            st_type_walk_child_args(w, base);
            return;
        }
        st_type_walk_child_args(w, base);
        for (auto part : base->types()) st_type_walk_heritage_base(w, part, inspect);
        return;
    }
    Checker::Type* target = base;
    if ((base->object_flags() & Checker::ObjectFlagsReference) && base->target()) target = base->target();
    if (!(target->object_flags() & (Checker::ObjectFlagsClass | Checker::ObjectFlagsInterface))) {
        st_type_walk(w, base, StTypeInspect::Shallow);
        return;
    }
    Ast::Symbol* ts = target->symbol();
    if (st_optional_tagged_base(w.c, ts)) return;
    Ast::Symbol* boundary = nullptr;
    if (base->alias && base->alias->symbol_ && declared_stability_of_symbol(w.c, base->alias->symbol_).decl)
        boundary = base->alias->symbol_;
    else if (ts && declared_stability_of_symbol(w.c, ts).decl)
        boundary = ts;
    if (boundary) {
        st_type_record_symbol_tag(w, boundary);
        st_type_walk_child_args(w, base);
        return;
    }
    if (inspect == StTypeInspect::Shallow) {
        st_collect_declaration_surface(w, target, StTypeInspect::Shallow, ts);
    } else if ((base->object_flags() & Checker::ObjectFlagsReference) && base->target() && base->target() != base) {
        st_type_walk_concrete_reference(w, base);
    } else {
        st_collect_declaration_surface(w, target, StTypeInspect::Expand, ts);
    }
}

static void st_type_walk_class_static(StTypeWalker& w, Checker::Type* t, StTypeInspect inspect) {
    if (!w.c || !t) return;
    Ast::Symbol* sym = t->symbol();
    if (!sym || !st_should_inspect_symbol(w.c, sym)) return;
    st_type_record_symbol_tag(w, sym);
    if (inspect == StTypeInspect::Expand) {
        if (auto instance = w.c->get_declared_type_of_symbol(sym))
            st_type_walk(w, instance, StTypeInspect::Expand);
        auto props = w.c->get_properties_of_type(t);
        for (auto prop : props) {
            if (!prop) continue;
            Str n = prop->name();
            if (n == "prototype") continue;
            st_type_walk_member(w, t, prop, sym);
        }
    }
    for (int kind = 0; kind < 2; ++kind) {
        auto sigs = w.c->get_signatures_of_type(t, (Checker::SignatureKind)kind);
        for (auto sig : sigs) st_type_walk_signature(w, sig, sym);
    }
}

static void st_type_walk_mapped(StTypeWalker& w, Checker::Type* t) {
    if (!w.c || !t) return;
    if (auto sym = t->symbol()) st_type_record_symbol_tag(w, sym);
    auto mapped = t->as_mapped_type();
    if (mapped) {
        if (mapped->constraint_type) st_type_walk(w, mapped->constraint_type, StTypeInspect::Shallow);
        if (mapped->name_type) st_type_walk(w, mapped->name_type, StTypeInspect::Shallow);
        if (mapped->template_type) st_type_walk(w, mapped->template_type, StTypeInspect::Shallow);
    }
    Ast::Symbol* owner = t->symbol();
    auto props = w.c->get_properties_of_type(t);
    for (auto prop : props) st_type_walk_member(w, t, prop, owner);
}

static void st_type_walk_body(StTypeWalker& w, Checker::Type* t, StTypeInspect inspect,
                              Ast::Symbol* sig_owner) {
    if (!w.c || !t) return;
    if (inspect == StTypeInspect::Shallow) {
        if (Ast::Symbol* boundary = st_type_child_boundary_symbol(w.c, t)) {
            st_type_record_symbol_tag(w, boundary);
            st_type_walk_child_args(w, t);
            return;
        }
    }
    if (t->alias) {
        st_type_record_symbol_tag(w, t->alias->symbol_);
        for (auto arg : t->alias->type_arguments_) {
            if (arg && arg != t) st_type_walk(w, arg, StTypeInspect::Shallow);
        }
    }
    auto flags = t->flags();
    if (flags & Checker::TypeFlagsTypeParameter) {
        if (auto sym = t->symbol()) st_type_record_symbol_tag(w, sym);
        if (auto constraint = w.c->get_constraint_of_type_parameter(t))
            st_type_walk(w, constraint, StTypeInspect::Shallow);
        if (auto def = w.c->get_default_from_type_parameter(t))
            st_type_walk(w, def, StTypeInspect::Shallow);
        return;
    }
    if (flags & Checker::TypeFlagsUnionOrIntersection) {
        for (auto part : t->types()) st_type_walk(w, part, StTypeInspect::Shallow);
        return;
    }
    if (flags & Checker::TypeFlagsConditional) {
        auto cond = t->as_conditional_type();
        if (cond->resolved_true_type) st_type_walk(w, cond->resolved_true_type, StTypeInspect::Shallow);
        if (cond->resolved_false_type) st_type_walk(w, cond->resolved_false_type, StTypeInspect::Shallow);
        if (!cond->resolved_true_type && !cond->resolved_false_type) {
            if (cond->check_type) st_type_walk(w, cond->check_type, StTypeInspect::Shallow);
            if (cond->extends_type) st_type_walk(w, cond->extends_type, StTypeInspect::Shallow);
        }
        return;
    }
    if (flags & Checker::TypeFlagsIndexedAccess) {
        auto ia = t->as_indexed_access_type();
        if (ia->object_type) st_type_walk(w, ia->object_type, StTypeInspect::Shallow);
        if (ia->index_type) st_type_walk(w, ia->index_type, StTypeInspect::Shallow);
        return;
    }
    if (flags & Checker::TypeFlagsIndex) {
        if (auto idx = t->as_index_type()) st_type_walk(w, idx->target_, StTypeInspect::Shallow);
        return;
    }
    if (flags & Checker::TypeFlagsTemplateLiteral) {
        auto tl = t->as_template_literal_type();
        for (auto part : tl->types_) st_type_walk(w, part, StTypeInspect::Shallow);
        return;
    }
    if (flags & Checker::TypeFlagsStringMapping) {
        if (auto sym = t->symbol()) st_type_record_symbol_tag(w, sym);
        st_type_walk(w, t->as_string_mapping_type()->target_, StTypeInspect::Shallow);
        return;
    }
    if (flags & Checker::TypeFlagsSubstitution) {
        auto sub = t->as_substitution_type();
        if (sub->base_type) st_type_walk(w, sub->base_type, StTypeInspect::Shallow);
        if (sub->constraint) st_type_walk(w, sub->constraint, StTypeInspect::Shallow);
        return;
    }
    if (flags & Checker::TypeFlagsObject) {
        auto oflags = t->object_flags();
        if (oflags & (Checker::ObjectFlagsReverseMapped | Checker::ObjectFlagsEvolvingArray)) return;
        if (oflags & Checker::ObjectFlagsInstantiationExpressionType) {
            Ast::Symbol* owner = sig_owner ? sig_owner : t->symbol();
            for (int kind = 0; kind < 2; ++kind) {
                auto sigs = w.c->get_signatures_of_type(t, (Checker::SignatureKind)kind);
                for (auto sig : sigs) st_type_walk_signature(w, sig, owner);
            }
            return;
        }
        if (oflags & (Checker::ObjectFlagsClass | Checker::ObjectFlagsInterface)) {
            st_collect_declaration_surface(w, t, inspect, t->symbol());
            return;
        }
        if ((oflags & Checker::ObjectFlagsAnonymous) && t->symbol() &&
            (t->symbol()->flags() & Ast::SymbolFlagsClass)) {
            st_type_walk_class_static(w, t, inspect);
            return;
        }
        if (auto sym = t->symbol()) {
            if (sym->flags() & (Ast::SymbolFlagsModule | Ast::SymbolFlagsValueModule |
                                Ast::SymbolFlagsNamespaceModule)) {
                st_type_record_symbol_tag(w, sym);
                return;
            }
        }
        if ((oflags & Checker::ObjectFlagsReference) && t->target() && t->target() != t) {
            Checker::Type* target = t->target();
            Ast::Symbol* target_sym = target->symbol();
            if (st_should_inspect_symbol(w.c, target_sym)) st_type_record_symbol_tag(w, target_sym);
            st_type_walk_child_args(w, t);
            if (target->object_flags() & (Checker::ObjectFlagsClass | Checker::ObjectFlagsInterface)) {
                if (!st_should_inspect_symbol(w.c, target_sym)) return;
                if (inspect == StTypeInspect::Shallow) {
                    st_collect_declaration_surface(w, target, StTypeInspect::Shallow, target_sym);
                    return;
                }
                st_type_walk_concrete_reference(w, t);
                return;
            }
            return;
        }
        if (oflags & Checker::ObjectFlagsMapped) {
            st_type_walk_mapped(w, t);
            return;
        }
        if (auto sym = t->symbol()) st_type_record_symbol_tag(w, sym);
        Ast::Symbol* owner = t->symbol();
        auto props = w.c->get_properties_of_type(t);
        for (auto prop : props) st_type_walk_member(w, t, prop, owner);
        for (int kind = 0; kind < 2; ++kind) {
            auto sigs = w.c->get_signatures_of_type(t, (Checker::SignatureKind)kind);
            for (auto sig : sigs) st_type_walk_signature(w, sig, owner);
        }
        auto infos = w.c->get_index_infos_of_type(t);
        for (auto info : infos) st_type_walk_index_info(w, info, owner);
        return;
    }
    if (flags & (Checker::TypeFlagsUniqueESSymbol | Checker::TypeFlagsEnum)) {
        if (auto sym = t->symbol()) st_type_record_symbol_tag(w, sym);
    }
}

static void st_type_walk(StTypeWalker& w, Checker::Type* t, StTypeInspect inspect,
                         Ast::Symbol* sig_owner) {
    if (!w.c || !t) return;
    if (++w.work > w.max_work) return;
    if (w.active_types.has(t)) return;
    w.active_types.add(t);
    st_type_walk_body(w, t, inspect, sig_owner);
    w.active_types.delete_(t);
}

static void st_walk_typed_surface(Checker::Checker* c, Checker::Type* t, StTypeInspect inspect,
                                  int ceiling, Slice<StabilityDep>& out, Ast::Symbol* root) {
    if (!c || !t) return;
    StTypeWalker w{};
    w.c = c;
    w.ceiling = ceiling;
    w.out = &out;
    w.root = root;
    st_type_walk(w, t, inspect);
}

static bool st_type_node_is_shallow(Ast::Node* n) {
    for (auto p = n ? n->parent : nullptr; p; p = p->parent) {
        switch (p->kind) {
            case Ast::KindPropertySignature:
            case Ast::KindPropertyDeclaration:
            case Ast::KindParameter:
            case Ast::KindMethodSignature:
            case Ast::KindMethodDeclaration:
            case Ast::KindGetAccessor:
            case Ast::KindSetAccessor:
            case Ast::KindCallSignature:
            case Ast::KindConstructSignature:
            case Ast::KindIndexSignature:
            case Ast::KindFunctionDeclaration:
            case Ast::KindFunctionExpression:
            case Ast::KindArrowFunction:
            case Ast::KindConstructor:
            case Ast::KindTypeReference:
            case Ast::KindExpressionWithTypeArguments:
            case Ast::KindUnionType:
            case Ast::KindIntersectionType:
            case Ast::KindConditionalType:
                return true;
            case Ast::KindTypeAliasDeclaration:
            case Ast::KindInterfaceDeclaration:
            case Ast::KindClassDeclaration:
            case Ast::KindClassExpression:
            case Ast::KindVariableDeclaration:
            case Ast::KindVariableStatement:
            case Ast::KindSourceFile:
                return false;
            default:
                break;
        }
    }
    return false;
}

static bool st_in_heritage_context(Ast::Node* n) {
    for (auto p = n ? n->parent : nullptr; p; p = p->parent) {
        if (p->kind == Ast::KindHeritageClause) return true;
        if (p->kind == Ast::KindInterfaceDeclaration || p->kind == Ast::KindClassDeclaration ||
            p->kind == Ast::KindClassExpression)
            return false;
    }
    return false;
}

static bool st_symbol_has_overload_signatures(Ast::Symbol* sym) {
    if (!sym) return false;
    for (auto d : sym->declarations()) {
        if (d && Ast::is_function_like(d) && !d->body()) return true;
    }
    return false;
}

static bool st_skip_overload_implementation(Ast::Symbol* sym, Ast::Node* decl) {
    return decl && Ast::is_function_like(decl) && decl->body() && st_symbol_has_overload_signatures(sym);
}

static void st_walk_inferred_node(StTypeWalker& w, Ast::Node* d);
static void st_walk_inferred_decls(StTypeWalker& w, Ast::Symbol* sym, int depth);

static void st_walk_inferred_symbol(StTypeWalker& w, Ast::Symbol* sym, int depth,
                                    Collections::Set<Ast::Symbol*>& seen_modules) {
    if (!w.c || !sym || depth > 64) return;
    if (sym->flags() & (Ast::SymbolFlagsModule | Ast::SymbolFlagsValueModule |
                        Ast::SymbolFlagsNamespaceModule)) {
        if (seen_modules.has(sym)) return;
        seen_modules.add(sym);
        auto exports = w.c->get_exports_of_module(sym);
        if (!exports) return;
        for (auto [mname, member] : Ast::SymbolMap::all(exports)) {
            (void)mname;
            if (!member) continue;
            Slice<StModuleSym> visiting{};
            if (stability_export_internal(w.c, sym, member, visiting)) continue;
            Ast::Symbol* resolved = stability_resolve_alias(w.c, member);
            if (!resolved) resolved = member;
            st_walk_inferred_symbol(w, resolved, depth + 1, seen_modules);
        }
        return;
    }
    st_walk_inferred_decls(w, sym, depth);
}

static void st_walk_inferred_decls(StTypeWalker& w, Ast::Symbol* sym, int depth) {
    if (!w.c || !sym || depth > 64) return;
    bool has_overloads = st_symbol_has_overload_signatures(sym);
    for (auto d : sym->declarations()) {
        if (!d) continue;
        if (has_overloads && Ast::is_function_like(d) && d->body()) continue;
        st_walk_inferred_node(w, d);
    }
}

static void st_walk_inferred_node(StTypeWalker& w, Ast::Node* d) {
    if (!w.c || !d) return;
    if (d->kind == Ast::KindClassDeclaration || d->kind == Ast::KindClassExpression) {
        for (auto member : d->members()) st_walk_inferred_node(w, member);
        return;
    }
    if (d->kind == Ast::KindVariableDeclaration) {
        if (!d->type()) {
            if (auto ds = w.c->get_symbol_of_declaration(d)) {
                if (auto t = w.c->get_type_of_symbol(ds)) st_type_walk(w, t, StTypeInspect::Expand);
            }
        }
        return;
    }
    if (d->kind == Ast::KindPropertyDeclaration || d->kind == Ast::KindPropertySignature) {
        if (!d->type()) {
            if (auto ms = w.c->get_symbol_of_declaration(d)) {
                if (auto t = w.c->get_type_of_symbol(ms)) st_type_walk(w, t, StTypeInspect::Shallow);
            }
        }
        return;
    }
    if (d->kind == Ast::KindFunctionDeclaration || d->kind == Ast::KindFunctionExpression ||
        d->kind == Ast::KindArrowFunction || d->kind == Ast::KindMethodDeclaration ||
        d->kind == Ast::KindConstructor || d->kind == Ast::KindGetAccessor ||
        d->kind == Ast::KindSetAccessor || d->kind == Ast::KindCallSignature ||
        d->kind == Ast::KindConstructSignature) {
        for (auto p : d->parameters()) {
            if (!p || p->type()) continue;
            if (auto ps = w.c->get_symbol_of_declaration(p)) {
                if (auto pt = w.c->get_type_of_symbol(ps)) st_type_walk(w, pt, StTypeInspect::Shallow);
            }
        }
        if (!d->type()) {
            if (d->kind == Ast::KindGetAccessor) {
                if (auto sig = w.c->get_signature_from_declaration(d)) {
                    if (auto rt = w.c->get_return_type_of_signature(sig))
                        st_type_walk(w, rt, StTypeInspect::Shallow);
                }
            } else if (d->kind != Ast::KindSetAccessor) {
                if (auto sig = w.c->get_signature_from_declaration(d)) {
                    if (auto rt = w.c->get_return_type_of_signature(sig))
                        st_type_walk(w, rt, StTypeInspect::Shallow);
                }
            }
        }
        return;
    }
}

static void st_walk_surface(Checker::Checker* c, Ast::Node* n, int ceiling, Slice<StabilityDep>& out,
                            Collections::Set<Ast::Symbol*>& visited, Ast::Symbol* root, int depth);
static void st_consider_symbol(Checker::Checker* c, Ast::Symbol* raw, int ceiling, Slice<StabilityDep>& out,
                               Collections::Set<Ast::Symbol*>& visited, Ast::Symbol* root, int depth);
static void st_walk_module_exports(Checker::Checker* c, Ast::Symbol* module, int ceiling, Slice<StabilityDep>& out,
                                   Collections::Set<Ast::Symbol*>& visited, Ast::Symbol* root, int depth) {
    auto* exports = c->get_exports_of_module(module);
    if (!exports) return;
    for (auto [mname, member] : Ast::SymbolMap::all(exports)) {
        (void)mname;
        if (!member) continue;
        Slice<StModuleSym> visiting{};
        if (stability_export_internal(c, module, member, visiting)) continue;
        st_consider_symbol(c, member, ceiling, out, visited, root, depth + 1);
    }
}
static void st_consider_symbol(Checker::Checker* c, Ast::Symbol* raw, int ceiling, Slice<StabilityDep>& out,
                               Collections::Set<Ast::Symbol*>& visited, Ast::Symbol* root, int depth) {
    if (!raw || depth > 96) return;
    auto sym = stability_resolve_alias(c, raw);
    if (!sym) sym = raw;
    if (same_symbol(c, sym, root)) return;
    StabilityInfo info = declared_stability_of_symbol(c, sym);
    int level = stability_level_of_tag(info.tag);
    if (level > ceiling) {
        bool dup = false;
        for (auto& d : out)
            if (d.name == sym->name()) {
                dup = true;
                break;
            }
        if (!dup) out.push(StabilityDep{sym->name(), info.decl, level});
    }
    // A child with an explicit @stability tag is a boundary: its declared
    // level contributes to the parent surface and its internals are not
    // expanded through the parent.
    if (info.tag.n) return;
    if (visited.has(sym)) return;
    visited.add(sym);
    if (sym->flags() & Ast::SymbolFlagsModule) {
        st_walk_module_exports(c, sym, ceiling, out, visited, root, depth);
        return;
    }
    for (auto d : sym->declarations()) {
        if (!d || d->kind == Ast::KindSourceFile) continue;
        if (st_skip_overload_implementation(sym, d)) continue;
        st_walk_surface(c, d, ceiling, out, visited, root, depth + 1);
    }
}
static Ast::Symbol* st_resolve_alias_for_base(Checker::Checker* c, Ast::Symbol* sym) {
    Collections::Set<Ast::Symbol*> seen{};
    while (sym && (sym->flags() & Ast::SymbolFlagsAlias) && !seen.has(sym)) {
        seen.add(sym);
        if (!symbol_has_alias_declaration(sym)) break;
        auto next = c->get_immediate_aliased_symbol(sym);
        if (!next || next == sym) break;
        sym = next;
    }
    return sym;
}
static Ast::Symbol* st_heritage_base_symbol(Checker::Checker* c, Ast::Node* element) {
    if (!element) return nullptr;
    if (element->kind == Ast::KindTypeReference) {
        auto tn = element->as_type_reference_node()->type_name;
        if (!tn) return nullptr;
        if (tn->kind == Ast::KindIdentifier) return c->get_symbol_at_location(tn);
        if (tn->kind == Ast::KindQualifiedName) {
            auto qn = tn->as_qualified_name();
            return qn->right ? c->get_symbol_at_location(qn->right) : nullptr;
        }
        return nullptr;
    }
    if (element->kind == Ast::KindExpressionWithTypeArguments) {
        auto e = element->as_expression_with_type_arguments()->expression;
        if (!e) return nullptr;
        if (e->kind == Ast::KindIdentifier) return c->get_symbol_at_location(e);
        if (e->kind == Ast::KindPropertyAccessExpression) {
            auto pa = e->as_property_access_expression();
            return pa->name() ? c->get_symbol_at_location(pa->name()) : nullptr;
        }
        return nullptr;
    }
    return nullptr;
}
static bool st_optional_member_declaration(Checker::Checker* c, Ast::Node* member) {
    if (!member) return false;
    auto msym = c->get_symbol_of_declaration(member);
    if (stability_symbol_internal(msym)) return true;
    auto kind = member->kind;
    if (kind != Ast::KindPropertySignature && kind != Ast::KindMethodSignature &&
        kind != Ast::KindPropertyDeclaration && kind != Ast::KindMethodDeclaration)
        return false;
    if (!Ast::has_question_token(member)) return false;
    auto sf = Ast::get_source_file_of_node(member);
    return declaration_stability_tag_full(sf, member).n != 0;
}
static bool st_optional_tagged_base(Checker::Checker* c, Ast::Symbol* symbol) {
    if (!symbol) return false;
    Collections::Set<Ast::Symbol*> seen{};
    Slice<Ast::Symbol*> pending{};
    pending.push(symbol);
    int work = 0;
    while (len(pending) > 0) {
        auto current = pending[len(pending) - 1];
        pending.pop();
        if (!current) return false;
        if (!(current->flags() & (Ast::SymbolFlagsInterface | Ast::SymbolFlagsClass))) return false;
        if (len(current->declarations()) == 0) return false;
        if (++work > 512) return false;
        if (seen.has(current)) continue;
        seen.add(current);
        for (auto declaration : current->declarations()) {
            if (!declaration) return false;
            if (declaration->kind != Ast::KindInterfaceDeclaration &&
                declaration->kind != Ast::KindClassDeclaration &&
                declaration->kind != Ast::KindClassExpression)
                return false;
            for (auto member : declaration->members())
                if (!st_optional_member_declaration(c, member)) return false;
            if (declaration->kind == Ast::KindInterfaceDeclaration) {
                for (auto node : Ast::get_extends_heritage_clause_elements(declaration)) {
                    auto base = st_heritage_base_symbol(c, node);
                    if (!base) return false;
                    pending.push(st_resolve_alias_for_base(c, base));
                }
            } else if (len(Ast::get_extends_heritage_clause_elements(declaration)) != 0) {
                auto declared = c->get_declared_type_of_symbol(current);
                if (!declared) return false;
                auto bases = c->get_base_types(declared);
                if (len(bases) == 0) return false;
                for (auto base : bases) {
                    if (!base || !base->symbol()) return false;
                    pending.push(base->symbol());
                }
            }
        }
    }
    return true;
}
static bool st_in_heritage(Ast::Node* n) {
    for (auto p = n ? n->parent : nullptr; p; p = p->parent) {
        if (p->kind == Ast::KindHeritageClause) return true;
        if (p->kind == Ast::KindInterfaceDeclaration || p->kind == Ast::KindClassDeclaration ||
            p->kind == Ast::KindClassExpression)
            return false;
    }
    return false;
}
static bool st_heritage_owner_is_class(Ast::Node* n) {
    for (auto p = n ? n->parent : nullptr; p; p = p->parent) {
        if (p->kind == Ast::KindHeritageClause) continue;
        return p->kind == Ast::KindClassDeclaration || p->kind == Ast::KindClassExpression;
    }
    return false;
}
static bool st_is_tag_boundary_kind(Ast::Kind kind) {
    switch (kind) {
        case Ast::KindPropertySignature:
        case Ast::KindPropertyDeclaration:
        case Ast::KindMethodSignature:
        case Ast::KindMethodDeclaration:
        case Ast::KindGetAccessor:
        case Ast::KindSetAccessor:
        case Ast::KindCallSignature:
        case Ast::KindConstructSignature:
        case Ast::KindIndexSignature:
        case Ast::KindParameter: return true;
        default: return false;
    }
}
static bool st_is_internal_member_kind(Ast::Kind kind) {
    switch (kind) {
        case Ast::KindPropertySignature:
        case Ast::KindPropertyDeclaration:
        case Ast::KindMethodSignature:
        case Ast::KindMethodDeclaration:
        case Ast::KindGetAccessor:
        case Ast::KindSetAccessor:
        case Ast::KindParameter: return true;
        default: return false;
    }
}
static Str st_boundary_name(Ast::Node* n) {
    if (!n) return {};
    switch (n->kind) {
        case Ast::KindCallSignature: return "call signature";
        case Ast::KindConstructSignature: return "construct signature";
        case Ast::KindIndexSignature: return "index signature";
        default: break;
    }
    if (auto name = n->name()) return Scanner::get_text_of_node(name);
    return {};
}
static void st_walk_surface(Checker::Checker* c, Ast::Node* n, int ceiling, Slice<StabilityDep>& out,
                            Collections::Set<Ast::Symbol*>& visited, Ast::Symbol* root, int depth) {
    if (!n || depth > 128) return;
    if (st_is_internal_member_kind(n->kind)) {
        auto sf0 = Ast::get_source_file_of_node(n);
        if (declaration_internal_tag(sf0, n)) return;
    }
    if (depth > 0 && st_is_tag_boundary_kind(n->kind)) {
        auto sf = Ast::get_source_file_of_node(n);
        auto tag = declaration_stability_tag_full(sf, n);
        if (tag.n) {
            int level = stability_level_of_tag(tag);
            if (level > ceiling) {
                Str name = st_boundary_name(n);
                if (name.n) {
                    bool dup = false;
                    for (auto& d : out)
                        if (d.name == name) {
                            dup = true;
                            break;
                        }
                    if (!dup) out.push(StabilityDep{name, n, level});
                }
            }
            return;
        }
    }
    if (n->kind == Ast::KindTypeQuery) {
        if (auto t = c->get_type_from_type_node(n)) {
            st_walk_typed_surface(c, t, st_type_node_is_shallow(n) ? StTypeInspect::Shallow : StTypeInspect::Expand,
                                  ceiling, out, root);
            return;
        }
    }
    if ((n->kind == Ast::KindTypeReference || n->kind == Ast::KindExpressionWithTypeArguments) &&
        st_in_heritage(n)) {
        auto base = st_heritage_base_symbol(c, n);
        auto resolved = st_resolve_alias_for_base(c, base);
        if (st_optional_tagged_base(c, resolved)) return;
        if (st_heritage_owner_is_class(n) &&
            !(resolved && (resolved->flags() & (Ast::SymbolFlagsClass | Ast::SymbolFlagsInterface))))
            return;
    }
    if (n->kind == Ast::KindTypeReference) {
        auto tr = n->as_type_reference_node();
        auto tn = tr->type_name;
        Ast::Symbol* ref_sym = nullptr;
        if (tn && tn->kind == Ast::KindIdentifier) {
            ref_sym = c->get_symbol_at_location(tn);
        } else if (tn && tn->kind == Ast::KindQualifiedName) {
            auto qn = tn->as_qualified_name();
            if (qn->right) ref_sym = c->get_symbol_at_location(qn->right);
        }
        if (ref_sym) {
            StTypeWalker w{};
            w.c = c;
            w.ceiling = ceiling;
            w.out = &out;
            w.root = root;
            st_type_record_symbol_tag(w, ref_sym);
        }
        // The checker representation carries the resolved conditional branch,
        // concrete member and shallow named-reference boundaries. Fall back to
        // syntax only when the annotation has no represented type.
        if (!st_in_heritage(n)) {
            if (auto t = c->get_type_from_type_node(n)) {
                st_walk_typed_surface(c, t, st_type_node_is_shallow(n) ? StTypeInspect::Shallow
                                                                        : StTypeInspect::Expand,
                                      ceiling, out, root);
                if (tr->type_arguments)
                    for (auto arg : tr->type_arguments->nodes)
                        st_walk_surface(c, arg, ceiling, out, visited, root, depth + 1);
                return;
            }
        }
        if (ref_sym) st_consider_symbol(c, ref_sym, ceiling, out, visited, root, depth + 1);
        if (tr->type_arguments)
            for (auto arg : tr->type_arguments->nodes) st_walk_surface(c, arg, ceiling, out, visited, root, depth + 1);
        return;
    }
    if (n->kind == Ast::KindExpressionWithTypeArguments) {
        auto ewa = n->as_expression_with_type_arguments();
        if (ewa->expression && ewa->expression->kind == Ast::KindIdentifier)
            st_consider_symbol(c, c->get_symbol_at_location(ewa->expression), ceiling, out, visited, root, depth + 1);
        else if (ewa->expression && ewa->expression->kind == Ast::KindPropertyAccessExpression) {
            auto pa = ewa->expression->as_property_access_expression();
            if (pa->name()) st_consider_symbol(c, c->get_symbol_at_location(pa->name()), ceiling, out, visited, root, depth + 1);
        }
        if (ewa->type_arguments)
            for (auto arg : ewa->type_arguments->nodes) st_walk_surface(c, arg, ceiling, out, visited, root, depth + 1);
        return;
    }
    if (n->kind == Ast::KindPropertyDeclaration || n->kind == Ast::KindMethodDeclaration ||
        n->kind == Ast::KindGetAccessor || n->kind == Ast::KindSetAccessor || n->kind == Ast::KindParameter) {
        if (Ast::has_syntactic_modifier(n, Ast::ModifierFlagsPrivate | Ast::ModifierFlagsProtected)) return;
        if (n->kind != Ast::KindParameter) {
            auto name = n->name();
            if (name && name->kind == Ast::KindPrivateIdentifier) return;
        }
    }
    if (n->kind == Ast::KindConstructor &&
        Ast::has_syntactic_modifier(n, Ast::ModifierFlagsPrivate | Ast::ModifierFlagsProtected))
        return;
    auto body = Ast::is_function_like(n) ? n->body() : nullptr;
    n->for_each_child([&](Ast::Node* child) -> bool {
        if (child && child != body) st_walk_surface(c, child, ceiling, out, visited, root, depth + 1);
        return false;
    });
}
static bool api_stability_export_forwards(Checker::Checker* c, Ast::Node* decl, Ast::Symbol* export_symbol) {
    if (!decl || decl->kind != Ast::KindExportDeclaration) return false;
    auto ed = decl->as_export_declaration();
    if (!ed->export_clause) {
        auto ms = ed->module_specifier;
        if (!ms || !c->program) return false;
        auto sf = Ast::get_source_file_of_node(decl);
        auto* resolved = sf ? c->program->get_resolved_module_from_module_specifier(sf, ms) : nullptr;
        if (!resolved) return false;
        auto msf = c->program->get_source_file_for_resolved_module(resolved);
        if (!msf) return false;
        auto msym = c->get_symbol_of_declaration(msf->as_node());
        auto exported = member_in_module_exports(c, msym, export_symbol->name());
        return exported && same_symbol(c, exported, export_symbol);
    }
    auto clause = ed->export_clause;
    if (clause->kind == Ast::KindNamespaceExport) {
        auto nm = clause->as_namespace_export()->name();
        return nm && nm->text() == export_symbol->name();
    }
    if (clause->kind == Ast::KindNamedExports) {
        for (auto el : clause->as_named_exports()->elements->nodes) {
            if (!el || el->kind != Ast::KindExportSpecifier) continue;
            auto nm = el->name();
            if (nm && nm->text() == export_symbol->name()) return true;
        }
    }
    return false;
}
static int api_stability_ceiling(Checker::Checker* c, Ast::SourceFile* sf, Ast::Symbol* export_symbol) {
    int declared = stability_level_of_tag(declared_stability_of_symbol(c, export_symbol).tag);
    bool has_forwarding_tag = false;
    int forwarded = 0;
    for (auto stmt : sf->statements->nodes) {
        if (!stmt || stmt->kind != Ast::KindExportDeclaration) continue;
        auto tag = declaration_stability_tag(sf, stmt);
        if (!tag.n) continue;
        if (!api_stability_export_forwards(c, stmt, export_symbol)) continue;
        has_forwarding_tag = true;
        int lvl = stability_level_of_tag(tag);
        if (lvl > forwarded) forwarded = lvl;
    }
    // Explicit re-export tags replace the forwarded symbol's own tag as the
    // ceiling; without one, named and star re-exports inherit that tag.
    return has_forwarding_tag ? forwarded : declared;
}
static Ast::Node* st_reexport_location(Checker::Checker* c, Ast::SourceFile* sf, Ast::Symbol* export_symbol) {
    Ast::Node* fallback = nullptr;
    if (!sf || !sf->statements || !export_symbol) return nullptr;
    for (auto stmt : sf->statements->nodes) {
        if (!stmt || stmt->kind != Ast::KindExportDeclaration) continue;
        auto ed = stmt->as_export_declaration();
        if (!ed->module_specifier || ed->export_clause) continue;
        if (!fallback) fallback = stmt;
        auto* module = st_module_of_specifier(c, stmt, ed->module_specifier);
        if (!module) continue;
        auto* exported = member_in_module_exports(c, module, export_symbol->name());
        if (exported && native_same_reference(c, exported, export_symbol)) return stmt;
    }
    return fallback;
}
static void rule_apiStabilityLeak(RuleContext& ctx) {
    auto module_symbol = ctx.c->get_symbol_of_declaration(ctx.sf->as_node());
    if (!module_symbol) return;
    auto* exports = ctx.c->get_exports_of_module(module_symbol);
    if (!exports) return;
    Slice<Str> names{};
    for (auto [name, sym] : Ast::SymbolMap::all(exports)) names.push(name);
    for (int i = 0; i < len(names); ++i)
        for (int j = i + 1; j < len(names); ++j)
            if (Cmp::compare(names[j], names[i]) < 0) {
                Str t = names[i];
                names[i] = names[j];
                names[j] = t;
            }
    for (auto name : names) {
        auto export_symbol = exports->get(name);
        if (!export_symbol) continue;
        {
            Slice<StModuleSym> visiting{};
            if (stability_export_internal(ctx.c, module_symbol, export_symbol, visiting)) continue;
        }
        auto target = stability_resolve_alias(ctx.c, export_symbol);
        if (!target) target = export_symbol;
        int ceiling = api_stability_ceiling(ctx.c, ctx.sf, export_symbol);
        if (ceiling >= 2) continue;
        // Location in this file naming the export.
        Ast::Node* location = nullptr;
        for (auto d : export_symbol->declarations()) {
            if (!d || Ast::get_source_file_of_node(d) != ctx.sf) continue;
            auto nm = Ast::get_name_of_declaration(d);
            location = nm ? (Ast::Node*)nm : (Ast::Node*)d;
            break;
        }
        if (!location) location = st_reexport_location(ctx.c, ctx.sf, export_symbol);
        if (!location) continue;
        Slice<StabilityDep> deps{};
        Collections::Set<Ast::Symbol*> visited{};
        visited.add(target);
        if (target->flags() & Ast::SymbolFlagsModule) {
            st_walk_module_exports(ctx.c, target, ceiling, deps, visited, target, 0);
        } else {
            for (auto d : target->declarations()) {
                if (!d || d->kind == Ast::KindSourceFile) continue;
                if (st_skip_overload_implementation(target, d)) continue;
                st_walk_surface(ctx.c, d, ceiling, deps, visited, target, 0);
            }
        }
        {
            StTypeWalker w{};
            w.c = ctx.c;
            w.ceiling = ceiling;
            w.out = &deps;
            w.root = target;
            Collections::Set<Ast::Symbol*> seen_modules{};
            st_walk_inferred_symbol(w, target, 0, seen_modules);
        }
        for (auto& dep : deps) {
            Str msg = Str("`") + name + "` exposes `" + dep.name + "`, an " + sstr(stability_level_name(dep.level)) +
                      " API. effect(apiStabilityLeak)";
            add_hit(ctx, location, msg, 377137);
        }
    }
}

static RuleFn rule_function(Str name) {
    if (name == "apiStabilityLeak") return rule_apiStabilityLeak;
    if (name == "effectFnOpportunity") return rule_effectFnOpportunity;
    if (name == "preferNamespaceImport") return rule_preferNamespaceImport;
    if (name == "preferBarrelImport") return rule_preferBarrelImport;
    if (name == "duplicatePackage") return rule_duplicatePackage;
    if (name == "classSelfMismatch") return rule_classSelfMismatch;
    if (name == "redundantSchemaTagIdentifier") return rule_redundantSchemaTagIdentifier;
    if (name == "schemaUnionOfLiterals") return rule_schemaUnionOfLiterals;
    if (name == "scopeInLayerEffect") return rule_scopeInLayerEffect;
    if (name == "genericEffectServices") return rule_genericEffectServices;
    if (name == "nonObjectEffectServiceType") return rule_nonObjectEffectServiceType;
    if (name == "missingEffectServiceDependency") return rule_missingEffectServiceDependency;
    if (name == "effectGenUsesAdapter") return rule_effectGenUsesAdapter;
    if (name == "matchEffectToMatch") return rule_matchEffectToMatch;
    if (name == "matchEffectToMapBoth") return rule_matchEffectToMapBoth;
    if (name == "resultMatchToFromResult") return rule_resultMatchToFromResult;
    if (name == "floatingEffect") return rule_floatingEffect;
    if (name == "promiseInEffectSuccess") return rule_promiseInEffectSuccess;
    if (name == "asyncFunction") return rule_asyncFunction;
    if (name == "newPromise") return rule_newPromise;
    if (name == "abortControllerInEffect") return rule_abortControllerInEffect;
    if (name == "globalConsole") return rule_globalConsole;
    if (name == "globalConsoleInEffect") return rule_globalConsoleInEffect;
    if (name == "globalTimers") return rule_globalTimers;
    if (name == "globalTimersInEffect") return rule_globalTimersInEffect;
    if (name == "cryptoRandomUUID") return rule_cryptoRandomUUID;
    if (name == "cryptoRandomUUIDInEffect") return rule_cryptoRandomUUIDInEffect;
    if (name == "globalFetch") return rule_globalFetch;
    if (name == "globalFetchInEffect") return rule_globalFetchInEffect;
    if (name == "globalRandom") return rule_globalRandom;
    if (name == "globalRandomInEffect") return rule_globalRandomInEffect;
    if (name == "globalDate") return rule_globalDate;
    if (name == "globalDateInEffect") return rule_globalDateInEffect;
    if (name == "processEnv") return rule_processEnv;
    if (name == "processEnvInEffect") return rule_processEnvInEffect;
    if (name == "effectSucceedWithVoid") return rule_effectSucceedWithVoid;
    if (name == "effectSucceedWithUndefined") return rule_effectSucceedWithUndefined;
    if (name == "effectMapVoid") return rule_effectMapVoid;
    if (name == "schemaLiteralNonFinite") return rule_schemaLiteralNonFinite;
    if (name == "unnecessaryPipe") return rule_unnecessaryPipe;
    if (name == "missingStarInYieldEffectGen") return rule_missingStarInYieldEffectGen;
    if (name == "tryCatchInEffectGen") return rule_tryCatchInEffectGen;
    if (name == "returnEffectInGen") return rule_returnEffectInGen;
    if (name == "missingReturnYieldStar") return rule_missingReturnYieldStar;
    if (name == "unnecessaryEffectGen") return rule_unnecessaryEffectGen;
    if (name == "effectFnIife") return rule_effectFnIife;
    if (name == "preferSucceedSomeOrNone") return rule_preferSucceedSomeOrNone;
    if (name == "mapSomeToAsSome") return rule_mapSomeToAsSome;
    if (name == "effectSleepZeroToYieldNow") return rule_effectSleepZeroToYieldNow;
    if (name == "obsoleteSchemaImport") return rule_obsoleteSchemaImport;
    if (name == "obsoleteMatchImport") return rule_obsoleteMatchImport;
    if (name == "nodeBuiltinImport") return rule_nodeBuiltinImport;
    if (name == "schemaStructWithTag") return rule_schemaStructWithTag;
    if (name == "effectTryWithoutCatch") return rule_effectTryWithoutCatch;
    if (name == "newSchemaClass") return rule_newSchemaClass;
    if (name == "extendsNativeError") return rule_extendsNativeError;
    if (name == "unnecessaryArrowBlock") return rule_unnecessaryArrowBlock;
    if (name == "schemaSync") return rule_schemaSync;
    if (name == "schemaSyncInEffect") return rule_schemaSyncInEffect;
    if (name == "unnecessaryFailYieldableError") return rule_unnecessaryFailYieldableError;
    if (name == "globalJson") return rule_globalJson;
    if (name == "globalJsonInEffect") return rule_globalJsonInEffect;
    if (name == "preferSchemaOverJson") return rule_preferSchemaOverJson;
    if (name == "preferSchemaTaggedError") return rule_preferSchemaTaggedError;
    if (name == "instanceOfSchema") return rule_instanceOfSchema;
    if (name == "lazyEffect") return rule_lazyEffect;
    if (name == "errorPayloadShadowsName") return rule_errorPayloadShadowsName;
    if (name == "unstableApiUsage") return rule_unstableApiUsage;
    if (name == "experimentalApiUsage") return rule_experimentalApiUsage;
    if (name == "optionMatchBooleanToPredicate") return rule_optionMatchBooleanToPredicate;
    if (name == "optionMatchToCombinator") return rule_optionMatchToCombinator;
    if (name == "optionMatchToFromOption") return rule_optionMatchToFromOption;
    if (name == "onExitFailureToOnError") return rule_onExitFailureToOnError;
    if (name == "multipleCatchTag") return rule_multipleCatchTag;
    if (name == "flatMapProvideServiceToProvideServiceEffect") return rule_flatMapProvideServiceToProvideServiceEffect;
    if (name == "flatMapMapToZipWith") return rule_flatMapMapToZipWith;
    if (name == "catchToOrElseSucceed") return rule_catchToOrElseSucceed;
    if (name == "catchToIgnore") return rule_catchToIgnore;
    if (name == "catchUnfailableEffect") return rule_catchUnfailableEffect;
    if (name == "flatMapIdentityToFlatten") return rule_flatMapIdentityToFlatten;
    if (name == "flatMapIgnoredParamToAndThen") return rule_flatMapIgnoredParamToAndThen;
    if (name == "flatMapToMap") return rule_flatMapToMap;
    if (name == "flatMapToTap") return rule_flatMapToTap;
    if (name == "syncToSucceed") return rule_syncToSucceed;
    if (name == "unnecessaryPipeChain") return rule_unnecessaryPipeChain;
    if (name == "floatingEffectInVitest") return rule_floatingEffectInVitest;
    if (name == "preferEffectArray") return rule_preferEffectArray;
    if (name == "preferEffectRecord") return rule_preferEffectRecord;
    if (name == "preferEffectString") return rule_preferEffectString;
    if (name == "preferEffectNumber") return rule_preferEffectNumber;
    if (name == "preferSchemaTypeProperty") return rule_preferSchemaTypeProperty;
    if (name == "preferUnsafeConstructor") return rule_preferUnsafeConstructor;
    if (name == "runEffectInsideEffect") return rule_runEffectInsideEffect;
    if (name == "unsafeEffectTypeAssertion") return rule_unsafeEffectTypeAssertion;
    if (name == "yieldInCallArgument") return rule_yieldInCallArgument;
    if (name == "effectInFailure") return rule_effectInFailure;
    if (name == "effectInVoidSuccess") return rule_effectInVoidSuccess;
    if (name == "schemaNumber") return rule_schemaNumber;
    if (name == "serviceNotAsClass") return rule_serviceNotAsClass;
    if (name == "strictEffectProvide") return rule_strictEffectProvide;
    if (name == "unnecessaryTypeofType") return rule_unnecessaryTypeofType;
    if (name == "emptySchemaStructInTool") return rule_emptySchemaStructInTool;
    if (name == "effectFnImplicitAny") return rule_effectFnImplicitAny;
    if (name == "acquireReleaseDisposable") return rule_acquireReleaseDisposable;
    if (name == "allOfMapToForEach") return rule_allOfMapToForEach;
    if (name == "effectMapFlatten") return rule_effectMapFlatten;
    if (name == "failCauseToConstructor") return rule_failCauseToConstructor;
    if (name == "flatMapConditionalToFilterOrFail") return rule_flatMapConditionalToFilterOrFail;
    if (name == "globalErrorInEffectFailure") return rule_globalErrorInEffectFailure;
    if (name == "globalErrorInEffectCatch") return rule_globalErrorInEffectCatch;
    if (name == "lazyPromiseInEffectSync") return rule_lazyPromiseInEffectSync;
    if (name == "manualMetricTapToTrack") return rule_manualMetricTapToTrack;
    if (name == "mapConstToAs") return rule_mapConstToAs;
    if (name == "mapMapErrorToMapBoth") return rule_mapMapErrorToMapBoth;
    if (name == "matchBooleanToIsSuccess") return rule_matchBooleanToIsSuccess;
    if (name == "matchToResultOrOption") return rule_matchToResultOrOption;
    if (name == "nestedEffectGenYield") return rule_nestedEffectGenYield;
    if (name == "multipleEffectProvide") return rule_multipleEffectProvide;
    if (name == "promiseAllInEffect") return rule_promiseAllInEffect;
    if (name == "promiseRaceInEffect") return rule_promiseRaceInEffect;
    if (name == "provideLayerSucceedToProvideService") return rule_provideLayerSucceedToProvideService;
    if (name == "provideMergeAllToArray") return rule_provideMergeAllToArray;
    if (name == "raceFirstWithSleepToTimeout") return rule_raceFirstWithSleepToTimeout;
    if (name == "redundantMapError") return rule_redundantMapError;
    if (name == "redundantOrDie") return rule_redundantOrDie;
    if (name == "runOfExitToRunExit") return rule_runOfExitToRunExit;
    if (name == "suspendFailToFailSync") return rule_suspendFailToFailSync;
    if (name == "timeoutCatchTagToTimeoutOrElse") return rule_timeoutCatchTagToTimeoutOrElse;
    if (name == "catchAllToMapError") return rule_catchAllToMapError;
    if (name == "catchDieToOrDie") return rule_catchDieToOrDie;
    if (name == "catchConditionalRefailToCatchIf") return rule_catchConditionalRefailToCatchIf;
    if (name == "catchChainToFirstSuccessOf") return rule_catchChainToFirstSuccessOf;
    if (name == "catchRefailToTapError") return rule_catchRefailToTapError;
    if (name == "catchAllTagDispatchToCatchTag") return rule_catchAllTagDispatchToCatchTag;
    if (name == "catchTagToCatchReason") return rule_catchTagToCatchReason;
    if (name == "catchIfTagToCatchTag") return rule_catchIfTagToCatchTag;
    if (name == "mapSomeCatchNoSuchElement") return rule_mapSomeCatchNoSuchElement;
    if (name == "effectDoNotation") return rule_effectDoNotation;
    if (name == "missingConcurrencyOption") return rule_missingConcurrencyOption;
    if (name == "strictBooleanExpressions") return rule_strictBooleanExpressions;
    if (name == "unknownInEffectCatch") return rule_unknownInEffectCatch;
    if (name == "forLoopPushToForEach") return rule_forLoopPushToForEach;
    if (name == "anyUnknownInErrorContext") return rule_anyUnknownInErrorContext;
    if (name == "missingEffectError") return rule_missingEffectError;
    if (name == "missingLayerContext") return rule_missingLayerContext;
    if (name == "missingEffectContext") return rule_missingEffectContext;
    if (name == "sqlTaggedRowTypeToSqlSchema") return rule_sqlTaggedRowTypeToSqlSchema;
    if (name == "schemaOpaqueInstanceMember") return rule_schemaOpaqueInstanceMember;
    if (name == "schemaClassMissingBrand") return rule_schemaClassMissingBrand;
    if (name == "overriddenSchemaConstructor") return rule_overriddenSchemaConstructor;
    if (name == "schemaClassObjectLiteral") return rule_schemaClassObjectLiteral;
    if (name == "noStaticLayerOnService") return rule_noStaticLayerOnService;
    if (name == "outdatedApi") return rule_outdatedApi;
    if (name == "typeUnionToSchemaUnion") return rule_typeUnionToSchemaUnion;
    if (name == "layerMergeAllWithDependencies") return rule_layerMergeAllWithDependencies;
    if (name == "deterministicKeys") return rule_deterministicKeys;
    if (name == "leakingRequirements") return rule_leakingRequirements;
    if (name == "missingPipeableSignature") return rule_missingPipeableSignature;
    if (name == "missedPipeableOpportunity") return rule_missedPipeableOpportunity;
    if (name == "preferTypedSchemaDecoder") return rule_preferTypedSchemaDecoder;
    return nullptr;
}

struct RunResult {
    Slice<Ast::Diagnostic*> diagnostics{};
    bool blocking{};
    bool failed{};
};


static int find_json_key(Str text, int from, Str name) {
    Str needle = Str("\"") + name + Str("\"");
    int at = Strings::index(text.from(from), needle);
    if (at < 0) return -1;
    int pos = from + at;
    // Confirm the key is followed by a colon (skipping whitespace).
    int q = pos + needle.n;
    while (q < text.n && (text[q] == ' ' || text[q] == '\t' || text[q] == '\r' || text[q] == '\n')) ++q;
    if (q >= text.n || text[q] != ':') return -1;
    return pos;
}
#if !defined(__wasm__)
#include <time.h>
#endif
struct RuleProf { long long ns{}; long long bytes{}; int calls{}; int hits{}; };
static std::mutex g_prof_mu;
static HashMap<Str, RuleProf>* g_prof{};
static int g_prof_on{-1};
static bool prof_on() {
    if (g_prof_on < 0) { const char* v = getenv("FTL_RULEPROF"); g_prof_on = v && *v == '1'; }
    return g_prof_on;
}
static long long prof_now() {
#if !defined(__wasm__)
    timespec ts; clock_gettime(CLOCK_THREAD_CPUTIME_ID, &ts); return (long long)ts.tv_sec * 1000000000LL + ts.tv_nsec;
#else
    return 0;
#endif
}
static void prof_report() {
    if (!g_prof) return;
    Slice<Tup2<Str, RuleProf>> rows{};
    for (int i = 0; i < g_prof->r->used; ++i) { auto& e = g_prof->r->e[i]; if (e.dead()) continue; rows.push(Tup2<Str, RuleProf>{Str(e.k), RuleProf(e.v)}); }
    Slices::sort_func(rows, [](Tup2<Str, RuleProf> a, Tup2<Str, RuleProf> b) { return a.b.bytes > b.b.bytes; });
    fprintf(stderr, "RULEPROF total=%lld\n", (long long)arena_bytes());
    for (auto& r : rows)
        fprintf(stderr, "RULE %.*s calls=%d ms=%.1f MB=%.1f hits=%d\n", r.a.n, r.a.p ? r.a.p : "",
                r.b.calls, r.b.ns / 1e6, r.b.bytes / 1048576.0, r.b.hits);
    fflush(stderr);
    g_prof->release(); g_prof = nullptr;
}
static bool g_initialized;
static Options g_options;
static Slice<Ast::Diagnostic*> g_diags;
static bool g_blocking;
static Collections::Set<Ast::SourceFile*>* g_done{};
static HashMap<Ast::SourceFile*, Slice<RelationError>>* g_relation_errors{};
bool enabled(Compiler::Program* prog) {
    if (!prog) return false;
    auto* options = prog->options();
    if (!options) return false;
    for (auto plugin : options->plugins) {
        if (plugin.name != "@effect/language-service") continue;
        auto* fields = as<TsOptions::JsonMap*>(plugin.raw);
        if (!fields) return true;
        auto diagnostics = fields->get_or_zero("diagnostics");
        if (diagnostics.is<bool>() && !as<bool>(diagnostics)) return false;
        auto severities = fields->get_or_zero("diagnosticSeverity");
        if (severities != nullptr && !severities.is<TsOptions::JsonMap*>()) return false;
        return true;
    }
    return false;
}
bool checking(Compiler::Program* prog) {
    if (!enabled(prog)) return false;
    auto* options = prog->options();
    return options->no_check != Core::TSTrue && options->list_files_only != Core::TSTrue;
}
static void ensure_relation_errors() {
    if (!g_relation_errors) g_relation_errors = create<HashMap<Ast::SourceFile*, Slice<RelationError>>>();
}
void record_relation_error(Checker::Type* source, Checker::Type* target, Ast::Node* error_node) {
    EffectNativeLock lock(g_effect_mu);
    if (!error_node) return;
    auto sf = Ast::get_source_file_of_node(error_node);
    if (!sf) return;
    ensure_relation_errors();
    g_relation_errors->ref(sf).push(RelationError{source, target, error_node});
}
static Slice<RelationError> take_relation_errors(Ast::SourceFile* sf) {
    EffectNativeLock lock(g_effect_mu);
    if (!g_relation_errors || !sf) return {};
    Slice<RelationError> out = g_relation_errors->operator[](sf);
    if (g_relation_errors->has(sf)) g_relation_errors->del(sf);
    // Deduplicate by (source, target, error_node) so re-checks do not repeat findings.
    Slice<RelationError> unique{};
    for (auto re : out) {
        bool seen = false;
        for (auto prev : unique)
            if (prev.source == re.source && prev.target == re.target && prev.error_node == re.error_node) {
                seen = true;
                break;
            }
        if (!seen) unique.push(re);
    }
    return unique;
}

void collect_for_file(Compiler::Program* prog, Ast::SourceFile* sf) {
    if (!checking(prog)) return;
    {
        EffectNativeLock lock(g_effect_mu);
        if (!g_initialized) {
            g_initialized = true;
            g_shared_generation.fetch_add(1, std::memory_order_relaxed);
            g_options = ParseOptions(prog && prog->opts.config ? prog->opts.config : nullptr);
            g_diags = {};
            g_blocking = false;
            g_done = Collections::new_set_with_size_hint<Ast::SourceFile*>(16);
            g_dup_cache = {};
        }
        if (!g_options.present || !g_options.diagnostics) return;
        if (!prog || !sf || g_done->has(sf)) return;
        g_done->add(sf);
    }
    auto* co = prog->options();
    if (co->no_check == Core::TSTrue || co->list_files_only == Core::TSTrue) return;
    if (sf->is_declaration_file || prog->is_source_file_from_external_library(sf)) return;
    if (prog->skip_type_checking(sf)) return;
    auto* c = prog->checker_pool->file_associations[sf];
    if (!c) return;
    auto& opts = g_options;
    auto& out = g_diags;
    Str config = prog->opts.config && prog->opts.config->config_name() != "" ? prog->opts.config->config_name().as_string() : Str{};
    Severity min_visible = SeverityMessage;
    if (opts.include_suggestions == false) min_visible = SeverityWarning;
    Str base_dir{};
    if (prog->opts.config && prog->opts.config->config_name() != "")
        base_dir = TsPath::get_directory_path(prog->opts.config->config_name());
    auto* file_severities = effective_severities(opts, sf->file_name(), base_dir);
    Options file_opts = effective_options(opts, sf->file_name(), base_dir);
    Slice<RelationError> relation_errors = take_relation_errors(sf);
    reset_modapi_for(sf);
    Slice<Directive*> dirs = collect_directives(sf->text());
    DirectiveSet ds;
    build_directive_set(ds, dirs);
    bool skip_all = false;
    for (auto rs : ds.file_level)
        if (rs.rule == "*") skip_all = true;
    if (skip_all) return;
    for (auto& rd : known_rules) {
        Str name = Str(rd.name, int(strlen(rd.name)));
        auto fn = rule_function(name);
        if (!fn) continue;
        Severity configured = rd.default_severity;
        if (file_severities) {
            if (auto [v, ok] = file_severities->get(name); ok) configured = v;
        }
        if (severity_off(configured) && !ds_has_enabling(ds, name)) continue;
        if (!severity_visible(configured, min_visible) && !ds_has_any(ds, name)) continue;
        if (ds_is_skip_file(ds, name)) continue;
        Slice<Hit> hits{};
        HashMap<Ast::Node*, bool> matched = make_map<Ast::Node*, bool>();
        RuleContext ctx{c, sf, &hits, &matched, &file_opts, relation_errors};
        bool prof = prof_on();
        long long p_ns = 0; usize p_mem = 0;
        if (prof) { p_ns = prof_now(); p_mem = arena_bytes(); }
        fn(ctx);
        if (prof) {
            long long d = prof_now() - p_ns;
            long long db = (long long)arena_bytes() - (long long)p_mem;
            std::lock_guard<std::mutex> lk(g_prof_mu);
            if (!g_prof) g_prof = create(make_map<Str, RuleProf>(256));
            RuleProf& rp = g_prof->ref(name);
            rp.ns += d; rp.bytes += db; ++rp.calls; rp.hits += len(hits);
        }
        for (auto& h : hits) {
            int line = Scanner::get_ecma_line_of_position(sf, h.start);
            Severity eff = ds_effective(ds, name, line, configured, true);
            if (severity_off(eff)) continue;
            if (!severity_visible(eff, min_visible)) continue;
            auto msg = create(Diagnostics::Message{h.code ? h.code : rd.code, category_of(eff), arena_copy(h.message)});
            Ast::Diagnostic* d =
                Ast::new_diagnostic(sf, Core::TextRange{Core::TextPos{h.start}, Core::TextPos{h.end}}, msg, nullptr);
            EffectNativeLock lock(g_effect_mu);
            out.push(d);
            auto [uses, _] = prog->effect_findings.load(sf);
            uses.push(d);
            prog->effect_findings.store(sf, uses);
            if (eff == SeverityError && !opts.ignore_errors_exit) g_blocking = true;
            else if (eff == SeverityWarning && !opts.ignore_warnings_exit) g_blocking = true;
            else if ((eff == SeveritySuggestion || eff == SeverityMessage) && !opts.ignore_suggestions_exit)
                g_blocking = true;
        }
    }
    Severity unused_def = SeverityWarning;
    if (file_severities) {
        if (auto [v, ok] = file_severities->get("unusedDirective"); ok) unused_def = v;
    }
    if (!severity_off(unused_def)) {
        for (auto d : dirs) {
            if (!d->next_line) continue;
            if (ds.used.has(d->line) && ds.used[d->line]) continue;
            // Wildcard next-line directives are never tracked as unused.
            bool wildcard = false;
            for (auto rs : d->rules)
                if (rs.rule == "*") wildcard = true;
            if (wildcard) continue;
            auto msg = create(Diagnostics::Message{377000, category_of(unused_def),
                                                   Str("@effect-diagnostics directive has no effect.")});
            EffectNativeLock lock(g_effect_mu);
            auto* diag =
                Ast::new_diagnostic(sf, Core::TextRange{Core::TextPos{d->pos}, Core::TextPos{d->end}}, msg, nullptr);
            out.push(diag);
            auto [uses, _] = prog->effect_findings.load(sf);
            uses.push(diag);
            prog->effect_findings.store(sf, uses);
            if (unused_def == SeverityError && !opts.ignore_errors_exit) g_blocking = true;
            else if (unused_def == SeverityWarning && !opts.ignore_warnings_exit) g_blocking = true;
            else if ((unused_def == SeveritySuggestion || unused_def == SeverityMessage) &&
                     !opts.ignore_suggestions_exit)
                g_blocking = true;
        }
    }
}

static Ast::Node* find_config_property(Ast::Node* object, Str name) {
    if (!object || !Ast::is_object_literal_expression(object)) return nullptr;
    Ast::Node* found = nullptr;
    for (auto prop : object->as_object_literal_expression()->properties->nodes) {
        if (!prop || !Ast::is_property_assignment(prop)) continue;
        auto pa = prop->as_property_assignment();
        if (!pa->name()) continue;
        auto [text, ok] = Ast::try_get_text_of_property_name(pa->name());
        if (ok && text == name) found = prop;
    }
    return found;
}
static Ast::Node* config_property_value(Ast::Node* object, Str name) {
    auto prop = find_config_property(object, name);
    return prop ? prop->as_property_assignment()->initializer : nullptr;
}
static Slice<Ast::Node*> config_array_elements(Ast::Node* node) {
    if (node && Ast::is_array_literal_expression(node)) return node->elements();
    return {};
}
static Ast::Node* effect_plugin_syntax(Ast::SourceFile* sf) {
    if (!sf) return nullptr;
    auto compiler_options = TsOptions::for_each_ts_config_prop_array<Ast::Node>(
        sf, "compilerOptions",
        [](Ast::PropertyAssignment* property) -> Ast::Node* { return property->initializer; });
    auto plugins = config_property_value(compiler_options, "plugins");
    for (auto plugin : config_array_elements(plugins)) {
        auto name = config_property_value(plugin, "name");
        if (!name || !Ast::is_string_literal_like(name)) continue;
        if (name->text() == "@effect/language-service") return plugin;
    }
    return nullptr;
}
static bool rule_is_deprecated(Str name) { return name == "preferSchemaOverJson"; }
static Str deprecated_rule_replacements(Str name) {
    if (name == "preferSchemaOverJson") return sstr("`globalJsonInEffect` or `globalJson`");
    return {};
}
static bool meta_diagnostic_blocks(Severity sev, Options& opts) {
    if (sev == SeverityError) return !opts.ignore_errors_exit;
    if (sev == SeverityWarning) return !opts.ignore_warnings_exit;
    if (sev == SeveritySuggestion || sev == SeverityMessage) return !opts.ignore_suggestions_exit;
    return false;
}

// Reproduces the pinned plugin's effectconfigcheck validation: unknown and
// deprecated rule names are reported against the written tsconfig entries.
static void validate_effect_rule_names(TsOptions::ParsedCommandLine* cmd, Options& opts,
                                       Slice<Ast::Diagnostic*>& out, bool& blocking) {
    if (!opts.present || !opts.diagnostics) return;
    Severity unknown_sev = SeverityWarning;
    Severity deprecated_sev = SeverityWarning;
    if (opts.severities) {
        if (auto [v, ok] = opts.severities->get("unknownRuleName"); ok) unknown_sev = v;
        if (auto [v, ok] = opts.severities->get("deprecatedRuleName"); ok) deprecated_sev = v;
    }
    if (severity_off(unknown_sev) && severity_off(deprecated_sev)) return;
    Ast::SourceFile* sf = cmd && cmd->config_file ? cmd->config_file->source_file : nullptr;
    Ast::Node* plugin = effect_plugin_syntax(sf);
    auto report = [&](Ast::Node* syntax, Str name, Severity sev, i32 code, Str message) {
        if (severity_off(sev)) return;
        Ast::Node* name_node = nullptr;
        if (auto prop = find_config_property(syntax, name))
            name_node = prop->as_property_assignment()->name();
        auto m = create(Diagnostics::Message{code, category_of(sev), arena_copy(message)});
        out.push(TsOptions::create_diagnostic_for_node_in_source_file_or_compiler_diagnostic(sf, name_node, m, nullptr));
        if (meta_diagnostic_blocks(sev, opts)) blocking = true;
    };
    auto check_severities = [&](Collections::OrderedMap<Str, Severity>* severities, Ast::Node* syntax) {
        if (!severities) return;
        Slice<Str> unknown{};
        Slice<Str> deprecated{};
        for (auto [k, v] : severities->mp) {
            if (k == "unusedDirective" || k == "unknownRuleName" || k == "deprecatedRuleName") continue;
            if (!is_known_rule(k)) unknown.push(k);
            else if (rule_is_deprecated(k)) deprecated.push(k);
        }
        Slices::sort_func(unknown, [](Str a, Str b) { return Cmp::compare(a, b) < 0; });
        Slices::sort_func(deprecated, [](Str a, Str b) { return Cmp::compare(a, b) < 0; });
        for (auto name : unknown) {
            Str msg = Str("Unknown Effect diagnostic rule `") + name +
                      "` in `diagnosticSeverity`. effect(unknownRuleName)";
            report(syntax, name, unknown_sev, 377134, msg);
        }
        for (auto name : deprecated) {
            Str msg = Str("Effect diagnostic rule `") + name + "` is deprecated; use " +
                      deprecated_rule_replacements(name) + " instead. effect(deprecatedRuleName)";
            report(syntax, name, deprecated_sev, 377158, msg);
        }
    };
    check_severities(opts.severities, config_property_value(plugin, "diagnosticSeverity"));
    Slice<Ast::Node*> local_overrides{};
    for (auto element : config_array_elements(config_property_value(plugin, "overrides")))
        if (element && Ast::is_object_literal_expression(element)) local_overrides.push(element);
    int local_start = len(opts.overrides) - len(local_overrides);
    for (int i = 0; i < len(opts.overrides); ++i) {
        Ast::Node* syntax = nullptr;
        if (local_start >= 0 && i >= local_start)
            syntax = config_property_value(config_property_value(local_overrides[i - local_start], "options"),
                                           "diagnosticSeverity");
        check_severities(opts.overrides[i].severities, syntax);
    }
}

Slice<Ast::Diagnostic*> finish(Compiler::Program* prog, TsOptions::ParsedCommandLine* cmd, Str config,
                               bool& blocking) {
    blocking = false;
    if (!enabled(prog)) return {};
    EffectNativeLock lock(g_effect_mu);
    Slice<Ast::Diagnostic*> out = g_diags;
    blocking = g_blocking;
    Options opts = ParseOptions(cmd);
    if (prof_on()) prof_report();
    if (opts.present && opts.diagnostics) validate_effect_rule_names(cmd, opts, out, blocking);
    // Reset for the next top-level invocation (watch mode).
    g_initialized = false;
    g_diags = {};
    g_blocking = false;
    g_done = {};
    g_dup_cache = {};
    if (g_relation_errors) {
        g_relation_errors->release();
        g_relation_errors = nullptr;
    }
    return out;
}
} // namespace EffectNative
