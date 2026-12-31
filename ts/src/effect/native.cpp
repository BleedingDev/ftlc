// MIT License, see LICENSE
// Native Effect diagnostics for FTL TS. This is an independent C++ implementation
// of the pinned @effect/language-service rules (effect 0.80.0), evaluated on
// FTL's own program, AST, binder and type checker. It has no tsrs, Rust, Go, JS
// or dynamic library dependency.

namespace EffectNative {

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
struct Override {
    Slice<Str> include{};
    Slice<Str> exclude{};
    Collections::OrderedMap<Str, Severity>* severities{};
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
    if (Strings::has_prefix(pattern, "${configDir}")) pattern = base_dir + pattern.from(12);
    else if (!Strings::has_prefix(pattern, "/") && base_dir.n) pattern = base_dir + Str("/") + pattern;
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
    {"importFromBarrel", 377028, SeverityOff},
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
struct RuleContext {
    Checker::Checker* c{};
    Ast::SourceFile* sf{};
    Slice<Hit>* hits{};
    HashMap<Ast::Node*, bool>* matched{};
    Options* opts{};
    void add(int start, int end, Str msg, i32 code = 0) {
        Hit h;
        h.code = code;
        h.message = msg;
        h.start = start;
        h.end = end;
        hits->push(h);
    }
};

static bool is_effect_package_file(Ast::SourceFile* f) {
    if (!f) return false;
    Str n = f->file_name();
    return Strings::contains(n, "/node_modules/effect/") || Strings::contains(n, "/node_modules/@effect/");
}
static Ast::Symbol* alias_target_of(Checker::Checker* c, Ast::Symbol* sym) {
    if (sym && (sym->flags() & Ast::SymbolFlagsAlias)) {
        auto target = c->resolve_alias(sym);
        if (target) return target;
    }
    return sym;
}
static bool symbol_in_effect_package(Checker::Checker* c, Ast::Symbol* sym) {
    if (!sym) return false;
    sym = alias_target_of(c, sym);
    for (auto d : sym->declarations()) {
        auto f = Ast::get_source_file_of_node(d);
        if (is_effect_package_file(f)) return true;
    }
    return false;
}
static bool is_effect_api(Checker::Checker* c, Ast::Node* node, Str api) {
    if (!node) return false;
    if (Ast::is_identifier(node)) {
        if (node->text() != api) return false;
        return symbol_in_effect_package(c, c->get_symbol_at_location(node));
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
static bool effect_type(Checker::Checker* c, Checker::Type* t, EffectParts& out) {
    if (!t) return false;
    if (auto vs = c->get_type_of_property_of_type(t, "~effect/Effect"))
        if (parse_variance_struct(c, vs, out)) return true;
    // Effect v3: the variance structure is exposed through a property whose type has _A/_E/_R.
    auto props = c->get_properties_of_type(t);
    for (auto p : props) {
        if (!(p->flags() & Ast::SymbolFlagsProperty)) continue;
        if (p->flags() & Ast::SymbolFlagsOptional) continue;
        auto pt = c->get_type_of_symbol(p);
        if (parse_variance_struct(c, pt, out)) return true;
    }
    return false;
}
static bool strict_effect_type(Checker::Checker* c, Checker::Type* t, EffectParts& out) {
    if (!t) return false;
    auto sym = t->symbol();
    if (!sym || sym->name() != "Effect") return false;
    return effect_type(c, t, out);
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
    auto t = c->get_type_of_expression(parent);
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

static void rule_promiseInEffectSuccess(RuleContext& ctx) {
    auto c = ctx.c;
    Slice<Ast::Node*> nodes{};
    walk(ctx.sf, [&](Ast::Node* n) { nodes.push(n); });
    // Post-order: children before parents. walk pushes pre-order; process reversed.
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
        Checker::Type* t = nullptr;
        if (Ast::is_call_expression(node)) {
            auto sig = c->get_resolved_signature(node, nullptr, Checker::CheckModeNormal);
            if (sig) t = c->get_return_type_of_signature(sig);
        }
        if (!t) t = c->get_type_of_expression(node);
        EffectParts effect;
        if (!strict_effect_type(c, t, effect)) continue;
        if (!type_contains_promise(c, effect.a)) continue;
        if (explicit_promise_context(c, node)) continue;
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
    Slice<Ast::Node*> nodes{};
    walk(sf, [&](Ast::Node* n) { nodes.push(n); });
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
    if (n == "gen" || n == "fn" || n == "fnUntraced" || n == "sync" || n == "suspend") {
        // A callback argument (not the receiver of a property method).
        return len(((Ast::Node*)call)->arguments()) > 0 && ((Ast::Node*)call)->arguments()[0] == fn;
    }
    return false;
}
static bool in_effect_context(Ast::Node* node) {
    for (auto cur = node; cur; cur = cur->parent) {
        if (Ast::is_function_like(cur) && function_is_effect_callback(cur)) return true;
    }
    return false;
}
static Ast::Symbol* global_symbol(Checker::Checker* c, Str name) {
    return c->resolve_name(nullptr, name, Ast::SymbolFlagsValue, nullptr, false, false);
}
static bool same_symbol(Checker::Checker* c, Ast::Symbol* a, Ast::Symbol* b) {
    if (!a || !b) return false;
    return c->get_symbol_if_same_reference(a, b) != nullptr;
}
static bool is_reference_to_global(Checker::Checker* c, Ast::Node* node, Str name) {
    if (!node) return false;
    auto g = global_symbol(c, name);
    if (!g) return false;
    auto sym = c->get_symbol_at_location(node);
    if (!sym) return false;
    return same_symbol(c, g, sym);
}
static bool is_global_member(Checker::Checker* c, Ast::Node* expr, Str global_name, Str member) {
    if (!expr || !Ast::is_property_access_expression(expr)) return false;
    auto pa = expr->as_property_access_expression();
    if (!pa->name() || pa->name()->text() != member) return false;
    auto g = global_symbol(c, global_name);
    if (!g) return false;
    auto gt = c->get_type_of_symbol(g);
    if (!gt) return false;
    auto prop = c->get_property_of_type(gt, member);
    if (!prop) return false;
    auto actual = c->get_symbol_at_location(expr);
    if (!actual) return false;
    return same_symbol(c, prop, actual);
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
        if (!in_effect_context(node)) continue;
        auto e = node->as_new_expression()->expression;
        auto sym = e ? ctx.c->get_symbol_at_location(e) : nullptr;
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
            if (!is_global_member(ctx.c, call->expression, "console", sstr(methods[i]))) continue;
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
        if (!is_global_member(ctx.c, call->expression, "crypto", "randomUUID")) continue;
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
    Str pkg = "effect/http";
    for (auto node : collect_nodes(ctx.sf)) {
        if (node->kind != Ast::KindCallExpression) continue;
        if (in_effect_context(node) != in_effect) continue;
        auto call = node->as_call_expression();
        auto sym = call->expression ? ctx.c->get_symbol_at_location(call->expression) : nullptr;
        if (!same_symbol(ctx.c, g, sym)) continue;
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
        if (!is_global_member(ctx.c, call->expression, "Math", "random")) continue;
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
            if (!is_global_member(ctx.c, call->expression, "Date", "now")) continue;
            add_hit(ctx, node,
                    sstr(in_effect ? "This Effect code uses `Date.now()`, time access in Effect code is represented through "
                                "`Clock` from Effect. effect(globalDateInEffect)" : "This code uses `Date.now()`, time access is represented through `Clock` from Effect. "
                                "effect(globalDate)"),
                    in_effect ? 377067 : 377066);
        } else {
            auto e = node->as_new_expression()->expression;
            auto sym = e ? ctx.c->get_symbol_at_location(e) : nullptr;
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
    n = Ast::skip_parentheses(n);
    if (!n) return false;
    if (n->kind == Ast::KindIdentifier && n->text() == "undefined") return true;
    if (n->kind == Ast::KindVoidExpression) {
        auto op = Ast::skip_parentheses(n->as_void_expression()->expression);
        return op && op->kind == Ast::KindNumericLiteral && op->text() == "0";
    }
    return false;
}
static bool is_never_type(Checker::Type* t) { return t && (t->flags_ & Checker::TypeFlagsNever); }
static bool is_void_type(Checker::Type* t) { return t && (t->flags_ & Checker::TypeFlagsVoid); }
static bool is_undefined_type(Checker::Type* t) { return t && (t->flags_ & Checker::TypeFlagsUndefined); }

static void check_succeed_constant(RuleContext& ctx, Ast::Node* call_node, Ast::Node* arg) {
    if (!arg) return;
    auto t = ctx.c->get_type_of_expression(call_node);
    EffectParts parts;
    if (!strict_effect_type(ctx.c, t, parts)) return;
    if (is_void_type(parts.a)) {
        add_hit(ctx, call_node,
                "`Effect.void` represents the same outcome as `Effect.succeed(undefined)` or "
                "`Effect.succeed(void 0)`. effect(effectSucceedWithVoid)",
                377016);
    } else if (is_undefined_type(parts.a)) {
        add_hit(ctx, call_node,
                "`Effect.undefined` represents the same outcome as `Effect.succeed(undefined)` or "
                "`Effect.succeed(void 0)`. effect(effectSucceedWithUndefined)",
                377162);
    }
}
static void rule_effectSucceedConstants(RuleContext& ctx) {
    for (auto node : collect_nodes(ctx.sf)) {
        if (node->kind != Ast::KindCallExpression) continue;
        auto call = node->as_call_expression();
        if (!is_effect_api(ctx.c, call->expression, "succeed")) continue;
        if (len(node->arguments()) != 1) continue;
        auto arg = node->arguments()[0];
        if (!is_undefined_constant(arg)) continue;
        check_succeed_constant(ctx, node, arg);
    }
}
static void rule_effectSucceedWithVoid(RuleContext& ctx) { rule_effectSucceedConstants(ctx); }
static void rule_effectSucceedWithUndefined(RuleContext& ctx) { rule_effectSucceedConstants(ctx); }

static bool is_void_callback(Ast::Node* n) {
    n = Ast::skip_parentheses(n);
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
    n = Ast::skip_parentheses(n);
    while (n && n->kind == Ast::KindPrefixUnaryExpression) {
        auto u = n->as_prefix_unary_expression();
        if (u->operator_ != Ast::KindMinusToken && u->operator_ != Ast::KindPlusToken) return false;
        n = Ast::skip_parentheses(u->operand);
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
    for (auto node : collect_nodes(ctx.sf)) {
        if (node->kind != Ast::KindCallExpression) continue;
        auto call = node->as_call_expression();
        bool is_literals = is_effect_api(ctx.c, call->expression, "Literals");
        bool is_literal = is_effect_api(ctx.c, call->expression, "Literal") || is_effect_api(ctx.c, call->expression, "tag");
        if (!is_literals && !is_literal) continue;
        if (len(node->arguments()) < 1) continue;
        Slice<Ast::Node*> values{};
        if (is_literals) {
            auto arg = Ast::skip_parentheses(node->arguments()[0]);
            if (arg && arg->kind == Ast::KindArrayLiteralExpression) {
                auto arr = arg->as_array_literal_expression();
                for (auto el : arr->elements->nodes) values.push(el);
            }
        } else {
            values.push(node->arguments()[0]);
        }
        for (auto v : values) {
            Str text;
            if (!is_finite_number_literal(v, text)) continue;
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
        if (Ast::is_property_access_expression(call->expression)) {
            auto pa = call->expression->as_property_access_expression();
            if (pa->name() && pa->name()->text() == "pipe" && len(node->arguments()) == 0) {
                add_hit(ctx, node, "This pipe call contains no arguments. effect(unnecessaryPipe)", 377013);
                continue;
            }
        }
        if (len(node->arguments()) == 1 && Ast::is_identifier(call->expression) && call->expression->text() == "pipe")
            add_hit(ctx, node, "This pipe call contains no arguments. effect(unnecessaryPipe)", 377013);
    }
}


static bool function_arg_of_effect_api(Checker::Checker* c, Ast::Node* fn, const char** variant) {
    auto parent = fn->parent;
    while (parent && Ast::is_parenthesized_expression(parent)) parent = parent->parent;
    if (!parent || parent->kind != Ast::KindCallExpression) return false;
    auto call = parent->as_call_expression();
    auto callee = call->expression;
    if (len(parent->arguments()) == 0 || parent->arguments()[0] != fn) return false;
    if (!callee) return false;
    // Effect.gen(cb)
    if (is_effect_api(c, callee, "gen")) {
        if (variant && *variant) *variant = "gen";
        return true;
    }
    if (is_effect_api(c, callee, "fn") || is_effect_api(c, callee, "fnUntraced")) {
        if (variant && *variant) *variant = "fn";
        return true;
    }
    // Effect.fn("name")(cb): outer call's callee is the Effect.fn(...) call.
    if (Ast::is_call_expression(callee)) {
        auto inner = callee->as_call_expression();
        if (is_effect_api(c, inner->expression, "fn") || is_effect_api(c, inner->expression, "fnUntraced")) {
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
        auto fn = Ast::skip_parentheses(node->arguments()[0]);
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
        walk(y->expression, [&](Ast::Node* n) {
            if (n != y->expression && n->kind == Ast::KindYieldExpression) nested_yield = true;
        });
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
            auto a = Ast::skip_parentheses(arg);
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
static void rule_preferSucceedSomeOrNone(RuleContext& ctx) {
    for (auto node : collect_nodes(ctx.sf)) {
        if (node->kind != Ast::KindCallExpression) continue;
        auto call = node->as_call_expression();
        if (!is_effect_api(ctx.c, call->expression, "succeed")) continue;
        if (len(node->arguments()) != 1) continue;
        auto arg = Ast::skip_parentheses(node->arguments()[0]);
        if (!arg || arg->kind != Ast::KindCallExpression) continue;
        auto inner = arg->as_call_expression();
        bool none = is_effect_api(ctx.c, inner->expression, "none");
        bool some = is_effect_api(ctx.c, inner->expression, "some");
        if (!none && !some) continue;
        Str repl = none ? "succeedNone" : "succeedSome";
        add_hit(ctx, node, "`Effect." + repl + "` expresses this Option success value directly. effect(preferSucceedSomeOrNone)",
                377117);
    }
}
static bool is_option_some_callback(Checker::Checker* c, Ast::Node* node) {
    if (!node) return false;
    node = Ast::skip_parentheses(node);
    if (!node) return false;
    if (is_effect_api(c, node, "some")) return true;
    if (!Ast::is_function_like(node)) return false;
    if (len(node->parameters()) != 1) return false;
    auto body = node->body();
    if (!body || body->kind == Ast::KindBlock) return false;
    body = Ast::skip_parentheses(body);
    if (!body || body->kind != Ast::KindCallExpression) return false;
    auto call = body->as_call_expression();
    if (!is_effect_api(c, call->expression, "some")) return false;
    if (len(body->arguments()) != 1) return false;
    auto arg = Ast::skip_parentheses(body->arguments()[0]);
    auto param = node->parameters()[0]->name();
    return arg && param && Ast::is_identifier(arg) && Ast::is_identifier(param) && arg->text() == param->text();
}
static void rule_mapSomeToAsSome(RuleContext& ctx) {
    for (auto node : collect_nodes(ctx.sf)) {
        if (node->kind != Ast::KindCallExpression) continue;
        auto call = node->as_call_expression();
        // Effect.map(effect, Option.some)
        if (is_effect_api(ctx.c, call->expression, "map") && len(node->arguments()) == 2) {
            if (is_option_some_callback(ctx.c, node->arguments()[1]))
                add_hit(ctx, call->expression,
                        "`Effect.asSome` expresses wrapping the success value in `Option.some` directly. "
                        "effect(mapSomeToAsSome)",
                        377114);
            continue;
        }
        // x.pipe(Effect.map(Option.some))
        if (Ast::is_property_access_expression(call->expression)) {
            auto pa = call->expression->as_property_access_expression();
            if (pa->name() && pa->name()->text() == "pipe") {
                for (auto arg : node->arguments()) {
                    if (!Ast::is_call_expression(arg)) continue;
                    auto m = arg->as_call_expression();
                    if (!is_effect_api(ctx.c, m->expression, "map")) continue;
                    if (len(arg->arguments()) == 1 && is_option_some_callback(ctx.c, arg->arguments()[0]))
                        add_hit(ctx, m->expression,
                                "`Effect.asSome` expresses wrapping the success value in `Option.some` directly. "
                                "effect(mapSomeToAsSome)",
                                377114);
                }
            }
        }
    }
}
static void rule_effectSleepZeroToYieldNow(RuleContext& ctx) {
    for (auto node : collect_nodes(ctx.sf)) {
        if (node->kind != Ast::KindCallExpression) continue;
        auto call = node->as_call_expression();
        if (!is_effect_api(ctx.c, call->expression, "sleep")) continue;
        if (len(node->arguments()) != 1) continue;
        auto arg = Ast::skip_parentheses(node->arguments()[0]);
        if (!arg) continue;
        bool zero = arg->kind == Ast::KindNumericLiteral && arg->text() == "0";
        if (!zero) continue;
        add_hit(ctx, call->expression,
                "Consider `Effect.yieldNow` for cooperative yielding instead of sleeping for zero duration. "
                "effect(effectSleepZeroToYieldNow)",
                377142);
    }
}

static bool is_string_literal_text(Ast::Node* n, Str want) {
    return n && n->kind == Ast::KindStringLiteral && n->text() == want;
}
static void rule_obsoleteImports(RuleContext& ctx) {
    static const struct { const char* module; const char* alternative; i32 code; } table[] = {
        {"@effect/schema/Schema", "Schema", 377128},
        {"@effect/schema", "Schema", 377128},
        {"@effect/match", "Match", 377129},
    };
    for (auto node : collect_nodes(ctx.sf)) {
        if (node->kind != Ast::KindImportDeclaration) continue;
        auto spec = node->as_import_declaration()->module_specifier;
        if (!spec || spec->kind != Ast::KindStringLiteral) continue;
        for (auto& entry : table) {
            if (spec->text() != sstr(entry.module)) continue;
            Str m = Str("This module reference imports `") + sstr(entry.module) +
                    Str("`, which is obsolete in Effect v4. In Effect v4, ") +
                    sstr(entry.code == 377128 ? "Schema is provided directly by `Schema` from `effect` (or "
                                                "`effect/Schema`). effect(obsoleteSchemaImport)"
                                              : "pattern matching is provided directly by `Match` from `effect` (or "
                                                "`effect/Match`). effect(obsoleteMatchImport)");
            add_hit(ctx, spec, m, entry.code);
            break;
        }
    }
}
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
        auto arg = Ast::skip_parentheses(node->arguments()[0]);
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
static void rule_effectTryWithoutCatch(RuleContext& ctx) {
    for (auto node : collect_nodes(ctx.sf)) {
        if (node->kind != Ast::KindCallExpression) continue;
        auto call = node->as_call_expression();
        Str api{};
        if (is_effect_api(ctx.c, call->expression, "try")) api = "try";
        else if (is_effect_api(ctx.c, call->expression, "tryPromise")) api = "tryPromise";
        else continue;
        if (len(node->arguments()) != 1) continue;
        auto arg = Ast::skip_parentheses(node->arguments()[0]);
        if (!arg || !Ast::is_function_like(arg)) continue;
        auto t = ctx.c->get_type_of_expression(node);
        EffectParts parts;
        if (!strict_effect_type(ctx.c, t, parts)) continue;
        Str err = ctx.c->type_to_string(parts.e);
        Str m = Str("Effect.") + api + " is called without a `catch` handler, so failures surface as the generic `" +
                  err + "`. The object form `{ try, catch }` maps the cause to a typed, domain-specific error. "
                        "effect(effectTryWithoutCatch)";
        add_hit(ctx, call->expression, m, 377169);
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
static void run_schema_sync(RuleContext& ctx, bool in_effect) {
    for (auto node : collect_nodes(ctx.sf)) {
        if (node->kind != Ast::KindCallExpression) continue;
        if (in_effect_context(node) != in_effect) continue;
        auto call = node->as_call_expression();
        auto callee = call->expression;
        if (!callee) continue;
        for (auto& api : schema_sync_apis) {
            if (!is_effect_api(ctx.c, callee, sstr(api.sync))) continue;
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
static void rule_unnecessaryFailYieldableError(RuleContext& ctx) {
    for (auto node : collect_nodes(ctx.sf)) {
        if (node->kind != Ast::KindYieldExpression) continue;
        auto y = node->as_yield_expression();
        if (!y->asterisk_token || !y->expression) continue;
        auto expr = Ast::skip_parentheses(y->expression);
        if (!expr || expr->kind != Ast::KindCallExpression) continue;
        auto call = expr->as_call_expression();
        if (!is_effect_api(ctx.c, call->expression, "fail")) continue;
        if (len(expr->arguments()) != 1) continue;
        Ast::Node* fn = nullptr;
        for (auto cur = node; cur; cur = cur->parent) {
            if (Ast::is_function_like(cur)) {
                if (function_arg_of_effect_api(ctx.c, cur, nullptr)) fn = cur;
                break;
            }
        }
        if (!fn) continue;
        auto arg = Ast::skip_parentheses(expr->arguments()[0]);
        if (!arg || arg->kind != Ast::KindNewExpression) continue;
        auto cls = class_declaration_of(ctx.c, arg->as_new_expression()->expression);
        if (!cls) continue;
        bool yieldable = class_extends_expression(ctx.c, cls, "TaggedError", "Data") ||
                         class_extends_expression(ctx.c, cls, "TaggedError", "Schema") ||
                         class_extends_expression(ctx.c, cls, "Error", "Data") ||
                         class_extends_expression(ctx.c, cls, "TaggedClass", "Data");
        if (!yieldable) continue;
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
        if (is_global_member(ctx.c, call->expression, "JSON", "parse")) method = "parse";
        else if (is_global_member(ctx.c, call->expression, "JSON", "stringify")) method = "stringify";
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
            Ast::Node* found = nullptr;
            walk(expr, [&](Ast::Node* n) {
                if (!found && Ast::is_property_access_expression(n)) {
                    auto pa = n->as_property_access_expression();
                    if (pa->name() && pa->name()->text() == "TaggedError" && pa->expression &&
                        Ast::is_identifier(pa->expression) && pa->expression->text() == "Data")
                        found = n;
                }
            });
            if (!found) continue;
            Ast::Node* className = node->name();
            if (!className) className = found;
            add_hit(ctx, className,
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
static void rule_lazyEffect(RuleContext& ctx) {
    for (auto node : collect_nodes(ctx.sf)) {
        if (node->kind != Ast::KindPropertySignature) continue;
        auto type = node->type();
        if (!type || type->kind != Ast::KindFunctionType) continue;
        auto ft = type->as_function_type_node();
        if (ft->FunctionLikeBase::parameters && len(ft->FunctionLikeBase::parameters->nodes)) continue;
        auto ret_type = ft->FunctionLikeBase::type;
        if (!ret_type) continue;
        auto rt = ctx.c->get_type_from_type_node(ret_type);
        EffectParts parts;
        if (!strict_effect_type(ctx.c, rt, parts)) continue;
        auto parent = Ast::find_ancestor(node, [](Ast::Node* n) { return n->kind == Ast::KindInterfaceDeclaration; });
        if (!parent) continue;
        auto iname = parent->name();
        auto mname = node->name();
        if (!iname || !mname) continue;
        Str m = Str("Interface '") + iname->text() + "' member '" + mname->text() +
                  "' returns a lazy Effect. Effect is already lazy, so wrapping it in a zero-argument function adds "
                  "unnecessary indirection. effect(lazyEffect)";
        add_hit(ctx, node, m, 377091);
    }
}
static void rule_errorPayloadShadowsName(RuleContext& ctx) {
    for (auto node : collect_nodes(ctx.sf)) {
        if (node->kind != Ast::KindClassDeclaration) continue;
        auto elems = Ast::get_heritage_elements(node, Ast::KindExtendsKeyword);
        if (!len(elems)) continue;
        auto el = elems[0];
        if (!el || el->kind != Ast::KindExpressionWithTypeArguments) continue;
        auto ewa = el->as_expression_with_type_arguments();
        bool is_tagged = false;
        walk(ewa->expression, [&](Ast::Node* n) {
            if (Ast::is_property_access_expression(n)) {
                auto pa = n->as_property_access_expression();
                if (pa->name() && pa->name()->text() == "TaggedError") is_tagged = true;
            }
        });
        if (!is_tagged || !ewa->type_arguments) continue;
        for (auto arg : ewa->type_arguments->nodes) {
            if (!arg || arg->kind != Ast::KindTypeLiteral) continue;
            for (auto member : arg->members()) {
                auto name = member->name();
                if (name && ((Ast::is_identifier(name) && name->text() == "name") ||
                             (Ast::is_string_literal(name) && name->text() == "name"))) {
                    add_hit(ctx, ewa->expression,
                            "The payload field `name` shadows this error's own `name`, so logs and `String(error)` "
                            "show the field value instead of the error type. Consider renaming it. "
                            "effect(errorPayloadShadowsName)",
                            377145);
                    return;
                }
            }
        }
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
static Str declaration_stability_tag(Ast::SourceFile* sf, Ast::Node* decl) {
    if (!sf || !decl) return {};
    switch (decl->kind) {
        case Ast::KindSourceFile:
        case Ast::KindExportSpecifier:
        case Ast::KindImportSpecifier:
        case Ast::KindNamespaceExport:
        case Ast::KindNamespaceImport:
        case Ast::KindImportClause:
        case Ast::KindNamedImports:
        case Ast::KindNamedExports:
            // JSDoc on `export * as X` / `export { X }` attaches to the
            // enclosing import/export declaration, not the member symbol.
            return {};
        default: break;
    }
    int start = error_start(sf, decl);
    Str before = sf->text().to(start);
    int at = Strings::last_index(before, "/**");
    if (at < 0) return {};
    Str region = before.from(at);
    int close = Strings::index(region, "*/");
    if (close < 0) return {};
    if (close + 2 < region.n) {
        Str between = Strings::trim_space(region.from(close + 2));
        if (between.n) return {};
    }
    if (Strings::contains(region, "@stability unstable")) return "unstable";
    if (Strings::contains(region, "@stability experimental")) return "experimental";
    if (Strings::contains(region, "@stability stable")) return "stable";
    return {};
}
static Str declaration_stability_tag_full(Ast::SourceFile* sf, Ast::Node* decl) {
    auto tag = declaration_stability_tag(sf, decl);
    if (tag.n) return tag;
    if (decl && decl->kind == Ast::KindVariableDeclaration && decl->parent &&
        decl->parent->kind == Ast::KindVariableDeclarationList && decl->parent->parent &&
        decl->parent->parent->kind == Ast::KindVariableStatement) {
        auto f2 = Ast::get_source_file_of_node(decl->parent->parent);
        return declaration_stability_tag(f2 ? f2 : sf, decl->parent->parent);
    }
    return {};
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
        auto next = c->get_symbol_at_location(Ast::skip_parentheses(init));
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
static void run_stability_api(RuleContext& ctx, int mode) {
    Slice<Str>& allowed = mode == 1 ? ctx.opts->allowed_experimental : ctx.opts->allowed_unstable;
    Str wanted = sstr(mode == 1 ? "experimental" : "unstable");
    for (auto node : collect_nodes(ctx.sf)) {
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
        auto resolved_sym = raw_sym;
        if (resolved_sym && (resolved_sym->flags() & Ast::SymbolFlagsAlias))
            resolved_sym = ctx.c->resolve_alias(resolved_sym);
        if (!selected_decl || (!symbol_has_declaration(raw_sym, selected_decl) &&
                               !symbol_has_declaration(resolved_sym, selected_decl))) {
            if (!info.tag.n) info = declared_stability_of_symbol(ctx.c, raw_sym);
            if (!info.tag.n && resolved_sym && resolved_sym != raw_sym)
                info = declared_stability_of_symbol(ctx.c, resolved_sym);
        }
        if (info.tag != wanted) continue;
        bool allowed_here = false;
        Str api_name{};
        stability_api_decision(ctx.c, info.decl, allowed, allowed_here, api_name);
        if (allowed_here) continue;
        Str name = api_name.n ? api_name : node->text();
        Str msg = mode == 1
                      ? Str("`") + name + "` is an experimental API. effect(experimentalApiUsage)"
                      : Str("`") + name +
                            "` is an unstable API. Breaking changes may happen between versions. "
                            "effect(unstableApiUsage)";
        add_hit(ctx, node, msg, mode == 1 ? 377135 : 377136);
    }
}
static void rule_unstableApiUsage(RuleContext& ctx) { run_stability_api(ctx, 0); }
static void rule_experimentalApiUsage(RuleContext& ctx) { run_stability_api(ctx, 1); }
using RuleFn = void (*)(RuleContext&);
static RuleFn rule_function(Str name) {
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
    if (name == "effectSucceedWithVoid" || name == "effectSucceedWithUndefined") return rule_effectSucceedConstants;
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
    if (name == "obsoleteSchemaImport" || name == "obsoleteMatchImport") return rule_obsoleteImports;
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
static bool g_initialized;
static Options g_options;
static Slice<Ast::Diagnostic*> g_diags;
static bool g_blocking;
static Collections::Set<Ast::SourceFile*>* g_done{};

static void collect_for_file(Compiler::Program* prog, Ast::SourceFile* sf) {
    if (!g_initialized) {
        g_initialized = true;
        g_options = ParseOptions(prog && prog->opts.config ? prog->opts.config : nullptr);
        g_diags = {};
        g_blocking = false;
        g_done = Collections::new_set_with_size_hint<Ast::SourceFile*>(16);
    }
    if (!g_options.present || !g_options.diagnostics) return;
    if (!prog || !sf || g_done->has(sf)) return;
    g_done->add(sf);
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
        RuleContext ctx{c, sf, &hits, &matched, &opts};
        fn(ctx);
        for (auto& h : hits) {
            int line = Scanner::get_ecma_line_of_position(sf, h.start);
            Severity eff = ds_effective(ds, name, line, configured, true);
            if (severity_off(eff)) continue;
            if (!severity_visible(eff, min_visible)) continue;
            auto msg = create(Diagnostics::Message{h.code ? h.code : rd.code, category_of(eff), arena_copy(h.message)});
            Ast::Diagnostic* d =
                Ast::new_diagnostic(sf, Core::TextRange{Core::TextPos{h.start}, Core::TextPos{h.end}}, msg, nullptr);
            out.push(d);
            auto uses = prog->effect_findings[sf];
            uses.push(d);
            prog->effect_findings.set(sf, uses);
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
            bool all_implemented = true;
            for (auto rs : d->rules)
                if (rs.rule != "*" && !rule_function(rs.rule)) all_implemented = false;
            if (!all_implemented) continue;
            auto msg = create(Diagnostics::Message{377000, category_of(unused_def),
                                                   Str("@effect-diagnostics directive has no effect.")});
            out.push(Ast::new_diagnostic(sf, Core::TextRange{Core::TextPos{d->pos}, Core::TextPos{d->end}}, msg,
                                         nullptr));
        }
    }
}

static Slice<Ast::Diagnostic*> finish(Compiler::Program* prog, TsOptions::ParsedCommandLine* cmd, Str config,
                                      bool& blocking) {
    Slice<Ast::Diagnostic*> out = g_diags;
    blocking = g_blocking;
    if (!g_initialized) {
        g_initialized = true;
        g_options = ParseOptions(cmd);
        g_diags = {};
        g_blocking = false;
        g_done = Collections::new_set_with_size_hint<Ast::SourceFile*>(16);
        out = {};
        blocking = false;
    }
    if (g_options.present && g_options.diagnostics) {
        Options& opts = g_options;
        if (opts.severities) {
            Slice<Str> unknown{};
            for (auto [k, v] : opts.severities->mp) {
                if (is_known_rule(k) || k == "unusedDirective" || k == "unknownRuleName" ||
                    k == "deprecatedRuleName")
                    continue;
                unknown.push(k);
            }
            if (len(unknown)) {
                Slices::sort_func(unknown, [](Str a, Str b) { return Cmp::compare(a, b) < 0; });
                Severity sev = SeverityWarning;
                if (auto [v, ok] = opts.severities->get("unknownRuleName"); ok) sev = v;
                if (!severity_off(sev)) {
                    Ast::SourceFile* csf = nullptr;
                    Str text{};
                    if (cmd && cmd->config_file && cmd->config_file->source_file) {
                        csf = cmd->config_file->source_file;
                        text = csf->text();
                    } else if (config.n && prog) {
                        auto [content, ok] = prog->host()->fs()->read_file(TsPath::RootedFilePath(config));
                        if (ok) text = content;
                    }
                    int ds_at = text.n ? Strings::index(text, "diagnosticSeverity") : -1;
                    for (auto name : unknown) {
                        int pos = text.n && ds_at >= 0 ? find_json_key(text, ds_at, name) : -1;
                        int st = pos >= 0 ? pos : 0;
                        int en = pos >= 0 ? pos + int(name.n) + 2 : 0;
                        Str msg = Str("Unknown Effect diagnostic rule `") + name +
                                  "` in `diagnosticSeverity`. effect(unknownRuleName)";
                        auto m = create(Diagnostics::Message{377134, category_of(sev), arena_copy(msg)});
                        out.push(csf ? Ast::new_diagnostic(csf, Core::TextRange{Core::TextPos{st}, Core::TextPos{en}}, m,
                                                           nullptr)
                                     : Ast::new_compiler_diagnostic(m, nullptr));
                        if ((sev == SeverityError && !opts.ignore_errors_exit) ||
                            (sev == SeverityWarning && !opts.ignore_warnings_exit) ||
                            ((sev == SeveritySuggestion || sev == SeverityMessage) && !opts.ignore_suggestions_exit))
                            blocking = true;
                    }
                }
            }
        }
    }
    // Reset for the next top-level invocation (watch mode).
    g_initialized = false;
    g_diags = {};
    g_blocking = false;
    g_done = {};
    return out;
}
} // namespace EffectNative
