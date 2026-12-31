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
struct Options {
    bool present{};
    bool diagnostics{true};
    bool include_suggestions{true};
    bool ignore_suggestions_exit{true};
    bool ignore_warnings_exit{false};
    bool ignore_errors_exit{false};
    Collections::OrderedMap<Str, Severity>* severities{};
};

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
                while (e < ln.n && is_geometry_char(ln[e])) ++e;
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
                    o.severities = create<Collections::OrderedMap<Str, Severity>>();
                    for (auto [k, v] : each(m)) {
                        if (v.is<Str>()) o.severities->set(k, parse_severity(as<Str>(v)));
                    }
                } else {
                    // diagnosticSeverity: null explicitly disables the plugin.
                    o.present = false;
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
static Ast::Symbol* resolved_symbol(Checker::Checker* c, Ast::Node* node) {
    if (!node) return nullptr;
    auto sym = c->get_symbol_at_location(node);
    if (!sym) return nullptr;
    auto target = c->resolve_alias(sym);
    return target ? target : sym;
}
static bool symbol_in_effect_package(Checker::Checker* c, Ast::Symbol* sym) {
    if (!sym) return false;
    sym = c->resolve_alias(sym);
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
        if (!Ast::is_expression(node) || Ast::is_declaration_name(node)) continue;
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

using RuleFn = void (*)(RuleContext&);
static RuleFn rule_function(Str name) {
    if (name == "floatingEffect") return rule_floatingEffect;
    if (name == "promiseInEffectSuccess") return rule_promiseInEffectSuccess;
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
static void validate_config(Compiler::Program* prog, TsOptions::ParsedCommandLine* cmd, Str config, Options& opts,
                            Slice<Ast::Diagnostic*>& out, bool& blocking) {
    if (!opts.severities) return;
    Slice<Str> unknown{};
    for (auto [k, v] : opts.severities->mp) {
        if (is_known_rule(k) || k == "unusedDirective" || k == "unknownRuleName" || k == "deprecatedRuleName") continue;
        unknown.push(k);
    }
    if (!len(unknown)) return;
    Slices::sort_func(unknown, [](Str a, Str b) { return Cmp::compare(a, b) < 0; });
    Severity sev = SeverityWarning;
    if (auto [v, ok] = opts.severities->get("unknownRuleName"); ok) sev = v;
    if (severity_off(sev)) return;
    Ast::SourceFile* sf = nullptr;
    Str text{};
    if (cmd && cmd->config_file && cmd->config_file->source_file) {
        sf = cmd->config_file->source_file;
        text = sf->text();
    } else if (config.n) {
        auto [content, ok] = prog->host()->fs()->read_file(TsPath::RootedFilePath(config));
        if (ok) text = content;
    }
    int ds_at = text.n ? Strings::index(text, "diagnosticSeverity") : -1;
    for (auto name : unknown) {
        int pos = text.n && ds_at >= 0 ? find_json_key(text, ds_at, name) : -1;
        int start = pos >= 0 ? pos : 0;
        int end = pos >= 0 ? pos + int(name.n) + 2 : 0;
        Str msg = Str("Unknown Effect diagnostic rule `") + name +
                  "` in `diagnosticSeverity`. effect(unknownRuleName)";
        auto m = create(Diagnostics::Message{377134, category_of(sev), arena_copy(msg)});
        out.push(sf ? Ast::new_diagnostic(sf, Core::TextRange{Core::TextPos{start}, Core::TextPos{end}}, m, nullptr)
                    : Ast::new_compiler_diagnostic(m, nullptr));
        if ((sev == SeverityError && !opts.ignore_errors_exit) ||
            (sev == SeverityWarning && !opts.ignore_warnings_exit) ||
            ((sev == SeveritySuggestion || sev == SeverityMessage) && !opts.ignore_suggestions_exit))
            blocking = true;
    }
}

static Slice<Ast::Diagnostic*> run(Compiler::Program* prog, TsOptions::ParsedCommandLine* cmd, Str config,
                                   bool& blocking) {
    blocking = false;
    Options opts = ParseOptions(cmd);
    if (!opts.present || !opts.diagnostics) return nullptr;
    if (!cmd || !prog) return nullptr;
    auto* co = prog->options();
    if (co->no_check == Core::TSTrue || co->list_files_only == Core::TSTrue) return nullptr;
    prog->bind_source_files();
    // Make sure the owning checkers exist. They are reused by the ordinary TS pass.
    prog->checker_pool->create_checkers();
    Severity min_visible = SeverityMessage;
    if (opts.include_suggestions == false) min_visible = SeverityWarning;

    Slice<Ast::Diagnostic*> out{};
    validate_config(prog, cmd, config, opts, out, blocking);
    Slice<Ast::SourceFile*> files = prog->get_source_files();
    for (auto sf : files) {
        if (!sf || sf->is_declaration_file || prog->is_source_file_from_external_library(sf)) continue;
        if (prog->skip_type_checking(sf)) continue;
        Slice<Directive*> dirs = collect_directives(sf->text());
        DirectiveSet ds;
        build_directive_set(ds, dirs);
        bool skip_all = false;
        for (auto rs : ds.file_level)
            if (rs.rule == "*") skip_all = true;
        if (skip_all) continue;
        auto* c = prog->checker_pool->file_associations[sf];
        if (!c) continue;
        for (auto& rd : known_rules) {
            Str name = Str(rd.name, int(strlen(rd.name)));
            auto fn = rule_function(name);
            if (!fn) continue;
            Severity configured = rd.default_severity;
            if (opts.severities) {
                if (auto [v, ok] = opts.severities->get(name); ok) configured = v;
            }
            if (severity_off(configured) && !ds_has_enabling(ds, name)) continue;
            if (!severity_visible(configured, min_visible) && !ds_has_any(ds, name)) continue;
            if (ds_is_skip_file(ds, name)) continue;
            Slice<Hit> hits{};
            HashMap<Ast::Node*, bool> matched = make_map<Ast::Node*, bool>();
            RuleContext ctx{c, sf, &hits, &matched};
            fn(ctx);
            for (auto& h : hits) {
                int line = Scanner::get_ecma_line_of_position(sf, h.start);
                Severity eff = ds_effective(ds, name, line, configured, true);
                if (severity_off(eff)) continue;
                if (!severity_visible(eff, min_visible)) continue;
                auto msg = create(Diagnostics::Message{h.code ? h.code : rd.code, category_of(eff), arena_copy(h.message)});
                out.push(Ast::new_diagnostic(sf, Core::TextRange{Core::TextPos{h.start}, Core::TextPos{h.end}}, msg,
                                             nullptr));
                if (eff == SeverityError && !opts.ignore_errors_exit) blocking = true;
                else if (eff == SeverityWarning && !opts.ignore_warnings_exit) blocking = true;
                else if ((eff == SeveritySuggestion || eff == SeverityMessage) && !opts.ignore_suggestions_exit)
                    blocking = true;
            }
        }
        // unused next-line directives
        Severity unused_def = SeverityWarning;
        if (opts.severities) {
            if (auto [v, ok] = opts.severities->get("unusedDirective"); ok) unused_def = v;
        }
        if (!severity_off(unused_def)) {
            for (auto d : dirs) {
                if (!d->next_line) continue;
                if (ds.used.has(d->line) && ds.used[d->line]) continue;
                auto msg = create(Diagnostics::Message{377000, category_of(unused_def),
                                                       Str("@effect-diagnostics directive has no effect.")});
                out.push(Ast::new_diagnostic(sf, Core::TextRange{Core::TextPos{d->pos}, Core::TextPos{d->end}}, msg,
                                             nullptr));
            }
        }
    }
    return out;
}

} // namespace EffectNative
