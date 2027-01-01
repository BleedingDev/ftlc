#!/bin/sh
# Compare a built FTL TS executable against @effect/tsgo's patched tsrs.
# Arguments: absolute paths to both binaries and to an installed effect@4.2.2.
set -eu
ftl=$1
ref=$2
work=$(cd "$(mktemp -d)" && pwd -P)
trap 'rm -rf "$work"' EXIT
cd "$work"
mkdir node_modules
ln -s "$3" node_modules/effect
cat > base.json <<'JSON'
{"compilerOptions":{"module":"preserve","strict":true,"skipLibCheck":true,"types":[],
"outDir":"dist","plugins":[{"name":"@effect/language-service","diagnostics":true,
"includeSuggestionsInTsc":true,"ignoreEffectSuggestionsInTscExitCode":true,
"diagnosticSeverity":{"floatingEffect":"error","promiseInEffectSuccess":"error"}}]}}
JSON
echo '{"extends":"./base.json","files":["test.ts"]}' > tsconfig.json
write() {
    printf '%s\n' 'import { Effect } from "effect";' "$@" > test.ts
}
compare() {
    ref_status=0; ftl_status=0
    "$ref" --pretty false "$@" > want || ref_status=$?
    if test -f dist/test.js; then mv dist/test.js expected.js; fi
    "$ftl" --pretty false "$@" > got || ftl_status=$?
    diff -u want got
    test "$ref_status" = "$ftl_status"
    if test -f expected.js; then
        test -s dist/test.js
        cmp expected.js dist/test.js
        rm expected.js dist/test.js
    else
        test ! -f dist/test.js
    fi
}
write 'export const ok = Effect.succeed(42);'
compare --noEmit -p .
test ! -s got
write '/* 🌱 */ Effect.succeed(42);' 'export const bad: number = "oops";' 'export const p = Effect.succeed(Promise.resolve(42));'
compare --noEmit -p "$PWD/tsconfig.json"
test "$ftl_status" = 2
grep -q 'error TS377001:' got
grep -q 'error TS377108:' got
grep -q 'error TS2322:' got
write '// @effect-diagnostics-next-line floatingEffect:off' 'Effect.succeed(42);'
compare --noEmit
test ! -s got
# TypeScript directives do not hide Effect findings. An expectation is
# still consumed; a genuinely unused one on a different line must survive.
write '// @ts-expect-error' 'Effect.succeed(42);' '// @ts-expect-error' 'export const ok = 1;'
compare --noEmit --incremental
grep -q '^test.ts(3,1): error TS377001:' got
grep -q '^test.ts(4,1): error TS2578:' got
# Only the inherited rule changes. Both expectations become unused, then
# restoring the policy must consume the first one again.
mv base.json saved.json
sed 's/"floatingEffect":"error"/"floatingEffect":"off"/' saved.json > base.json
compare --noEmit --incremental
grep -q '^test.ts(2,1): error TS2578:' got
mv saved.json base.json
compare --noEmit --incremental
grep -q '^test.ts(3,1): error TS377001:' got
write '// @ts-ignore' 'Effect.succeed(42);'
compare --noEmit
grep -q 'error TS377001:' got
write 'Effect.succeed(42);'
# --build forks a project worker on macOS. Initializing frameworks only in
# that worker crashes before any Effect finding is returned.
compare_build() {
    ref_status=0; ftl_status=0
    "$ref" --build . --pretty false --noEmit --builders 1 > want || ref_status=$?
    "$ftl" --build . --pretty false --noEmit --builders 1 > got || ftl_status=$?
    diff -u want got
    test "$ref_status" = "$ftl_status"
    grep -q 'error TS377001:' got
}
compare_build
compare_build
compare --noEmit --incremental
compare --noEmit --incremental
grep -q 'error TS377001:' got
# An inherited policy edit must invalidate a green or red cached result even
# when no source file or public type signature changed.
mv base.json saved.json
sed 's/"floatingEffect":"error"/"floatingEffect":"suggestion"/' saved.json > base.json
compare --noEmit --incremental
test "$ftl_status" = 0
grep -q 'suggestion TS377001:' got
mv saved.json base.json
compare --noEmit --incremental
test "$ftl_status" = 2
grep -q 'error TS377001:' got
write 'export const ok = Effect.succeed(42);'
compare --noEmit --incremental
test ! -s got
write 'Effect.succeed(42);'
compare --noEmitOnError
test ! -e dist/test.js
sed 's/"floatingEffect":"error"/"floatingEffect":"suggestion"/' base.json > next.json
mv next.json base.json
compare --noEmitOnError
test "$ftl_status" = 0
grep -q 'suggestion TS377001:' got
compare --noEmit --noCheck
test ! -s got
sed 's/"floatingEffect":"suggestion"/"unknownRuleName":"error","nonexistentRule":"error"/' base.json > invalid.json
compare --noEmit -p invalid.json
grep -q '^invalid.json.*error TS377134:' got
compare --noEmit --noCheck -p invalid.json
grep -q '^invalid.json.*error TS377134:' got
sed 's/"diagnostics":true/"diagnostics":false/' base.json > next.json
mv next.json base.json
compare --noEmit
test ! -s got
# Multi-project --build with project references: an ordinary TS error must
# fail the build, while nonblocking Effect suggestions alone must not. Run
# with --checkers 2 so findings are produced by concurrent typed-file checks.
mkdir -p refs/lib/src refs/app/src
cat > refs/lib/tsconfig.json <<'JSON'
{
  "compilerOptions": {
    "composite": true, "declaration": true, "emitDeclarationOnly": true, "incremental": true,
    "module": "preserve", "strict": true, "skipLibCheck": true, "types": [],
    "outDir": "../../refbuild/declarations/lib",
    "tsBuildInfoFile": "../../refbuild/lib.tsbuildinfo",
    "plugins": [{"name": "@effect/language-service", "diagnostics": true,
      "includeSuggestionsInTsc": true, "ignoreEffectSuggestionsInTscExitCode": true,
      "diagnosticSeverity": {"floatingEffect": "suggestion"}}]
  },
  "include": ["src"]
}
JSON
cat > refs/app/tsconfig.json <<'JSON'
{
  "compilerOptions": {
    "composite": true, "declaration": true, "emitDeclarationOnly": true, "incremental": true,
    "module": "preserve", "strict": true, "skipLibCheck": true, "types": [],
    "outDir": "../../refbuild/declarations/app",
    "tsBuildInfoFile": "../../refbuild/app.tsbuildinfo",
    "plugins": [{"name": "@effect/language-service", "diagnostics": true,
      "includeSuggestionsInTsc": true, "ignoreEffectSuggestionsInTscExitCode": true,
      "diagnosticSeverity": {"floatingEffect": "suggestion"}}]
  },
  "include": ["src"],
  "references": [{"path": "../lib"}]
}
JSON
echo '{"files":[],"references":[{"path":"lib"},{"path":"app"}]}' > refs/tsconfig.json
cat > refs/lib/src/index.ts <<'TS'
import { Effect } from "effect";
Effect.succeed(42);
export const answer = 42;
TS
cat > refs/app/src/index.ts <<'TS'
import { answer } from "../../lib/src/index.js";
export const doubled = answer * 2;
TS
compare_refs() {
    rm -rf refbuild
    rm -f refs/lib/*.ftl.tsbuildinfo refs/app/*.ftl.tsbuildinfo refs/*.ftl.tsbuildinfo
    ref_status=0; ftl_status=0
    "$ref" --build refs/tsconfig.json --incremental --builders 1 --checkers 2 --pretty false > want || ref_status=$?
    rm -rf refbuild
    rm -f refs/lib/*.ftl.tsbuildinfo refs/app/*.ftl.tsbuildinfo refs/*.ftl.tsbuildinfo
    "$ftl" --build refs/tsconfig.json --incremental --builders 1 --checkers 2 --pretty false > got || ftl_status=$?
    diff -u want got
    test "$ref_status" = "$ftl_status"
}
compare_refs
test "$ftl_status" = 0
grep -q 'suggestion TS377001:' got
test -s refbuild/declarations/lib/src/index.d.ts
test -s refbuild/declarations/app/src/index.d.ts
# An unchanged repeat uses the build cache and keeps the same result.
compare_refs
test "$ftl_status" = 0
grep -q 'suggestion TS377001:' got
cat > refs/app/src/index.ts <<'TS'
import { answer } from "../../lib/src/index.js";
export const doubled: number = answer + "nope";
TS
compare_refs
test "$ftl_status" != 0
grep -q 'suggestion TS377001:' got
grep -q 'error TS2322:' got
# Piping-flow analysis and deterministic keys (native ported rules).
cat > rule.json <<'JSON'
{"compilerOptions":{"module":"preserve","strict":true,"skipLibCheck":true,"types":[],
"plugins":[{"name":"@effect/language-service","diagnostics":true,
"diagnosticSeverity":{"deterministicKeys":"warning","missedPipeableOpportunity":"warning"}}]},
"files":["rules.ts"]}
JSON
cat > rules.ts <<'TS'
// @effect-diagnostics deterministicKeys:warning
// @effect-diagnostics missedPipeableOpportunity:warning
import { Context, Effect, Schema } from "effect";
import { identity } from "effect/Function";
export class Cache extends Context.Service<Cache, { readonly size: number }>()("Cache") {}
export class Item extends Schema.TaggedClass<Item>()("Item", { id: Schema.String }) {}
declare const eff: Effect.Effect<number>;
declare const step: (e: Effect.Effect<number>) => Effect.Effect<number>;
declare const id: (x: number) => number;
export const piped = step(step(eff));
export const wrapped = identity(identity(1));
TS
compare --noEmit -p rule.json
grep -q 'warning TS377049:' got
grep -q 'warning TS377050:' got
grep -q '\`eff.pipe(...)\`' got
# Per-file plugin options: identifier key pattern and pipeableMinArgCount.
cat > keyopts.json <<'JSON'
{"compilerOptions":{"module":"preserve","strict":true,"skipLibCheck":true,"types":[],
"plugins":[{"name":"@effect/language-service","diagnostics":true,
"keyPatterns":[{"target":"service","pattern":"identifier"}],"pipeableMinArgCount":1,
"diagnosticSeverity":{"deterministicKeys":"warning","missedPipeableOpportunity":"warning"}}]},
"files":["options.ts"]}
JSON
cat > options.ts <<'TS'
// @effect-diagnostics deterministicKeys:warning
// @effect-diagnostics missedPipeableOpportunity:warning
import { Context, Effect } from "effect";
export class Keyed extends Context.Service<Keyed, {}>()("WrongKey") {}
declare const e: Effect.Effect<number>;
declare const once: (e: Effect.Effect<number>) => Effect.Effect<string>;
export const single = once(e);
TS
compare --noEmit -p keyopts.json
grep -q 'warning TS377049:' got
grep -q 'warning TS377050:' got
grep -q '\`Keyed\`' got
# Style and catch-handler rules over shared Effect, Stream and pipe helpers.
cat > rules2.json <<'JSON'
{"compilerOptions":{"module":"preserve","strict":true,"skipLibCheck":true,"types":[],
"plugins":[{"name":"@effect/language-service","diagnostics":true,
"diagnosticSeverity":{"effectDoNotation":"warning","globalErrorInEffectCatch":"warning","globalErrorInEffectFailure":"warning","multipleCatchTag":"warning","timeoutCatchTagToTimeoutOrElse":"warning"}}]},
"files":["rules2.ts"]}
JSON
cat > rules2.ts <<'TS'
// @effect-diagnostics effectDoNotation:warning
// @effect-diagnostics globalErrorInEffectCatch:warning
// @effect-diagnostics globalErrorInEffectFailure:warning
// @effect-diagnostics timeoutCatchTagToTimeoutOrElse:warning
import { Data, Effect, Stream, pipe } from "effect";
class MyError extends Data.TaggedError("MyError")<{ cause: unknown }> {}
export const ok = Effect.tryPromise({ try: () => fetch("x"), catch: (e) => new MyError({ cause: e }) });
export const bad = Effect.tryPromise({ try: () => fetch("x"), catch: () => new Error("x") });
const alias = Effect;
export const doNotation = alias.Do;
declare const task: Effect.Effect<string>;
export const timeout = task.pipe(Effect.timeout(1), Effect.catchTag("TimeoutError", () => Effect.succeedNone));
declare const stream: Stream.Stream<string, MyError>;
export const catchChain = pipe(stream, Stream.catchTag("MyError", () => Stream.succeed("x")), Stream.catchTag("Other", () => Stream.succeed("y")));
TS
compare --noEmit -p rules2.json
grep -q 'TS377022:' got
grep -q 'TS377023:' got
grep -q 'TS377085:' got
grep -q 'TS377092:' got
grep -q 'TS377127:' got
# Numeric rewrites, tagged-dispatch predicates and runtime calls in Effects.
cat > rules3.json <<'JSON'
{"compilerOptions":{"module":"preserve","strict":true,"skipLibCheck":true,"types":[],
"plugins":[{"name":"@effect/language-service","diagnostics":true,
"diagnosticSeverity":{"preferEffectNumber":"warning","catchAllTagDispatchToCatchTag":"warning","catchIfTagToCatchTag":"warning","catchTagToCatchReason":"warning","runEffectInsideEffect":"warning"}}]},
"files":["rules3.ts"]}
JSON
cat > rules3.ts <<'TS'
// @effect-diagnostics preferEffectNumber:warning
// @effect-diagnostics catchAllTagDispatchToCatchTag:warning
// @effect-diagnostics catchIfTagToCatchTag:warning
// @effect-diagnostics catchTagToCatchReason:warning
// @effect-diagnostics runEffectInsideEffect:warning
import { Effect, Predicate } from "effect";
declare const value: number;
declare const values: Array<number>;
export const clamp = Math.min(10, Math.max(0, value));
export const rounded = Math.round(value * 100) / 100;
export const summed = values.reduce((a, b) => a + b, 0);
export const stepped = values.map((n) => n + 1);
export const between = value >= 0 && value <= 10;
export const divided = value === 0 ? 0 : 10 / value;
export const parsed = Number.isNaN(Number("1"));
class AError { readonly _tag = "AError"; }
class BError { readonly _tag = "BError"; }
declare const program: Effect.Effect<number, AError | BError>;
export const catchAll = program.pipe(
  Effect.catch((e) => Predicate.isTagged(e, "AError") ? Effect.succeed(1) : Effect.fail(e))
);
export const catchIf = program.pipe(
  Effect.catchIf((e) => Predicate.isTagged(e, "AError"), () => Effect.succeed(1))
);
class ReasonA { readonly _tag = "ReasonA"; }
class ReasonB { readonly _tag = "ReasonB"; }
class OuterError { readonly _tag = "OuterError"; constructor(readonly reason: ReasonA | ReasonB) {} }
declare const described: Effect.Effect<number, OuterError>;
export const reason = described.pipe(
  Effect.catchTag("OuterError", (e) =>
    e.reason._tag === "ReasonA" ? Effect.succeed(1) : Effect.fail(e)
  )
);
export const runtime = Effect.gen(function*() {
  yield* Effect.succeed(1).pipe(Effect.runSync);
});
TS
compare --noEmit -p rules3.json
grep -q 'TS377230:' got
grep -q 'TS377122:' got
grep -q 'TS377131:' got
grep -q 'TS377110:' got
grep -q 'TS377024:' got
# React hook names end a pipeable run only when the program references React.
mkdir -p node_modules/react
echo '{"name":"react","version":"19.0.0","types":"index.d.ts"}' > node_modules/react/package.json
echo 'export declare function useThing<T>(v: T): T;' > node_modules/react/index.d.ts
cat > hooks.ts <<'TS'
// @effect-diagnostics deterministicKeys:off
// @effect-diagnostics missedPipeableOpportunity:warning
import { Effect } from "effect";
import * as React from "react";
declare function useThing<A>(e: Effect.Effect<A>): A;
declare function useful<A>(e: Effect.Effect<A>): A;
export const hook = useThing(Effect.asVoid(Effect.succeed(1)));
export const ok = useful(Effect.asVoid(Effect.succeed(1)));
TS
cat > hooks.json <<'JSON'
{"compilerOptions":{"module":"preserve","strict":true,"skipLibCheck":true,"types":[],
"plugins":[{"name":"@effect/language-service","diagnostics":true,
"diagnosticSeverity":{"missedPipeableOpportunity":"warning"}}]},
"files":["hooks.ts"]}
JSON
compare --noEmit -p hooks.json
test "$(grep -c 'TS377050:' got)" = 1
grep -q '\`Effect.succeed(1).pipe(...)\`' got
rm -rf node_modules/react
# API stability surfaces use the checker's inferred, shallow and resolved
# types. Hidden overload bodies, nested named members and defaulted
# conditionals must not produce false positives.
cat > stability-dep.ts <<'TS'
/** @stability experimental */
export interface E { value: string }
export interface Leaky { value: E }
/** @stability experimental */
export interface X { value: E }
export declare const e: E;
export const inferredObject = { value: e };
export function inferredReturn() { return { value: e }; }
export const objectAccessor = { get value() { return e; } };
export class Accessor { get value() { return e; } }
export const classExpression = class { value: E = e; };
export declare function genericFunction<T>(x: E): T;
export type GenericFunctionType = typeof genericFunction;
TS
cat > stability.ts <<'TS'
import { E } from "./stability-dep.js";
export { Leaky, inferredObject, inferredReturn, objectAccessor, Accessor, classExpression, GenericFunctionType } from "./stability-dep.js";
/** @stability stable */
export { Leaky as StableCeiling } from "./stability-dep.js";
export * from "./stability-dep.js";
export * as api from "./stability-dep.js";
export function overloaded(x: string): string;
export function overloaded(x: string | E): string { return ""; }
export function hiddenImpl(x: string): string;
export function hiddenImpl(x: string | E): string { return ""; }
interface Hidden<T> { value: E }
export interface ShallowNamed { hidden: Hidden<string> }
interface DefaultHolder<T = string> { value: T extends string ? number : E }
export declare const defaultInterface: DefaultHolder;
type DefaultAlias<T = string> = T extends string ? number : E;
export declare const defaultAlias: DefaultAlias;
interface StructuralHolder<T> { value: T extends { value: string } ? number : E }
export declare const structural: StructuralHolder<{ value: string }>;
type CycleB = { a: CycleA; payload: E };
type CycleA = { b: CycleB };
export type CycleRoot = { b: CycleB };
TS
cat > stability.json <<'JSON'
{"compilerOptions":{"module":"preserve","strict":true,"skipLibCheck":true,"types":[],
"plugins":[{"name":"@effect/language-service","diagnostics":true,
"diagnosticSeverity":{"apiStabilityLeak":"warning"}}]},
"files":["stability.ts","stability-dep.ts"]}
JSON
compare --noEmit -p stability.json
grep -q 'stability.ts.*`inferredObject` exposes `E`, an experimental API' got
grep -q 'stability.ts.*`inferredReturn` exposes `E`, an experimental API' got
grep -q 'stability.ts.*`objectAccessor` exposes `E`, an experimental API' got
grep -q 'stability.ts.*`Accessor` exposes `E`, an experimental API' got
grep -q 'stability.ts.*`classExpression` exposes `E`, an experimental API' got
grep -q 'stability.ts.*`GenericFunctionType` exposes `E`, an experimental API' got
grep -q 'stability.ts.*`StableCeiling` exposes `E`, an experimental API' got
grep -q 'stability.ts.*`CycleRoot` exposes `E`, an experimental API' got
if grep -q '\`ShallowNamed\` exposes' got; then exit 1; fi
if grep -q '\`defaultInterface\` exposes' got; then exit 1; fi
if grep -q '\`defaultAlias\` exposes' got; then exit 1; fi
if grep -q '\`structural\` exposes' got; then exit 1; fi
if grep -q '\`hiddenImpl\` exposes' got; then exit 1; fi
# Relation-error capture is gated by the plugin and by diagnostics: true.
cat > relation.json <<'JSON'
{"compilerOptions":{"module":"preserve","strict":true,"skipLibCheck":true,"types":[],
"plugins":[{"name":"@effect/language-service","diagnostics":true,
"diagnosticSeverity":{"missingEffectError":"error"}}]},
"files":["relation.ts"]}
JSON
cat > relation.ts <<'TS'
import { Effect } from "effect";
class A { readonly _tag = "A"; }
class B { readonly _tag = "B"; }
declare const source: Effect.Effect<number, A>;
export const target: Effect.Effect<number, B> = source;
TS
compare --noEmit -p relation.json
grep -q 'error TS377003:' got
grep -q 'error TS2322:' got
test "$ftl_status" = 2
# The same relation error with the plugin disabled emits no Effect finding.
sed 's/"diagnostics":true/"diagnostics":false/' relation.json > relation-off.json
compare --noEmit -p relation-off.json
if grep -q 'TS377' got; then exit 1; fi
grep -q 'error TS2322:' got
# A normal non-Effect project needs no plugin and gets ordinary TS diagnostics.
cat > plain.json <<'JSON'
{"compilerOptions":{"module":"preserve","strict":true,"skipLibCheck":true,"types":[]},
"files":["relation.ts"]}
JSON
compare --noEmit -p plain.json
if grep -q 'TS377' got; then exit 1; fi
grep -q 'error TS2322:' got
# The native engine is inside the static binary: a copy with no adjacent
# files handles both non-Effect and Effect projects.
cp "$ftl" ./alone
./alone --version | grep -q 'native C++'
alone_status=0
./alone --noEmit -p plain.json > alone.out || alone_status=$?
test "$alone_status" = 2
grep -q 'error TS2322:' alone.out
if grep -q 'TS377' alone.out; then exit 1; fi
cat > alone-effect.json <<'JSON'
{"compilerOptions":{"module":"preserve","strict":true,"skipLibCheck":true,"types":[],
"plugins":[{"name":"@effect/language-service","diagnostics":true,
"diagnosticSeverity":{"floatingEffect":"error"}}]},
"files":["test.ts"]}
JSON
write 'Effect.succeed(42);'
alone_status=0
./alone --noEmit -p alone-effect.json > alone.out || alone_status=$?
test "$alone_status" = 2
grep -q 'error TS377001:' alone.out
