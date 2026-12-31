#!/bin/sh
# Compare a built FTL_EFFECT executable against @effect/tsgo's patched tsrs.
# Arguments: absolute paths to both binaries and to an installed effect@4.2.2.
set -eu
ftl=$1
ref=$2
work=$(mktemp -d)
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
# No plugin: no provider is needed.
cp "$ftl" ./alone
echo '{"extends":"./base.json","compilerOptions":{"plugins":[]},"files":["test.ts"]}' > plain.json
./alone --noEmit -p plain.json
if "$ftl" --version | grep -q 'native C++'; then
    # The native build carries the rules itself and runs from a copy with no
    # other file beside it.
    ./alone --noEmit -p tsconfig.json
else
    # Missing the provider with the plugin configured must fail.
    if ./alone --noEmit -p tsconfig.json 2> error; then exit 1; fi
    grep -q 'Effect analysis failed' error
fi
