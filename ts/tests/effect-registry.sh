#!/bin/sh
# Run from ts. Arguments: reference, FTL binary, node_modules installed from
# effect/upstream/testdata/tests/effect-v4/package.json. Use absolute paths.
set -eu
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cp effect/upstream/testdata/tests/effect-v4/*_preview.ts "$work/"
cd "$work"
ln -s "$3" node_modules
cat > tsconfig.json <<'JSON'
{
  "compilerOptions": {
    "target":"ESNext", "module":"preserve", "moduleDetection":"force", "strict":true,
    "skipLibCheck":true, "noEmit":true, "types":["node"],
    "plugins":[{"name":"@effect/language-service", "diagnostics":true,
      "includeSuggestionsInTsc":true, "ignoreEffectSuggestionsInTscExitCode":true}]
  },
  "include":["*_preview.ts"]
}
JSON
ref=0; ftl=0
"$1" --pretty false --noEmit --checkers 2 -p tsconfig.json > want 2>&1 || ref=$?
"$2" --pretty false --noEmit --checkers 2 -p tsconfig.json > got 2>&1 || ftl=$?
grep -q ' TS377001:' want
grep -q ' TS377108:' want
diff -u want got
test "$ftl" = "$ref"
