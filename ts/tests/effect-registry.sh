#!/bin/sh
# Run all pinned Effect v4 preview fixtures as one project.
# Arguments: reference, FTL binary, node_modules for effect@4.2.2, fixture dir.
set -eu
test $# = 4 || { echo "usage: $0 REFERENCE FTL NODE_MODULES FIXTURES" >&2; exit 1; }
work=$(cd "$(mktemp -d)" && pwd -P)
trap 'rm -rf "$work"' EXIT
cp "$4"/*_preview.ts "$work/"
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
