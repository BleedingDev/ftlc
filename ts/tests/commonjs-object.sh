#!/bin/sh
# Run with: sh ts/tests/commonjs-object.sh /path/to/ftl-ts
set -eu
compiler=${1:-ftl-ts}
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cat > "$work/mod.cjs" <<'JS'
/** @param {string} input */
const parse = input => input ? input : undefined;
const _exports = { label: 'ok' };
module.exports = { label: _exports.label, parse };
JS
cat > "$work/tsconfig.json" <<'JSON'
{
  "compilerOptions": {
    "strict": true, "allowJs": true, "checkJs": true, "types": [],
    "declaration": true, "emitDeclarationOnly": true, "outDir": "dist"
  },
  "files": ["mod.cjs"]
}
JSON
"$compiler" -p "$work"
test -s "$work/dist/mod.d.cts"
cat > "$work/use.cts" <<'TS'
import api = require('./dist/mod.cjs');
const label: string = api.label;
const parsed: string | undefined = api.parse(label);
// @ts-expect-error input must be a string
api.parse(1);
// @ts-expect-error empty input can return undefined
const required: string = api.parse('');
// @ts-expect-error label must not widen to any
const invalid: number = api.label;
TS
"$compiler" --ignoreConfig --module nodenext --strict --noEmit "$work/use.cts"

# A second export must not disappear behind a successful build.
echo 'module.exports.extra = true;' >> "$work/mod.cjs"
rm "$work/dist/mod.d.cts"
status=0
"$compiler" -p "$work" --checkJs false 2> "$work/error" || status=$?
test "$status" = 1
grep -q 'CommonJS' "$work/error"
test ! -e "$work/dist/mod.d.cts"
