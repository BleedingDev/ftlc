#!/bin/sh
# Pass an absolute path to ftl-ts. Check path spelling and reject stale PWD.
set -eu
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
mkdir "$work/real"
ln -s real "$work/link"
echo '{"compilerOptions":{"noEmit":true,"skipLibCheck":true,"types":[]},"files":["test.ts"]}' > "$work/real/tsconfig.json"
echo 'const bad: number = "oops";' > "$work/real/test.ts"
cd "$work/link"
status=0
"$1" --pretty false -p "$PWD/tsconfig.json" > out || status=$?
test "$status" = 2
grep -q '^test.ts(1,7): error TS2322:' out
status=0
PWD=/ "$1" --pretty false -p . > out || status=$?
test "$status" = 2
grep -q '^test.ts(1,7): error TS2322:' out
