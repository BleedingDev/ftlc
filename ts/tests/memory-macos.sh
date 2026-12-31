#!/bin/sh
# Compare the compiler's KiB reading with Darwin's peak RSS in bytes.
set -eu
[ "$(uname)" = Darwin ] || exit 0
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
echo 'const x: number = 1;' > "$work/input.ts"
/usr/bin/time -l "$1" --ignoreConfig --skipLibCheck --noEmit --extendedDiagnostics "$work/input.ts" > "$work/out" 2> "$work/time"
# Allow headroom for allocations between the diagnostic and process exit.
awk '/^Memory:/ { kib = $2 + 0 } /maximum resident set size/ { bytes = $1 }
     END { print kib " KiB reported; " bytes " bytes peak";
           exit !(bytes > 0 && kib * 1024 >= bytes / 2 && kib * 1024 <= bytes * 1.05) }' "$work/out" "$work/time"
