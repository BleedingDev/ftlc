#!/bin/sh
# From any directory: FTLC=/absolute/path/to/ftlc sh ts/effect/build.sh
set -eu
export LC_ALL=C
cd "$(dirname "$0")"
test "$(uname)" = Darwin || { echo 'FTL_EFFECT requires macOS' >&2; exit 1; }
mode=${1:-hybrid}
case "$mode" in
    hybrid) set --; define=-DFTL_EFFECT_HYBRID ;;
    direct) set -- --no-default-features --features direct; define=-DFTL_EFFECT_DIRECT ;;
    *) echo "usage: $0 [hybrid|direct]" >&2; exit 1 ;;
esac
effect=937ce62447a2fa16402a011cfb4a9437e6932667
tsrs=a65767fabed748f84e7293abfa4c853a02f560be
if [ ! -e upstream ]; then
    tmp=$(mktemp -d ./sources.XXXXXXXX)
    trap 'rm -rf "$tmp"' EXIT
    git clone --depth=1 --branch '@effect/tsgo@0.80.0' https://github.com/Effect-TS/tsgo.git "$tmp"
    git clone --depth=1 --branch v7.1.0 https://github.com/oxc-project/tsrs.git "$tmp/tsrs"
    test "$(git -C "$tmp" rev-parse HEAD)" = "$effect"
    test "$(git -C "$tmp/tsrs" rev-parse HEAD)" = "$tsrs"
    for patch in "$PWD/$tmp"/_patches/tsrs/*.patch; do
        git -C "$tmp/tsrs" apply "$patch"
    done
    mv "$tmp" upstream
    trap - EXIT
fi
test "$(git -C upstream rev-parse HEAD)" = "$effect"
test "$(git -C upstream/tsrs rev-parse HEAD)" = "$tsrs"
cargo build --locked --release --jobs 2 --target-dir target "$@"
cd ..
out=effect/target/release/$mode
mkdir -p "$out"
cp effect/target/release/libftl_effect.dylib "$out/"
"${FTLC:-ftlc}" -w -O3 -DFTL_EFFECT "$define" -Isrc src/cli/main.cpp -o "$out/ftl-ts"
