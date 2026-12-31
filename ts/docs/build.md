# Build from source

With an installed `ftlc` on x86-64 Linux, from the `ts` directory:

```
mkdir -p build
ftlc -w -O3 -Isrc src/cli/main.cpp -o build/bare
ftlc -O3 src/tools/layout.cpp -o build/layout
build/layout apply build/bare src/tools/order.bin build/moved
build/moved --embed-libs build/ftl-ts
```

The first `ftlc` makes a complete program. The second makes a small tool that moves the code that runs often together, which saves about 10% of the time. The last line stores TypeScript's lib files in the program, already parsed, so that each run starts sooner. With `-march=x86-64` in the first one, you get the portable build. On ARM64 there is no tool to run: `build/bare --embed-libs build/ftl-ts` follows directly, and on macOS `build/bare` is the program.

The binaries are built this way in each release of FTLC, by the FTLC of that release, and listed in its `checksums.txt`.

## Optional Effect diagnostics (macOS, tested on Apple silicon)

From `ts`, with FTLC 0.5.9, Git and Rust 1.100.1:

```sh
sh effect/build.sh
bin="$PWD/effect/target/release/ftl-ts"
"$bin" --version
"$bin" --noEmit --pretty false -p /path/to/tsconfig.json
```

Keep `libftl_effect.dylib` next to the executable in a trusted directory. The script fetches
Effect's `@effect/tsgo@0.80.0` and tsrs `v7.1.0`, verifies both commits, applies Effect's
patches and builds the library with locked dependencies. The regular build does not use Rust.

This is a two-checker build. For a project with `@effect/language-service`, the library
reads the project with Effect's own config parser and builds the tsrs graph required by
its rules. Only Effect diagnostics and their blocking status cross the boundary. FTL TS
checks TypeScript and writes all outputs. The two checkers target different TypeScript
versions, so they can resolve different programs. An unmappable finding or a missing
library fails the check. This does not implement a general plugin host or change `--showConfig`.

To compare diagnostic text, exit codes, suppression, incremental builds and emit decisions,
use the **patched tsrs executable** from `@effect/tsgo@0.80.0` and `effect@4.2.2`:

```sh
sh tests/effect.sh "$bin" /absolute/path/to/tsrs /absolute/path/to/node_modules/effect
```
