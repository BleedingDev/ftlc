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
sh effect/build.sh hybrid
sh effect/build.sh direct
bin="$PWD/effect/target/release/direct/ftl-ts"
"$bin" --version
"$bin" --noEmit --pretty false -p /path/to/tsconfig.json
```

Keep `libftl_effect.dylib` next to the executable in a trusted directory. The script fetches
Effect's `@effect/tsgo@0.80.0` and tsrs `v7.1.0`, verifies both commits, applies Effect's
patches and builds the library with locked dependencies. The regular build does not use Rust.

Both builds use the complete upstream rule registry (160 rules in this pin), subject to
Effect version, config, severity and directives. They differ in when a rule gets types:

- `hybrid` (default): run the patched tsrs semantic pass and its after-check hooks.
- `direct`: dispatch the rules on each eligible file via `ets_rulerunner`, asking tsrs for
  types on demand. No second whole-program semantic or declaration pass. Files stay with
  their assigned checker; `--checkers` also controls the rule provider. This is experimental:
  rules cannot read expression types recorded during an earlier whole-file check.

Each mode writes a binary and library to its own directory. `--version` identifies the
mode. A library from the wrong mode cannot be used. Both modes still require a separate
tsrs graph: `ets_rulerunner` downcasts to a concrete tsrs program. Neither is a standalone
C++ port. FTL TS handles ordinary diagnostics, TypeScript directives, incremental results
and all output. Effect findings count toward `@ts-expect-error` but only Effect directives
can suppress them. The checkers target different TypeScript versions and may resolve
different programs. An unmappable finding or a missing library fails the check. This does
not implement a general plugin host or change `--showConfig`.

### Standalone native C++ build (macOS arm64)

For a build that carries the Effect rule implementation itself, with no Rust provider,
dylib, subprocess or secondary checker, from `ts` with FTLC 0.5.9:

```sh
ftlc -w -O3 -DFTL_EFFECT_NATIVE -Isrc src/cli/main.cpp -o build/ftl-native
sh tests/effect.sh "$PWD/build/ftl-native" /absolute/path/to/tsrs /absolute/path/to/node_modules/effect
sh tests/effect-registry.sh /absolute/path/to/tsrs "$PWD/build/ftl-native" /absolute/path/to/deps/node_modules
```

`--version` identifies it as `Effect diagnostics 0.80.0 (native C++)`. The executable links
only the platform C runtime and can be copied alone. It reads the same plugin options,
per-file overrides, directives and severity policy and integrates findings into the owning
checker's diagnostics, `@ts-expect-error` accounting, incremental cache and exit status.
Rules are reimplemented in C++ against the pinned 0.80.0 registry; deeper type-graph
behavior (for example generic-inference contextual stability and computed API stability
surfaces) can still differ from the patched tsrs checker outside the preview corpus.

To compare diagnostic text, exit codes, suppression, incremental builds and emit decisions,
use the **patched tsrs executable** from `@effect/tsgo@0.80.0` and `effect@4.2.2`:

```sh
sh tests/effect.sh "$bin" /absolute/path/to/tsrs /absolute/path/to/node_modules/effect
```

For broader rule coverage, compare all of the pinned Effect v4 preview fixtures as one
CLI project. This tests diagnostics, not the language service's code fixes. From `ts`:

```sh
ref=/absolute/path/to/patched/tsrs
deps=$(mktemp -d)
cp effect/upstream/testdata/tests/effect-v4/package.json "$deps/"
npm install --prefix "$deps" --ignore-scripts --legacy-peer-deps
for mode in hybrid direct; do
  sh tests/effect-registry.sh "$ref" "$PWD/effect/target/release/$mode/ftl-ts" "$deps/node_modules"
done
```
