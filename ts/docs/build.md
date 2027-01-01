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

## Effect diagnostics

The normal build carries a native C++ implementation of the pinned
`@effect/language-service` 0.80.0 diagnostic rules. It is not a separate build
or a plugin host: the engine uses FTL TS's program, AST, binder, checker and
diagnostic output directly, and adds no Rust, Cargo, dynamic library,
subprocess, secondary compiler or external dependency to the executable.

It is inactive unless the project's `tsconfig.json` includes the
`@effect/language-service` plugin. `diagnostics: false`, `diagnosticSeverity`,
per-file `overrides`, `includeSuggestionsInTsc`, exit-code controls, Effect
directives and `@ts-expect-error` follow the pinned plugin's options. Without
the plugin, no Effect work or relation-error capture runs. `--version` reports
`Effect diagnostics 0.80.0 (native C++)`.

The implementation covers the plugin's diagnostic rules, not its language
service code fixes, refactors, quick info or completions. To compare diagnostic
text, exit codes, suppression, incremental builds and emit decisions against
the pinned patched tsrs executable and `effect@4.2.2`:

```sh
sh tests/effect.sh "$PWD/build/ftl-ts" /path/to/patched/tsrs /path/to/node_modules/effect
sh tests/effect-registry.sh /path/to/patched/tsrs "$PWD/build/ftl-ts" \
  /path/to/node_modules /path/to/effect-v4-testdata
```

The registry test expects the `*_preview.ts` fixtures from the pinned
`@effect/tsgo` testdata. The reference inputs are optional test-only tools and
are never linked into or invoked by the FTL TS executable.
