# Freestanding LZ4 Block Codec + CRC32 WebAssembly SFI Showcase (`examples/wasm_sfi_lz4`)

Self-contained, reproducible showcase compiling a freestanding C11 LZ4 block compressor,
decompressor, IEEE CRC32, and hostile unchecked decoder to `wasm32-unknown-unknown`
(`0` WASI/libc imports, acyclic call DAG, `0` `.data`/`.rodata` segments), lowering it
through `LeanQbe.T.Wasm`, verifying universal host-memory and aux-state isolation (`<= std3`),
and benchmarking native `clang -O3`, native `LeanQbe Wasm-SFI x86-64`, and verified
`FastInterp Pack64` (`Verified6`).

## Files

- `lz4_guest.c` — freestanding C11 LZ4 block codec (`lz4_compress_block`, `lz4_decompress_block`,
  `lz4_decompress_hostile`, `lz4_crc32`, `lz4_roundtrip_check`) with `#ifdef LZ4_NATIVE_C` native
  entrypoints for exact differential testing.
- `build_wasm.py` — compiles `lz4_guest.c` via `clang --target=wasm32-unknown-unknown -O2` +
  `wasm-ld --no-stack-first --global-base=4096 -z stack-size=32768 --initial-memory=524288`,
  checks 0 forbidden sections / unsupported opcodes / cycles, and regenerates
  `LeanQbe/T/Examples/WasmShowcase/GuestBytes.lean`.
- `gen_ast.lean` — materializes `GuestAst.lean` (`auxBytes = 0`) and `GuestIsoAst.lean`
  (`auxBytes = 8`) from `decodeNormalizeWasm`.
- `emit_x64.lean` — lowers `Module.optInline lz4ClosedMod` through `OptConfig.o3` SysV x86-64
  codegen (`toATTAligned`).
- `bench_driver.c` — native vs SFI verification and benchmark harness with 4 KiB `0xA5`/`0x5A`
  host guard canaries around the 512 KiB Wasm linear memory arena.
- `tier1/Examples/WasmSfiLz4/Lz4Pack64Bench.lean` (`lz4_pack64_bench` in `tier1/lakefile.toml`) —
  native-compiled `FastInterp Pack64` (`(lz4Fi_verified6 hc).slotAlloc.fuse`) 64 KiB benchmark and
  trap harness.
- `run_bench.sh` — end-to-end pinned multi-round benchmark script using
  `bench/fastinterp/ab_robust.py`.

## Running

```bash
# Re-verify Wasm bytecode generation & run pinned A/B + Pack64 benchmarks:
bash examples/wasm_sfi_lz4/run_bench.sh --rounds 8 --iters 500
```
