# Freestanding LZ4 Block Codec + CRC32 WebAssembly SFI Showcase (`examples/wasm_sfi_lz4`)

This example compiles a freestanding C11 LZ4 block compressor and decompressor, an IEEE CRC32,
and a deliberately unchecked ("hostile") decoder to `wasm32-unknown-unknown`. The module has no
WASI or libc imports, an acyclic call graph, and no `.data`/`.rodata` segments. The bytes are
lowered through `LeanQbe.T.Wasm`, host-memory and aux-state isolation are proved using only
`propext`, `Classical.choice`, and `Quot.sound`, and the result is benchmarked against native
`clang -O3`, LeanQbe's Wasm-SFI x86-64 code, and the verified `FastInterp` `Pack64` interpreter.

## Files

- `lz4_guest.c`: the C11 codec. It exports `lz4_compress_block`, `lz4_decompress_block`,
  `lz4_decompress_hostile`, `lz4_crc32`, and `lz4_roundtrip_check`. Under `-DLZ4_NATIVE_C` it also
  defines `native_lz4_*` entry points, which the driver uses for differential testing.
- `build_wasm.py`: compiles `lz4_guest.c` with
  `clang --target=wasm32-unknown-unknown -O2` and links with `wasm-ld --no-entry --strip-all
  --no-stack-first --global-base=4096 -z stack-size=32768 --initial-memory=524288`. It checks for
  WASI imports, tables, floats/SIMD, cycles, and opcodes the decoder does not support, then
  regenerates `LeanQbe/T/Examples/WasmShowcase/GuestBytes.lean`. It needs a wasm32-capable `clang`
  and `wasm-ld`. An optional argument also writes the `.wasm` file.
- `gen_ast.lean`: regenerates `LeanQbe/T/Examples/WasmShowcase/GuestAst.lean` (`auxBytes = 0`) and
  `GuestIsoAst.lean` (`auxBytes = 8`) from `decodeNormalizeWasm`.
- `emit_x64.lean <out.s>`: lowers `Module.optInline lz4ClosedMod` with
  `Driver.compileFnsWith OptConfig.o3` for SysV x86-64 and prints AT&T assembly (`toATTAligned`).
- `bench_driver.c`: the native-vs-SFI parity, trap, and benchmark harness. It places 4 KiB
  `0xA5`/`0x5A` guard canaries around the 512 KiB Wasm linear-memory arena.
- `run_bench.sh`: runs the end-to-end benchmark described below.

The proofs are in `LeanQbe/T/Examples/WasmShowcase/Proofs.lean`. `lz4_bytes_semScc` and
`lz4_iso_bytes_state_semScc` instantiate `LeanQbe.Claims.Core.WasmSfi` on the shipped bytes. The
file also proves `lz4CoreWm_valid` / `lz4IsoCoreWm_valid` and `lz4Fi_verified6`, which is the
`Verified6` bundle used by the `Pack64` benchmark. The `Pack64` driver is
`tier1/Examples/WasmSfiLz4/Lz4Pack64Bench.lean` (`lean_exe lz4_pack64_bench` in
`tier1/lakefile.toml`, built by `bash scripts/tier1_check.sh --suite examples`).

## Running

```bash
bash examples/wasm_sfi_lz4/run_bench.sh --rounds 8 --iters 500
# flags: [--rounds N] [--iters N] [--pack64-iters N] [--cpu id|auto] [--skip-pack64]
```

`run_bench.sh` does not regenerate the Wasm bytes; run `build_wasm.py` and `gen_ast.lean` for that.
The script:

1. emits the x86-64 assembly with `emit_x64.lean`;
2. builds `bench_driver.c` natively (`-O3`) and against the SFI assembly;
3. runs `--verify` (byte-for-byte parity plus the out-of-bounds, wraparound, and out-of-fuel trap
   cases);
4. runs a pinned, interleaved A/B benchmark with `bench/fastinterp/ab_robust.py`;
5. builds and runs `lz4_pack64_bench` unless `--skip-pack64` is passed.

## Results

[docs/reports/wasm_sfi_showcase_bench.md](../../docs/reports/wasm_sfi_showcase_bench.md) records
one run of `run_bench.sh --rounds 8 --iters 500 --pack64-iters 5` (`clang 23.1.3`). The guest
`.wasm` was 4,185 bytes with 5 functions. Over the 64 KiB suite, total time relative to
`clang -O3` was 1.240x for Wasm-SFI x86-64 and 70.8x for `FastInterp` `Pack64`. The report also has
per-kernel numbers, frame bounds, and the trap matrix.
