# Real-World WebAssembly SFI Showcase: Freestanding C LZ4 Block Codec & CRC32

- **Branch:** `feat/wasm-sfi-realworld-guest-showcase`
- **Toolchain:** `clang 23.1.3 --target=wasm32-unknown-unknown -O2` + `wasm-ld` | Native `clang 23.1.3 -O3` | `LeanQbe.T.Wasm` + SysV x86-64 (`OptConfig.o3`) + Verified `FastInterp Pack64` (`Verified6`)
- **Axiom / Soundness Budget:** `0` `sorry`, `0` `unsafe`, `0` warnings (`--wfail`), `<= std3` (`[propext, Classical.choice, Quot.sound]`), zero edits to `LeanQbe/T/Wasm/*`.

---

## 1. Guest Artifact & Sandbox Layout (`examples/wasm_sfi_lz4`)

`examples/wasm_sfi_lz4/lz4_guest.c` (`419` lines, `-Wall -Wextra -Werror -std=c11`, ASan/UBSan-clean) implements a self-contained **LZ4 block codec + IEEE 802.3 CRC32** with zero libc or WASI dependencies (`0` imports, `0` `.data`/`.rodata` segments, `0` tables/elements, `0` floats/SIMD):

| Export | Signature | Guest WInstrs | Acyclic Callees | Role |
| :--- | :--- | :---: | :--- | :--- |
| `__init_data` (normalized) | `() → ()` | `6` | `[]` | Synthetic init (`auxBytes = 0` mode only) |
| `lz4_compress_block` | `(src, slen, dst, dcap) → i32` | `884` / `879` | `[]` | Stack `ht[4096]` (`16 KiB`), `u64` hash/match (`ctzll`) |
| `lz4_decompress_block` | `(src, slen, dst, dcap) → i32` | `732` / `727` | `[]` | Bounds-checked LZ4 decoder (`0xFFFFFFFF` on corrupt input) |
| `lz4_decompress_hostile` | `(src, slen, dst, dcap) → i32` | `308` / `300` | `[]` | Intentionally unchecked decoder proving SFI trap safety |
| `lz4_crc32` | `(buf, len) → i32` | `105` / `100` | `[]` | 8-step unrolled bitwise IEEE CRC32 (`0xEDB88320`) |
| `lz4_roundtrip_check` | `(src, slen, tmp, tcap) → i32` | `46` / `38` | `[0, 1, 3]` | Compresses, decompresses, and compares CRC32 inside Wasm |

- **Compiled `.wasm` (`build_wasm.py`):** **`4,185` bytes**, SHA-256 `5b406613f0406b63c079780ca203f47303a719fe2d32901d763b074f5953d178`, `5` functions, **`43` unique Wasm opcodes**, acyclic call DAG `adj = [[], [], [], [], [0, 1, 3]]`.
- **Linear Memory & Stack Discipline:** Linked with `--no-stack-first --global-base=4096 -z stack-size=32768 --initial-memory=524288` so normalization metadata (`1016..1024`), zero base, C stack (`4096..36864`), and caller I/O buffers (`>= 65536`) remain strictly disjoint. Zero `.data`/`.rodata` allows the exact same `.wasm` binary to verify under both `auxBytes = 0` (`lz4CoreWm`, `2,081` `WInstr`s across `6` fns) and `auxBytes = 8` (`lz4IsoCoreWm`, `2,044` `WInstr`s across `5` fns).

---

## 2. Formal SFI Host-Memory & Aux-State Isolation Proofs (`<= std3`)

All proofs live in `LeanQbe/T/Examples/WasmShowcase/Proofs.lean` (`0` sorry, `0` warnings):

| Level | Key Theorems | Provenance / Guarantee |
| :--- | :--- | :--- |
| **Live `.wasm` Binary** | `lz4_bytes_semScc`, `lz4_iso_bytes_state_semScc` | Instantiates `LeanQbe.Claims.Core.WasmSfi.decodeNormalizeAndLowerWasm_{,state_}semScc` directly on `lz4GuestWasmBytes` |
| **Kernel AST & DAG** | `lz4CoreWm_valid`, `lz4IsoCoreWm_valid`, `lz4TopoMod_acyclic`, `lz4TopoAltMod_acyclic`, `lz4IsoTopoMod_acyclic` | Zero-hypothesis `validateModule = true` (`t_kernel_rfl`) & `lowerModule_order_checkAcyclic` without kernel reduction of `lowerSeq` |
| **Universal Isolation** | `lz4CoreMod_moduleOk`, `lz4IsoCoreMod_state_moduleOk`, `lz4Core_preserves_host_mem`, `lz4IsoCore_preserves_host_mem_state` | Every guest call returns `status ∈ {0, 1, 2}`, preserves `memLen ≤ memLen'` and `remFuel ≤ fuel`, and leaves arbitrary host frame `R` (and isolated `auxBase`) untouched |
| **Closed Host + FastInterp** | `lz4ClosedMod_moduleOk`, `lz4FiMod_moduleOk`, `lz4Fi_spec6At`, `lz4Fi_verified6`, `lz4Fi_packed_sound`, `lz4Fi_detOutcome_post` | Composes `lz4TopoMod ++ lz4HostMod ++ lz4FiWrapMod` (`12` fns, `0` externs/exits) via `ModuleOk.link`, proving `status ∈ {0, 1, 2, 3}` and host/input/region preservation under `Pack64` |

---

## 3. Differential Roundtrip & Adversarial SFI Trap Matrix

Verified identically on both compiled **`LeanQbe Wasm-SFI x86-64`** (with `4 KiB` pre/post `0xA5`/`0x5A` host sentinels) and verified **`FastInterp Pack64`** (`WasmShowcaseTest.lean` & `Lz4Pack64Bench.lean`, with `256 B` `0xA5` host canary):

| Adversarial / Edge Test | Entrypoint & Attack Vector | Observed Status & Result | Host Frame Status |
| :--- | :--- | :--- | :--- |
| **Truncated Varint Literal** | `lz4_decompress_block`, payload `[0xF0]` | `status = 0`, `res = 0xFFFFFFFF` | Clean SW reject; host intact |
| **Zero Match Offset** | `lz4_decompress_block`, `[0x10, 'A', 0x00, 0x00]` | `status = 0`, `res = 0xFFFFFFFF` | Clean SW reject; host intact |
| **OOB Match Back-Reference** | `lz4_decompress_block`, `[0x10, 'A', 0x10, 0x00]` | `status = 0`, `res = 0xFFFFFFFF` | Clean SW reject; host intact |
| **Destination Capacity Overflow** | `lz4_decompress_block`, 5-byte lit into `dst_cap = 4` | `status = 0`, `res = 0xFFFFFFFF` | Clean SW reject; host intact |
| **Adv 1: Hostile OOB Write** | `lz4_decompress_hostile` writing across `524,288 B` tail | **`status = 1` (SFI Trap)** | `4 KiB` / `256 B` sentinels intact |
| **Adv 2: Hostile `u32` Wraparound** | `lz4_decompress_hostile`, back-ref `0x8000`/`0xFFFF` past start | **`status = 1` (SFI Trap)** | `4 KiB` / `256 B` sentinels intact |
| **Adv 3: Near-4 GiB Pointer Wrap** | `dst_off = 0xFFFFFFF0` / `src_off = 0xFFFFFFFC` | **`status = 1` (SFI Trap)** | `4 KiB` / `256 B` sentinels intact |
| **Adv 4: Low-Fuel DoS Bound** | `fuel = 10` (or `5`) on large payload | **`status = 2` (Out-of-Fuel Trap)** | Host memory intact |

---

## 4. SysV x86-64 Compilation & Stack Bounds (`WasmShowcaseX64Test`)

Lowering `(Module.optInline lz4ClosedMod)` through `OptConfig.o3` (`emit_x64.lean`) produces `11` functions, `3,880` directives (`3,940` lines / `84,239` B `.s`), and `3,912` flat instructions in `compileModuleFlat`, with every function strictly within the `2,048 B` verified frame budget:

| Function | Frame Bound (`B`) | Wrapper | Wrapper Frame (`B`) |
| :--- | :---: | :--- | :---: |
| `__init_data` | `0` | — | — |
| `lz4_compress_block` | `216` | `lz4_sfi_compress` | `232` |
| `lz4_decompress_block` | `136` | `lz4_sfi_decompress` | `152` |
| `lz4_decompress_hostile` | `136` | `lz4_sfi_decompress_hostile` | `152` |
| `lz4_crc32` | `40` | `lz4_sfi_crc32` | `56` |
| `lz4_roundtrip_check` | `280` | `lz4_sfi_roundtrip` | `296` |

---

## 5. Pinned 64 KiB Benchmark: Native `clang -O3` vs `LeanQbe Wasm-SFI x86-64` vs `FastInterp Pack64`

Measured on an idle pinned SMT-free CPU via `examples/wasm_sfi_lz4/run_bench.sh --rounds 8 --iters 500 --pack64-iters 5` (`bench/fastinterp/ab_robust.py`: `8/11` strict burst-rejected interleaved rounds, `tol = 0.06`, `clang 23.1.3 -O3`).
Payloads: **`json_64k`** (`65,536 B` structured JSON API logs -> compressed **`11,065 B`**, `5.92x` ratio, CRC32 `0x110995cc`) and **`bin_64k`** (`65,536 B` LCG+repeat binary stream -> compressed **`47,301 B`**, `1.39x` ratio, CRC32 `0x149696a4`). All three lanes match bit-for-bit on compressed output CRC32 (`0xec61e6f1`, `0x81d85b22`) and restored 64 KiB CRC32 (`0x110995cc`, `0x149696a4`).

| 64 KiB Kernel Workload | Native `clang -O3` (`us`) | `LeanQbe Wasm-SFI x86-64` (`us`) | SFI Overhead (`x64 / -O3`) | Verified `FastInterp Pack64` (`ms`) | `Pack64 / -O3` |
| :--- | :---: | :---: | :---: | :---: | :---: |
| **`json_64k_compress`** (`65,536 -> 11,065 B`) | `33.574` (`1,951.9 MiB/s`) | `53.244` (`1,230.9 MiB/s`) | **`1.586x`** | `3.849` | `114.6x` |
| **`json_64k_decompress`** (`11,065 -> 65,536 B`) | `25.504` (`2,569.6 MiB/s`) | `53.390` (`1,227.5 MiB/s`) | **`2.093x`** | `3.119` | `122.3x` |
| **`json_64k_crc32`** (`65,536 B`) | `328.710` (`199.4 MiB/s`) | `351.740` (`186.3 MiB/s`) | **`1.070x`** | `17.059` | `51.9x` |
| **`bin_64k_compress`** (`65,536 -> 47,301 B`) | `78.338` (`836.6 MiB/s`) | `168.674` (`388.5 MiB/s`) | **`2.153x`** | `10.884` | `138.9x` |
| **`bin_64k_decompress`** (`47,301 -> 65,536 B`) | `10.064` (`6,511.9 MiB/s`) | `22.938` (`2,857.1 MiB/s`) | **`2.279x`** | `3.455` | `343.3x` |
| **`bin_64k_crc32`** (`65,536 B`) | `331.444` (`197.7 MiB/s`) | `351.606` (`186.4 MiB/s`) | **`1.061x`** | `18.805` | `56.7x` |
| **64 KiB Suite Total** (all 6 kernels / round) | **`807.634`** (`405.62 ms / 500`) | **`1,001.592`** (`503.36 ms / 500`) | **`1.240x`** *(geo.mean `1.61x`)* | **`57.170`** | `70.8x` |

**FastInterp `Pack64` compile/fusion latency (`lz4FiMod`, `12` fns):** `compile = 14.57 ms`, `slotAlloc = 322.46 ms`, `fuse = 24.77 ms`, `pack64 + checkPacked = 2.75 ms` (`364.5 ms` total; `initMemRawFast` per 64 KiB + 512 KiB arena `0.077–0.132 ms/call`).

### Analysis of SFI Overhead
- **Compute-bound kernel (`lz4_crc32`):** Only **`1.061x`–`1.070x`** overhead over `clang -O3`: once hoisted loop counters saturate ALUs, the 1-byte SFI bounds guard and per-block fuel decrement add `< 7%` latency.
- **Memory-heavy kernels (`lz4_compress_block` / `lz4_decompress_block`):** **`1.586x`–`2.279x`** overhead reflects verified per-load/store `u32` bounds guards (`addr + width <= memLen`), 32-to-64 zero-extension semantics, and stack-allocated `ht[4096]` in Wasm linear memory without hardware page-guard elision. Across the balanced 6-kernel suite (compress + decompress + CRC32 on both text and binary), total SFI overhead is **`1.240x`** (`1.241x` interleaved round median, `1.243x` interleaved min).
