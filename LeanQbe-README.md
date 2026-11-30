# LeanQbe.T

**LeanQbe.T** is a formally verified optimizing compiler written in Lean 4. It compiles typed
Static Single Assignment (SSA) programs—from extended C0, Lean `LCNF`, WebAssembly, and Bedrock2
frontends—to native **SysV x86-64** and **AAPCS64 AArch64** code, emitted as assembly or, via
pure-Lean assemblers, as ELF64 relocatable objects (plus QBE IL and C++20). Semantic
preservation is proved inside Lean's kernel down to Kraken instruction ASTs, and for the
built-in assemblers down to the encoded instruction bytes.

Machine-code proofs compose through **Kraken** ([README.md](README.md)), which formalizes x86-64
(`Kraken.X64`) and AArch64 (`Kraken.AArch64`) semantics in separation logic. All machine-code
soundness theorems are **layout-polymorphic over an arbitrary `Kraken.Host`** (any positive
per-directive byte sizes and unique labels). The synthetic 4-byte uniform layout
(`x64UniformLayout` / `armUniformLayout`) is used only as a concrete non-vacuity witness inside
Lean; `binary_layout_{x64,arm64}!` instantiates those same theorems directly over real compiled
`.so` ELF `.text` layouts (see
[Trusted Computing Base, ISA Validation, & Binary Layouts](#trusted-computing-base-tcb-isa-validation--binary-layouts)).

Verified theorems in `LeanQbe` depend only on Lean 4's three standard axioms (`propext`,
`Classical.choice`, `Quot.sound` — `≤ std3`), with zero `sorry`, zero custom axioms, and zero
native-code reflection tactics (`native_decide`, `bv_decide`, `ofReduceBool`). The two
experimental decision tactics (`bv_decide_qbe` and `arisca_wasm_decide`) deliberately trust a
native solver/checker run via a per-goal axiom and state that boundary explicitly.

```text
  Frontends                        Typed SSA / Flat IR                     Backends (Kraken ISAs)
  ─────────────────────────────    ────────────────────────────────────    ──────────────────────────
  Extended C0 (structs, macros,    ┌──────────────────────────────────┐    ┌────────────────────────┐
    slab layouts, templates)       │ LeanQbe.T PHOAS / First-Order IR │───▶│ SysV x86-64 (+AVX2/512)│
  Lean LCNF + C0 runtime & FFI ───▶│  WP separation-logic semantics   │    │ AAPCS64 AArch64        │
  WebAssembly (SFI sandbox)        │  earlyOpt → legal → mid → spill  │    │ ELF64 .o / QBE / C++20 │
  Bedrock2 (CFG recovery)          │  → graph-coloring rega → link    │    └────────────────────────┘
                                   └──────────────────────────────────┘
```

---

## Verification Status at a Glance

Standalone audit files under [LeanQbeTest/T/](LeanQbeTest/T/) restate the exact theorem statements
and TCB for each verified component.

| Component | Status on `main` | What Is Proved Inside Lean's Kernel (`≤ std3`) |
| :--- | :--- | :--- |
| **Optimizing Compiler & Linker** | **Verified (dual-arch)** | Semantic preservation from typed SSA (`Func.wp` / `ModuleOk`) through flat-IR optimization, legalization, spilling, graph-coloring rega, instruction selection, and compositional `LinkedCert` linking down to layout-polymorphic Kraken x86-64 & AArch64 ASTs. |
| **Verified Assemblers & Binary Layouts** | **Verified (dual-arch)** | Pure-Lean x86-64 / AArch64 assemblers (`Lower`, `Encode`/`Decode` round-trip, `LowerSound`) write ELF64 `.o` files (`leanqbe{,-arm64} --emit=obj`); `LayoutBridge` lifts any `LinkedCert` onto the assembled variable-length layout (`linkedCert_assembled_sound`), relative to the assembler's own decoder. `binary_layout_{x64,arm64}!` also checks real `.so` `.text` layouts. |
| **Extended C0 Frontend** | **Verified** | Untrusted C0-to-SSA elaborator with proved SSA well-formedness (`TFlatFn.toFn_wf`), SysV LP64 structs/bitfields, separation tactics (`C0Step`), slab/unaligned-byte lemmas (`SlabChain`, `BytesUnaligned`), `FrameCalc` framing and stepping automation (`framecalc`, `fstep`, `c0_record_bytes!`), and PHOAS C0 templates (`c0_fn_template!`, `#unroll`). |
| **Lean `LCNF`: Runtime, E2E, & FFI** | **Verified (dual-arch)** | Pure-C0 runtime (`rtC0CoreMod`, dual-arch `LinkedCert`s, `≤ 272 B` stack; floats external); pure (`Sem/P`) and heap/RC (`Sem/H`) semantics linked via `perceus_sound` and `lowerModule_moduleOk`; `lean_fn_compiled_{acyclic,loop,scc}`; zero-axiom C0 FFI (`LcnfC0Ffi`). |
| **WebAssembly SFI Sandbox** | **Verified (dual-arch)** | `wasm_preserves_host_mem` proves SFI host-memory isolation under strict bounds-checked memory semantics across validated zero-WASI Wasm modules (bulk memory + mutual recursion), applied to untrusted ARiSCA and Vibesat `XorGauss` guests. Differential `.wast` conformance against Node.js V8 (x86-64, `5` curated suites): `311` PASS / `0` FAIL, covering `108/108` supported opcodes. |
| **Bedrock2 & `Xcap` Interop** | **Verified (dual-arch)** | Witness-checked CFG recovery/contification over `BedrockWord` and bidirectional `FnSpec` ↔ `Xcap.cptr` interop for externally verified assembly. |
| **Systems Kernels & LRAT** | **Verified (dual-arch)** | Machine-code proofs and concrete witnesses for RFC 8439 ChaCha20 (row-SIMD `v4i32`), Curve25519 bignums, Union-Find, and untrusted-bytes DIMACS + binary LRAT checker (`lrat_check_bytes`). |
| **Kissat 4.0.4 (`418` C0 fns)** | **Verified (dual-arch, UNSAT)** | Pure-C0 CDCL + inprocessing solver (`41` modules, `418` fns, `0` externs, `0` exits): `ModuleOk`, UNSAT soundness (`XPost := False`, `r = 20#64 → cnf.Unsat`), `Mem 64` non-vacuity, segmented dual-arch `LinkedCert`s (`≤ 2,048 B` stack), `0` P0 soundness bugs across overlapping call-graph audit. SAT checked at runtime. |
| **`KissatPlain` & `ExportCnf`** | **Verified (dual-arch / IR)** | `KissatPlain`: minimal CDCL with **dual SAT + UNSAT** machine-code proofs (`plainCert`). `ExportCnf`: source/IR-verified simplifier and DIMACS exporter (`kissat_simplify_export_bytes`). |
| **ARiSCA & `arisca_wasm_decide`** | **Verified (dual-arch) + experimental tactic** | `45`-fn pure-C0 ART v1/v1.5 multiplier & miter checker (`688 B` / `656 B` stack) relinked with a freestanding zero-WASI, acyclic C++20 Wasm guest (`arisca_certgen_cpp`: `159` raw / `160` normalized fns, `AriscaCertWasmFull`). On the `619`-circuit `64×64` suite (`60 s`, commit `e361a768`): `528/619` verified (AMD EPYC Zen 5) and `522/619` (Arm Neoverse-V2), `0` bad certificates accepted. Powers `arisca_wasm_decide` (**`80/80`** Part A vs. `bv_decide` `56/80`, including all `24/24` wide 8–64-bit multiplier/MAC cases unsolved by `bv_decide`). |
| **Vibesat GF(2) & `XorGauss`** | **GF(2) verified; Wasm WP WIP** | Pure-Lean GF(2) theory (`XorF2`, `≤ std3`) + zero-WASI `T/Wasm/` `XorGauss` oracle with read-only C0 witness verifier (dual-arch Wasm host WP/cert proof in progress): `2.410× W-GM` (x86-64) / `2.040× W-GM` (Arm Neoverse-V2) vs. native C++ in isolation, `143× W-AM` E2E XOR speedup vs. Kissat. |
| **Bitblaster & `bv_decide_qbe`** | **Verified (dual-arch) + experimental tactic** | `64`-fn C0 bitblaster (`32` `BVP1` opcodes) + modular dual-arch `kbCert` (`Kissat+Bitblast`, `482` fns) & `baCert` (`Bitblast+Arisca`, `114` fns) with `kb_emit_eq`/`ba_emit_eq` and live `.so` layout and byte-exact `.text` audit (`so_layout_audit.sh`). Experimental plugin passes `59/59` upstream tests (`.upstream`: `0.881× W-GM / 0.914× W-AM`, `.enhanced`: `0.894× W-GM / 0.882× W-AM`) with `.aot` (default) and opt-in `.jit` backends. |
| **Intel XED `v2026.08.23` Datafiles** | **Spec + semantics verified; assembler bridge WIP** | Parsers with proved round-trips for all `28` vendored XED datafiles; lowering to an `11,018`-form decode DB; declarative `XedDb.Decodes` with `decodes_deterministic` and `decodeOne?_{sound,complete}`; `19` kernel-`rfl` checks (`16` decodes + `3` shard WF checks) over three small instruction shards (`11,018`-form DB tested via live IO). Not yet connected to the x86-64 assembler. |
| **JIT Code Images** | **Proof bridge verified; runtime trusted** | `JitBridge` (x86-64 / AArch64) lifts `LinkedCert`s to the exact bytes of a relocation-free `JitImage` at any mapping address, given runtime obligations (O1–O6). Used by `bv_decide_qbe`'s opt-in `.jit` backend (live-tested on x86-64 Linux; AArch64/macOS compile and were source-reviewed). |
| **Stage-0 Bootstrap (`LeanQbeBootstrap0`)** | **Work in progress** | Syntactic x86-64 `LinkedCert` (`≤ 1,136 B` stack) linking extracted `leanqbe0Mod0` with `rtC0CoreCert` (`lcnf_panic` exit). Extraction is out-of-kernel; no self-hosted fixpoint proved. |

---

## Quick Start & Contributor Workflow

Use [scripts/build_bounded.sh](scripts/build_bounded.sh) for Lean builds (runs `lake build --wfail`
under a `systemd` cgroup: `MemoryMax=18G`, no swap, `-j 1`, `-t 600`; rejects umbrella targets
unless `--allow-broad` is passed).

```bash
# Fast preflight (<30 s: whitespace, ISA firewall, hub sync, changed-.lean hygiene)
bash scripts/preflight.sh

# Build a specific audit target or core library
scripts/build_bounded.sh -j 1 -m 18G -t 600 -- LeanQbeTest.T.CompilerAuditSpec
scripts/build_bounded.sh -j 2 -m 18G -t 600 -- LeanQbeCore

# Build native x86-64 / AArch64 CLI drivers and emit assembly
scripts/build_bounded.sh -j 2 -m 18G -t 600 -- leanqbe leanqbe-arm64
.lake/build/bin/leanqbe --list
.lake/build/bin/leanqbe uf_bench > /tmp/uf.s
.lake/build/bin/leanqbe-arm64 uf_bench > /tmp/uf_arm64.s

# Emit an ELF64 relocatable object directly with the verified assembler
.lake/build/bin/leanqbe --emit=obj -o /tmp/uf.o uf_bench
.lake/build/bin/leanqbe-arm64 --emit=obj -o /tmp/uf_arm64.o uf_bench

# Full or auto-scoped quality gate (build, audit_axioms, headlines, native differential tests)
timeout 3600 bash scripts/check.sh
timeout 120 env CHECK_SCOPE=auto CHECK_BASE=HEAD~1 bash scripts/check.sh
```

**Contributor hygiene** ([scripts/preflight.sh](scripts/preflight.sh),
[scripts/check.sh](scripts/check.sh)):
- **Axioms (`≤ std3`):** Verified `.olean` theorems are checked by `audit_axioms` against
  `[propext, Classical.choice, Quot.sound]` (`!isUnsafe`); no `sorry`, non-meta `axiom`,
  `@[implemented_by]`, `@[extern]`, `trustCompiler`, or native reflection tactics.
- **ISA firewall & hubs:** Generic `LeanQbe/T/` never imports `Kraken.X64` or `Kraken.AArch64`,
  and [LeanQbeAmd64.lean](LeanQbeAmd64.lean) / [LeanQbeArm64.lean](LeanQbeArm64.lean) remain
  disjoint (`check_firewall.py --require-isa`). Run `python3 -B scripts/sync_hubs.py --root .`
  after adding/removing `LeanQbe/T/` files.
- **Formatting & tests:** No `import all`; keep `.lean` files `< 2,500` lines and `<= 100`
  columns; run every test under an explicit `timeout`.

---

## Architecture & Pipeline

### 1. Typed SSA IR & Weakest-Precondition Semantics
Programs have both a typed PHOAS form ([IL.lean](LeanQbe/T/IL.lean)) and a first-order de Bruijn
flat form ([Flat.lean](LeanQbe/T/Flat.lean)). [WP.lean](LeanQbe/T/WP.lean) defines total-correctness
weakest preconditions (`wp`, `Func.wp`, `ModuleOk`) over 64-bit byte-addressed memory (`Mem 64`)
and separation-logic assertions (`⋆`, `region`, `array`, `cell`), tracking normal returns (`Post`),
abnormal exits (`XPost`), and untouched caller frames (`R`).

### 2. Frontends, Wasm Sandboxing, & Interoperability
- **Extended C0 ([Frontend/C0.lean](LeanQbe/T/Frontend/C0.lean)):** Untrusted, shape-stable
  elaborator (`#include`, `#define`, `offsetof`, `_Static_assert`, SysV LP64 structs/bitfields)
  with proved SSA well-formedness (`TFlatFn.toFn_wf`), symbolic stepping tactics
  ([C0Step.lean](LeanQbe/T/Logic/C0Step.lean)), unaligned-byte and slab lemmas
  ([BytesUnaligned.lean](LeanQbe/T/Logic/BytesUnaligned.lean),
  [SlabLayout.lean](LeanQbe/T/Logic/SlabLayout.lean),
  [SlabChain.lean](LeanQbe/T/Logic/SlabChain.lean)), `FrameCalc` separation-logic automation
  ([FrameCalc.lean](LeanQbe/T/Logic/FrameCalc.lean), [guide](docs/framecalc_guide.md)), and
  static PHOAS C0 templates (`c0_fn_template!`, `#unroll` in
  [Template/Elab.lean](LeanQbe/T/Frontend/C0/Template/Elab.lean)).
- **Lean `LCNF` ([LeanLCNF/Hub.lean](LeanQbe/T/LeanLCNF/Hub.lean)):** Combines a verified pure-C0
  runtime ([LcnfC0Full.lean](LeanQbe/T/LeanLCNF/LcnfC0Full.lean), dual-arch `LinkedCert`s at
  `≤ 272 B` stack; float ops external), pure (`Sem/P`) and heap/RC (`Sem/H`) semantics bridged by
  Perceus (`perceus_sound`) and lowering soundness (`lowerModule_moduleOk`), target-parametric
  Lean-to-machine-code theorems ([Sem/E2E.lean](LeanQbe/T/LeanLCNF/Sem/E2E.lean):
  `lean_fn_compiled_{acyclic,loop,scc}`, demonstrated on `addNat`, `factAcc`, `listSum`, `treeSum`,
  `treeSize`), and a zero-axiom C0 FFI bridge ([LcnfC0Ffi.lean](LeanQbe/T/LeanLCNF/LcnfC0Ffi.lean)).
- **Pure-`T/Wasm/` SFI Sandbox ([Wasm/Hub.lean](LeanQbe/T/Wasm/Hub.lean)):** Decodes, normalizes
  ([Wasm/Normalize.lean](LeanQbe/T/Wasm/Normalize.lean)), validates, and compiles zero-WASI Wasm
  modules (bulk memory + mutual recursion) to native x86-64 / AArch64 under strict
  bounds-checked memory semantics. `wasm_preserves_host_mem`
  ([Wasm/Safety.lean](LeanQbe/T/Wasm/Safety.lean),
  [Wasm/BulkSafety.lean](LeanQbe/T/Wasm/BulkSafety.lean), `≤ std3`) proves an untrusted Wasm guest
  cannot corrupt host memory, enabling untrusted-oracle + verified-checker co-execution in one
  process. Differential `.wast` conformance against Node.js V8 (x86-64, `5` curated suites in
  [run_wast_diff.py](test/wasm_spec/run_wast_diff.py)): `311` PASS / `0` FAIL across `108/108`
  supported opcodes (`7` tracked divergences in
  [xfail_baseline.json](test/wasm_spec/xfail_baseline.json)).
- **Bedrock2 & `Xcap` Interop:** Witness-checked CFG recovery and contification over `BedrockWord`
  ([CfgRecovery.lean](LeanQbe/T/Unified/CfgRecovery.lean),
  [CfgContify.lean](LeanQbe/T/Unified/CfgContify.lean)), plus bidirectional `FnSpec` ↔ `Xcap.cptr`
  cross-call interop ([Xcap/Bridge.lean](LeanQbe/T/Xcap/Bridge.lean)).

### 3. Verified Optimization, Codegen, & Certificate Linking
`LeanQbe.T.compile` ([Main.lean](LeanQbe/T/Main.lean)) and its direct flat-IR mirror
([MainFlat.lean](LeanQbe/T/MainFlat.lean), `compileFlatFn_eq_compileFn`) run six verified stages:

1. **Early Optimization (`Func.earlyOpt`):** Constant folding, algebraic simplification, copy
   propagation, GVN, branch/switch/select simplification (`IfOpt`), zero-trip peeling (`ZeroPeel`),
   and dead-code / parameter pruning (`DceParam`).
2. **Legalization (`Func.legal`, [Legal.lean](LeanQbe/T/Legal.lean)):** Rewrites constants, widths,
   and addressing modes to satisfy each target's `LegalTarget` contract.
3. **Mid-Stage & Late Optimization (`Fn.midStage` / `Func.lateOpt`):** Constant-division strength
   reduction, redundant load forwarding, range/bitwidth propagation, address-range elimination
   (`AddrRangeOpt`), LICM, bottom-tested loop rotation, conditional threading (`CondThreadOpt`),
   tail duplication, and epilogue merging.
4. **Spilling, Register Allocation, & Emission (`Spill.lean`, `Rega.lean`, `Amd64/`, `Arm64/`):**
   Untrusted heuristics emit spill/rematerialization and loop-promotion hints that the verified
   allocator checks before use; graph-coloring GPR/vector allocation and ABI frame lowering emit
   `Kraken.X64` (scalar + AVX2/AVX-512) or `Kraken.AArch64` (shifted ALU/compare operands,
   `LDRSB`/`LDRSH` compare fusion, `UMULH`/`SMULH`, `CCMP`/`CCMN`, `CSNEG`).
5. **Compositional Certificate Linking:** [MainCertCore.lean](LeanQbe/T/MainCertCore.lean) and
   [MainCertSeg.lean](LeanQbe/T/MainCertSeg.lean) compose kernel-checked `LinkedCert` and
   `SegChunks` artifacts across modules, SCCs, and least fixed points
   ([MainLink.lean](LeanQbe/T/MainLink.lean), [LinkScc.lean](LeanQbe/T/LinkScc.lean)) without
   recompiling already-certified subsystems.
6. **Verified Assembly & Object Emission:** Pure-Lean assemblers
   ([Amd64/Asm/Lower.lean](LeanQbe/T/Amd64/Asm/Lower.lean),
   [Arm64/Asm/Lower.lean](LeanQbe/T/Arm64/Asm/Lower.lean)) encode Kraken instructions with
   proved encode/decode round-trips and lowering soundness (`LowerSound`), and write ELF64 `.o`
   files ([Amd64/Asm/EmitElf.lean](LeanQbe/T/Amd64/Asm/EmitElf.lean),
   [Arm64/Asm/EmitElf.lean](LeanQbe/T/Arm64/Asm/EmitElf.lean),
   [Asm/Elf64.lean](LeanQbe/T/Asm/Elf64.lean)); [Asm/Ar.lean](LeanQbe/T/Asm/Ar.lean) writes
   deterministic `.a` archives. [Amd64/Asm/LayoutBridge.lean](LeanQbe/T/Amd64/Asm/LayoutBridge.lean)
   and [Arm64/Asm/LayoutBridge.lean](LeanQbe/T/Arm64/Asm/LayoutBridge.lean) build the real
   variable-length `Kraken.Layout` and upgrade any `LinkedCert` / `LinkedCertScc` to the
   assembled bytes without re-proof (`linkedCert_assembled_sound`). The reference decoder is the
   assembler's own `Decode`; connecting the x86-64 side to Intel XED is in progress.
   [Amd64/Asm/JitBridge.lean](LeanQbe/T/Amd64/Asm/JitBridge.lean) and
   [Arm64/Asm/JitBridge.lean](LeanQbe/T/Arm64/Asm/JitBridge.lean) extend the same guarantees to a
   relocation-free `JitImage` ([Asm/JitImage.lean](LeanQbe/T/Asm/JitImage.lean)) mapped at any
   address, assuming documented loader obligations (image integrity, RX read-back, no address
   wraparound, ABI frame, buffer disjointness, hardware semantics).

---

## Verified Applications: Kernels, ARiSCA, Wasm Sandboxing, Kissat 4.0.4, & Bitblaster

Alongside smaller dual-arch systems kernels—RFC 8439 **ChaCha20**
([ChaCha.lean](LeanQbe/T/Examples/ChaCha.lean)), **Curve25519** bignums
([Bignum.lean](LeanQbe/T/Examples/Bignum.lean)), **Union-Find**
([UnionFind.lean](LeanQbe/T/Examples/UnionFind.lean)), and an untrusted-bytes DIMACS + binary
**LRAT** checker ([LratBytes.lean](LeanQbe/T/Examples/LratBytes.lean))—the repository contains
verified dual-arch arithmetic, SAT, and bitvector applications.

### ARiSCA Checker & Wasm-Sandboxed Proof Generation
- **Verified `45`-fn C0 ART Checker:** [ArtCore.lean](LeanQbe/T/Examples/Arisca/ArtCore.lean) and
  [ArtSound.lean](LeanQbe/T/Examples/Arisca/ArtSound.lean) /
  [ArtSoundB.lean](LeanQbe/T/Examples/Arisca/ArtSoundB.lean) verify an algebraic rewriting trace
  (ART v1 / v1.5) checker for unsigned/signed multipliers and `w`-bit AIGER miters (`SPEC_MITER`,
  `1 ≤ w ≤ 128`). [Arisca/Src/Module.lean](LeanQbe/T/Examples/Arisca/Src/Module.lean) implements
  `ariscaModule` (`45` C0 fns, `0` externs, `0` exits; `arisca_check_aig` / `arisca_check_bytes`),
  verified on both ISAs (`688 B` x86-64 / `656 B` AArch64 stack, `≤ std3`, `Mem 64` non-vacuity) in
  [Amd64/Arisca.lean](LeanQbe/T/Amd64/Arisca.lean) and
  [Arm64/Arisca.lean](LeanQbe/T/Arm64/Arisca.lean).
- **Wasm-Sandboxed Certificate Generator:** A freestanding, zero-WASI (`0` imports), acyclic
  C++20 certificate generator (`arisca_certgen_cpp`,
  [WasmGuestFull/build_wasm.py](LeanQbe/T/Examples/Arisca/WasmGuestFull/build_wasm.py):
  `159` raw / `160` normalized Wasm functions) is compiled through `T/Wasm/` and relinked with
  the frozen `45`-fn checker (zero recompilation) into dual-arch `LinkedCert`s
  ([Amd64/AriscaCertWasmFull.lean](LeanQbe/T/Amd64/AriscaCertWasmFull.lean),
  [Arm64/AriscaCertWasmFull.lean](LeanQbe/T/Arm64/AriscaCertWasmFull.lean),
  [WasmFull/Link.lean](LeanQbe/T/Examples/Arisca/WasmFull/Link.lean), `≤ std3`), with live `.so`
  ELF layout verification in
  [test/binary_layout/run_arisca_full.sh](test/binary_layout/run_arisca_full.sh).
  By `wasm_preserves_host_mem`, the untrusted generator cannot corrupt host AIGER or checker state.
  Further Wasm codegen optimizations (preserving strict bounds-checked semantics) are in progress.
- **Multiplier benchmarks** (`619` `64×64` circuits, `60 s`, commit `e361a768`; every
  `ACCEPT` is a verified C0 checker result, `0` bad certificates accepted, negative
  tamper/OOB/OOF suite passes on both ISAs):

  | | AMD EPYC Zen 5 (x86-64) | Arm Neoverse-V2 (AArch64) |
  | :--- | :---: | :---: |
  | Wasm generator + C0 checker | **`528/619`** | **`522/619`**¹ |
  | Native `clang++ -O3` generator + C0 checker | `533/619` | `530/619` |
  | Wasm / native E2E time, mutual solves (`> 1` = slower) | `1.479× W-GM / 1.427× W-AM` | `1.363× W-GM / 1.323× W-AM` |
  | Phase 1 / Phase 2 time, mutual solves (`n = 525`) | `1.244× W-GM / 1.258× W-AM` | — |

  *¹ `13` runs were killed by a host cgroup memory limit; `11` of them also time out on Zen 5.
  Per-instance (`I-GM` / `I-AM`) ratios match the wall ratios within `0.01×`.*
- **Experimental `arisca_wasm_decide` Tactic:**
  [WasmAriscaPilotTactic.lean](LeanQbeTest/T/WasmAriscaPilotTactic.lean) uses `BVExpr` DAG
  reflection (with `Prod` CSE and subtraction fusion) and verified bitblasting
  ([WasmAriscaBVCore.lean](LeanQbeTest/T/WasmAriscaBVCore.lean),
  [WasmAriscaBVBlast.lean](LeanQbeTest/T/WasmAriscaBVBlast.lean),
  [WasmFull/Proof.lean](LeanQbe/T/Examples/Arisca/WasmFull/Proof.lean), `≤ std3`) to invoke
  `libarisca_wasm_full.so` in-process ([WasmAriscaBVFfi.lean](LeanQbeTest/T/WasmAriscaBVFfi.lean)).
  On the 80-problem Part A algebraic bitvector suite
  ([WasmAriscaBenchTest.lean](LeanQbeTest/T/WasmAriscaBenchTest.lean),
  [run_wasm_tactic_bench.py](bench/arisca/run_wasm_tactic_bench.py)), it solves **`80/80` (`100%`)**
  vs. **`56/80`** for `bv_decide` (`PAR-2 1.36 s` vs. `7.86 s` at a `12 s` timeout, all-winsorized
  `0.626× W-GM` / `0.318× W-AM`, solving all **`24/24`** wide 8–64-bit multiplier/MAC cases
  where `bv_decide` fails or times out). *Trust caveat:* mints one per-goal
  axiom (`_leanqbe.arisca_wasm.*`) trusting the native library execution and FFI shim
  ([WasmAriscaFullFfi.c](LeanQbeTest/T/WasmAriscaFullFfi.c)).

### Vibesat Wasm-Sandboxed `XorGauss`
[Vibesat/Proof/XorF2.lean](LeanQbe/T/Examples/Vibesat/Proof/XorF2.lean) verifies pure-Lean GF(2) /
packed `u64`-row Gauss-Jordan elimination (`≤ std3`), paired with a zero-WASI `T/Wasm/` `XorGauss`
oracle (`vibesat_wasm_xorgauss`,
[Vibesat/Src/XorGaussWasm.lean](LeanQbe/T/Examples/Vibesat/Src/XorGaussWasm.lean),
[Vibesat/Src/Full.lean](LeanQbe/T/Examples/Vibesat/Src/Full.lean); host WP/cert proofs in progress).
The C0 host exports level-0 CNF state, runs the sandboxed guest, validates every returned witness
with a read-only checker (`vibesat_verify_vxg1`), and commits only verified clauses. The isolated
Wasm kernel runs within **`2.410× W-GM`** (x86-64) and **`2.040× W-GM`** (Arm Neoverse-V2) of
native C++ while delivering a **`143× W-AM`** end-to-end speedup on XOR-heavy CNF benchmarks over
Kissat alone.

### Verified Dual-Arch Kissat 4.0.4 (`418` C0 Functions)
The pure-C0 Kissat 4.0.4 port (`≤ std3`, `0` externs, `0` exits, `0` P0 soundness bugs across
overlapping call-graph audit) separates specifications (`Kissat/Ref/`: `4` proof-free files;
per-function `Kissat/Spec/` + `Kissat/Proofs/` FrameCalc migration in progress),
solver source (`Kissat/Src/`: `45` files assembling `41` upstream-mirrored modules, `418` fns in
[Src/Full.lean](LeanQbe/T/Examples/Kissat/Src/Full.lean)), UNSAT WP proofs
([Proof/Spec/Solver.lean](LeanQbe/T/Examples/Kissat/Proof/Spec/Solver.lean),
[Proof/Full.lean](LeanQbe/T/Examples/Kissat/Proof/Full.lean),
[Proof/FullNv.lean](LeanQbe/T/Examples/Kissat/Proof/FullNv.lean)), and permanent segmented
dual-arch `LinkedCert`s ([Build/Amd64/Full.lean](LeanQbe/T/Examples/Kissat/Build/Amd64/Full.lean),
[Build/Arm64/Full.lean](LeanQbe/T/Examples/Kissat/Build/Arm64/Full.lean), `≤ 2,048 B` stack),
lifted to layout-polymorphic machine-code UNSAT theorems in
[Amd64/KissatFidelityParam.lean](LeanQbe/T/Amd64/KissatFidelityParam.lean) and
[Arm64/KissatFidelityParam.lean](LeanQbe/T/Arm64/KissatFidelityParam.lean).

| Solver Track | Entry Point | Soundness Scope | Verification Level |
| :--- | :--- | :--- | :--- |
| **Kissat 4.0.4 (`KissatFidelity`)** | `kissat_solve_bytes` (`418` fns) | UNSAT (`XPost := False`) + framing + `Mem 64` non-vacuity (SAT checked at runtime) | `41`-module WP + segmented dual-arch `LinkedCert`s + machine-code UNSAT theorems |
| **Minimal CDCL (`KissatPlain`)** | `kissat_solve_bytes` | **Dual SAT + UNSAT** + framing + concrete SAT/UNSAT non-vacuity (`2,048 B`) | Dual-arch `LinkedCert`s (`plainCert`) with concrete execution witnesses |
| **Simplified-CNF Exporter (`ExportCnf`)** | `kissat_simplify_export_bytes` | DIMACS parse round-trip + UNSAT preservation + `Mem 64` non-vacuity | Source/IR `ModuleOk` + WP proofs, legal across x86-64 & AArch64 |

```bash
# Build native KissatPlain / KissatFidelity binaries (also supports --arch arm64)
timeout 600 bash bench/kissat/build_solver.sh --module Plain
timeout 600 bash bench/kissat/build_solver.sh --module KissatFidelity --allow-uncertified

# Run solver verification suites or extract standalone C99 source
timeout 600 bash test/kissat/run.sh && timeout 600 bash test/kissat/test_cli_solver.sh
python3 bench/kissat/extract_c0_direct.py --target fidelity --out /tmp/kissat_c0.c
```

### Verified Bitblaster & Experimental `bv_decide_qbe`
- **Verified Bitblaster & Modular Certs (`64` C0 fns, `32` `BVP1` opcodes):**
  [Bitblast/Src/Full.lean](LeanQbe/T/Examples/Bitblast/Src/Full.lean) and
  [Bitblast/Proof/Full.lean](LeanQbe/T/Examples/Bitblast/Proof/Full.lean) verify `bv_solve_bytes`
  against Lean's `Std.Tactic.BVDecide.BVLogicalExpr.Unsat` (`≤ std3`), with an in-Lean interpreter
  bridge in [BvDecideBridge.lean](LeanQbe/T/Examples/BvDecideBridge.lean). Two modular dual-arch
  `LinkedCert`s compose without recompiling Kissat or ARiSCA:
  - **`kbCert` (`Kissat + Bitblast`, `482` fns):**
    [Amd64/BitblastPlanFidelity.lean](LeanQbe/T/Amd64/BitblastPlanFidelity.lean) and
    [Arm64/BitblastPlanFidelity.lean](LeanQbe/T/Arm64/BitblastPlanFidelity.lean), with
    kernel-proved emission equality (`kb_emit_eq`) tying emitted assembly directly to `kbCert`.
  - **`baCert` (`Bitblast + ARiSCA`, `114` fns):**
    [Amd64/BitblastAriscaCert.lean](LeanQbe/T/Amd64/BitblastAriscaCert.lean) and
    [Arm64/BitblastAriscaCert.lean](LeanQbe/T/Arm64/BitblastAriscaCert.lean), with
    kernel-proved emission equality (`ba_emit_eq`).
  - **Live `.so` ELF layout audit:** [so_layout_audit.sh](bv_decide_qbe/scripts/so_layout_audit.sh)
    runs `binary_layout_{x64,arm64}!` on compiled `libkissat_qbe.so` to discharge host-specific
    UNSAT soundness (`≤ std3`), and checks that its `.text` is byte-identical to `llvm-mc`
    assembling the printed `.s` (an out-of-band cross-check).
- **Experimental `bv_decide_qbe` Tactic:** Separate Lake package (`bv_decide_qbe/`) running
  `bv_solve_bytes` + full Kissat in-process via
  [BvDecideQbePlugin.lean](bv_decide_qbe/BvDecideQbePlugin.lean) (plus zero-new-trust `bv_cut_qbe`),
  supporting `upstream` and `enhanced` presets (nested `*` AC normalization in
  [AC.lean](bv_decide_qbe/BvDecideQbe/Normalize/AC.lean), simulation pre-checks, batched UF +
  McCarthy array ROW CEGAR in [Cegar.lean](bv_decide_qbe/BvDecideQbe/Cegar.lean)). Across Lean 4's
  `59` applicable upstream `bv_decide` tests
  ([run_upstream_suite.py](bv_decide_qbe/scripts/run_upstream_suite.py)), it passes **`59/59`** in
  both presets (`.upstream`: **`0.881× W-GM / 0.914× W-AM`**, `.enhanced`: **`0.894× W-GM /
  0.882× W-AM`** vs. upstream `bv_decide`).
- **Build without a host assembler:** The solver objects are written by the verified
  assemblers' `EmitElf`, packed by [Ar.lean](LeanQbe/T/Asm/Ar.lean), and linked by Lean's bundled
  toolchain. No host `cc`, GNU `as`, or host `ar` is used, and no `.s` files are produced. FFI
  bindings are header-free `@[extern c inline]` stubs compiled by Lean's bundled `clang`
  ([FFI.lean](bv_decide_qbe/BvDecideQbe/FFI.lean),
  [AriscaFFI.lean](bv_decide_qbe/BvDecideQbe/AriscaFFI.lean),
  [JitRaw.lean](bv_decide_qbe/BvDecideQbe/JitRaw.lean)); there are zero C FFI shim files in
  `bv_decide_qbe/c/`.
- **Opt-in JIT backend:** `bv_decide_qbe (config := { backend := .jit })` or
  `set_option bv_decide_qbe.backend "jit"` maps the relocation-free solver object into a cached
  W^X region ([JitRuntime.lean](bv_decide_qbe/BvDecideQbe/JitRuntime.lean)) instead of calling
  the linked library (`.aot`, the default). Results match `.aot` exactly on the parity tests
  ([JitE2ETest.lean](bv_decide_qbe/BvDecideQbeTest/JitE2ETest.lean)). Live-tested on x86-64
  Linux; the AArch64 Linux and macOS paths compile and have been reviewed by source inspection
  but not yet run.
- **Trust caveat:** The kernel does not re-run the solver. On UNSAT,
  [Prover.lean](bv_decide_qbe/BvDecideQbe/Prover.lean) emits one per-goal axiom
  (`_leanqbe.bv_solve.ax`); on SAT, zero axioms are emitted. Byte packing is kernel-proved
  (`≤ std3`) in [FFIProof.lean](bv_decide_qbe/BvDecideQbe/FFIProof.lean), and raw FFI calls are
  `private` in [FFI.lean](bv_decide_qbe/BvDecideQbe/FFI.lean) (guarding against accidental misuse,
  not adversarial meta code). Proofs using `bv_decide_qbe` trust the inline-C FFI stubs compiled
  by Lean's bundled `clang`/linker, native execution (for `.jit`, also the runtime's mapping and
  the `JitBridge` loader obligations), meta-level axiom `Expr` construction, build provenance of
  the solver objects, the host OS, and upstream reflection.

### Intel XED Datafile Specification (`v2026.08.23`)
The Intel XED datafiles are vendored unmodified under
[third_party/xed-v2026.08.23/](third_party/xed-v2026.08.23/README.md) (Apache-2.0, SHA-256
manifest). [Xed/Spec.lean](LeanQbe/T/Examples/Xed/Spec.lean) parses all `28` files with proved
parse/print round-trips. [Xed/Db.lean](LeanQbe/T/Examples/Xed/Db.lean) lowers them to an
`11,018`-form decode database and defines declarative decoding (`XedDb.Decodes`, in
[Db/Semantics.lean](LeanQbe/T/Examples/Xed/Db/Semantics.lean)) with determinism, prefix-freedom,
and a computable decoder proved sound and complete (`≤ std3`). Tests run `19` kernel-`rfl`
checks (`16` decodes across legacy, REX, `0F`, ModRM/SIB/RIP-relative, branches, and VEX plus
`3` shard well-formedness checks) over three small DB shards
([XedDbD1KernelTest.lean](LeanQbeTest/T/XedDbD1KernelTest.lean)) and execute the decoder on the
full `11,018`-form database in an IO test ([XedDbD1Test.lean](LeanQbeTest/T/XedDbD1Test.lean)).
This specification is **not yet** connected to the x86-64 assembler or to `Kraken.X64` (see Work
in Progress).

### Dual-Architecture Performance Comparison

We compare four statically linked **Clang 21 (`-O3`)** pipelines on dedicated **x86-64** (AMD EPYC
Zen 5) and **AArch64** (Arm Neoverse-V2) servers across the full **`76,239`-CNF** archive (`@15 s`,
`609,912` trials, `0` OOMs, `0` within- or cross-ISA disagreements, `0` C0 conflict diffs across
`418` C0 functions, commit `e618f7d0`): **`C1`** (upstream C Kissat 4.0.4), **`C0-direct`** (our C0
extracted to C99 with `-fwrapv -fno-strict-aliasing`), **`C3b`** (identical lowered `LeanQbe.T` IR
via `clang++ -O3`), and **`C4`** (`LeanQbe.T` verified backend).

![Verified Kissat Dual-Architecture 4-Way Survival Curves — Full Archive (N = 76,239)](img/kissat_dual_arch_survival_76239.svg)

| Architecture & Suite (`e618f7d0`, `@15 s`) | Pipeline | Solved (`%`) | SAT / UNSAT | PAR-2 | vs. `C3b` (`W-GM / W-AM`) | vs. `C0-direct` (`W-GM / W-AM`) | vs. `C1` (`W-GM / W-AM`) | Solver `.text` |
| :--- | :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| **x86-64** (AMD EPYC Zen 5)<br>Full Archive (`N = 76,239`) | **`C1`** (`clang -O3`) | `63,335` (`83.07%`) | `55,927 / 7,408` | `5.403 s` | — | — | `1.0000× W-GM / 1.0000× W-AM` | — |
| | **`C0-direct`** (`clang -O3`) | `63,117` (`82.79%`) | `55,775 / 7,342` | `5.474 s` | `0.9736× W-GM / 0.9668× W-AM` | `1.0000× W-GM / 1.0000× W-AM` | `0.9968× W-GM / 1.0584× W-AM` | `329.1 KB` |
| | **`C3b`** (IR → `clang++ -O3`) | `63,065` (`82.72%`) | `55,743 / 7,322` | `5.495 s` | `1.0000× W-GM / 1.0000× W-AM` | `1.0272× W-GM / 1.0344× W-AM` | `1.0235× W-GM / 1.0864× W-AM` | `279.8 KB` |
| | **`C4`** (`LeanQbe.T` x86-64) | **`63,067`** (`82.72%`) | `55,742 / 7,325` | `5.496 s` | **`1.0049× W-GM / 1.0041× W-AM`** | **`1.0323× W-GM / 1.0389× W-AM`** | **`1.0287× W-GM / 1.0933× W-AM`** | `359.3 KB` |
| **AArch64** (Arm Neoverse-V2)<br>Full Archive (`N = 76,239`) | **`C1`** (`clang -O3`) | `62,921` (`82.53%`) | `55,654 / 7,267` | `5.537 s` | — | — | `1.0000× W-GM / 1.0000× W-AM` | — |
| | **`C0-direct`** (`clang -O3`) | `62,974` (`82.60%`) | `55,691 / 7,283` | `5.521 s` | `0.9647× W-GM / 0.9138× W-AM` | `1.0000× W-GM / 1.0000× W-AM` | `0.9731× W-GM / 0.9929× W-AM` | `329.8 KB` |
| | **`C3b`** (IR → `clang++ -O3`) | `62,791` (`82.36%`) | `55,561 / 7,230` | `5.585 s` | `1.0000× W-GM / 1.0000× W-AM` | `1.0366× W-GM / 1.0944× W-AM` | `1.0073× W-GM / 1.0608× W-AM` | `238.1 KB` |
| | **`C4`** (`LeanQbe.T` AArch64) | **`62,888`** (`82.49%`) | `55,635 / 7,253` | **`5.551 s`** | **`0.9852× W-GM / 0.9550× W-AM`** | **`1.0213× W-GM / 1.0446× W-AM`** | **`0.9935× W-GM / 1.0309× W-AM`** | `313.8 KB` |

*Metrics: PAR-2 scores timeouts at twice the timeout (`30 s` for `@15 s`); **W-GM** is the geometric
mean of per-instance wall-time ratios on commonly solved instances (`20 ms` floor), and **W-AM** is
the total wall-time ratio (lower is faster). Raw datasets live on `refs/heads/artifacts` under
`bench/results/` ([plot_dual_arch_survival.py](bench/kissat/plot_dual_arch_survival.py),
[run_4way_stage1.py](bench/kissat/run_4way_stage1.py)).*

- **Verified backend (`C4` vs. `C3b`):** On identical IR across `76,239` instances, `C4` beats
  `clang++ -O3` on Arm Neoverse-V2 (`0.9852× W-GM / 0.9550× W-AM`, `+97` solved, `4.8%` smaller
  `.text` than `C0-direct`) and tracks within `0.5%` on x86-64 (`1.0049× W-GM / 1.0041× W-AM`). On
  the companion `1,207`-CNF `@30 s` curated Suite A
  ([kissat_dual_arch_survival.svg](img/kissat_dual_arch_survival.svg)), `C4 / C3b` is
  `1.0089× W-GM / 1.0062× W-AM` (x86-64) and `0.9631× W-GM / 0.9479× W-AM` (Arm Neoverse-V2).
- **Vs. `C0-direct` and upstream `C1`:** `C0-direct` stays `2–4.5%` ahead (`C4 / C0-direct =
  1.0323× W-GM / 1.0389× W-AM` x86-64, `1.0213× W-GM / 1.0446× W-AM` Arm Neoverse-V2) from
  pre-lowering C optimizations; `C4`, `C3b`, and `C0-direct` have `0` conflict diffs. Vs. `C1`,
  `C4` beats upstream `clang -O3` on Arm Neoverse-V2 `W-GM` (`0.9935× W-GM / 1.0309× W-AM`) and
  tracks within `1.0287× W-GM / 1.0933× W-AM` on AMD EPYC Zen 5 (gaining `+117` x86-64 and `+142`
  AArch64 solved instances over the earlier `123cf315` baseline).
- **Harder instances & outliers:** On the `25,935` non-SATLIB instances, `C4 / C1` is
  `1.0766× W-GM / 1.1122× W-AM` (x86-64) and `1.0368× W-GM / 1.0426× W-AM` (Arm Neoverse-V2). The
  largest backend gap remains `gbd_untracked` (`C4 / C3b = 1.0523× W-GM / 1.0326× W-AM` x86-64,
  `1.0377× W-GM / 1.0213× W-AM` Arm Neoverse-V2), dominated by large `station-repacking` inputs
  where **`93.8%`** of wall time is spent in bounded variable addition (**BVA**), and inner-loop
  stack spills in `full_propagate_ignore_hot` on x86-64 (`52.1%` of Stage-1 samples).

### Trusted Computing Base (TCB), ISA Validation, & Binary Layouts

- **Proved inside Lean (`≤ std3`):** C0 SSA well-formedness, WP correctness, SSA optimization,
  spilling, rega, instruction selection, pure-Lean assembly/encoding (`LowerSound`,
  `LayoutBridge`, `JitBridge`), certificate linking, Wasm SFI isolation
  (`wasm_preserves_host_mem`), Kissat UNSAT soundness (`SAT + UNSAT` for `KissatPlain`), ARiSCA
  equivalence, bitblaster UNSAT soundness, and concrete `Mem 64` non-vacuity witnesses.
- **Layout polymorphism & real `.so` binary layouts:** Machine-code soundness theorems are
  **layout-polymorphic over arbitrary `Kraken.Host`**; the 4-byte uniform layout
  (`x64UniformLayout` / `armUniformLayout`) is used only as a concrete in-Lean non-vacuity witness.
  `binary_layout_{x64,arm64}!` ([BinaryLayout.lean](LeanQbe/T/BinaryLayout.lean),
  [BinaryLayoutElab.lean](LeanQbe/T/BinaryLayoutElab.lean),
  [MainCertBinaryHost.lean](LeanQbe/T/MainCertBinaryHost.lean)) verifies those same theorems over
  real compiled `.so` ELF `.text` layouts (audited in `test/binary_layout/` and
  [so_layout_audit.sh](bv_decide_qbe/scripts/so_layout_audit.sh) with byte-exact `.text` /
  mnemonic cross-checks, `≤ std3`).
- **Kraken ISA differential validation:** `Kraken.X64` and `Kraken.AArch64` are hand-written
  semantics outside the Lean kernel, differentially validated by
  [test/kraken_isa/run.sh](test/kraken_isa/run.sh) ([README](test/kraken_isa/README.md)):
  **`80,979`** dual-arch Tier-1 instruction sequences (`0` semantic divergences vs. native x86-64
  hardware / `qemu-aarch64`), **`291`** Intel SDM probes, **`4,669`** Lean AST print/parse
  round-trips, and **`38/38`** GNU `as` vs. `llvm-mc` encoding parity checks. Differential testing
  is not a formal proof against Intel/Arm architectural specs. The Intel XED specification work
  (above) is a first step toward a formal, datafile-backed x86-64 decoding relation.
- **Remaining TCB & boundaries:** Untrusted C0-to-SSA lowering and out-of-kernel `LCNF` extraction
  (floats external, `lcnf_panic` unmodeled); on the `.s` path, assembly printing (`.p2align`
  padding) and the host assembler; on the `--emit=obj` / `bv_decide_qbe` path, the assembler's
  own decoder as the reference for encoded bytes, plus relocation resolution by the linker; in
  all cases the linker and OS loader. Also trusted: flat `Mem 64` vs. OS VM/signals/`RLIMIT_STACK`
  (proved stack bounds: `≤ 2,048 B` Kissat, `688 B`/`656 B` ARiSCA, `≤ 272 B` `LCNF` runtime); the
  thin C CLI ([kissat_cli.c](bench/kissat/kissat_cli.c)), the `bv_decide_qbe` inline-C FFI stubs
  compiled by Lean's bundled `clang`, the `arisca_wasm_decide` FFI helper
  ([WasmAriscaFullFfi.c](LeanQbeTest/T/WasmAriscaFullFfi.c)), and the JIT loader obligations
  (O1–O6); uncertified emission flags; `parseDimacs` / `parseAig` format specs; and runtime-only
  SAT checking for full-fidelity Kissat ([kissat_verify.h](test/kissat/kissat_verify.h)).

---

## Work in Progress

### Stage-0 Bootstrapping (`LeanQbeBootstrap0`)
[Mod0.lean](LeanQbe/T/Bootstrap0/Mod0.lean), [Cert.lean](LeanQbe/T/Bootstrap0/Cert.lean), and
[Sound0.lean](LeanQbe/T/Bootstrap0/Sound0.lean) compile a Lean-extracted Stage-0 compiler
(`leanqbe0Compile`) with `LeanQbe.T`, yielding a syntactic SysV x86-64 `LinkedCert`
(`leanqbe0LinkedCert`, `≤ 1,136 B` stack, linked onto `rtC0CoreCert` with `lcnf_panic` exit) plus
separate scalar soundness, codec, and printer checks
([Bootstrap0Audit.lean](LeanQbeBootstrap0Test/Bootstrap0Audit.lean)). Extraction is out-of-kernel
and no self-hosted semantic fixpoint is proved.

### Intel XED ↔ x86-64 Assembler Bridge (`A0-XED`)
Instantiating the assembler's `DecodeRel` (in `LayoutBridge` / `JitBridge`) with `XedDb.Decodes`
and a planned `XedMatchesKraken` bridge (not yet implemented), so that assembled x86-64 bytes are
checked against Intel's decoder tables instead of only our own decoder. Later XED phases (encoder
tables, operand semantics) are planned.

### Kissat Per-Function Specifications
Migrating the Kissat proofs onto per-function specification and proof modules (`Kissat/Spec/`,
`148` files; `Kissat/Proofs/`, `79` files) built with `FrameCalc`; the existing `ModuleOk` and
`LinkedCert` results are unchanged.

---

## Verification & Audit Index

| Workstream | Core Modules | Audit & Parity Files (Core / x86-64 / AArch64) |
| :--- | :--- | :--- |
| **Compiler Core & Linking** | [Main.lean](LeanQbe/T/Main.lean), [MainCertCore.lean](LeanQbe/T/MainCertCore.lean), [MainCertSeg.lean](LeanQbe/T/MainCertSeg.lean), [LinkScc.lean](LeanQbe/T/LinkScc.lean) | [CompilerAuditSpec.lean](LeanQbeTest/T/CompilerAuditSpec.lean) / [CompilerAuditX64.lean](LeanQbeTest/T/CompilerAuditX64.lean) / [CompilerAuditArm64.lean](LeanQbeTest/T/CompilerAuditArm64.lean) |
| **Flat-IR & Binary Layouts** | [MainFlat.lean](LeanQbe/T/MainFlat.lean), [BinaryLayout.lean](LeanQbe/T/BinaryLayout.lean), [BinaryLayoutElab.lean](LeanQbe/T/BinaryLayoutElab.lean), [MainCertBinaryHost.lean](LeanQbe/T/MainCertBinaryHost.lean) | [MainFlatParityTest.lean](LeanQbeTest/T/MainFlatParityTest.lean), [MainFlatParityArm64Test.lean](LeanQbeTest/T/MainFlatParityArm64Test.lean), [BinaryLayoutTest.lean](LeanQbeTest/T/BinaryLayoutTest.lean) |
| **Verified Assemblers, ELF & JIT** | [Amd64/Asm/LayoutBridge.lean](LeanQbe/T/Amd64/Asm/LayoutBridge.lean), [Arm64/Asm/LayoutBridge.lean](LeanQbe/T/Arm64/Asm/LayoutBridge.lean), [Asm/Elf64.lean](LeanQbe/T/Asm/Elf64.lean), [Asm/Ar.lean](LeanQbe/T/Asm/Ar.lean), [Asm/JitImage.lean](LeanQbe/T/Asm/JitImage.lean), [Amd64/Asm/JitBridge.lean](LeanQbe/T/Amd64/Asm/JitBridge.lean), [Arm64/Asm/JitBridge.lean](LeanQbe/T/Arm64/Asm/JitBridge.lean) | [ObjEmitDiffTest.lean](LeanQbeTest/T/ObjEmitDiffTest.lean), [JitImageTest.lean](LeanQbeTest/T/JitImageTest.lean) / [Amd64AsmM1Test.lean](LeanQbeTest/T/Amd64AsmM1Test.lean), [Amd64LayoutBridgeTest.lean](LeanQbeTest/T/Amd64LayoutBridgeTest.lean), [JitBridgeX64Test.lean](LeanQbeTest/T/JitBridgeX64Test.lean), [ObjEmitDiffX64Test.lean](LeanQbeTest/T/ObjEmitDiffX64Test.lean) / [Arm64AsmM1Test.lean](LeanQbeTest/T/Arm64AsmM1Test.lean), [Arm64LayoutBridgeTest.lean](LeanQbeTest/T/Arm64LayoutBridgeTest.lean), [JitBridgeArm64Test.lean](LeanQbeTest/T/JitBridgeArm64Test.lean), [ObjEmitDiffArm64Test.lean](LeanQbeTest/T/ObjEmitDiffArm64Test.lean) |
| **Kraken ISA Validation** | [test/kraken_isa/README.md](test/kraken_isa/README.md), [test/kraken_isa/run.sh](test/kraken_isa/run.sh) | [KrakenIsaRoundTripX64Test.lean](LeanQbeTest/T/KrakenIsaRoundTripX64Test.lean) / [KrakenIsaRoundTripArm64Test.lean](LeanQbeTest/T/KrakenIsaRoundTripArm64Test.lean) |
| **Intel XED `v2026.08.23`** | [Xed/Spec.lean](LeanQbe/T/Examples/Xed/Spec.lean), [Xed/Db.lean](LeanQbe/T/Examples/Xed/Db.lean), [Db/Semantics.lean](LeanQbe/T/Examples/Xed/Db/Semantics.lean) | [XedSpecD0Test.lean](LeanQbeTest/T/XedSpecD0Test.lean), [XedDbD1Test.lean](LeanQbeTest/T/XedDbD1Test.lean), [XedDbD1KernelTest.lean](LeanQbeTest/T/XedDbD1KernelTest.lean) |
| **Bedrock2 & XCAP Interop** | [CfgRecovery.lean](LeanQbe/T/Unified/CfgRecovery.lean), [Xcap/Bridge.lean](LeanQbe/T/Xcap/Bridge.lean) | [BedrockCfgRecoveryTest.lean](LeanQbeTest/T/BedrockCfgRecoveryTest.lean), [XcapBridgeTest.lean](LeanQbeTest/T/XcapBridgeTest.lean) / [XcapBridgeX64Test.lean](LeanQbeTest/T/XcapBridgeX64Test.lean) / [XcapBridgeArm64Test.lean](LeanQbeTest/T/XcapBridgeArm64Test.lean) |
| **C0 Frontend & Extensions** | [Frontend/C0.lean](LeanQbe/T/Frontend/C0.lean), [C0Step.lean](LeanQbe/T/Logic/C0Step.lean), [SlabLayout.lean](LeanQbe/T/Logic/SlabLayout.lean), [FrameCalc.lean](LeanQbe/T/Logic/FrameCalc.lean), [Template/Elab.lean](LeanQbe/T/Frontend/C0/Template/Elab.lean) | [C0LogicAudit.lean](LeanQbeTest/T/C0LogicAudit.lean), [C0ProtoLayoutBytesTest.lean](LeanQbeTest/T/C0ProtoLayoutBytesTest.lean), [C0ProtoTemplatesTest.lean](LeanQbeTest/T/C0ProtoTemplatesTest.lean) / [C0ProtoTemplatesX64Test.lean](LeanQbeTest/T/C0ProtoTemplatesX64Test.lean) / [C0ProtoTemplatesArm64Test.lean](LeanQbeTest/T/C0ProtoTemplatesArm64Test.lean) |
| **Lean `LCNF` Runtime, E2E, & FFI** | [LcnfC0Full.lean](LeanQbe/T/LeanLCNF/LcnfC0Full.lean), [Sem/Perceus.lean](LeanQbe/T/LeanLCNF/Sem/Perceus.lean), [Sem/E2E.lean](LeanQbe/T/LeanLCNF/Sem/E2E.lean), [LcnfC0Ffi.lean](LeanQbe/T/LeanLCNF/LcnfC0Ffi.lean) | [LcnfAudit.lean](LeanQbeTest/T/LcnfAudit.lean), [LcnfE2EDemos.lean](LeanQbeTest/T/LcnfE2EDemos.lean) / [LcnfC0FullCertTest.lean](LeanQbeTest/T/LcnfC0FullCertTest.lean), [LcnfE2ECertX64.lean](LeanQbeTest/T/LcnfE2ECertX64.lean), [LcnfC0FfiPilotCertX64.lean](LeanQbeTest/T/LcnfC0FfiPilotCertX64.lean) / [LcnfC0FullCertArm64Test.lean](LeanQbeTest/T/LcnfC0FullCertArm64Test.lean), [LcnfE2ECertArm64.lean](LeanQbeTest/T/LcnfE2ECertArm64.lean), [LcnfC0FfiPilotCertArm64.lean](LeanQbeTest/T/LcnfC0FfiPilotCertArm64.lean) |
| **ChaCha20, Curve25519, UF, LRAT** | [ChaCha.lean](LeanQbe/T/Examples/ChaCha.lean), [Bignum.lean](LeanQbe/T/Examples/Bignum.lean), [UnionFind.lean](LeanQbe/T/Examples/UnionFind.lean), [LratBytes.lean](LeanQbe/T/Examples/LratBytes.lean) | [WorkloadsAuditSpec.lean](LeanQbeTest/T/WorkloadsAuditSpec.lean) / [WorkloadsAuditX64.lean](LeanQbeTest/T/WorkloadsAuditX64.lean) / [WorkloadsAuditArm64.lean](LeanQbeTest/T/WorkloadsAuditArm64.lean); [LratAuditSpec.lean](LeanQbeTest/T/LratAuditSpec.lean) / [LratAuditX64.lean](LeanQbeTest/T/LratAuditX64.lean) / [LratAuditArm64.lean](LeanQbeTest/T/LratAuditArm64.lean) |
| **WebAssembly SFI Sandbox** | [Wasm/Safety.lean](LeanQbe/T/Wasm/Safety.lean), [Wasm/BulkSafety.lean](LeanQbe/T/Wasm/BulkSafety.lean), [Wasm/Normalize.lean](LeanQbe/T/Wasm/Normalize.lean) | [WasmSpecM1Test.lean](LeanQbeTest/T/WasmSpecM1Test.lean), [WasmAuditSpec.lean](LeanQbeTest/T/WasmAuditSpec.lean) / [WasmAuditX64.lean](LeanQbeTest/T/WasmAuditX64.lean) / [WasmAuditArm64.lean](LeanQbeTest/T/WasmAuditArm64.lean) |
| **ARiSCA & Wasm-ARiSCA** | [Arisca/Src/Module.lean](LeanQbe/T/Examples/Arisca/Src/Module.lean), [Arisca/Proof/Full.lean](LeanQbe/T/Examples/Arisca/Proof/Full.lean), [WasmFull/Link.lean](LeanQbe/T/Examples/Arisca/WasmFull/Link.lean), [Amd64/AriscaCertWasmFull.lean](LeanQbe/T/Amd64/AriscaCertWasmFull.lean), [Arm64/AriscaCertWasmFull.lean](LeanQbe/T/Arm64/AriscaCertWasmFull.lean) | [AriscaTest.lean](LeanQbeTest/T/AriscaTest.lean), [WasmAriscaFullAuditSpec.lean](LeanQbeTest/T/WasmAriscaFullAuditSpec.lean), [WasmAriscaPilotTacticTest.lean](LeanQbeTest/T/WasmAriscaPilotTacticTest.lean), [WasmAriscaBenchTest.lean](LeanQbeTest/T/WasmAriscaBenchTest.lean) / [AriscaCertX64Test.lean](LeanQbeTest/T/AriscaCertX64Test.lean), [WasmAriscaFullAuditX64.lean](LeanQbeTest/T/WasmAriscaFullAuditX64.lean), [WasmAriscaFullCompileGuardX64.lean](LeanQbeTest/T/WasmAriscaFullCompileGuardX64.lean) / [AriscaCertArm64Test.lean](LeanQbeTest/T/AriscaCertArm64Test.lean), [WasmAriscaFullAuditArm64.lean](LeanQbeTest/T/WasmAriscaFullAuditArm64.lean), [WasmAriscaFullCompileGuardArm64.lean](LeanQbeTest/T/WasmAriscaFullCompileGuardArm64.lean) |
| **Vibesat `XorF2` & Wasm `XorGauss`** | [Vibesat/Proof/XorF2.lean](LeanQbe/T/Examples/Vibesat/Proof/XorF2.lean), [Vibesat/Src/XorGaussWasm.lean](LeanQbe/T/Examples/Vibesat/Src/XorGaussWasm.lean), [Vibesat/Src/Full.lean](LeanQbe/T/Examples/Vibesat/Src/Full.lean) | [WasmVibesatPilotTest.lean](LeanQbeTest/T/WasmVibesatPilotTest.lean) / [WasmVibesatPilotX64Test.lean](LeanQbeTest/T/WasmVibesatPilotX64Test.lean) / [WasmVibesatPilotArm64Test.lean](LeanQbeTest/T/WasmVibesatPilotArm64Test.lean) |
| **Kissat 4.0.4, `Plain`, `ExportCnf`** | [Src/Full.lean](LeanQbe/T/Examples/Kissat/Src/Full.lean), [Proof/Full.lean](LeanQbe/T/Examples/Kissat/Proof/Full.lean), [Build/Amd64/Full.lean](LeanQbe/T/Examples/Kissat/Build/Amd64/Full.lean), [Build/Arm64/Full.lean](LeanQbe/T/Examples/Kissat/Build/Arm64/Full.lean), [Plain.lean](LeanQbe/T/Examples/Kissat/Plain.lean), [ExportCnfEntry.lean](LeanQbe/T/Examples/Kissat/ExportCnfEntry.lean) | [KissatSrcPostludeTest.lean](LeanQbeTest/T/KissatSrcPostludeTest.lean), [ExportCnfEntryTest.lean](LeanQbeTest/T/ExportCnfEntryTest.lean) / [KissatFidelityParamAuditX64.lean](LeanQbeTest/T/KissatFidelityParamAuditX64.lean), [KissatPlainAuditX64.lean](LeanQbeTest/T/KissatPlainAuditX64.lean) / [KissatFidelityParamAuditArm64.lean](LeanQbeTest/T/KissatFidelityParamAuditArm64.lean), [KissatPlainAuditArm64.lean](LeanQbeTest/T/KissatPlainAuditArm64.lean) |
| **Bitblaster, `kbCert`, `baCert`** | [Bitblast/Src/Full.lean](LeanQbe/T/Examples/Bitblast/Src/Full.lean), [Bitblast/Proof/Full.lean](LeanQbe/T/Examples/Bitblast/Proof/Full.lean), [Amd64/BitblastPlanFidelity.lean](LeanQbe/T/Amd64/BitblastPlanFidelity.lean), [Arm64/BitblastPlanFidelity.lean](LeanQbe/T/Arm64/BitblastPlanFidelity.lean), [Amd64/BitblastAriscaCert.lean](LeanQbe/T/Amd64/BitblastAriscaCert.lean), [Arm64/BitblastAriscaCert.lean](LeanQbe/T/Arm64/BitblastAriscaCert.lean) | [BitblastProofTest.lean](LeanQbeTest/T/BitblastProofTest.lean), [BvDecideBridgeTest.lean](LeanQbeTest/T/BvDecideBridgeTest.lean) / [BitblastPlanFidelityAuditX64.lean](LeanQbeTest/T/BitblastPlanFidelityAuditX64.lean), [BitblastCertX64.lean](LeanQbeTest/T/BitblastCertX64.lean) / [BitblastPlanFidelityAuditArm64.lean](LeanQbeTest/T/BitblastPlanFidelityAuditArm64.lean), [BitblastCertArm64.lean](LeanQbeTest/T/BitblastCertArm64.lean) |
| **`bv_decide_qbe` (experimental)** | [BvDecideQbePlugin.lean](bv_decide_qbe/BvDecideQbePlugin.lean), [Prover.lean](bv_decide_qbe/BvDecideQbe/Prover.lean), [FFI.lean](bv_decide_qbe/BvDecideQbe/FFI.lean), [FFIProof.lean](bv_decide_qbe/BvDecideQbe/FFIProof.lean), [JitRuntime.lean](bv_decide_qbe/BvDecideQbe/JitRuntime.lean) | [check.sh](bv_decide_qbe/scripts/check.sh), [so_layout_audit.sh](bv_decide_qbe/scripts/so_layout_audit.sh), [run_upstream_suite.py](bv_decide_qbe/scripts/run_upstream_suite.py), [JitE2ETest.lean](bv_decide_qbe/BvDecideQbeTest/JitE2ETest.lean), [JitEvalTest.lean](bv_decide_qbe/BvDecideQbeTest/JitEvalTest.lean) |
| **Stage-0 Bootstrap (WIP)** | [Mod0.lean](LeanQbe/T/Bootstrap0/Mod0.lean), [Cert.lean](LeanQbe/T/Bootstrap0/Cert.lean), [Sound0.lean](LeanQbe/T/Bootstrap0/Sound0.lean) | [Bootstrap0Audit.lean](LeanQbeBootstrap0Test/Bootstrap0Audit.lean), [Sound0Test.lean](LeanQbeBootstrap0Test/Sound0Test.lean) |

### Native Differential & Layout Test Suites

| Suite | Coverage |
| :--- | :--- |
| [test/run.sh](test/run.sh) & [test/arm64/run.sh](test/arm64/run.sh) | Core x86-64 / AArch64 (`qemu-aarch64`) binaries, `PrintQbe`, and C0/Kissat integration |
| [test/kraken_isa/run.sh](test/kraken_isa/run.sh) | Dual-arch Kraken ISA differential suite (`80,979` sequences, SDM probes, GAS vs. `llvm-mc`, Lean round-trips) |
| [test/binary_layout/run.sh](test/binary_layout/run.sh), [run_arisca_full.sh](test/binary_layout/run_arisca_full.sh), [so_layout_audit.sh](bv_decide_qbe/scripts/so_layout_audit.sh) | Real `.so` ELF `.text` `binary_layout_{x64,arm64}!` proofs and byte-exact `.text` / mnemonic parity |
| [test/wasm_spec/run_wast_diff.py](test/wasm_spec/run_wast_diff.py) | Differential `.wast` conformance of `T/Wasm` vs. Node.js V8 (x86-64, `5` curated suites; `311` PASS / `0` FAIL, `108/108` opcodes; `7` divergences tracked in [xfail_baseline.json](test/wasm_spec/xfail_baseline.json)) |
| [bv_decide_qbe/scripts/check.sh](bv_decide_qbe/scripts/check.sh) | `bv_decide_qbe` build without a host assembler, `.o`/`.a`/`.so` `.text` parity, FFI, JIT, and tactic tests |
| [test/c0/run.sh](test/c0/run.sh), [test/cpp/run.sh](test/cpp/run.sh), [test/lcnf/run.sh](test/lcnf/run.sh), [test/lcnf/run_c0rt.sh](test/lcnf/run_c0rt.sh) | C0 host-C diffs, C++20 ASan/UBSan checks, and `LeanLCNF` native execution (including `rtC0CoreMod`) |
| [test/t_bignum/run.sh](test/t_bignum/run.sh), [test/t_chacha/run.sh](test/t_chacha/run.sh), [test/t_lrat/run.sh](test/t_lrat/run.sh), [test/t_qbe/run.sh](test/t_qbe/run.sh) | Differential tests for Curve25519, ChaCha20, `lrat_check_bytes`, and QBE IL emission |
| [test/kissat/run.sh](test/kissat/run.sh), [test/kissat/test_cli_solver.sh](test/kissat/test_cli_solver.sh), [test/bootstrap0/run_stage_c_native.sh](test/bootstrap0/run_stage_c_native.sh) | Native Kissat SAT/DRAT/LRAT verification and Stage-0 native differential tests |

---

## Repository Layout

| Path | Contents |
| :--- | :--- |
| [LeanQbe.lean](LeanQbe.lean), [LeanQbeAmd64.lean](LeanQbeAmd64.lean), [LeanQbeArm64.lean](LeanQbeArm64.lean) | Top-level library roots with strict x86-64 / AArch64 import isolation |
| [Main.lean](Main.lean), [MainArm64.lean](MainArm64.lean), [Driver.lean](LeanQbe/T/Driver.lean) | Native CLI executables (`leanqbe`, `leanqbe-arm64`) |
| `LeanQbe/T/` | SSA IR (`IL`, `Flat`), WP semantics, PHOAS/flat optimizers, spilling, rega, `BinaryLayout*`, `Asm/` (ELF64, `.a`, `JitImage`), certificates (`MainCert*`), linking (`MainLink*`, `LinkScc`, `LinkLfp`), and QBE/C++20 printers |
| `LeanQbe/T/Amd64/` & `LeanQbe/T/Arm64/` | SysV x86-64 and AAPCS64 AArch64 contracts, instruction selection, frame lowering, certificates (`Arisca*`, `LcnfC0FullCert*`, `KissatFidelityParam`, `BitblastPlanFidelity`, `BitblastAriscaCert`), assembly printers, and verified assemblers (`Asm/`: `Lower`, `EmitElf`, `LayoutBridge`, `JitBridge`) |
| `LeanQbe/T/Frontend/C0/`, `LeanLCNF/`, `Wasm/`, `Bedrock2/`, `Unified/`, `Xcap/`, `Logic/` | Frontends (C0 + `Template/`, `LCNF` + `Sem/` + `LcnfC0Full` + `LcnfC0Ffi`, SFI `Wasm/`, Bedrock2 CFG recovery), `Xcap` interop, and separation-logic automation (`C0Step`, `SlabChain`, `SlabLayout`, `BytesUnaligned`, `FrameCalc/`) |
| `LeanQbe/T/Examples/` | Verified `ChaCha20`, `Curve25519`, `UnionFind`, `LratBytes`, `Arisca` (`45`-fn checker + `WasmFull/` + `WasmGuestFull/`), `Vibesat` (`XorF2` + Wasm `XorGauss`), `Kissat` (`Ref/` / `Src/` / `Proof/` / `Build/`, `Plain`, `ExportCnf`), `Bitblast` (`64` fns, `kbCert`/`baCert`), `BvDecideBridge`, and `Xed` (Intel XED datafile spec and decode semantics) |
| `LeanQbe/T/Bootstrap0/` & `bv_decide_qbe/` | Stage-0 bootstrap workstream (`leanqbe0Compile`) and experimental `bv_decide_qbe` tactic package |
| `Kraken/`, `LeanQbeTest/T/`, `scripts/`, `test/`, `bench/`, `third_party/xed-v2026.08.23/` | Formalized ISA semantics ([README.md](README.md)), audit/parity suites, bounded build & hygiene scripts, differential test harnesses, Kissat / ARiSCA benchmark scripts, and vendored Intel XED datafiles |
