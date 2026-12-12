# `LeanQbe/T/Rv32`: Verified RV32IM Backend & Constant-Time Compiler Proof (`LeanQbeRv32`, Milestone 2 + `CT-3A`)

A slot-backed compiler from first-order `TFlat` modules to Kraken RISC-V RV32IM assembly, a
position-independent assembler, proofs that any `LeanQbe.T.Func.wp` specification of a
checked module carries over to Kraken's byte-fetching semantics
(`Kraken.RISCV.byteStep1 .rv32im img baseAddr`, `Kraken/RISCV/ByteSem.lean`), and a
constant-time-preserving compiler soundness proof (`CT-3A`) targeting
`Kraken.RISCV.CT.byteStepCT .rv32im .zkt` (`Kraken/RISCV/CTByteSem.lean`). The directory also
holds a bridge to the independent Quartz RV32IM specification and core, plus M4-lite and SmoothCT
examples.

Landed in `31734515c` (merge of `655d4fbc5`: 17 initial Lean modules, `lake build LeanQbeRv32` 467
jobs, 0 warnings, all print-axioms guards `<= std3`, 0/17 firewall). Subsequent merges added
`.callTable` (`e4fa276b0`), `SIMD1` (`0b73b6ba8`), `.roAddr` (`5baedd6bb`), `.stackalloc`
(`4486886b4`), and `InlineHint` (`c2a2d7d0d`) arms; Milestone 4 (`69b7dafe9`) composes
`ByteSemBridge` and `Examples/CompiledBytes*` with `Bao1x/Verify/KrakenRefines` into TCB-free
whole-system Bao1x silicon execution theorems in
[`Bao1xEndToEnd.lean`](../Examples/Quartz/Bao1x/Verify/EndToEnd/Bao1xEndToEnd.lean); **`CT-1`**
(`2e72fa85f`, cleaned up in `193b5257d` with `0` `import all` and `[J1-b]` scanning across
`Kraken/RISCV/`, later unified with M-mode + `MmioSem` in `dcf2ed6ae` and hardened in Audit
R77 `6ccc63db1` including `SC_W` `lrRes` CT events and `Monotonicity.olean -89.5%`) added
`Kraken/RISCV/{CT,CTByteSem,CTTheory,CTTests,Examples/ConstantTime}.lean` (3-bit `CtProfile`:
`serialShiftEarlyOutMul ⊑ zkt ⊑ bao1x`, PLDI 2025 `ct.pdf` theory, absorbing-exit noninterference);
**`CT-3A`** (`19531d227`, with strict-`std3` `effects_all_iff_eval_of_deterministic` cleanup in
`390dc5455`) added `7` modules (`24` Lean modules total, `27,121` LOC) proving end-to-end
constant-time preservation plus the `ct_memequal32` SmoothCT benchmark; Audit R72 (`ab4c561b7`)
dieted `Examples/SumArray32Spec.lean` public `.olean` (`7.056 → 0.089 MB`, `-98.74%`, `12.46×`
faster cold elab, `congr_eq 75 → 0`) and Cleanup Track C (`91f1db4e7`) cut `CompileDefs.olean`
`7.07 → 1.66 MB` (`-76.5%`) and `Operation.interp` simp bombs `13 → 0`; and **`CT-2`/`CT-3`**
(`21f77d55a`, `71df9ef57`) composed `CT-3A` with `Bao1xCtRefinesKraken` into `6` exported TCB-free
`<= std3` silicon constant-time theorems in
[`Bao1xCtEndToEnd.lean`](../Examples/Quartz/Bao1x/Verify/EndToEnd/Bao1xCtEndToEnd.lean).

## Key theorems

| Theorem | File | Statement (informal) |
| :--- | :--- | :--- |
| `compileTFlatModule_fnSpec`, `compileTFlatModule_phoas_fnSpec` | [`CompileProof.lean`](CompileProof.lean) | Directive-level compiler soundness against `LeanQbe.T.WP` for acyclic modules (first-order and PHOAS). |
| `host_to_byteSem_of_check` | [`Assemble.lean`](Assemble.lean) | `step1` derivations over the assembled host lift to `byteStep1` on the checked image. |
| `compileRv32_byteSem_sound{,_of_check,_phoas,_framed}` (Connection Theorem 1) | [`ByteSemBridge.lean`](ByteSemBridge.lean) | `Func.wp` spec -> `Eventually (byteStep1 .rv32im img baseAddr)` from `baseAddr + entryOff`, optionally framing a disjoint code region. |
| `kraken_agrees_with_rv32imFullStep` | [`OracleRv32im.lean`](OracleRv32im.lean) | Kraken and Quartz `rv32imFullStep` agree on every RV32IM instruction except Zifencei `FENCE.I` (excluded via `NoFenceI`). |
| `rv32imFullCore_refines_kraken_riscv`, `rv32imFullCore_sound_of_kraken_eventually` | [`OracleRv32im.lean`](OracleRv32im.lean) | The live Quartz `rv32imFullCore` circuit simulates `byteStep1 .rv32im` and inherits its `Eventually` postconditions. |
| `rv32imFullCore_runs_{addMul32,sumArray32}_correct`, `{addMul32,sumArray32}_nonvacuous` | [`Examples/Rv32imEndToEnd.lean`](Examples/Rv32imEndToEnd.lean) | Safety and termination of the compiled benchmark images on `rv32imFullCore`, with concrete witness runs returning 42 in `a0`. |
| `compileTFlatModule_ctSpec{,_aligned}` (`CT-3A`) | [`CtCompileBase.lean`](CtCompileBase.lean) | Directive-level constant-time compiler simulation under `Kraken.RISCV.CT` Zkt leakage semantics. |
| `compileRv32_byteSemCT_sound_framed`, `compileRv32_admitsLeakTransformRel`, `compileRv32_preserves_isSmoothCT`, `compileRv32_smoothCT_noninterference_operational_total` (`CT-3A`) | [`CtCompileProof.lean`](CtCompileProof.lean) | End-to-end framed byte-level CT compiler soundness (`rv32ByteLeakTransform`), `ct.pdf` Def. 6.2 `AdmitsLeakTransformRel`, SmoothCT preservation, and total operational two-trace noninterference down to `byteStepCT .rv32im .zkt`. |
| `{ctMemEqual32,addMul32,sumArray32}_byteIsConstantTimeAt` (`CT-3A`) | [`CtCompileProof.lean`](CtCompileProof.lean) | Concrete `ByteIsConstantTimeAt` certificates for the compiled `ct_memequal32`, `addMul32`, and `sumArray32` byte images. |

## Modules

| Module | Role |
| :--- | :--- |
| [`Wp.lean`](Wp.lean) | `Kraken.RISCV.Host` and `Kraken.RISCV.Program.wp` over `Kraken.RISCV.OmniSemantics` (no edits to `Kraken/`). |
| [`Base.lean`](Base.lean) | Memory embedding `MemEmb`, `Rv32ValHolds`, `rv32LegalTy` / `rv32SupportedOp` whitelists, ILP32 ABI, `SlotMem` stack frames. |
| [`Isel.lean`](Isel.lean) | Straight-line instruction builders: `SW`-only stores, byte-safe loads, scratch registers `t0`-`t3`. |
| [`IselProofCore.lean`](IselProofCore.lean) | Single-instruction `wp_*` rules and core helper proofs (`emitLi32_wp`, `emitCmp_wp`, ...). |
| [`IselProof.lean`](IselProof.lean) | `emitOp_wp`, heap load/store, and parallel-move proofs. |
| [`CompileDefs.lean`](CompileDefs.lean) | Frame sizing, `moduleStackBounds`, `checkTFlatModule`, and lowering `compileTFlatModule`. |
| [`Compile.lean`](Compile.lean) | Label uniqueness, completeness on checked inputs, closed labels, stack-bound lemmas. |
| [`CompileProofBase.lean`](CompileProofBase.lean) | `wpAligned`, parametric `alignedObs` (`wpGen_alignedObs_iff_of_noStores`), `Rv32HostOk`, `Rv32FnSpec`, slot/frame relations and helper WP lemmas. |
| [`CompileProof.lean`](CompileProof.lean) | Parametric `ObsSem` execution interface (`Rv32ExecCtx`, `Rv32ExecSem`), unified body/function/module compiler soundness, functional `step1` instantiation, and PHOAS bridge. |
| [`Assemble.lean`](Assemble.lean) | `assembleProg`, `checkRv32Image`, `allStoresFullWord`, and `hostOfProg` host-to-byteSem bridge. |
| [`ByteSemBridge.lean`](ByteSemBridge.lean) | `compileTFlatModuleToBytes` and Connection Theorem 1. |
| [`ImageCertKit.lean`](ImageCertKit.lean) | Kernel-reducible image certificate helpers shared across concrete RV32IM byte witnesses. |
| [`OracleRv32imBase.lean`](OracleRv32imBase.lean) | Coupling relation `Rv32imRel`, `NoFenceI` / `noFenceIBool`, closed-loop core runner, step-reduction helpers. |
| [`OracleRv32im.lean`](OracleRv32im.lean) | Oracle agreement and live-core refinement (above). |
| [`Examples/SumArray32Spec.lean`](Examples/SumArray32Spec.lean) | `addMul32` / `sumArray32` source programs and `Func.wp` specs. |
| [`Examples/CompiledBytesLiteral.lean`](Examples/CompiledBytesLiteral.lean) | Import-free machine-code byte literals, entry offsets, stack bounds. |
| [`Examples/CompiledBytes.lean`](Examples/CompiledBytes.lean) | Kernel-reduced proofs that the literals equal compiler/assembler output (image, stack bound, `allStoresFullWord`, `NoFenceI`). |
| [`Examples/Rv32imEndToEnd.lean`](Examples/Rv32imEndToEnd.lean) | M4-lite end-to-end theorems on `rv32imFullCore`. |
| [`CtIselBase.lean`](CtIselBase.lean) | `CT-3A` public abstract machine (`PubState`, `pubStepSilent`, `pubStepEvent`, `PubSteps`, `PubRun`, `PubRun_det`) and public-state coupling `PubStateAgrees`. |
| [`CtIselProof.lean`](CtIselProof.lean) | `CT-3A` Zkt constant-time instruction-selection lemmas across RV32IM ALU, branchless select, heap load/store, and stack moves (`emitOp_ct`). |
| [`CtCompileBase.lean`](CtCompileBase.lean) | `CT-3A` `Rv32ExecSem` Zkt instantiation (`ctExecSem`) deriving directive-level CT compiler simulation (`compileTFlat_ct`, `compileTBlocks_ct`, `compileTFlat{Fn,Module}_ctSpec{,_aligned}`). |
| [`CtCompileProof.lean`](CtCompileProof.lean) | `CT-3A` deterministic `rv32ByteLeakTransform`, Host-to-ByteSem CT bridge, framed CT compiler soundness, SmoothCT preservation, operational noninterference, and `ByteIsConstantTimeAt` benchmark certs. |
| [`Examples/CtMemEqual32Spec.lean`](Examples/CtMemEqual32Spec.lean) | `ct_memequal32` SmoothCT constant-time memory-comparison source program and `Func.wp` / `IsSmoothCT` spec. |
| [`Examples/CtMemEqual32BytesLiteral.lean`](Examples/CtMemEqual32BytesLiteral.lean) | Import-free RV32IM machine-code byte literal, entry offset, and stack bound for `ct_memequal32`. |
| [`Examples/CtMemEqual32Bytes.lean`](Examples/CtMemEqual32Bytes.lean) | Kernel-reduced proof that the `ct_memequal32` literal matches compiler/assembler output. |

The independent oracle is the Quartz RV32IM specification and core in
[`LeanQbe/T/Examples/Quartz/Rv32im/`](../Examples/Quartz/Rv32im/) (`Isa.lean`: `rv32imFullStep`;
`Cpu.lean`: `rv32imFullCore`; `Refinement.lean`: `rv32imFullCore_step_equiv_spec`), whose
headlines are in `scripts/headlines.d/quartz_v2_rv32im.txt`.

## TCB firewall of `Rv32imEndToEnd`

Its public imports are only `CompiledBytesLiteral` and the Quartz RV32I/RV32IM modules; the
compiler, `ByteSemBridge`, and `OracleRv32im` are private imports. A `run_meta` audit at the end of
the file checks that the statements of the four exported theorems mention no `Kraken.*`,
`LeanQbe.T.{IL,WP,Flat,Logic}`, or compiler/bridge constants, and that they use only `<= std3`
axioms.

## Build & axiom status

`LeanQbeRv32` is an opt-in library (`globs = ["LeanQbe.T.Rv32.+"]` in `lakefile.toml`, kept outside
`defaultTargets` and the `11` barrel/subsystem hubs by `scripts/sync_hubs.py`) and is built with
`--wfail` and closure-checked by [`scripts/check.sh`](../../../scripts/check.sh) alongside
`KrakenRISCV`:

```bash
lake build LeanQbeRv32
```

Headline theorems carry in-file `#guard_msgs in #print axioms` guards pinned to
`[propext, Classical.choice, Quot.sound]` (`<= std3`); module docstrings state zero `sorry`,
`native_decide`, and `bv_decide`. All **`28`** `LeanQbe.T.Rv32.*` headline theorems (compiler
soundness, `Assemble`, `ByteSemBridge`, `CT-3A`, `OracleRv32im`, `Rv32imEndToEnd`,
`CtMemEqual32Spec`) are registered and audited in
[`scripts/headlines.d/riscv.txt`](../../../scripts/headlines.d/riscv.txt) (`62` total entries
alongside `15` `Kraken.RISCV` and `19` `Bao1x/Verify/KrakenRefines` entries).

## Related

- [`Kraken/RISCV/Test/README.md`](../../../Kraken/RISCV/Test/README.md) & [`Kraken/RISCV/CT.lean`](../../../Kraken/RISCV/CT.lean):
  QEMU differential tests for Kraken's M-mode + U-mode + `MmioSem` RISC-V semantics ([`MmioSem.lean`](../../../Kraken/RISCV/MmioSem.lean)),
  plus `CT-1` Zkt constant-time semantics
  ([`CTByteSem.lean`](../../../Kraken/RISCV/CTByteSem.lean), [`CTTheory.lean`](../../../Kraken/RISCV/CTTheory.lean),
  [`CTTests.lean`](../../../Kraken/RISCV/CTTests.lean), [`Examples/ConstantTime.lean`](../../../Kraken/RISCV/Examples/ConstantTime.lean);
  `0` `import all` under `Kraken/RISCV/`, scanned by `[J1-b]`).
- [`../Examples/Quartz/Bao1x/Verify/KrakenRefines/README.md`](../Examples/Quartz/Bao1x/Verify/KrakenRefines/README.md):
  Milestone 3 + `CT-2` refinement of the Bao1x core, chip, and silicon against the same `byteStep1` /
  `byteStepCT` semantics (the `SW`-only store discipline and `allStoresFullWord` check here serve that
  core's word-level SRAM model), Milestone 4 TCB-free end-to-end execution
  ([`Bao1xEndToEnd.lean`](../Examples/Quartz/Bao1x/Verify/EndToEnd/Bao1xEndToEnd.lean), `9`
  exported `<= std3` theorems with `TCB_FIREWALL_OK`, removing both `Kraken.RISCV` and `LeanQbeRv32`
  internals from the exported TCB), and `CT-3`/`CT-3B` TCB-free constant-time silicon execution
  ([`Bao1xCtEndToEnd.lean`](../Examples/Quartz/Bao1x/Verify/EndToEnd/Bao1xCtEndToEnd.lean), `6`
  exported `<= std3` theorems with `TCB_FIREWALL_OK`, plus `19` live two-secret equal-cycle witness
  shards in [`Bao1xCtConcreteWitness.lean`](../Examples/Quartz/Bao1x/Verify/EndToEnd/Bao1xCtConcreteWitness.lean),
  out of `339` entries in `scripts/headlines.d/bao1x.txt`).
- [`../Examples/Quartz/Bao1x/Netlist/README.md`](../Examples/Quartz/Bao1x/Netlist/README.md): Bao1x
  silicon TCB.
