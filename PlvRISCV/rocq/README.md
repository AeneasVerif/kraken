# `PlvRISCV` Rocq Back-Translation Equivalence Proof

This directory contains the self-contained Rocq back-translation equivalence proof
bridging Lean 4's `PlvRISCV` semantics back to upstream MIT PLV `riscv-coq`
(`src/riscv/Spec/ExecuteI.v`, `ExecuteI64.v`, `ExecuteM.v`, `ExecuteM64.v`,
`Decode.v`, `Machine.v`, and `src/riscv/Utility/MkMachineWidth.v`).

## End-to-End Trust Chain

1. **Lean 4 (`PlvRISCV/KrakenBridge.lean`, `PlvRISCV/BridgeExt.lean`)**:
   Proves `PlvRISCV` ↔ `Kraken.RISCV` for both RV32IM and RV64IM (all I/I64/M/M64
   ALU, shift, branch, jump, load/store instructions, `stepCycle_of_execute`,
   `runN_bisim` into `Eventually`), cataloging and witnessing all upstream
   discrepancies (`ExecuteM64.v` 64-bit `Divw`/`Divuw`/`Remw`/`Remuw`, default
   unaligned accesses `strictAlign = false`, pre-shifted `Lui`/`Auipc` immediates,
   unmasked shifts).
2. **Lean 4 (`PlvRISCV/RocqExport.lean`)**:
   Defines a `PSigma`-free pure `Nat`/`Bool` export surface (`PlvRISCV.RocqExport`)
   covering all 43 ALU/shift/mul/div/rem/`*W` operations (both RV32IM and RV64IM,
   preserving `ExecuteM64.v`'s exact 64-bit `div`/`rem` + `s32` behavior), 6 branch
   conditions, 7 load sign/zero extensions, and `jalrTargetW`, and proves extensional
   equality directly to `PlvRISCV.execute` (`evalPlvAluNat_eq_execute32`,
   `evalPlvAluNat_eq_execute64`, `evalPlvBranchNat_eq_execute`,
   `evalPlvLoadExtNat_eq_execute`, `jalrTargetW_eq_execute`; 0 `sorry`,
   strictly `[propext, Classical.choice, Quot.sound]`).
3. **Mechanical Export (`export.sh`)**:
   Exports `PlvRISCV.RocqExport` and `PlvRISCV` enums via `lean4export --format=ndjson`
   to `plv_riscv.ndjson` (gitignored generated artifact).
4. **Rocq Back-Translation Proof (`UpstreamSpec.v`, `Equiv.v`)**:
   Imports `plv_riscv.ndjson` into Rocq 9.4+alpha via
   `rocq-community/rocq-lean-import` (`From LeanImport Require Import Lean; Lean Import "plv_riscv.ndjson".`)
   and proves with zero `Admitted` and zero classical axioms (depending ONLY on
   `rocq-lean-import`'s definitional UIP for `SProp`; type bijections are completely
   closed under the global context):
   - All 7 inductive type bijections (`iset_bijection`, `priv_bijection`,
     `access_bijection`, `source_bijection`, `alu_op_bijection`,
     `branch_op_bijection`, `load_op_bijection`)
   - `equiv_evalPlvAluNat` (all 43 RV32IM + RV64IM ALU/shift/mul/div/rem/`*W` ops;
     the 14 RV64-only `*w` ops operate at 64-bit width regardless of `is64`)
   - `equiv_evalPlvBranchNat` (all 6 conditional branch comparisons)
   - `equiv_evalPlvLoadExtNat` (all 7 load sign/zero extensions; `Ld` operates at
     64-bit width)
   - `equiv_jalrTargetW` (`Jalr` target address masking `(x + imm) &&& lnot 1`)

### Trust Boundary Note
`UpstreamSpec.v` is a manually audited, self-contained `Stdlib.ZArith` transcription of
upstream `mit-plv/riscv-coq` (`src/riscv/Utility/MkMachineWidth.v` and
`src/riscv/Spec/{ExecuteI,ExecuteI64,ExecuteM,ExecuteM64,Decode,Machine}.v`) so that it
compiles on Rocq 9.4+alpha without `coqutil`. The monadic `RiscvProgram` state/memory
layer (`Jal`, stores, `Fence`, alignment/trap exceptions, CSRs) is verified in Lean 4
(`PlvRISCV/KrakenBridge.lean`, `PlvRISCV/BridgeExt.lean`) rather than in Rocq.
Immediate shift amounts in the `Nat` export are non-negative (matching decoded
`shamt5`/`shamt6`).

## Reproducing

Requires `lean4export` (built with this repo's `lean-toolchain`) and Rocq 9.4+alpha
with `rocq-lean-import` installed:

```bash
# 1. Build Lean 4 module
lake build --wfail PlvRISCV.RocqExport

# 2. Export NDJSON & verify Rocq proofs
cd PlvRISCV/rocq
LEAN4EXPORT=/path/to/lean4export make all
```
