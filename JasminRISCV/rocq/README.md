# `JasminRISCV` Rocq Back-Translation Equivalence Proof

This directory contains the self-contained Rocq back-translation equivalence proof
bridging Lean 4's `JasminRISCV` semantics back to upstream Jasmin-lang Coq/Rocq
RISC-V semantics (`proofs/compiler/riscv_decl.v`, `riscv_instr_decl.v`, `riscv.v`,
`proofs/lang/word.v`).

## End-to-End Trust Chain

1. **Lean 4 (`JasminRISCV/KrakenBridge.lean`, `JasminRISCV/WordEquiv.lean`)**:
   Proves `JasminRISCV` ↔ `Kraken.RISCV` (RV32IM + pseudo-instructions + branches +
   aligned loads/stores + `step_bisim` + `asmsemN_bisim`), isolating the sole genuine
   discrepancy (unaligned loads/stores: Jasmin uses `Eu 1` vs Kraken strict natural
   alignment).
2. **Lean 4 (`JasminRISCV/RocqExport.lean`)**:
   Defines a `PSigma`-free pure `Nat`/`Bool`/`Option` export surface (`JasminRISCV.RocqExport`)
   and proves extensional equality directly to `JasminRISCV.riscvInstrDesc`
   (`evalRiscvOpNat_eq_instrDesc`, `isValidOpNat_eq`, `evalCondKindNat_eq`,
   `checkCAimmNat_eq`, `checkCAimmNat_u8_eq`; 0 `sorry`, strictly
   `[propext, Classical.choice, Quot.sound]`).
3. **Mechanical Export (`export.sh`)**:
   Exports `JasminRISCV.RocqExport` via `lean4export --format=ndjson` to
   `jasmin_riscv.ndjson` (gitignored generated artifact).
4. **Rocq Back-Translation Proof (`UpstreamSpec.v`, `Equiv.v`)**:
   Imports `jasmin_riscv.ndjson` into Rocq 9.4+alpha via
   `rocq-community/rocq-lean-import` (`From LeanImport Require Import Lean; Lean Import "jasmin_riscv.ndjson".`)
   and proves with zero `Admitted` (depending only on Lean-imported `propext`,
   `Classical_choice`, and `rocq-lean-import` definitional UIP for `SProp`;
   `isValidOpNat`, `evalCondKindNat`, `checkCAimmNat`, and all 6 type bijections
   need neither `propext` nor `Classical_choice`):
   - All 6 inductive type bijections (`register_bijection`, `signedness_bijection`,
     `wsize_bijection`, `cond_kind_bijection`, `caimm_cond_bijection`, `op_bijection`)
   - `equiv_isValidOpNat` (`id_valid` over all 38 `RiscvOp` constructors)
   - `equiv_evalCondKindNat` (all 6 branch condition kinds)
   - `equiv_checkCAimmNat` (all 3 immediate checkers)
   - `equiv_extendTo32` (all 12 `WSize × Signedness` extensions)
   - `equiv_evalRiscvOpNat` (all 34 RV32IM + pseudo instructions; returns `None`
     for the 4 Zkn scalar-AES instructions `AES32*`, which are explicitly excluded)

### Trust Boundary Note
`UpstreamSpec.v` is a manually audited, self-contained `Stdlib.ZArith` transcription of
upstream `/tmp/jasmin-upstream/proofs/compiler/{riscv_decl,riscv_instr_decl,riscv}.v`
and `proofs/lang/word.v` (so it compiles on Rocq 9.4+alpha without `mathcomp-word`).
The `arch_sem` memory-model layer (`Eu 1` vs `Ea 1`, `CoreMem`) is verified in Lean 4
(`JasminRISCV/WordEquiv.lean`, `JasminRISCV/KrakenBridge.lean`) rather than in Rocq.

## Key Discovery Made by This Back-Translation Proof

During back-translation verification in Rocq 9.4, `equiv_remu32` immediately caught
an error in our initial Lean translation of `Word.zModulo`: upstream Jasmin targets
Rocq 9.0/9.3 (`default.nix:24-41`), where `Stdlib.ZArith.Z.mod_0_r` gives
`a mod 0 = a` (not `0` as in pre-8.17 Coq). Fixing `Word.zModulo` to match Rocq 9.x
upgraded `REMU` from a falsely-flagged discrepancy to an **unconditional** equivalence
(`JasminRISCV.Equiv.riscvRemuSemi_eq`, `JasminRISCV.Bridge.equiv_REMU`) matching
RISC-V ISA and Kraken on all inputs including divisor `0`.

## Reproducing

Requires `lean4export` (built with this repo's `lean-toolchain`) and Rocq 9.4+alpha
with `rocq-lean-import` installed:

```bash
# 1. Build Lean 4 module
lake build --wfail JasminRISCV.RocqExport

# 2. Export NDJSON & verify Rocq proofs
cd JasminRISCV/rocq
LEAN4EXPORT=/path/to/lean4export make all
```
