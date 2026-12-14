/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Wasm.Contract
public import LeanQbe.T.Examples.Bitblast.Spec.Lib.DriverTemplates
public import LeanQbe.T.Logic.CanonicalEnv

/-!
# Canonical Upward-Only Specification Module for `ArtSolver` (`Spec.ArtSolver`)

Defines `MiterRootOk`, all `4` `ArtSolver` function contracts, the native-ABI contract
`bvSolveBytesAriscaNativeSpec`, and `specs` matching `Src.ArtSolver.artSolverFns` 1-to-1
(`0` theorems, `0` cross-Spec imports, `P-Spec = 0`).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Bitblast.Spec.ArtSolver

open Std.Tactic.BVDecide
open LeanQbe.T LeanQbe.T.Wasm
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Bitblast.Ref.BVProg
open LeanQbe.T.Examples.Bitblast.Spec

/-- Equality child node index of the `BV_OP_BNOT` root in `BVP1` bytecode `bs`. -/
@[expose] def miterEqNode (bs : List UInt8) : Nat :=
  u32At bs (nodesOff (u32At bs 2) (u32At bs 4) + 5 * u32At bs 5 + 2)

/-- Left-hand bitvector child node index of `miterEqNode bs`. -/
@[expose] def miterLhsNode (bs : List UInt8) : Nat :=
  u32At bs (nodesOff (u32At bs 2) (u32At bs 4) + 5 * miterEqNode bs + 2)

/-- Right-hand bitvector child node index of `miterEqNode bs`. -/
@[expose] def miterRhsNode (bs : List UInt8) : Nat :=
  u32At bs (nodesOff (u32At bs 2) (u32At bs 4) + 5 * miterEqNode bs + 3)

/-- Bitvector width `ew` of `miterLhsNode bs` in `BVP1` bytecode `bs`. -/
@[expose] def miterWidth (bs : List UInt8) : Nat :=
  u32At bs (nodesOff (u32At bs 2) (u32At bs 4) + 5 * miterLhsNode bs + 1)

/-- Pure structural predicate matching `bv_check_miter_root` on `BVP1` bytes `bs`:
the root node is `BV_OP_BNOT(eqNode)`, `eqNode` is `BV_OP_EQ(lhs, rhs)`, and `1 ≤ ew ≤ 128`. -/
@[expose] def MiterRootOk (bs : List UInt8) : Prop :=
  let nw := nodesOff (u32At bs 2) (u32At bs 4)
  let root := u32At bs 5
  u32At bs (nw + 5 * root) = opBNot ∧
  u32At bs (nw + 5 * miterEqNode bs) = opEq ∧
  1 ≤ miterWidth bs ∧
  miterWidth bs ≤ 128

/-- Canonical spec for `bv_check_miter_root(prog_ptr)`. -/
@[expose] def bvCheckMiterRootSpec : Spec [i64] [.bool] :=
  fun ⟨progPtr, ⟨⟩⟩ m Q _X =>
    ∃ (progBytes : List UInt8) (R : Mem 64 → Prop),
      ValidBVP1 progBytes ∧
      progPtr.toNat + progBytes.length < 2 ^ 64 ∧
      (bytes progPtr progBytes ⋆ R) m ∧
      ∀ r : Bool,
        (r = true ↔ MiterRootOk progBytes) →
        Q (r, ⟨⟩) m

/-- Canonical spec for `bv_eval_miter_with_retry(prog_ptr, work_base, max_bb_avail)`. -/
@[expose] def bvEvalMiterWithRetrySpec : Spec [i64, i64, i64] [i64] :=
  fun ⟨progPtr, workBase, maxBbAvail, ⟨⟩⟩ m Q _X =>
    ∃ (progBytes : List UInt8) (vars : BinTree VarEntry) (cwords : BinTree Nat)
      (nodes : BinTree ProgNode) (prog : BVLogicalExpr) (R : Mem 64 → Prop),
      ParsedBVP1 progBytes vars cwords nodes prog ∧
      progPtr.toNat + progBytes.length < 2 ^ 64 ∧
      workBase.toNat + maxBbAvail.toNat < 2 ^ 64 ∧
      (bytes progPtr progBytes ⋆ region workBase maxBbAvail.toNat ⋆ R) m ∧
      ∀ (usedBb : BitVec 64) (m' : Mem 64),
        (usedBb = 0#64 →
          (bytes progPtr progBytes ⋆ region workBase maxBbAvail.toNat ⋆ R) m' →
          Q (0#64, ⟨⟩) m') ∧
        (usedBb ≠ 0#64 →
          128 ≤ usedBb.toNat →
          usedBb.toNat ≤ maxBbAvail.toNat →
          ∀ (cfg : BVWorkspaceCfg) (hdr' : BVHdrState) (g' : Aig)
            (atomBases sliceOffs : List (BitVec 32)) (aigWords : List (BitVec 64))
            (htSlots litsPool : List (BitVec 32)),
            cfg.work_base = workBase →
            cfg.avail = usedBb.toNat →
            hdr'.oom = 0#32 →
            BlastEvalInv cfg progPtr progBytes vars cwords nodes prog hdr' g'
              atomBases sliceOffs aigWords htSlots litsPool cfg.n_nodes →
            (bytes progPtr progBytes ⋆
              bvBlastMem cfg hdr' atomBases sliceOffs aigWords htSlots litsPool ⋆
              region (workBase + usedBb) (maxBbAvail.toNat - usedBb.toNat) ⋆ R) m' →
            Q (usedBb, ⟨⟩) m')

/-- Canonical spec for `bv_fill_miter_olit(olit, lits, lhs_off, rhs_off, ew)`. -/
@[expose] def bvFillMiterOlitSpec : Spec [i64, i64, i32, i32, i32] [] :=
  fun ⟨olitPtr, litsPtr, lhsOff, rhsOff, ew, ⟨⟩⟩ m Q _X =>
    ∃ (olitBuf litsPool : List (BitVec 32)) (R : Mem 64 → Prop),
      olitBuf.length < 2 ^ 32 ∧
      litsPool.length < 2 ^ 32 ∧
      2 * ew.toNat ≤ olitBuf.length ∧
      lhsOff.toNat + ew.toNat ≤ litsPool.length ∧
      rhsOff.toNat + ew.toNat ≤ litsPool.length ∧
      (array (t := i32) olitPtr olitBuf ⋆ array (t := i32) litsPtr litsPool ⋆ R) m ∧
      ∀ (olitBuf' : List (BitVec 32)) (m' : Mem 64),
        olitBuf'.length = olitBuf.length →
        (∀ p, 2 * ew.toNat ≤ p → olitBuf'.getD p 0#32 = olitBuf.getD p 0#32) →
        (∀ j < ew.toNat,
          olitBuf'.getD j 0#32 = litsPool.getD (lhsOff.toNat + j) 0#32 ∧
          olitBuf'.getD (ew.toNat + j) 0#32 = litsPool.getD (rhsOff.toNat + j) 0#32) →
        (array (t := i32) olitPtr olitBuf' ⋆ array (t := i32) litsPtr litsPool ⋆ R) m' →
        Q ⟨⟩ m'

/-- Canonical TOCTOU-free top-level spec for
`bv_solve_bytes_arisca(prog_ptr, prog_len, vm_ctx, fuel, work_ptr, work_cap)`:
preserves `WasmMemInv` and host `(bytes progPtr progBytes ⋆ region workPtr workCap.toNat ⋆ R)`
across all outcomes; `ret = 20#64` certifies `prog.Unsat` for any decoded `BVProg.parse`. -/
@[expose] def bvSolveBytesAriscaSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun ⟨progPtr, progLen, vmCtx, _fuel, workPtr, workCap, ⟨⟩⟩ mem Q _X =>
    ∃ (progBytes : List UInt8) (memBase memLen memCap : BitVec 64) (R : Mem 64 → Prop),
      progLen.toNat = progBytes.length ∧
      let Rhost := bytes progPtr progBytes ⋆ region workPtr workCap.toNat ⋆ R
      WasmMemInv true vmCtx memBase memLen memCap Rhost mem ∧
      ∀ (ret : BitVec 64) (m' : Mem 64),
        (ret = 20#64 →
          ∀ prog : BVLogicalExpr, BVProg.parse progBytes = some prog → prog.Unsat) →
        (∃ memLen', memLen.toNat ≤ memLen'.toNat ∧
          WasmMemInv true vmCtx memBase memLen' memCap Rhost m') →
        Q (ret, ⟨⟩) m'

/-- Top-level native-ABI spec for
`bv_solve_bytes_arisca_native(prog_ptr, prog_len, wmem_ptr, wmem_cap, work_ptr, work_cap)`:
carves the 24-byte `vm_ctx` out of `[work_ptr, work_ptr + work_cap)`, runs `bv_solve_bytes_arisca`
with tier-selected `mem_len` and `fuel`, preserves `(bytes progPtr progBytes ⋆ region wmemPtr
wmemCap.toNat ⋆ region workPtr workCap.toNat ⋆ R)` across all outcomes, and guarantees
`ret = 20#64 → ∀ prog : BVLogicalExpr, BVProg.parse progBytes = some prog → prog.Unsat`. -/
@[expose] def bvSolveBytesAriscaNativeSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun ⟨progPtr, progLen, wmemPtr, wmemCap, workPtr, workCap, ⟨⟩⟩ mem Q _X =>
    ∃ (progBytes : List UInt8) (R : Mem 64 → Prop),
      progLen.toNat = progBytes.length ∧
      (bytes progPtr progBytes ⋆ region wmemPtr wmemCap.toNat ⋆
        region workPtr workCap.toNat ⋆ R) mem ∧
      ∀ (ret : BitVec 64) (m' : Mem 64),
        (ret = 20#64 →
          ∀ prog : BVLogicalExpr, BVProg.parse progBytes = some prog → prog.Unsat) →
        (bytes progPtr progBytes ⋆ region wmemPtr wmemCap.toNat ⋆
          region workPtr workCap.toNat ⋆ R) m' →
        Q (ret, ⟨⟩) m'

/-- Canonical `4`-row `SpecEntry` table matching `Src.ArtSolver.artSolverFns` 1-to-1. -/
@[expose] def specs : List SpecEntry :=
  [ ⟨"bv_check_miter_root", [i64], [.bool], bvCheckMiterRootSpec, true⟩
  , ⟨"bv_eval_miter_with_retry", [i64, i64, i64], [i64], bvEvalMiterWithRetrySpec, true⟩
  , ⟨"bv_fill_miter_olit", [i64, i64, i32, i32, i32], [], bvFillMiterOlitSpec, true⟩
  , ⟨"bv_solve_bytes_arisca", [i64, i64, i64, i64, i64, i64], [i64],
      bvSolveBytesAriscaSpec, true⟩ ]

end LeanQbe.T.Examples.Bitblast.Spec.ArtSolver

end
