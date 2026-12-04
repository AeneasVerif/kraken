/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Vibesat.Spec.XorGaussWasm.Base

/-!
# Specification of `vibesat_commit_vxg1` (`Vibesat.Spec.XorGaussWasm.vibesat_commit_vxg1`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Vibesat.Spec.XorGaussWasm

open Std.Sat
open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Search

/-- Phase-4 commit driver contract (`vibesat_commit_vxg1`): commits verified UNSAT, units,
binary clauses, and 3/4-var XOR clauses into the host solver and runs `kissat_search_propagate`. -/
@[expose] def vibesatCommitVxg1Spec : Spec [i64, i64, i64, i32, i32] [i64] :=
  fun (hp, memBase, stepOffAddr, nSteps, provenUnsat, ()) m Q _ =>
    ∃ (F0 : CNF Nat) (F_cur : List (List Nat)) (h : FullHdr) (ext : List (BitVec 64))
      (vs : ArrVals) (wmem : List UInt8) (memCap : Nat) (R : Mem 64 → Prop),
      XgHdrInv F0 F_cur hp h ext vs ∧
      memCap < 2 ^ 64 ∧
      (provenUnsat ≠ 0#32 → (cnfOfClauses F_cur).Unsat) ∧
      (provenUnsat = 0#32 → nSteps.toNat = 0 ∨
        ∃ off : Nat, stepOffAddr = memBase + BitVec.ofNat 64 off ∧
          CommitStepTableOk wmem memCap off nSteps.toNat F_cur h.cur_vars.toNat) ∧
      (SearchPrepMem hp h ext vs ⋆ wasmMemBytes memBase wmem ⋆ R) m ∧
      ∀ (r : BitVec 64) (h' : FullHdr) (ext' : List (BitVec 64)) (vs' : ArrVals)
        (m' : Mem 64),
        M6Geom hp ext' → h.CfgEq h' → SearchHdrBounds h' →
        ArrLensOk h' preprocessArrs vs' →
        (r = 0#64 ∨ r = 1#64 ∨ r = 10#64 ∨ r = 20#64) →
        h'.cur_level = 0#64 → h'.fuel.toNat ≤ h.fuel.toNat →
        (r = 20#64 → F0.Unsat) →
        (r = 1#64 → SearchSparseInv F0 h' vs' ∧ h'.cur_level = 0#64) →
        (r = 10#64 → h'.extend_len.toNat ≤ h'.extend_cap.toNat) →
        (SearchPrepMem hp h' ext' vs' ⋆ wasmMemBytes memBase wmem ⋆ R) m' →
        Q (r, ()) m'

theorem vibesatCommitVxg1Spec_xfree : Spec.XFree vibesatCommitVxg1Spec := by xfree

end LeanQbe.T.Examples.Vibesat.Spec.XorGaussWasm
