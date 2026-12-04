/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude
import LeanQbe.T.Frontend.C0
meta import LeanQbe.T.Frontend.C0

/-!
# Unit Tests for `LeanQbeFrameCalcExt` & `Kissat.Proofs.Lib.ProofPrelude`

Exercises `c0_subexpr`, `fsplit_wp`, `fwhile`, `fwhile_break`, `fjoin`, `fjoin_ite`, `fjump`,
`flist`, `arr_congr`, and `arr_lens_sub` with `framecalc.check = true` and `<= std3` axioms.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.canonAddr true

namespace LeanQbeTest.T.FrameCalcExtTest

open Std Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.FC.Ext
open LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Proofs.Lib
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto

/-! ## 1. `c0_subexpr` & `fsplit_wp` -/

c0_decl! fcExtMod "
u64 sum_to(u64 n) {
  u64 i = 0ULL;
  u64 s = 0ULL;
  while (i < n) {
    s = s + i;
    i = i + 1ULL;
  }
  return s;
}

u64 branch_pick(u64 flag, u64 *a) {
  u64 v = 10ULL;
  if (flag != 0ULL) {
    v = *a;
  } else {
    v = 20ULL;
  }
  return v;
}

u64 find_zero(u8 *a, u64 n) {
  u64 i = 0ULL;
  while (i < n) {
    if (a[i] == (u8)0) {
      break;
    }
    i = i + 1ULL;
  }
  return i;
}
"

c0_subexpr sumToWhole from sum_to.body at []
c0_subexpr sumToLoopGrp from sum_to.body at [group]
c0_subexpr sumToLoopBody from sum_to.body at [group, body 0]
c0_subexpr branchPickGrp from branch_pick.body at [group]

theorem sum_to_whole_eq_check (n : BitVec 64) :
    @sum_to_body Val Cont (n, ()) = sumToWhole n :=
  sumToWhole_eq n

private theorem sq_step {i s n : BitVec 64} (hlt : i.toNat < n.toNat)
    (hs : s.toNat ≤ i.toNat * i.toNat) :
    (s + i).toNat ≤ (i + 1#64).toNat * (i + 1#64).toNat := by
  have h1 : (i + 1#64).toNat = i.toNat + 1 := by bv_omega
  have h2 : (s + i).toNat ≤ s.toNat + i.toNat := by bv_omega
  rw [h1]
  have hmul : i.toNat * i.toNat + i.toNat ≤ (i.toNat + 1) * (i.toNat + 1) := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]; omega
  omega

private theorem sq_mono {i n s : BitVec 64} (hi : i.toNat ≤ n.toNat)
    (hs : s.toNat ≤ i.toNat * i.toNat) : s.toNat ≤ n.toNat * n.toNat :=
  Nat.le_trans hs (Nat.mul_le_mul hi hi)

private theorem sum_to_grp_wp (Γ : Env) (X : XPost) (n : BitVec 64) (m : Mem 64) :
    wp Γ (fun (r : Tup Val [i64]) m' => m' = m ∧ r.1.toNat ≤ n.toNat * n.toNat) X
      (sumToLoopGrp n) m := by
  sym =>
  fwhile (proj := fun st : Tup Val [i64, i64] => st)
    (μ := fun st => n.toNat - st.1.toNat)
    (inv := fun st => st.1.toNat ≤ n.toNat ∧ st.2.1.toNat ≤ st.1.toNat * st.1.toNat)
  · fsteps_nogrp
    tactic => exact ⟨Nat.zero_le _, Nat.zero_le _⟩
  · fsteps_nogrp
    · tactic => bv_omega
    · tactic => exact ⟨by bv_omega, sq_step (by assumption) (by assumption)⟩
    · tactic => exact ⟨rfl, sq_mono (by assumption) (by assumption)⟩

theorem sum_to_safe (Γ : Env) (X : XPost) (n : BitVec 64) (m : Mem 64) :
    Func.wp Γ sum_to_body (n, ()) m
      (fun r m' => m' = m ∧ r.1.toNat ≤ n.toNat * n.toNat) X := by
  unfold Func.wp
  sym =>
  fsteps_nogrp
  fsplit_wp sum_to_grp_wp Γ X n m

theorem sum_to_body_check (n : BitVec 64) (J : Cont [i64, i64]) (a b : BitVec 64) :
    sumToLoopBody n (J, ()) a b = sumToLoopBody n (J, ()) a b :=
  rfl

/-! ## 2. `fjoin`, `fjoin_ite`, `fjoin_state`, `fjump` & `fwhile_break` -/

theorem branch_pick_fjoin (Γ : Env) (X : XPost) (flag a v0 : BitVec 64)
    (R : Mem 64 → Prop) (m : Mem 64) (hm : (cell64 a v0 ⋆ R) m) :
    wp Γ (fun (r : Tup Val [i64]) m' => (r.1 = v0 ∨ r.1 = 20#64) ∧ (cell64 a v0 ⋆ R) m') X
      (branchPickGrp flag a) m := by
  sym =>
  fjoin (fun (v, ()) m' => (v = v0 ∨ v = 20#64) ∧ m' = m)
  · fsteps
    ftactic => refine ⟨by assumption, ?_⟩
    fframe
  · fsteps_nogrp
    · ftactic => exact ⟨Or.inl rfl, rfl⟩
    · ftactic => exact ⟨Or.inr rfl, rfl⟩

theorem branch_pick_safe (Γ : Env) (X : XPost) (flag : BitVec 64) (a : BitVec 64)
    (v0 : BitVec 64) (R : Mem 64 → Prop) (m : Mem 64) (hm : (cell64 a v0 ⋆ R) m) :
    Func.wp Γ branch_pick_body (flag, a, ()) m
      (fun r m' => (r.1 = v0 ∨ r.1 = 20#64) ∧ (cell64 a v0 ⋆ R) m') X := by
  sym =>
  fsteps_nogrp
  fjoin_ite (fun (v, ()) m' => (v = v0 ∨ v = 20#64) ∧ m' = m)
  · fsteps
    ftactic => refine ⟨by assumption, ?_⟩
    fframe
  · fsteps
    ftactic => exact ⟨Or.inl rfl, rfl⟩
  · fsteps
    ftactic => exact ⟨Or.inr rfl, rfl⟩

theorem branch_pick_fjoin_state (Γ : Env) (X : XPost) (flag a v0 : BitVec 64)
    (R : Mem 64 → Prop) (m : Mem 64) (hm : (cell64 a v0 ⋆ R) m) :
    wp Γ (fun (r : Tup Val [i64]) m' => (r.1 = v0 ∨ r.1 = 20#64) ∧ (cell64 a v0 ⋆ R) m') X
      (branchPickGrp flag a) m := by
  sym =>
  fjoin_state (proj := fun st : BitVec 64 × BitVec 64 => (st.1, ()))
    (inv := fun st m' => (st.1 = v0 ∨ st.1 = 20#64) ∧ st.2 = 0#64 ∧ m' = m)
  · fsteps
    ftactic => refine ⟨by assumption, ?_⟩
    fframe
  · fsteps_nogrp
    · fjump (st := (v0, 0#64))
      tactic => exact ⟨Or.inl rfl, rfl, rfl⟩
    · fjump (st := (20#64, 0#64))
      tactic => exact ⟨Or.inr rfl, rfl, rfl⟩

theorem find_zero_safe (Γ : Env) (X : XPost) (a n : BitVec 64) (bs : List UInt8)
    (R : Mem 64 → Prop) (m : Mem 64) (_hlen : bs.length = n.toNat)
    (hm : (bytes a bs ⋆ R) m) :
    Func.wp Γ find_zero_body (a, n, ()) m
      (fun r m' => r.1.toNat ≤ n.toNat ∧ (bytes a bs ⋆ R) m') X := by
  sym =>
  fsteps_nogrp
  fwhile_break
    (projBrk := fun i : BitVec 64 => (i, ()))
    (brkInv := fun i => i.toNat ≤ n.toNat)
    (brkMem := fun _ => bytes a bs)
    (projLp := fun i : BitVec 64 => (i, ()))
    (μ := fun i => n.toNat - i.toNat)
    (inv := fun i => i.toNat ≤ n.toNat)
  · fsteps
    ftactic => refine ⟨by assumption, ?_⟩
    fframe
  · fsteps_nogrp
    · ftactic => exact by assumption
    · fframe
    · tactic => bv_omega
    · tactic => bv_omega
    · fframe
    · ftactic => exact by assumption
    · fframe
  · fsteps_nogrp
    · tactic => bv_omega
    · fframe

/-! ## 3. `flist`, `arr_congr`, `arr_lens_sub` -/

theorem flist_test (xs : List (BitVec 32)) (i j : Nat) (v : BitVec 32)
    (hi : i < xs.length) (hj : j < xs.length) (hne : i ≠ j) :
    (xs.set i v)[j]?.getD 0#32 = xs[j] ∧ (xs.set i v)[i]?.getD 0#32 = v := by
  flist

theorem flist_bv_test (xs : List (BitVec 32)) (i j : BitVec 32) (v : BitVec 32)
    (_hi : i.toNat < xs.length) (hj : j.toNat < xs.length) (hne : i ≠ j) :
    (xs.set i.toNat v)[j.toNat]?.getD 0#32 = xs[j.toNat] := by
  have hneNat : i.toNat ≠ j.toNat := fun h => hne (BitVec.eq_of_toNat_eq h)
  flist

private def testSubTags : List ArrayFieldTag := [.mark, .trail, .level]

theorem arr_congr_and_lens_test (h h' : FullHdr) (hc : h.CfgEq h') (vs : ArrVals)
    (mrk' : List (BitVec 8)) (buf' : List (BitVec 32))
    (hlen : ArrLensOk h ArrayFieldTag.all vs)
    (hmrk : mrk'.length = expectedArrLen h .mark) :
    (∀ a ∈ testSubTags, (vs.set .scratch_buf buf') a = vs a) ∧
    (∀ a ∈ testSubTags, ({ vs with scratch_buf := buf' } : ArrVals) a = vs a) ∧
    (∀ a ∉ ([.scratch_buf] : List ArrayFieldTag), (vs.set .scratch_buf buf') a = vs a) ∧
    ArrSet h testSubTags (vs.set .scratch_buf buf') = ArrSet h testSubTags vs ∧
    ArrLensOk h' testSubTags (vs.set .mark mrk') := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · arr_congr
  · arr_congr
  · arr_congr
  · arr_congr
  · arr_lens_sub

end LeanQbeTest.T.FrameCalcExtTest
