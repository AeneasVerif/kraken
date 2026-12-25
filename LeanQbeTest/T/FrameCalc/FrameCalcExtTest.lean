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
  · let mrk'' : List (Val ArrayFieldTag.mark.elemTy) := mrk'
    change ArrLensOk h' testSubTags (vs.set .mark mrk'')
    arr_lens_sub

/-! ## 4. Commit-1 V2 Feature Tests (`c0_subexpr!`, `fsplit_wp`, `fjoin0`/`fjoin_seq`,
ghost `fjump`, `flist`, `wnf_omega`, `fc_fields`/`fc_fields!`, `fc_unfold`) -/

private def incHelper : Func [i64] [i64] := fun _V _L (x, ()) =>
  Expr.let_ ⟨OpCode.add i64, (Arg.var x, Arg.imm 1#64, ())⟩ fun (y, ()) =>
  Expr.ret (Arg.var y, ())

private def multiStepC0Fn : Func [i64] [i64] := fun _V _L (p, ()) =>
  Expr.let_ ⟨OpCode.add i64, (Arg.var p, Arg.imm 4#64, ())⟩ fun (q, ()) =>
  Expr.load i64 (Arg.var p) fun v0 =>
  Expr.store (Arg.var v0) (Arg.var q) <|
  Expr.call "inc" (as := [i64]) (bs := [i64]) (Arg.var v0, ()) fun (v1, ()) =>
  Expr.group (sig := [[i64]])
    (fun (_js, ()) =>
      Blocks.cons (fun (y, ()) => Expr.ret (Arg.var y, ())) Blocks.nil)
    (fun (j, ()) => Expr.jump j (Arg.var v1, ()))

c0_subexpr! multiStepEntry from multiStepC0Fn at
  [letSkip, loadSkip, storeSkip, callSkip, group, entry]
c0_subexpr! multiStepBody from multiStepC0Fn at
  [letSkip 1, loadSkip 1, storeSkip 1, callSkip 1, group, body 0]

theorem c0_subexpr_bang_eq_test (p : Tup Val [i64]) (v0 v1 : Val i64)
    (js : Tup Cont [[i64]]) (q : Tup Val [i64]) :
    exprGroupEntry [[i64]] js (exprCallK [i64] (v1, ()) (exprStoreK
      (exprLoadK i64 v0 (exprLetK [i64] q (multiStepC0Fn Val Cont p))))) =
      multiStepEntry v1 js :=
  multiStepEntry_eq p q v0 v1 js

theorem c0_subexpr_bang_wp_test (Γ : Env) (Q : Post [i64]) (X : XPost)
    (p : Tup Val [i64]) (v0 v1 : Val i64) (js : Tup Cont [[i64]]) (q : Tup Val [i64])
    (m : Mem 64)
    (hsub : wp Γ Q X (multiStepEntry v1 js) m) :
    wp Γ Q X (exprGroupEntry [[i64]] js (exprCallK [i64] (v1, ()) (exprStoreK
      (exprLoadK i64 v0 (exprLetK [i64] q (multiStepC0Fn Val Cont p)))))) m := by
  exact wp_congr_expr (multiStepEntry_eq p q v0 v1 js) hsub

private theorem splitWpHelper (Γ : Env) (Q : Post [i64]) (X : XPost)
    (v : Val i64) (m : Mem 64) (_h : v.toNat < 100) (hQ : Q (v, ()) m) :
    wp Γ Q X (Expr.ret (Arg.var v, ())) m := by
  sym => fsteps

theorem fsplit_wp_sym_test (Γ : Env) (Q : Post [i64]) (X : XPost)
    (v : Val i64) (m : Mem 64) (hv : v < 100#64) (hQ : Q (v, ()) m) :
    wp Γ Q X (Expr.ret (Arg.var v, ())) m := by
  sym =>
    fsplit_wp splitWpHelper Γ Q X v m ?_ hQ
    wnf_omega

private def join0Fn : Func [i64] [i64] := fun _V _L (x, ()) =>
  Expr.group (sig := [[]])
    (fun (_js, ()) => Blocks.cons (fun () => Expr.ret (Arg.var x, ())) Blocks.nil)
    (fun (j, ()) => Expr.jump j ())

theorem fjoin0_and_tac_mode_test (Γ : Env) (Q : Post [i64]) (X : XPost)
    (x : Val i64) (m : Mem 64) (hQ : Q (x, ()) m) :
    Func.wp Γ join0Fn (x, ()) m Q X := by
  unfold Func.wp join0Fn
  fjoin0 fun m' => m' = m
  · sym =>
      fsteps
      tactic => simp_all [vals]
  · fjump
    rfl

private def joinSeqFn : Func [i64] [i64] := fun _V _L (x, ()) =>
  Expr.group (sig := [[i64]])
    (fun (_oJs, ()) =>
      Blocks.cons (fun (y, ()) =>
        Expr.group (sig := [[i64]])
          (fun (_iJs, ()) =>
            Blocks.cons (fun (z, ()) => Expr.ret (Arg.var z, ())) Blocks.nil)
          (fun (j2, ()) => Expr.jump j2 (Arg.var y, ())))
        Blocks.nil)
    (fun (j1, ()) => Expr.jump j1 (Arg.var x, ()))

theorem fjoin_seq_test (Γ : Env) (Q : Post [i64]) (X : XPost)
    (x : Val i64) (m : Mem 64) (hQ : Q (x, ()) m) :
    Func.wp Γ joinSeqFn (x, ()) m Q X := by
  unfold Func.wp joinSeqFn
  sym =>
    fjoin_seq (fun (y : Tup Val [i64]) m1 => y.1 = x ∧ m1 = m)
      (fun (y : Tup Val [i64]) (z : Tup Val [i64]) m2 => y.1 = x ∧ z.1 = x ∧ m2 = m)
    · fsteps
      tactic => simp_all [vals]
    · fsteps
      tactic => simp_all
    · fjump
      tactic => simp_all

theorem fjoin_unparen_and_ite_test (Γ : Env) (Q : Post [i64]) (X : XPost)
    (flag : Bool) (x : Val i64) (m : Mem 64)
    (hQ : ∀ v : Val i64, v = x ∨ v = 1#64 → Q (v, ()) m) :
    wp Γ Q X (Expr.group (sig := [[i64]])
      (fun _ => Blocks.cons (fun (v, ()) => Expr.ret (Arg.var v, ())) Blocks.nil)
      (fun (j, ()) => Expr.jnz (Arg.imm flag)
        (Expr.jump j (Arg.var x, ()))
        (Expr.jump j (Arg.imm 1#64, ())))) m := by
  sym =>
    fjoin_ite fun (v, ()) m' => (v = x ∨ v = 1#64) ∧ m' = m
    · fsteps
      tactic =>
        rename_i _ hvl hm'
        subst hm'
        exact hQ _ hvl
    · fjump
      tactic => exact ⟨Or.inl rfl, rfl⟩
    · fjump
      tactic => exact ⟨Or.inr rfl, rfl⟩

private structure GhostRec where
  cnt : BitVec 64
  memVal : BitVec 64

theorem ghost_fjump_struct_test (Γ : Env) (Q : Post [i64]) (X : XPost)
    (p v0 : Val i64) (m0 : Mem 64) (hm : cell64 p v0 m0)
    (hQ : ∀ v m', cell64 p v0 m' → v = v0 → Q (v, ()) m') :
    wp Γ Q X (Expr.group (sig := [[i64]])
      (fun _ => Blocks.cons (fun (x, ()) => Expr.ret (Arg.var x, ())) Blocks.nil)
      (fun (j, ()) => Expr.jump j (Arg.var v0, ()))) m0 := by
  sym =>
    fjoin_state (proj := fun st : GhostRec => (st.cnt, ()))
      (inv := fun st m' => cell64 p st.memVal m' ∧ st.memVal = v0 ∧ st.cnt = v0)
    · fsteps
      · tactic => simp_all
      · tactic => simp_all
    · fjump
      tactic => exact ⟨hm, rfl, rfl⟩

theorem fjump_explicit_st_test (Γ : Env) (X : XPost) (flag a v0 : BitVec 64)
    (R : Mem 64 → Prop) (m : Mem 64) (hm : (cell64 a v0 ⋆ R) m) :
    wp Γ (fun (r : Tup Val [i64]) m' => (r.1 = v0 ∨ r.1 = 20#64) ∧ (cell64 a v0 ⋆ R) m') X
      (branchPickGrp flag a) m := by
  sym =>
  fjoin_state (proj := fun st : BitVec 64 × BitVec 64 => (st.1, ()))
    (inv := fun st m' => (st.1 = v0 ∨ st.1 = 20#64) ∧ st.2.toNat < 10 ∧ m' = m)
  · fsteps
    ftactic => refine ⟨by assumption, ?_⟩
    fframe
  · fsteps_nogrp
    · fjump (st := (v0, 0#64))
      tactic => exact ⟨Or.inl rfl, by decide, rfl⟩
    · fjump (st := (20#64, 0#64))
      tactic => exact ⟨Or.inr rfl, by decide, rfl⟩

theorem flist_take_drop_append_sibling_test (xs ys : List (BitVec 32))
    (i k n : BitVec 32) (v : BitVec 32)
    (hi : i.toNat < xs.length) (hin : i.toNat < n.toNat)
    (hk : k.toNat + i.toNat < xs.length) (hne : i ≠ k) (hsib : v = v) :
    ((xs.take n.toNat)[i.toNat]?.getD 0#32 = xs[i.toNat] ∧
     (xs.drop k.toNat)[i.toNat]?.getD 0#32 = xs[k.toNat + i.toNat] ∧
     (xs ++ ys).getD i.toNat 0#32 = xs[i.toNat] ∧
     (List.replicate (n.toNat + 1) v)[i.toNat]?.getD 0#32 = v ∧
     i.toNat ≠ k.toNat) ∧ v = v := by
  constructor
  · flist
  · exact hsib

theorem wnf_omega_sym_and_uint8_test (u : UInt8) (a b : BitVec 32)
    (hne : a ≠ b) (hlt : a < 10#32) :
    u.toNat < 256 ∧ a.toNat ≠ b.toNat ∧ a.toNat < 10 := by
  sym =>
    wnf_omega

private def NestedInv (x y z : Nat) : Prop :=
  (0 < x ∧ x < y) ∧ (y < z ∧ z < 100)

fc_fields NestedInv => (x_pos, x_lt_y), y_lt_z, _
fc_fields! NestedInv => flat_x_pos, flat_x_lt_y, _, flat_z_lt_100

theorem fc_fields_skip_and_flatten_test {x y z : Nat} (h : NestedInv x y z) :
    0 < x ∧ x < y ∧ y < z ∧ z < 100 :=
  ⟨NestedInv.flat_x_pos h, NestedInv.x_lt_y h, NestedInv.y_lt_z h, NestedInv.flat_z_lt_100 h⟩

private def BytesPred (a : BitVec 64) (bs : List UInt8) : Mem 64 → Prop :=
  bytes a bs

private def ExistsPred (a : BitVec 64) (v : BitVec 64) : Mem 64 → Prop :=
  fun m => ∃ w : BitVec 64, w = v ∧ cell64 a w m

private def AndPred (a : BitVec 64) (v : BitVec 64) : Mem 64 → Prop :=
  fun m => v.toNat < 10 ∧ cell64 a v m

fc_unfold BytesPred
fc_unfold ExistsPred
fc_unfold AndPred

theorem fc_unfold_bytes_exists_test (a v : BitVec 64) (bs : List UInt8) (R : Mem 64 → Prop)
    (m : Mem 64) (h1 : (BytesPred a bs ⋆ R) m) (h2 : ExistsPred a v m) :
    (bytes a bs ⋆ R) m ∧ cell64 a v m := by
  refine ⟨?_, ?_⟩
  · framecalc
  · framecalc

theorem fc_unfold_and_test (a v : BitVec 64) (m : Mem 64) (h3 : AndPred a v m) :
    cell64 a v m := by
  framecalc

/--
depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (substring := true) in
#print axioms c0_subexpr_bang_wp_test

/--
depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (substring := true) in
#print axioms ghost_fjump_struct_test

/--
depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (substring := true) in
#print axioms fc_unfold_and_test

end LeanQbeTest.T.FrameCalcExtTest
