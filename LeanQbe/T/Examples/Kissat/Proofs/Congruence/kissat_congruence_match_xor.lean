/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_match_xor
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_find
public import LeanQbe.T.Examples.Kissat.Spec.Limits.kissat_sort_u32
public import LeanQbe.T.Examples.Kissat.Src.Congruence
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.Deps
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.MatchHelpers
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.ControlComb

/-!
# Congruence XOR Pattern-Match WP Proof (FrameCalc V2)

Canonical `Func.wp` proof for `kissat_congruence_match_xor` against `congMatchXorSpec`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true
set_option framecalc.foldPk true
set_option framecalc.fcall.v2 true

namespace LeanQbe.T.Examples.Kissat.Proofs.Congruence

open Std.Sat
open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Src.Congruence
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Limits
open LeanQbe.T.Examples.Kissat.Spec.Congruence
open LeanQbe.T.Examples.Kissat.Spec.Dense

private theorem mx_arrSet0_eq (h : FullHdr) (vs : ArrVals) :
    ArrSet h congMatchXorArrs vs =
      (array (t := i32) h.scratch_buf vs.scratch_buf ⋆
        array (t := i32) h.repr vs.repr ⋆
        array (t := i8) h.values vs.values ⋆
        array (t := i32) h.tmp_lits vs.tmp_lits ⋆
        array (t := i32) h.min_clr vs.min_clr) := by
  simp only [congMatchXorArrs, ArrSet.cons, ArrSet.nil, arrAtom, sep_emp, sep_assoc]

private theorem mx_arrSet_eq (h : FullHdr) (vs : ArrVals)
    (repr' mclr' : List (BitVec 32)) :
    ArrSet h congMatchXorArrs ((vs.set .repr repr').set .min_clr mclr') =
      (array (t := i32) h.scratch_buf vs.scratch_buf ⋆
        array (t := i32) h.repr repr' ⋆
        array (t := i8) h.values vs.values ⋆
        array (t := i32) h.tmp_lits vs.tmp_lits ⋆
        array (t := i32) h.min_clr mclr') := by
  rw [mx_arrSet0_eq]; rfl

private abbrev mxHeap (h : FullHdr) (hp : BitVec 64) (vs : ArrVals)
    (repr' mclr' : List (BitVec 32)) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  Eq (h.At hp) ⋆ (array (t := i32) h.scratch_buf vs.scratch_buf ⋆
    array (t := i32) h.repr repr' ⋆ array (t := i8) h.values vs.values ⋆
    array (t := i32) h.tmp_lits vs.tmp_lits ⋆ array (t := i32) h.min_clr mclr') ⋆ R

private def mxLoop1Inv (F_cur : List (List Nat)) (h : FullHdr) (hp : BitVec 64)
    (vs : ArrVals) (scr0 : List (BitVec 32)) (ent : Nat) (R : Mem 64 → Prop) :
    Tup Val [i32, i32, i32] → Mem 64 → Prop
  | (flip_neg, ua_out, j, _), mc =>
    ua_out.toNat ≤ j.toNat ∧
    ∃ (repr1 mclr1 : List (BitVec 32)),
      repr1.length = 2 * h.max_vars.toNat ∧ mclr1.length = h.max_vars.toNat ∧
      CongReprInv F_cur (2 * h.cur_vars.toNat) repr1 ∧
      (flip_neg = 0#32 ∨ flip_neg = 1#32) ∧
      (∀ k, k < ua_out.toNat → (mclr1[k]?.getD 0#32).toNat < 2 * h.cur_vars.toNat) ∧
      (∀ α, CNF.Sat α (cnfOfClauses F_cur) →
        ((flip_neg == 1#32) !=
          xorEvalList α (List.map BitVec.toNat (List.take ua_out.toNat mclr1))) =
        xorEvalList α
          (List.map BitVec.toNat (List.take j.toNat (List.drop (ent + 2) scr0)))) ∧
      mxHeap h hp vs repr1 mclr1 R mc

private def mxDedupInv (h : FullHdr) (hp : BitVec 64) (vs : ArrVals)
    (repr1 mclr2 : List (BitVec 32)) (ua_out : Nat) (R : Mem 64 → Prop) :
    Tup Val [i32, i32] → Mem 64 → Prop
  | (k, w, _), mc =>
    k.toNat ≤ ua_out ∧ w.toNat ≤ k.toNat ∧
    ∃ mclr3 : List (BitVec 32),
      mclr3.length = h.max_vars.toNat ∧
      (∀ j, k.toNat ≤ j → j < ua_out → mclr3[j]? = mclr2[j]?) ∧
      (∀ j, j < w.toNat → (mclr3[j]?.getD 0#32).toNat < 2 * h.cur_vars.toNat) ∧
      (∀ α, xorEvalList α (List.map BitVec.toNat
          (List.take w.toNat mclr3 ++ List.take (ua_out - k.toNat) (List.drop k.toNat mclr2))) =
        xorEvalList α (List.map BitVec.toNat (List.take ua_out mclr2))) ∧
      mxHeap h hp vs repr1 mclr3 R mc

private theorem mx_loop1_const_core {F_cur : List (List Nat)} {h : FullHdr} {hp : BitVec 64}
    {vs : ArrVals} {scr0 : List (BitVec 32)} {ent : Nat} {R : Mem 64 → Prop}
    {mword j ua_out flip_neg fn' gl r : BitVec 32} {repr2 mclr1 : List (BitVec 32)}
    {m2 : Mem 64}
    (hj_lt : j.toNat < congGateArity mword) (har_le4 : congGateArity mword ≤ 4)
    (hscr_len : ent + 2 + congGateArity mword ≤ scr0.length)
    (hgl_eq : scr0[ent + 2 + j.toNat]? = some gl)
    (heq_gl : LitEquiv (cnfOfClauses F_cur) gl.toNat r.toNat)
    (hua_j : ua_out.toNat ≤ j.toNat) (hrl2 : repr2.length = 2 * h.max_vars.toNat)
    (hmcl1 : mclr1.length = h.max_vars.toNat)
    (hrepr2 : CongReprInv F_cur (2 * h.cur_vars.toNat) repr2)
    (hf' : fn' = 0#32 ∨ fn' = 1#32)
    (hstep : ∀ α, CNF.Sat α (cnfOfClauses F_cur) →
      (fn' == 1#32) = ((flip_neg == 1#32) != evalLitVal α r.toNat))
    (hm1_lt : ∀ k, k < ua_out.toNat → (mclr1[k]?.getD 0#32).toNat < 2 * h.cur_vars.toNat)
    (hinv1 : ∀ α, CNF.Sat α (cnfOfClauses F_cur) →
      ((flip_neg == 1#32) !=
        xorEvalList α (List.map BitVec.toNat (List.take ua_out.toNat mclr1))) =
      xorEvalList α
        (List.map BitVec.toNat (List.take j.toNat (List.drop (ent + 2) scr0))))
    (hmc2 : mxHeap h hp vs repr2 mclr1 R m2) :
    mxLoop1Inv F_cur h hp vs scr0 ent R (fn', ua_out, j + 1#32, ()) m2 := by
  have hj1 : (j + 1#32).toNat = j.toNat + 1 := by bv_omega
  dsimp only [mxLoop1Inv]
  rw [hj1]
  refine ⟨by omega, repr2, mclr1, hrl2, hmcl1, hrepr2, hf', hm1_lt,
    mh_xorMatch_step_const (by omega) hgl_eq heq_gl hstep hinv1, hmc2⟩

private theorem mx_loop1_pos_step {F_cur : List (List Nat)} {h : FullHdr} {hp : BitVec 64}
    {vs : ArrVals} {scr0 : List (BitVec 32)} {ent : Nat} {R : Mem 64 → Prop}
    {mword j ua_out flip_neg gl r : BitVec 32} {repr2 mclr1 : List (BitVec 32)}
    {m2 : Mem 64}
    (hvals : CongValsSound F_cur h.cur_vars.toNat vs.values)
    (hvl : vs.values.length = 2 * h.max_vars.toNat) (hcv_le : h.cur_vars.toNat ≤ h.max_vars.toNat)
    (hj_lt : j.toNat < congGateArity mword) (har_le4 : congGateArity mword ≤ 4)
    (hscr_len : ent + 2 + congGateArity mword ≤ scr0.length)
    (hgl_eq : scr0[ent + 2 + j.toNat]? = some gl)
    (heq_gl : LitEquiv (cnfOfClauses F_cur) gl.toNat r.toNat)
    (hr_lt : r.toNat < 2 * h.cur_vars.toNat)
    (hsgt : BitVec.slt 0#32 (BitVec.signExtend 32 (vs.values[r.toNat]'(by omega))))
    (hua_j : ua_out.toNat ≤ j.toNat) (hrl2 : repr2.length = 2 * h.max_vars.toNat)
    (hmcl1 : mclr1.length = h.max_vars.toNat)
    (hrepr2 : CongReprInv F_cur (2 * h.cur_vars.toNat) repr2)
    (hf1 : flip_neg = 0#32 ∨ flip_neg = 1#32)
    (hm1_lt : ∀ k, k < ua_out.toNat → (mclr1[k]?.getD 0#32).toNat < 2 * h.cur_vars.toNat)
    (hinv1 : ∀ α, CNF.Sat α (cnfOfClauses F_cur) →
      ((flip_neg == 1#32) !=
        xorEvalList α (List.map BitVec.toNat (List.take ua_out.toNat mclr1))) =
      xorEvalList α
        (List.map BitVec.toNat (List.take j.toNat (List.drop (ent + 2) scr0))))
    (hmc2 : mxHeap h hp vs repr2 mclr1 R m2) :
    mxLoop1Inv F_cur h hp vs scr0 ent R (flip_neg ^^^ 1#32, ua_out, j + 1#32, ()) m2 := by
  have hr_dom := hvals.domain r.toNat hr_lt
  rw [List.getElem?_eq_getElem (by omega), Option.getD_some] at hr_dom
  have hv1 : vs.values[r.toNat]?.getD 0#8 = 1#8 := by
    rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
    exact (mh_sext32_sgt0_iff hr_dom).mp hsgt
  exact mx_loop1_const_core hj_lt har_le4 hscr_len hgl_eq heq_gl hua_j hrl2 hmcl1 hrepr2
    (by rcases hf1 with rfl | rfl <;> decide)
    (fun α hα => by
      rw [cg_entails_eval_true (hvals.true_sound r.toNat hr_lt hv1) hα]
      rcases hf1 with rfl | rfl <;> decide)
    hm1_lt hinv1 hmc2

private theorem mx_loop1_neg_step {F_cur : List (List Nat)} {h : FullHdr} {hp : BitVec 64}
    {vs : ArrVals} {scr0 : List (BitVec 32)} {ent : Nat} {R : Mem 64 → Prop}
    {mword j ua_out flip_neg gl r : BitVec 32} {repr2 mclr1 : List (BitVec 32)}
    {m2 : Mem 64}
    (hvals : CongValsSound F_cur h.cur_vars.toNat vs.values)
    (hvl : vs.values.length = 2 * h.max_vars.toNat) (hcv_le : h.cur_vars.toNat ≤ h.max_vars.toNat)
    (hj_lt : j.toNat < congGateArity mword) (har_le4 : congGateArity mword ≤ 4)
    (hscr_len : ent + 2 + congGateArity mword ≤ scr0.length)
    (hgl_eq : scr0[ent + 2 + j.toNat]? = some gl)
    (heq_gl : LitEquiv (cnfOfClauses F_cur) gl.toNat r.toNat)
    (hr_lt : r.toNat < 2 * h.cur_vars.toNat)
    (hne0 : BitVec.signExtend 32 (vs.values[r.toNat]'(by omega)) ≠ 0#32)
    (hnsgt : ¬ BitVec.slt 0#32 (BitVec.signExtend 32 (vs.values[r.toNat]'(by omega))))
    (hua_j : ua_out.toNat ≤ j.toNat) (hrl2 : repr2.length = 2 * h.max_vars.toNat)
    (hmcl1 : mclr1.length = h.max_vars.toNat)
    (hrepr2 : CongReprInv F_cur (2 * h.cur_vars.toNat) repr2)
    (hf1 : flip_neg = 0#32 ∨ flip_neg = 1#32)
    (hm1_lt : ∀ k, k < ua_out.toNat → (mclr1[k]?.getD 0#32).toNat < 2 * h.cur_vars.toNat)
    (hinv1 : ∀ α, CNF.Sat α (cnfOfClauses F_cur) →
      ((flip_neg == 1#32) !=
        xorEvalList α (List.map BitVec.toNat (List.take ua_out.toNat mclr1))) =
      xorEvalList α
        (List.map BitVec.toNat (List.take j.toNat (List.drop (ent + 2) scr0))))
    (hmc2 : mxHeap h hp vs repr2 mclr1 R m2) :
    mxLoop1Inv F_cur h hp vs scr0 ent R (flip_neg, ua_out, j + 1#32, ()) m2 := by
  have hr_dom := hvals.domain r.toNat hr_lt
  rw [List.getElem?_eq_getElem (by omega), Option.getD_some] at hr_dom
  have hvff : vs.values[r.toNat]?.getD 0#8 = 255#8 := by
    rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
    rcases hr_dom with h0 | h1 | hff
    · exact absurd (by rw [h0]; rfl) hne0
    · exact absurd ((mh_sext32_sgt0_iff (Or.inr (Or.inl h1))).mpr h1) hnsgt
    · exact hff
  exact mx_loop1_const_core hj_lt har_le4 hscr_len hgl_eq heq_gl hua_j hrl2 hmcl1 hrepr2
    hf1 (fun α hα => by
      rw [cg_entails_neg_eval_false (hvals.false_sound r.toNat hr_lt hvff) hα]
      rcases hf1 with rfl | rfl <;> decide)
    hm1_lt hinv1 hmc2

private theorem mx_loop1_unassigned_step {F_cur : List (List Nat)} {h : FullHdr} {hp : BitVec 64}
    {vs : ArrVals} {scr0 : List (BitVec 32)} {ent : Nat} {R : Mem 64 → Prop}
    {mword j ua_out flip_neg gl r : BitVec 32} {repr2 mclr1 mclr1' : List (BitVec 32)}
    {m2 : Mem 64}
    (hcv_le : h.cur_vars.toNat ≤ h.max_vars.toNat) (hj_lt : j.toNat < congGateArity mword)
    (har_le : congGateArity mword ≤ h.cur_vars.toNat) (har_le4 : congGateArity mword ≤ 4)
    (hscr_len : ent + 2 + congGateArity mword ≤ scr0.length)
    (hgl_eq : scr0[ent + 2 + j.toNat]? = some gl)
    (heq_gl : LitEquiv (cnfOfClauses F_cur) gl.toNat r.toNat)
    (hr_lt : r.toNat < 2 * h.cur_vars.toNat) (hua_j : ua_out.toNat ≤ j.toNat)
    (hrl2 : repr2.length = 2 * h.max_vars.toNat) (hmcl1 : mclr1.length = h.max_vars.toNat)
    (hrepr2 : CongReprInv F_cur (2 * h.cur_vars.toNat) repr2)
    (hf1 : flip_neg = 0#32 ∨ flip_neg = 1#32)
    (hm1_lt : ∀ k, k < ua_out.toNat → (mclr1[k]?.getD 0#32).toNat < 2 * h.cur_vars.toNat)
    (hinv1 : ∀ α, CNF.Sat α (cnfOfClauses F_cur) →
      ((flip_neg == 1#32) !=
        xorEvalList α (List.map BitVec.toNat (List.take ua_out.toNat mclr1))) =
      xorEvalList α
        (List.map BitVec.toNat (List.take j.toNat (List.drop (ent + 2) scr0))))
    (hmclr' : mclr1' = mclr1.set ua_out.toNat (r &&& ~~~1#32))
    (hmc_s : mxHeap h hp vs repr2 mclr1' R m2) :
    mxLoop1Inv F_cur h hp vs scr0 ent R
      (flip_neg ^^^ (r &&& 1#32), ua_out + 1#32, j + 1#32, ()) m2 := by
  subst hmclr'
  have hstep := mh_xorMatch_step_unassigned (by omega) hgl_eq (by omega) heq_gl hf1 hinv1
  have hr_ev : (r &&& ~~~1#32).toNat < 2 * h.cur_vars.toNat := by
    have hle : (r &&& ~~~1#32).toNat ≤ r.toNat := by
      rw [BitVec.toNat_and]; exact Nat.and_le_left
    omega
  have hua1 : (ua_out + 1#32).toNat = ua_out.toNat + 1 := by bv_omega
  have hj1 : (j + 1#32).toNat = j.toNat + 1 := by bv_omega
  dsimp only [mxLoop1Inv]
  rw [hj1, hua1]
  refine ⟨by omega, repr2, mclr1.set ua_out.toNat (r &&& ~~~1#32), hrl2, by simp [hmcl1],
    hrepr2, hstep.1, fun k hk => ?_, hstep.2, hmc_s⟩
  by_cases hku : k = ua_out.toNat
  · subst hku
    rw [List.getElem?_eq_getElem (by simp [hmcl1]; omega), Option.getD_some,
      List.getElem_set_self]
    exact hr_ev
  · rw [List.getElem?_set_ne (by omega)]; exact hm1_lt k (by omega)

private theorem mx_dedup_push_step {h : FullHdr} {hp : BitVec 64} {vs : ArrVals}
    {repr1 mclr2 mclr3 mclr3' : List (BitVec 32)} {R : Mem 64 → Prop} {k w ua_out : BitVec 32}
    {mk : Mem 64}
    (hmcl2 : mclr2.length = h.max_vars.toNat) (hmcl3 : mclr3.length = h.max_vars.toNat)
    (_hk_le : k.toNat ≤ ua_out.toNat) (hwk : w.toNat ≤ k.toNat) (hk_lt : k.toNat < ua_out.toNat)
    (hua_m : ua_out.toNat ≤ h.max_vars.toNat)
    (htail3 : ∀ j, k.toNat ≤ j → j < ua_out.toNat → mclr3[j]? = mclr2[j]?)
    (hm2_lt : ∀ j, j < ua_out.toNat → (mclr2[j]?.getD 0#32).toNat < 2 * h.cur_vars.toNat)
    (hm3_lt : ∀ j, j < w.toNat → (mclr3[j]?.getD 0#32).toNat < 2 * h.cur_vars.toNat)
    (hxor3 : ∀ α, xorEvalList α (List.map BitVec.toNat
        (List.take w.toNat mclr3 ++
          List.take (ua_out.toNat - k.toNat) (List.drop k.toNat mclr2))) =
      xorEvalList α (List.map BitVec.toNat (List.take ua_out.toNat mclr2)))
    (hmclr' : mclr3' = mclr3.set w.toNat (mclr3[k.toNat]'(by omega)))
    (hmk_s : mxHeap h hp vs repr1 mclr3' R mk) :
    k.toNat < (k + 1#32).toNat ∧
      mxDedupInv h hp vs repr1 mclr2 ua_out.toNat R (k + 1#32, w + 1#32, ()) mk := by
  subst hmclr'
  have hpush := mh_xorMatch_dedup_push_inv hmcl3 hwk (by omega) hk_lt (by omega) (by omega)
    htail3 hxor3
  have hk1 : (k + 1#32).toNat = k.toNat + 1 := by bv_omega
  have hw1 : (w + 1#32).toNat = w.toNat + 1 := by bv_omega
  refine ⟨by bv_omega, by bv_omega, by bv_omega,
    mclr3.set w.toNat (mclr3[k.toNat]'(by omega)), by simp [hmcl3],
    fun j hj1 hj2 => hpush.1 j (by bv_omega) hj2, fun j hj => ?_, ?_, hmk_s⟩
  · by_cases hjw : j = w.toNat
    · subst hjw
      rw [List.getElem?_eq_getElem (by simp [hmcl3]; omega), Option.getD_some,
        List.getElem_set_self]
      have hq := htail3 k.toNat (Nat.le_refl _) hk_lt
      rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega),
        Option.some_inj] at hq
      rw [hq]
      have hm2k := hm2_lt k.toNat hk_lt
      rwa [List.getElem?_eq_getElem (by omega), Option.getD_some] at hm2k
    · rw [List.getElem?_set_ne (by omega)]; exact hm3_lt j (by bv_omega)
  · rw [hk1, hw1]; exact hpush.2

private abbrev mxRawTrueExpr {V : Ty → Type} {L : List Ty → Type}
    (scr_p tmp_p : V i64) (ent ua ea_bv : V i32) : Expr V L [i32] :=
  .group (sig := [[]]) (fun _Js => .cons (fun _ =>
  .group (sig := [[i32]]) (fun Jl => .cons (fun pj =>
  .let_ ⟨.cmp .ult i32 .bool rfl, (.var pj.fst, (.var ua, ()))⟩ fun cj =>
  .jnz (.var cj.fst) (
    .let_ ⟨.zext 32 64, (.var ent, ())⟩ fun e0 =>
    .let_ ⟨.add i64, (.var e0.fst, (.imm 2, ()))⟩ fun e1 =>
    .let_ ⟨.zext 32 64, (.var pj.fst, ())⟩ fun j0 =>
    .let_ ⟨.add i64, (.var e1.fst, (.var j0.fst, ()))⟩ fun e2 =>
    .let_ ⟨.mul i64, (.var e2.fst, (.imm 4, ()))⟩ fun e3 =>
    .let_ ⟨.add i64, (.var scr_p, (.var e3.fst, ()))⟩ fun e4 =>
    .load i32 (.var e4.fst) fun ld_s =>
    .let_ ⟨.zext 32 64, (.var pj.fst, ())⟩ fun j1 =>
    .let_ ⟨.mul i64, (.var j1.fst, (.imm 4, ()))⟩ fun t0 =>
    .let_ ⟨.add i64, (.var tmp_p, (.var t0.fst, ()))⟩ fun t1 =>
    .load i32 (.var t1.fst) fun ld_t =>
    .let_ ⟨.cmp .ne i32 .bool rfl, (.var ld_s, (.var ld_t, ()))⟩ fun cne =>
    .jnz (.var cne.fst) (.ret (.imm 4294967295, ())) (
      .let_ ⟨.add i32, (.var pj.fst, (.imm 1, ()))⟩ fun j2 =>
      .jump Jl.fst (.var j2.fst, ()))
  ) (
    .let_ ⟨.zext 32 64, (.var ent, ())⟩ fun e0 =>
    .let_ ⟨.mul i64, (.var e0.fst, (.imm 4, ()))⟩ fun e1 =>
    .let_ ⟨.add i64, (.var scr_p, (.var e1.fst, ()))⟩ fun e2 =>
    .load i32 (.var e2.fst) fun ld_lhs =>
    .ret (.var ld_lhs, ()))
  ) .nil) fun Jl => .jump Jl.fst (.imm 0, ())
  ) .nil) fun Js =>
  .let_ ⟨.cmp .ult i32 .bool rfl, (.var ua, (.var ea_bv, ()))⟩ fun c1 =>
  .jnz (.var c1.fst) (
    .let_ ⟨.zext 32 64, (.var ent, ())⟩ fun e0 =>
    .let_ ⟨.add i64, (.var e0.fst, (.imm 2, ()))⟩ fun e1 =>
    .let_ ⟨.zext 32 64, (.var ua, ())⟩ fun u0 =>
    .let_ ⟨.add i64, (.var e1.fst, (.var u0.fst, ()))⟩ fun e2 =>
    .let_ ⟨.mul i64, (.var e2.fst, (.imm 4, ()))⟩ fun e3 =>
    .let_ ⟨.add i64, (.var scr_p, (.var e3.fst, ()))⟩ fun e4 =>
    .load i32 (.var e4.fst) fun ld =>
    .let_ ⟨.cmp .ne i32 .bool rfl, (.var ld, (.imm 4294967295, ()))⟩ fun c2 =>
    .jnz (.var c2.fst) (.ret (.imm 4294967295, ())) (.jump Js.fst ())
  ) (.jump Js.fst ())

private theorem mx_raw_true_wp {Γ : Env} {Q : Post [i32]} {X : XPost}
    {F_cur : List (List Nat)} {h : FullHdr} {hp : BitVec 64} {vs : ArrVals}
    {scr0 : List (BitVec 32)} {g_len eff_arity : Nat} {ent ua ea_bv lhs mword : BitVec 32}
    {R : Mem 64 → Prop} {m0 : Mem 64}
    (hcv_bd : 2 * h.cur_vars.toNat < (0xFFFFFFFF#32).toNat)
    (hsl : vs.scratch_buf.length = h.scratch_cap.toNat) (hg_le : g_len ≤ h.scratch_cap.toNat)
    (htl : vs.tmp_lits.length = h.max_vars.toNat) (hcv_le : h.cur_vars.toNat ≤ h.max_vars.toNat)
    (hua_ge2 : 2 ≤ ua.toNat) (hua_le4 : ua.toNat ≤ 4)
    (hua_le : ua.toNat ≤ h.cur_vars.toNat) (hua_ar : ua.toNat ≤ congGateArity mword)
    (hea_eq : ea_bv.toNat = congGateArity mword)
    (hge_g : ent.toNat + 2 + congGateArity mword ≤ g_len)
    (hscr_len : ent.toNat + 2 + congGateArity mword ≤ scr0.length)
    (hlhs : scr0[ent.toNat]? = some lhs) (hlhs_lt : lhs.toNat < 2 * h.cur_vars.toNat)
    (hscr_eq : ∀ idx < g_len, vs.scratch_buf[idx]? = scr0[idx]?)
    (heff_ge2 : 2 ≤ eff_arity) (heff_le : eff_arity ≤ congGateArity mword)
    (har_le4 : congGateArity mword ≤ 4)
    (heff_term : eff_arity < congGateArity mword →
      scr0[ent.toNat + 2 + eff_arity]? = some 0xFFFFFFFF#32)
    (heff_rhs : ∀ k < eff_arity, ∃ r : BitVec 32,
      scr0[ent.toNat + 2 + k]? = some r ∧ r ≠ 0xFFFFFFFF#32 ∧ r.toNat < 2 * h.cur_vars.toNat)
    (hxor : XorListGateDef (cnfOfClauses F_cur) lhs.toNat
      (((scr0.drop (ent.toNat + 2)).take eff_arity).map BitVec.toNat))
    (htmp_lt : ∀ k < ua.toNat, (vs.tmp_lits[k]?.getD 0#32).toNat < 2 * h.cur_vars.toNat)
    (hm0 : mxHeap h hp vs vs.repr vs.min_clr R m0)
    (hfail : ∀ m', mxHeap h hp vs vs.repr vs.min_clr R m' → Q (0xFFFFFFFF#32, ()) m')
    (hsucc : ∀ m', (2 ≤ ua.toNat ∧ ua.toNat ≤ 4 ∧ lhs.toNat < 2 * h.cur_vars.toNat ∧
      ∀ α, CNF.Sat α (cnfOfClauses F_cur) →
        evalLitVal α lhs.toNat =
          xorEvalList α ((vs.tmp_lits.take ua.toNat).map BitVec.toNat)) →
      mxHeap h hp vs vs.repr vs.min_clr R m' → Q (lhs, ()) m') :
    wp Γ Q X (mxRawTrueExpr h.scratch_buf h.tmp_lits ent ua ea_bv) m0 := by
  unfold mxRawTrueExpr
  sym =>
    fsteps_nogrp
    ftactic =>
        refine wp_join_group (ts := [])
          (fun _ m => m = m0 ∧ (ua.toNat < congGateArity mword →
            scr0[ent.toNat + 2 + ua.toNat]? = some 0xFFFFFFFF#32)) ?_ ?_
        · rintro _ ⟨⟩ mj ⟨rfl, hua_term⟩
          rw [Blocks.get_here]
          sym =>
            fsteps_nogrp
            ftactic =>
              refine wp_loop_inv (ts := [i32])
                (fun (j, ()) mc => j.toNat ≤ ua.toNat ∧
                  (∀ idx < j.toNat,
                    scr0[ent.toNat + 2 + idx]?.getD 0#32 = vs.tmp_lits[idx]?.getD 0#32) ∧
                  mc = mj)
                (fun (j, ()) _ => ua.toNat - j.toNat)
                (fun Jj hJj => by
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      exact ⟨Nat.zero_le _, fun _ hi => absurd hi (Nat.not_lt_zero _), rfl⟩)
                (fun Jj ⟨j, ()⟩ mc ⟨hj_le, hmatch, rfl⟩ ihj => by
                  rw [Blocks.get_here]
                  sym =>
                    fsteps_nogrp
                    · ftactic => exact hfail mc hm0
                    · ftactic => bv_omega
                    · ftactic =>
                        have hj_lt : j.toNat < ua.toNat := by bv_omega
                        have hj1 : (j + 1).toNat = j.toNat + 1 := by bv_omega
                        refine ⟨by rw [hj1]; omega, fun idx hidx => ?_, rfl⟩
                        by_cases he : idx = j.toNat
                        · subst he
                          rw [← hscr_eq (ent.toNat + 2 + j.toNat) (by omega),
                            List.getElem?_eq_getElem (by omega),
                            List.getElem?_eq_getElem (by omega),
                            Option.getD_some, Option.getD_some]
                          simpa only [show ent.toNat + 2 + j.toNat = ent.toNat + j.toNat + 2
                            by omega] using hc
                        · exact hmatch idx (by omega)
                    · ftactic =>
                        have hj_eq : j.toNat = ua.toNat := by bv_omega
                        rw [hj_eq] at hmatch
                        have hpost := mh_xorMatch_raw_post hcv_bd heff_ge2 heff_le hua_ar
                          har_le4 (by omega) (by omega) hua_term heff_term heff_rhs htmp_lt
                          hmatch hxor
                        have hlhs_buf : vs.scratch_buf[ent.toNat]'(by omega) = lhs := by
                          have hs := hscr_eq ent.toNat (by omega)
                          rw [List.getElem?_eq_getElem (by omega), hlhs, Option.some_inj] at hs
                          exact hs
                        rw [hlhs_buf]
                        exact hsucc mc ⟨hua_ge2, hua_le4, hlhs_lt, hpost.2.2⟩ hm0)
        · intro Jp hJp
          sym =>
            fsteps_nogrp
            · ftactic => exact hfail m0 hm0
            · ftactic =>
                refine ⟨rfl, fun hlt => ?_⟩
                have hscr_u := hscr_eq (ent.toNat + 2 + ua.toNat) (by omega)
                rw [List.getElem?_eq_getElem (by omega)] at hscr_u
                rw [← hscr_u]
                have hc' := hc
                simp only [show ent.toNat + ua.toNat + 2 =
                  ent.toNat + 2 + ua.toNat by omega] at hc'
                rw [hc']; rfl
            · ftactic => exact ⟨rfl, fun hlt => absurd hlt (by rw [← hea_eq]; bv_omega)⟩

public theorem kissat_congruence_match_xor_wp {Γ : Env}
    (hFind : Γ.Has "kissat_congruence_find" congFindSpec)
    (hSort : Γ.Has "kissat_sort_u32" sortU32Spec) :
    ∀ args m Q X,
      congMatchXorSpec args m Q X →
        Func.wp Γ kissat_congruence_match_xor_body args m Q X := by
  rintro ⟨hp, ent, ua, raw, _⟩ m0 Q X ⟨maxA, F_cur, h, vs, scr0, g_len, R,
    _, hmaxv, hcv_le, hscap, hlen, hvals, hrepr, hcv2, hg_le, hscr_eq, hgat, htag,
    hraw_false, hua_le, htmp_lt, hm0, hQ⟩
  unfold dimacsBound at hmaxv hscap
  obtain ⟨lhs, mword, eff_arity, hlhs, hmword, hlhs_lt, hge_g, har_le, heff_le, heff_term,
    har_bv, heff_rhs, hxor_ng⟩ := mh_xorMatch_gate_facts hgat htag
  have hrl : vs.repr.length = 2 * h.max_vars.toNat := hlen .repr (by decide)
  have hml : vs.min_clr.length = h.max_vars.toNat := hlen .min_clr (by decide)
  have htl : vs.tmp_lits.length = h.max_vars.toNat := hlen .tmp_lits (by decide)
  have hvl : vs.values.length = 2 * h.max_vars.toNat := hlen .values (by decide)
  have hsl : vs.scratch_buf.length = h.scratch_cap.toNat := hlen .scratch_buf (by decide)
  have hscr_len : ent.toNat + 2 + congGateArity mword ≤ scr0.length := by
    have hidx : ent.toNat + 2 + congGateArity mword - 1 < g_len := by omega
    have hs := hscr_eq _ hidx
    rw [List.getElem?_eq_getElem (by omega)] at hs
    by_cases hl : ent.toNat + 2 + congGateArity mword ≤ scr0.length
    · exact hl
    · rw [List.getElem?_eq_none (by omega)] at hs; cases hs
  have hcv_u64 : h.cur_vars.toNat < 2 ^ 64 := h.cur_vars.isLt
  have hmword_buf : vs.scratch_buf[ent.toNat + 1]'(by omega) = mword := by
    apply Option.some.inj
    rw [← List.getElem?_eq_getElem (by omega), hscr_eq _ (by omega), hmword]
  rw [mx_arrSet0_eq] at hm0
  have hfail : ∀ (repr' mclr' : List (BitVec 32)) (m' : Mem 64),
      repr'.length = 2 * h.max_vars.toNat → mclr'.length = h.max_vars.toNat →
      CongReprInv F_cur (2 * h.cur_vars.toNat) repr' →
      mxHeap h hp vs repr' mclr' R m' → Q (0xFFFFFFFF#32, ()) m' := by
    intro repr' mclr' m' hr' hmc' hinv' hm'
    refine hQ 0xFFFFFFFF#32 repr' mclr' m' hr' hmc' hinv'
      (fun h => absurd rfl h) ?_
    rw [mx_arrSet_eq]; exact hm'
  dsimp only [Func.wp, kissat_congruence_match_xor_body]
  sym =>
    fsteps_nogrp
    · ftactic => exact hfail vs.repr vs.min_clr m0 hrl hml hrepr hm0
    · ftactic => exact hfail vs.repr vs.min_clr m0 hrl hml hrepr hm0
    · ftactic => exact hfail vs.repr vs.min_clr m0 hrl hml hrepr hm0
    · ftactic => exact hfail vs.repr vs.min_clr m0 hrl hml hrepr hm0
    · ftactic => exact hfail vs.repr vs.min_clr m0 hrl hml hrepr hm0
    · ftactic => exact hfail vs.repr vs.min_clr m0 hrl hml hrepr hm0
    · ftactic => exact hfail vs.repr vs.min_clr m0 hrl hml hrepr hm0
    · ftactic =>
        have hua_ge2 : 2 ≤ ua.toNat := by bv_omega
        have hua_le4 : ua.toNat ≤ 4 := by bv_omega
        have hng : (mword &&& congGarbFlag) = 0#32 := by
          unfold congGarbFlag
          have hc_garb : vs.scratch_buf[ent.toNat + 1] &&& 67108864#32 = 0#32 := by assumption
          rw [hmword_buf] at hc_garb
          exact hc_garb
        obtain ⟨heff_ge2, har_ge2, har_le4, hxor⟩ := hxor_ng hng
        have hm_mod : mword.toNat % 256 = congGateArity mword := by
          rw [show (256 : Nat) = 2 ^ 8 by rfl, ← Nat.and_two_pow_sub_one_eq_mod]
          simpa [BitVec.toNat_and] using har_bv
        have hua_ar : ua.toNat ≤ congGateArity mword := by
          rw [hmword_buf, hm_mod] at hc; bv_omega
        have hcv_bd : 2 * h.cur_vars.toNat < (0xFFFFFFFF#32).toNat := by
          rw [show (0xFFFFFFFF#32).toNat = 4294967295 from rfl]; omega
        exact mx_raw_true_wp hcv_bd hsl hg_le htl hcv_le hua_ge2 hua_le4 hua_le hua_ar
          (by rw [hmword_buf]; exact har_bv)
          hge_g hscr_len hlhs hlhs_lt hscr_eq heff_ge2 heff_le har_le4 heff_term heff_rhs hxor
          htmp_lt hm0 (fun m' hm' => hfail vs.repr vs.min_clr m' hrl hml hrepr hm')
          (fun m' hsound hm' => hQ lhs vs.repr vs.min_clr m' hrl hml hrepr
            (fun _ => hsound) (by rw [mx_arrSet_eq]; exact hm'))
    · ftactic =>
              have hua_ge2 : 2 ≤ ua.toNat := by bv_omega
              have hua_le4 : ua.toNat ≤ 4 := by bv_omega
              have hng : (mword &&& congGarbFlag) = 0#32 := by
                unfold congGarbFlag
                have hc_garb : vs.scratch_buf[ent.toNat + 1] &&& 67108864#32 = 0#32 := by
                  assumption
                rw [hmword_buf] at hc_garb
                exact hc_garb
              obtain ⟨heff_ge2, har_ge2, har_le4, hxor⟩ := hxor_ng hng
              have hm_mod : mword.toNat % 256 = congGateArity mword := by
                rw [show (256 : Nat) = 2 ^ 8 by rfl, ← Nat.and_two_pow_sub_one_eq_mod]
                simpa [BitVec.toNat_and] using har_bv
              have hrhs := hraw_false hc
              rw [hmword, Option.getD_some] at hrhs
              have hcv_bd : 2 * h.cur_vars.toNat < (0xFFFFFFFF#32).toNat := by
                rw [show (0xFFFFFFFF#32).toNat = 4294967295 from rfl]; omega
              have heff_eq : eff_arity = congGateArity mword :=
                mh_eff_eq_arity_of_all_lt hcv_bd heff_le heff_term hrhs
              rw [heff_eq] at hxor
              refine wp_loop_group
                (fun n xs mc => n = congGateArity mword - xs.snd.snd.fst.toNat ∧
                  xs.snd.snd.fst.toNat ≤ congGateArity mword ∧
                  mxLoop1Inv F_cur h hp vs scr0 ent.toNat R xs mc) ?_ ?_
              · rintro L1 n ⟨flip_neg, ua_out, j, _⟩ mc hL1
                    ⟨rfl, hj_le, hua_j, repr1, mclr1, hrl1, hmcl1, hrepr1, hf1, hm1_lt,
                      hinv1, hmc⟩
                rw [Blocks.get_here]
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      rw [hmword_buf, hm_mod] at hc
                      have hj_lt : j.toNat < congGateArity mword := by bv_omega
                      obtain ⟨gl, hgl_eq, hgl_cv⟩ := hrhs j.toNat hj_lt
                      have hgl_buf : vs.scratch_buf[ent.toNat + j.toNat + 2]'(by omega) = gl := by
                        have hs := hscr_eq (ent.toNat + 2 + j.toNat) (by omega)
                        rw [List.getElem?_eq_getElem (by omega), hgl_eq, Option.some_inj] at hs
                        simpa only [show ent.toNat + j.toNat + 2 = ent.toNat + 2 + j.toNat
                          by omega] using hs
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          refine wp_call_of_spec _ _ ?_; dsimp only [vals, Arg.val]; apply hFind
                          refine ⟨F_cur, 2 * h.cur_vars.toNat, repr1,
                            Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf vs.scratch_buf ⋆
                              array (t := i8) h.values vs.values ⋆
                              array (t := i32) h.tmp_lits vs.tmp_lits ⋆
                              array (t := i32) h.min_clr mclr1 ⋆ R,
                            hrepr1, by rw [hgl_buf]; exact hgl_cv, by framecalc, ?_⟩
                          intro r repr2 m2 hrl2 hrepr2 _ hr_lt heq_gl hm2
                          rw [hgl_buf] at heq_gl
                          have hmc2 : mxHeap h hp vs repr2 mclr1 R m2 := by
                            dsimp only [mxHeap]; framecalc
                          clear hm2
                          sym =>
                            fsteps_nogrp
                            ftactic =>
                              refine wp_join_group (ts := [i32, i32])
                                (fun (fn', uao', _) mj =>
                                  mxLoop1Inv F_cur h hp vs scr0 ent.toNat R
                                    (fn', uao', j + 1#32, ()) mj)
                                (by
                                  rintro _ ⟨fn', uao', _⟩ mj hinv_nxt
                                  rw [Blocks.get_here]
                                  sym =>
                                    fsteps_nogrp
                                    ftactic =>
                                      exact hL1 (congGateArity mword - (j + 1#32).toNat)
                                        (fn', uao', j + 1#32, ()) mj (by bv_omega)
                                        ⟨rfl, by bv_omega, hinv_nxt⟩)
                                (fun J1 hJ1 => by
                                  sym =>
                                    fsteps
                                    · ftactic =>
                                        exact mx_loop1_pos_step hvals hvl hcv_le hj_lt har_le4
                                          hscr_len hgl_eq heq_gl hr_lt hc hua_j (hrl2.trans hrl1)
                                          hmcl1 hrepr2 hf1 hm1_lt hinv1 hmc2
                                    · ftactic =>
                                        exact mx_loop1_neg_step hvals hvl hcv_le hj_lt har_le4
                                          hscr_len hgl_eq heq_gl hr_lt (by assumption)
                                          (by rw [hc]; decide) hua_j (hrl2.trans hrl1) hmcl1
                                          hrepr2 hf1 hm1_lt hinv1 hmc2
                                    · ftactic =>
                                        exact mx_loop1_unassigned_step hcv_le hj_lt har_le har_le4
                                          hscr_len hgl_eq heq_gl hr_lt hua_j (hrl2.trans hrl1) hmcl1
                                          hrepr2 hf1 hm1_lt hinv1 (by assumption)
                                          (by dsimp only [mxHeap]; framecalc))
                  · ftactic => exact hfail repr1 mclr1 mc hrl1 hmcl1 hrepr1 hmc
                  · ftactic =>
                      have hj_eq : j.toNat = congGateArity mword := by
                        rw [hmword_buf, hm_mod] at *; bv_omega
                      rw [hj_eq] at hua_j hinv1
                      refine wp_join_group (ts := ([] : List Ty)) (fun _ m2 =>
                          ∃ mclr2 : List (BitVec 32), mclr2.length = h.max_vars.toNat ∧
                            (List.take ua_out.toNat mclr2).Perm
                              (List.take ua_out.toNat mclr1) ∧
                            (∀ k, k < ua_out.toNat →
                              (mclr2[k]?.getD 0#32).toNat < 2 * h.cur_vars.toNat) ∧
                            mxHeap h hp vs repr1 mclr2 R m2)
                        (by
                              rintro _ _ m2 ⟨mclr2, hmcl2, hperm, hm2_lt, hm2⟩
                              rw [Blocks.get_here]
                              sym =>
                                fsteps_nogrp
                                · ftactic =>
                                    refine wp_loop_group
                                      (fun nk xsk mk => nk = ua_out.toNat - xsk.fst.toNat ∧
                                        mxDedupInv h hp vs repr1 mclr2 ua_out.toNat R xsk mk)
                                      (by
                                  rintro L2 nk ⟨k, w, _⟩ mk hL2
                                    ⟨rfl, hk_le, hwk, mclr3, hmcl3, htail3, hm3_lt, hxor3, hmk⟩
                                  rw [Blocks.get_here]
                                  sym =>
                                    fsteps_nogrp
                                    · ftactic =>
                                        have hk_lt : k.toNat < ua_out.toNat := by bv_omega
                                        refine wp_join_group (ts := [i32, i32])
                                          (fun (k', w', _) mj => k.toNat < k'.toNat ∧
                                            mxDedupInv h hp vs repr1 mclr2 ua_out.toNat R
                                              (k', w', ()) mj) ?_ ?_
                                        · rintro _ ⟨k', w', _⟩ mj ⟨hk_lt', hinv2⟩
                                          rw [Blocks.get_here]
                                          sym =>
                                            fsteps_nogrp
                                            ftactic =>
                                              have := hinv2.1
                                              exact hL2 (ua_out.toNat - k'.toNat) (k', w', ()) mj
                                                (by bv_omega) ⟨rfl, hinv2⟩
                                        · intro Jd1 hJd1
                                          sym =>
                                            fsteps
                                            · ftactic =>
                                                have hk1_lt : k.toNat + 1 < ua_out.toNat := by
                                                  have := (by assumption : (k + 1#32).toNat <
                                                    ua_out.toNat)
                                                  bv_omega
                                                have heq_p : mclr3[k.toNat]'(by omega) =
                                                    mclr3[k.toNat + 1]'(by omega) := by
                                                  simpa only [show k.toNat + 1 = (k + 1#32).toNat
                                                    by bv_omega] using hc
                                                have hskip := mh_xorMatch_dedup_skip_inv
                                                  hk1_lt (by omega) (by omega) htail3 heq_p hxor3
                                                have hk2 : (k + 2#32).toNat = k.toNat + 2 := by
                                                  bv_omega
                                                refine ⟨by bv_omega, by bv_omega, by bv_omega,
                                                  mclr3, hmcl3,
                                                  fun j hj1 hj2 => htail3 j (by bv_omega) hj2,
                                                  hm3_lt, hk2 ▸ hskip, hmk⟩
                                            · ftactic =>
                                                exact mx_dedup_push_step hmcl2 hmcl3 hk_le hwk
                                                  hk_lt (by omega) htail3 hm2_lt hm3_lt hxor3
                                                  (by assumption)
                                                  (by dsimp only [mxHeap]; framecalc)
                                            · ftactic =>
                                                exact mx_dedup_push_step hmcl2 hmcl3 hk_le hwk
                                                  hk_lt (by omega) htail3 hm2_lt hm3_lt hxor3
                                                  (by assumption)
                                                  (by dsimp only [mxHeap]; framecalc)
                                    · ftactic => exact hfail repr1 mclr3 mk hrl1 hmcl3 hrepr1 hmk
                                    · ftactic =>
                                        have hk_eq : k.toNat = ua_out.toNat := by bv_omega
                                        have hw_nat : w.toNat = ua.toNat := by bv_omega
                                        refine wp_loop_group
                                          (fun nc xsc mc3 => mc3 = mk ∧
                                            xsc.fst.toNat ≤ ua.toNat ∧
                                            nc = ua.toNat - xsc.fst.toNat ∧
                                            ∀ j, j < xsc.fst.toNat →
                                              mclr3[j]?.getD 0#32 =
                                              vs.tmp_lits[j]?.getD 0#32)
                                          (by
                                                rintro L3 nc ⟨jc, _⟩ mc3 hL3
                                                  ⟨rfl, hjc_le, rfl, heq_jc⟩
                                                rw [Blocks.get_here]
                                                sym =>
                                                  fsteps_nogrp
                                                  · ftactic =>
                                                      exact hfail repr1 mclr3 mc3 hrl1 hmcl3 hrepr1
                                                        hmk
                                                  · ftactic =>
                                                      refine hL3 (ua.toNat - (jc + 1#32).toNat)
                                                        (jc + 1#32, ()) mc3 (by bv_omega)
                                                        ⟨rfl, by bv_omega, rfl, fun j hj => ?_⟩
                                                      by_cases hjc : j = jc.toNat
                                                      · subst hjc
                                                        rw [List.getElem?_eq_getElem (by omega),
                                                          List.getElem?_eq_getElem (by omega),
                                                          Option.getD_some, Option.getD_some]
                                                        exact hc
                                                      · exact heq_jc j (by bv_omega)
                                                  · ftactic =>
                                                      have hjc_eq : jc.toNat = ua.toNat := by
                                                        bv_omega
                                                      rw [hjc_eq] at heq_jc
                                                      have hlhs_buf :
                                                          vs.scratch_buf[ent.toNat]'(by omega) =
                                                          lhs := by
                                                        apply Option.some.inj
                                                        rw [← List.getElem?_eq_getElem (by omega),
                                                          hscr_eq _ (by omega), hlhs]
                                                      sym =>
                                                        fsteps_nogrp
                                                        ftactic =>
                                                          refine wp_call_of_spec _ _ ?_
                                                          dsimp only [vals, Arg.val]; apply hFind
                                                          refine ⟨F_cur, 2 * h.cur_vars.toNat,
                                                            repr1,
                                                            Eq (h.At hp) ⋆
                                                              array (t := i32) h.scratch_buf
                                                                vs.scratch_buf ⋆
                                                              array (t := i8) h.values vs.values ⋆
                                                              array (t := i32) h.tmp_lits
                                                                vs.tmp_lits ⋆
                                                              array (t := i32) h.min_clr mclr3 ⋆ R,
                                                            hrepr1, by rw [hlhs_buf]; exact hlhs_lt,
                                                            by framecalc, ?_⟩
                                                          intro lhs_rep repr' m' hrl' hrepr' _
                                                            hr_lt heq_lhs hm'
                                                          rw [hlhs_buf] at heq_lhs
                                                          sym =>
                                                            fsteps_nogrp
                                                            ftactic =>
                                                              have hdd_eq : ∀ α, xorEvalList α
                                                                  (List.map BitVec.toNat
                                                                    (List.take ua.toNat mclr3 ++
                                                                     List.take
                                                                       (ua_out.toNat - ua_out.toNat)
                                                                       (List.drop ua_out.toNat
                                                                         mclr2))) =
                                                                  xorEvalList α
                                                                    (List.map BitVec.toNat
                                                                      (List.take ua_out.toNat
                                                                        mclr2)) := by
                                                                intro α; have hh := hxor3 α
                                                                rw [hk_eq, hw_nat] at hh; exact hh
                                                              have hsound := mh_xorMatch_sound_post
                                                                hxor heq_lhs hf1 hinv1 hperm
                                                                hdd_eq (by omega) (by omega) heq_jc
                                                                hr_lt
                                                              refine hQ (lhs_rep ^^^ flip_neg) repr'
                                                                mclr3 m' (hrl'.trans hrl1) hmcl3
                                                                hrepr' (fun _ =>
                                                                  ⟨hua_ge2, hua_le4, hsound⟩) ?_
                                                              rw [mx_arrSet_eq]; framecalc)
                                                (fun J3 hJ3 => hJ3 ua.toNat (0#32, ()) mk
                                                  ⟨rfl, Nat.zero_le _, rfl,
                                                    fun _ hh => absurd hh (Nat.not_lt_zero _)⟩))
                                        (fun J2 hJ2 => hJ2 ua_out.toNat (0#32, 0#32, ()) m2
                                          ⟨rfl, Nat.zero_le _, Nat.zero_le _,
                                            mclr2, hmcl2, fun _ _ _ => rfl,
                                            fun _ hh => absurd hh (Nat.not_lt_zero _), fun _ => rfl,
                                            hm2⟩))
                        (fun Js hJs => by
                              sym =>
                                fsteps_nogrp
                                ftactic =>
                                    refine wp_call_of_spec _ _ ?_
                                    dsimp only [vals, Arg.val]; apply hSort
                                    refine ⟨mclr1, Eq (h.At hp) ⋆
                                        array (t := i32) h.scratch_buf vs.scratch_buf ⋆
                                        array (t := i32) h.repr repr1 ⋆
                                        array (t := i8) h.values vs.values ⋆
                                        array (t := i32) h.tmp_lits vs.tmp_lits ⋆ R,
                                      by omega, by framecalc, ?_⟩
                                    intro mclr2 m2 hmcl2 hperm _ hm2
                                    have hmc2 : mxHeap h hp vs repr1 mclr2 R m2 := by
                                      dsimp only [mxHeap]; framecalc
                                    clear hm2
                                    sym =>
                                      fsteps_nogrp
                                      ftactic =>
                                        refine ⟨mclr2, hmcl2.trans hmcl1, hperm, fun k hk => ?_,
                                          hmc2⟩
                                        have hmem : mclr2[k]'(by omega) ∈
                                            List.take ua_out.toNat mclr2 := by
                                          have ht : (List.take ua_out.toNat mclr2)[k]'
                                              (by simp; omega) = mclr2[k]'(by omega) :=
                                            List.getElem_take
                                          rw [← ht]; exact List.getElem_mem _
                                        obtain ⟨idx, hidx1, hidx2⟩ :=
                                          List.mem_iff_getElem.mp (hperm.mem_iff.mp hmem)
                                        simp only [List.length_take, List.getElem_take]
                                          at hidx1 hidx2
                                        rw [List.getElem?_eq_getElem (by omega), Option.getD_some,
                                          ← hidx2]
                                        have q := hm1_lt idx (by omega)
                                        rwa [List.getElem?_eq_getElem (by omega),
                                          Option.getD_some] at q)
              · intro J hJ
                exact hJ (congGateArity mword) (0#32, 0#32, 0#32, ()) m0
                  ⟨rfl, Nat.zero_le _, Nat.zero_le _, vs.repr, vs.min_clr, hrl, hml, hrepr,
                    Or.inl rfl, fun _ hh => absurd hh (Nat.not_lt_zero _),
                    fun α _ => by simp [xorEvalList], hm0⟩

end LeanQbe.T.Examples.Kissat.Proofs.Congruence
