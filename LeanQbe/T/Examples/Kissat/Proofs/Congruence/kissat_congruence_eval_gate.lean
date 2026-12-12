/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_eval_gate
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_unit_fold
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_eval_equiv
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_ht_remove
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_match_and
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_match_xor
public import LeanQbe.T.Examples.Kissat.Spec.Clause.kissat_new_binary_clause
public import LeanQbe.T.Examples.Kissat.Spec.Dense.kissat_dense_propagate
public import LeanQbe.T.Examples.Kissat.Spec.Limits.kissat_sort_u32
public import LeanQbe.T.Examples.Kissat.Src.Congruence
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.Deps
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.CoreHelpers
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.GateTheory
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.EvalGateAst
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.EvalGateHelpers
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.EvalGateHash
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.EvalGateTag0
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.EvalGateTag1
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.EvalGateTag2Helpers
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.EvalGateTag2
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.ControlComb

/-!
# Congruence Gate Re-Evaluation WP Proof (`Proofs.Congruence.kissat_congruence_eval_gate`)

Canonical V2 `Func.wp` proof for `kissat_congruence_eval_gate` against `congEvalGateSpec`.
Zero `FullMem`, zero `Proof.*`, zero `public section`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true
set_option framecalc.foldPk true
set_option framecalc.fcall.v2 true

namespace LeanQbe.T.Examples.Kissat.Proofs.Congruence

open Std Std.Sat
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Src.Congruence
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Limits
open LeanQbe.T.Examples.Kissat.Spec.Clause
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Congruence


/-! ## 1. Pure & Heap Helpers -/

private theorem ev_carve_scr_tl {h : FullHdr} {hp : BitVec 64} {vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : EvHeap h hp vs R m) :
    (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf vs.scratch_buf ⋆
      array (t := i32) h.tmp_lits vs.tmp_lits ⋆
      (ArrSet h (congEvalGateArrs.filter (· ∉ [.scratch_buf, .tmp_lits])) vs ⋆ R)) m := by
  have hm' := ev_carve_heap (sub := [.scratch_buf, .tmp_lits]) (by decide) (by decide) hm
  dsimp only [ArrSet.cons, ArrSet.nil, arrAtom] at hm'
  rw [Std.ExtHashMap.sep_emp] at hm'
  framecalc using hm'

private theorem ev_pack_set_tmp {h : FullHdr} {hp : BitVec 64} {vs : ArrVals}
    {tmp' : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf vs.scratch_buf ⋆
      array (t := i32) h.tmp_lits tmp' ⋆
      (ArrSet h (congEvalGateArrs.filter (· ∉ [.scratch_buf, .tmp_lits])) vs ⋆ R)) m) :
    EvHeap h hp (vs.set .tmp_lits tmp') R m := by
  have hsub := ev_overlay_heap (sub := [.scratch_buf, .tmp_lits]) (by decide) (by decide)
    (rfl : h.CfgEq h) (vs' := vs.set .tmp_lits tmp') (by
      dsimp only [ArrSet.cons, ArrSet.nil, arrAtom]
      rw [Std.ExtHashMap.sep_emp]
      have hsc : (vs.set .tmp_lits tmp') .scratch_buf = vs.scratch_buf :=
        ArrVals.get_set_ne (a := .tmp_lits) (b := .scratch_buf) vs (by decide) tmp'
      have htl : (vs.set .tmp_lits tmp') .tmp_lits = tmp' := ArrVals.get_set_self vs _ _
      change (Eq (h.At hp) ⋆
        (array (t := i32) h.scratch_buf ((vs.set .tmp_lits tmp') .scratch_buf) ⋆
          array (t := i32) h.tmp_lits ((vs.set .tmp_lits tmp') .tmp_lits)) ⋆
        (ArrSet h (congEvalGateArrs.filter (· ∉ [.scratch_buf, .tmp_lits])) vs ⋆ R)) m
      rw [hsc, htl]
      framecalc using hm)
  have hov : cgOverlay [.scratch_buf, .tmp_lits] (vs.set .tmp_lits tmp') vs =
      vs.set .tmp_lits tmp' := by
    apply ArrVals.ext; intro a
    by_cases hmem : a ∈ ([.scratch_buf, .tmp_lits] : List ArrayFieldTag)
    · exact cgOverlay_mem hmem
    · rw [cgOverlay_not_mem hmem]
      have hne : a ≠ .tmp_lits := fun heq => hmem (heq ▸ List.mem_cons_of_mem _ (by simp))
      exact (ArrVals.get_set_ne (a := .tmp_lits) (b := a) vs hne tmp').symm
  rwa [hov] at hsub

private theorem ev_pack_set_scr_tl {h : FullHdr} {hp : BitVec 64} {vs : ArrVals}
    {scr' : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr' ⋆
      array (t := i32) h.tmp_lits vs.tmp_lits ⋆
      (ArrSet h (congEvalGateArrs.filter (· ∉ [.scratch_buf, .tmp_lits])) vs ⋆ R)) m) :
    EvHeap h hp (vs.set .scratch_buf scr') R m := by
  have hsub := ev_overlay_heap (sub := [.scratch_buf, .tmp_lits]) (by decide) (by decide)
    (rfl : h.CfgEq h) (vs' := vs.set .scratch_buf scr') (by
      dsimp only [ArrSet.cons, ArrSet.nil, arrAtom]
      rw [Std.ExtHashMap.sep_emp]
      have hsc : (vs.set .scratch_buf scr') .scratch_buf = scr' := ArrVals.get_set_self vs _ _
      have htl : (vs.set .scratch_buf scr') .tmp_lits = vs.tmp_lits :=
        ArrVals.get_set_ne (a := .scratch_buf) (b := .tmp_lits) vs (by decide) scr'
      change (Eq (h.At hp) ⋆
        (array (t := i32) h.scratch_buf ((vs.set .scratch_buf scr') .scratch_buf) ⋆
          array (t := i32) h.tmp_lits ((vs.set .scratch_buf scr') .tmp_lits)) ⋆
        (ArrSet h (congEvalGateArrs.filter (· ∉ [.scratch_buf, .tmp_lits])) vs ⋆ R)) m
      rw [hsc, htl]
      framecalc using hm)
  have hov : cgOverlay [.scratch_buf, .tmp_lits] (vs.set .scratch_buf scr') vs =
      vs.set .scratch_buf scr' := by
    apply ArrVals.ext; intro a
    by_cases hmem : a ∈ ([.scratch_buf, .tmp_lits] : List ArrayFieldTag)
    · exact cgOverlay_mem hmem
    · rw [cgOverlay_not_mem hmem]
      have hne : a ≠ .scratch_buf := fun heq => hmem (heq ▸ List.mem_cons_self ..)
      exact (ArrVals.get_set_ne (a := .scratch_buf) (b := a) vs hne scr').symm
  rwa [hov] at hsub

private theorem ev_scr_buf_congr {h0 h1 : FullHdr} (hc : h0.CfgEq h1) :
    h1.scratch_buf = h0.scratch_buf := congrArg FullHdrCfg.scratch_buf hc

private theorem ev_tmp_congr {h0 h1 : FullHdr} (hc : h0.CfgEq h1) :
    h1.tmp_lits = h0.tmp_lits := congrArg FullHdrCfg.tmp_lits hc

private theorem ev_tag_arity_lo (gtype eff_a : BitVec 32) :
    (((gtype.setWidth 64 <<< (32 : BitVec 64)) ||| eff_a.setWidth 64) &&&
      0xFFFFFFFF#64).toNat = eff_a.toNat := by
  have heq : ((gtype.setWidth 64 <<< (32 : BitVec 64)) ||| eff_a.setWidth 64) &&&
      0xFFFFFFFF#64 = eff_a.setWidth 64 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_setWidth]
    have hshift : (gtype.setWidth 64 <<< (32 : BitVec 64)).getLsbD i =
        (decide (32 ≤ i) && (gtype.setWidth 64).getLsbD (i - 32)) := by
      change (gtype.setWidth 64 <<< (32 : Nat)).getLsbD i = _
      rw [BitVec.getLsbD_shiftLeft]
      by_cases h32 : i < 32 <;> simp [hi, h32, show (32 ≤ i) ↔ ¬ i < 32 by omega]
    rw [hshift]
    by_cases h32 : i < 32
    · have hmask : (0xFFFFFFFF#64 : BitVec 64).getLsbD i = true := by
        rw [show (0xFFFFFFFF#64 : BitVec 64) = BitVec.ofNat 64 (2 ^ 32 - 1) from rfl,
          BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one]; simp [hi, h32]
      simp [h32, hmask, show ¬ 32 ≤ i by omega]
    · have hmask : (0xFFFFFFFF#64 : BitVec 64).getLsbD i = false := by
        rw [show (0xFFFFFFFF#64 : BitVec 64) = BitVec.ofNat 64 (2 ^ 32 - 1) from rfl,
          BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one]; simp [hi, h32]
      have heff : eff_a.getLsbD i = false := by
        rw [← BitVec.testBit_toNat]
        exact Nat.testBit_lt_two_pow
          (Nat.lt_of_lt_of_le eff_a.isLt (Nat.pow_le_pow_right (by decide) (by omega)))
      simp [hmask, heff]
  rw [heq]; bv_omega

private theorem ev_hash_gate_ok_self {maxA : Nat} {F_cur : List (List Nat)} {cv : Nat}
    {gtype htag harity lhs : BitVec 32} {tmp : List (BitVec 32)}
    (h : EvHashGateOk maxA F_cur cv gtype htag harity lhs tmp) :
    EvHashGateOk maxA F_cur cv htag htag harity lhs tmp :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, Or.inl rfl,
   h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2⟩

private theorem ev_and_all_of_def {F_cur : List (List Nat)} {lhs : BitVec 32}
    {scr tmp : List (BitVec 32)} {g_n eff_n : Nat}
    (hscr_ge : g_n + 2 + eff_n ≤ scr.length) (_htmp_ge : eff_n ≤ tmp.length)
    (htmp_eq : ∀ k < eff_n, tmp[k]? = scr[g_n + 2 + k]?)
    (hand : AndGateDef (cnfOfClauses F_cur) lhs.toNat
      (((scr.drop (g_n + 2)).take eff_n).map BitVec.toNat)) :
    ∀ α : Nat → Bool, (cnfOfClauses F_cur).Sat α →
      evalLitVal α lhs.toNat =
        (List.range eff_n).all fun k => evalLitVal α (tmp[k]?.getD 0#32).toNat := by
  have hlist : (((scr.drop (g_n + 2)).take eff_n).map BitVec.toNat) =
      (List.range eff_n).map fun k => (tmp[k]?.getD 0#32).toNat := by
    apply List.ext_getElem
    · simp only [List.length_map, List.length_take, List.length_drop, List.length_range]; omega
    · intro k hk1 _
      simp only [List.length_map, List.length_take, List.length_drop] at hk1
      have hk : k < eff_n := by omega
      simp only [List.getElem_map, List.getElem_take, List.getElem_drop, List.getElem_range]
      rw [htmp_eq k hk, List.getElem?_eq_getElem (by omega), Option.getD_some]
  intro α hα
  rw [andGateDef_eval hα hand, hlist, List.all_map]
  rfl

private theorem ev_hash_gate_ok_of_gate {maxA : Nat} {F_cur : List (List Nat)} {cv g_len g_n : Nat}
    {scr0 tmp : List (BitVec 32)} {raw_lhs mword gtype eff_a : BitVec 32}
    (hgat : CongGateAt maxA F_cur cv scr0 g_len g_n)
    (hg0 : scr0[g_n]? = some raw_lhs) (hg1 : scr0[g_n + 1]? = some mword)
    (hng : (mword &&& congGarbFlag) = 0#32)
    (hgt : gtype = if mword >>> 28 = 3#32 then 0#32 else mword >>> 28)
    (heff_eq : eff_a.toNat ≤ congGateArity mword)
    (heff_lo : 2 ≤ eff_a.toNat)
    (hscr_ge : g_n + 2 + eff_a.toNat ≤ scr0.length) (htmp_ge : eff_a.toNat ≤ tmp.length)
    (htmp_i : ∀ k < eff_a.toNat, (tmp[k]?.getD 0#32).toNat < 2 * cv ∧
      tmp[k]? = scr0[g_n + 2 + k]?)
    (hand_g : gtype = 0#32 → AndGateDef (cnfOfClauses F_cur) raw_lhs.toNat
      (((scr0.drop (g_n + 2)).take eff_a.toNat).map BitVec.toNat))
    (hxor_g : gtype = 1#32 → 2 ≤ congGateArity mword → congGateArity mword ≤ 4 →
      XorListGateDef (cnfOfClauses F_cur) raw_lhs.toNat
        (((scr0.drop (g_n + 2)).take eff_a.toNat).map BitVec.toNat))
    (hite_g : gtype = 2#32 → congGateArity mword = 3 →
      eff_a.toNat = 3 ∧ IteGateDef (cnfOfClauses F_cur) raw_lhs.toNat
        (scr0[g_n + 2]?.getD 0#32).toNat (scr0[g_n + 3]?.getD 0#32).toNat
        (scr0[g_n + 4]?.getD 0#32).toNat) :
    EvHashGateOk maxA F_cur cv gtype gtype eff_a raw_lhs tmp := by
  obtain ⟨l', m', _, hl', hm', hraw_lt, _, _, har_cv, har_max, _, _, _, _, hsem⟩ := hgat
  rcases Option.some.inj (hl'.symm.trans hg0) with rfl
  rcases Option.some.inj (hm'.symm.trans hg1) with rfl
  obtain ⟨_, hkind⟩ := hsem hng
  have hgt_012 : gtype = 0#32 ∨ gtype = 1#32 ∨ gtype = 2#32 := by
    subst hgt
    rcases hkind with ⟨⟨h0, _, _⟩ | ⟨h3, _⟩, _⟩ | ⟨h1, _, _, _⟩ | ⟨h2, _, _, _⟩
    · left; have hne : m' >>> 28 ≠ 3#32 := fun h => by rw [h] at h0; cases h0
      rw [ite_eq_right_of_eq_false _ _ (eq_false hne)]; exact BitVec.eq_of_toNat_eq h0
    · left; have h3' : m' >>> 28 = 3#32 := BitVec.eq_of_toNat_eq h3
      rw [ite_eq_left_of_eq_true _ _ (eq_true h3')]
    · right; left; have hne : m' >>> 28 ≠ 3#32 := fun h => by rw [h] at h1; cases h1
      rw [ite_eq_right_of_eq_false _ _ (eq_false hne)]; exact BitVec.eq_of_toNat_eq h1
    · right; right; have hne : m' >>> 28 ≠ 3#32 := fun h => by rw [h] at h2; cases h2
      rw [ite_eq_right_of_eq_false _ _ (eq_false hne)]; exact BitVec.eq_of_toNat_eq h2
  refine ⟨hraw_lt, Nat.le_trans heff_eq har_cv, Nat.le_trans heff_eq har_max, heff_lo,
    fun k hk => (htmp_i k hk).1, Or.inl rfl, ?_, ?_, ?_, hgt_012⟩
  · intro hg0'
    exact ev_and_all_of_def hscr_ge htmp_ge (fun k hk => (htmp_i k hk).2) (hand_g hg0')
  · intro hg1'
    have htag1 : (m' >>> 28).toNat = 1 := by
      subst hgt
      by_cases h3 : m' >>> 28 = 3#32
      · rw [ite_eq_left_of_eq_true _ _ (eq_true h3)] at hg1'; cases hg1'
      · rw [ite_eq_right_of_eq_false _ _ (eq_false h3)] at hg1'; rw [hg1']; decide
    have har14 : 2 ≤ congGateArity m' ∧ congGateArity m' ≤ 4 := by
      rcases hkind with ⟨⟨h0, _⟩ | ⟨h3, _⟩, _⟩ | ⟨_, h2, h4, _⟩ | ⟨h2, _⟩
      · omega
      · omega
      · exact ⟨h2, h4⟩
      · omega
    refine ⟨by omega, fun α hα => ?_⟩
    have hlist : (tmp.take eff_a.toNat).map BitVec.toNat =
        ((scr0.drop (g_n + 2)).take eff_a.toNat).map BitVec.toNat := by
      apply List.ext_getElem
      · simp only [List.length_map, List.length_take, List.length_drop]; omega
      · intro k hk1 _
        simp only [List.length_map, List.length_take] at hk1
        have hk : k < eff_a.toNat := by omega
        have h := (htmp_i k hk).2
        rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at h
        simp only [List.getElem_map, List.getElem_take, List.getElem_drop]
        exact congrArg BitVec.toNat (Option.some.inj h)
    rw [hlist]; exact hxor_g hg1' har14.1 har14.2 α hα
  · intro hg2'
    have htag2 : (m' >>> 28).toNat = 2 := by
      subst hgt
      by_cases h3 : m' >>> 28 = 3#32
      · rw [ite_eq_left_of_eq_true _ _ (eq_true h3)] at hg2'; cases hg2'
      · rw [ite_eq_right_of_eq_false _ _ (eq_false h3)] at hg2'; rw [hg2']; decide
    have har3 : congGateArity m' = 3 := by
      rcases hkind with ⟨⟨h0, _⟩ | ⟨h3, _⟩, _⟩ | ⟨h1, _⟩ | ⟨_, h3, _⟩
      · omega
      · omega
      · omega
      · exact h3
    obtain ⟨heff3, hite⟩ := hite_g hg2' har3
    refine ⟨BitVec.eq_of_toNat_eq heff3, fun α hα => ?_⟩
    have h0 := (htmp_i 0 (by omega)).2
    have h1 := (htmp_i 1 (by omega)).2
    have h2 := (htmp_i 2 (by omega)).2
    rw [h0, h1, h2]; exact iteGateDef_eval hα hite

private theorem ev_and_gate_perm {F_cur : List (List Nat)} {lhs : Nat} {xs ys : List Nat}
    (hp : xs.Perm ys) (h : AndGateDef (cnfOfClauses F_cur) lhs ys) :
    AndGateDef (cnfOfClauses F_cur) lhs xs := by
  refine ⟨cg_entails_of_eval_mem fun α hα => ?_, fun x hx => h.2 x (hp.subset hx)⟩
  have h1 := andGateDef_eval hα h
  cases hl : evalLitVal α lhs
  · have hf : ys.all (evalLitVal α) = false := by rw [← h1, hl]
    rw [List.all_eq_false] at hf; obtain ⟨y, hy, hyf⟩ := hf
    have hxf : y ∈ xs := hp.symm.subset hy
    exact ⟨litNeg y, List.mem_cons_of_mem _ (List.mem_map.mpr ⟨y, hxf, rfl⟩),
      by rw [evalLitVal_litNeg, Bool.eq_false_iff.mpr hyf]; rfl⟩
  · exact ⟨lhs, List.mem_cons_self .., hl⟩

private theorem ev_and_all_of_perm {F_cur : List (List Nat)} {lhs : BitVec 32}
    {scr tmp : List (BitVec 32)} {g_n eff_n : Nat}
    (_hscr_ge : g_n + 2 + eff_n ≤ scr.length) (htmp_ge : eff_n ≤ tmp.length)
    (hp : (tmp.take eff_n).Perm ((scr.drop (g_n + 2)).take eff_n))
    (hand : AndGateDef (cnfOfClauses F_cur) lhs.toNat
      (((scr.drop (g_n + 2)).take eff_n).map BitVec.toNat)) :
    AndGateDef (cnfOfClauses F_cur) lhs.toNat ((tmp.take eff_n).map BitVec.toNat) ∧
    (∀ α : Nat → Bool, (cnfOfClauses F_cur).Sat α →
      evalLitVal α lhs.toNat =
        (List.range eff_n).all fun k => evalLitVal α (tmp[k]?.getD 0#32).toNat) := by
  have hand' := ev_and_gate_perm (hp.map BitVec.toNat) hand
  refine ⟨hand', fun α hα => ?_⟩
  have hlist : (tmp.take eff_n).map BitVec.toNat =
      (List.range eff_n).map fun k => (tmp[k]?.getD 0#32).toNat := by
    apply List.ext_getElem
    · simp only [List.length_map, List.length_take, List.length_range]; omega
    · intro k hk1 _
      simp only [List.length_map, List.length_take] at hk1
      simp only [List.getElem_map, List.getElem_take, List.getElem_range]
      rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
  rw [andGateDef_eval hα hand', hlist, List.all_map]; rfl

/-! ## 2. Post-Dispatch Hash & Finish Join (`ev_finish_join_wp`) -/

private abbrev EvJ334Pred (maxA : Nat) (F0 : CNF Nat) (F_cur : List (List Nat))
    (g_len g_n ctrl_off o b t i q ht_off ht_sz : Nat) (scr0 scr_in : List (BitVec 32))
    (h0 : FullHdr) (vs0 : ArrVals) (hp : BitVec 64) (R : Mem 64 → Prop) :
    Tup Val [i32, i32, i32, .bool, .bool, .bool] → Mem 64 → Prop :=
  fun (lhs', htag', har', nh', _, irw, ()) mp => ∃ hp' vsp,
    (nh' = true →
      EvCoreOk maxA F0 F_cur g_len g_n ctrl_off o b t i q ht_off ht_sz scr0 scr_in h0 hp' vs0 vsp ∧
      EvHashGateOk maxA F_cur h0.cur_vars.toNat htag' htag' har' lhs' vsp.tmp_lits) ∧
    (nh' = false →
      EvCoreOkGarb maxA F0 F_cur g_len g_n ctrl_off o b t i q ht_off ht_sz scr0 scr_in
        h0 hp' vs0 vsp) ∧
    (irw = true → nh' = true ∧ htag' = 0#32 ∧ har' = 2#32) ∧
    EvHeap hp' hp vsp R mp

private theorem ev_finish_join_wp (Γ : Env)
    (hEquiv : Γ.Has "kissat_congruence_eval_equiv" congEvalEquivSpec)
    (hAndMatch : Γ.Has "kissat_congruence_match_and" congMatchAndSpec)
    (hXorMatch : Γ.Has "kissat_congruence_match_xor" congMatchXorSpec)
    (hAddBin : Γ.Has "kissat_new_binary_clause" addBinTopSpec)
    (hDenseProp : Γ.Has "kissat_dense_propagate" densePropagateSpec)
    {maxA : Nat} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {g_len ctrl_off o b t i q ht_off ht_sz : Nat} {scr0 scr_in : List (BitVec 32)}
    {h0 hp' : FullHdr} {vs0 vsp : ArrVals}
    {hp g ht_off64 ht_sz64 ctrl64 : BitVec 64} {mp : Mem 64}
    {next_ep lhs' htag' har' : BitVec 32} {nh' ch' irw is_rehash : Bool}
    {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost}
    (hmaxA : maxA ≤ congAndArityMax) (hht_pos : 0 < ht_sz) (hg_lt : g.toNat < g_len)
    (hg_ht : g_len ≤ ht_off) (hht_le : ht_off + ht_sz ≤ h0.scratch_cap.toNat)
    (hht_o : ht_off64.toNat = ht_off) (hht_s : ht_sz64.toNat = ht_sz)
    (hctrl : ctrl64.toNat = ctrl_off)
    (hnh_t : nh' = true →
      EvCoreOk maxA F0 F_cur g_len g.toNat ctrl_off o b t i q ht_off ht_sz scr0 scr_in
        h0 hp' vs0 vsp ∧
      EvHashGateOk maxA F_cur h0.cur_vars.toNat htag' htag' har' lhs' vsp.tmp_lits)
    (hnh_f : nh' = false →
      EvCoreOkGarb maxA F0 F_cur g_len g.toNat ctrl_off o b t i q ht_off ht_sz scr0 scr_in
        h0 hp' vs0 vsp)
    (hirw : irw = true → nh' = true ∧ htag' = 0#32 ∧ har' = 2#32)
    (hmp : EvHeap hp' hp vsp R mp)
    (hQ_all : ∀ r h' vs' m',
      EvCoreOk maxA F0 F_cur g_len g.toNat ctrl_off o b t i q ht_off ht_sz scr0 scr_in
        h0 h' vs0 vs' →
      ((r &&& 2#64) = 0#64 → True) → ((r &&& 2#64) ≠ 0#64 → F0.Unsat) →
      EvHeap h' hp vs' R m' → Q (r, ()) m') :
    wp Γ Q X (
      evL2 (.mul i64) (.var ht_sz64) (.imm 3) fun v434 =>
      .let_ ⟨.sext 32 64, (.imm 2, ())⟩ fun (v435, ()) =>
      evL2 (.lshr i64) (.var v434) (.var v435) fun v436 =>
      .group (sig := [[.bool, .bool]]) (fun (_J437, ()) => .cons (fun (p437_0, (p437_1, ())) =>
        evFinishExpr hp g h0.scratch_buf h0.tmp_lits lhs' is_rehash irw p437_0 p437_1 ) .nil)
        fun (J437, ()) =>
      evHashExpr hp g ht_off64 ht_sz64 ctrl64 h0.scratch_buf h0.tmp_lits v436 next_ep
        lhs' htag' har' nh' ch' irw J437) mp := by
  subst hht_o hht_s hctrl
  have hQ2 : ∀ h' vs' m',
      EvCoreOk maxA F0 F_cur g_len g.toNat ctrl64.toNat o b t i q ht_off64.toNat ht_sz64.toNat
        scr0 scr_in h0 h' vs0 vs' → F0.Unsat → EvHeap h' hp vs' R m' → Q (2#64, ()) m' :=
    fun h' vs' m' hok huns hm' =>
      hQ_all 2#64 h' vs' m' hok (fun _ => trivial) (fun _ => huns) hm'
  cases nh'
  · sym =>
      fsteps_nogrp
      ftactic =>
        refine wp_join_group (ts := [.bool, .bool])
          (fun (_, keep_o, ()) mt => keep_o = false ∧ mt = mp)
          (fun _ ⟨ch_o, keep_o, _⟩ mt ⟨hkp, hmt⟩ => by
            subst hkp hmt
            rw [Blocks.get_here]
            have hokg := hnh_f rfl
            have hcfg := evCoreOkGarb_cfg hokg
            rw [← ev_scr_buf_congr hcfg, ← ev_tmp_congr hcfg]
            exact ev_finish_garb_wp Γ rfl hokg hmp hQ_all) ?_
        intro J437 hJ437
        unfold evHashExpr
        sym => fsteps_nogrp; ftactic => exact ⟨rfl, rfl⟩
  · obtain ⟨hokp, hgatep⟩ := hnh_t rfl
    sym =>
      fsteps_nogrp
      ftactic =>
        refine wp_join_group (ts := [.bool, .bool])
          (fun (_, _, ()) mt => ∃ ht' vst, vst.tmp_lits = vsp.tmp_lits ∧
            EvCoreOk maxA F0 F_cur g_len g.toNat ctrl64.toNat o b t i q ht_off64.toNat
              ht_sz64.toNat scr0 scr_in h0 ht' vs0 vst ∧
            EvHeap ht' hp vst R mt)
          (fun _ ⟨ch_o, keep_o, _⟩ mt ⟨ht', vst, htmp_eq, hokt, hmt⟩ => by
            rw [Blocks.get_here, ← ev_scr_buf_congr hokt.1.hdr.cfg, ← ev_tmp_congr hokt.1.hdr.cfg]
            refine ev_finish_wp Γ hAddBin hDenseProp rfl hokt ?_ hmt hQ_all
            intro _ hir _
            obtain ⟨_, ht0, ha2⟩ := hirw hir
            have hcv_le := hokt.1.core.bounds.cur_vars_le
            have hcv_eq : ht'.cur_vars.toNat = h0.cur_vars.toNat :=
              congrArg BitVec.toNat hokt.1.hdr.cur_vars
            have hha2 : har'.toNat = 2 := by rw [ha2]; decide
            have h0_lt := hgatep.2.2.2.2.1 0 (by omega)
            have h1_lt := hgatep.2.2.2.2.1 1 (by omega)
            have hand_ev : ∀ α, (cnfOfClauses F_cur).Sat α →
                evalLitVal α lhs'.toNat =
                  (evalLitVal α (vsp.tmp_lits[0]?.getD 0#32).toNat &&
                    evalLitVal α (vsp.tmp_lits[1]?.getD 0#32).toNat) := fun α hα => by
              have h := hgatep.2.2.2.2.2.2.1 ht0 α hα
              rw [hha2, List.range_succ, List.all_append, List.range_one, List.all_cons,
                List.all_nil, List.all_cons, List.all_nil, Bool.and_true, Bool.and_true] at h
              exact h
            rw [htmp_eq]
            exact ⟨hgatep.1, by have := hgatep.2.1; omega, h0_lt, h1_lt,
              t2_and2_entails_bin hand_ev (Or.inl rfl),
              t2_and2_entails_bin hand_ev (Or.inr rfl)⟩) ?_
        intro J437 hJ437
        rw [← ev_scr_buf_congr hokp.1.hdr.cfg, ← ev_tmp_congr hokp.1.hdr.cfg]
        have hscp_p : hp'.scratch_cap = h0.scratch_cap :=
          congrArg FullHdrCfg.scratch_cap hokp.1.hdr.cfg
        exact ev_hash_wp Γ hEquiv hAndMatch hXorMatch hAddBin hDenseProp hmaxA hht_pos hg_lt
          hg_ht (hscp_p ▸ hht_le) rfl rfl rfl hokp (fun _ => hgatep)
          (fun _ h => ⟨(hirw h).2.1, (hirw h).2.2⟩) hmp hQ2
          fun ch_o keep_o h' vs' m' htmp' hok' hm' =>
            hJ437 (ch_o, keep_o, ()) m' ⟨h', vs', htmp', hok', hm'⟩

/-! ## 3. Raw-Extraction Mode (`is_raw_ext`, `ev_raw_ext_wp`) -/

private noncomputable abbrev evRawExtTag0Expr {V : Ty → Type} {L : List Ty → Type}
    (g scrPtr tmpPtr : V i64) (raw_lhs eff_a : V i32)
    (J336 : L [i32, .bool, .bool]) : Expr V L [i64] :=
  .group (sig := [[]]) (fun (_J338, ()) => .cons (fun () =>
    .group (sig := [[i32]]) (fun (J438, ()) => .cons (fun (p438, ()) =>
      evCmp32 .ult (.var p438) (.var eff_a) fun v538 => .jnz (.var v538) (
      evL2 (.add i64) (.var g) (.imm 2) fun v539 =>
      .let_ ⟨.zext 32 64, (.var p438, ())⟩ fun (v540, ()) =>
      evL2 (.add i64) (.var v539) (.var v540) fun v541 =>
      evL2 (.mul i64) (.var v541) (.imm 4) fun v542 =>
      evL2 (.add i64) (.var scrPtr) (.var v542) fun v543 =>
      evLd32 tmpPtr p438 fun ld547 =>
      .store (t := i32) (.var ld547) (.var v543) (
      evL2 (.add i32) (.var p438) (.imm 1) fun v548 => .jump J438 (.var v548, ()) ) ) (
      .jump J336 (.var raw_lhs, (.imm true, (.imm false, ()))) ) ) .nil) fun (J438, ()) =>
      .jump J438 (.imm 0, ()) ) .nil) fun (J338, ()) =>
  evCmp32 .ugt (.var eff_a) (.imm 1) fun v339 => .jnz (.var v339) (
    .call "kissat_sort_u32" (as := [i64, i32]) (bs := [])
      (.var tmpPtr, (.var eff_a, ())) fun () => .jump J338 () )
    (.jump J338 ())

private theorem ev_raw_ext_tag0_wp (Γ : Env)
    (hSort : Γ.Has "kissat_sort_u32" sortU32Spec)
    {maxA : Nat} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {g_len ctrl_off o b t i q ht_off ht_sz : Nat} {scr0 scr_in : List (BitVec 32)}
    {h0 : FullHdr} {vs0 vsi : ArrVals} {hp g : BitVec 64} {m0 : Mem 64}
    {raw_lhs mword gtype eff_a : BitVec 32}
    {J336 : Cont [i32, .bool, .bool]}
    {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost}
    (hg0 : scr0[g.toNat]? = some raw_lhs) (hg1 : scr0[g.toNat + 1]? = some mword)
    (hng : (mword &&& congGarbFlag) = 0#32)
    (hgtype : gtype = 0#32) (hgt : gtype = if mword >>> 28 = 3#32 then 0#32 else mword >>> 28)
    (heff_lo : 2 ≤ eff_a.toNat) (heff_le : eff_a.toNat ≤ congGateArity mword)
    (hscr_eq : vsi.scratch_buf = scr_in)
    (hpref : ∀ idx < g_len, scr_in[idx]? = scr0[idx]?)
    (hgat0 : CongGateAt maxA F_cur h0.cur_vars.toNat scr0 g_len g.toNat)
    (hsent : eff_a.toNat < congGateArity mword →
      scr0[g.toNat + 2 + eff_a.toNat]? = some 0xFFFFFFFF#32)
    (hand_g : AndGateDef (cnfOfClauses F_cur) raw_lhs.toNat
      (((scr0.drop (g.toNat + 2)).take eff_a.toNat).map BitVec.toNat))
    (htmp_i : ∀ k < eff_a.toNat, (vsi.tmp_lits[k]?.getD 0#32).toNat < 2 * h0.cur_vars.toNat ∧
      vsi.tmp_lits[k]? = scr0[g.toNat + 2 + k]?)
    (hok : EvCoreOk maxA F0 F_cur g_len g.toNat ctrl_off o b t i q ht_off ht_sz scr0 scr_in
      h0 h0 vs0 vsi)
    (hm0 : EvHeap h0 hp vsi R m0)
    (hJ336 : ∀ lhs' nh' ch' h' vs' m',
      (nh' = true →
        EvCoreOk maxA F0 F_cur g_len g.toNat ctrl_off o b t i q ht_off ht_sz scr0 scr_in
          h0 h' vs0 vs' ∧
        EvHashGateOk maxA F_cur h0.cur_vars.toNat gtype gtype eff_a lhs' vs'.tmp_lits) →
      (nh' = false →
        EvCoreOkGarb maxA F0 F_cur g_len g.toNat ctrl_off o b t i q ht_off ht_sz scr0 scr_in
          h0 h' vs0 vs') →
      EvHeap h' hp vs' R m' → J336 (lhs', nh', ch', ()) m') :
    wp Γ Q X (evRawExtTag0Expr g h0.scratch_buf h0.tmp_lits raw_lhs eff_a J336) m0 := by
  have hmx := hok.1.core.bounds.max_vars_lt
  have hsc := hok.1.core.caps.scratch_cap_lt; unfold dimacsBound at hmx hsc
  have hcv_le : h0.cur_vars.toNat ≤ h0.max_vars.toNat := hok.1.core.bounds.cur_vars_le
  have htl0 : vsi.tmp_lits.length = h0.max_vars.toNat := hok.1.arr_lens .tmp_lits (by decide)
  have hsl0 : vsi.scratch_buf.length = h0.scratch_cap.toNat :=
    hok.1.arr_lens .scratch_buf (by decide)
  obtain ⟨l', m', eff_n, hl', hm', hraw_lt, hbd_g, har_str, har_cv, har_max, _, hcol_g, _, _,
    hsem⟩ := hgat0
  rcases Option.some.inj (hl'.symm.trans hg0) with rfl
  rcases Option.some.inj (hm'.symm.trans hg1) with rfl
  obtain ⟨_, hkind⟩ := hsem hng
  have hgl_cap : g_len ≤ h0.scratch_cap.toNat := by
    have h1 := hok.2.2.2.2.2.2.2.1.2.2.2.1
    have h2 := hok.2.2.2.2.2.2.2.1.2.1; omega
  have hscr_ge : g.toNat + 2 + eff_a.toNat ≤ scr0.length := by
    have h := (htmp_i (eff_a.toNat - 1) (by omega)).2
    have hlt_t : eff_a.toNat - 1 < vsi.tmp_lits.length := by omega
    rw [List.getElem?_eq_getElem hlt_t] at h
    have hlt_s := (List.getElem?_eq_some_iff.mp h.symm).1; omega
  have htake_eq : vsi.tmp_lits.take eff_a.toNat = (scr0.drop (g.toNat + 2)).take eff_a.toNat := by
    apply List.ext_getElem
    · simp only [List.length_take, List.length_drop]; omega
    · intro k hk1 _
      simp only [List.length_take] at hk1
      have hk : k < eff_a.toNat := by omega
      have h := (htmp_i k hk).2
      rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at h
      simp only [List.getElem_take, List.getElem_drop]; exact Option.some.inj h
  refine wp_join_group (ts := [])
    (fun () ms => ∃ tmps : List (BitVec 32), tmps.length = h0.max_vars.toNat ∧
      (tmps.take eff_a.toNat).Perm ((scr0.drop (g.toNat + 2)).take eff_a.toNat) ∧
      (∀ k < eff_a.toNat, (tmps[k]?.getD 0#32).toNat < 2 * h0.cur_vars.toNat) ∧
      EvHeap h0 hp (vsi.set .tmp_lits tmps) R ms) ?_ ?_
  · rintro _ ⟨⟩ ms ⟨tmps, htl_s, hperm, hlt_s, hms⟩
    rw [Blocks.get_here]
    let vsi_s := vsi.set .tmp_lits tmps
    have hok_s : EvCoreOk maxA F0 F_cur g_len g.toNat ctrl_off o b t i q ht_off ht_sz scr0 scr_in
        h0 h0 vs0 vsi_s := evCoreOk_tmp hok htl_s
    have hscr_s : vsi_s.scratch_buf = vsi.scratch_buf :=
      ArrVals.get_set_ne (a := .tmp_lits) (b := .scratch_buf) vsi (by decide) tmps
    have htmp_s : vsi_s.tmp_lits = tmps := ArrVals.get_set_self vsi .tmp_lits tmps
    refine wp_loop_inv (ts := [i32])
      (fun (j, ()) mj => j.toNat ≤ eff_a.toNat ∧ ∃ scr : List (BitVec 32),
        scr.length = h0.scratch_cap.toNat ∧
        (∀ idx, (idx < g.toNat + 2 ∨ g.toNat + 2 + j.toNat ≤ idx) →
          scr[idx]? = vsi.scratch_buf[idx]?) ∧
        (∀ k < j.toNat, scr[g.toNat + 2 + k]? = tmps[k]?) ∧
        (Eq (h0.At hp) ⋆ array (t := i32) h0.scratch_buf scr ⋆
          array (t := i32) h0.tmp_lits tmps ⋆
          (ArrSet h0 (congEvalGateArrs.filter (· ∉ [.scratch_buf, .tmp_lits])) vsi_s ⋆ R)) mj)
      (fun (j, ()) _ => eff_a.toNat - j.toNat)
      (fun _ _ => by
        sym =>
          fsteps_nogrp
          ftactic =>
            have hmc := ev_carve_scr_tl hms
            rw [hscr_s, htmp_s] at hmc
            exact ⟨by simp, vsi.scratch_buf, hsl0, fun _ _ => rfl, fun _ h => by simp at h, hmc⟩)
      (fun _ ⟨j, ⟨⟩⟩ mj ⟨hj_le, scr, hsl, hfr, hcp, hmj⟩ ihj => by
        rw [Blocks.get_here]
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hj_lt : j.toNat < eff_a.toNat := by simpa using hc
              have hj1 : (j + 1#32).toNat = j.toNat + 1 := by bv_omega
              rw [show (j + 1 : BitVec 32).toNat = j.toNat + 1 from hj1]; omega
          · ftactic =>
              have hj_lt : j.toNat < eff_a.toNat := by simpa using hc
              have hj1 : (j + 1#32).toNat = j.toNat + 1 := by bv_omega
              rename_i m_new _pk hpk_eq _ hm_new
              rw [hpk_eq] at hm_new
              refine ⟨by rw [show (j + 1 : BitVec 32).toNat = j.toNat + 1 from hj1]; omega,
                scr.set (g.toNat + 2 + j.toNat) (tmps[j.toNat]'(by omega)), by simp [hsl],
                (fun idx hdis => by
                  rw [show (j + 1 : BitVec 32).toNat = j.toNat + 1 from hj1] at hdis
                  rw [List.getElem?_set_ne (by omega)]; exact hfr idx (by omega)),
                (fun k hk => by
                  rw [show (j + 1 : BitVec 32).toNat = j.toNat + 1 from hj1] at hk
                  by_cases hkj : k = j.toNat
                  · subst hkj
                    rw [List.getElem?_set_self (by omega), List.getElem?_eq_getElem (by omega)]
                  · rw [List.getElem?_set_ne (by omega)]; exact hcp k (by omega)),
                by rw [show g.toNat + j.toNat + 2 = g.toNat + 2 + j.toNat by omega] at hm_new
                   framecalc using hm_new⟩
          · ftactic =>
              have hj_ge : eff_a.toNat ≤ j.toNat := by simpa using hc
              have hj_eq : j.toNat = eff_a.toNat := by omega
              rw [hj_eq] at hfr hcp
              have hm_p : EvHeap h0 hp (vsi_s.set .scratch_buf scr) R mj :=
                ev_pack_set_scr_tl (by rw [htmp_s]; framecalc using hmj)
              have htake_scr : (scr.drop (g.toNat + 2)).take eff_a.toNat =
                  tmps.take eff_a.toNat := by
                apply List.ext_getElem
                · simp only [List.length_take, List.length_drop]; omega
                · intro k hk1 _
                  simp only [List.length_take, List.length_drop] at hk1
                  have hk : k < eff_a.toNat := by omega
                  have h := hcp k hk
                  rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at h
                  simp only [List.getElem_take, List.getElem_drop]; exact Option.some.inj h
              obtain ⟨hand_s, hev_s⟩ := ev_and_all_of_perm hscr_ge (by omega) hperm hand_g
              have hmw_tag : (m' >>> 28).toNat = 0 ∧ 2 ≤ congGateArity m' ∧
                  congGateArity m' ≤ 64 ∨ (m' >>> 28).toNat = 3 ∧ 65 ≤ congGateArity m' := by
                rcases hkind with ⟨h03, _⟩ | ⟨h1, _⟩ | ⟨h2, _⟩
                · exact h03
                · exfalso; have hg0' := hgt.symm.trans hgtype
                  have hne : m' >>> 28 ≠ 3#32 := fun h => by rw [h] at h1; cases h1
                  rw [ite_eq_right_of_eq_false _ _ (eq_false hne)] at hg0'
                  rw [hg0'] at h1; cases h1
                · exfalso; have hg0' := hgt.symm.trans hgtype
                  have hne : m' >>> 28 ≠ 3#32 := fun h => by rw [h] at h2; cases h2
                  rw [ite_eq_right_of_eq_false _ _ (eq_false hne)] at hg0'
                  rw [hg0'] at h2; cases h2
              have hget0 : scr[g.toNat]? = some l' := by
                rw [hfr g.toNat (Or.inl (by omega)), hscr_eq, hpref g.toNat (by omega), hg0]
              have hget1 : scr[g.toNat + 1]? = some m' := by
                rw [hfr (g.toNat + 1) (Or.inl (by omega)), hscr_eq,
                  hpref (g.toNat + 1) (by omega), hg1]
              have hgat' : CongGateAt maxA F_cur h0.cur_vars.toNat scr g_len g.toNat := by
                refine ⟨l', m', eff_a.toNat, hget0, hget1, hraw_lt, hbd_g, har_str, har_cv,
                  har_max, heff_le, hcol_g, ?_, ?_, fun _ => ⟨heff_lo, Or.inl ⟨hmw_tag, by
                    rw [htake_scr]; exact hand_s⟩⟩⟩
                · intro hlt
                  rw [hfr (g.toNat + 2 + eff_a.toNat) (Or.inr (by omega)), hscr_eq,
                    hpref (g.toNat + 2 + eff_a.toNat) (by omega)]
                  exact hsent hlt
                · intro k hk
                  have hlt_k := hlt_s k hk
                  have hne : tmps[k]'(by omega) ≠ 0xFFFFFFFF#32 := fun h => by
                    rw [List.getElem?_eq_getElem (by omega), h, Option.getD_some] at hlt_k
                    simp at hlt_k; omega
                  exact ⟨tmps[k]'(by omega),
                    by rw [hcp k hk, List.getElem?_eq_getElem (by omega)], hne,
                    by rwa [List.getElem?_eq_getElem (by omega), Option.getD_some] at hlt_k⟩
              have hok' : EvCoreOk maxA F0 F_cur g_len g.toNat ctrl_off o b t i q ht_off ht_sz
                  scr0 scr_in h0 h0 vs0 (vsi_s.set .scratch_buf scr) :=
                evCoreOk_rewrite_g hok_s hsl
                  (fun idx hdis => by
                    rw [hscr_s]; apply hfr idx
                    rcases hdis with h | h
                    · exact Or.inl (by omega)
                    · rw [hg1, Option.getD_some] at h; exact Or.inr (by omega))
                  (by rw [hscr_s, hget1, hscr_eq, hpref (g.toNat + 1) (by omega), hg1])
                  (by rw [hget1, hg1]; exact Nat.le_refl _)
                  hgat'
              have htmp_fin : (vsi_s.set .scratch_buf scr).tmp_lits = tmps :=
                (ArrVals.get_set_ne (a := .scratch_buf) (b := .tmp_lits) vsi_s
                  (by decide) scr).trans htmp_s
              exact hJ336 l' true false h0 (vsi_s.set .scratch_buf scr) mj
                (fun _ => ⟨hok', hraw_lt, by omega, by omega, heff_lo,
                  by rw [htmp_fin]; exact hlt_s, Or.inl rfl,
                  fun _ => by rw [htmp_fin]; exact hev_s,
                  fun h => absurd (hgtype.symm.trans h) (by decide),
                  fun h => absurd (hgtype.symm.trans h) (by decide), Or.inl hgtype⟩)
                (fun h => absurd h (by decide)) hm_p)
  · intro J338 hJ338
    sym =>
      fsteps_nogrp
      ftactic =>
        have hm_tl := ev_carve_single_heap (a := .tmp_lits) (by decide) hm0
        change (Eq (h0.At hp) ⋆ array (t := i32) h0.tmp_lits vsi.tmp_lits ⋆
          (ArrSet h0 (congEvalGateArrs.filter (· ≠ .tmp_lits)) vsi ⋆ R)) m0 at hm_tl
        refine wp_call_of_spec _ _ ?_; dsimp only [vals, Arg.val]; apply hSort
        refine ⟨vsi.tmp_lits, _, by omega,
          by framecalc using hm_tl, fun tmps m1 htl_s hperm _ hm1 => ?_⟩
        have htl_s' : tmps.length = h0.max_vars.toNat := htl_s.trans htl0
        have hperm' : (tmps.take eff_a.toNat).Perm ((scr0.drop (g.toNat + 2)).take eff_a.toNat) :=
          htake_eq ▸ hperm
        have hlt_s : ∀ k < eff_a.toNat, (tmps[k]?.getD 0#32).toNat < 2 * h0.cur_vars.toNat := by
          intro k hk
          have hmem : tmps[k]'(by omega) ∈ vsi.tmp_lits.take eff_a.toNat :=
            hperm.subset (ev_mem_take_of_lt hk (by omega))
          obtain ⟨j, hj, hget⟩ := ev_lt_take_of_mem hmem
          have h1 := (htmp_i j (by omega)).1
          rwa [hget, Option.getD_some, ← Option.getD_some (a := tmps[k]'(by omega)) (b := 0#32),
            ← List.getElem?_eq_getElem (by omega)] at h1
        have hms : EvHeap h0 hp (vsi.set .tmp_lits tmps) R m1 :=
          ev_set_single_heap (a := .tmp_lits) (by decide) rfl (v := tmps) (by
            change (Eq (h0.At hp) ⋆ array (t := i32) h0.tmp_lits
              ((vsi.set .tmp_lits tmps).get .tmp_lits) ⋆
              (ArrSet h0 (congEvalGateArrs.filter (· ≠ .tmp_lits)) vsi ⋆ R)) m1
            rw [ArrVals.get_set_self vsi .tmp_lits tmps]; framecalc using hm1)
        sym =>
          fsteps_nogrp
          ftactic => exact ⟨tmps, htl_s', hperm', hlt_s, hms⟩

private noncomputable abbrev evRawExtTag2BodyExpr {V : Ty → Type} {L : List Ty → Type}
    (hp g ctrl64 scrPtr tmpPtr : V i64) (next_ep raw_lhs ld344 : V i32)
    (J338 : L [i32, .bool, .bool]) : Expr V L [i64] :=
  evLdK32 tmpPtr 1 fun ld348 =>
  evLdK32 tmpPtr 2 fun ld352 =>
  .group (sig := [[i32, .bool, .bool, i32, i32, i32]]) (fun (_J353, ()) =>
    .cons (fun (p0, (p1, (p2, (_p3, (_p4, (_p5, ())))))) =>
      .jump J338 (.var p0, (.var p1, (.var p2, ()))) ) .nil) fun (J353, ()) =>
  evL2 (.xor i32) (.var ld348) (.imm 1) fun v354 =>
  evCmp32 .eq (.var ld352) (.var v354) fun v355 => .jnz (.var v355) (
    .jump J353 (.var raw_lhs, (.imm false, (.imm false,
      (.var ld344, (.var ld348, (.var ld352, ())))))) ) (
  .group (sig := [[i32, .bool, .bool, i32, i32, i32]]) (fun (_J356, ()) =>
    .cons (fun (q0, (q1, (q2, (q3, (q4, (q5, ())))))) =>
      .jump J353 (.var q0, (.var q1, (.var q2, (.var q3, (.var q4, (.var q5, ())))))) ) .nil)
    fun (J356, ()) =>
  evCmp32 .eq (.var ld352) (.var ld348) fun v357 => .jnz (.var v357) (
    evEquivExpr hp ctrl64 raw_lhs ld348 next_ep (.imm false) fun p360 =>
    .jump J356 (.var raw_lhs, (.imm false, (.var p360,
      (.var ld344, (.var ld348, (.var ld352, ())))))) ) (
  .group (sig := [[i32, i32, i32]]) (fun (_J358, ()) =>
    .cons (fun (p358_0, (p358_1, (p358_2, ()))) =>
  .group (sig := [[i32, i32, i32]]) (fun (_J458, ()) =>
    .cons (fun (p458_0, (p458_1, (p458_2, ()))) =>
    .let_ ⟨.sext 32 64, (.imm 0, ())⟩ fun (v558, ()) =>
    evL2 (.mul i64) (.var v558) (.imm 4) fun v559 =>
    evL2 (.add i64) (.var tmpPtr) (.var v559) fun v560 =>
    .store (t := i32) (.var p358_0) (.var v560) (
    .let_ ⟨.sext 32 64, (.imm 1, ())⟩ fun (v561, ()) =>
    evL2 (.mul i64) (.var v561) (.imm 4) fun v562 =>
    evL2 (.add i64) (.var tmpPtr) (.var v562) fun v563 =>
    .store (t := i32) (.var p458_1) (.var v563) (
    .let_ ⟨.sext 32 64, (.imm 2, ())⟩ fun (v564, ()) =>
    evL2 (.mul i64) (.var v564) (.imm 4) fun v565 =>
    evL2 (.add i64) (.var tmpPtr) (.var v565) fun v566 =>
    .store (t := i32) (.var p458_2) (.var v566) (
    evL2 (.mul i64) (.var g) (.imm 4) fun v567 =>
    evL2 (.add i64) (.var scrPtr) (.var v567) fun v568 =>
    .store (t := i32) (.var p458_0) (.var v568) (
    evL2 (.add i64) (.var g) (.imm 2) fun v569 =>
    evL2 (.mul i64) (.var v569) (.imm 4) fun v570 =>
    evL2 (.add i64) (.var scrPtr) (.var v570) fun v571 =>
    .store (t := i32) (.var p358_0) (.var v571) (
    evL2 (.add i64) (.var g) (.imm 3) fun v572 =>
    evL2 (.mul i64) (.var v572) (.imm 4) fun v573 =>
    evL2 (.add i64) (.var scrPtr) (.var v573) fun v574 =>
    .store (t := i32) (.var p458_1) (.var v574) (
    evL2 (.add i64) (.var g) (.imm 4) fun v575 =>
    evL2 (.mul i64) (.var v575) (.imm 4) fun v576 =>
    evL2 (.add i64) (.var scrPtr) (.var v576) fun v577 =>
    .store (t := i32) (.var p458_2) (.var v577) (
    .jump J356 (.var p458_0, (.imm true, (.imm false,
      (.var p358_0, (.var p458_1, (.var p458_2, ())))))) ) ) ) ) ) ) ) ) .nil)
    fun (J458, ()) =>
    evL2 (.and i32) (.var p358_1) (.imm 1) fun v459 =>
    evCmp32 .ne (.var v459) (.imm 0) fun v460 => .jnz (.var v460) (
      evL2 (.xor i32) (.var raw_lhs) (.imm 1) fun v461 =>
      evL2 (.xor i32) (.var p358_1) (.imm 1) fun v462 =>
      evL2 (.xor i32) (.var p358_2) (.imm 1) fun v463 =>
      .jump J458 (.var v461, (.var v462, (.var v463, ()))) ) (
      .jump J458 (.var raw_lhs, (.var p358_1, (.var p358_2, ()))) ) ) .nil)
    fun (J358, ()) =>
    evL2 (.and i32) (.var ld344) (.imm 1) fun v359 =>
    evCmp32 .ne (.var v359) (.imm 0) fun v360 => .jnz (.var v360) (
      evL2 (.xor i32) (.var ld344) (.imm 1) fun v361 =>
      .jump J358 (.var v361, (.var ld352, (.var ld348, ()))) ) (
      .jump J358 (.var ld344, (.var ld348, (.var ld352, ()))) ) ) )

private noncomputable abbrev evRawExtTag2Expr {V : Ty → Type} {L : List Ty → Type}
    (hp g ctrl64 scrPtr tmpPtr : V i64) (next_ep raw_lhs : V i32)
    (J338 : L [i32, .bool, .bool]) : Expr V L [i64] :=
  evLdK32 tmpPtr 0 fun ld344 =>
    evRawExtTag2BodyExpr hp g ctrl64 scrPtr tmpPtr next_ep raw_lhs ld344 J338

private theorem ev_raw_ext_tag2_wp (Γ : Env)
    (hEquiv : Γ.Has "kissat_congruence_eval_equiv" congEvalEquivSpec)
    {maxA : Nat} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {g_len ctrl_off o b t i q ht_off ht_sz : Nat} {scr0 scr_in : List (BitVec 32)}
    {h0 : FullHdr} {vs0 vsi : ArrVals} {hp g ctrl64 : BitVec 64} {m0 : Mem 64}
    {next_ep raw_lhs mword gtype eff_a : BitVec 32}
    {J338 : Cont [i32, .bool, .bool]}
    {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost}
    (hctrl : ctrl64.toNat = ctrl_off)
    (hg0 : scr0[g.toNat]? = some raw_lhs) (hg1 : scr0[g.toNat + 1]? = some mword)
    (hng : (mword &&& congGarbFlag) = 0#32)
    (hgtype : gtype = 2#32) (hgt : gtype = if mword >>> 28 = 3#32 then 0#32 else mword >>> 28)
    (heff3 : eff_a = 3#32) (hscr_eq : vsi.scratch_buf = scr_in)
    (hpref : ∀ idx < g_len, scr_in[idx]? = scr0[idx]?)
    (hgat0 : CongGateAt maxA F_cur h0.cur_vars.toNat scr0 g_len g.toNat)
    (htmp_i : ∀ k < eff_a.toNat, (vsi.tmp_lits[k]?.getD 0#32).toNat < 2 * h0.cur_vars.toNat ∧
      vsi.tmp_lits[k]? = scr0[g.toNat + 2 + k]?)
    (hite_g : IteGateDef (cnfOfClauses F_cur) raw_lhs.toNat
      (scr0[g.toNat + 2]?.getD 0#32).toNat (scr0[g.toNat + 3]?.getD 0#32).toNat
      (scr0[g.toNat + 4]?.getD 0#32).toNat)
    (hok : EvCoreOk maxA F0 F_cur g_len g.toNat ctrl_off o b t i q ht_off ht_sz scr0 scr_in
      h0 h0 vs0 vsi)
    (hm0 : EvHeap h0 hp vsi R m0)
    (hQ2 : ∀ h' vs' m', EvCoreOk maxA F0 F_cur g_len g.toNat ctrl_off o b t i q ht_off ht_sz
      scr0 scr_in h0 h' vs0 vs' → F0.Unsat → EvHeap h' hp vs' R m' → Q (2#64, ()) m')
    (hJ338 : ∀ lhs' nh' ch' h' vs' m',
      (nh' = true →
        EvCoreOk maxA F0 F_cur g_len g.toNat ctrl_off o b t i q ht_off ht_sz scr0 scr_in
          h0 h' vs0 vs' ∧
        EvHashGateOk maxA F_cur h0.cur_vars.toNat gtype gtype eff_a lhs' vs'.tmp_lits) →
      (nh' = false →
        EvCoreOkGarb maxA F0 F_cur g_len g.toNat ctrl_off o b t i q ht_off ht_sz scr0 scr_in
          h0 h' vs0 vs') →
      EvHeap h' hp vs' R m' → J338 (lhs', nh', ch', ()) m') :
    wp Γ Q X (.load i32 (.var (h0.tmp_lits + BitVec.ofNat 64 0 * 4)) fun ld344 =>
      evRawExtTag2BodyExpr hp g ctrl64 h0.scratch_buf h0.tmp_lits next_ep raw_lhs ld344 J338)
      m0 := by
  subst hctrl
  have hsc := hok.1.core.caps.scratch_cap_lt
  have hmx := hok.1.core.bounds.max_vars_lt; unfold dimacsBound at hsc hmx
  have hcv_le : h0.cur_vars.toNat ≤ h0.max_vars.toNat := hok.1.core.bounds.cur_vars_le
  have htl0 : vsi.tmp_lits.length = h0.max_vars.toNat := hok.1.arr_lens .tmp_lits (by decide)
  have hsl0 : vsi.scratch_buf.length = h0.scratch_cap.toNat :=
    hok.1.arr_lens .scratch_buf (by decide)
  obtain ⟨l', m', _, hl', hm', hraw_lt, hbd_g, _, har_cv, har_max, _, hcol_g, _, _, hsem⟩ := hgat0
  rcases Option.some.inj (hl'.symm.trans hg0) with rfl
  rcases Option.some.inj (hm'.symm.trans hg1) with rfl
  obtain ⟨_, hkind⟩ := hsem hng
  have htag2 : (m' >>> 28).toNat = 2 := by
    subst hgt
    by_cases h3 : m' >>> 28 = 3#32
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h3)] at hgtype; cases hgtype
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h3)] at hgtype; rw [hgtype]; decide
  have har3 : congGateArity m' = 3 := by
    rcases hkind with ⟨⟨h0', _⟩ | ⟨h3', _⟩, _⟩ | ⟨h1', _⟩ | ⟨_, h3', _⟩ <;>
      first | omega | exact h3'
  have hno_col : (m' &&& 0x08000000#32) = 0#32 := by
    by_cases h : (m' &&& 0x08000000#32) = 0#32
    · exact h
    · exfalso; have := (hcol_g h).1; omega
  have hstr3 : congGateStride m' = 3 := by unfold congGateStride; simp [hno_col, har3]
  have hstr0 : congGateStride (scr0[g.toNat + 1]?.getD 0#32) = 3 := by
    rw [hg1, Option.getD_some]; exact hstr3
  have hcap5 := t2_gn5_le_cap hstr0 hok
  have heff3n : eff_a.toNat = 3 := by rw [heff3]; decide
  have h0_tmp : 0 < vsi.tmp_lits.length := by omega
  have h1_tmp : 1 < vsi.tmp_lits.length := by omega
  have h2_tmp : 2 < vsi.tmp_lits.length := by omega
  let lc := vsi.tmp_lits[0]'h0_tmp
  let lt := vsi.tmp_lits[1]'h1_tmp
  let le := vsi.tmp_lits[2]'h2_tmp
  have hlc_lt : lc.toNat < 2 * h0.cur_vars.toNat := by
    simpa [lc, List.getElem?_eq_getElem h0_tmp] using (htmp_i 0 (by omega)).1
  have hlt_lt : lt.toNat < 2 * h0.cur_vars.toNat := by
    simpa [lt, List.getElem?_eq_getElem h1_tmp] using (htmp_i 1 (by omega)).1
  have hle_lt : le.toNat < 2 * h0.cur_vars.toNat := by
    simpa [le, List.getElem?_eq_getElem h2_tmp] using (htmp_i 2 (by omega)).1
  have hite : ∀ α : Nat → Bool, (cnfOfClauses F_cur).Sat α →
      evalLitVal α l'.toNat =
        if evalLitVal α lc.toNat then evalLitVal α lt.toNat else evalLitVal α le.toNat := by
    intro α hα
    have h0 := (htmp_i 0 (by omega)).2
    have h1 := (htmp_i 1 (by omega)).2
    have h2 := (htmp_i 2 (by omega)).2
    have h := iteGateDef_eval hα hite_g
    rw [← h0, ← h1, ← h2, List.getElem?_eq_getElem h0_tmp, List.getElem?_eq_getElem h1_tmp,
      List.getElem?_eq_getElem h2_tmp, Option.getD_some, Option.getD_some, Option.getD_some] at h
    exact h
  have h0_sext : (BitVec.signExtend 64 (0#32 : BitVec 32)).toNat < vsi.tmp_lits.length := by
    have : (BitVec.signExtend 64 (0#32 : BitVec 32)).toNat = 0 := by decide
    omega
  have h1_sext : (BitVec.signExtend 64 (1#32 : BitVec 32)).toNat < vsi.tmp_lits.length := by
    have : (BitVec.signExtend 64 (1#32 : BitVec 32)).toNat = 1 := by decide
    omega
  have h2_sext : (BitVec.signExtend 64 (2#32 : BitVec 32)).toNat < vsi.tmp_lits.length := by
    have : (BitVec.signExtend 64 (2#32 : BitVec 32)).toNat = 2 := by decide
    omega
  have hm_tl := ev_carve_single_heap (a := .tmp_lits) (by decide) hm0
  change (Eq (h0.At hp) ⋆ array (t := i32) h0.tmp_lits vsi.tmp_lits ⋆
    (ArrSet h0 (congEvalGateArrs.filter (· ≠ .tmp_lits)) vsi ⋆ R)) m0 at hm_tl
  let P_out : Tup Val [i32, .bool, .bool, i32, i32, i32] → Mem 64 → Prop :=
    fun (lhs', nh', _, _, _, _, ()) mj => ∃ hj vsj,
      (nh' = true →
        EvCoreOk maxA F0 F_cur g_len g.toNat ctrl64.toNat o b t i q ht_off ht_sz scr0 scr_in
          h0 hj vs0 vsj ∧
        EvHashGateOk maxA F_cur h0.cur_vars.toNat gtype gtype eff_a lhs' vsj.tmp_lits) ∧
      (nh' = false →
        EvCoreOkGarb maxA F0 F_cur g_len g.toNat ctrl64.toNat o b t i q ht_off ht_sz scr0 scr_in
          h0 hj vs0 vsj) ∧
      EvHeap hj hp vsj R mj
  sym =>
    fsteps_nogrp
    ftactic =>
      have hm_p := ev_pack_single_heap (a := .tmp_lits) (by decide)
        (by simpa only [arrset_simp] using hm_tl)
      clear hm_tl
      refine wp_join_group P_out
        (fun _ ⟨lhs', nh', ch', _, _, _, _⟩ mj ⟨hj, vsj, ht, hf, hmj⟩ => by
          dsimp only [Blocks.get]; exact hJ338 lhs' nh' ch' hj vsj mj ht hf hmj) ?_
      intro J353 hJ353
      sym =>
        fsteps_nogrp
        · ftactic =>
            exact ⟨h0, vsi, fun h => absurd h (by decide),
              fun _ => evCoreOkGarb_of_evCoreOk hok, hm_p⟩
        · ftactic =>
            refine wp_join_group P_out
              (fun _ ⟨p0, p1, p2, p3, p4, p5, _⟩ mj h => by
                dsimp only [Blocks.get]; exact hJ353 (p0, p1, p2, p3, p4, p5, ()) mj h) ?_
            intro J356 hJ356
            sym =>
              fsteps_nogrp
              · ftactic =>
                  have heqv : LitEquiv (cnfOfClauses F_cur) l'.toNat lt.toNat :=
                    ev_litEquiv_of_eval fun α hα => by
                      rw [hite α hα, show le = lt from hc]; cases evalLitVal α lc.toNat <;> rfl
                  refine ev_equiv_wp Γ hEquiv rfl hok hraw_lt hlt_lt heqv hm_p hQ2
                    fun ch' h' vs' m' _ _ hok' hm' => ?_
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      exact ⟨h', vs', fun h => absurd h (by decide),
                        fun _ => evCoreOkGarb_of_evCoreOk hok', hm'⟩
              · ftactic =>
                  refine wp_join_group (ts := [i32, i32, i32])
                    (fun (c1, t1, e1, ()) m88 => m0 = m88 ∧ c1.toNat < 2 * h0.cur_vars.toNat ∧
                      t1.toNat < 2 * h0.cur_vars.toNat ∧ e1.toNat < 2 * h0.cur_vars.toNat ∧
                      ∀ α, (cnfOfClauses F_cur).Sat α → evalLitVal α l'.toNat =
                        if evalLitVal α c1.toNat then evalLitVal α t1.toNat
                        else evalLitVal α e1.toNat) ?_ ?_
                  · rintro _ ⟨c1, t1, e1, ⟨⟩⟩ m88 ⟨rfl, hc1_lt, ht1_lt, he1_lt, hite1⟩
                    rw [Blocks.get_here]
                    refine wp_join_group (ts := [i32, i32, i32])
                      (fun (lhs2, t2, e2, ()) m92 => m0 = m92 ∧
                        lhs2.toNat < 2 * h0.cur_vars.toNat ∧ t2.toNat < 2 * h0.cur_vars.toNat ∧
                        e2.toNat < 2 * h0.cur_vars.toNat ∧
                        ∀ α, (cnfOfClauses F_cur).Sat α → evalLitVal α lhs2.toNat =
                          if evalLitVal α c1.toNat then evalLitVal α t2.toNat
                          else evalLitVal α e2.toNat) ?_ ?_
                    · rintro _ ⟨lhs2, t2, e2, ⟨⟩⟩ m92 ⟨rfl, hl2_lt, ht2_lt, he2_lt, hite2⟩
                      rw [Blocks.get_here]
                      have hm_ts := ev_carve_heap (sub := [.tmp_lits, .scratch_buf])
                        (by decide) (by decide) hm_p
                      dsimp only [ArrSet.cons, ArrSet.nil, arrAtom] at hm_ts
                      rw [Std.ExtHashMap.sep_emp] at hm_ts
                      have hg0_lt : g.toNat < vsi.scratch_buf.length := by omega
                      have hg2_lt : (g + 2#64).toNat < vsi.scratch_buf.length := by bv_omega
                      have hg3_lt : (g + 3#64).toNat < vsi.scratch_buf.length := by bv_omega
                      have hg4_lt : (g + 4#64).toNat < vsi.scratch_buf.length := by bv_omega
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          rename_i m_new _ _ _ hm_new
                          let tmp' := ((vsi.tmp_lits.set 0 c1).set 1 t2).set 2 e2
                          let scr' := (((vsi.scratch_buf.set g.toNat lhs2).set (g.toNat + 2)
                            c1).set (g.toNat + 3) t2).set (g.toNat + 4) e2
                          have hm_fin : EvHeap h0 hp ((vsi.set .tmp_lits tmp').set
                              .scratch_buf scr') R m_new :=
                            t2_pack_tmp_scr (tmp' := tmp') (scr' := scr') (by
                              simp only [tmp', scr'] at hm_new ⊢; framecalc using hm_new)
                          have htl' : tmp'.length = h0.max_vars.toNat := by simp [tmp', htl0]
                          have hok_t := evCoreOk_tmp hok htl'
                          have hmw_i : vsi.scratch_buf[g.toNat + 1]? = some m' := by
                            rw [hscr_eq, hpref (g.toNat + 1) (by omega)]; exact hg1
                          have h3_cv : 3 ≤ h0.cur_vars.toNat := har3 ▸ har_cv
                          have h3_max : 3 ≤ maxA := har3 ▸ har_max
                          have hgat' := t2_congGateAt_ite (by rw [hsl0]; exact hcap5.2) hcap5.1
                            (by omega) h3_cv h3_max hmw_i htag2 har3 hstr3 hno_col
                            hl2_lt hc1_lt ht2_lt he2_lt (iteGateDef_of_eval_eq hite2)
                          have hok' := t2_evCoreOk_rewrite_ite hstr0 hok_t hgat'
                          have h0_s : tmp'[0]?.getD 0#32 = c1 := by simp [tmp', h0_tmp]
                          have h1_s : tmp'[1]?.getD 0#32 = t2 := by simp [tmp', h1_tmp]
                          have h2_s : tmp'[2]?.getD 0#32 = e2 := by simp [tmp', h2_tmp]
                          have htmp'_lt : ∀ k < eff_a.toNat,
                              (tmp'[k]?.getD 0#32).toNat < 2 * h0.cur_vars.toNat := by
                            intro k hk; rcases k with _ | _ | _ | _
                            · rw [h0_s]; exact hc1_lt
                            · rw [h1_s]; exact ht2_lt
                            · rw [h2_s]; exact he2_lt
                            · omega
                          have htmp_self : ((vsi.set .tmp_lits tmp').set .scratch_buf
                              scr').tmp_lits = tmp' :=
                            ArrVals.get_set_ne (a := .scratch_buf) (b := .tmp_lits)
                              (vsi.set .tmp_lits tmp') (by decide) scr'
                          exact ⟨h0, (vsi.set .tmp_lits tmp').set .scratch_buf scr',
                            fun _ => ⟨hok', hl2_lt, by omega, by omega, by omega,
                              by rw [htmp_self]; exact htmp'_lt, Or.inl rfl,
                              fun h => absurd (hgtype.symm.trans h) (by decide),
                              fun h => absurd (hgtype.symm.trans h) (by decide),
                              fun _ => ⟨heff3, fun α hα => by
                                rw [htmp_self, h0_s, h1_s, h2_s]; exact hite2 α hα⟩,
                              Or.inr (Or.inr hgtype)⟩,
                            fun h => absurd h (by decide), hm_fin⟩
                    · intro J458 hJ458
                      sym =>
                        fsteps_nogrp
                        · ftactic =>
                            refine ⟨rfl, ev_bv32_xor1_lt_cv hraw_lt, ev_bv32_xor1_lt_cv ht1_lt,
                              ev_bv32_xor1_lt_cv he1_lt, fun α hα => ?_⟩
                            simp only [show (1 : BitVec 32) = 1#32 from rfl]
                            rw [cg_bv32_xor1_eq_litNeg, cg_bv32_xor1_eq_litNeg,
                              cg_bv32_xor1_eq_litNeg, evalLitVal_litNeg, evalLitVal_litNeg,
                              evalLitVal_litNeg, hite1 α hα]
                            cases evalLitVal α c1.toNat <;> rfl
                        · ftactic => exact ⟨rfl, hraw_lt, ht1_lt, he1_lt, hite1⟩
                  · intro J358 hJ358
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          refine ⟨rfl, ev_bv32_xor1_lt_cv hlc_lt, hle_lt, hlt_lt, fun α hα => ?_⟩
                          simp only [show (1 : BitVec 32) = 1#32 from rfl]
                          rw [cg_bv32_xor1_eq_litNeg, evalLitVal_litNeg, hite α hα]
                          cases evalLitVal α lc.toNat <;> rfl
                      · ftactic => exact ⟨rfl, hlc_lt, hlt_lt, hle_lt, hite⟩

/-! ## 4. Normal Mode: Pre-Scans, `ht_remove`, and Tag 0/1/2 Dispatch (`ev_normal_dispatch_wp`) -/

private theorem ev_ht_remove_pre_wp (Γ : Env)
    (hHtRemove : Γ.Has "kissat_congruence_ht_remove" congHtRemoveSpec)
    {maxA : Nat} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {g_len g_n ctrl_off o b t i q ht_off ht_sz : Nat} {scr0 scr_in : List (BitVec 32)}
    {h0 h : FullHdr} {vs0 vs : ArrVals} {hp g ht64 sz64 tag_arity : BitVec 64} {m : Mem 64}
    {k : Expr Val (fun ts => Tup Val ts → Mem 64 → Prop) [i64]}
    {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost}
    (hht_o : ht64.toNat = ht_off) (hht_s : sz64.toNat = ht_sz)
    (har_mv : (tag_arity &&& 0xFFFFFFFF#64).toNat ≤ h.max_vars.toNat)
    (hok : EvCoreOk maxA F0 F_cur g_len g_n ctrl_off o b t i q ht_off ht_sz scr0 scr_in h0 h vs0 vs)
    (hm : EvHeap h hp vs R m)
    (hk : ∀ vs' m', vs'.tmp_lits = vs.tmp_lits →
      (∀ idx < ht_off, vs'.scratch_buf[idx]? = vs.scratch_buf[idx]?) →
      EvCoreOk maxA F0 F_cur g_len g_n ctrl_off o b t i q ht_off ht_sz scr0 scr_in h0 h vs0 vs' →
      EvHeap h hp vs' R m' → wp Γ Q X k m') :
    wp Γ Q X (.call "kissat_congruence_ht_remove" (as := [i64, i64, i64, i64, i64]) (bs := [])
      (.var hp, (.var ht64, (.var sz64, (.var g, (.var tag_arity, ()))))) fun () => k) m := by
  subst hht_o hht_s
  have hm_sub := ev_carve_heap congHtRemoveArrs_sub_evalGate congHtRemoveArrs_nodup hm
  have hlay := hok.2.2.2.2.2.2.2.1
  have hmv := hok.1.core.bounds.max_vars_lt
  have hsc := hok.1.core.caps.scratch_cap_lt
  have ht_pos := hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have ht_cap := hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_call_of_spec _ _ ?_; dsimp only [vals, Arg.val]; apply hHtRemove
      refine ⟨h, vs, _, hmv, hsc,
        fun a ha => hok.1.arr_lens a (congHtRemoveArrs_sub_evalGate ha),
        har_mv, ht_pos, ht_cap, hm_sub, ?_⟩
      intro scr' m' hlen' hfr hslots hm'
      have hok' := evCoreOk_htRemove hok hlen' hfr hslots
      have hm_pack := ev_overlay_heap congHtRemoveArrs_sub_evalGate congHtRemoveArrs_nodup
        (rfl : h.CfgEq h) hm'
      have hov : cgOverlay congHtRemoveArrs (vs.set .scratch_buf scr') vs =
          vs.set .scratch_buf scr' := by
        apply ArrVals.ext; intro a
        by_cases ha : a ∈ congHtRemoveArrs
        · exact cgOverlay_mem ha
        · rw [cgOverlay_not_mem ha]
          have hne : a ≠ .scratch_buf := fun h => ha (h ▸ by decide)
          exact (ArrVals.get_set_ne (a := .scratch_buf) (b := a) vs hne scr').symm
      rw [hov] at hm_pack
      have htmp_eq : (vs.set .scratch_buf scr').tmp_lits = vs.tmp_lits :=
        ArrVals.get_set_ne (a := .scratch_buf) (b := .tmp_lits) vs (by decide) scr'
      have hsc_pre : ∀ idx < ht64.toNat,
          (vs.set .scratch_buf scr').scratch_buf[idx]? = vs.scratch_buf[idx]? := by
        intro idx hi; change scr'[idx]? = vs.scratch_buf[idx]?; exact hfr idx (Or.inl hi)
      exact hk _ m' htmp_eq hsc_pre hok' hm_pack

private noncomputable abbrev evHtRemoveGarbExpr {V : Ty → Type} {L : List Ty → Type}
    (hp g ht64 sz64 scrPtr : V i64) (mword gtype eff_a : V i32) : Expr V L [i64] :=
  .let_ ⟨.zext 32 64, (.var gtype, ())⟩ fun (v1, ()) =>
  .let_ ⟨.sext 32 64, (.imm 32, ())⟩ fun (v2, ()) =>
  evL2 (.shl i64) (.var v1) (.var v2) fun v3 =>
  .let_ ⟨.zext 32 64, (.var eff_a, ())⟩ fun (v4, ()) =>
  evL2 (.or i64) (.var v3) (.var v4) fun v5 =>
  .call "kissat_congruence_ht_remove" (as := [i64, i64, i64, i64, i64]) (bs := [])
    (.var hp, (.var ht64, (.var sz64, (.var g, (.var v5, ()))))) fun () =>
  evL2 (.add i64) (.var g) (.imm 1) fun v6 =>
  evL2 (.mul i64) (.var v6) (.imm 4) fun v7 =>
  evL2 (.add i64) (.var scrPtr) (.var v7) fun v8 =>
  evL2 (.or i32) (.var mword) (.imm 67108864) fun v9 =>
  .store (t := i32) (.var v9) (.var v8) (.ret (.imm 0, ()))

private theorem ev_ht_remove_garb_call_wp (Γ : Env)
    (hHtRemove : Γ.Has "kissat_congruence_ht_remove" congHtRemoveSpec)
    {maxA : Nat} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {g_len ctrl_off o b t i q ht_off ht_sz : Nat} {scr0 scr_in : List (BitVec 32)}
    {h0 : FullHdr} {vs0 vsi : ArrVals} {hp g ht64 sz64 tag_arity : BitVec 64} {m0 : Mem 64}
    {mword : BitVec 32}
    {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost}
    (hht_o : ht64.toNat = ht_off) (hht_s : sz64.toNat = ht_sz) (hg_ht : g_len ≤ ht_off)
    (har_mv : (tag_arity &&& 0xFFFFFFFF#64).toNat ≤ h0.max_vars.toNat)
    (hmw : vsi.scratch_buf[g.toNat + 1]? = some mword)
    (hok : EvCoreOk maxA F0 F_cur g_len g.toNat ctrl_off o b t i q ht_off ht_sz scr0 scr_in
      h0 h0 vs0 vsi)
    (hm0 : EvHeap h0 hp vsi R m0)
    (hQ_all : ∀ r h' vs' m',
      EvCoreOk maxA F0 F_cur g_len g.toNat ctrl_off o b t i q ht_off ht_sz scr0 scr_in
        h0 h' vs0 vs' →
      ((r &&& 2#64) = 0#64 → True) → ((r &&& 2#64) ≠ 0#64 → F0.Unsat) →
      EvHeap h' hp vs' R m' → Q (r, ()) m') :
    wp Γ Q X (
      .call "kissat_congruence_ht_remove" (as := [i64, i64, i64, i64, i64]) (bs := [])
        (.var hp, (.var ht64, (.var sz64, (.var g, (.var tag_arity, ()))))) fun () =>
      evL2 (.add i64) (.var g) (.imm 1) fun v6 =>
      evL2 (.mul i64) (.var v6) (.imm 4) fun v7 =>
      evL2 (.add i64) (.var h0.scratch_buf) (.var v7) fun v8 =>
      evL2 (.or i32) (.var mword) (.imm 67108864) fun v9 =>
      .store (t := i32) (.var v9) (.var v8) (.ret (.imm 0, ()))) m0 := by
  have hsc := hok.1.core.caps.scratch_cap_lt; unfold dimacsBound at hsc
  have hgl_cap : g_len ≤ h0.scratch_cap.toNat := by
    have h1 := hok.2.2.2.2.2.2.2.1.2.2.2.1
    have h2 := hok.2.2.2.2.2.2.2.1.2.1; omega
  have hgn_bd : g.toNat + 2 ≤ g_len := by
    have := congGateAt_end_le (congGateSeqOk_at_of_inSeq hok.2.2.2.1 hok.2.2.2.2.1); omega
  refine ev_ht_remove_pre_wp Γ hHtRemove hht_o hht_s har_mv hok hm0
    fun vs1 m1 _ hpre1 hok1 hm1 => ?_
  have hsl1 : vs1.scratch_buf.length = h0.scratch_cap.toNat :=
    hok1.1.arr_lens .scratch_buf (by decide)
  have hidx_lt : (g + 1#64).toNat < vs1.scratch_buf.length := by bv_omega
  have hm_sc := ev_carve_single_heap (a := .scratch_buf) (by decide) hm1
  change (Eq (h0.At hp) ⋆ array (t := i32) h0.scratch_buf vs1.scratch_buf ⋆
    (ArrSet h0 (congEvalGateArrs.filter (· ≠ .scratch_buf)) vs1 ⋆ R)) m1 at hm_sc
  sym =>
    fsteps_nogrp
    ftactic =>
      rename_i m_new _ _ _ hm_new
      have hidx_eq : (g + 1#64).toNat = g.toNat + 1 := by bv_omega
      have hmw1 : vs1.scratch_buf[g.toNat + 1]? = some mword := by
        rw [hpre1 (g.toNat + 1) (by omega)]; exact hmw
      let scr' := vs1.scratch_buf.set (g.toNat + 1) (mword ||| 67108864#32)
      have hm_pack : EvHeap h0 hp (vs1.set .scratch_buf scr') R m_new :=
        ev_set_single_heap (a := .scratch_buf) (by decide) rfl (v := scr') (by
          change (Eq (h0.At hp) ⋆ array (t := i32) h0.scratch_buf
            ((vs1.set .scratch_buf scr').get .scratch_buf) ⋆
            (ArrSet h0 (congEvalGateArrs.filter (· ≠ .scratch_buf)) vs1 ⋆ R)) m_new
          rw [ArrVals.get_set_self vs1 .scratch_buf scr']
          dsimp only [scr']; rw [← hidx_eq]; framecalc using hm_new)
      exact hQ_all 0#64 h0 (vs1.set .scratch_buf scr') m_new
        (evCoreOk_set_garb hok1 hmw1) (fun _ => trivial) (fun h => absurd rfl h) hm_pack

private theorem ev_ht_remove_garb_ret0 (Γ : Env)
    (hHtRemove : Γ.Has "kissat_congruence_ht_remove" congHtRemoveSpec)
    {maxA : Nat} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {g_len ctrl_off o b t i q ht_off ht_sz : Nat} {scr0 scr_in : List (BitVec 32)}
    {h0 : FullHdr} {vs0 vsi : ArrVals} {hp g ht64 sz64 : BitVec 64} {m0 : Mem 64}
    {mword gtype eff_a : BitVec 32}
    {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost}
    (hht_o : ht64.toNat = ht_off) (hht_s : sz64.toNat = ht_sz) (hg_ht : g_len ≤ ht_off)
    (heff_mv : eff_a.toNat ≤ h0.max_vars.toNat)
    (hmw : vsi.scratch_buf[g.toNat + 1]? = some mword)
    (hok : EvCoreOk maxA F0 F_cur g_len g.toNat ctrl_off o b t i q ht_off ht_sz scr0 scr_in
      h0 h0 vs0 vsi)
    (hm0 : EvHeap h0 hp vsi R m0)
    (hQ_all : ∀ r h' vs' m',
      EvCoreOk maxA F0 F_cur g_len g.toNat ctrl_off o b t i q ht_off ht_sz scr0 scr_in
        h0 h' vs0 vs' →
      ((r &&& 2#64) = 0#64 → True) → ((r &&& 2#64) ≠ 0#64 → F0.Unsat) →
      EvHeap h' hp vs' R m' → Q (r, ()) m') :
    wp Γ Q X (evHtRemoveGarbExpr hp g ht64 sz64 h0.scratch_buf mword gtype eff_a) m0 := by
  sym =>
    fsteps_nogrp
    ftactic =>
      exact ev_ht_remove_garb_call_wp Γ hHtRemove hht_o hht_s hg_ht
        ((ev_tag_arity_lo gtype eff_a) ▸ heff_mv) hmw hok hm0 hQ_all

private noncomputable abbrev evScanLoopExpr {V : Ty → Type} {L : List Ty → Type}
    (tmpPtr valPtr : V i64) (eff_a : V i32) (J436 : L []) : Expr V L [i64] :=
  .group (sig := [[.bool, i32]]) (fun (_J437, ()) => .cons (fun (p0, (_p1, ())) =>
    .jnz (.var p0) (.jump J436 ()) (.ret (.imm 4, ()))) .nil) fun (J437, ()) =>
  .group (sig := [[i32]]) (fun (J438, ()) => .cons (fun (p438, ()) =>
    evCmp32 .ult (.var p438) (.var eff_a) fun v538 => .jnz (.var v538) (
      evLd32 tmpPtr p438 fun ld542 =>
      evLd8 valPtr ld542 fun ld545 =>
      evSgn0 .ne ld545 fun v549 => .jnz (.var v549) (
        .jump J437 (.imm true, (.var p438, ())) ) (
        evL2 (.add i32) (.var p438) (.imm 1) fun v550 => .jump J438 (.var v550, ()) ) ) (
      .jump J437 (.imm false, (.var p438, ())) ) ) .nil) fun (J438, ()) =>
    .jump J438 (.imm 0, ())

private theorem ev_scan_loop_wp (Γ : Env)
    {h0 : FullHdr} {vsi : ArrVals} {hp : BitVec 64} {m0 : Mem 64}
    {eff_a : BitVec 32} {J436 : Cont []} {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost}
    (hmx : h0.max_vars.toNat < 2 * 2 ^ 28)
    (heff_mv : eff_a.toNat ≤ h0.max_vars.toNat)
    (htl0 : vsi.tmp_lits.length = h0.max_vars.toNat)
    (hvlen0 : vsi.values.length = 2 * h0.max_vars.toNat)
    (hcv_le : h0.cur_vars.toNat ≤ h0.max_vars.toNat)
    (htmp_lt : ∀ k < eff_a.toNat, (vsi.tmp_lits[k]?.getD 0#32).toNat < 2 * h0.cur_vars.toNat)
    (hm0 : EvHeap h0 hp vsi R m0)
    (hJ436 : J436 () m0) (hQ4 : Q (4#64, ()) m0) :
    wp Γ Q X (evScanLoopExpr h0.tmp_lits h0.values eff_a J436) m0 := by
  refine wp_join_group (ts := [.bool, i32]) (fun (_, _, ()) mj => mj = m0)
    (fun _ ⟨b, _, _⟩ mj hmj => by
      subst hmj; rw [Blocks.get_here]
      cases b <;> (sym => fsteps_nogrp)) ?_
  intro J437 hJ437
  have hm_tv := ev_carve_heap (sub := [.tmp_lits, .values]) (by decide) (by decide) hm0
  dsimp only [ArrSet.cons, ArrSet.nil, arrAtom] at hm_tv
  rw [Std.ExtHashMap.sep_emp] at hm_tv
  refine wp_loop_inv (ts := [i32])
    (fun (k, ()) mk => k.toNat ≤ eff_a.toNat ∧ mk = m0)
    (fun (k, ()) _ => eff_a.toNat - k.toNat)
    (fun _ _ => by sym => fsteps_nogrp; ftactic => exact ⟨by simp, rfl⟩)
    (fun _ ⟨k, ⟨⟩⟩ mk ⟨hk_le, hmk⟩ ihk => by
      subst hmk; rw [Blocks.get_here]
      sym =>
        fsteps_nogrp
        · ftactic =>
            have hk_lt : k.toNat < eff_a.toNat := by simpa using hc
            have hk_z : (k.setWidth 64).toNat < vsi.tmp_lits.length := by bv_omega
            have hl_lt : (vsi.tmp_lits[k.toNat]'(by omega)).toNat < 2 * h0.cur_vars.toNat := by
              have h := htmp_lt k.toNat hk_lt
              rwa [List.getElem?_eq_getElem (by omega), Option.getD_some] at h
            have hl_z : ((vsi.tmp_lits[k.toNat]'(by omega)).setWidth 64).toNat <
                vsi.values.length := by bv_omega
            have hk1 : (k + 1#32).toNat = k.toNat + 1 := by bv_omega
            sym =>
              fsteps_nogrp
              · ftactic => rfl
              · ftactic => rw [show (k + 1 : BitVec 32).toNat = k.toNat + 1 from hk1]; omega
              · ftactic =>
                  exact ⟨by rw [show (k + 1 : BitVec 32).toNat = k.toNat + 1 from hk1]; omega, rfl⟩
        · ftactic => rfl)

private noncomputable abbrev evScanModeExpr {V : Ty → Type} {L : List Ty → Type}
    (tmpPtr : V i64) (eff_a mode : V i32) (J436 : L []) : Expr V L [i64] :=
  .group (sig := [[.bool, i32]]) (fun (_J537, ()) => .cons (fun (p0, (_p1, ())) =>
    .jnz (.var p0) (.jump J436 ()) (.ret (.imm 4, ()))) .nil) fun (J537, ()) =>
  .group (sig := [[i32]]) (fun (J538, ()) => .cons (fun (p538, ()) =>
    evCmp32 .ult (.var p538) (.var eff_a) fun v638 => .jnz (.var v638) (
      evLd32 tmpPtr p538 fun ld642 =>
      evCmp32 .eq (.var ld642) (.var mode) fun v643 => .jnz (.var v643) (
        .jump J537 (.imm true, (.var p538, ())) ) (
        evLd32 tmpPtr p538 fun ld644 =>
        evL2 (.xor i32) (.var mode) (.imm 1) fun v645 =>
        evCmp32 .eq (.var ld644) (.var v645) fun v646 => .jnz (.var v646) (
          .jump J537 (.imm true, (.var p538, ())) ) (
          evL2 (.add i32) (.var p538) (.imm 1) fun v647 => .jump J538 (.var v647, ()) ) ) ) (
      .jump J537 (.imm false, (.var p538, ())) ) ) .nil) fun (J538, ()) =>
    .jump J538 (.imm 0, ())

private theorem ev_scan_mode_wp (Γ : Env)
    {h0 : FullHdr} {vsi : ArrVals} {hp : BitVec 64} {m0 : Mem 64}
    {eff_a mode : BitVec 32} {J436 : Cont []} {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost}
    (hmx : h0.max_vars.toNat < 2 * 2 ^ 28)
    (heff_mv : eff_a.toNat ≤ h0.max_vars.toNat)
    (htl0 : vsi.tmp_lits.length = h0.max_vars.toNat)
    (hm0 : EvHeap h0 hp vsi R m0)
    (hJ436 : J436 () m0) (hQ4 : Q (4#64, ()) m0) :
    wp Γ Q X (evScanModeExpr h0.tmp_lits eff_a mode J436) m0 := by
  refine wp_join_group (ts := [.bool, i32]) (fun (_, _, ()) mj => mj = m0)
    (fun _ ⟨b, _, _⟩ mj hmj => by
      subst hmj; rw [Blocks.get_here]
      cases b <;> (sym => fsteps_nogrp)) ?_
  intro J537 hJ537
  have hm_tl := ev_carve_single_heap (a := .tmp_lits) (by decide) hm0
  change (Eq (h0.At hp) ⋆ array (t := i32) h0.tmp_lits vsi.tmp_lits ⋆
    (ArrSet h0 (congEvalGateArrs.filter (· ≠ .tmp_lits)) vsi ⋆ R)) m0 at hm_tl
  refine wp_loop_inv (ts := [i32])
    (fun (k, ()) mk => k.toNat ≤ eff_a.toNat ∧ mk = m0)
    (fun (k, ()) _ => eff_a.toNat - k.toNat)
    (fun _ _ => by sym => fsteps_nogrp; ftactic => exact ⟨by simp, rfl⟩)
    (fun _ ⟨k, ⟨⟩⟩ mk ⟨hk_le, hmk⟩ ihk => by
      subst hmk; rw [Blocks.get_here]
      sym =>
        fsteps_nogrp
        · ftactic => rfl
        · ftactic => rfl
        · ftactic => bv_omega
        · ftactic => exact ⟨by bv_omega, rfl⟩
        · ftactic => rfl)

private noncomputable abbrev evNormalDispatchExpr {V : Ty → Type} {L : List Ty → Type}
    (hp g ht64 sz64 ctrl64 scrPtr tmpPtr valPtr : V i64)
    (next_ep arity gtype eff_a raw_lhs mode dst_lit : V i32) (is_simp : V .bool)
    (J335 : L [i32, i32, i32, .bool, .bool, .bool]) : Expr V L [i64] :=
  .let_ ⟨.zext 32 64, (.var gtype, ())⟩ fun (v536, ()) =>
  .let_ ⟨.sext 32 64, (.imm 32, ())⟩ fun (v537, ()) =>
  evL2 (.shl i64) (.var v536) (.var v537) fun v538 =>
  .let_ ⟨.zext 32 64, (.var eff_a, ())⟩ fun (v539, ()) =>
  evL2 (.or i64) (.var v538) (.var v539) fun v540 =>
  .call "kissat_congruence_ht_remove" (as := [i64, i64, i64, i64, i64]) (bs := [])
    (.var hp, (.var ht64, (.var sz64, (.var g, (.var v540, ()))))) fun () =>
  .group (sig := [[i32, i32, i32, .bool, .bool, .bool]]) (fun (_J541, ()) =>
    .cons (fun (p0, (p1, (p2, (p3, (p4, (p5, ())))))) =>
      .jump J335 (.var p0, (.var p1, (.var p2, (.var p3, (.var p4, (.var p5, ()))))))) .nil)
    fun (J541, ()) =>
  evCmp32 .eq (.var gtype) (.imm 0) fun v542 => .jnz (.var v542) (
    evTag0Expr hp g ctrl64 scrPtr tmpPtr valPtr next_ep arity gtype eff_a
      raw_lhs mode dst_lit is_simp J541) (
    .group (sig := [[i32, i32, i32, .bool, .bool, .bool]]) (fun (_J543, ()) =>
      .cons (fun (q0, (q1, (q2, (q3, (q4, (q5, ())))))) =>
        .jump J541 (.var q0, (.var q1, (.var q2, (.var q3, (.var q4, (.var q5, ()))))))) .nil)
      fun (J543, ()) =>
    .group (sig := [[]]) (fun (_J544, ()) => .cons (fun () =>
      evTag2Expr hp g ctrl64 scrPtr tmpPtr valPtr next_ep eff_a gtype raw_lhs
        mode dst_lit is_simp J543) .nil) fun (J544, ()) =>
    evCmp32 .eq (.var gtype) (.imm 1) fun v545 => .jnz (.var v545) (
      evTag1Expr hp g ctrl64 scrPtr tmpPtr valPtr next_ep arity gtype eff_a
        raw_lhs mode dst_lit is_simp J543 J544) (.jump J544 ()))

private theorem ev_normal_dispatch_wp (Γ : Env)
    (hSort : Γ.Has "kissat_sort_u32" sortU32Spec)
    (hUnit : Γ.Has "kissat_congruence_unit_fold" congUnitFoldSpec)
    (hEquiv : Γ.Has "kissat_congruence_eval_equiv" congEvalEquivSpec)
    (hHtRemove : Γ.Has "kissat_congruence_ht_remove" congHtRemoveSpec)
    {maxA : Nat} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {g_len ctrl_off o b t i q ht_off ht_sz eff_n : Nat} {scr0 scr_in : List (BitVec 32)}
    {h0 : FullHdr} {vs0 vsi : ArrVals} {hp g ht64 sz64 ctrl64 : BitVec 64} {me : Mem 64}
    {next_ep arity gtype eff_a raw_lhs mword mode dst_lit : BitVec 32} {is_simp : Bool}
    {J335 : Cont [i32, i32, i32, .bool, .bool, .bool]}
    {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost}
    (hht_o : ht64.toNat = ht_off) (hht_s : sz64.toNat = ht_sz) (hctrl : ctrl64.toNat = ctrl_off)
    (hg_lt : g.toNat < g_len) (hg_ht : g_len ≤ ht_off) (hgl_cap : g_len ≤ h0.scratch_cap.toNat)
    (hscr_i : vsi.scratch_buf = scr_in) (hpref0 : ∀ idx < g_len, scr_in[idx]? = scr0[idx]?)
    (hg0 : scr0[g.toNat]? = some raw_lhs) (hg1 : scr0[g.toNat + 1]? = some mword)
    (_hng : (mword &&& congGarbFlag) = 0#32)
    (hgt_eq : gtype = if mword >>> 28 = 3#32 then 0#32 else mword >>> 28)
    (har_n : arity.toNat = congGateArity mword)
    (heff_eq : eff_a.toNat = eff_n) (heff_ge2 : 2 ≤ eff_n)
    (heff_le : eff_n ≤ congGateArity mword) (hraw_lt : raw_lhs.toNat < 2 * h0.cur_vars.toNat)
    (hbd_g : g.toNat + 2 + congGateStride mword ≤ g_len)
    (har_str0 : congGateArity mword ≤ congGateStride mword)
    (har_cv0 : congGateArity mword ≤ h0.cur_vars.toNat) (har_max0 : congGateArity mword ≤ maxA)
    (har_mv : eff_a.toNat ≤ h0.max_vars.toNat)
    (hcol0 : (mword &&& 0x08000000#32) ≠ 0#32 →
      ((mword >>> 28).toNat = 0 ∨ (mword >>> 28).toNat = 1) ∧ congGateArity mword = 2)
    (hrhs_n : ∀ k < eff_n, ∃ r, scr0[g.toNat + 2 + k]? = some r ∧ r ≠ 0xFFFFFFFF#32 ∧
      r.toNat < 2 * h0.cur_vars.toNat)
    (hkind : ((mword >>> 28).toNat = 0 ∧ 2 ≤ congGateArity mword ∧ congGateArity mword ≤ 64 ∨
        (mword >>> 28).toNat = 3 ∧ 65 ≤ congGateArity mword) ∨
      (mword >>> 28).toNat = 1 ∧ 2 ≤ congGateArity mword ∧ congGateArity mword ≤ 4 ∨
      (mword >>> 28).toNat = 2 ∧ congGateArity mword = 3)
    (hand_g : gtype = 0#32 → AndGateDef (cnfOfClauses F_cur) raw_lhs.toNat
      (((scr0.drop (g.toNat + 2)).take eff_n).map BitVec.toNat))
    (hxor_g : gtype = 1#32 → 2 ≤ arity.toNat → arity.toNat ≤ 4 →
      XorListGateDef (cnfOfClauses F_cur) raw_lhs.toNat
        (((scr0.drop (g.toNat + 2)).take eff_n).map BitVec.toNat))
    (hite_g : gtype = 2#32 → arity = 3#32 →
      eff_n = 3 ∧ IteGateDef (cnfOfClauses F_cur) raw_lhs.toNat
        (scr0[g.toNat + 2]?.getD 0#32).toNat (scr0[g.toNat + 3]?.getD 0#32).toNat
        (scr0[g.toNat + 4]?.getD 0#32).toNat)
    (hmode_ev : is_simp = false →
      dst_lit.toNat < 2 * h0.cur_vars.toNat ∧
      LitEquiv (cnfOfClauses F_cur) mode.toNat dst_lit.toNat)
    (htmp_i : ∀ k < eff_n, (vsi.tmp_lits[k]?.getD 0#32).toNat < 2 * h0.cur_vars.toNat ∧
      vsi.tmp_lits[k]? = scr0[g.toNat + 2 + k]?)
    (hoki : EvCoreOk maxA F0 F_cur g_len g.toNat ctrl_off o b t i q ht_off ht_sz scr0 scr_in
      h0 h0 vs0 vsi)
    (hme : EvHeap h0 hp vsi R me)
    (hQ2 : ∀ h' vs' m', EvCoreOk maxA F0 F_cur g_len g.toNat ctrl_off o b t i q ht_off ht_sz
      scr0 scr_in h0 h' vs0 vs' → F0.Unsat → EvHeap h' hp vs' R m' → Q (2#64, ()) m')
    (hJ335 : ∀ args mp,
      EvJ334Pred maxA F0 F_cur g_len g.toNat ctrl_off o b t i q ht_off ht_sz scr0 scr_in
        h0 vs0 hp R args mp → J335 args mp) :
    wp Γ Q X (evNormalDispatchExpr hp g ht64 sz64 ctrl64 h0.scratch_buf h0.tmp_lits h0.values
      next_ep arity gtype eff_a raw_lhs mode dst_lit is_simp J335) me := by
  subst hht_o hht_s hctrl
  sym =>
    fsteps_nogrp
    ftactic =>
      refine ev_ht_remove_pre_wp Γ hHtRemove rfl rfl
        ((ev_tag_arity_lo gtype eff_a) ▸ har_mv) hoki hme
        fun vs1 m1 htmp1 hpre1 hok1 hm1 => ?_
      have hscr1_pre : ∀ idx < g_len, vs1.scratch_buf[idx]? = scr0[idx]? := fun idx hi => by
        rw [hpre1 idx (by omega), hscr_i, hpref0 idx hi]
      have hsl1 : vs1.scratch_buf.length = h0.scratch_cap.toNat :=
        hok1.1.arr_lens .scratch_buf (by decide)
      have hscr_ge1 : g.toNat + 2 + eff_a.toNat ≤ vs1.scratch_buf.length := by omega
      have hscr_ge0 : g.toNat + 2 + eff_a.toNat ≤ scr0.length := by
        obtain ⟨r, hr, _, _⟩ := hrhs_n (eff_n - 1) (by omega)
        have := (List.getElem?_eq_some_iff.mp hr).1; omega
      have hdrop1 : (vs1.scratch_buf.drop (g.toNat + 2)).take eff_a.toNat =
          (scr0.drop (g.toNat + 2)).take eff_a.toNat := by
        apply List.ext_getElem
        · simp only [List.length_take, List.length_drop]; omega
        · intro k hk1 _
          simp only [List.length_take, List.length_drop] at hk1
          have hk : k < eff_a.toNat := by omega
          have h := hscr1_pre (g.toNat + 2 + k) (by omega)
          rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at h
          simp only [List.getElem_take, List.getElem_drop]; exact Option.some.inj h
      refine wp_join_group
        (EvJ334Pred maxA F0 F_cur g_len g.toNat ctrl64.toNat o b t i q ht64.toNat sz64.toNat scr0
          scr_in h0 vs0 hp R)
        (fun _ ⟨p0, p1, p2, p3, p4, p5, _⟩ mj h => by
          dsimp only [Blocks.get]; exact hJ335 (p0, p1, p2, p3, p4, p5, ()) mj h) ?_
      intro J541 hJ541
      sym =>
        fsteps_nogrp
        · ftactic =>
            have hg0' : gtype = 0#32 := hc
            have hs0_1 : vs1.scratch_buf[g.toNat]? = some raw_lhs := by
              rw [hscr1_pre g.toNat hg_lt]; exact hg0
            have hs1_1 : vs1.scratch_buf[g.toNat + 1]? = some mword := by
              rw [hscr1_pre (g.toNat + 1) (by omega)]; exact hg1
            have hmw_t0 : (mword >>> 28).toNat = 0 ∧ 2 ≤ congGateArity mword ∧
                congGateArity mword ≤ 64 ∨ (mword >>> 28).toNat = 3 ∧ 65 ≤ congGateArity mword := by
              rcases hkind with h03 | ⟨h1', _⟩ | ⟨h2', _⟩
              · exact h03
              · exfalso; subst hgt_eq
                have hne : mword >>> 28 ≠ 3#32 := fun h => by rw [h] at h1'; cases h1'
                rw [ite_eq_right_of_eq_false _ _ (eq_false hne)] at hg0'
                rw [hg0'] at h1'; cases h1'
              · exfalso; subst hgt_eq
                have hne : mword >>> 28 ≠ 3#32 := fun h => by rw [h] at h2'; cases h2'
                rw [ite_eq_right_of_eq_false _ _ (eq_false hne)] at hg0'
                rw [hg0'] at h2'; cases h2'
            have hand1 : AndGateDef (cnfOfClauses F_cur) raw_lhs.toNat
                (((vs1.scratch_buf.drop (g.toNat + 2)).take eff_a.toNat).map BitVec.toNat) := by
              rw [hdrop1, heff_eq]; exact hand_g hg0'
            exact ev_tag0_wp Γ hSort hUnit hEquiv rfl rfl hg0' hs0_1 hs1_1 har_n hmw_t0 (by omega)
              (by omega) (by omega) hscr_ge1 hraw_lt hand1 hmode_ev
              (fun k hk => by
                rw [htmp1, hscr1_pre (g.toNat + 2 + k) (by omega)]; exact htmp_i k (by omega))
              hok1 hm1 hQ2
              fun har' nh' ch' h' vs' m' hok' hg' hm' =>
                hJ541 (raw_lhs, gtype, har', nh', ch', false, ()) m'
                  ⟨h', vs', fun h => ⟨hok', hg' h⟩, fun _ => evCoreOkGarb_of_evCoreOk hok',
                   fun h => absurd h (by decide), hm'⟩
        · ftactic =>
            refine wp_join_group
              (EvJ334Pred maxA F0 F_cur g_len g.toNat ctrl64.toNat o b t i q ht64.toNat sz64.toNat
                scr0 scr_in h0 vs0 hp R)
              (fun _ ⟨p0, p1, p2, p3, p4, p5, _⟩ mj h => by
                dsimp only [Blocks.get]; exact hJ541 (p0, p1, p2, p3, p4, p5, ()) mj h) ?_
            intro J543 hJ543
            refine wp_join_group (ts := []) (fun () m2 => m2 = m1)
              (fun _ ⟨⟩ m2 hm2 => by
                subst hm2; rw [Blocks.get_here]
                have htag2 : gtype = 2#32 → (mword >>> 28).toNat = 2 := fun hg2 => by
                  subst hgt_eq
                  by_cases h3 : mword >>> 28 = 3#32
                  · rw [ite_eq_left_of_eq_true _ _ (eq_true h3)] at hg2; cases hg2
                  · rw [ite_eq_right_of_eq_false _ _ (eq_false h3)] at hg2; rw [hg2]; decide
                have har3 : gtype = 2#32 → congGateArity mword = 3 := fun hg2 => by
                  have ht2 := htag2 hg2
                  rcases hkind with (⟨h0', _⟩ | ⟨h3', _⟩) | ⟨h1', _⟩ | ⟨_, ha3⟩ <;>
                    first | omega | exact ha3
                have hstr3 : gtype = 2#32 → congGateStride mword = 3 := fun hg2 => by
                  have ht2 := htag2 hg2; have ha3 := har3 hg2
                  have hnc : (mword &&& 0x08000000#32) = 0#32 := by
                    by_cases h : (mword &&& 0x08000000#32) = 0#32
                    · exact h
                    · exfalso; have := (hcol0 h).1; omega
                  unfold congGateStride; simp [hnc, ha3]
                exact ev_tag2_wp Γ hUnit hEquiv rfl rfl
                  (fun _ => by rw [hscr1_pre (g.toNat + 1) (by omega)]; exact hg1)
                  htag2 har3 hstr3
                  (fun hg2 => by rw [hg1, Option.getD_some]; exact hstr3 hg2)
                  (by omega) (by omega) hraw_lt
                  (fun hg2 _ => (hite_g hg2 (BitVec.eq_of_toNat_eq (har_n.trans (har3 hg2)))).2)
                  hmode_ev
                  (fun k hk => by
                    have h := htmp_i k (by omega); rw [htmp1]
                    exact ⟨h.1, by rw [h.2]; exact ev_litEquiv_of_eval fun _ _ => rfl⟩)
                  hok1 hm1 hQ2
                  fun l' ht' ha' nh' ch' irw h' vs' m' hok' hg' hirw hm' =>
                    hJ543 (l', ht', ha', nh', ch', irw, ()) m'
                      ⟨h', vs', fun h => ⟨hok', ev_hash_gate_ok_self (hg' h)⟩,
                       fun _ => evCoreOkGarb_of_evCoreOk hok', hirw, hm'⟩) ?_
            intro J544 hJ544
            sym =>
              fsteps_nogrp
              · ftactic =>
                  have hg1' : gtype = 1#32 := hc
                  have htag1 : (mword >>> 28).toNat = 1 := by
                    subst hgt_eq
                    by_cases h3 : mword >>> 28 = 3#32
                    · rw [ite_eq_left_of_eq_true _ _ (eq_true h3)] at hg1'; cases hg1'
                    · rw [ite_eq_right_of_eq_false _ _ (eq_false h3)] at hg1'; rw [hg1']; decide
                  have har14 : 2 ≤ congGateArity mword ∧ congGateArity mword ≤ 4 := by
                    rcases hkind with (⟨h0', _⟩ | ⟨h3', _⟩) | ⟨_, h2, h4⟩ | ⟨h2', _⟩ <;>
                      first | omega | exact ⟨h2, h4⟩
                  have hs0_1 : vs1.scratch_buf[g.toNat]? = some raw_lhs := by
                    rw [hscr1_pre g.toNat hg_lt]; exact hg0
                  have hs1_1 : vs1.scratch_buf[g.toNat + 1]? = some mword := by
                    rw [hscr1_pre (g.toNat + 1) (by omega)]; exact hg1
                  have hns0 : vs1.scratch_buf[g.toNat + 2]? ≠ some 0xFFFFFFFF#32 := by
                    rw [hscr1_pre (g.toNat + 2) (by omega)]
                    obtain ⟨r, hr, hne, _⟩ := hrhs_n 0 (by omega)
                    rw [hr]; exact fun h => hne (Option.some.inj h)
                  have hns1 : vs1.scratch_buf[g.toNat + 3]? ≠ some 0xFFFFFFFF#32 := by
                    rw [hscr1_pre (g.toNat + 3) (by omega)]
                    obtain ⟨r, hr, hne, _⟩ := hrhs_n 1 (by omega)
                    rw [hr]; exact fun h => hne (Option.some.inj h)
                  have hxor1 : XorListGateDef (cnfOfClauses F_cur) raw_lhs.toNat
                      (((vs1.scratch_buf.drop (g.toNat + 2)).take eff_a.toNat).map BitVec.toNat) :=
                    by rw [hdrop1, heff_eq]; exact hxor_g hg1' (by omega) (by omega)
                  exact ev_tag1_wp Γ hSort hUnit hEquiv rfl rfl hg1' hs0_1 hs1_1 har_n htag1
                    har14.1 har14.2 hns0 hns1 (by omega) (by omega) (by omega) hscr_ge1 hraw_lt
                    hxor1 hmode_ev
                    (fun k hk => by
                      rw [htmp1, hscr1_pre (g.toNat + 2 + k) (by omega)]
                      exact htmp_i k (by omega))
                    hok1 hm1 hQ2
                    (fun l' ha' nh' ch' h' vs' m' ht hf hm' =>
                      hJ543 (l', gtype, ha', nh', ch', false, ()) m'
                        ⟨h', vs', ht, hf, fun h => absurd h (by decide), hm'⟩)
                    (hJ544 () m1 rfl)
              · ftactic => rfl

private theorem ev_copy_tmp_loop_wp (Γ : Env)
    {g_len eff_n : Nat} {scr0 : List (BitVec 32)}
    {h0 : FullHdr} {vs0 : ArrVals} {hp g : BitVec 64} {m : Mem 64} {arity : BitVec 32}
    {J233 : Cont [i32]} {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost}
    (hsc : h0.scratch_cap.toNat < 2 * 2 ^ 28) (_hmx : h0.max_vars.toNat < 2 * 2 ^ 28)
    (hscrl0 : vs0.scratch_buf.length = h0.scratch_cap.toNat)
    (htl0 : vs0.tmp_lits.length = h0.max_vars.toNat)
    (hgl_cap : g_len ≤ h0.scratch_cap.toNat)
    (hbd_ar : g.toNat + 2 + arity.toNat ≤ g_len)
    (har_mv : arity.toNat ≤ h0.max_vars.toNat) (heff_le : eff_n ≤ arity.toNat)
    (hpref0 : ∀ idx < g_len, vs0.scratch_buf[idx]? = scr0[idx]?)
    (hsent_n : eff_n < arity.toNat → scr0[g.toNat + 2 + eff_n]? = some 0xFFFFFFFF#32)
    (hrhs_n : ∀ k < eff_n, ∃ r, scr0[g.toNat + 2 + k]? = some r ∧ r ≠ 0xFFFFFFFF#32 ∧
      r.toNat < 2 * h0.cur_vars.toNat)
    (hm : EvHeap h0 hp vs0 R m)
    (hJ233 : ∀ eff_a me, (eff_a.toNat = eff_n ∧ ∃ tmp : List (BitVec 32),
      tmp.length = h0.max_vars.toNat ∧
      (∀ k < eff_n, (tmp[k]?.getD 0#32).toNat < 2 * h0.cur_vars.toNat ∧
        tmp[k]? = scr0[g.toNat + 2 + k]?) ∧
      EvHeap h0 hp (vs0.set .tmp_lits tmp) R me) → J233 (eff_a, ()) me) :
    wp Γ Q X (
      .group (sig := [[i32]]) (fun (J234, ()) => .cons (fun (p234, ()) =>
        evCmp32 .ult (.var p234) (.var arity) fun v334 => .jnz (.var v334) (
          evL2 (.add i64) (.var g) (.imm 2) fun v335 =>
          .let_ ⟨.zext 32 64, (.var p234, ())⟩ fun (v336, ()) =>
          evL2 (.add i64) (.var v335) (.var v336) fun v337 =>
          evL2 (.mul i64) (.var v337) (.imm 4) fun v338 =>
          evL2 (.add i64) (.var h0.scratch_buf) (.var v338) fun v339 =>
          .load i32 (.var v339) fun ld340 =>
          evCmp32 .eq (.var ld340) (.imm 0xFFFFFFFF) fun v341 => .jnz (.var v341) (
            .jump J233 (.var p234, ()) ) (
            .let_ ⟨.zext 32 64, (.var p234, ())⟩ fun (v342, ()) =>
            evL2 (.mul i64) (.var v342) (.imm 4) fun v343 =>
            evL2 (.add i64) (.var h0.tmp_lits) (.var v343) fun v344 =>
            .store (t := i32) (.var ld340) (.var v344) (
            evL2 (.add i32) (.var p234) (.imm 1) fun v345 =>
            .jump J234 (.var v345, ()) ) ) ) (
          .jump J233 (.var p234, ()) ) ) .nil) fun (J234, ()) =>
        .jump J234 (.imm 0, ())) m := by
  refine wp_loop_inv (ts := [i32])
    (fun (j, ()) mj => j.toNat ≤ eff_n ∧ ∃ tmp : List (BitVec 32),
      tmp.length = h0.max_vars.toNat ∧
      (∀ k < j.toNat, (tmp[k]?.getD 0#32).toNat < 2 * h0.cur_vars.toNat ∧
        tmp[k]? = scr0[g.toNat + 2 + k]?) ∧
      EvHeap h0 hp (vs0.set .tmp_lits tmp) R mj)
    (fun (j, ()) _ => eff_n - j.toNat)
    (fun _ _ => by
      sym =>
        fsteps_nogrp
        ftactic =>
          refine ⟨by simp, vs0.tmp_lits, htl0, fun _ h => by simp at h, ?_⟩
          rwa [show vs0.set .tmp_lits vs0.tmp_lits = vs0 from
            ArrVals.ext fun a => by cases a <;> rfl])
    (fun _ ⟨j, ⟨⟩⟩ mj ⟨hj_le, tmp, htl, htmp_j, hmj⟩ ihj => by
      rw [Blocks.get_here]
      sym =>
        fsteps_nogrp
        · ftactic =>
            have hj_ar : j.toNat < arity.toNat := by simpa using hc
            have hscr_self : (vs0.set .tmp_lits tmp).scratch_buf = vs0.scratch_buf :=
              ArrVals.get_set_ne (a := .tmp_lits) (b := .scratch_buf) vs0 (by decide) tmp
            have htmp_self : (vs0.set .tmp_lits tmp).tmp_lits = tmp :=
              ArrVals.get_set_self vs0 .tmp_lits tmp
            have hm_st := ev_carve_scr_tl hmj
            rw [hscr_self, htmp_self] at hm_st
            have hsc_lt : g.toNat + j.toNat + 2 < vs0.scratch_buf.length := by omega
            have hsc_val : vs0.scratch_buf[g.toNat + j.toNat + 2]'hsc_lt =
                scr0[g.toNat + 2 + j.toNat]?.getD 0#32 := by
              have h1 := hpref0 (g.toNat + 2 + j.toNat) (by omega)
              rw [show g.toNat + 2 + j.toNat = g.toNat + j.toNat + 2 by omega] at h1
              rw [List.getElem?_eq_getElem hsc_lt] at h1
              rw [show g.toNat + 2 + j.toNat = g.toNat + j.toNat + 2 by omega, ← h1,
                Option.getD_some]
            sym =>
              fsteps_nogrp
              · ftactic =>
                  have hj_eq : j.toNat = eff_n := by
                    by_cases hlt : j.toNat < eff_n
                    · exfalso; obtain ⟨r, hr, hne, _⟩ := hrhs_n j.toNat hlt
                      rw [hsc_val, hr, Option.getD_some] at hc; exact hne hc
                    · omega
                  exact ⟨hj_eq, tmp, htl, hj_eq ▸ htmp_j, hmj⟩
              · ftactic =>
                  have hj_lt : j.toNat < eff_n := by
                    by_cases hlt : j.toNat < eff_n
                    · exact hlt
                    · exfalso; have heq : j.toNat = eff_n := by omega
                      have hs := hsent_n (by omega)
                      rw [hsc_val, heq, hs, Option.getD_some] at hc; exact hc rfl
                  have hj1 : (j + 1#32).toNat = j.toNat + 1 := by bv_omega
                  rw [show (j + 1 : BitVec 32).toNat = j.toNat + 1 from hj1]; omega
              · ftactic =>
                  have hj_lt : j.toNat < eff_n := by
                    by_cases hlt : j.toNat < eff_n
                    · exact hlt
                    · exfalso; have heq : j.toNat = eff_n := by omega
                      have hs := hsent_n (by omega)
                      rw [hsc_val, heq, hs, Option.getD_some] at hc; exact hc rfl
                  have hj1 : (j + 1#32).toNat = j.toNat + 1 := by bv_omega
                  rename_i m_new _pk hpk_eq _ hm_new
                  rw [hpk_eq] at hm_new
                  obtain ⟨r, hr, _, hr_lt⟩ := hrhs_n j.toNat hj_lt
                  have hval_r : vs0.scratch_buf[g.toNat + j.toNat + 2]'hsc_lt = r := by
                    rw [hsc_val, hr, Option.getD_some]
                  let tmp' := tmp.set j.toNat r
                  have hm_p' : EvHeap h0 hp (vs0.set .tmp_lits tmp') R m_new :=
                    ev_pack_set_tmp (by rw [hval_r] at hm_new; framecalc using hm_new)
                  refine ⟨by rw [show (j + 1 : BitVec 32).toNat = j.toNat + 1 from hj1]; omega,
                    tmp', by simp [tmp', htl], fun k hk => ?_, hm_p'⟩
                  rw [show (j + 1 : BitVec 32).toNat = j.toNat + 1 from hj1] at hk
                  by_cases hkj : k = j.toNat
                  · subst hkj
                    rw [List.getElem?_set_self (by omega), Option.getD_some, hr]
                    exact ⟨hr_lt, rfl⟩
                  · rw [List.getElem?_set_ne (by omega)]; exact htmp_j k (by omega)
        · ftactic =>
            have hj_ge : arity.toNat ≤ j.toNat := by simpa using hc
            have hj_eq : j.toNat = eff_n := by omega
            exact ⟨hj_eq, tmp, htl, hj_eq ▸ htmp_j, hmj⟩)

private theorem ev_raw_ext_wp (Γ : Env)
    (hSort : Γ.Has "kissat_sort_u32" sortU32Spec)
    (hEquiv : Γ.Has "kissat_congruence_eval_equiv" congEvalEquivSpec)
    {maxA : Nat} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {g_len ctrl_off o b t i q ht_off ht_sz eff_n : Nat} {scr0 scr_in : List (BitVec 32)}
    {h0 : FullHdr} {vs0 vsi : ArrVals} {hp g ctrl64 : BitVec 64} {me : Mem 64}
    {next_ep arity gtype eff_a raw_lhs mword : BitVec 32}
    {J335 : Cont [i32, i32, i32, .bool, .bool, .bool]}
    {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost}
    (hctrl : ctrl64.toNat = ctrl_off)
    (hg0 : scr0[g.toNat]? = some raw_lhs) (hg1 : scr0[g.toNat + 1]? = some mword)
    (hng : (mword &&& congGarbFlag) = 0#32)
    (hgt_eq : gtype = if mword >>> 28 = 3#32 then 0#32 else mword >>> 28)
    (har_n : arity.toNat = congGateArity mword)
    (heff_eq : eff_a.toNat = eff_n) (heff_ge2 : 2 ≤ eff_n)
    (heff_le : eff_n ≤ congGateArity mword)
    (hscr_i : vsi.scratch_buf = scr_in) (hpref0 : ∀ idx < g_len, scr_in[idx]? = scr0[idx]?)
    (hgat0 : CongGateAt maxA F_cur h0.cur_vars.toNat scr0 g_len g.toNat)
    (hsent_n : eff_n < congGateArity mword → scr0[g.toNat + 2 + eff_n]? = some 0xFFFFFFFF#32)
    (hkind : ((mword >>> 28).toNat = 0 ∧ 2 ≤ congGateArity mword ∧ congGateArity mword ≤ 64 ∨
        (mword >>> 28).toNat = 3 ∧ 65 ≤ congGateArity mword) ∨
      (mword >>> 28).toNat = 1 ∧ 2 ≤ congGateArity mword ∧ congGateArity mword ≤ 4 ∨
      (mword >>> 28).toNat = 2 ∧ congGateArity mword = 3)
    (hand_g : gtype = 0#32 → AndGateDef (cnfOfClauses F_cur) raw_lhs.toNat
      (((scr0.drop (g.toNat + 2)).take eff_n).map BitVec.toNat))
    (hite_g : gtype = 2#32 → arity = 3#32 →
      eff_n = 3 ∧ IteGateDef (cnfOfClauses F_cur) raw_lhs.toNat
        (scr0[g.toNat + 2]?.getD 0#32).toNat (scr0[g.toNat + 3]?.getD 0#32).toNat
        (scr0[g.toNat + 4]?.getD 0#32).toNat)
    (htmp_i : ∀ k < eff_n, (vsi.tmp_lits[k]?.getD 0#32).toNat < 2 * h0.cur_vars.toNat ∧
      vsi.tmp_lits[k]? = scr0[g.toNat + 2 + k]?)
    (hgate_cur : EvHashGateOk maxA F_cur h0.cur_vars.toNat gtype gtype eff_a raw_lhs vsi.tmp_lits)
    (hoki : EvCoreOk maxA F0 F_cur g_len g.toNat ctrl_off o b t i q ht_off ht_sz scr0 scr_in
      h0 h0 vs0 vsi)
    (hme : EvHeap h0 hp vsi R me)
    (hQ2 : ∀ h' vs' m', EvCoreOk maxA F0 F_cur g_len g.toNat ctrl_off o b t i q ht_off ht_sz
      scr0 scr_in h0 h' vs0 vs' → F0.Unsat → EvHeap h' hp vs' R m' → Q (2#64, ()) m')
    (hJ335 : ∀ args mp,
      EvJ334Pred maxA F0 F_cur g_len g.toNat ctrl_off o b t i q ht_off ht_sz scr0 scr_in
        h0 vs0 hp R args mp → J335 args mp) :
    wp Γ Q X (
      .group (sig := [[i32, .bool, .bool]]) (fun (_J336, ()) =>
        .cons (fun (p0, (p1, (p2, ()))) =>
          .jump J335 (.var p0, (.var gtype, (.var eff_a, (.var p1, (.var p2,
            (.imm false, ()))))))) .nil) fun (J336, ()) =>
      evCmp32 .eq (.var gtype) (.imm 0) fun v337 => .jnz (.var v337) (
        evRawExtTag0Expr g h0.scratch_buf h0.tmp_lits raw_lhs eff_a J336) (
        .group (sig := [[i32, .bool, .bool]]) (fun (_J338, ()) =>
          .cons (fun (q0, (q1, (q2, ()))) =>
            .jump J336 (.var q0, (.var q1, (.var q2, ())))) .nil) fun (J338, ()) =>
        evCmp32 .eq (.var gtype) (.imm 2) fun v339 => .jnz (.var v339) (
          evCmp32 .eq (.var eff_a) (.imm 3) fun v340 => .jnz (.var v340) (
            evRawExtTag2Expr hp g ctrl64 h0.scratch_buf h0.tmp_lits next_ep raw_lhs J338) (
            .jump J338 (.var raw_lhs, (.imm true, (.imm false, ()))))) (
          .jump J338 (.var raw_lhs, (.imm true, (.imm false, ())))))) me := by
  subst hctrl
  let P_re : Tup Val [i32, .bool, .bool] → Mem 64 → Prop := fun (lhs', nh', _, ()) mp =>
    ∃ hp' vsp,
      (nh' = true →
        EvCoreOk maxA F0 F_cur g_len g.toNat ctrl64.toNat o b t i q ht_off ht_sz scr0 scr_in
          h0 hp' vs0 vsp ∧
        EvHashGateOk maxA F_cur h0.cur_vars.toNat gtype gtype eff_a lhs' vsp.tmp_lits) ∧
      (nh' = false →
        EvCoreOkGarb maxA F0 F_cur g_len g.toNat ctrl64.toNat o b t i q ht_off ht_sz scr0 scr_in
          h0 hp' vs0 vsp) ∧
      EvHeap hp' hp vsp R mp
  refine wp_join_group P_re
    (fun _ ⟨lhs', nh', ch', _⟩ mp ⟨hp', vsp, ht, hf, hmp⟩ => by
      rw [Blocks.get_here]
      exact hJ335 (lhs', gtype, eff_a, nh', ch', false, ()) mp
        ⟨hp', vsp, ht, hf, fun h => absurd h (by decide), hmp⟩) ?_
  intro J336 hJ336
  sym =>
    fsteps_nogrp
    · ftactic =>
        exact ev_raw_ext_tag0_wp Γ hSort hg0 hg1 hng hc hgt_eq (by omega) (by omega) hscr_i hpref0
          hgat0 (by rw [heff_eq]; exact hsent_n) (by rw [heff_eq]; exact hand_g hc)
          (by rw [heff_eq]; exact htmp_i) hoki hme
          fun l' nh' ch' h' vs' m' ht hf hm' => hJ336 (l', nh', ch', ()) m' ⟨h', vs', ht, hf, hm'⟩
    · ftactic =>
        refine wp_join_group P_re
          (fun _ ⟨l', nh', ch', _⟩ mp h => by
            rw [Blocks.get_here]; exact hJ336 (l', nh', ch', ()) mp h) ?_
        intro J338 hJ338
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hg2 : gtype = 2#32 := by assumption
              have he3 : eff_a = 3#32 := hc
              have har3 : arity = 3#32 := by
                rcases hkind with (⟨h0', _⟩ | ⟨h3', _⟩) | ⟨h1', _⟩ | ⟨_, ha3⟩
                · exfalso; subst hgt_eq
                  have hne : mword >>> 28 ≠ 3#32 := fun h' => by rw [h'] at h0'; cases h0'
                  rw [ite_eq_right_of_eq_false _ _ (eq_false hne)] at hg2
                  rw [hg2] at h0'; cases h0'
                · exfalso; subst hgt_eq
                  have h3'' : mword >>> 28 = 3#32 := BitVec.eq_of_toNat_eq h3'
                  rw [ite_eq_left_of_eq_true _ _ (eq_true h3'')] at hg2; cases hg2
                · exfalso; subst hgt_eq
                  have hne : mword >>> 28 ≠ 3#32 := fun h' => by rw [h'] at h1'; cases h1'
                  rw [ite_eq_right_of_eq_false _ _ (eq_false hne)] at hg2
                  rw [hg2] at h1'; cases h1'
                · exact BitVec.eq_of_toNat_eq (har_n.trans ha3)
              exact ev_raw_ext_tag2_wp Γ hEquiv rfl hg0 hg1 hng hg2 hgt_eq he3 hscr_i hpref0 hgat0
                (by rw [heff_eq]; exact htmp_i) (hite_g hg2 har3).2 hoki hme hQ2
                fun l' nh' ch' h' vs' m' ht hf hm' =>
                  hJ338 (l', nh', ch', ()) m' ⟨h', vs', ht, hf, hm'⟩
          · ftactic =>
              exact ⟨h0, vsi, fun _ => ⟨hoki, hgate_cur⟩, fun h => absurd h (by decide), hme⟩
          · ftactic =>
              exact ⟨h0, vsi, fun _ => ⟨hoki, hgate_cur⟩, fun h => absurd h (by decide), hme⟩

private theorem ev_normal_mode_wp (Γ : Env)
    (hSort : Γ.Has "kissat_sort_u32" sortU32Spec)
    (hUnit : Γ.Has "kissat_congruence_unit_fold" congUnitFoldSpec)
    (hEquiv : Γ.Has "kissat_congruence_eval_equiv" congEvalEquivSpec)
    (hHtRemove : Γ.Has "kissat_congruence_ht_remove" congHtRemoveSpec)
    {maxA : Nat} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {g_len ctrl_off o b t i q ht_off ht_sz eff_n : Nat} {scr0 scr_in : List (BitVec 32)}
    {h0 : FullHdr} {vs0 vsi : ArrVals} {hp g ht64 sz64 ctrl64 : BitVec 64} {me : Mem 64}
    {next_ep arity gtype eff_a raw_lhs mword mode dst_lit : BitVec 32} {is_simp : Bool}
    {J335 : Cont [i32, i32, i32, .bool, .bool, .bool]}
    {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost}
    (hht_o : ht64.toNat = ht_off) (hht_s : sz64.toNat = ht_sz) (hctrl : ctrl64.toNat = ctrl_off)
    (hmx : h0.max_vars.toNat < 2 * 2 ^ 28) (hcv_le0 : h0.cur_vars.toNat ≤ h0.max_vars.toNat)
    (htl : vsi.tmp_lits.length = h0.max_vars.toNat)
    (hvl0 : vsi.values.length = 2 * h0.max_vars.toNat)
    (hg_lt : g.toNat < g_len) (hg_ht : g_len ≤ ht_off) (hgl_cap : g_len ≤ h0.scratch_cap.toNat)
    (hscr_i : vsi.scratch_buf = scr_in) (hpref0 : ∀ idx < g_len, scr_in[idx]? = scr0[idx]?)
    (hg0 : scr0[g.toNat]? = some raw_lhs) (hg1 : scr0[g.toNat + 1]? = some mword)
    (hng : (mword &&& congGarbFlag) = 0#32)
    (hgt_eq : gtype = if mword >>> 28 = 3#32 then 0#32 else mword >>> 28)
    (har_n : arity.toNat = congGateArity mword)
    (heff_eq : eff_a.toNat = eff_n) (heff_ge2 : 2 ≤ eff_n)
    (heff_le : eff_n ≤ congGateArity mword) (hraw_lt : raw_lhs.toNat < 2 * h0.cur_vars.toNat)
    (hbd_g : g.toNat + 2 + congGateStride mword ≤ g_len)
    (har_str0 : congGateArity mword ≤ congGateStride mword)
    (har_cv0 : congGateArity mword ≤ h0.cur_vars.toNat) (har_max0 : congGateArity mword ≤ maxA)
    (hcol0 : (mword &&& 0x08000000#32) ≠ 0#32 →
      ((mword >>> 28).toNat = 0 ∨ (mword >>> 28).toNat = 1) ∧ congGateArity mword = 2)
    (hrhs_n : ∀ k < eff_n, ∃ r, scr0[g.toNat + 2 + k]? = some r ∧ r ≠ 0xFFFFFFFF#32 ∧
      r.toNat < 2 * h0.cur_vars.toNat)
    (hkind : ((mword >>> 28).toNat = 0 ∧ 2 ≤ congGateArity mword ∧ congGateArity mword ≤ 64 ∨
        (mword >>> 28).toNat = 3 ∧ 65 ≤ congGateArity mword) ∨
      (mword >>> 28).toNat = 1 ∧ 2 ≤ congGateArity mword ∧ congGateArity mword ≤ 4 ∨
      (mword >>> 28).toNat = 2 ∧ congGateArity mword = 3)
    (hand_g : gtype = 0#32 → AndGateDef (cnfOfClauses F_cur) raw_lhs.toNat
      (((scr0.drop (g.toNat + 2)).take eff_n).map BitVec.toNat))
    (hxor_g : gtype = 1#32 → 2 ≤ arity.toNat → arity.toNat ≤ 4 →
      XorListGateDef (cnfOfClauses F_cur) raw_lhs.toNat
        (((scr0.drop (g.toNat + 2)).take eff_n).map BitVec.toNat))
    (hite_g : gtype = 2#32 → arity = 3#32 →
      eff_n = 3 ∧ IteGateDef (cnfOfClauses F_cur) raw_lhs.toNat
        (scr0[g.toNat + 2]?.getD 0#32).toNat (scr0[g.toNat + 3]?.getD 0#32).toNat
        (scr0[g.toNat + 4]?.getD 0#32).toNat)
    (hmode_ev : is_simp = false →
      dst_lit.toNat < 2 * h0.cur_vars.toNat ∧
      LitEquiv (cnfOfClauses F_cur) mode.toNat dst_lit.toNat)
    (htmp_i : ∀ k < eff_n, (vsi.tmp_lits[k]?.getD 0#32).toNat < 2 * h0.cur_vars.toNat ∧
      vsi.tmp_lits[k]? = scr0[g.toNat + 2 + k]?)
    (hoki : EvCoreOk maxA F0 F_cur g_len g.toNat ctrl_off o b t i q ht_off ht_sz scr0 scr_in
      h0 h0 vs0 vsi)
    (hme : EvHeap h0 hp vsi R me)
    (hQ_all : ∀ r h' vs' m',
      EvCoreOk maxA F0 F_cur g_len g.toNat ctrl_off o b t i q ht_off ht_sz scr0 scr_in
        h0 h' vs0 vs' →
      ((r &&& 2#64) = 0#64 → True) → ((r &&& 2#64) ≠ 0#64 → F0.Unsat) →
      EvHeap h' hp vs' R m' → Q (r, ()) m')
    (hJ335 : ∀ args mp,
      EvJ334Pred maxA F0 F_cur g_len g.toNat ctrl_off o b t i q ht_off ht_sz scr0 scr_in
        h0 vs0 hp R args mp → J335 args mp) :
    wp Γ Q X (
      .group (sig := [[]]) (fun (_J336, ()) => .cons (fun () =>
        .group (sig := [[]]) (fun (_J436, ()) => .cons (fun () =>
          evNormalDispatchExpr hp g ht64 sz64 ctrl64 h0.scratch_buf h0.tmp_lits h0.values
            next_ep arity gtype eff_a raw_lhs mode dst_lit is_simp J335) .nil) fun (J436, ()) =>
        .jnz (.var is_simp) (evScanLoopExpr h0.tmp_lits h0.values eff_a J436) (
          .group (sig := [[]]) (fun (_J437, ()) => .cons (fun () =>
            evScanModeExpr h0.tmp_lits eff_a mode J436) .nil) fun (J437, ()) =>
          evCmp32 .eq (.var gtype) (.imm 1) fun v438 => .jnz (.var v438) (
            .group (sig := [[]]) (fun (_J439, ()) => .cons (fun () =>
              evHtRemoveGarbExpr hp g ht64 sz64 h0.scratch_buf mword gtype eff_a) .nil)
              fun (J439, ()) =>
            evCmp32 .eq (.var dst_lit) (.var raw_lhs) fun v440 => .jnz (.var v440) (.jump J439 ()) (
              evL2 (.xor i32) (.var raw_lhs) (.imm 1) fun v441 =>
              evCmp32 .eq (.var dst_lit) (.var v441) fun v442 =>
              .jnz (.var v442) (.jump J439 ()) (.jump J437 ()) ) ) (.jump J437 ()) )) .nil)
        fun (J336, ()) =>
      evCmp32 .eq (.var gtype) (.imm 0) fun v337 => .jnz (.var v337) (
        evLd8 h0.values raw_lhs fun ld340 =>
        evSgn0 .sgt ld340 fun v344 => .jnz (.var v344) (
          evHtRemoveGarbExpr hp g ht64 sz64 h0.scratch_buf mword gtype eff_a) (.jump J336 ()) )
        (.jump J336 ())) me := by
  subst hht_o hht_s hctrl
  have hmw_i : vsi.scratch_buf[g.toNat + 1]? = some mword := by
    rw [hscr_i, hpref0 (g.toNat + 1) (by omega)]; exact hg1
  have hQ2 : ∀ h' vs' m', EvCoreOk maxA F0 F_cur g_len g.toNat ctrl64.toNat o b t i q ht64.toNat
      sz64.toNat scr0 scr_in h0 h' vs0 vs' → F0.Unsat → EvHeap h' hp vs' R m' → Q (2#64, ()) m' :=
    fun h' vs' m' hok huns hm' =>
      hQ_all 2#64 h' vs' m' hok (fun _ => trivial) (fun _ => huns) hm'
  have hQ4 : Q (4#64, ()) me :=
    hQ_all 4#64 h0 vsi me hoki (fun _ => trivial)
      (fun h => absurd (by decide : (4#64 &&& 2#64) = 0#64) h) hme
  refine wp_join_group (ts := []) (fun () m3 => m3 = me)
    (fun _ ⟨⟩ m3 hm3 => by
      subst m3; rw [Blocks.get_here]
      refine wp_join_group (ts := []) (fun () m4 => m4 = me)
        (fun _ ⟨⟩ m4 hm4 => by
          subst m4; rw [Blocks.get_here]
          exact ev_normal_dispatch_wp Γ hSort hUnit hEquiv hHtRemove rfl rfl rfl hg_lt hg_ht
            hgl_cap hscr_i hpref0 hg0 hg1 hng hgt_eq har_n heff_eq heff_ge2 heff_le hraw_lt
            hbd_g har_str0 har_cv0 har_max0
            (Nat.le_trans (heff_eq ▸ heff_le) (Nat.le_trans har_cv0 hcv_le0))
            hcol0 hrhs_n hkind hand_g hxor_g hite_g hmode_ev htmp_i hoki hme hQ2 hJ335) ?_
      intro J436 hJ436
      sym =>
        fsteps_nogrp
        · ftactic =>
            exact ev_scan_loop_wp Γ hmx (by omega) htl hvl0 hcv_le0
              (fun k hk => (htmp_i k (by omega)).1) hme (hJ436 () me rfl) hQ4
        · ftactic =>
            refine wp_join_group (ts := []) (fun () m5 => m5 = me)
              (fun _ ⟨⟩ m5 hm5 => by
                subst m5; rw [Blocks.get_here]
                exact ev_scan_mode_wp Γ hmx (by omega) htl hme (hJ436 () me rfl) hQ4) ?_
            intro J437 hJ437
            sym =>
              fsteps_nogrp
              · ftactic =>
                  refine wp_join_group (ts := []) (fun () m6 => m6 = me)
                    (fun _ ⟨⟩ m6 hm6 => by
                      subst m6; rw [Blocks.get_here]
                      exact ev_ht_remove_garb_ret0 Γ hHtRemove rfl rfl hg_ht (by omega) hmw_i
                        hoki hme hQ_all) ?_
                  intro J439 hJ439
                  sym =>
                    fsteps_nogrp
                    · ftactic => rfl
                    · ftactic => rfl
                    · ftactic => rfl
              · ftactic => rfl) ?_
  intro J336 hJ336
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hl_v : (raw_lhs.setWidth 64).toNat < vsi.values.length := by bv_omega
        have hm_vl := ev_carve_single_heap (a := .values) (by decide) hme
        change (Eq (h0.At hp) ⋆ array (t := i8) h0.values vsi.values ⋆
          (ArrSet h0 (congEvalGateArrs.filter (· ≠ .values)) vsi ⋆ R)) me at hm_vl
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hm_p := ev_pack_single_heap (a := .values) (by decide)
                (by simpa only [arrset_simp] using hm_vl)
              exact ev_ht_remove_garb_call_wp Γ hHtRemove rfl rfl hg_ht
                ((ev_tag_arity_lo gtype eff_a) ▸
                  Nat.le_trans (heff_eq ▸ heff_le) (Nat.le_trans har_cv0 hcv_le0))
                hmw_i hoki hm_p hQ_all
          · ftactic => rfl
    · ftactic => rfl

/-! ## 5. Canonical Top-Level WP Theorem (`kissat_congruence_eval_gate_wp`) -/

/-- Canonical V2 WP proof for `kissat_congruence_eval_gate` (`congEvalGateSpec`). -/
public theorem kissat_congruence_eval_gate_wp (Γ : Env)
    (hSort : Γ.Has "kissat_sort_u32" sortU32Spec)
    (hUnit : Γ.Has "kissat_congruence_unit_fold" congUnitFoldSpec)
    (hEquiv : Γ.Has "kissat_congruence_eval_equiv" congEvalEquivSpec)
    (hHtRemove : Γ.Has "kissat_congruence_ht_remove" congHtRemoveSpec)
    (hAndMatch : Γ.Has "kissat_congruence_match_and" congMatchAndSpec)
    (hXorMatch : Γ.Has "kissat_congruence_match_xor" congMatchXorSpec)
    (hAddBin : Γ.Has "kissat_new_binary_clause" addBinTopSpec)
    (hDenseProp : Γ.Has "kissat_dense_propagate" densePropagateSpec) :
    ∀ args m Q X, congEvalGateSpec args m Q X →
      Func.wp Γ kissat_congruence_eval_gate_body args m Q X := by
  rintro ⟨hp, g, ht_off, ht_sz, next_ep, ctrl_off, ⟨⟩⟩ m Q X
    ⟨maxA, F0, F_cur, h0, vs0, scr0, g_len, o, b, t, i_off, q_off, R,
     hmaxA, hlen0, hd0, hclr0, hrepr0, hht_pos, hht_bd, hg_lt, hg_ht, hht_le,
     hpref0, hgat0, hseq0, hin0, hht0, hlay0, hmode_spec, hm, hQ⟩
  have hsc := hd0.caps.scratch_cap_lt
  have hmx := hd0.bounds.max_vars_lt; unfold dimacsBound at hsc hmx
  have hscrl0 : vs0.scratch_buf.length = h0.scratch_cap.toNat := hlen0 .scratch_buf (by decide)
  have htl0 : vs0.tmp_lits.length = h0.max_vars.toNat := hlen0 .tmp_lits (by decide)
  have hvl0 : vs0.values.length = 2 * h0.max_vars.toNat := hlen0 .values (by decide)
  have hcv_le0 : h0.cur_vars.toNat ≤ h0.max_vars.toNat := hd0.bounds.cur_vars_le
  have hctrl12 : ctrl_off.toNat + 12 ≤ h0.scratch_cap.toNat := hlay0.2.2.1
  have hgl_ctrl : g_len ≤ ctrl_off.toNat := hlay0.2.2.2.1
  have ⟨raw_lhs, mword, eff0, hg0, hg1, hraw_lt, hbd_g, har_str0, har_cv0, har_max0,
    heff0_le, hcol0, hsent0, hrhs0, hsem0⟩ := hgat0
  have hgn_bd2 : g.toNat + 2 ≤ g_len := by omega
  have hg0_arr : g.toNat < vs0.scratch_buf.length := by omega
  have hg1_arr : (g + 1#64).toNat < vs0.scratch_buf.length := by bv_omega
  have hst_g0 : vs0.scratch_buf[g.toNat]'hg0_arr = raw_lhs := by
    have h := (hpref0 g.toNat hg_lt).trans hg0
    rw [List.getElem?_eq_getElem hg0_arr] at h; exact Option.some.inj h
  have hst_g1 : vs0.scratch_buf[g.toNat + 1]'(by omega) = mword := by
    have h := (hpref0 (g.toNat + 1) (by omega)).trans hg1
    rw [List.getElem?_eq_getElem (by omega)] at h; exact Option.some.inj h
  have hst0 : CongCoreState F0 F_cur congEvalGateArrs h0 h0 vs0 vs0 :=
    ⟨hlen0, hd0, UnitHdrFrame.refl h0, rfl, hrepr0, rfl⟩
  have hok_init : EvCoreOk maxA F0 F_cur g_len g.toNat ctrl_off.toNat o b t i_off q_off
      ht_off.toNat ht_sz.toNat scr0 vs0.scratch_buf h0 h0 vs0 vs0 :=
    ⟨hst0, hclr0, (fun idx hi _ => hpref0 idx hi),
      congGateSeqOk_frame_slice (fun idx _ hi => hpref0 idx hi) hseq0,
      congGateInSeq_frame hpref0 hin0,
      (by rw [hpref0 (g.toNat + 1) (by omega)]),
      evCongHtInv_frame_g hht0 hpref0 (fun _ _ => rfl), hlay0,
      rfl, rfl, rfl, rfl, (fun _ _ _ _ _ _ _ => rfl),
      (by rw [hpref0 (g.toNat + 1) (by omega)]; exact Nat.le_refl _)⟩
  have hQ_all : ∀ r h' vs' m',
      EvCoreOk maxA F0 F_cur g_len g.toNat ctrl_off.toNat o b t i_off q_off
        ht_off.toNat ht_sz.toNat scr0 vs0.scratch_buf h0 h' vs0 vs' →
      ((r &&& 2#64) = 0#64 → True) → ((r &&& 2#64) ≠ 0#64 → F0.Unsat) →
      EvHeap h' hp vs' R m' → Q (r, ()) m' := fun r h' vs' m' hok _ huns hm' => by
    refine hQ r h' vs' m' hok.1.hdr.cfg hok.1.arr_lens hok.1.core hok.2.1 hok.1.hdr.cur_vars
      hok.1.hdr.fuel hok.1.hdr.arena_len hok.1.hdr.tmp_len hok.1.hdr.min_clr_len
      hok.1.hdr.extend_len hok.1.hdr.delayed_len hok.1.hdr.d_eq hok.1.arena_refs hok.1.repr_inv
      hok.2.2.1 hok.2.2.2.1 hok.2.2.2.2.2.1 hok.2.2.2.2.2.2.2.2.2.2.2.2.2
      hok.2.2.2.2.2.2.1 hok.2.2.2.2.2.2.2.1
      ⟨hok.2.2.2.2.2.2.2.2.1, hok.2.2.2.2.2.2.2.2.2.1, ?_,
        hok.2.2.2.2.2.2.2.2.2.2.1, hok.2.2.2.2.2.2.2.2.2.2.2.1,
        hok.2.2.2.2.2.2.2.2.2.2.2.2.1⟩ huns hok.1.glue_used23_eq hm'
    have h9 := hok.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.1
    have hlen' : vs'.scratch_buf.length = h'.scratch_cap.toNat :=
      hok.1.arr_lens .scratch_buf (by decide)
    have hsc'_n : h'.scratch_cap.toNat = h0.scratch_cap.toNat :=
      congrArg BitVec.toNat (congrArg FullHdrCfg.scratch_cap hok.1.hdr.cfg)
    rw [List.getElem?_eq_getElem (by omega), Option.getD_some] at h9
    rw [List.getElem?_eq_getElem (by omega), h9]
  have hQ2 : ∀ h' vs' m',
      EvCoreOk maxA F0 F_cur g_len g.toNat ctrl_off.toNat o b t i_off q_off
        ht_off.toNat ht_sz.toNat scr0 vs0.scratch_buf h0 h' vs0 vs' →
      F0.Unsat → EvHeap h' hp vs' R m' → Q (2#64, ()) m' := fun h' vs' m' hok huns hm' =>
    hQ_all 2#64 h' vs' m' hok (fun _ => trivial) (fun _ => huns) hm'
  have hQ0 : Q (0#64, ()) m :=
    hQ_all 0#64 h0 vs0 m hok_init (fun _ => trivial) (fun h => absurd rfl h) hm
  have hm_init := ev_carve_single_heap (a := .scratch_buf) (by decide) hm
  clear hm
  dsimp only [arrAtom] at hm_init
  unfold Func.wp kissat_congruence_eval_gate_body; dsimp only
  sym =>
    fsteps_nogrp
    · ftactic => exact hQ0
    · ftactic =>
        rw [hst_g0, hst_g1]
        have hng : (mword &&& congGarbFlag) = 0#32 := by
          simpa [hst_g1, congGarbFlag] using hc
        have hm_p0 := ev_pack_single_heap (a := .scratch_buf) (by decide)
          (by simpa only [arrset_simp] using hm_init)
        clear hm_init
        refine wp_join_group (ts := [i32])
          (fun (arity, ()) ma => ma = m ∧
            arity = if mword >>> 28 = 3#32 then mword &&& 0x03FFFFFF#32 else mword &&& 0xFF#32)
          ?_ ?_
        · rintro _ ⟨arity, ⟨⟩⟩ ma ⟨rfl, har_eq⟩
          sym =>
            fsteps_nogrp
            ftactic =>
              refine wp_join_group (ts := [i32])
                (fun (gtype, ()) mg => mg = ma ∧
                  gtype = if mword >>> 28 = 3#32 then 0#32 else mword >>> 28) ?_ ?_
              · rintro _ ⟨gtype, ⟨⟩⟩ mg ⟨rfl, hgt_eq⟩
                obtain ⟨har_n, har_ge2, eff_n, heff_ge2, heff_le, hsent_n, hrhs_n, hand_g,
                  hxor_g, hite_g⟩ := ev_gate_decode hgat0 hg0 hg1 hng
                rw [← har_eq] at har_n har_ge2 heff_le hsent_n hxor_g hite_g
                rw [← hgt_eq] at hand_g hxor_g hite_g
                have hc10 : ctrl_off.toNat + 10 < vs0.scratch_buf.length := by omega
                have hc11 : ctrl_off.toNat + 11 < vs0.scratch_buf.length := by omega
                have hm_sc := ev_carve_single_heap (a := .scratch_buf) (by decide) hm_p0
                clear hm_p0
                change (Eq (h0.At hp) ⋆ array (t := i32) h0.scratch_buf vs0.scratch_buf ⋆
                  (ArrSet h0 (congEvalGateArrs.filter (· ≠ .scratch_buf)) vs0 ⋆ R)) mg at hm_sc
                sym =>
                  fsteps_nogrp
                  · ftactic => exact hQ0
                  · ftactic =>
                      have hm_p1 := ev_pack_single_heap (a := .scratch_buf) (by decide)
                        (by simpa only [arrset_simp] using hm_sc)
                      clear hm_sc
                      let mode := vs0.scratch_buf[ctrl_off.toNat + 10]'hc10
                      let dst_lit := vs0.scratch_buf[ctrl_off.toNat + 11]'hc11
                      have hmode_g : mode = vs0.scratch_buf[ctrl_off.toNat + 10]?.getD 0#32 := by
                        dsimp only [mode]
                        rw [List.getElem?_eq_getElem hc10, Option.getD_some]
                      have hdst_g : dst_lit = vs0.scratch_buf[ctrl_off.toNat + 11]?.getD 0#32 := by
                        dsimp only [dst_lit]
                        rw [List.getElem?_eq_getElem hc11, Option.getD_some]
                      refine wp_join_group (ts := [i32])
                        (fun (eff_a, ()) me => eff_a.toNat = eff_n ∧ ∃ tmp : List (BitVec 32),
                          tmp.length = h0.max_vars.toNat ∧
                          (∀ k < eff_n, (tmp[k]?.getD 0#32).toNat < 2 * h0.cur_vars.toNat ∧
                            tmp[k]? = scr0[g.toNat + 2 + k]?) ∧
                          EvHeap h0 hp (vs0.set .tmp_lits tmp) R me) ?_ ?_
                      · rintro _ ⟨eff_a, ⟨⟩⟩ me ⟨heff_eq, tmp, htl, htmp_i, hme⟩
                        rw [Blocks.get_here]
                        let vsi := vs0.set .tmp_lits tmp
                        have hoki := evCoreOk_tmp hok_init htl
                        have hscr_i : vsi.scratch_buf = vs0.scratch_buf :=
                          ArrVals.get_set_ne (a := .tmp_lits) (b := .scratch_buf) vs0
                            (by decide) tmp
                        have htmp_self : vsi.tmp_lits = tmp :=
                          ArrVals.get_set_self vs0 .tmp_lits tmp
                        have hvl_i : vsi.values.length = 2 * h0.max_vars.toNat := by
                          have hv_eq : vsi.values = vs0.values :=
                            ArrVals.get_set_ne (a := .tmp_lits) (b := .values) vs0 (by decide) tmp
                          rw [hv_eq]; exact hvl0
                        have hkind0 : ((mword >>> 28).toNat = 0 ∧ 2 ≤ congGateArity mword ∧
                            congGateArity mword ≤ 64 ∨ (mword >>> 28).toNat = 3 ∧
                            65 ≤ congGateArity mword) ∨
                            (mword >>> 28).toNat = 1 ∧ 2 ≤ congGateArity mword ∧
                            congGateArity mword ≤ 4 ∨
                            (mword >>> 28).toNat = 2 ∧ congGateArity mword = 3 := by
                          rcases (hsem0 hng).2 with ⟨h03, _⟩ | ⟨h1, h2, h4, _⟩ | ⟨h2, h3, _⟩
                          · exact Or.inl h03
                          · exact Or.inr (Or.inl ⟨h1, h2, h4⟩)
                          · exact Or.inr (Or.inr ⟨h2, h3⟩)
                        have hscr_ge : g.toNat + 2 + eff_a.toNat ≤ scr0.length := by
                          obtain ⟨r, hr, _, _⟩ := hrhs_n (eff_n - 1) (by omega)
                          have := (List.getElem?_eq_some_iff.mp hr).1; omega
                        have hgate_cur : EvHashGateOk maxA F_cur h0.cur_vars.toNat gtype gtype
                            eff_a raw_lhs vsi.tmp_lits := by
                          rw [htmp_self]
                          exact ev_hash_gate_ok_of_gate hgat0 hg0 hg1 hng hgt_eq (by omega)
                            (by omega) hscr_ge (by omega) (by rw [heff_eq]; exact htmp_i)
                            (fun h => by rw [heff_eq]; exact hand_g h)
                            (fun h h2 h4 => by rw [heff_eq]; exact hxor_g h (by omega) (by omega))
                            (fun h h3 => by
                              rw [heff_eq]
                              exact hite_g h (BitVec.eq_of_toNat_eq (har_n.trans h3)))
                        sym =>
                          fsteps_nogrp
                          ftactic =>
                            refine wp_join_group
                              (EvJ334Pred maxA F0 F_cur g_len g.toNat ctrl_off.toNat o b t i_off
                                q_off ht_off.toNat ht_sz.toNat scr0 vs0.scratch_buf h0 vs0 hp R)
                              (fun _ ⟨lhs', htag', har', nh', ch', irw, _⟩ mp
                                  ⟨hp', vsp, hnt, hnf, hirw, hmp⟩ => by
                                rw [Blocks.get_here]
                                exact ev_finish_join_wp Γ hEquiv hAndMatch hXorMatch hAddBin
                                  hDenseProp hmaxA hht_pos hg_lt hg_ht hht_le rfl rfl rfl
                                  hnt hnf hirw hmp hQ_all) ?_
                            intro J334 hJ334
                            sym =>
                              fsteps_nogrp
                              · ftactic =>
                                  exact ⟨h0, vsi, fun _ => ⟨hoki, hgate_cur⟩,
                                    fun h => absurd h (by decide),
                                    fun h => absurd h (by decide), hme⟩
                              · ftactic =>
                                  have hne_rehash : mode ≠ 0xFFFFFFFE#32 := hc
                                  refine wp_join_group
                                    (EvJ334Pred maxA F0 F_cur g_len g.toNat ctrl_off.toNat o b t
                                      i_off q_off ht_off.toNat ht_sz.toNat scr0 vs0.scratch_buf
                                      h0 vs0 hp R)
                                    (fun _ ⟨p0, p1, p2, p3, p4, p5, _⟩ mp h => by
                                      rw [Blocks.get_here]
                                      exact hJ334 (p0, p1, p2, p3, p4, p5, ()) mp h) ?_
                                  intro J335 hJ335
                                  sym =>
                                    fsteps_nogrp
                                    · ftactic =>
                                        exact ev_raw_ext_wp Γ hSort hEquiv rfl hg0 hg1 hng hgt_eq
                                          har_n heff_eq heff_ge2 (by omega) hscr_i hpref0 hgat0
                                          (by rw [← har_n]; exact hsent_n) hkind0 hand_g hite_g
                                          (by rw [htmp_self]; exact htmp_i) hgate_cur hoki hme
                                          hQ2 hJ335
                                    · ftactic =>
                                        have hne_raw : mode ≠ 0xFFFFFFFF#32 := hc
                                        have hmode_ev : (mode == 0xFFFFFFFD#32) = false →
                                            dst_lit.toNat < 2 * h0.cur_vars.toNat ∧
                                            LitEquiv (cnfOfClauses F_cur) mode.toNat
                                              dst_lit.toNat := fun hs => by
                                          have hne_s : mode ≠ 0xFFFFFFFD#32 := by simpa using hs
                                          rw [hmode_g, hdst_g]
                                          exact hmode_spec ⟨hmode_g ▸ hne_raw, hmode_g ▸ hne_rehash,
                                            hmode_g ▸ hne_s⟩
                                        exact ev_normal_mode_wp Γ hSort hUnit hEquiv hHtRemove
                                          rfl rfl rfl hmx hcv_le0 (by rw [htmp_self]; exact htl)
                                          hvl_i hg_lt hg_ht (by omega) hscr_i hpref0 hg0 hg1 hng
                                          hgt_eq har_n heff_eq heff_ge2 (by omega) hraw_lt hbd_g
                                          har_str0 har_cv0 har_max0 hcol0 hrhs_n hkind0 hand_g
                                          hxor_g hite_g hmode_ev (by rw [htmp_self]; exact htmp_i)
                                          hoki hme hQ_all hJ335
                      · intro J233 hJ233
                        exact ev_copy_tmp_loop_wp Γ (by omega) hmx hscrl0 htl0 (by omega)
                          (by rw [har_n]; omega) (by rw [har_n]; omega) heff_le hpref0 hsent_n
                          hrhs_n hm_p1 fun eff_a me h => hJ233 (eff_a, ()) me h
              · intro J116 hJ116
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      have h3 : mword >>> 28 = 3#32 := hc
                      exact ⟨rfl, by rw [ite_eq_left_of_eq_true _ _ (eq_true h3)]; rfl⟩
                  · ftactic =>
                      have hn3 : mword >>> 28 ≠ 3#32 := hc
                      exact ⟨rfl, by rw [ite_eq_right_of_eq_false _ _ (eq_false hn3)]⟩
        · intro J16 hJ16
          sym =>
            fsteps_nogrp
            · ftactic =>
                have h3 : mword >>> 28 = 3#32 := hc
                exact ⟨rfl, by rw [ite_eq_left_of_eq_true _ _ (eq_true h3)]; rfl⟩
            · ftactic =>
                have hn3 : mword >>> 28 ≠ 3#32 := hc
                exact ⟨rfl, by rw [ite_eq_right_of_eq_false _ _ (eq_false hn3)]; rfl⟩

end LeanQbe.T.Examples.Kissat.Proofs.Congruence
