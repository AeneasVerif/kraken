/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Congruence.Base
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.GateTheory
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.Deps

/-!
# Shared Pure Helpers for AND/XOR Pattern Matching (`Proofs.Congruence.MatchHelpers`)

Zero `Src.*`, zero `Proof.*`, zero `FullMem`, zero `public section`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Congruence

open Std.Sat
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Congruence

/-! ## 1. `BitVec 8` Sign-Extended Value Domain Helpers -/

private theorem mh_sext32_eq0_iff {v : BitVec 8}
    (hdom : v = 0#8 ∨ v = 1#8 ∨ v = 0xFF#8) :
    BitVec.signExtend 32 v = 0#32 ↔ v = 0#8 := by
  rcases hdom with rfl | rfl | rfl <;> decide

public theorem mh_sext32_slt0_iff {v : BitVec 8}
    (hdom : v = 0#8 ∨ v = 1#8 ∨ v = 0xFF#8) :
    BitVec.slt (BitVec.signExtend 32 v) 0#32 = true ↔ v = 0xFF#8 := by
  rcases hdom with rfl | rfl | rfl <;> decide

public theorem mh_sext32_sgt0_iff {v : BitVec 8}
    (hdom : v = 0#8 ∨ v = 1#8 ∨ v = 0xFF#8) :
    BitVec.slt 0#32 (BitVec.signExtend 32 v) = true ↔ v = 1#8 := by
  rcases hdom with rfl | rfl | rfl <;> decide

/-! ## 2. AND-Matcher Helpers (`lmCount`, Loop & Soundness Lemmas) -/

private theorem mh_countP_range_set_delta (f g : Nat → Bool) (n x : Nat)
    (hx : x < n) (hother : ∀ i, i < n → i ≠ x → g i = f i) :
    (List.range n).countP g + (if f x then 1 else 0) =
      (List.range n).countP f + (if g x then 1 else 0) := by
  induction n with
  | zero => omega
  | succ k ih =>
    rw [List.range_succ, List.countP_append, List.countP_append]
    simp only [List.countP_cons, List.countP_nil, Nat.zero_add]
    by_cases hxk : x = k
    · subst hxk
      have hc : (List.range x).countP g = (List.range x).countP f := by
        apply List.countP_congr
        intro i hi
        rw [List.mem_range] at hi
        rw [hother i (by omega) (by omega)]
      rw [hc]
      omega
    · have hk : g k = f k := hother k (by omega) (Ne.symm hxk)
      have hrec := ih (by omega) (fun i hi hne => hother i (by omega) hne)
      rw [hk]
      omega

@[expose] public def mhLmCount (lm : List (BitVec 8)) (n : Nat) (tgt : BitVec 8) : Nat :=
  (List.range n).countP (fun i => lm[i]?.getD 0#8 == tgt)

private theorem mh_lmCount_set_zero_one {lm : List (BitVec 8)} {n x : Nat}
    (hx : x < n) (hnl : n ≤ lm.length) (h0 : lm[x]?.getD 0#8 = 0#8) :
    mhLmCount (lm.set x 1#8) n 1#8 = mhLmCount lm n 1#8 + 1 := by
  unfold mhLmCount
  have hx_len : x < lm.length := by omega
  have hd := mh_countP_range_set_delta
    (fun i => lm[i]?.getD 0#8 == 1#8)
    (fun i => (lm.set x 1#8)[i]?.getD 0#8 == 1#8)
    n x hx (fun i _ hne => by rw [List.getElem?_set_ne (Ne.symm hne)])
  have hfx : (lm[x]?.getD 0#8 == 1#8) = false := by rw [h0]; decide
  have hgx : ((lm.set x 1#8)[x]?.getD 0#8 == 1#8) = true := by
    rw [List.getElem?_set_self hx_len, Option.getD_some]; decide
  simp only [hfx, hgx, Bool.false_eq_true, ↓reduceIte] at hd
  omega

private theorem mh_lmCount_set_one_two {lm : List (BitVec 8)} {n x : Nat}
    (hx : x < n) (hnl : n ≤ lm.length) (h1 : lm[x]?.getD 0#8 = 1#8) :
    mhLmCount (lm.set x 2#8) n 1#8 + 1 = mhLmCount lm n 1#8 := by
  unfold mhLmCount
  have hx_len : x < lm.length := by omega
  have hd := mh_countP_range_set_delta
    (fun i => lm[i]?.getD 0#8 == 1#8)
    (fun i => (lm.set x 2#8)[i]?.getD 0#8 == 1#8)
    n x hx (fun i _ hne => by rw [List.getElem?_set_ne (Ne.symm hne)])
  have hfx : (lm[x]?.getD 0#8 == 1#8) = true := by rw [h1]; decide
  have hgx : ((lm.set x 2#8)[x]?.getD 0#8 == 1#8) = false := by
    rw [List.getElem?_set_self hx_len, Option.getD_some]; decide
  simp only [hfx, hgx, Bool.false_eq_true, ↓reduceIte] at hd
  omega

private theorem mh_lmCount_eq_zero_of_all {lm : List (BitVec 8)} {n : Nat}
    (h0 : mhLmCount lm n 1#8 = 0) {x : Nat} (hx : x < n) :
    lm[x]?.getD 0#8 ≠ 1#8 := by
  unfold mhLmCount at h0
  rw [List.countP_eq_zero] at h0
  have h := h0 x (List.mem_range.mpr hx)
  simp only [beq_iff_eq] at h
  exact h

public theorem mh_clear_lm_nz_step {lmc : List (BitVec 8)}
    {tmp : List (BitVec 32)} {k upper x : Nat}
    (hk : k < upper) (htk : (tmp[k]?.getD 0#32).toNat < lmc.length)
    (hnzc : ∀ y, lmc[y]?.getD 0#8 ≠ 0#8 →
      ∃ p, k ≤ p ∧ p < upper ∧ (tmp[p]?.getD 0#32).toNat = y ∧ y < lmc.length)
    (hx : (lmc.set (tmp[k]?.getD 0#32).toNat 0#8)[x]?.getD 0#8 ≠ 0#8) :
    ∃ p, k + 1 ≤ p ∧ p < upper ∧ (tmp[p]?.getD 0#32).toNat = x ∧ x < lmc.length := by
  by_cases hxe : x = (tmp[k]?.getD 0#32).toNat
  · subst hxe
    rw [List.getElem?_set_self htk, Option.getD_some] at hx
    exact absurd rfl hx
  · rw [List.getElem?_set_ne (Ne.symm hxe)] at hx
    obtain ⟨p, hkp, hpu, hpx, hxl⟩ := hnzc x hx
    have hne : p ≠ k := by rintro rfl; exact hxe hpx.symm
    exact ⟨p, by omega, hpu, hpx, hxl⟩

public theorem mh_congLitMarksClear_of_clear {mv : Nat} {lm : List (BitVec 8)} {upper : Nat}
    (hnz : ∀ y, lm[y]?.getD 0#8 ≠ 0#8 →
      ∃ p, upper ≤ p ∧ p < upper ∧ y < 2 * mv) :
    CongLitMarksClear mv lm := by
  intro x _
  by_cases h0 : lm[x]?.getD 0#8 = 0#8
  · exact h0
  · obtain ⟨_, hp1, hp2, _⟩ := hnz x h0; omega

public theorem mh_eff_eq_arity_of_all_lt {cur_vars arity eff_arity ent : Nat}
    {scr0 : List (BitVec 32)} (hcv_bd : 2 * cur_vars < (0xFFFFFFFF#32).toNat)
    (heff_le : eff_arity ≤ arity)
    (heff_term : eff_arity < arity → scr0[ent + 2 + eff_arity]? = some 0xFFFFFFFF#32)
    (hall : ∀ k < arity, ∃ r : BitVec 32,
      scr0[ent + 2 + k]? = some r ∧ r.toNat < 2 * cur_vars) :
    eff_arity = arity := by
  by_cases heq : eff_arity = arity
  · exact heq
  · exfalso
    have hlt : eff_arity < arity := by omega
    have hterm := heff_term hlt
    obtain ⟨r, hr, hr_lt⟩ := hall eff_arity hlt
    rw [hterm, Option.some.injEq] at hr
    subst hr
    omega

public theorem mh_andMatch_gate_facts {maxA : Nat} {F_cur : List (List Nat)}
    {cur_vars g_len ent : Nat} {scr0 : List (BitVec 32)}
    (hgat : CongGateAt maxA F_cur cur_vars scr0 g_len ent)
    (htag_mword : scr0[ent + 1]?.getD 0#32 >>> 28 = 0#32 ∨
      scr0[ent + 1]?.getD 0#32 >>> 28 = 3#32) :
    ∃ lhs mword eff_arity,
      scr0[ent]? = some lhs ∧ scr0[ent + 1]? = some mword ∧
      lhs.toNat < 2 * cur_vars ∧ ent + 2 + congGateArity mword ≤ g_len ∧
      congGateArity mword ≤ cur_vars ∧ congGateArity mword ≤ maxA ∧
      eff_arity ≤ congGateArity mword ∧
      (eff_arity < congGateArity mword → scr0[ent + 2 + eff_arity]? = some 0xFFFFFFFF#32) ∧
      (∀ k < eff_arity, ∃ r : BitVec 32,
        scr0[ent + 2 + k]? = some r ∧ r ≠ 0xFFFFFFFF#32 ∧ r.toNat < 2 * cur_vars) ∧
      ((mword &&& congGarbFlag) = 0#32 →
        2 ≤ eff_arity ∧
        AndGateDef (cnfOfClauses F_cur) lhs.toNat
          (((scr0.drop (ent + 2)).take eff_arity).map BitVec.toNat)) := by
  rcases hgat with ⟨lhs, mword, eff_arity, hlhs, hmword, hlhs_lt, hge_g, hst, har_le,
    har_max, heff_le, _hfl, heff_term, heff_rhs, hcase⟩
  have hmw_get : scr0[ent + 1]?.getD 0#32 = mword := by rw [hmword, Option.getD_some]
  have ht03 : (mword >>> 28).toNat = 0 ∨ (mword >>> 28).toNat = 3 := by
    rcases htag_mword with h0 | h3
    · left; rw [← hmw_get, h0]; rfl
    · right; rw [← hmw_get, h3]; rfl
  refine ⟨lhs, mword, eff_arity, hlhs, hmword, hlhs_lt, by omega, har_le, har_max,
    heff_le, heff_term, heff_rhs, fun hng => ?_⟩
  obtain ⟨heff2, hs⟩ := hcase hng
  refine ⟨heff2, ?_⟩
  rcases hs with ⟨_, ha⟩ | ⟨ht1, _⟩ | ⟨ht2, _⟩
  · exact ha
  · exact absurd ht03 (by omega)
  · exact absurd ht03 (by omega)

public theorem mh_andMatch_raw_post {F_cur : List (List Nat)} {scr0 tmp : List (BitVec 32)}
    {ent arity eff_arity ua cv : Nat} {lhs : BitVec 32}
    (hcv_bd : 2 * cv < (0xFFFFFFFF#32).toNat)
    (heff_ge2 : 2 ≤ eff_arity) (heff_le : eff_arity ≤ arity) (hua_le : ua ≤ arity)
    (hscr_len : ent + 2 + ua ≤ scr0.length)
    (hua_term : ua < arity → scr0[ent + 2 + ua]? = some 0xFFFFFFFF#32)
    (heff_term : eff_arity < arity → scr0[ent + 2 + eff_arity]? = some 0xFFFFFFFF#32)
    (heff_rhs : ∀ k < eff_arity, ∃ r : BitVec 32,
      scr0[ent + 2 + k]? = some r ∧ r ≠ 0xFFFFFFFF#32 ∧ r.toNat < 2 * cv)
    (htmp_lt : ∀ k < ua, (tmp[k]?.getD 0#32).toNat < 2 * cv)
    (hmatch : ∀ j < ua, scr0[ent + 2 + j]?.getD 0#32 = tmp[j]?.getD 0#32)
    (hand : AndGateDef (cnfOfClauses F_cur) lhs.toNat
      (((scr0.drop (ent + 2)).take eff_arity).map BitVec.toNat)) :
    eff_arity = ua ∧ 2 ≤ ua ∧
    ∀ α : Nat → Bool, (cnfOfClauses F_cur).Sat α →
      evalLitVal α lhs.toNat =
        (List.range ua).all (fun k => evalLitVal α (tmp[k]?.getD 0#32).toNat) := by
  have heff_eq : eff_arity = ua := by
    rcases Nat.lt_trichotomy eff_arity ua with hlt | heq | hgt
    · exfalso
      have ht := heff_term (by omega)
      have hm := hmatch eff_arity hlt
      rw [ht, Option.getD_some] at hm
      have htl := htmp_lt eff_arity hlt
      rw [← hm] at htl
      omega
    · exact heq
    · exfalso
      have ht := hua_term (by omega)
      obtain ⟨r, hr, hne_ff, _⟩ := heff_rhs ua hgt
      rw [ht, Option.some.injEq] at hr
      exact hne_ff hr.symm
  subst heff_eq
  refine ⟨rfl, heff_ge2, fun α hα => ?_⟩
  rw [andGateDef_eval hα hand]
  by_cases hall :
      (List.range eff_arity).all (fun k => evalLitVal α (tmp[k]?.getD 0#32).toNat) = true
  · rw [hall, List.all_eq_true]
    intro l hl
    rw [List.mem_map] at hl
    rcases hl with ⟨bv, hbv, rfl⟩
    rw [List.mem_iff_getElem] at hbv
    rcases hbv with ⟨idx, hidx_lt, hbv_eq⟩
    simp only [List.length_take, List.length_drop] at hidx_lt
    have hidx : idx < eff_arity := by omega
    have hm := hmatch idx hidx
    rw [List.getElem?_eq_getElem (by omega), Option.getD_some] at hm
    have hget : bv = tmp[idx]?.getD 0#32 := by
      rw [← hbv_eq]; simp only [List.getElem_take, List.getElem_drop]; exact hm
    rw [hget]
    rw [List.all_eq_true] at hall
    exact hall idx (List.mem_range.mpr hidx)
  · have hallf : (List.range eff_arity).all
        (fun k => evalLitVal α (tmp[k]?.getD 0#32).toNat) = false :=
      Bool.eq_false_iff.mpr hall
    rw [hallf, Bool.eq_false_iff]
    rw [List.all_eq_false] at hallf
    rcases hallf with ⟨idx, hmem, hidx_f⟩
    rw [List.mem_range] at hmem
    have hm := hmatch idx hmem
    rw [List.getElem?_eq_getElem (by omega), Option.getD_some] at hm
    intro hall2
    rw [List.all_eq_true] at hall2
    have hmem2 : (tmp[idx]?.getD 0#32).toNat ∈
        (((scr0.drop (ent + 2)).take eff_arity).map BitVec.toNat) := by
      rw [List.mem_map]
      refine ⟨scr0[ent + 2 + idx]'(by omega), ?_, congrArg BitVec.toNat hm⟩
      rw [List.mem_iff_getElem]
      exact ⟨idx, by simp only [List.length_take, List.length_drop]; omega,
        by simp only [List.getElem_take, List.getElem_drop]⟩
    have ht := hall2 _ hmem2
    simp only [Bool.not_eq_true] at hidx_f
    rw [ht] at hidx_f
    cases hidx_f

public theorem mh_andMatch_loop1_mark_inv {lm1 : List (BitVec 8)}
    {tmp : List (BitVec 32)} {i cur_vars max_vars : Nat} {marked l : BitVec 32}
    (hlml1 : lm1.length = 2 * max_vars) (hcv_le : cur_vars ≤ max_vars)
    (hi_lt : i < cur_vars) (hl_lt : l.toNat < 2 * cur_vars) (hl_eq : l = tmp[i]?.getD 0#32)
    (hl0 : lm1[l.toNat]?.getD 0#8 = 0#8) (hcnt1 : mhLmCount lm1 (2 * cur_vars) 1#8 = marked.toNat)
    (hdom1 : ∀ x, x < 2 * max_vars → lm1[x]?.getD 0#8 = 0#8 ∨ lm1[x]?.getD 0#8 = 1#8)
    (hnz1 : ∀ x, lm1[x]?.getD 0#8 ≠ 0#8 →
      ∃ k, k < i ∧ (tmp[k]?.getD 0#32).toNat = x ∧ x < 2 * cur_vars)
    (htmp1 : ∀ k, k < i → (tmp[k]?.getD 0#32).toNat < 2 * cur_vars ∧
      lm1[(tmp[k]?.getD 0#32).toNat]?.getD 0#8 = 1#8) :
    let lm1' := lm1.set l.toNat 1#8
    (∀ x, x < 2 * max_vars → lm1'[x]?.getD 0#8 = 0#8 ∨ lm1'[x]?.getD 0#8 = 1#8) ∧
    (∀ x, lm1'[x]?.getD 0#8 ≠ 0#8 →
      ∃ k, k < i + 1 ∧ (tmp[k]?.getD 0#32).toNat = x ∧ x < 2 * cur_vars) ∧
    (∀ k, k < i + 1 → (tmp[k]?.getD 0#32).toNat < 2 * cur_vars ∧
      lm1'[(tmp[k]?.getD 0#32).toNat]?.getD 0#8 = 1#8) ∧
    mhLmCount lm1' (2 * cur_vars) 1#8 = marked.toNat + 1 := by
  refine ⟨fun x hx => ?_, fun x hx => ?_, fun k hk => ?_, ?_⟩
  · by_cases hxe : x = l.toNat
    · subst hxe; right; rw [List.getElem?_set_self (by omega), Option.getD_some]
    · rw [List.getElem?_set_ne (Ne.symm hxe)]; exact hdom1 x hx
  · by_cases hxe : x = l.toNat
    · subst hxe; exact ⟨i, by omega, by rw [hl_eq], hl_lt⟩
    · rw [List.getElem?_set_ne (Ne.symm hxe)] at hx
      obtain ⟨k, hk, hkx⟩ := hnz1 x hx
      exact ⟨k, by omega, hkx⟩
  · by_cases hki : k = i
    · subst hki; rw [← hl_eq]
      exact ⟨hl_lt, by rw [List.getElem?_set_self (by omega), Option.getD_some]⟩
    · obtain ⟨hk_lt, hk1⟩ := htmp1 k (by omega)
      refine ⟨hk_lt, ?_⟩
      by_cases hke : (tmp[k]?.getD 0#32).toNat = l.toNat
      · rw [hke, List.getElem?_set_self (by omega), Option.getD_some]
      · rw [List.getElem?_set_ne (Ne.symm hke)]; exact hk1
  · rw [mh_lmCount_set_zero_one hl_lt (by omega) hl0, hcnt1]

public theorem mh_andMatch_loop2_mark_inv {lm2 : List (BitVec 8)}
    {tmp scr0 : List (BitVec 32)} {F_cur : List (List Nat)}
    {ent j arity ua cur_vars max_vars : Nat} {cnt r gl : BitVec 32}
    (hlml2 : lm2.length = 2 * max_vars) (hcv_le : cur_vars ≤ max_vars)
    (hj_lt : j < arity) (hr_lt : r.toNat < 2 * cur_vars)
    (hgl_eq : gl = scr0[ent + 2 + j]?.getD 0#32)
    (heq_gl : LitEquiv (cnfOfClauses F_cur) gl.toNat r.toNat)
    (hrlm1 : lm2[r.toNat]?.getD 0#8 = 1#8)
    {marked_nat : Nat} (hcnt_eq : mhLmCount lm2 (2 * cur_vars) 1#8 + cnt.toNat = marked_nat)
    {kr : Nat} (hkr_ua : kr < ua) (hkr_eq : (tmp[kr]?.getD 0#32).toNat = r.toNat)
    (hdom2 : ∀ x, x < 2 * max_vars →
      lm2[x]?.getD 0#8 = 0#8 ∨ lm2[x]?.getD 0#8 = 1#8 ∨ lm2[x]?.getD 0#8 = 2#8)
    (hnz2 : ∀ x, lm2[x]?.getD 0#8 ≠ 0#8 →
      ∃ k, k < ua ∧ (tmp[k]?.getD 0#32).toNat = x)
    (htmp2 : ∀ k, k < ua →
      lm2[(tmp[k]?.getD 0#32).toNat]?.getD 0#8 = 1#8 ∨
      lm2[(tmp[k]?.getD 0#32).toNat]?.getD 0#8 = 2#8)
    (h2_rev : ∀ x, x < 2 * cur_vars → lm2[x]?.getD 0#8 = 2#8 →
      ∃ idx, idx < arity ∧ LitEquiv (cnfOfClauses F_cur)
        (scr0[ent + 2 + idx]?.getD 0#32).toNat x) :
    let lm2' := lm2.set r.toNat 2#8
    (0 < mhLmCount lm2 (2 * cur_vars) 1#8) ∧
    (∀ x, x < 2 * max_vars →
      lm2'[x]?.getD 0#8 = 0#8 ∨ lm2'[x]?.getD 0#8 = 1#8 ∨ lm2'[x]?.getD 0#8 = 2#8) ∧
    (∀ x, lm2'[x]?.getD 0#8 ≠ 0#8 → ∃ k, k < ua ∧ (tmp[k]?.getD 0#32).toNat = x) ∧
    (mhLmCount lm2' (2 * cur_vars) 1#8 + (cnt.toNat + 1) = marked_nat) ∧
    (∀ k, k < ua →
      lm2'[(tmp[k]?.getD 0#32).toNat]?.getD 0#8 = 1#8 ∨
      lm2'[(tmp[k]?.getD 0#32).toNat]?.getD 0#8 = 2#8) ∧
    (∀ x, x < 2 * cur_vars → lm2'[x]?.getD 0#8 = 2#8 →
      ∃ idx, idx < arity ∧ LitEquiv (cnfOfClauses F_cur)
        (scr0[ent + 2 + idx]?.getD 0#32).toNat x) := by
  have hpos : 0 < mhLmCount lm2 (2 * cur_vars) 1#8 := by
    unfold mhLmCount
    by_cases hz : (List.range (2 * cur_vars)).countP
        (fun i => lm2[i]?.getD 0#8 == 1#8) = 0
    · exfalso
      rw [List.countP_eq_zero] at hz
      have hmem := hz r.toNat (List.mem_range.mpr hr_lt)
      simp only [hrlm1, beq_self_eq_true] at hmem
      exact hmem trivial
    · omega
  refine ⟨hpos, fun x hx => ?_, fun x hx => ?_, ?_, fun k hk => ?_, fun x hx h2 => ?_⟩
  · by_cases hxe : x = r.toNat
    · subst hxe; right; right; rw [List.getElem?_set_self (by omega), Option.getD_some]
    · rw [List.getElem?_set_ne (Ne.symm hxe)]; exact hdom2 x hx
  · by_cases hxe : x = r.toNat
    · subst hxe; exact ⟨kr, hkr_ua, hkr_eq⟩
    · rw [List.getElem?_set_ne (Ne.symm hxe)] at hx; exact hnz2 x hx
  · have hsub := mh_lmCount_set_one_two hr_lt (by omega) hrlm1
    omega
  · by_cases hke : (tmp[k]?.getD 0#32).toNat = r.toNat
    · rw [hke]; right; rw [List.getElem?_set_self (by omega), Option.getD_some]
    · rw [List.getElem?_set_ne (Ne.symm hke)]; exact htmp2 k hk
  · by_cases hxe : x = r.toNat
    · subst hxe; exact ⟨j, hj_lt, by rw [← hgl_eq]; exact heq_gl⟩
    · rw [List.getElem?_set_ne (Ne.symm hxe)] at h2; exact h2_rev x hx h2

public theorem mh_andMatch_closed_step {F_cur : List (List Nat)} {scr0 tmp : List (BitVec 32)}
    {ent ua j : Nat} {gl r : BitVec 32}
    (hgl_eq : scr0[ent + 2 + j]? = some gl)
    (heq_gl : LitEquiv (cnfOfClauses F_cur) gl.toNat r.toNat)
    (hclosed2 : ∀ idx, idx < j → ∀ α, CNF.Sat α (cnfOfClauses F_cur) →
      evalLitVal α (scr0[ent + 2 + idx]?.getD 0#32).toNat = true ∨
      ∃ k, k < ua ∧ LitEquiv (cnfOfClauses F_cur)
        (scr0[ent + 2 + idx]?.getD 0#32).toNat (tmp[k]?.getD 0#32).toNat)
    (kr : Nat) (hkr_ua : kr < ua) (hkr_eq : (tmp[kr]?.getD 0#32).toNat = r.toNat) :
    ∀ idx, idx < j + 1 → ∀ α, CNF.Sat α (cnfOfClauses F_cur) →
      evalLitVal α (scr0[ent + 2 + idx]?.getD 0#32).toNat = true ∨
      ∃ k, k < ua ∧ LitEquiv (cnfOfClauses F_cur)
        (scr0[ent + 2 + idx]?.getD 0#32).toNat (tmp[k]?.getD 0#32).toNat := by
  intro idx hidx α hα
  by_cases hij : idx = j
  · subst hij; right; refine ⟨kr, hkr_ua, ?_⟩
    rw [hgl_eq, Option.getD_some, hkr_eq]; exact heq_gl
  · exact hclosed2 idx (by omega) α hα

public theorem mh_andMatch_closed_true_step {F_cur : List (List Nat)} {vals : List (BitVec 8)}
    {scr0 tmp : List (BitVec 32)} {cv ent ua j : Nat} {gl r : BitVec 32}
    (hvs : CongValsSound F_cur cv vals) (hr_lt : r.toNat < 2 * cv)
    (hv1 : vals[r.toNat]?.getD 0#8 = 1#8)
    (hgl_eq : scr0[ent + 2 + j]? = some gl)
    (heq_gl : LitEquiv (cnfOfClauses F_cur) gl.toNat r.toNat)
    (hclosed2 : ∀ idx, idx < j → ∀ α, CNF.Sat α (cnfOfClauses F_cur) →
      evalLitVal α (scr0[ent + 2 + idx]?.getD 0#32).toNat = true ∨
      ∃ k, k < ua ∧ LitEquiv (cnfOfClauses F_cur)
        (scr0[ent + 2 + idx]?.getD 0#32).toNat (tmp[k]?.getD 0#32).toNat) :
    ∀ idx, idx < j + 1 → ∀ α, CNF.Sat α (cnfOfClauses F_cur) →
      evalLitVal α (scr0[ent + 2 + idx]?.getD 0#32).toNat = true ∨
      ∃ k, k < ua ∧ LitEquiv (cnfOfClauses F_cur)
        (scr0[ent + 2 + idx]?.getD 0#32).toNat (tmp[k]?.getD 0#32).toNat := by
  intro idx hidx α hα
  by_cases hij : idx = j
  · subst hij; left
    have hval_t := cg_entails_eval_true (hvs.true_sound r.toNat hr_lt hv1) hα
    rw [hgl_eq, Option.getD_some, litEquiv_eval hα heq_gl, hval_t]
  · exact hclosed2 idx (by omega) α hα

public theorem mh_andMatch_sound_post {F_cur : List (List Nat)}
    {scr0 : List (BitVec 32)} {ent arity ua lhs cv : Nat}
    {tmp : List (BitVec 32)} {lm : List (BitVec 8)} {marked cnt : BitVec 32}
    (hmrk : mhLmCount lm (2 * cv) 1#8 + cnt.toNat = marked.toNat)
    (hcnt_eq : cnt.toNat = marked.toNat)
    (hand : AndGateDef (cnfOfClauses F_cur) lhs
      (List.map BitVec.toNat (List.take arity (List.drop (ent + 2) scr0))))
    (hscr_len : ent + 2 + arity ≤ scr0.length)
    (hclosed : ∀ idx, idx < arity → ∀ α, CNF.Sat α (cnfOfClauses F_cur) →
      evalLitVal α (scr0[ent + 2 + idx]?.getD 0#32).toNat = true ∨
      ∃ k, k < ua ∧ LitEquiv (cnfOfClauses F_cur)
        (scr0[ent + 2 + idx]?.getD 0#32).toNat (tmp[k]?.getD 0#32).toNat)
    (h2_rev : ∀ x, x < 2 * cv → lm[x]?.getD 0#8 = 2#8 →
      ∃ idx, idx < arity ∧ LitEquiv (cnfOfClauses F_cur)
        (scr0[ent + 2 + idx]?.getD 0#32).toNat x)
    (htmp_ok : ∀ k, k < ua → (tmp[k]?.getD 0#32).toNat < 2 * cv ∧
      (lm[(tmp[k]?.getD 0#32).toNat]?.getD 0#8 = 1#8 ∨
       lm[(tmp[k]?.getD 0#32).toNat]?.getD 0#8 = 2#8)) :
    ∀ α, CNF.Sat α (cnfOfClauses F_cur) →
      evalLitVal α lhs =
        (List.range ua).all (fun k => evalLitVal α (tmp[k]?.getD 0#32).toNat) := by
  have hmrk0 : mhLmCount lm (2 * cv) 1#8 = 0 := by omega
  intro α hα
  rw [andGateDef_eval hα hand]
  by_cases hall : (List.range ua).all (fun k => evalLitVal α (tmp[k]?.getD 0#32).toNat) = true
  · rw [hall, List.all_eq_true]
    intro l hl
    rw [List.mem_map] at hl
    rcases hl with ⟨bv, hbv, rfl⟩
    rw [List.mem_iff_getElem] at hbv
    rcases hbv with ⟨idx, hidx_lt, hbv_eq⟩
    simp only [List.length_take, List.length_drop] at hidx_lt
    have hidx : idx < arity := by omega
    have hget : bv = scr0[ent + 2 + idx]?.getD 0#32 := by
      rw [← hbv_eq]; simp only [List.getElem_take, List.getElem_drop]
      rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
    rw [hget]
    rcases hclosed idx hidx α hα with ht | ⟨k, hk, heq⟩
    · exact ht
    · rw [litEquiv_eval hα heq]
      rw [List.all_eq_true] at hall
      exact hall k (List.mem_range.mpr hk)
  · have hallf : (List.range ua).all
        (fun k => evalLitVal α (tmp[k]?.getD 0#32).toNat) = false :=
      Bool.eq_false_iff.mpr hall
    rw [hallf]
    rw [List.all_eq_true] at hall
    simp only [List.mem_range] at hall
    have hk_ex : ∃ k, k < ua ∧ evalLitVal α (tmp[k]?.getD 0#32).toNat = false := by
      by_cases hmem : ∃ k, k < ua ∧ evalLitVal α (tmp[k]?.getD 0#32).toNat = false
      · exact hmem
      · exfalso; apply hall; intro k hk
        cases hv : evalLitVal α (tmp[k]?.getD 0#32).toNat
        · exact absurd ⟨k, hk, hv⟩ hmem
        · rfl
    rcases hk_ex with ⟨k, hk, hkf⟩
    obtain ⟨hx_lt, hlmo⟩ := htmp_ok k hk
    have hne1 := mh_lmCount_eq_zero_of_all hmrk0 hx_lt
    have h2 : lm[(tmp[k]?.getD 0#32).toNat]?.getD 0#8 = 2#8 := by
      rcases hlmo with h1 | h2
      · exact absurd h1 hne1
      · exact h2
    obtain ⟨idx, hidx, heq⟩ := h2_rev _ hx_lt h2
    have hmem : (scr0[ent + 2 + idx]?.getD 0#32).toNat ∈
        List.map BitVec.toNat (List.take arity (List.drop (ent + 2) scr0)) := by
      rw [List.mem_map]
      refine ⟨scr0[ent + 2 + idx]'(by omega), ?_, ?_⟩
      · rw [List.mem_iff_getElem]
        refine ⟨idx, ?_, ?_⟩
        · simp only [List.length_take, List.length_drop]; omega
        · simp only [List.getElem_take, List.getElem_drop]
      · rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
    by_cases hall2 : (List.map BitVec.toNat
        (List.take arity (List.drop (ent + 2) scr0))).all (evalLitVal α) = true
    · rw [List.all_eq_true] at hall2
      have ht := hall2 _ hmem
      rw [litEquiv_eval hα heq, hkf] at ht
      cases ht
    · exact Bool.eq_false_iff.mpr hall2

/-! ## 3. XOR-Matcher Helpers -/

public theorem mh_bv32_and_not1_xor_eq (r : BitVec 32) :
    ((r &&& ~~~1#32).toNat = r.toNat ∧ (r &&& 1#32) = 0#32) ∨
    ((r &&& ~~~1#32).toNat = litNeg r.toNat ∧ (r &&& 1#32) = 1#32) := by
  have hbit : r &&& 1#32 = 0#32 ∨ r &&& 1#32 = 1#32 := by
    have h1 : (r &&& 1#32).toNat = r.toNat % 2 := by
      rw [BitVec.toNat_and, show (1#32 : BitVec 32).toNat = 1 from rfl]
      exact Nat.and_two_pow_sub_one_eq_mod r.toNat 1
    by_cases hp : r.toNat % 2 = 0
    · left; apply BitVec.eq_of_toNat_eq; rw [h1, hp]; rfl
    · right; apply BitVec.eq_of_toNat_eq; rw [h1]; simp [BitVec.toNat_ofNat]; omega
  have h1z : ∀ k : Nat, (1#32 : BitVec 32).getLsbD (k + 1) = false := by
    intro k; rw [BitVec.getLsbD_ofNat, Nat.testBit_succ, Nat.zero_testBit]; simp
  have hnz : ∀ k : Nat, k + 1 < 32 → (~~~1#32 : BitVec 32).getLsbD (k + 1) = true := by
    intro k hk; rw [BitVec.getLsbD_not, h1z k]; simp [hk]
  rcases hbit with h0 | h1
  · left
    have hlsb : r.getLsbD 0 = false := by
      have := congrArg (fun x => x.getLsbD 0) h0; simpa using this
    have heq : r &&& ~~~1#32 = r := by
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      cases i with
      | zero => rw [BitVec.getLsbD_and, hlsb]; rfl
      | succ k => rw [BitVec.getLsbD_and, hnz k hi, Bool.and_true]
    exact ⟨by rw [heq], h0⟩
  · right
    have hlsb : r.getLsbD 0 = true := by
      have := congrArg (fun x => x.getLsbD 0) h1; simpa using this
    have heq : r &&& ~~~1#32 = r ^^^ 1#32 := by
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      cases i with
      | zero => rw [BitVec.getLsbD_and, BitVec.getLsbD_xor, hlsb]; rfl
      | succ k =>
        rw [BitVec.getLsbD_and, BitVec.getLsbD_xor, hnz k hi, h1z k, Bool.and_true,
          Bool.xor_false]
    rw [heq, cg_bv32_xor1_eq_litNeg]
    exact ⟨rfl, h1⟩

private theorem mh_xorEvalList_even_step (α : Nat → Bool) (r : BitVec 32) (xs : List Nat) :
    ((r &&& 1#32 == 1#32) !=
      xorEvalList α (xs ++ [(r &&& ~~~1#32).toNat])) =
      xorEvalList α (xs ++ [r.toNat]) := by
  rw [xorEvalList_append, xorEvalList_append, xorEvalList_cons, xorEvalList_nil,
    xorEvalList_cons, xorEvalList_nil, Bool.bne_false, Bool.bne_false]
  rcases mh_bv32_and_not1_xor_eq r with ⟨he, h0⟩ | ⟨he, h1⟩
  · rw [he, h0]
    cases evalLitVal α r.toNat <;> cases xorEvalList α xs <;> rfl
  · rw [he, h1, evalLitVal_litNeg]
    cases evalLitVal α r.toNat <;> cases xorEvalList α xs <;> rfl

private theorem mh_xorEvalList_dedup_step (α : Nat → Bool)
    (pref suf : List Nat) (x : Nat) :
    xorEvalList α (pref ++ (x :: x :: suf)) = xorEvalList α (pref ++ suf) := by
  rw [xorEvalList_append, xorEvalList_append, xorEvalList_dedup_adj]

private theorem mh_list_take_set_append {α : Type _} (l : List α) {i : Nat}
    (hi : i < l.length) (v : α) :
    List.take (i + 1) (l.set i v) = List.take i l ++ [v] := by
  have hi2 : i < (l.set i v).length := by simp [hi]
  rw [List.take_succ_eq_append_getElem hi2, List.take_set_of_le (Nat.le_refl _)]
  simp

public theorem mh_xorMatch_gate_facts {maxA : Nat} {F_cur : List (List Nat)}
    {cur_vars g_len ent : Nat} {scr0 : List (BitVec 32)}
    (hgat : CongGateAt maxA F_cur cur_vars scr0 g_len ent)
    (htag_mword : scr0[ent + 1]?.getD 0#32 >>> 28 = 1#32) :
    ∃ lhs mword eff_arity,
      scr0[ent]? = some lhs ∧ scr0[ent + 1]? = some mword ∧
      lhs.toNat < 2 * cur_vars ∧ ent + 2 + congGateArity mword ≤ g_len ∧
      congGateArity mword ≤ cur_vars ∧
      eff_arity ≤ congGateArity mword ∧
      (eff_arity < congGateArity mword → scr0[ent + 2 + eff_arity]? = some 0xFFFFFFFF#32) ∧
      (mword &&& 255#32).toNat = congGateArity mword ∧
      (∀ k < eff_arity, ∃ r : BitVec 32,
        scr0[ent + 2 + k]? = some r ∧ r ≠ 0xFFFFFFFF#32 ∧ r.toNat < 2 * cur_vars) ∧
      ((mword &&& congGarbFlag) = 0#32 →
        2 ≤ eff_arity ∧ 2 ≤ congGateArity mword ∧ congGateArity mword ≤ 4 ∧
        XorListGateDef (cnfOfClauses F_cur) lhs.toNat
          (((scr0.drop (ent + 2)).take eff_arity).map BitVec.toNat)) := by
  rcases hgat with ⟨lhs, mword, eff_arity, hlhs, hmword, hlhs_lt, hge_g, hst, har_le,
    _, heff_le, _hfl, heff_term, heff_rhs, hcase⟩
  have hmw_get : scr0[ent + 1]?.getD 0#32 = mword := by rw [hmword, Option.getD_some]
  have ht1 : (mword >>> 28).toNat = 1 := by rw [← hmw_get, htag_mword]; rfl
  have har_bv : (mword &&& 255#32).toNat = congGateArity mword := by
    rw [congGateArity_of_ne3 (by rw [← hmw_get, htag_mword]; decide)]
  refine ⟨lhs, mword, eff_arity, hlhs, hmword, hlhs_lt, by omega, har_le,
    heff_le, heff_term, har_bv, heff_rhs, fun hng => ?_⟩
  obtain ⟨heff2, hs⟩ := hcase hng
  rcases hs with ⟨⟨⟨ht0, _⟩ | ⟨ht3, _⟩, _⟩⟩ | ⟨_, h2, h4, hx⟩ | ⟨ht2, _⟩
  · exact absurd ht1 (by omega)
  · exact absurd ht1 (by omega)
  · exact ⟨heff2, h2, h4, hx⟩
  · exact absurd ht1 (by omega)

public theorem mh_xorMatch_raw_post {F_cur : List (List Nat)} {scr0 tmp : List (BitVec 32)}
    {ent arity eff_arity ua cv : Nat} {lhs : BitVec 32}
    (hcv_bd : 2 * cv < (0xFFFFFFFF#32).toNat)
    (heff_ge2 : 2 ≤ eff_arity) (heff_le : eff_arity ≤ arity)
    (hua_le : ua ≤ arity) (har_le4 : arity ≤ 4)
    (hscr_len : ent + 2 + ua ≤ scr0.length) (hua_tmp : ua ≤ tmp.length)
    (hua_term : ua < arity → scr0[ent + 2 + ua]? = some 0xFFFFFFFF#32)
    (heff_term : eff_arity < arity → scr0[ent + 2 + eff_arity]? = some 0xFFFFFFFF#32)
    (heff_rhs : ∀ k < eff_arity, ∃ r : BitVec 32,
      scr0[ent + 2 + k]? = some r ∧ r ≠ 0xFFFFFFFF#32 ∧ r.toNat < 2 * cv)
    (htmp_lt : ∀ k < ua, (tmp[k]?.getD 0#32).toNat < 2 * cv)
    (hmatch : ∀ j < ua, scr0[ent + 2 + j]?.getD 0#32 = tmp[j]?.getD 0#32)
    (hxor : XorListGateDef (cnfOfClauses F_cur) lhs.toNat
      (((scr0.drop (ent + 2)).take eff_arity).map BitVec.toNat)) :
    2 ≤ ua ∧ ua ≤ 4 ∧
    ∀ α : Nat → Bool, (cnfOfClauses F_cur).Sat α →
      evalLitVal α lhs.toNat = xorEvalList α ((tmp.take ua).map BitVec.toNat) := by
  have heff_eq : eff_arity = ua := by
    rcases Nat.lt_trichotomy eff_arity ua with hlt | heq | hgt
    · exfalso
      have ht := heff_term (by omega)
      have hm := hmatch eff_arity hlt
      rw [ht, Option.getD_some] at hm
      have htl := htmp_lt eff_arity hlt
      rw [← hm] at htl
      omega
    · exact heq
    · exfalso
      have ht := hua_term (by omega)
      obtain ⟨r, hr, hne_ff, _⟩ := heff_rhs ua hgt
      rw [ht, Option.some.injEq] at hr
      exact hne_ff hr.symm
  subst heff_eq
  refine ⟨heff_ge2, by omega, fun α hα => ?_⟩
  rw [hxor α hα]
  have htake : (scr0.drop (ent + 2)).take eff_arity = tmp.take eff_arity := by
    apply List.ext_getElem (by simp only [List.length_take, List.length_drop]; omega)
    intro j hj1 hj2
    have hje : j < eff_arity := by simp only [List.length_take] at hj2; omega
    have hm := hmatch j hje
    simp only [List.getElem_take, List.getElem_drop]
    rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega),
      Option.getD_some, Option.getD_some] at hm
    exact hm
  rw [htake]

public theorem mh_xorMatch_dedup_push_inv {mclr3 mclr2 : List (BitVec 32)}
    {k w ua_out max_vars : Nat}
    (hmcl3 : mclr3.length = max_vars) (hwk : w ≤ k) (hw_lt : w < max_vars)
    (hk_lt : k < ua_out) (hua_le : ua_out ≤ mclr2.length) (hua_m3 : ua_out ≤ max_vars)
    (htail3 : ∀ j, k ≤ j → j < ua_out → mclr3[j]? = mclr2[j]?)
    (hxor3 : ∀ α, xorEvalList α (List.map BitVec.toNat
      (List.take w mclr3 ++ List.take (ua_out - k) (List.drop k mclr2))) =
      xorEvalList α (List.map BitVec.toNat (List.take ua_out mclr2))) :
    let mclr3' := mclr3.set w (mclr3[k]'(by omega))
    (∀ j, k + 1 ≤ j → j < ua_out → mclr3'[j]? = mclr2[j]?) ∧
    (∀ α, xorEvalList α (List.map BitVec.toNat
      (List.take (w + 1) mclr3' ++ List.take (ua_out - (k + 1)) (List.drop (k + 1) mclr2))) =
      xorEvalList α (List.map BitVec.toNat (List.take ua_out mclr2))) := by
  have hk_len : k < mclr3.length := by omega
  refine ⟨fun j hj1 hj2 => ?_, fun α => ?_⟩
  · rw [List.getElem?_set_ne (by omega)]; exact htail3 j (by omega) hj2
  · rw [mh_list_take_set_append mclr3 (by omega), ← hxor3 α]
    have hdk : List.take (ua_out - k) (List.drop k mclr2) =
        mclr2[k]'(by omega) :: List.take (ua_out - (k + 1)) (List.drop (k + 1) mclr2) := by
      rw [show ua_out - k = (ua_out - (k + 1)) + 1 by omega,
        List.drop_eq_getElem_cons (by omega), List.take_succ_cons]
    have hvk_eq : mclr3[k]'(by omega) = mclr2[k]'(by omega) := by
      have hq := htail3 k (Nat.le_refl _) hk_lt
      rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega),
        Option.some.injEq] at hq
      exact hq
    rw [hdk, hvk_eq]
    congr 1
    simp only [List.map_append, List.map_cons, List.append_assoc, List.singleton_append]

public theorem mh_xorMatch_dedup_skip_inv {mclr3 mclr2 : List (BitVec 32)}
    {k w ua_out : Nat}
    (hk1_lt : k + 1 < ua_out) (hua_le : ua_out ≤ mclr2.length) (hk1_m3 : k + 1 < mclr3.length)
    (htail3 : ∀ j, k ≤ j → j < ua_out → mclr3[j]? = mclr2[j]?)
    (heq_c : mclr3[k]'(by omega) = mclr3[k + 1]'hk1_m3)
    (hxor3 : ∀ α, xorEvalList α (List.map BitVec.toNat
      (List.take w mclr3 ++ List.take (ua_out - k) (List.drop k mclr2))) =
      xorEvalList α (List.map BitVec.toNat (List.take ua_out mclr2))) :
    ∀ α, xorEvalList α (List.map BitVec.toNat
      (List.take w mclr3 ++ List.take (ua_out - (k + 2)) (List.drop (k + 2) mclr2))) =
      xorEvalList α (List.map BitVec.toNat (List.take ua_out mclr2)) := by
  intro α
  have h1 := htail3 k (Nat.le_refl _) (by omega)
  have h2 := htail3 (k + 1) (by omega) hk1_lt
  rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega),
    Option.some.injEq] at h1 h2
  have heq_k : mclr2[k]'(by omega) = mclr2[k + 1]'(by omega) := by rw [← h1, ← h2, heq_c]
  rw [← hxor3 α]
  have hdk : List.take (ua_out - k) (List.drop k mclr2) =
      mclr2[k]'(by omega) :: mclr2[k]'(by omega) ::
        List.take (ua_out - (k + 2)) (List.drop (k + 2) mclr2) := by
    rw [show ua_out - k = (ua_out - (k + 2)) + 2 by omega,
      List.drop_eq_getElem_cons (by omega), List.take_succ_cons,
      List.drop_eq_getElem_cons (by omega), List.take_succ_cons, heq_k]
  rw [hdk, List.map_append, List.map_append, List.map_cons, List.map_cons,
    mh_xorEvalList_dedup_step]

private theorem mh_xorMatch_lit_xor_flip_lt {r f : BitVec 32} {n : Nat}
    (hr : r.toNat < 2 * n) (hf : f = 0#32 ∨ f = 1#32) : (r ^^^ f).toNat < 2 * n := by
  rcases hf with rfl | rfl
  · simpa using hr
  · have h1 : (r ^^^ 1#32) >>> 1 = r >>> 1 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_xor]
      have hb : (1#32 : BitVec 32).getLsbD (1 + i) = false := by
        simp [BitVec.getLsbD_ofNat, Nat.testBit, Nat.shiftRight_add]
      rw [hb, Bool.xor_false]
    have ha : ((r ^^^ 1#32) >>> 1).toNat = (r ^^^ 1#32).toNat / 2 := by
      rw [BitVec.toNat_ushiftRight]; simp [Nat.shiftRight_eq_div_pow]
    have hb : (r >>> 1).toNat = r.toNat / 2 := by
      rw [BitVec.toNat_ushiftRight]; simp [Nat.shiftRight_eq_div_pow]
    have h2 : (r ^^^ 1#32).toNat / 2 = r.toNat / 2 := by rw [← ha, h1, hb]
    omega

private theorem mh_xorMatch_evalLitVal_xor_flip (α : Nat → Bool) {r f : BitVec 32}
    (hf : f = 0#32 ∨ f = 1#32) :
    evalLitVal α (r ^^^ f).toNat = ((f == 1#32) != evalLitVal α r.toNat) := by
  rcases hf with rfl | rfl
  · simp
  · have h := xorEvalList_litNeg_head α r.toNat []
    simp only [xorEvalList, litNeg, List.foldr_cons, List.foldr_nil, Bool.bne_false] at h
    rw [BitVec.toNat_xor r 1#32, show (1#32 : BitVec 32).toNat = 1 from rfl, h]; simp

private theorem mh_xorMatch_evalList_append_step (α : Nat → Bool) (xs : List Nat) (y : Nat) :
    xorEvalList α (xs ++ [y]) = (xorEvalList α xs != evalLitVal α y) := by
  induction xs with
  | nil => simp [xorEvalList]
  | cons x xs ih =>
    change (evalLitVal α x != xorEvalList α (xs ++ [y])) =
      ((evalLitVal α x != xorEvalList α xs) != evalLitVal α y)
    rw [ih, Bool.bne_assoc]

private theorem mh_xorMatch_take_succ_map {scr0 : List (BitVec 32)} {ent j : Nat} {gl : BitVec 32}
    (hj : ent + 2 + j < scr0.length) (hgl : scr0[ent + 2 + j]? = some gl) :
    List.map BitVec.toNat (List.take (j + 1) (List.drop (ent + 2) scr0)) =
      List.map BitVec.toNat (List.take j (List.drop (ent + 2) scr0)) ++ [gl.toNat] := by
  have hj' : j < (List.drop (ent + 2) scr0).length := by simp; omega
  rw [List.take_succ_eq_append_getElem hj', List.getElem_drop,
    show scr0[ent + 2 + j]'(by omega) = gl from
      Option.some.inj (by rw [← List.getElem?_eq_getElem, hgl]), List.map_append]; rfl

private theorem mh_xorMatch_par_cases (r : BitVec 32) :
    r &&& 1#32 = 0#32 ∨ r &&& 1#32 = 1#32 := by
  have hle : (r &&& 1#32).toNat ≤ 1 := by
    rw [BitVec.toNat_and, show (1#32 : BitVec 32).toNat = 1 from rfl]
    exact Nat.and_le_right
  rcases (by omega : (r &&& 1#32).toNat = 0 ∨ (r &&& 1#32).toNat = 1) with h0 | h0
  · exact Or.inl (BitVec.eq_of_toNat_eq h0)
  · exact Or.inr (BitVec.eq_of_toNat_eq h0)

public theorem mh_xorMatch_step_unassigned {scr0 mclr : List (BitVec 32)} {ent j ua_out : Nat}
    {flip_neg gl r : BitVec 32} {F_cur : List (List Nat)}
    (hj : ent + 2 + j < scr0.length) (hgl : scr0[ent + 2 + j]? = some gl)
    (hua_m : ua_out < mclr.length) (heq : LitEquiv (cnfOfClauses F_cur) gl.toNat r.toNat)
    (hf : flip_neg = 0#32 ∨ flip_neg = 1#32)
    (hinv : ∀ α, CNF.Sat α (cnfOfClauses F_cur) →
      ((flip_neg == 1#32) != xorEvalList α (List.map BitVec.toNat (List.take ua_out mclr))) =
      xorEvalList α (List.map BitVec.toNat (List.take j (List.drop (ent + 2) scr0)))) :
    (((flip_neg ^^^ (r &&& 1#32)) = 0#32 ∨ (flip_neg ^^^ (r &&& 1#32)) = 1#32) ∧
     ∀ α, CNF.Sat α (cnfOfClauses F_cur) →
       (((flip_neg ^^^ (r &&& 1#32)) == 1#32) != xorEvalList α (List.map BitVec.toNat
           (List.take (ua_out + 1) (mclr.set ua_out (r &&& ~~~1#32))))) =
       xorEvalList α (List.map BitVec.toNat (List.take (j + 1) (List.drop (ent + 2) scr0)))) := by
  have hpar := mh_xorMatch_par_cases r
  refine ⟨by rcases hf with rfl | rfl <;> rcases hpar with h0 | h0 <;> rw [h0] <;> simp, ?_⟩
  intro α hα
  have hev0 := mh_xorEvalList_even_step α r []
  simp only [List.nil_append, xorEvalList, List.foldr_cons, List.foldr_nil, Bool.bne_false] at hev0
  have hf1 : ((flip_neg ^^^ (r &&& 1#32)) == 1#32) =
      ((flip_neg == 1#32) != (r &&& 1#32 == 1#32)) := by
    rcases hf with rfl | rfl <;> rcases hpar with h0 | h0 <;> rw [h0] <;> decide
  rw [mh_list_take_set_append mclr hua_m, List.map_append, List.map_cons, List.map_nil,
    mh_xorMatch_evalList_append_step, mh_xorMatch_take_succ_map hj hgl,
    mh_xorMatch_evalList_append_step, ← hinv α hα, litEquiv_eval hα heq, ← hev0, hf1]
  cases (flip_neg == 1#32) <;> cases (r &&& 1#32 == 1#32) <;>
    cases xorEvalList α (List.map BitVec.toNat (List.take ua_out mclr)) <;>
    cases evalLitVal α (r &&& ~~~1#32).toNat <;> rfl

public theorem mh_xorMatch_step_const {scr0 mclr : List (BitVec 32)} {ent j ua_out : Nat}
    {flip_neg gl r flip' : BitVec 32} {F_cur : List (List Nat)}
    (hj : ent + 2 + j < scr0.length) (hgl : scr0[ent + 2 + j]? = some gl)
    (heq : LitEquiv (cnfOfClauses F_cur) gl.toNat r.toNat)
    (hstep : ∀ α, CNF.Sat α (cnfOfClauses F_cur) →
      (flip' == 1#32) = ((flip_neg == 1#32) != evalLitVal α r.toNat))
    (hinv : ∀ α, CNF.Sat α (cnfOfClauses F_cur) →
      ((flip_neg == 1#32) != xorEvalList α (List.map BitVec.toNat (List.take ua_out mclr))) =
      xorEvalList α (List.map BitVec.toNat (List.take j (List.drop (ent + 2) scr0)))) :
    ∀ α, CNF.Sat α (cnfOfClauses F_cur) →
      ((flip' == 1#32) != xorEvalList α (List.map BitVec.toNat (List.take ua_out mclr))) =
      xorEvalList α (List.map BitVec.toNat (List.take (j + 1) (List.drop (ent + 2) scr0))) := by
  intro α hα
  rw [mh_xorMatch_take_succ_map hj hgl, mh_xorMatch_evalList_append_step, ← hinv α hα,
    litEquiv_eval hα heq, hstep α hα]
  cases (flip_neg == 1#32) <;> cases evalLitVal α r.toNat <;>
    cases xorEvalList α (List.map BitVec.toNat (List.take ua_out mclr)) <;> rfl

public theorem mh_xorMatch_sound_post {F_cur : List (List Nat)}
    {scr0 mclr1 mclr2 mclr3 tmp : List (BitVec 32)} {lhs lhs_rep flip_neg mword : BitVec 32}
    {ent ua ua_out cur_vars : Nat}
    (hxor : XorListGateDef (cnfOfClauses F_cur) lhs.toNat
      (List.map BitVec.toNat (List.take (congGateArity mword) (List.drop (ent + 2) scr0))))
    (heq_lhs : LitEquiv (cnfOfClauses F_cur) lhs.toNat lhs_rep.toNat)
    (hf : flip_neg = 0#32 ∨ flip_neg = 1#32)
    (hl1 : ∀ α, CNF.Sat α (cnfOfClauses F_cur) →
      ((flip_neg == 1#32) != xorEvalList α (List.map BitVec.toNat (List.take ua_out mclr1))) =
      xorEvalList α (List.map BitVec.toNat
        (List.take (congGateArity mword) (List.drop (ent + 2) scr0))))
    (hperm : (List.take ua_out mclr2).Perm (List.take ua_out mclr1))
    (hdedup : ∀ α, xorEvalList α (List.map BitVec.toNat
        (List.take ua mclr3 ++ List.take (ua_out - ua_out) (List.drop ua_out mclr2))) =
      xorEvalList α (List.map BitVec.toNat (List.take ua_out mclr2)))
    (hua_m3 : ua ≤ mclr3.length) (hua_tmp : ua ≤ tmp.length)
    (heq_tmp : ∀ j, j < ua → mclr3[j]?.getD 0#32 = tmp[j]?.getD 0#32)
    (hlhs_lt : lhs_rep.toNat < 2 * cur_vars) :
    (lhs_rep ^^^ flip_neg).toNat < 2 * cur_vars ∧
    ∀ α, CNF.Sat α (cnfOfClauses F_cur) →
      evalLitVal α (lhs_rep ^^^ flip_neg).toNat =
        xorEvalList α (List.map BitVec.toNat (List.take ua tmp)) := by
  refine ⟨mh_xorMatch_lit_xor_flip_lt hlhs_lt hf, fun α hα => ?_⟩
  have htake : List.take ua mclr3 = List.take ua tmp := by
    apply List.ext_getElem (by simp; omega)
    intro j hj1 hj2
    have hju : j < ua := by simp only [List.length_take] at hj1; omega
    have hq := heq_tmp j hju
    simp only [List.getElem_take] at hj1 hj2 ⊢
    rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega),
      Option.getD_some, Option.getD_some] at hq
    exact hq
  have hdd := hdedup α
  simp only [Nat.sub_self, List.take_zero, List.append_nil, htake] at hdd
  have hp := xorEvalList_perm α (hperm.map BitVec.toNat)
  have h1 := hl1 α hα; have hx := hxor α hα; have heql := litEquiv_eval hα heq_lhs
  rw [mh_xorMatch_evalLitVal_xor_flip α hf, ← heql, hx, ← h1, ← hp, ← hdd]
  cases (flip_neg == 1#32) <;>
    cases xorEvalList α (List.map BitVec.toNat (List.take ua tmp)) <;> rfl

end LeanQbe.T.Examples.Kissat.Proofs.Congruence
