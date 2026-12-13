/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Definition.kissat_def_kitten_backtrack
public import LeanQbe.T.Examples.Kissat.Src.Definition
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Definition.Fa1Basic
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalcExt.SubExpr
import LeanQbe.T.Logic.ControlComb

/-!
# FrameCalc WP Proof of `kissat_def_kitten_backtrack`
(`Proofs.Definition.kissat_def_kitten_backtrack`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Definition

open LeanQbe.T
open LeanQbe.T.FC LeanQbe.T.FC.Ext
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Definition
open LeanQbe.T.Examples.Kissat.Src.Definition

private def BtKeep (scr0 : List (BitVec 32)) (mv : Nat) (scr : List (BitVec 32)) : Prop :=
  scr.length = scr0.length ∧
  ∀ idx < scr0.length,
    (idx < 4195 ∨ (4199 ≤ idx ∧ idx < 4202) ∨ (4203 ≤ idx ∧ idx < 4224) ∨
      (4224 + 2 * mv ≤ idx ∧ idx < 4224 + 9 * mv) ∨ 4224 + 11 * mv ≤ idx) →
    scr[idx]? = scr0[idx]?

private theorem btKeep_eq_hdr {scr0 scra scr' : List (BitVec 32)} {mv idx : Nat}
    {val : BitVec 32} (heq : scr' = scra.set idx val)
    (hidx : (4195 ≤ idx ∧ idx < 4199) ∨ idx = 16808 / 4 ∨
      idx = 16788 / 4 ∨ idx = 16780 / 4 ∨ idx = 16784 / 4 ∨ idx = 16792 / 4)
    (hk : BtKeep scr0 mv scra) :
    BtKeep scr0 mv scr' :=
  heq ▸ ⟨by simp [hk.1], fun i hi hor => by
    rw [List.getElem?_set_ne
      (by rcases hidx with ⟨h1, h2⟩ | rfl | rfl | rfl | rfl | rfl <;> omega)]
    exact hk.2 i hi hor⟩

private theorem btKeep_eq_arr {scr0 scra scr' : List (BitVec 32)} {mv : BitVec 32} {k : Nat}
    {x val : BitVec 32}
    (heq : scr' = scra.set (4224#32 + BitVec.ofNat 32 k * mv + x).toNat val)
    (hmv : mv.toNat ≤ 8192) (hk_bd : k = 0 ∨ k = 1 ∨ k = 9)
    (hx : k = 9 → x.toNat < 2 * mv.toNat) (hx1 : k ≠ 9 → x.toNat < mv.toNat)
    (hk : BtKeep scr0 mv.toNat scra) :
    BtKeep scr0 mv.toNat scr' := by
  refine heq ▸ ⟨by simp [hk.1], fun i hi hor => ?_⟩
  have hne : (4224#32 + BitVec.ofNat 32 k * mv + x).toNat ≠ i := by
    have hx_bd : x.toNat < 2 * mv.toNat := by
      rcases hk_bd with rfl | rfl | rfl
      · have := hx1 (by decide); omega
      · have := hx1 (by decide); omega
      · exact hx rfl
    rw [fa1_k6_off_add mv x hmv (by rcases hk_bd with rfl | rfl | rfl <;> decide) (by omega)]
    rcases hk_bd with rfl | rfl | rfl
    · have := hx1 (by decide); omega
    · have := hx1 (by decide); omega
    · have := hx rfl; omega
  rw [List.getElem?_set_ne hne]
  exact hk.2 i hi hor

private theorem btKeep_eq_v {scr0 scra scr' : List (BitVec 32)} {mv x val : BitVec 32}
    (heq : scr' = scra.set (4224#32 + x).toNat val) (hmv : mv.toNat ≤ 8192)
    (hx : x.toNat < mv.toNat) (hk : BtKeep scr0 mv.toNat scra) :
    BtKeep scr0 mv.toNat scr' := by
  have heq' : scr' = scra.set (4224#32 + BitVec.ofNat 32 0 * mv + x).toNat val := by
    simpa using heq
  exact btKeep_eq_arr heq' hmv (k := 0) (Or.inl rfl) (fun h => absurd h (by decide))
    (fun _ => hx) hk

private theorem btKeep_eq_rsn {scr0 scra scr' : List (BitVec 32)} {mv x val : BitVec 32}
    (heq : scr' = scra.set (4224#32 + mv + x).toNat val) (hmv : mv.toNat ≤ 8192)
    (hx : x.toNat < mv.toNat) (hk : BtKeep scr0 mv.toNat scra) :
    BtKeep scr0 mv.toNat scr' := by
  have heq' : scr' = scra.set (4224#32 + BitVec.ofNat 32 1 * mv + x).toNat val := by
    simpa using heq
  exact btKeep_eq_arr heq' hmv (k := 1) (Or.inr (Or.inl rfl))
    (fun h => absurd h (by decide)) (fun _ => hx) hk

private structure BtSem (scr0 : List (BitVec 32)) (mv target_lvl : BitVec 32)
    (te : Nat) (scr : List (BitVec 32)) : Prop where
  ok : DefK6ClausesOk scr0 → DefK6TrailOk scr0 →
    te ≤ (scr0[fkhTrlEnd]?.getD 0#32).toNat ∧
    (∀ i, te ≤ i → i < (scr0[fkhTrlEnd]?.getD 0#32).toNat →
      target_lvl.toNat <
        (scr0[4224 + (scr0[4224 + 5 * mv.toNat + i]?.getD 0#32).toNat / 2]?.getD 0#32).toNat) ∧
    (∀ i, te ≤ i → i < (scr0[fkhTrlEnd]?.getD 0#32).toNat →
      let l := (scr0[4224 + 5 * mv.toNat + i]?.getD 0#32).toNat
      scr[4224 + l / 2]?.getD 0#32 = 0#32 ∧
      scr[4224 + mv.toNat + l / 2]?.getD 0#32 = 0xFFFFFFFF#32 ∧
      scr[4224 + 9 * mv.toNat + l]?.getD 0#32 = 0#32 ∧
      scr[4224 + 9 * mv.toNat + (l ^^^ 1)]?.getD 0#32 = 0#32) ∧
    (∀ v < (scr0[fkhNv]?.getD 0#32).toNat,
      (∀ i, te ≤ i → i < (scr0[fkhTrlEnd]?.getD 0#32).toNat →
        (scr0[4224 + 5 * mv.toNat + i]?.getD 0#32).toNat / 2 ≠ v) →
      scr[4224 + v]? = scr0[4224 + v]? ∧
      scr[4224 + mv.toNat + v]? = scr0[4224 + mv.toNat + v]? ∧
      scr[4224 + 9 * mv.toNat + 2 * v]? = scr0[4224 + 9 * mv.toNat + 2 * v]? ∧
      scr[4224 + 9 * mv.toNat + (2 * v + 1)]? = scr0[4224 + 9 * mv.toNat + (2 * v + 1)]?)

private structure BtStop (scr0 : List (BitVec 32)) (mv target_lvl : BitVec 32)
    (te : Nat) : Prop where
  stop : DefK6ClausesOk scr0 → DefK6TrailOk scr0 → 0 < te →
    (scr0[4224 + (scr0[4224 + 5 * mv.toNat + (te - 1)]?.getD 0#32).toNat / 2]?.getD 0#32).toNat ≤
      target_lvl.toNat

private theorem btSem_set_hdr {scr0 scra scr' : List (BitVec 32)} {mv target_lvl : BitVec 32}
    {te idx : Nat} {val : BitVec 32} (heq : scr' = scra.set idx val)
    (hidx : idx < 4224) (hs : BtSem scr0 mv target_lvl te scra) :
    BtSem scr0 mv target_lvl te scr' := ⟨fun hcl htr => by
  have ⟨h1, h2, h3, h4⟩ := hs.ok hcl htr
  subst heq
  refine ⟨h1, h2, fun i hi1 hi2 => ?_, fun v hv hnp => ?_⟩
  · have hc := h3 i hi1 hi2
    dsimp only at hc ⊢
    rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
      List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
    exact hc
  · have hk := h4 v hv hnp
    rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
      List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
    exact hk⟩

private theorem btSem_pop {scr0 scrl scr' : List (BitVec 32)} {mv target_lvl lit : BitVec 32}
    {te : Nat} (hmv_eq : scr0[fkhMaxV]?.getD 0#32 = mv) (hmv_lo : 256 ≤ mv.toNat)
    (hmv_hi : mv.toNat ≤ 8192) (hfit : 4224 + 47 * mv.toNat ≤ scr0.length)
    (hkl : BtKeep scr0 mv.toNat scrl) (hs : BtSem scr0 mv target_lvl te scrl)
    (hte_pos : 0 < te)
    (hlit : lit = scrl[4224 + 5 * mv.toNat + (te - 1)]?.getD 0#32)
    (hgt : target_lvl.toNat < (scrl[4224 + (lit >>> 1#32).toNat]?.getD 0#32).toNat)
    (hscr' : scr' = ((((scrl.set (4224 + 9 * mv.toNat + lit.toNat) 0#32).set
      (4224 + 9 * mv.toNat + (lit ^^^ 1#32).toNat) 0#32).set
      (4224 + (lit >>> 1#32).toNat) 0#32).set
      (4224 + mv.toNat + (lit >>> 1#32).toNat) 0xFFFFFFFF#32).set fkhUnass
      (scrl[fkhUnass]?.getD 0#32 + 1#32)) :
    BtSem scr0 mv target_lvl (te - 1) scr' := ⟨fun hcl htr => by
  have ⟨hte_le, hpop, hclr, hkpt⟩ := hs.ok hcl htr
  have hte_nv := htr.1
  have hnv_mv := hcl.1
  rw [hmv_eq] at hnv_mv
  have hll : scrl.length = scr0.length := hkl.1
  have htrl_eq : scrl[4224 + 5 * mv.toNat + (te - 1)]? = scr0[4224 + 5 * mv.toNat + (te - 1)]? :=
    hkl.2 _ (by omega) (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))))
  have hlit0 : lit = scr0[4224 + 5 * mv.toNat + (te - 1)]?.getD 0#32 := by rw [hlit, htrl_eq]
  have hlit_lt : lit.toNat < 2 * (scr0[fkhNv]?.getD 0#32).toNat := by
    rw [hlit0]; have h1 := (htr.2.2.2.2.2.1 (te - 1) (by omega)).1; rw [hmv_eq] at h1; exact h1
  have hv_eq : (lit >>> 1#32).toNat = lit.toNat / 2 := fa1_bv32_lshr1 lit
  have hxor_eq : (lit ^^^ 1#32).toNat = lit.toNat ^^^ 1 := by
    rw [fa1_bv32_xor1_toNat, fa1_nat_xor1_eq]
  have hnot_pop : ∀ i, te ≤ i → i < (scr0[fkhTrlEnd]?.getD 0#32).toNat →
      (scr0[4224 + 5 * mv.toNat + i]?.getD 0#32).toNat / 2 ≠ lit.toNat / 2 :=
      fun i hi1 hi2 heq => by
    have hnd := (htr.2.2.2.2.2.2.1 (te - 1) i (by omega) hi2).1
    rw [hmv_eq, ← hlit0] at hnd; exact hnd heq.symm
  have hlvl_same : scrl[4224 + lit.toNat / 2]? = scr0[4224 + lit.toNat / 2]? :=
    (hkpt (lit.toNat / 2) (by omega) hnot_pop).1
  have hgt0 : target_lvl.toNat < (scr0[4224 + lit.toNat / 2]?.getD 0#32).toNat := by
    rw [hv_eq, hlvl_same] at hgt; exact hgt
  have hne_l_xor : lit.toNat ≠ lit.toNat ^^^ 1 := by
    have := fa1_nat_xor1_eq lit.toNat; omega
  have hxor_lt : lit.toNat ^^^ 1 < 2 * mv.toNat := by
    have := fa1_nat_xor1_lt hlit_lt; omega
  refine ⟨by omega, fun i hi1 hi2 => ?_, fun i hi1 hi2 => ?_, fun v hv hnp => ?_⟩
  · by_cases heq : i = te - 1
    · subst heq; rw [← hlit0]; exact hgt0
    · exact hpop i (by omega) hi2
  · subst hscr'
    by_cases heq : i = te - 1
    · subst heq; dsimp only; rw [← hlit0]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [List.getElem?_set_ne (by unfold fkhUnass; omega), List.getElem?_set_ne (by omega),
          hv_eq, List.getElem?_set_self (by simp [hll]; omega), Option.getD_some]
      · rw [List.getElem?_set_ne (by unfold fkhUnass; omega), hv_eq,
          List.getElem?_set_self (by simp [hll]; omega), Option.getD_some]
      · rw [List.getElem?_set_ne (by unfold fkhUnass; omega), List.getElem?_set_ne (by omega),
          List.getElem?_set_ne (by omega), hxor_eq, List.getElem?_set_ne (by omega),
          List.getElem?_set_self (by simp [hll]; omega), Option.getD_some]
      · rw [List.getElem?_set_ne (by unfold fkhUnass; omega), List.getElem?_set_ne (by omega),
          List.getElem?_set_ne (by omega), hxor_eq,
          List.getElem?_set_self (by simp [hll]; omega), Option.getD_some]
    · have hi_ge : te ≤ i := by omega
      have hne_v := hnot_pop i hi_ge hi2
      have hli_lt : (scr0[4224 + 5 * mv.toNat + i]?.getD 0#32).toNat <
          2 * (scr0[fkhNv]?.getD 0#32).toNat := by
        have h1 := (htr.2.2.2.2.2.1 i hi2).1; rw [hmv_eq] at h1; exact h1
      have hne_li1 : (scr0[4224 + 5 * mv.toNat + i]?.getD 0#32).toNat ≠ lit.toNat := fun h =>
        hne_v (congrArg (· / 2) h)
      have hne_li2 : (scr0[4224 + 5 * mv.toNat + i]?.getD 0#32).toNat ≠ lit.toNat ^^^ 1 := fun h =>
        hne_v (by rw [h, fa1_nat_xor1_div2])
      have hne_lx1 : (scr0[4224 + 5 * mv.toNat + i]?.getD 0#32).toNat ^^^ 1 ≠ lit.toNat := fun h =>
        hne_v (by rw [← fa1_nat_xor1_div2, h])
      have hne_lx2 : (scr0[4224 + 5 * mv.toNat + i]?.getD 0#32).toNat ^^^ 1 ≠ lit.toNat ^^^ 1 :=
        fun h => hne_v (by rw [← fa1_nat_xor1_div2, h, fa1_nat_xor1_div2])
      have hc := hclr i hi_ge hi2
      dsimp only at hc ⊢
      rw [hv_eq, hxor_eq]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [List.getElem?_set_ne (by unfold fkhUnass; omega), List.getElem?_set_ne (by omega),
          List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
          List.getElem?_set_ne (by omega)]; exact hc.1
      · rw [List.getElem?_set_ne (by unfold fkhUnass; omega), List.getElem?_set_ne (by omega),
          List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
          List.getElem?_set_ne (by omega)]; exact hc.2.1
      · rw [List.getElem?_set_ne (by unfold fkhUnass; omega), List.getElem?_set_ne (by omega),
          List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
          List.getElem?_set_ne (by omega)]; exact hc.2.2.1
      · rw [List.getElem?_set_ne (by unfold fkhUnass; omega), List.getElem?_set_ne (by omega),
          List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
          List.getElem?_set_ne (by omega)]; exact hc.2.2.2
  · subst hscr'
    have hne_v : lit.toNat / 2 ≠ v := by
      have h1 := hnp (te - 1) (Nat.le_refl _) (by omega); rwa [← hlit0] at h1
    have hxk := hkpt v hv fun i hi1 hi2 => hnp i (by omega) hi2
    rw [hv_eq, hxor_eq]
    have hne1 : 2 * v ≠ lit.toNat := by omega
    have hne2 : 2 * v ≠ lit.toNat ^^^ 1 := fun h => hne_v (by rw [← fa1_nat_xor1_div2, ← h]; omega)
    have hne3 : 2 * v + 1 ≠ lit.toNat := by omega
    have hne4 : 2 * v + 1 ≠ lit.toNat ^^^ 1 := fun h =>
      hne_v (by rw [← fa1_nat_xor1_div2, ← h]; omega)
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [List.getElem?_set_ne (by unfold fkhUnass; omega), List.getElem?_set_ne (by omega),
        List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
        List.getElem?_set_ne (by omega)]; exact hxk.1
    · rw [List.getElem?_set_ne (by unfold fkhUnass; omega), List.getElem?_set_ne (by omega),
        List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
        List.getElem?_set_ne (by omega)]; exact hxk.2.1
    · rw [List.getElem?_set_ne (by unfold fkhUnass; omega), List.getElem?_set_ne (by omega),
        List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
        List.getElem?_set_ne (by omega)]; exact hxk.2.2.1
    · rw [List.getElem?_set_ne (by unfold fkhUnass; omega), List.getElem?_set_ne (by omega),
        List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
        List.getElem?_set_ne (by omega)]; exact hxk.2.2.2⟩

private theorem bt_mk_post {scr scrf : List (BitVec 32)} {mv target_lvl te : BitVec 32}
    (hmv_eq : scr[fkhMaxV]?.getD 0#32 = mv) (hok : FidK6BufOk scr)
    (hbf : BtKeep scr mv.toNat scrf) (hsf : BtSem scr mv target_lvl te.toNat scrf)
    (hstop : BtStop scr mv target_lvl te.toNat)
    (hlvl : scrf[fkhLvl]?.getD 0#32 = target_lvl)
    (hte : (scrf[fkhTrlEnd]?.getD 0#32).toNat = te.toNat) :
    DefK6BtPost scr target_lvl scrf := by
  intro hcl htr htgt
  have ⟨hle_t, hpop_t, hclr_t, hkpt_t⟩ := hsf.ok hcl htr
  exact dk6_bt_finish_ok hok hcl htr htgt hle_t
    (by simpa only [hmv_eq] using hpop_t) (by simpa only [hmv_eq] using hstop.stop hcl htr)
    hbf.1 (fun idx hi hor => by rw [hmv_eq] at hor; exact hbf.2 idx hi hor)
    hlvl hte (by simpa only [hmv_eq] using hclr_t) (by simpa only [hmv_eq] using hkpt_t)

private theorem bt_stop_of_ge_nv {scr scrl : List (BitVec 32)} {mv nv target_lvl te : BitVec 32}
    (hmv_eq : scr[fkhMaxV]?.getD 0#32 = mv) (hnv_eq : scr[fkhNv]?.getD 0#32 = nv)
    (hmv_hi : mv.toNat ≤ 8192) (hfit : 4224 + 47 * mv.toNat ≤ scr.length)
    (hte_le : te.toNat ≤ mv.toNat) (hkl : BtKeep scr mv.toNat scrl)
    (hsl : BtSem scr mv target_lvl te.toNat scrl)
    (hge : ∀ (hidx : (2 ^ 32 - 1 % 2 ^ 32 +
        (4224 + 5 % 2 ^ 32 * mv.toNat + te.toNat)) % 2 ^ 32 < scrl.length),
      nv.toNat ≤ (scrl[(2 ^ 32 - 1 % 2 ^ 32 +
        (4224 + 5 % 2 ^ 32 * mv.toNat + te.toNat)) % 2 ^ 32]'hidx >>> 1#32).toNat) :
    BtStop scr mv target_lvl te.toNat := ⟨fun hcl htr hpos => by
  have hte_le_t := (hsl.ok hcl htr).1
  have hll : scrl.length = scr.length := hkl.1
  have hidx : (2 ^ 32 - 1 % 2 ^ 32 + (4224 + 5 % 2 ^ 32 * mv.toNat + te.toNat)) % 2 ^ 32 =
      4224 + 5 * mv.toNat + (te.toNat - 1) := by omega
  have hge_nv := hge (by rw [hll, hidx]; omega)
  have htrl_eq : scrl[4224 + 5 * mv.toNat + (te.toNat - 1)]? =
      scr[4224 + 5 * mv.toNat + (te.toNat - 1)]? :=
    hkl.2 _ (by omega) (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))))
  have hget : scrl[(2 ^ 32 - 1 % 2 ^ 32 + (4224 + 5 % 2 ^ 32 * mv.toNat + te.toNat)) % 2 ^ 32]'(by
      rw [hll, hidx]; omega) = scr[4224 + 5 * mv.toNat + (te.toNat - 1)]?.getD 0#32 := by
    rw [← Option.some_inj, ← List.getElem?_eq_getElem, hidx, htrl_eq,
      List.getElem?_eq_getElem (by omega), Option.getD_some]
  rw [hget, fa1_bv32_lshr1] at hge_nv
  have hli := (htr.2.2.2.2.2.1 (te.toNat - 1) (by omega)).1
  rw [hmv_eq, hnv_eq] at hli; omega⟩

private theorem bt_stop_of_le_lvl {scr scrl : List (BitVec 32)} {mv target_lvl te : BitVec 32}
    (hmv_eq : scr[fkhMaxV]?.getD 0#32 = mv) (hmv_hi : mv.toNat ≤ 8192)
    (hfit : 4224 + 47 * mv.toNat ≤ scr.length) (hte_le : te.toNat ≤ mv.toNat)
    (hkl : BtKeep scr mv.toNat scrl) (hsl : BtSem scr mv target_lvl te.toNat scrl)
    (hle : ∀ (h1 : (2 ^ 32 - 1 % 2 ^ 32 +
        (4224 + 5 % 2 ^ 32 * mv.toNat + te.toNat)) % 2 ^ 32 < scrl.length)
      (h2 : (4224 + (scrl[(2 ^ 32 - 1 % 2 ^ 32 +
        (4224 + 5 % 2 ^ 32 * mv.toNat + te.toNat)) % 2 ^ 32]'h1 >>> 1#32).toNat) % 2 ^ 32 <
        scrl.length),
      (scrl[(4224 + (scrl[(2 ^ 32 - 1 % 2 ^ 32 +
        (4224 + 5 % 2 ^ 32 * mv.toNat + te.toNat)) % 2 ^ 32]'h1 >>>
          1#32).toNat) % 2 ^ 32]'h2).toNat ≤
        target_lvl.toNat) :
    BtStop scr mv target_lvl te.toNat := ⟨fun hcl htr hpos => by
  have hte_le_t := (hsl.ok hcl htr).1
  have hll : scrl.length = scr.length := hkl.1
  have hidx_tr : (2 ^ 32 - 1 % 2 ^ 32 + (4224 + 5 % 2 ^ 32 * mv.toNat + te.toNat)) % 2 ^ 32 =
      4224 + 5 * mv.toNat + (te.toNat - 1) := by omega
  have htrl_eq : scrl[4224 + 5 * mv.toNat + (te.toNat - 1)]? =
      scr[4224 + 5 * mv.toNat + (te.toNat - 1)]? :=
    hkl.2 _ (by omega) (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))))
  have hget_l : scrl[(2 ^ 32 - 1 % 2 ^ 32 + (4224 + 5 % 2 ^ 32 * mv.toNat + te.toNat)) % 2 ^ 32]'(by
      rw [hll, hidx_tr]; omega) = scr[4224 + 5 * mv.toNat + (te.toNat - 1)]?.getD 0#32 := by
    rw [← Option.some_inj, ← List.getElem?_eq_getElem, hidx_tr, htrl_eq,
      List.getElem?_eq_getElem (by omega), Option.getD_some]
  have hli : (scr[4224 + 5 * mv.toNat + (te.toNat - 1)]?.getD 0#32).toNat <
      2 * (scr[fkhNv]?.getD 0#32).toNat := by
    have h1 := (htr.2.2.2.2.2.1 (te.toNat - 1) (by omega)).1; rw [hmv_eq] at h1; exact h1
  have hnv_mv := hcl.1; rw [hmv_eq] at hnv_mv
  have hle_raw := hle (by rw [hll, hidx_tr]; omega)
    (by rw [hget_l, fa1_bv32_lshr1, Nat.mod_eq_of_lt (by omega), hll]; omega)
  have hnot_p : ∀ i, te.toNat ≤ i → i < (scr[fkhTrlEnd]?.getD 0#32).toNat →
      (scr[4224 + 5 * mv.toNat + i]?.getD 0#32).toNat / 2 ≠
        (scr[4224 + 5 * mv.toNat + (te.toNat - 1)]?.getD 0#32).toNat / 2 :=
    fun i hi1 hi2 heq => by
      have hnd := (htr.2.2.2.2.2.2.1 (te.toNat - 1) i (by omega) hi2).1
      rw [hmv_eq] at hnd; exact hnd heq.symm
  have hlv_eq : scrl[4224 + (scr[4224 + 5 * mv.toNat + (te.toNat - 1)]?.getD 0#32).toNat / 2]? =
      scr[4224 + (scr[4224 + 5 * mv.toNat + (te.toNat - 1)]?.getD 0#32).toNat / 2]? :=
    ((hsl.ok hcl htr).2.2.2 _ (by omega) hnot_p).1
  have hget_lv : scrl[(4224 + (scrl[(2 ^ 32 - 1 % 2 ^ 32 +
      (4224 + 5 % 2 ^ 32 * mv.toNat + te.toNat)) % 2 ^ 32]'(by rw [hll, hidx_tr]; omega) >>>
      1#32).toNat) % 2 ^ 32]'(by
        rw [hget_l, fa1_bv32_lshr1, Nat.mod_eq_of_lt (by omega), hll]; omega) =
      scr[4224 + (scr[4224 + 5 * mv.toNat + (te.toNat - 1)]?.getD 0#32).toNat / 2]?.getD 0#32 := by
    rw [← Option.some_inj, ← List.getElem?_eq_getElem, hget_l, fa1_bv32_lshr1,
      Nat.mod_eq_of_lt (by omega), hlv_eq, List.getElem?_eq_getElem (by omega), Option.getD_some]
  rw [hget_lv] at hle_raw; exact hle_raw⟩

private def BtJoinInv (h : FullHdr) (hp : BitVec 64) (R : Mem 64 → Prop)
    (scr : List (BitVec 32)) (mv target_lvl : BitVec 32) (te_n : Nat) : Mem 64 → Prop :=
  fun m' =>
    ∃ scr' : List (BitVec 32), BtKeep scr mv.toNat scr' ∧
      BtSem scr mv target_lvl te_n scr' ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr' ⋆ R) m'

private c0_subexpr_slice! btPrologueSub from kissat_def_kitten_backtrack_body at []
  cut [cont at [to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_group]]

private c0_subexpr! btLoopStepSub from kissat_def_kitten_backtrack_body
  at [to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_group, body 0, to_group, entry, body 0]

private theorem bt_prologue_wp {Γ : Env} {Q : Post []} {X : XPost}
    {hp : BitVec 64} {target_lvl : BitVec 32} {h : FullHdr}
    {scr : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    {cont : Val i64 → Val i32 → Val i32 → Val i32 → Val i32 → Val i32 → Val i32 →
      Val i32 → Expr Val Cont []}
    (hok : FidK6BufOk scr)
    (hm : (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr ⋆ R) m)
    (hQ : ∀ (scr' : List (BitVec 32)) (m' : Mem 64),
      scr'.length = scr.length →
      (∀ idx < scr.length,
        (idx < 4195 ∨ (4199 ≤ idx ∧ idx < 4202) ∨ (4203 ≤ idx ∧ idx < 4224) ∨
          (4224 + 2 * (scr[fkhMaxV]?.getD 0#32).toNat ≤ idx ∧
            idx < 4224 + 9 * (scr[fkhMaxV]?.getD 0#32).toNat) ∨
          4224 + 11 * (scr[fkhMaxV]?.getD 0#32).toNat ≤ idx) →
        scr'[idx]? = scr[idx]?) →
      DefK6BtPost scr target_lvl scr' →
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr' ⋆ R) m' → Q () m')
    (hCont : ∀ (mv nv te_init : BitVec 32),
      scr[fkhMaxV]?.getD 0#32 = mv →
      scr[fkhNv]?.getD 0#32 = nv →
      scr[fkhTrlEnd]?.getD 0#32 = te_init →
      256 ≤ mv.toNat → mv.toNat ≤ 8192 → nv.toNat ≤ mv.toNat →
      4224 + 47 * mv.toNat + (scr[fkhAcap]?.getD 0#32).toNat ≤ scr.length →
      wp Γ Q X (cont h.scratch_buf mv nv (4224#32 + mv) (4224#32 + 4#32 * mv)
        (4224#32 + 5#32 * mv) (4224#32 + 9#32 * mv) te_init) m) :
    wp Γ Q X (btPrologueSub hp cont) m := by
  have hmv_lo : 256 ≤ (scr[fkhMaxV]?.getD 0#32).toNat := fidK6BufOk_mv_lo hok
  have hmv_hi : (scr[fkhMaxV]?.getD 0#32).toNat ≤ 8192 := fidK6BufOk_mv_hi hok
  have hfit : 4224 + 47 * (scr[fkhMaxV]?.getD 0#32).toNat + (scr[fkhAcap]?.getD 0#32).toNat ≤
      scr.length := fidK6BufOk_fit hok
  have h4214 : 4214 < scr.length := by unfold fkhMaxV at *; omega
  have h4192 : 4192 < scr.length := by omega
  have h4197 : 4197 < scr.length := by omega
  generalize hmv_def : scr[4214]'h4214 = mv
  generalize hnv_def : scr[4192]'h4192 = nv
  generalize hte_def : scr[4197]'h4197 = te_init
  have hmv_eq : scr[fkhMaxV]?.getD 0#32 = mv := by
    unfold fkhMaxV; rw [List.getElem?_eq_getElem h4214, Option.getD_some, hmv_def]
  have hnv_eq : scr[fkhNv]?.getD 0#32 = nv := by
    unfold fkhNv; rw [List.getElem?_eq_getElem h4192, Option.getD_some, hnv_def]
  have hte_eq : scr[fkhTrlEnd]?.getD 0#32 = te_init := by
    unfold fkhTrlEnd; rw [List.getElem?_eq_getElem h4197, Option.getD_some, hte_def]
  rw [hmv_eq] at hmv_lo hmv_hi hfit
  unfold btPrologueSub
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hgt : mv.toNat < nv.toNat := by
          have h1 : scr[16856 / 4].toNat < scr[16768 / 4].toNat := by assumption
          change (scr[4214]'h4214).toNat < (scr[4192]'h4192).toNat at h1
          rwa [hmv_def, hnv_def] at h1
        exact hQ scr m rfl (fun _ _ _ => rfl)
          (fun hcl _ _ => by have := hcl.1; rw [hmv_eq, hnv_eq] at this; omega) hm
    · ftactic =>
        have hnv_le : nv.toNat ≤ mv.toNat := by
          have hnot : ¬ scr[16856 / 4].toNat < scr[16768 / 4].toNat := by assumption
          change ¬ (scr[4214]'h4214).toNat < (scr[4192]'h4192).toNat at hnot
          rw [hmv_def, hnv_def] at hnot; omega
        dsimp only
        have hc := hCont mv nv te_init hmv_eq hnv_eq hte_eq hmv_lo hmv_hi hnv_le hfit
        rw [← hmv_def, ← hnv_def, ← hte_def] at hc
        exact hc

private theorem bt_loop_step_wp {Γ : Env} {Q : Post []} {X : XPost}
    {hp : BitVec 64} {h : FullHdr} {R : Mem 64 → Prop}
    {scr scrl : List (BitVec 32)} {mv nv target_lvl te : BitVec 32}
    {Je Lt : Cont [i32]} {ml : Mem 64}
    (hmv_eq : scr[fkhMaxV]?.getD 0#32 = mv)
    (hnv_eq : scr[fkhNv]?.getD 0#32 = nv)
    (hmv_lo : 256 ≤ mv.toNat) (hmv_hi : mv.toNat ≤ 8192) (hnv_le : nv.toNat ≤ mv.toNat)
    (hfit : 4224 + 47 * mv.toNat ≤ scr.length)
    (hte_le : te.toNat ≤ mv.toNat)
    (hkl : BtKeep scr mv.toNat scrl)
    (hsl : BtSem scr mv target_lvl te.toNat scrl)
    (hml : (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scrl ⋆ R) ml)
    (hJe : ∀ x me, (∃ scre : List (BitVec 32), BtKeep scr mv.toNat scre ∧
      BtSem scr mv target_lvl x.1.toNat scre ∧ BtStop scr mv target_lvl x.1.toNat ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scre ⋆ R) me) → Je x me)
    (hLt : ∀ r' (x : Tup Val [i32]) ml, r' < te.toNat →
      (∃ scrl : List (BitVec 32), x.1.toNat ≤ mv.toNat ∧
        r' = x.1.toNat ∧ BtKeep scr mv.toNat scrl ∧
        BtSem scr mv target_lvl x.1.toNat scrl ∧
        (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scrl ⋆ R) ml) → Lt x ml) :
    wp Γ Q X (btLoopStepSub target_lvl h.scratch_buf nv (4224#32 + mv) (4224#32 + 4#32 * mv)
      (4224#32 + 5#32 * mv) (4224#32 + 9#32 * mv) (Je, ()) (Lt, ()) te) ml := by
  have hll : scrl.length = scr.length := hkl.1
  unfold btLoopStepSub
  sym =>
    fsteps_nogrp
    · ftactic =>
        exact ⟨scrl, hkl, hsl,
          bt_stop_of_ge_nv hmv_eq hnv_eq hmv_hi hfit hte_le hkl hsl
            (fun _ => by assumption), hml⟩
    · ftactic =>
        exact ⟨scrl, hkl, hsl,
          bt_stop_of_le_lvl hmv_eq hmv_hi hfit hte_le hkl hsl
            (fun _ _ => by assumption), hml⟩
    · ftactic =>
        have hte_pos : 0 < te.toNat := by assumption
        have hte1 : (te - 1#32).toNat = te.toNat - 1 := fa1_bv32_sub1 hte_pos
        have htr0 : (4224#32 + 5#32 * mv + te).toNat =
            4224 + 5 * mv.toNat + te.toNat :=
          fa1_k6_off_add mv te (k := 5) hmv_hi (by decide) (by omega)
        have htr_n : (4224#32 + 5#32 * mv + te - 1#32).toNat =
            4224 + 5 * mv.toNat + te.toNat - 1 := by
          rw [fa1_bv32_sub1 (by omega), htr0]
        have htr_lt : (4224#32 + 5#32 * mv + te - 1#32).toNat < scrl.length := by
          rw [hll, htr_n]; omega
        generalize hlit_def : scrl[(4224#32 + 5#32 * mv + te - 1#32).toNat]'htr_lt = lit
        have htr_gd : scrl[4224 + 5 * mv.toNat + (te.toNat - 1)]?.getD 0#32 = lit := by
          rw [List.getElem?_eq_getElem (by rw [hll]; omega), Option.getD_some, ← hlit_def]
          congr 1; omega
        generalize hv_def : (lit >>> (1 : Nat)) = v
        have hv_def32 : lit >>> 1#32 = v := hv_def
        have hv_n : v.toNat = lit.toNat / 2 := by rw [← hv_def32]; exact fa1_bv32_lshr1 lit
        have hidx_tr : (2 ^ 32 - 1 % 2 ^ 32 +
              (4224 + 5 % 2 ^ 32 * mv.toNat + te.toNat)) % 2 ^ 32 =
            (4224#32 + 5#32 * mv + te - 1#32).toNat := by
          rw [htr_n]; omega
        have hget_lit : scrl[(2 ^ 32 - 1 % 2 ^ 32 +
              (4224 + 5 % 2 ^ 32 * mv.toNat + te.toNat)) % 2 ^ 32]'(by
                rw [hidx_tr]; exact htr_lt) = lit := by
          rw [← Option.some_inj,
            ← List.getElem?_eq_getElem (by rw [hidx_tr]; exact htr_lt),
            hidx_tr, List.getElem?_eq_getElem htr_lt, hlit_def]
        have hv_lt : v.toNat < nv.toNat := by
          have hnot : ¬ nv.toNat ≤
              (scrl[(2 ^ 32 - 1 % 2 ^ 32 +
                (4224 + 5 % 2 ^ 32 * mv.toNat + te.toNat)) % 2 ^ 32]'(by
                  rw [hidx_tr]; exact htr_lt) >>>
                1#32).toNat := by assumption
          rw [hget_lit, hv_def32] at hnot; omega
        have hlit_lt : lit.toNat < 2 * mv.toNat := by omega
        have hln_lt : (lit ^^^ 1#32).toNat < 2 * mv.toNat :=
          fa1_bv32_xor1_lt lit hlit_lt
        have hlv_n : (4224#32 + v).toNat = 4224 + v.toNat := by
          have := fa1_k6_off_add mv v (k := 0) hmv_hi (by decide) (by omega)
          simpa using this
        have hrs_n : (4224#32 + mv + v).toNat =
            4224 + mv.toNat + v.toNat := by
          have := fa1_k6_off_add mv v (k := 1) hmv_hi (by decide) (by omega)
          simpa using this
        have hv0_n : (4224#32 + 9#32 * mv + lit).toNat =
            4224 + 9 * mv.toNat + lit.toNat :=
          fa1_k6_off_add mv lit (k := 9) hmv_hi (by decide) (by omega)
        have hv1_n : (4224#32 + 9#32 * mv + (lit ^^^ 1#32)).toNat =
            4224 + 9 * mv.toNat + (lit ^^^ 1#32).toNat :=
          fa1_k6_off_add mv (lit ^^^ 1#32) (k := 9)
            hmv_hi (by decide) (by omega)
        have hlv_lt : (4224#32 + (scrl[(4224#32 + 5#32 * mv + te - 1#32).toNat]'htr_lt >>>
            1#32)).toNat < scrl.length := by
          rw [hlit_def, hv_def32, hll, hlv_n]; omega
        have hrs_lt : (4224#32 + mv + (scrl[(4224#32 + 5#32 * mv + te - 1#32).toNat]'htr_lt >>>
            1#32)).toNat < scrl.length := by
          rw [hlit_def, hv_def32, hll, hrs_n]; omega
        have hv0_lt : (4224#32 + 9#32 * mv +
            scrl[(4224#32 + 5#32 * mv + te - 1#32).toNat]'htr_lt).toNat < scrl.length := by
          rw [hlit_def, hll, hv0_n]; omega
        have hv1_lt : (4224#32 + 9#32 * mv +
            (scrl[(4224#32 + 5#32 * mv + te - 1#32).toNat]'htr_lt ^^^ 1#32)).toNat <
            scrl.length := by
          rw [hlit_def, hll, hv1_n]; omega
        have h4202_lt : 16808 / 4 < scrl.length := by rw [hll]; omega
        have hqsv_n : (4224#32 + 4#32 * mv + v).toNat =
            4224 + 4 * mv.toNat + v.toNat :=
          fa1_k6_off_add mv v (k := 4) hmv_hi (by decide) (by omega)
        have hqsv_lt : (4224#32 + 4#32 * mv +
            (scrl[(4224#32 + 5#32 * mv + te - 1#32).toNat]'htr_lt >>> 1#32)).toNat <
            scrl.length := by
          rw [hlit_def, hv_def32, hll, hqsv_n]; omega
        have hqs_ok : ∀ qs : BitVec 32, qs.toNat < nv.toNat →
            (4224#32 + 4#32 * mv + qs).toNat < scrl.length := fun qs hqs => by
          rw [hll, fa1_k6_off_add mv qs (k := 4) hmv_hi (by decide) (by omega)]
          omega
        have hgt_lv :
            target_lvl.toNat < (scrl[4224 + v.toNat]?.getD 0#32).toNat := by
          have hidx_v : (4224 + (scrl[(2 ^ 32 - 1 % 2 ^ 32 +
              (4224 + 5 % 2 ^ 32 * mv.toNat + te.toNat)) % 2 ^ 32]'(by
                rw [hidx_tr]; exact htr_lt) >>> 1#32).toNat) % 2 ^ 32 =
              4224 + v.toNat := by
            rw [hget_lit, hv_def32]
            exact Nat.mod_eq_of_lt (by change 4224 + v.toNat < 2 ^ 32; omega)
          have hnot_le : ¬ (scrl[(4224 + (scrl[(2 ^ 32 - 1 % 2 ^ 32 +
              (4224 + 5 % 2 ^ 32 * mv.toNat + te.toNat)) % 2 ^ 32]'(by
                rw [hidx_tr]; exact htr_lt) >>> 1#32).toNat) % 2 ^ 32]'(by
                rw [hidx_v, hll]; omega)).toNat ≤ target_lvl.toNat := by
            assumption
          have hget_v : scrl[(4224 + (scrl[(2 ^ 32 - 1 % 2 ^ 32 +
              (4224 + 5 % 2 ^ 32 * mv.toNat + te.toNat)) % 2 ^ 32]'(by
                rw [hidx_tr]; exact htr_lt) >>> 1#32).toNat) % 2 ^ 32]'(by
                rw [hidx_v, hll]; omega) = scrl[4224 + v.toNat]?.getD 0#32 := by
            rw [List.getElem?_eq_getElem (by rw [hll]; omega), Option.getD_some]
            congr 1
          rw [hget_v] at hnot_le; omega
        sym =>
          fsteps_nogrp
          ftactic =>
            rename_i _ pk1 hpk1 _ _ _ pk2 hpk2 _ _ _ pk3 hpk3 _ _ _ pk4 hpk4 _ _ _
              pk5 hpk5 _ _
            have hpk1' : pk1 = scrl.set (4224#32 + 9#32 * mv + lit).toNat 0#32 := by
              simpa only [hlit_def] using hpk1
            have hpk2' : pk2 = pk1.set (4224#32 + 9#32 * mv + (lit ^^^ 1#32)).toNat 0#32 := by
              simpa only [hlit_def] using hpk2
            have hpk3' : pk3 = pk2.set (4224#32 + v).toNat 0#32 := by
              simpa only [hlit_def, hv_def, hv_def32] using hpk3
            have hpk4' : pk4 = pk3.set (4224#32 + mv + v).toNat 0xFFFFFFFF#32 := by
              simpa only [hlit_def, hv_def, hv_def32] using hpk4
            have hk5 : BtKeep scr mv.toNat pk5 :=
              btKeep_eq_hdr hpk5
                (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
                (btKeep_eq_rsn hpk4' hmv_hi
                  (Nat.lt_of_lt_of_le hv_lt hnv_le)
                  (btKeep_eq_v hpk3' hmv_hi
                    (Nat.lt_of_lt_of_le hv_lt hnv_le)
                    (btKeep_eq_arr (k := 9) hpk2' hmv_hi
                      (Or.inr (Or.inr rfl)) (fun _ => hln_lt)
                      (fun h => absurd rfl h)
                      (btKeep_eq_arr (k := 9) hpk1' hmv_hi
                        (Or.inr (Or.inr rfl)) (fun _ => hlit_lt)
                        (fun h => absurd rfl h) hkl))))
            have hpk5_eq : pk5 =
                ((((scrl.set (4224 + 9 * mv.toNat + lit.toNat) 0#32).set
                  (4224 + 9 * mv.toNat + (lit ^^^ 1#32).toNat) 0#32).set
                  (4224 + (lit >>> 1#32).toNat) 0#32).set
                  (4224 + mv.toNat + (lit >>> 1#32).toNat) 0xFFFFFFFF#32).set
                  fkhUnass (scrl[fkhUnass]?.getD 0#32 + 1#32) := by
              change pk5 = pk4.set (16792 / 4) (pk4[16792 / 4] + 1#32) at hpk5
              rw [hpk5]
              have h4198_eq : pk4[16792 / 4]'(by
                  rw [hpk4', hpk3', hpk2', hpk1', List.length_set, List.length_set,
                    List.length_set, List.length_set, hll]; omega) =
                  scrl[fkhUnass]?.getD 0#32 := by
                have h1 : pk4[4198]? = scrl[4198]? := by
                  rw [hpk4', hpk3', hpk2', hpk1', hrs_n, hlv_n, hv1_n, hv0_n,
                    List.getElem?_set_ne (by omega),
                    List.getElem?_set_ne (by omega),
                    List.getElem?_set_ne (by omega),
                    List.getElem?_set_ne (by omega)]
                unfold fkhUnass
                rw [← Option.some_inj, ← List.getElem?_eq_getElem, h1,
                  List.getElem?_eq_getElem (by rw [hll]; omega), Option.getD_some]
              rw [h4198_eq, hpk4', hpk3', hpk2', hpk1', hrs_n, hlv_n, hv1_n, hv0_n, ← hv_def32]
              rfl
            have hs5 : BtSem scr mv target_lvl (te.toNat - 1) pk5 :=
              btSem_pop hmv_eq hmv_lo hmv_hi hfit hkl hsl hte_pos htr_gd.symm
                (by rwa [hv_def32]) hpk5_eq
            refine wp_join0 (BtJoinInv h hp R scr mv target_lvl (te.toNat - 1))
              (fun _ m' ⟨scr', hk', hs', hm'⟩ => by
                sym =>
                  fsteps
                  ftactic =>
                    exact hLt (te - 1#32).toNat (te - 1#32, ()) m' (by rw [hte1]; omega)
                      ⟨scr', by rw [hte1]; omega, rfl, hk', by rwa [hte1], hm'⟩)
              (fun Jb1 hJb1 => by
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    refine wp_join0 (BtJoinInv h hp R scr mv target_lvl (te.toNat - 1))
                      (fun _ m' ⟨scr', hk', hs', hm'⟩ => by
                        have h4202' : 4202 < scr'.length := by rw [hk'.1]; omega
                        sym =>
                          fsteps
                          ftactic =>
                            rename_i pk_q hpk_q _ _
                            exact ⟨pk_q,
                              btKeep_eq_hdr hpk_q (Or.inr (Or.inl rfl)) hk',
                              btSem_set_hdr hpk_q (by decide) hs', by framecalc⟩)
                      (fun Jb2 hJb2 => by
                        sym =>
                          fsteps_nogrp
                          · ftactic => exact ⟨pk5, hk5, hs5, by framecalc⟩
                          · ftactic => exact ⟨pk5, hk5, hs5, by framecalc⟩
                          · ftactic => exact ⟨pk5, hk5, hs5, by framecalc⟩))
    · ftactic =>
        have hte0' : te.toNat = 0 := by
          have hnot : ¬ (0 < te.toNat) := by assumption
          omega
        exact ⟨scrl, hkl, hsl, ⟨fun _ _ hpos => by omega⟩, hml⟩

/-- FrameCalc WP soundness proof of `kissat_def_kitten_backtrack` against
`defKittenBacktrackSpec`. -/
public theorem kissat_def_kitten_backtrack_wp (Γ : Env) :
    ∀ a m Q X, defKittenBacktrackSpec a m Q X →
      Func.wp Γ kissat_def_kitten_backtrack_body a m Q X := by
  rintro ⟨hp, target_lvl, ⟨⟩⟩ m Q X ⟨h, scr, R, hok, hm, hQ⟩
  unfold Func.wp
  rw [btPrologueSub_eq]
  refine bt_prologue_wp hok hm hQ ?_
  intro mv nv te_init hmv_eq hnv_eq hte_eq hmv_lo hmv_hi hnv_le hfit
  have hfit0 : 4224 + 47 * mv.toNat ≤ scr.length := by omega
  refine wp_join_state_pure (ts := [i32]) (α := BitVec 32)
    (fun te => (te, ()))
    (fun te => te.toNat ≤ mv.toNat ∧ BtSem scr mv target_lvl te.toNat scr)
    (fun _ te0 ⟨hte0, hsem0⟩ => by
      sym =>
        fsteps_nogrp
        ftactic =>
          refine wp_loop_break_group (brkTs := [i32]) (lpTs := [i32])
            (fun (te, ()) me => ∃ scre : List (BitVec 32), BtKeep scr mv.toNat scre ∧
              BtSem scr mv target_lvl te.toNat scre ∧ BtStop scr mv target_lvl te.toNat ∧
              (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scre ⋆ R) me)
            (fun rem (te, ()) ml => ∃ scrl : List (BitVec 32), te.toNat ≤ mv.toNat ∧
              rem = te.toNat ∧ BtKeep scr mv.toNat scrl ∧
              BtSem scr mv target_lvl te.toNat scrl ∧
              (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scrl ⋆ R) ml)
            (fun _ ⟨te, ⟨⟩⟩ me ⟨scre, hke, hse, hstop, hme⟩ => by
              have hle : scre.length = scr.length := hke.1
              sym =>
                fsteps_nogrp
                ftactic =>
                  refine wp_join0
                    (fun mf => ∃ scrf : List (BitVec 32), BtKeep scr mv.toNat scrf ∧
                      DefK6BtPost scr target_lvl scrf ∧
                      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scrf ⋆ R) mf)
                    (fun _ mf ⟨scrf, hbf, hbtp, hmf⟩ => by
                      sym =>
                        fsteps
                        ftactic =>
                          refine hQ scrf mf hbf.1 (fun idx hi hor => ?_) hbtp hmf
                          rw [hmv_eq] at hor; exact hbf.2 idx hi hor)
                    (fun J0 hJ0 => by
                      sym =>
                        fsteps
                        · ftactic =>
                            rename_i _ pk1 hpk1 _ _ _ pk2 hpk2 _ _ _ pk3 hpk3 _ _
                            have hbf := btKeep_eq_hdr hpk3
                              (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
                              (btKeep_eq_hdr hpk2 (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
                                (btKeep_eq_hdr hpk1 (Or.inr (Or.inr (Or.inl rfl))) hke))
                            have hsf := btSem_set_hdr hpk3 (by decide)
                              (btSem_set_hdr hpk2 (by decide)
                                (btSem_set_hdr hpk1 (by decide) hse))
                            refine ⟨pk3, hbf,
                              bt_mk_post hmv_eq hok hbf hsf hstop ?_ ?_, by framecalc⟩
                            · unfold fkhLvl
                              rw [hpk3, List.getElem?_set_ne (by decide), hpk2,
                                List.getElem?_set_self
                                  (by rw [hpk1, List.length_set, hle]; omega),
                                Option.getD_some]
                            · unfold fkhTrlEnd
                              rw [hpk3, List.getElem?_set_ne (by decide), hpk2,
                                List.getElem?_set_ne (by decide), hpk1,
                                List.getElem?_set_self (by rw [hle]; omega), Option.getD_some]
                        · ftactic =>
                            rename_i _ pk1 hpk1 _ _ _ pk2 hpk2 _ _
                            have hbf := btKeep_eq_hdr hpk2
                              (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
                              (btKeep_eq_hdr hpk1 (Or.inr (Or.inr (Or.inl rfl))) hke)
                            have hsf := btSem_set_hdr hpk2 (by decide)
                              (btSem_set_hdr hpk1 (by decide) hse)
                            refine ⟨pk2, hbf,
                              bt_mk_post hmv_eq hok hbf hsf hstop ?_ ?_, by framecalc⟩
                            · unfold fkhLvl
                              rw [hpk2,
                                List.getElem?_set_self
                                  (by rw [hpk1, List.length_set, hle]; omega),
                                Option.getD_some]
                            · unfold fkhTrlEnd
                              rw [hpk2, List.getElem?_set_ne (by decide), hpk1,
                                List.getElem?_set_self (by rw [hle]; omega),
                                Option.getD_some]))
            (fun Je Lt rem ⟨te, ⟨⟩⟩ ml hJe hLt ⟨scrl, hte_le, hrem, hkl, hsl, hml⟩ => by
              subst hrem
              exact bt_loop_step_wp hmv_eq hnv_eq hmv_lo hmv_hi hnv_le hfit0 hte_le hkl hsl hml
                (fun ⟨t, ⟨⟩⟩ me hex => hJe (t, ()) me hex)
                (fun r' ⟨t, ⟨⟩⟩ ml' hr' hex => hLt r' (t, ()) ml' hr' hex))
            (fun _ Lt _ hLt => by
              sym =>
                fsteps
                ftactic =>
                  exact hLt te0.toNat (te0, ()) m
                    ⟨scr, hte0, rfl, ⟨rfl, fun _ _ _ => rfl⟩, hsem0, hm⟩))
    (fun _ _ => by
      sym =>
        fsteps
        · ftactic =>
            have hgt : mv.toNat < te_init.toNat := by assumption
            refine ⟨Nat.le_refl _, ⟨fun hcl htr => ?_⟩⟩
            have hte_nv := htr.1; have hnv_mv := hcl.1
            rw [hmv_eq] at hnv_mv; rw [hte_eq] at hte_nv; omega
        · ftactic =>
            have hnot : ¬ mv.toNat < te_init.toNat := by assumption
            refine ⟨Nat.le_of_not_lt hnot, ⟨fun _ _ => ?_⟩⟩
            rw [hte_eq]
            exact ⟨Nat.le_refl _, fun _ h1 h2 => by omega, fun _ h1 h2 => by omega,
              fun _ _ _ => ⟨rfl, rfl, rfl, rfl⟩⟩)

end LeanQbe.T.Examples.Kissat.Proofs.Definition
