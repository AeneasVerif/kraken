/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Definition.kissat_def_kitten_add_ticks
public import LeanQbe.T.Examples.Kissat.Spec.Definition.kissat_def_kitten_assign
public import LeanQbe.T.Examples.Kissat.Src.Definition
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Definition.Fa1Basic
import LeanQbe.T.Examples.Kissat.Proofs.Definition.KittenScrOff
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalcExt.SubExpr
import LeanQbe.T.Logic.ControlComb

/-!
# FrameCalc WP Proof of `kissat_def_kitten_assign`
(`Proofs.Definition.kissat_def_kitten_assign`)

Proves `kissat_def_kitten_assign_wp` against `defKittenAssignSpec` and `defKittenAddTicksSpec`,
covering `D7b` level-0 learned unit clause creation and `DefK6Inv` preservation.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Kissat.Proofs.Definition

open LeanQbe.T
open LeanQbe.T.FC LeanQbe.T.FC.Ext
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Definition
open LeanQbe.T.Examples.Kissat.Src.Definition

private structure AssignPreKeep (scr0 : List (BitVec 32)) (mv lit te : BitVec 32)
    (scr : List (BitVec 32)) : Prop where
  len : scr.length = scr0.length
  pres : ∀ idx < scr0.length,
    idx ≠ 4224 + lit.toNat / 2 →
    idx ≠ 4224 + 9 * mv.toNat + lit.toNat →
    idx ≠ 4224 + 9 * mv.toNat + (lit.toNat ^^^ 1) →
    idx < 4224 + 47 * mv.toNat + (scr0[fkhAlen]?.getD 0#32).toNat →
    scr[idx]? = scr0[idx]?
  v1 : scr[4224 + 9 * mv.toNat + lit.toNat]?.getD 0#32 = 1#32
  v2 : scr[4224 + 9 * mv.toNat + (lit.toNat ^^^ 1)]?.getD 0#32 = 2#32
  lv : scr[4224 + lit.toNat / 2]?.getD 0#32 = scr0[fkhLvl]?.getD 0#32

private structure AssignMid (scr0 : List (BitVec 32)) (mv lit rsn0 rsn' : BitVec 32)
    (scr : List (BitVec 32)) : Prop where
  buf : FidK6BufOk scr
  frame : DefK6AssignFrame scr0 scr
  nunits_le : (scr0[fkhNunits]?.getD 0#32).toNat ≤ (scr[fkhNunits]?.getD 0#32).toNat
  te_eq : scr[fkhTrlEnd]? = scr0[fkhTrlEnd]?
  v1 : scr[4224 + 9 * mv.toNat + lit.toNat]?.getD 0#32 = 1#32
  v2 : scr[4224 + 9 * mv.toNat + (lit.toNat ^^^ 1)]?.getD 0#32 = 2#32
  lv : scr[4224 + lit.toNat / 2]?.getD 0#32 = scr0[fkhLvl]?.getD 0#32
  vals_oth : ∀ l < 2 * mv.toNat, l ≠ lit.toNat → l ≠ lit.toNat ^^^ 1 →
    scr[4224 + 9 * mv.toNat + l]? = scr0[4224 + 9 * mv.toNat + l]?
  sem : DefK6AssignPre scr0 lit rsn0 →
    ∃ scr_cl : List (BitVec 32),
      FidK6BufOk scr_cl ∧ DefK6AssignPre scr_cl lit rsn' ∧
      scr_cl.length = scr.length ∧
      ∀ idx < scr.length,
        idx ≠ 4224 + lit.toNat / 2 →
        idx ≠ 4224 + 9 * mv.toNat + lit.toNat →
        idx ≠ 4224 + 9 * mv.toNat + (lit.toNat ^^^ 1) →
        scr[idx]? = scr_cl[idx]?

private noncomputable def assignRestore (scr0 scr : List (BitVec 32)) (mv lit : BitVec 32) :
    List (BitVec 32) :=
  ((scr.set (4224 + lit.toNat / 2) (scr0[4224 + lit.toNat / 2]?.getD 0#32)).set
    (4224 + 9 * mv.toNat + lit.toNat) (scr0[4224 + 9 * mv.toNat + lit.toNat]?.getD 0#32)).set
    (4224 + 9 * mv.toNat + (lit.toNat ^^^ 1))
    (scr0[4224 + 9 * mv.toNat + (lit.toNat ^^^ 1)]?.getD 0#32)

private theorem assignRestore_len {scr0 scr : List (BitVec 32)} {mv lit : BitVec 32} :
    (assignRestore scr0 scr mv lit).length = scr.length := by
  simp [assignRestore]

private theorem assignRestore_ne {scr0 scr : List (BitVec 32)} {mv lit : BitVec 32} {idx : Nat}
    (h1 : idx ≠ 4224 + lit.toNat / 2) (h2 : idx ≠ 4224 + 9 * mv.toNat + lit.toNat)
    (h3 : idx ≠ 4224 + 9 * mv.toNat + (lit.toNat ^^^ 1)) :
    (assignRestore scr0 scr mv lit)[idx]? = scr[idx]? := by
  dsimp only [assignRestore]
  rw [List.getElem?_set_ne h3.symm, List.getElem?_set_ne h2.symm, List.getElem?_set_ne h1.symm]

private theorem assignRestore_eq_of_preKeep {scr0 scr : List (BitVec 32)} {mv lit te : BitVec 32}
    (_hmv_eq : scr0[fkhMaxV]?.getD 0#32 = mv) (_hmv_lo : 256 ≤ mv.toNat)
    (hfit : 4224 + 47 * mv.toNat + (scr0[fkhAcap]?.getD 0#32).toNat ≤ scr0.length)
    (hal_le : (scr0[fkhAlen]?.getD 0#32).toNat ≤ (scr0[fkhAcap]?.getD 0#32).toNat)
    (hlit_lt : lit.toNat < 2 * mv.toNat) (hk : AssignPreKeep scr0 mv lit te scr)
    {idx : Nat} (hi : idx < 4224 + 47 * mv.toNat + (scr0[fkhAlen]?.getD 0#32).toNat) :
    (assignRestore scr0 scr mv lit)[idx]? = scr0[idx]? := by
  have hxor_lt : lit.toNat ^^^ 1 < 2 * mv.toNat := fa1_nat_xor1_lt hlit_lt
  have hne_lx : lit.toNat ≠ lit.toNat ^^^ 1 := by have := fa1_nat_xor1_eq lit.toNat; omega
  have hlen : scr.length = scr0.length := hk.len
  by_cases h3 : idx = 4224 + 9 * mv.toNat + (lit.toNat ^^^ 1)
  · subst h3; dsimp only [assignRestore]
    rw [List.getElem?_set_self (by simp [hlen]; omega),
      List.getElem?_eq_getElem (by omega), Option.getD_some]
  · by_cases h2 : idx = 4224 + 9 * mv.toNat + lit.toNat
    · subst h2; dsimp only [assignRestore]
      rw [List.getElem?_set_ne (by omega), List.getElem?_set_self (by simp [hlen]; omega),
        List.getElem?_eq_getElem (by omega), Option.getD_some]
    · by_cases h1 : idx = 4224 + lit.toNat / 2
      · subst h1; dsimp only [assignRestore]
        rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
          List.getElem?_set_self (by rw [hlen]; omega),
          List.getElem?_eq_getElem (by omega), Option.getD_some]
      · rw [assignRestore_ne h1 h2 h3]
        exact hk.pres idx (by omega) h1 h2 h3 hi

private theorem assignMid_of_preKeep {scr0 scr : List (BitVec 32)} {mv lit rsn0 te : BitVec 32}
    (hmv_eq : scr0[fkhMaxV]?.getD 0#32 = mv) (hok : FidK6BufOk scr0)
    (hlit_lt : lit.toNat < 2 * mv.toNat) (hk : AssignPreKeep scr0 mv lit te scr) :
    AssignMid scr0 mv lit rsn0 rsn0 scr := by
  have hmv_lo := fidK6BufOk_mv_lo hok; have hfit := fidK6BufOk_fit hok
  have hnc_le := hok.2.2.2.2.1; have hal_le := hok.2.2.2.2.2.1
  rw [hmv_eq] at hmv_lo hfit hnc_le
  have hxor_lt : lit.toNat ^^^ 1 < 2 * mv.toNat := fa1_nat_xor1_lt hlit_lt
  have hpr : ∀ idx < 4224 + 47 * mv.toNat + (scr0[fkhAlen]?.getD 0#32).toNat,
      idx ≠ 4224 + lit.toNat / 2 → idx ≠ 4224 + 9 * mv.toNat + lit.toNat →
      idx ≠ 4224 + 9 * mv.toNat + (lit.toNat ^^^ 1) → scr[idx]? = scr0[idx]? :=
    fun idx hi h1 h2 h3 => hk.pres idx (by omega) h1 h2 h3 hi
  have hbuf : FidK6BufOk scr :=
    fidK6BufOk_of_pres hok hk.len
      (hpr fkhMaxV (by unfold fkhMaxV; omega) (by unfold fkhMaxV; omega)
        (by unfold fkhMaxV; omega) (by unfold fkhMaxV; omega))
      (hpr fkhNc (by unfold fkhNc; omega) (by unfold fkhNc; omega)
        (by unfold fkhNc; omega) (by unfold fkhNc; omega))
      (hpr fkhAlen (by unfold fkhAlen; omega) (by unfold fkhAlen; omega)
        (by unfold fkhAlen; omega) (by unfold fkhAlen; omega))
      (hpr fkhAcap (by unfold fkhAcap; omega) (by unfold fkhAcap; omega)
        (by unfold fkhAcap; omega) (by unfold fkhAcap; omega))
      (fun c hc => by
        rw [hmv_eq]
        exact ⟨hpr _ (by omega) (by omega) (by omega) (by omega),
          by rw [hpr _ (by omega) (by omega) (by omega) (by omega)],
          by rw [hpr _ (by omega) (by omega) (by omega) (by omega)],
          hpr _ (by omega) (by omega) (by omega) (by omega)⟩)
  have hfr : DefK6AssignFrame scr0 scr := by
    refine ⟨hk.len, fun idx hlt _ _ _ _ _ _ => hpr idx (by omega) (by omega) (by omega) (by omega),
      by rw [hpr fkhNc (by unfold fkhNc; omega) (by unfold fkhNc; omega) (by unfold fkhNc; omega)
        (by unfold fkhNc; omega)]; exact Nat.le_refl _,
      by rw [hpr fkhAlen (by unfold fkhAlen; omega) (by unfold fkhAlen; omega)
        (by unfold fkhAlen; omega) (by unfold fkhAlen; omega)]; exact Nat.le_refl _,
      fun idx _ h1 h2 => by
        rw [hmv_eq] at h1 h2; exact hpr idx (by omega) (by omega) (by omega) (by omega),
      fun idx _ h1 h2 => by
        rw [hmv_eq] at h1 h2; exact hpr idx (by omega) (by omega) (by omega) (by omega),
      fun idx _ h1 h2 => by
        rw [hmv_eq] at h1 h2; exact hpr idx (by omega) (by omega) (by omega) (by omega),
      fun idx _ h1 h2 => by
        rw [hmv_eq] at h1 h2; exact hpr idx (by omega) (by omega) (by omega) (by omega),
      fun c hc => by
        rw [hmv_eq]
        exact ⟨hpr _ (by omega) (by omega) (by omega) (by omega),
          hpr _ (by omega) (by omega) (by omega) (by omega),
          hpr _ (by omega) (by omega) (by omega) (by omega)⟩,
      fun k hk' => by rw [hmv_eq]; exact hpr _ (by omega) (by omega) (by omega) (by omega)⟩
  refine ⟨hbuf, hfr,
    by rw [hpr fkhNunits (by unfold fkhNunits; omega) (by unfold fkhNunits; omega)
      (by unfold fkhNunits; omega) (by unfold fkhNunits; omega)]; exact Nat.le_refl _,
    hpr fkhTrlEnd (by unfold fkhTrlEnd; omega) (by unfold fkhTrlEnd; omega)
    (by unfold fkhTrlEnd; omega) (by unfold fkhTrlEnd; omega), hk.v1, hk.v2, hk.lv,
    fun l hl h1 h2 => hpr (4224 + 9 * mv.toNat + l) (by omega) (by omega) (by omega) (by omega),
    fun hpre => ?_⟩
  let scr_cl := assignRestore scr0 scr mv lit
  have hrest_eq : ∀ idx < 4224 + 47 * mv.toNat + (scr0[fkhAlen]?.getD 0#32).toNat,
      scr_cl[idx]? = scr0[idx]? :=
    fun idx hi => assignRestore_eq_of_preKeep hmv_eq hmv_lo hfit hal_le hlit_lt hk hi
  have hcl_len : scr_cl.length = scr0.length := by rw [assignRestore_len, hk.len]
  have hbuf_cl : FidK6BufOk scr_cl :=
    fidK6BufOk_of_pres hok hcl_len (hrest_eq fkhMaxV (by unfold fkhMaxV; omega))
      (hrest_eq fkhNc (by unfold fkhNc; omega)) (hrest_eq fkhAlen (by unfold fkhAlen; omega))
      (hrest_eq fkhAcap (by unfold fkhAcap; omega)) fun c hc => by
        rw [hmv_eq]
        exact ⟨hrest_eq _ (by omega), by rw [hrest_eq _ (by omega)], by rw [hrest_eq _ (by omega)],
          hrest_eq _ (by omega)⟩
  have hcl_eq : ∀ cid < (scr0[fkhNc]?.getD 0#32).toNat,
      scr_cl[4224 + 29 * (scr0[fkhMaxV]?.getD 0#32).toNat + cid]? =
        scr0[4224 + 29 * (scr0[fkhMaxV]?.getD 0#32).toNat + cid]? ∧
      scr_cl[4224 + 33 * (scr0[fkhMaxV]?.getD 0#32).toNat + cid]? =
        scr0[4224 + 33 * (scr0[fkhMaxV]?.getD 0#32).toNat + cid]? ∧
      scr_cl[4224 + 37 * (scr0[fkhMaxV]?.getD 0#32).toNat + cid]? =
        scr0[4224 + 37 * (scr0[fkhMaxV]?.getD 0#32).toNat + cid]? := fun c hc => by
    rw [hmv_eq]; exact ⟨hrest_eq _ (by omega), hrest_eq _ (by omega), hrest_eq _ (by omega)⟩
  have har_eq : ∀ k < (scr0[fkhAlen]?.getD 0#32).toNat,
      scr_cl[4224 + 47 * (scr0[fkhMaxV]?.getD 0#32).toNat + k]? =
        scr0[4224 + 47 * (scr0[fkhMaxV]?.getD 0#32).toNat + k]? := fun k hk' => by
    rw [hmv_eq]; exact hrest_eq _ (by omega)
  have hsz_eq : ∀ cid < (scr0[fkhNc]?.getD 0#32).toNat, dk6Sz scr_cl cid = dk6Sz scr0 cid :=
    fun c hc => by
      dsimp only [dk6Sz, dk6Meta]
      rw [hrest_eq fkhMaxV (by unfold fkhMaxV; omega), (hcl_eq c hc).2.1]
  have hlit_eq : ∀ cid < (scr0[fkhNc]?.getD 0#32).toNat, ∀ k < dk6Sz scr0 cid,
      dk6Lit scr_cl cid k = dk6Lit scr0 cid k := fun c hc k hk' => by
    have hlt := (hpre.1.2.2.1 c hc).1
    have hka : dk6Off scr0 c + k < (scr0[fkhAlen]?.getD 0#32).toNat := by
      unfold dk6End at hlt; split at hlt <;> omega
    dsimp only [dk6Lit, dk6Off]
    rw [hrest_eq fkhMaxV (by unfold fkhMaxV; omega), (hcl_eq c hc).1]
    have heq : 4224 + 47 * (scr0[fkhMaxV]?.getD 0#32).toNat +
        (scr0[4224 + 29 * (scr0[fkhMaxV]?.getD 0#32).toNat + c]?.getD 0#32).toNat + k =
        4224 + 47 * (scr0[fkhMaxV]?.getD 0#32).toNat + (dk6Off scr0 c + k) := by
      dsimp only [dk6Off]; omega
    rw [heq, har_eq _ hka]
  have hnv_le := hpre.1.1; rw [hmv_eq] at hnv_le
  have hte_le := hpre.2.2.2.2.1.1
  have hmv_cl_eq : scr_cl[fkhMaxV]?.getD 0#32 = mv := by
    rw [hrest_eq fkhMaxV (by unfold fkhMaxV; omega), hmv_eq]
  have hpre_cl : DefK6AssignPre scr_cl lit rsn0 := by
    refine ⟨dk6_clauses_congr (hrest_eq fkhMaxV (by unfold fkhMaxV; omega))
        (hrest_eq fkhNv (by unfold fkhNv; omega)) (hrest_eq fkhNc (by unfold fkhNc; omega))
        (hrest_eq fkhOrigNc (by unfold fkhOrigNc; omega))
        (hrest_eq fkhAlen (by unfold fkhAlen; omega))
        hcl_eq har_eq hpre.1,
      dk6_units_congr (hrest_eq fkhMaxV (by unfold fkhMaxV; omega))
        (by rw [hrest_eq fkhNc (by unfold fkhNc; omega)]; exact Nat.le_refl _)
        (hrest_eq fkhNunits (by unfold fkhNunits; omega))
        (fun ui hui => by have := hpre.2.1.1; rw [hmv_eq] at this ⊢; exact hrest_eq _ (by omega))
        (fun c hc => by rw [(hcl_eq c hc).2.1]) hpre.2.1,
      let ⟨chs, hch⟩ := hpre.2.2.1
      ⟨chs, dk6_watches_congr (hrest_eq fkhMaxV (by unfold fkhMaxV; omega))
        (hrest_eq fkhNv (by unfold fkhNv; omega))
        (by rw [hrest_eq fkhNc (by unfold fkhNc; omega)]; exact Nat.le_refl _)
        (fun l hl => by rw [hmv_eq]; exact ⟨hrest_eq _ (by omega), hrest_eq _ (by omega)⟩)
        (fun w hw' => by rw [hmv_eq]; exact ⟨hrest_eq _ (by omega), hrest_eq _ (by omega)⟩)
        (fun c hc => ⟨hsz_eq c hc, fun h2 =>
          ⟨hlit_eq c hc 0 (by omega), hlit_eq c hc 1 (by omega)⟩⟩) hch⟩,
      dk6_flagsClean_congr (hrest_eq fkhMaxV (by unfold fkhMaxV; omega))
        (hrest_eq fkhNv (by unfold fkhNv; omega))
        (fun v hv => by rw [hmv_eq, hrest_eq _ (by omega)]) hpre.2.2.2.1,
      dk6_trail_congr (hrest_eq fkhMaxV (by unfold fkhMaxV; omega))
        (hrest_eq fkhNv (by unfold fkhNv; omega))
        (by rw [hrest_eq fkhNc (by unfold fkhNc; omega)]; exact Nat.le_refl _)
        (hrest_eq fkhLvl (by unfold fkhLvl; omega))
        (hrest_eq fkhTrlEnd (by unfold fkhTrlEnd; omega))
        (hrest_eq fkhIncons (by unfold fkhIncons; omega))
        (fun v hv => by rw [hmv_eq]; exact ⟨hrest_eq _ (by omega), hrest_eq _ (by omega)⟩)
        (fun i hi => by rw [hmv_eq]; exact hrest_eq _ (by omega))
        (fun l hl => by rw [hmv_eq]; exact hrest_eq _ (by omega))
        (fun c hc => ⟨hsz_eq c hc, fun j hj => ⟨j, hj, hlit_eq c hc j hj⟩, fun l ⟨m, hm, hlm⟩ =>
          ⟨m, by rw [hsz_eq c hc]; exact hm, by rw [hlit_eq c hc m hm]; exact hlm⟩⟩)
        hpre.2.2.2.2.1,
      by rw [hrest_eq fkhNv (by unfold fkhNv; omega)]; exact hpre.2.2.2.2.2.1,
      by rw [hmv_cl_eq, hrest_eq (4224 + 9 * mv.toNat + lit.toNat) (by omega)]
         simpa only [hmv_eq] using hpre.2.2.2.2.2.2.1, ?_⟩
    rcases hpre.2.2.2.2.2.2.2 with ⟨hinv, hpos, hall⟩ | ⟨hne, hrlt, ⟨k0, hk0, hlk0⟩, hoth⟩
    · left
      refine ⟨hinv, by rw [hrest_eq fkhLvl (by unfold fkhLvl; omega)]; exact hpos, fun i hi => ?_⟩
      rw [hrest_eq fkhTrlEnd (by unfold fkhTrlEnd; omega)] at hi
      rw [hmv_cl_eq, hrest_eq fkhLvl (by unfold fkhLvl; omega),
        hrest_eq (4224 + 5 * mv.toNat + i) (by omega)]
      have hli := (hpre.2.2.2.2.1.2.2.2.2.2.1 i hi).1; rw [hmv_eq] at hli
      rw [hrest_eq (4224 + (scr0[4224 + 5 * mv.toNat + i]?.getD 0#32).toNat / 2) (by omega)]
      simpa only [hmv_eq] using hall i hi
    · right
      refine ⟨hne, by rw [hrest_eq fkhNc (by unfold fkhNc; omega)]; exact hrlt,
        ⟨k0, by rw [hsz_eq _ hrlt]; exact hk0, by rw [hlit_eq _ hrlt k0 hk0]; exact hlk0⟩,
        fun k hk' hne' => ?_⟩
      rw [hsz_eq _ hrlt] at hk'; rw [hlit_eq _ hrlt k hk'] at hne' ⊢
      rcases hoth k hk' hne' with ⟨j, hj, hj_eq⟩
      refine ⟨j, by rw [hrest_eq fkhTrlEnd (by unfold fkhTrlEnd; omega)]; exact hj, ?_⟩
      rw [hmv_cl_eq, hrest_eq (4224 + 5 * mv.toNat + j) (by omega)]
      simpa only [hmv_eq] using hj_eq
  exact ⟨scr_cl, hbuf_cl, hpre_cl, assignRestore_len, fun idx _ h1 h2 h3 =>
    (assignRestore_ne h1 h2 h3).symm⟩

private theorem assignMid_of_d7b {scr0 scr1 : List (BitVec 32)} {mv lit rsn0 : BitVec 32}
    {nant : Nat}
    (hmv_eq : scr0[fkhMaxV]?.getD 0#32 = mv) (hok : FidK6BufOk scr0)
    (hlit_lt : lit.toNat < 2 * mv.toNat)
    (hlvl0 : scr0[fkhLvl]?.getD 0#32 = 0#32)
    (hrsn_ne : rsn0 ≠ 0xFFFFFFFF#32)
    (hnc_lt : (scr0[fkhNc]?.getD 0#32).toNat < 4 * mv.toNat)
    (hnant_pos : 1 ≤ nant)
    (hnant_fit : (scr0[fkhAlen]?.getD 0#32).toNat + 1 + nant ≤ (scr0[fkhAcap]?.getD 0#32).toNat)
    (hlen : scr1.length = scr0.length)
    (hpres : ∀ idx < scr0.length,
      let nc := (scr0[fkhNc]?.getD 0#32).toNat
      let off := (scr0[fkhAlen]?.getD 0#32).toNat
      let nu := (scr0[fkhNunits]?.getD 0#32).toNat
      idx ≠ fkhNc → idx ≠ fkhTicks → idx ≠ fkhAlen → idx ≠ fkhNunits →
      idx ≠ 4224 + lit.toNat / 2 → idx ≠ 4224 + 9 * mv.toNat + lit.toNat →
      idx ≠ 4224 + 9 * mv.toNat + (lit.toNat ^^^ 1) →
      idx ≠ 4224 + 29 * mv.toNat + nc → idx ≠ 4224 + 33 * mv.toNat + nc →
      idx ≠ 4224 + 37 * mv.toNat + nc → (nu < 2 * mv.toNat → idx ≠ 4224 + 41 * mv.toNat + nu) →
      idx < 4224 + 47 * mv.toNat + off →
      scr1[idx]? = scr0[idx]?)
    (hv1 : scr1[4224 + 9 * mv.toNat + lit.toNat]?.getD 0#32 = 1#32)
    (hv2 : scr1[4224 + 9 * mv.toNat + (lit.toNat ^^^ 1)]?.getD 0#32 = 2#32)
    (hlv : scr1[4224 + lit.toNat / 2]?.getD 0#32 = 0#32)
    (hnc1 : scr1[fkhNc]?.getD 0#32 = scr0[fkhNc]?.getD 0#32 + 1#32)
    (halen1 : scr1[fkhAlen]?.getD 0#32 = scr0[fkhAlen]?.getD 0#32 + BitVec.ofNat 32 (1 + nant))
    (hoff1 : scr1[4224 + 29 * mv.toNat + (scr0[fkhNc]?.getD 0#32).toNat]?.getD 0#32 =
      scr0[fkhAlen]?.getD 0#32)
    (hmeta1 : scr1[4224 + 33 * mv.toNat + (scr0[fkhNc]?.getD 0#32).toNat]?.getD 0#32 =
      1#32 ||| 0x40000000#32)
    (haux1 : scr1[4224 + 37 * mv.toNat + (scr0[fkhNc]?.getD 0#32).toNat]?.getD 0#32 =
      BitVec.ofNat 32 nant)
    (hlit1 : scr1[4224 + 47 * mv.toNat + (scr0[fkhAlen]?.getD 0#32).toNat]?.getD 0#32 = lit)
    (hant0 : scr1[4224 + 47 * mv.toNat + (scr0[fkhAlen]?.getD 0#32).toNat + 1]?.getD 0#32 = rsn0)
    (hant_lt : ∀ j < nant,
      (scr1[4224 + 47 * mv.toNat + (scr0[fkhAlen]?.getD 0#32).toNat + 1 + j]?.getD 0#32).toNat <
        (scr0[fkhNc]?.getD 0#32).toNat)
    (hant_cov : DefK6ClausesOk scr0 →
      ∀ k < dk6Sz scr0 rsn0.toNat, dk6Lit scr0 rsn0.toNat k ≠ lit.toNat →
      let ol := dk6Lit scr0 rsn0.toNat k
      let orsn := scr0[4224 + mv.toNat + ol / 2]?.getD 0xFFFFFFFF#32
      orsn.toNat < (scr0[fkhNc]?.getD 0#32).toNat ∧ dk6Sz scr0 orsn.toNat = 1 ∧
      ∃ j < nant,
        scr1[4224 + 47 * mv.toNat + (scr0[fkhAlen]?.getD 0#32).toNat + 1 + j]?.getD 0#32 = orsn)
    (hnu1 :
      (scr1[fkhNunits]? = scr0[fkhNunits]?) ∨
      ((scr0[fkhNunits]?.getD 0#32).toNat < 2 * mv.toNat ∧
       scr1[fkhNunits]?.getD 0#32 = scr0[fkhNunits]?.getD 0#32 + 1#32 ∧
       scr1[4224 + 41 * mv.toNat + (scr0[fkhNunits]?.getD 0#32).toNat]?.getD 0#32 =
         scr0[fkhNc]?.getD 0#32)) :
    AssignMid scr0 mv lit rsn0 (scr0[fkhNc]?.getD 0#32) scr1 := by
  have hmv_lo := fidK6BufOk_mv_lo hok; have hmv_hi := fidK6BufOk_mv_hi hok
  have hfit := fidK6BufOk_fit hok; have hlen_lt := fidK6BufOk_len_lt hok
  have hnc_le := hok.2.2.2.2.1; have hal_le := hok.2.2.2.2.2.1
  rw [hmv_eq] at hmv_lo hmv_hi hfit hnc_le
  have hxor_lt : lit.toNat ^^^ 1 < 2 * mv.toNat := fa1_nat_xor1_lt hlit_lt
  have hne_lx : lit.toNat ≠ lit.toNat ^^^ 1 := by have := fa1_nat_xor1_eq lit.toNat; omega
  have hhdr : ∀ idx < 4224, idx ≠ fkhNc → idx ≠ fkhTicks → idx ≠ fkhAlen → idx ≠ fkhNunits →
      scr1[idx]? = scr0[idx]? :=
    fun idx hlt h1 h2 h3 h4 => hpres idx (by omega) h1 h2 h3 h4 (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (fun _ => by omega) (by omega)
  have hmv1 : scr1[fkhMaxV]? = scr0[fkhMaxV]? :=
    hhdr fkhMaxV (by decide) (by decide) (by decide) (by decide) (by decide)
  have hacap1 : scr1[fkhAcap]? = scr0[fkhAcap]? :=
    hhdr fkhAcap (by decide) (by decide) (by decide) (by decide) (by decide)
  have hte1 : scr1[fkhTrlEnd]? = scr0[fkhTrlEnd]? :=
    hhdr fkhTrlEnd (by decide) (by decide) (by decide) (by decide) (by decide)
  have hnc_n : (scr1[fkhNc]?.getD 0#32).toNat = (scr0[fkhNc]?.getD 0#32).toNat + 1 := by
    rw [hnc1, fa1_bv32_add1 (by omega)]
  have halen_n :
      (scr1[fkhAlen]?.getD 0#32).toNat = (scr0[fkhAlen]?.getD 0#32).toNat + 1 + nant := by
    rw [halen1, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]; omega
  have hcl_old : ∀ c < (scr0[fkhNc]?.getD 0#32).toNat,
      scr1[4224 + 29 * mv.toNat + c]? = scr0[4224 + 29 * mv.toNat + c]? ∧
      scr1[4224 + 33 * mv.toNat + c]? = scr0[4224 + 33 * mv.toNat + c]? ∧
      scr1[4224 + 37 * mv.toNat + c]? = scr0[4224 + 37 * mv.toNat + c]? := fun c hc =>
    ⟨hpres _ (by omega) (by unfold fkhNc; omega) (by unfold fkhTicks; omega)
      (by unfold fkhAlen; omega) (by unfold fkhNunits; omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (fun _ => by omega) (by omega),
     hpres _ (by omega) (by unfold fkhNc; omega) (by unfold fkhTicks; omega)
      (by unfold fkhAlen; omega) (by unfold fkhNunits; omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (fun _ => by omega) (by omega),
     hpres _ (by omega) (by unfold fkhNc; omega) (by unfold fkhTicks; omega)
      (by unfold fkhAlen; omega) (by unfold fkhNunits; omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (fun _ => by omega) (by omega)⟩
  have hbuf1 : FidK6BufOk scr1 := by
    dsimp only [FidK6BufOk]
    rw [hmv1, hmv_eq, hnc_n, halen_n, hacap1, hlen]
    refine ⟨hmv_lo, hmv_hi, hfit, hlen_lt, by omega, hnant_fit, fun cid hcid => ?_⟩
    by_cases hlt : cid < (scr0[fkhNc]?.getD 0#32).toNat
    · rw [(hcl_old cid hlt).1, (hcl_old cid hlt).2.1, (hcl_old cid hlt).2.2]
      have hcb := hok.2.2.2.2.2.2 cid hlt; rw [hmv_eq] at hcb; exact hcb
    · have heq : cid = (scr0[fkhNc]?.getD 0#32).toNat := by omega
      subst heq; rw [hoff1, hmeta1, haux1]
      have hsz1 : ((1#32 ||| 0x40000000#32) &&& 0xFFFF#32).toNat = 1 := by decide
      rw [hsz1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      exact ⟨by omega, fun _ => hnant_fit⟩
  have hfr1 : DefK6AssignFrame scr0 scr1 := by
    refine ⟨hlen, fun idx hlt h1 _ _ h4 h5 h6 => hhdr idx hlt h1 h4 h5 h6,
      by rw [hnc_n]; omega, by rw [halen_n]; omega,
      fun idx _ h1 h2 => by
        rw [hmv_eq] at h1 h2
        exact hpres idx (by omega) (by unfold fkhNc; omega) (by unfold fkhTicks; omega)
          (by unfold fkhAlen; omega) (by unfold fkhNunits; omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (fun _ => by omega) (by omega),
      fun idx _ h1 h2 => by
        rw [hmv_eq] at h1 h2
        exact hpres idx (by omega) (by unfold fkhNc; omega) (by unfold fkhTicks; omega)
          (by unfold fkhAlen; omega) (by unfold fkhNunits; omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (fun _ => by omega) (by omega),
      fun idx _ h1 h2 => by
        rw [hmv_eq] at h1 h2
        exact hpres idx (by omega) (by unfold fkhNc; omega) (by unfold fkhTicks; omega)
          (by unfold fkhAlen; omega) (by unfold fkhNunits; omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (fun _ => by omega) (by omega),
      fun idx _ h1 h2 => by
        rw [hmv_eq] at h1 h2
        exact hpres idx (by omega) (by unfold fkhNc; omega) (by unfold fkhTicks; omega)
          (by unfold fkhAlen; omega) (by unfold fkhNunits; omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (fun hnu => by omega) (by omega),
      fun c hc => by rw [hmv_eq]; exact hcl_old c hc,
      fun k hk => by
        rw [hmv_eq]
        exact hpres _ (by omega) (by unfold fkhNc; omega) (by unfold fkhTicks; omega)
          (by unfold fkhAlen; omega) (by unfold fkhNunits; omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (fun _ => by omega) (by omega)⟩
  have hnu_le : (scr0[fkhNunits]?.getD 0#32).toNat ≤ (scr1[fkhNunits]?.getD 0#32).toNat := by
    rcases hnu1 with heq | ⟨hlt, hinc, _⟩
    · rw [heq]; exact Nat.le_refl _
    · rw [hinc, fa1_bv32_add1 (by omega)]; omega
  refine ⟨hbuf1, hfr1, hnu_le, hte1, hv1, hv2, by rw [hlvl0]; exact hlv,
    fun l hl h1 h2 => hpres (4224 + 9 * mv.toNat + l) (by omega)
      (by unfold fkhNc; omega) (by unfold fkhTicks; omega)
      (by unfold fkhAlen; omega) (by unfold fkhNunits; omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (fun _ => by omega) (by omega),
    fun hpre => ?_⟩
  let scr_cl := assignRestore scr0 scr1 mv lit
  have hcl_len : scr_cl.length = scr0.length := by rw [assignRestore_len, hlen]
  have hne_cl : ∀ idx, idx ≥ 4224 + 29 * mv.toNat → scr_cl[idx]? = scr1[idx]? := fun idx hi =>
    assignRestore_ne (by omega) (by omega) (by omega)
  have hcl_hdr : ∀ idx < 4224, scr_cl[idx]? = scr1[idx]? := fun idx hi =>
    assignRestore_ne (by omega) (by omega) (by omega)
  have ⟨hbuf_cl, hpre_cl⟩ := dk6_assign_lvl0_unit_ok hok hpre hlvl0 hrsn_ne
    (by rw [hmv_eq]; exact hnc_lt) hnant_pos hnant_fit hcl_len
    (fun idx hi h1 h2 h3 h4 h5 h6 h7 h8 h9 => by
      rw [hmv_eq] at h5 h6 h7 h8 h9
      by_cases ha : idx = 4224 + 9 * mv.toNat + (lit.toNat ^^^ 1)
      · subst ha; dsimp only [scr_cl, assignRestore]
        rw [List.getElem?_set_self (by simp [hlen]; omega), List.getElem?_eq_getElem (by omega),
          Option.getD_some]
      · by_cases hb : idx = 4224 + 9 * mv.toNat + lit.toNat
        · subst hb; dsimp only [scr_cl, assignRestore]
          rw [List.getElem?_set_ne (by omega), List.getElem?_set_self (by simp [hlen]; omega),
            List.getElem?_eq_getElem (by omega), Option.getD_some]
        · by_cases hc : idx = 4224 + lit.toNat / 2
          · subst hc; dsimp only [scr_cl, assignRestore]
            rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
              List.getElem?_set_self (by rw [hlen]; omega), List.getElem?_eq_getElem (by omega),
              Option.getD_some]
          · rw [assignRestore_ne hc hb ha]
            exact hpres idx hi h1 h2 h3 h4 hc hb ha h5 h6 h7 (fun _ => h8) h9)
    (by rw [hcl_hdr fkhNc (by decide)]; exact hnc1)
    (by rw [hcl_hdr fkhAlen (by decide)]; exact halen1)
    (by rw [hmv_eq, hne_cl _ (by omega)]; exact hoff1)
    (by rw [hmv_eq, hne_cl _ (by omega)]; exact hmeta1)
    (by rw [hmv_eq, hne_cl _ (by omega)]; exact haux1)
    (by rw [hmv_eq, hne_cl _ (by omega)]; exact hlit1)
    (by rw [hmv_eq, hne_cl _ (by omega)]; exact hant0)
    (fun j hj => by rw [hmv_eq, hne_cl _ (by omega)]; exact hant_lt j hj)
    (fun k hk hne => by
      rcases hant_cov hpre.1 k hk hne with ⟨h1, h2, j, hj, h3⟩
      rw [hmv_eq]
      exact ⟨h1, h2, j, hj, by rw [hne_cl _ (by omega)]; exact h3⟩)
    (by rcases hnu1 with h | ⟨h1, h2, h3⟩
        · exact Or.inl (by rw [hcl_hdr fkhNunits (by decide)]; exact h)
        · exact Or.inr ⟨by rw [hmv_eq]; exact h1, by rw [hcl_hdr fkhNunits (by decide)]; exact h2,
            by rw [hmv_eq, hne_cl _ (by omega)]; exact h3⟩)
  exact ⟨scr_cl, hbuf_cl, hpre_cl, assignRestore_len, fun idx _ h1 h2 h3 =>
    (assignRestore_ne h1 h2 h3).symm⟩

private theorem assign_commit_finish {scr0 scrm scr' : List (BitVec 32)}
    {mv lit rsn0 rsn' te : BitVec 32}
    (hmv_eq : scr0[fkhMaxV]?.getD 0#32 = mv) (hte_eq : scr0[fkhTrlEnd]?.getD 0#32 = te)
    (hok : FidK6BufOk scr0) (hlit_lt : lit.toNat < 2 * mv.toNat) (hte_lt : te.toNat < mv.toNat)
    (hmid : AssignMid scr0 mv lit rsn0 rsn' scrm)
    (hlen : scr'.length = scrm.length)
    (hpres : ∀ idx < scrm.length,
      idx ≠ fkhTrlEnd → idx ≠ fkhUnass →
      idx ≠ 4224 + mv.toNat + lit.toNat / 2 →
      idx ≠ 4224 + 5 * mv.toNat + te.toNat →
      idx ≠ 4224 + 6 * mv.toNat + lit.toNat / 2 →
      scr'[idx]? = scrm[idx]?)
    (hrs : scr'[4224 + mv.toNat + lit.toNat / 2]? = some rsn')
    (htr_w : scr'[4224 + 5 * mv.toNat + te.toNat]?.getD 0#32 = lit)
    (hte' : scr'[fkhTrlEnd]?.getD 0#32 = te + 1#32)
    (hfl2 : (scr'[4224 + 6 * mv.toNat + lit.toNat / 2]?.getD 0#32 &&& 2#32) =
      (scrm[4224 + 6 * mv.toNat + lit.toNat / 2]?.getD 0#32 &&& 2#32)) :
    FidK6BufOk scr' ∧ DefK6AssignFrame scr0 scr' ∧
    (scr0[fkhNunits]?.getD 0#32).toNat ≤ (scr'[fkhNunits]?.getD 0#32).toNat ∧
    (DefK6AssignPre scr0 lit rsn0 →
      DefK6Inv scr' ∧
      ∀ l < 2 * (scr0[fkhNv]?.getD 0#32).toNat,
        scr0[4224 + 9 * (scr0[fkhMaxV]?.getD 0#32).toNat + l]?.getD 0#32 ≠ 0#32 →
        scr'[4224 + 9 * (scr0[fkhMaxV]?.getD 0#32).toNat + l]? =
          scr0[4224 + 9 * (scr0[fkhMaxV]?.getD 0#32).toNat + l]?) := by
  have hmv_lo := fidK6BufOk_mv_lo hok; have hfit := fidK6BufOk_fit hok
  have hnc_le := hok.2.2.2.2.1; have hal_le := hok.2.2.2.2.2.1
  rw [hmv_eq] at hmv_lo hfit hnc_le
  have hfr := hmid.frame
  have hlen_m : scrm.length = scr0.length := hfr.1
  have hmv_m : scrm[fkhMaxV]? = scr0[fkhMaxV]? :=
    hfr.2.1 fkhMaxV (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)
  have hmv_m' : scrm[fkhMaxV]?.getD 0#32 = mv := by rw [hmv_m, hmv_eq]
  have hbuf_m := hmid.buf
  have hnc_m_le : (scrm[fkhNc]?.getD 0#32).toNat ≤ 4 * mv.toNat := by
    have := hbuf_m.2.2.2.2.1; rw [hmv_m'] at this; exact this
  have hfit_m : 4224 + 47 * mv.toNat + (scrm[fkhAcap]?.getD 0#32).toNat ≤ scrm.length := by
    have := fidK6BufOk_fit hbuf_m; rw [hmv_m'] at this; exact this
  have hpr_hdr : ∀ idx < 4224, idx ≠ fkhTrlEnd → idx ≠ fkhUnass → scr'[idx]? = scrm[idx]? :=
    fun idx hlt h1 h2 => hpres idx (by omega) h1 h2 (by omega) (by omega) (by omega)
  have hpr_hi : ∀ idx, 4224 + 7 * mv.toNat ≤ idx → idx < scrm.length → scr'[idx]? = scrm[idx]? :=
    fun idx h1 h2 => hpres idx h2 (by unfold fkhTrlEnd; omega) (by unfold fkhUnass; omega)
      (by omega) (by omega) (by omega)
  have hbuf' : FidK6BufOk scr' :=
    fidK6BufOk_of_pres hbuf_m hlen
      (hpr_hdr fkhMaxV (by decide) (by decide) (by decide))
      (hpr_hdr fkhNc (by decide) (by decide) (by decide))
      (hpr_hdr fkhAlen (by decide) (by decide) (by decide))
      (hpr_hdr fkhAcap (by decide) (by decide) (by decide))
      (fun c hc => by
        rw [hmv_m']
        exact ⟨hpr_hi _ (by omega) (by omega), by rw [hpr_hi _ (by omega) (by omega)],
          by rw [hpr_hi _ (by omega) (by omega)], hpr_hi _ (by omega) (by omega)⟩)
  have hfr' : DefK6AssignFrame scr0 scr' := by
    refine ⟨hlen.trans hlen_m, fun idx hlt h1 h2 h3 h4 h5 h6 => ?_, ?_, ?_,
      fun idx hi h1 h2 => ?_, fun idx hi h1 h2 => ?_, fun idx hi h1 h2 => ?_,
      fun idx hi h1 h2 => ?_, fun c hc => ?_, fun k hk => ?_⟩
    · rw [hpr_hdr idx hlt h2 h3]; exact hfr.2.1 idx hlt h1 h2 h3 h4 h5 h6
    · rw [hpr_hdr fkhNc (by decide) (by decide) (by decide)]; exact hfr.2.2.1
    · rw [hpr_hdr fkhAlen (by decide) (by decide) (by decide)]; exact hfr.2.2.2.1
    · rw [hmv_eq] at h1 h2
      rw [hpres idx (by omega) (by unfold fkhTrlEnd; omega) (by unfold fkhUnass; omega)
        (by omega) (by omega) (by omega)]
      exact hfr.2.2.2.2.1 idx hi (by rw [hmv_eq]; exact h1) (by rw [hmv_eq]; exact h2)
    · rw [hmv_eq] at h1 h2; rw [hpr_hi idx (by omega) (by omega)]
      exact hfr.2.2.2.2.2.1 idx hi (by rw [hmv_eq]; exact h1) (by rw [hmv_eq]; exact h2)
    · rw [hmv_eq] at h1 h2; rw [hpr_hi idx (by omega) (by omega)]
      exact hfr.2.2.2.2.2.2.1 idx hi (by rw [hmv_eq]; exact h1) (by rw [hmv_eq]; exact h2)
    · rw [hmv_eq] at h1 h2; rw [hpr_hi idx (by omega) (by omega)]
      exact hfr.2.2.2.2.2.2.2.1 idx hi (by rw [hmv_eq]; exact h1) (by rw [hmv_eq]; exact h2)
    · rw [hmv_eq]
      rw [hpr_hi _ (by omega) (by omega), hpr_hi _ (by omega) (by omega),
        hpr_hi _ (by omega) (by omega)]
      simpa only [hmv_eq] using hfr.2.2.2.2.2.2.2.2.1 c hc
    · rw [hmv_eq]; rw [hpr_hi _ (by omega) (by omega)]
      simpa only [hmv_eq] using hfr.2.2.2.2.2.2.2.2.2 k hk
  have hnu_le' : (scr0[fkhNunits]?.getD 0#32).toNat ≤ (scr'[fkhNunits]?.getD 0#32).toNat := by
    rw [hpr_hdr fkhNunits (by decide) (by decide) (by decide)]; exact hmid.nunits_le
  refine ⟨hbuf', hfr', hnu_le', fun hpre => ?_⟩
  rcases hmid.sem hpre with ⟨scr_cl, hbuf_cl, hpre_cl, hlen_cl, hcl_eq⟩
  have hmv_cl : scr_cl[fkhMaxV]?.getD 0#32 = mv := by
    rw [← hcl_eq fkhMaxV (by unfold fkhMaxV; omega) (by unfold fkhMaxV; omega)
      (by unfold fkhMaxV; omega) (by unfold fkhMaxV; omega), hmv_m']
  have hlvl_cl : scr_cl[fkhLvl]?.getD 0#32 = scr0[fkhLvl]?.getD 0#32 := by
    rw [← hcl_eq fkhLvl (by unfold fkhLvl; omega) (by unfold fkhLvl; omega)
      (by unfold fkhLvl; omega) (by unfold fkhLvl; omega),
      hfr.2.1 fkhLvl (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide)]
  have hte_cl : scr_cl[fkhTrlEnd]?.getD 0#32 = te := by
    rw [← hcl_eq fkhTrlEnd (by unfold fkhTrlEnd; omega) (by unfold fkhTrlEnd; omega)
      (by unfold fkhTrlEnd; omega) (by unfold fkhTrlEnd; omega), hmid.te_eq, hte_eq]
  have hxor_lt : lit.toNat ^^^ 1 < 2 * mv.toNat := fa1_nat_xor1_lt hlit_lt
  refine ⟨dk6_assign_commit_ok hbuf_cl hpre_cl (hlen.trans hlen_cl.symm)
    (fun idx hi h1 h2 h3 h4 h5 h6 h7 h8 => by
      rw [hmv_cl] at h4 h5 h6 h7 h8; rw [hte_cl] at h5
      rw [hpres idx (hlen_cl ▸ hi) h1 h2 h4 h5 h6, hcl_eq idx (hlen_cl ▸ hi) h3 h7 h8])
    (by rw [hmv_cl, hpr_hi _ (by omega) (by omega)]; exact hmid.v1)
    (by rw [hmv_cl, hpr_hi _ (by omega) (by omega)]; exact hmid.v2)
    (by rw [hlvl_cl, hpres _ (by omega) (by unfold fkhTrlEnd; omega) (by unfold fkhUnass; omega)
      (by omega) (by omega) (by omega)]; exact hmid.lv)
    (by rw [hmv_cl]; exact hrs)
    (by rw [hmv_cl, hte_cl]; exact htr_w)
    (by rw [hte_cl]; exact hte')
    (by rw [hmv_cl, hfl2, hcl_eq _ (by omega) (by omega) (by omega) (by omega)]),
    fun l hl hnz => ?_⟩
  have hnv_le := hpre.1.1; rw [hmv_eq] at hnv_le hnz ⊢
  have hlit_un := hpre.2.2.2.2.2.2.1; rw [hmv_eq] at hlit_un
  have hne1 : l ≠ lit.toNat := fun heq => hnz (heq ▸ hlit_un)
  have hne2 : l ≠ lit.toNat ^^^ 1 := fun heq => by
    have htr0 := hpre.2.2.2.2.1
    have hlit_nv := hpre.2.2.2.2.2.1
    have hcases := htr0.2.2.1 (lit.toNat ^^^ 1) (fa1_nat_xor1_lt hlit_nv)
    rw [hmv_eq] at hcases
    have hiff1 := htr0.2.2.2.1 (lit.toNat ^^^ 1) (fa1_nat_xor1_lt hlit_nv)
    have hiff2 := htr0.2.2.2.1 lit.toNat hlit_nv
    rw [hmv_eq, fa1_nat_xor1_inv, hlit_un] at hiff1
    rw [hmv_eq, hlit_un] at hiff2
    rw [heq] at hnz
    rcases hcases with h0 | h1 | h2
    · exact hnz h0
    · exact absurd (hiff1.mp h1) (by decide)
    · exact absurd (hiff2.mpr h2) (by decide)
  rw [hpr_hi (4224 + 9 * mv.toNat + l) (by omega) (by omega)]
  exact hmid.vals_oth l (by omega) hne1 hne2

private structure D7bLoopInv (scr0 : List (BitVec 32))
    (mv lit te rsn_cid roff off nc rsz nant j : BitVec 32)
    (all_u : Bool) (scr : List (BitVec 32)) : Prop where
  pre : AssignPreKeep scr0 mv lit te scr
  nant_lo : 1 ≤ nant.toNat
  nant_hi : nant.toNat ≤ rsz.toNat
  j_le : j.toNat ≤ rsz.toNat
  ant_lt : ∀ k, 1 ≤ k → k < nant.toNat →
    (scr[4224 + 47 * mv.toNat + off.toNat + 1 + k]?.getD 0#32).toNat < nc.toNat
  cov : DefK6ClausesOk scr0 → all_u = true → ∀ k < j.toNat,
    let ol := scr0[4224 + 47 * mv.toNat + roff.toNat + k]?.getD 0#32
    ol ≠ lit →
    ol.toNat / 2 < mv.toNat ∧
    let orsn := scr0[4224 + mv.toNat + ol.toNat / 2]?.getD 0#32
    orsn.toNat < nc.toNat ∧
    (scr0[4224 + 33 * mv.toNat + orsn.toNat]?.getD 0#32 &&& 0xFFFF#32).toNat = 1 ∧
    ∃ m, 1 ≤ m ∧ m < nant.toNat ∧
      scr[4224 + 47 * mv.toNat + off.toNat + 1 + m]?.getD 0#32 = orsn

private theorem d7b_loop_step_skip {scr0 scrl : List (BitVec 32)}
    {mv lit te rsn_cid roff off nc rsz nant j : BitVec 32} {all_u : Bool}
    (hinv : D7bLoopInv scr0 mv lit te rsn_cid roff off nc rsz nant j all_u scrl)
    (hj_lt : j.toNat < rsz.toNat) (hrsz_le : rsz.toNat ≤ 65535)
    (heq : DefK6ClausesOk scr0 →
      scr0[4224 + 47 * mv.toNat + roff.toNat + j.toNat]?.getD 0#32 = lit) :
    D7bLoopInv scr0 mv lit te rsn_cid roff off nc rsz nant (j + 1#32) all_u scrl := by
  have hj1 : (j + 1#32).toNat = j.toNat + 1 := scr_bv32_add1 (by omega)
  refine ⟨hinv.pre, hinv.nant_lo, hinv.nant_hi, by omega, hinv.ant_lt, fun hcl hau k hk hne => ?_⟩
  by_cases hkj : k < j.toNat
  · exact hinv.cov hcl hau k hkj hne
  · have hkeq : k = j.toNat := by omega
    subst hkeq; exact absurd (heq hcl) hne

private theorem d7b_loop_step_push {scr0 scrl : List (BitVec 32)}
    {mv lit te rsn_cid roff off nc rsz nant j orsn : BitVec 32} {all_u : Bool}
    (_hmv_lo : 256 ≤ mv.toNat) (_hmv_hi : mv.toNat ≤ 8192)
    (hlit_lt : lit.toNat < 2 * mv.toNat)
    (hfit : 4224 + 47 * mv.toNat + (scr0[fkhAcap]?.getD 0#32).toNat ≤ scr0.length)
    (hoff_eq : off = scr0[fkhAlen]?.getD 0#32)
    (hoff_fit : off.toNat + 1 + rsz.toNat ≤ (scr0[fkhAcap]?.getD 0#32).toNat)
    (hrsz_le : rsz.toNat ≤ 65535)
    (hinv : D7bLoopInv scr0 mv lit te rsn_cid roff off nc rsz nant j all_u scrl)
    (hj_lt : j.toNat < rsz.toNat) (hnant_lt : nant.toNat < rsz.toNat)
    (horsn_lt : orsn.toNat < nc.toNat)
    (hsem : DefK6ClausesOk scr0 →
      (scr0[4224 + 47 * mv.toNat + roff.toNat + j.toNat]?.getD 0#32).toNat / 2 < mv.toNat ∧
      orsn = scr0[4224 + mv.toNat +
        (scr0[4224 + 47 * mv.toNat + roff.toNat + j.toNat]?.getD 0#32).toNat / 2]?.getD 0#32 ∧
      (scr0[4224 + 33 * mv.toNat + orsn.toNat]?.getD 0#32 &&& 0xFFFF#32).toNat = 1) :
    D7bLoopInv scr0 mv lit te rsn_cid roff off nc rsz (nant + 1#32) (j + 1#32) all_u
      (scrl.set (4224 + 47 * mv.toNat + off.toNat + 1 + nant.toNat) orsn) := by
  have hj1 : (j + 1#32).toNat = j.toNat + 1 := scr_bv32_add1 (by omega)
  have hn1 : (nant + 1#32).toNat = nant.toNat + 1 := scr_bv32_add1 (by omega)
  have hll : scrl.length = scr0.length := hinv.pre.len
  have hxor_lt : lit.toNat ^^^ 1 < 2 * mv.toNat := fa1_nat_xor1_lt hlit_lt
  have hpre' : AssignPreKeep scr0 mv lit te
      (scrl.set (4224 + 47 * mv.toNat + off.toNat + 1 + nant.toNat) orsn) := by
    refine ⟨by simp [hll], fun idx hi h1 h2 h3 h4 => ?_, ?_, ?_, ?_⟩
    · rw [List.getElem?_set_ne (by rw [hoff_eq]; omega)]; exact hinv.pre.pres idx hi h1 h2 h3 h4
    · rw [List.getElem?_set_ne (by omega)]; exact hinv.pre.v1
    · rw [List.getElem?_set_ne (by omega)]; exact hinv.pre.v2
    · rw [List.getElem?_set_ne (by omega)]; exact hinv.pre.lv
  refine ⟨hpre', by omega, by omega, by omega, fun k hk1 hk2 => ?_, fun hcl hau k hk hne => ?_⟩
  · by_cases hkn : k < nant.toNat
    · rw [List.getElem?_set_ne (by omega)]; exact hinv.ant_lt k hk1 hkn
    · have hkeq : k = nant.toNat := by omega
      subst hkeq; rw [List.getElem?_set_self (by rw [hll]; omega), Option.getD_some]
      exact horsn_lt
  · by_cases hkj : k < j.toNat
    · rcases hinv.cov hcl hau k hkj hne with ⟨h1, h2, h3, m, hm1, hm2, hmeq⟩
      refine ⟨h1, h2, h3, m, hm1, by omega, ?_⟩
      rw [List.getElem?_set_ne (by omega)]; exact hmeq
    · have hkeq : k = j.toNat := by omega
      subst hkeq
      rcases hsem hcl with ⟨hov_lt, horsn_eq, horsn_sz⟩
      refine ⟨hov_lt, horsn_eq ▸ horsn_lt, horsn_eq ▸ horsn_sz, nant.toNat, hinv.nant_lo,
        by omega, ?_⟩
      rw [List.getElem?_set_self (by rw [hll]; omega), Option.getD_some, horsn_eq]

private theorem d7b_loop_step_fail {scr0 scrl : List (BitVec 32)}
    {mv lit te rsn_cid roff off nc rsz nant j : BitVec 32} {all_u : Bool}
    (hinv : D7bLoopInv scr0 mv lit te rsn_cid roff off nc rsz nant j all_u scrl) :
    D7bLoopInv scr0 mv lit te rsn_cid roff off nc rsz nant j false scrl :=
  ⟨hinv.pre, hinv.nant_lo, hinv.nant_hi, hinv.j_le, hinv.ant_lt, fun _ h => by cases h⟩

private theorem assign_d7b_commit_ok {scr0 scrl scr1 : List (BitVec 32)}
    {mv lit te rsn_cid roff off nc rsz nant : BitVec 32}
    (hmv_eq : scr0[fkhMaxV]?.getD 0#32 = mv) (hok : FidK6BufOk scr0)
    (hlit_lt : lit.toNat < 2 * mv.toNat) (hlvl0 : scr0[fkhLvl]?.getD 0#32 = 0#32)
    (hrsn_ne : rsn_cid ≠ 0xFFFFFFFF#32)
    (hnc_eq : nc = scr0[fkhNc]?.getD 0#32)
    (hoff_eq : off = scr0[fkhAlen]?.getD 0#32)
    (hroff_eq : roff = scr0[4224 + 29 * mv.toNat + rsn_cid.toNat]?.getD 0#32)
    (hrsz_eq : rsz = scr0[4224 + 33 * mv.toNat + rsn_cid.toNat]?.getD 0#32 &&& 0xFFFF#32)
    (hrsn_lt : rsn_cid.toNat < nc.toNat) (hnc_lt : nc.toNat < 4 * mv.toNat)
    (hoff_fit : off.toNat + 1 + rsz.toNat ≤ (scr0[fkhAcap]?.getD 0#32).toNat)
    (hinv : D7bLoopInv scr0 mv lit te rsn_cid roff off nc rsz nant rsz true scrl)
    (hlen : scr1.length = scr0.length)
    (hpres : ∀ idx < scr0.length,
      idx ≠ fkhNc → idx ≠ fkhTicks → idx ≠ fkhAlen → idx ≠ fkhNunits →
      idx ≠ 4224 + 29 * mv.toNat + nc.toNat → idx ≠ 4224 + 33 * mv.toNat + nc.toNat →
      idx ≠ 4224 + 37 * mv.toNat + nc.toNat →
      ((scr0[fkhNunits]?.getD 0#32).toNat < 2 * mv.toNat →
        idx ≠ 4224 + 41 * mv.toNat + (scr0[fkhNunits]?.getD 0#32).toNat) →
      idx ≠ 4224 + 47 * mv.toNat + off.toNat →
      idx ≠ 4224 + 47 * mv.toNat + off.toNat + 1 →
      scr1[idx]? = scrl[idx]?)
    (hnc1 : scr1[fkhNc]?.getD 0#32 = nc + 1#32)
    (halen1 : scr1[fkhAlen]?.getD 0#32 = off + 1#32 + nant)
    (hoff1 : scr1[4224 + 29 * mv.toNat + nc.toNat]?.getD 0#32 = off)
    (hmeta1 : scr1[4224 + 33 * mv.toNat + nc.toNat]?.getD 0#32 = 1#32 ||| 0x40000000#32)
    (haux1 : scr1[4224 + 37 * mv.toNat + nc.toNat]?.getD 0#32 = nant)
    (hlit1 : scr1[4224 + 47 * mv.toNat + off.toNat]?.getD 0#32 = lit)
    (hant0 : scr1[4224 + 47 * mv.toNat + off.toNat + 1]?.getD 0#32 = rsn_cid)
    (hnu1 :
      (scr1[fkhNunits]? = scr0[fkhNunits]?) ∨
      ((scr0[fkhNunits]?.getD 0#32).toNat < 2 * mv.toNat ∧
       scr1[fkhNunits]?.getD 0#32 = scr0[fkhNunits]?.getD 0#32 + 1#32 ∧
       scr1[4224 + 41 * mv.toNat + (scr0[fkhNunits]?.getD 0#32).toNat]?.getD 0#32 = nc)) :
    AssignMid scr0 mv lit rsn_cid nc scr1 := by
  have hmv_lo := fidK6BufOk_mv_lo hok; have hmv_hi := fidK6BufOk_mv_hi hok
  have hfit := fidK6BufOk_fit hok; have hlen_lt := fidK6BufOk_len_lt hok
  rw [hmv_eq] at hmv_lo hmv_hi hfit
  have hxor_lt : lit.toNat ^^^ 1 < 2 * mv.toNat := fa1_nat_xor1_lt hlit_lt
  have hrsz_le : rsz.toNat ≤ 65535 := by rw [hrsz_eq]; exact scr_bv32_and_ffff_le _
  have hnant_hi := hinv.nant_hi
  have hnant_lo := hinv.nant_lo
  have hnant_fit : (scr0[fkhAlen]?.getD 0#32).toNat + 1 + nant.toNat ≤
      (scr0[fkhAcap]?.getD 0#32).toNat := by rw [← hoff_eq]; omega
  have h1_nant :
      off + 1#32 + nant = scr0[fkhAlen]?.getD 0#32 + BitVec.ofNat 32 (1 + nant.toNat) := by
    rw [← hoff_eq]; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have hnant_bv : BitVec.ofNat 32 nant.toNat = nant :=
    BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt nant.isLt])
  have hpr_ge : ∀ k, 1 ≤ k → k < nant.toNat →
      scr1[4224 + 47 * mv.toNat + off.toNat + 1 + k]? =
        scrl[4224 + 47 * mv.toNat + off.toNat + 1 + k]? := fun k hk1 hk2 =>
    hpres _ (by omega) (by unfold fkhNc; omega) (by unfold fkhTicks; omega)
      (by unfold fkhAlen; omega) (by unfold fkhNunits; omega) (by omega) (by omega) (by omega)
      (fun _ => by omega) (by omega) (by omega)
  rw [hnc_eq] at hnc_lt hrsn_lt hnc1 hoff1 hmeta1 haux1 hnu1 ⊢
  refine assignMid_of_d7b hmv_eq hok hlit_lt hlvl0 hrsn_ne hnc_lt hnant_lo hnant_fit hlen
    (fun idx hi h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 => by
      rw [hpres idx hi h1 h2 h3 h4 (by rw [hnc_eq]; exact h8) (by rw [hnc_eq]; exact h9)
        (by rw [hnc_eq]; exact h10) h11 (by rw [hoff_eq]; omega) (by rw [hoff_eq]; omega)]
      exact hinv.pre.pres idx hi h5 h6 h7 h12)
    (by rw [hpres _ (by omega) (by unfold fkhNc; omega) (by unfold fkhTicks; omega)
          (by unfold fkhAlen; omega) (by unfold fkhNunits; omega) (by omega) (by omega) (by omega)
          (fun _ => by omega) (by omega) (by omega)]; exact hinv.pre.v1)
    (by rw [hpres _ (by omega) (by unfold fkhNc; omega) (by unfold fkhTicks; omega)
          (by unfold fkhAlen; omega) (by unfold fkhNunits; omega) (by omega) (by omega) (by omega)
          (fun _ => by omega) (by omega) (by omega)]; exact hinv.pre.v2)
    (by rw [hpres _ (by omega) (by unfold fkhNc; omega) (by unfold fkhTicks; omega)
          (by unfold fkhAlen; omega) (by unfold fkhNunits; omega) (by omega) (by omega) (by omega)
          (fun _ => by omega) (by omega) (by omega), hinv.pre.lv, hlvl0])
    hnc1 (by rw [← h1_nant]; exact halen1)
    (by rw [← hoff_eq]; exact hoff1) hmeta1 (by rw [hnant_bv]; exact haux1)
    (by rw [← hoff_eq]; exact hlit1) (by rw [← hoff_eq]; exact hant0)
    (fun j hj => by
      by_cases hj0 : j = 0
      · subst hj0; rw [← hoff_eq, Nat.add_zero, hant0]; exact hrsn_lt
      · rw [← hoff_eq, hpr_ge j (by omega) hj]
        have := hinv.ant_lt j (by omega) hj; rwa [hnc_eq] at this)
    (fun hcl k hk hne => by
      have hsz_d : dk6Sz scr0 rsn_cid.toNat = rsz.toNat := by
        dsimp only [dk6Sz, dk6Meta]; rw [hmv_eq, hrsz_eq]
      have hoff_d : dk6Off scr0 rsn_cid.toNat = roff.toNat := by
        dsimp only [dk6Off]; rw [hmv_eq, hroff_eq]
      have hlit_d : dk6Lit scr0 rsn_cid.toNat k =
          (scr0[4224 + 47 * mv.toNat + roff.toNat + k]?.getD 0#32).toNat := by
        dsimp only [dk6Lit]; rw [hmv_eq, hoff_d]
      have hne_bv : scr0[4224 + 47 * mv.toNat + roff.toNat + k]?.getD 0#32 ≠ lit := fun heq =>
        hne (by rw [hlit_d, heq])
      rcases hinv.cov hcl rfl k (by omega) hne_bv with
        ⟨hov_lt, horsn_lt, horsn_sz, m, hm1, hm2, hmeq⟩
      have hget_rsn : scr0[4224 + mv.toNat +
          (scr0[4224 + 47 * mv.toNat + roff.toNat + k]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 =
          scr0[4224 + mv.toNat +
            (scr0[4224 + 47 * mv.toNat + roff.toNat + k]?.getD 0#32).toNat / 2]?.getD 0#32 := by
        rw [List.getElem?_eq_getElem (by omega)]; rfl
      dsimp only
      rw [hlit_d, hget_rsn]
      refine ⟨by rwa [hnc_eq] at horsn_lt,
        by dsimp only [dk6Sz, dk6Meta]; rw [hmv_eq]; exact horsn_sz, m, hm2, ?_⟩
      rw [← hoff_eq, hpr_ge m hm1 hm2, hmeq])
    hnu1

private theorem bit2_or1 (x : BitVec 32) : ((x ||| 1#32) &&& 2#32) = (x &&& 2#32) := by
  rw [BitVec.and_or_distrib_right, show (1#32 : BitVec 32) &&& 2#32 = 0#32 from rfl, BitVec.or_zero]

private theorem bit2_andnot1 (x : BitVec 32) : ((x &&& ~~~1#32) &&& 2#32) = (x &&& 2#32) := by
  rw [BitVec.and_assoc, show (~~~1#32 : BitVec 32) &&& 2#32 = 2#32 from rfl]

@[reducible] private noncomputable def assignD7bScr7 (scrb : List (BitVec 32))
    (mv lit rsn_cid off nc nant tk' : BitVec 32) : List (BitVec 32) :=
  (((((((scrb.set fkhTicks tk').set (4224 + 47 * mv.toNat + off.toNat) lit).set
    (4224 + 47 * mv.toNat + off.toNat + 1) rsn_cid).set fkhAlen (off + 1#32 + nant)).set
    (4224 + 29 * mv.toNat + nc.toNat) off).set (4224 + 33 * mv.toNat + nc.toNat)
    (1#32 ||| 0x40000000#32)).set (4224 + 37 * mv.toNat + nc.toNat) nant).set
    fkhNc (nc + 1#32)

private theorem assign_d7b_scr7_mid
    {scr0 scrb : List (BitVec 32)} {mv lit te rsn_cid roff off nc rsz nant tk' : BitVec 32}
    (hmv_eq : scr0[fkhMaxV]?.getD 0#32 = mv) (hok : FidK6BufOk scr0)
    (hlit_lt : lit.toNat < 2 * mv.toNat) (hlvl0 : scr0[fkhLvl]?.getD 0#32 = 0#32)
    (hrsn_ne : rsn_cid ≠ 0xFFFFFFFF#32) (hnc_eq : nc = scr0[fkhNc]?.getD 0#32)
    (hoff_eq : off = scr0[fkhAlen]?.getD 0#32)
    (hroff_eq : roff = scr0[4224 + 29 * mv.toNat + rsn_cid.toNat]?.getD 0#32)
    (hrsz_eq : rsz = scr0[4224 + 33 * mv.toNat + rsn_cid.toNat]?.getD 0#32 &&& 0xFFFF#32)
    (hrsn_lt : rsn_cid.toNat < nc.toNat) (hnc_lt : nc.toNat < 4 * mv.toNat)
    (hoff_fit : off.toNat + 1 + rsz.toNat ≤ (scr0[fkhAcap]?.getD 0#32).toNat)
    (hinv : D7bLoopInv scr0 mv lit te rsn_cid roff off nc rsz nant rsz true scrb) :
    let scr7 := assignD7bScr7 scrb mv lit rsn_cid off nc nant tk'
    let nu0 := scr0[fkhNunits]?.getD 0#32
    scr7.length = scr0.length ∧
    scr7[fkhNunits]?.getD 0#32 = nu0 ∧
    AssignMid scr0 mv lit rsn_cid nc scr7 ∧
    (nu0.toNat < 2 * mv.toNat →
      AssignMid scr0 mv lit rsn_cid nc
        ((scr7.set (4224 + 41 * mv.toNat + nu0.toNat) nc).set fkhNunits (nu0 + 1#32))) := by
  have hmv_lo := fidK6BufOk_mv_lo hok; have hmv_hi := fidK6BufOk_mv_hi hok
  have hfit := fidK6BufOk_fit hok; rw [hmv_eq] at hmv_lo hmv_hi hfit
  have hlb : scrb.length = scr0.length := hinv.pre.len
  have hnant_lo := hinv.nant_lo; have hnant_hi := hinv.nant_hi
  dsimp only
  let scr7 := assignD7bScr7 scrb mv lit rsn_cid off nc nant tk'
  have hlen7 : scr7.length = scr0.length := by simp [scr7, assignD7bScr7, hlb]
  have hpres7 : ∀ idx < scr0.length,
      idx ≠ fkhNc → idx ≠ fkhTicks → idx ≠ fkhAlen → idx ≠ fkhNunits →
      idx ≠ 4224 + 29 * mv.toNat + nc.toNat → idx ≠ 4224 + 33 * mv.toNat + nc.toNat →
      idx ≠ 4224 + 37 * mv.toNat + nc.toNat →
      idx ≠ 4224 + 47 * mv.toNat + off.toNat →
      idx ≠ 4224 + 47 * mv.toNat + off.toNat + 1 →
      scr7[idx]? = scrb[idx]? := fun idx _ h1 h2 h3 _ h5 h6 h7 h8 h9 => by
    dsimp only [scr7, assignD7bScr7]
    rw [List.getElem?_set_ne h1.symm, List.getElem?_set_ne h7.symm,
      List.getElem?_set_ne h6.symm, List.getElem?_set_ne h5.symm,
      List.getElem?_set_ne h3.symm, List.getElem?_set_ne h9.symm,
      List.getElem?_set_ne h8.symm, List.getElem?_set_ne h2.symm]
  have hnu_eq : scr7[fkhNunits]?.getD 0#32 = scr0[fkhNunits]?.getD 0#32 := by
    have h1 : scr7[fkhNunits]? = scrb[fkhNunits]? := by
      dsimp only [scr7, assignD7bScr7]; unfold fkhNunits
      rw [List.getElem?_set_ne (by unfold fkhNc; omega),
        List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
        List.getElem?_set_ne (by omega), List.getElem?_set_ne (by unfold fkhAlen; omega),
        List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
        List.getElem?_set_ne (by unfold fkhTicks; omega)]
    have h2 := hinv.pre.pres fkhNunits (by unfold fkhNunits; omega)
      (by unfold fkhNunits; omega) (by unfold fkhNunits; omega)
      (by unfold fkhNunits; omega) (by unfold fkhNunits; omega)
    rw [h1, h2]
  have hnc7 : scr7[fkhNc]?.getD 0#32 = nc + 1#32 := by
    dsimp only [scr7, assignD7bScr7]
    rw [List.getElem?_set_self (by simp [hlb]; unfold fkhNc; omega), Option.getD_some]
  have hal7 : scr7[fkhAlen]?.getD 0#32 = off + 1#32 + nant := by
    dsimp only [scr7, assignD7bScr7]
    rw [List.getElem?_set_ne (by decide), List.getElem?_set_ne (by unfold fkhAlen; omega),
      List.getElem?_set_ne (by unfold fkhAlen; omega),
      List.getElem?_set_ne (by unfold fkhAlen; omega),
      List.getElem?_set_self (by simp [hlb]; unfold fkhAlen; omega), Option.getD_some]
  have hoff7 : scr7[4224 + 29 * mv.toNat + nc.toNat]?.getD 0#32 = off := by
    dsimp only [scr7, assignD7bScr7]
    rw [List.getElem?_set_ne (by unfold fkhNc; omega), List.getElem?_set_ne (by omega),
      List.getElem?_set_ne (by omega),
      List.getElem?_set_self (by simp [hlb]; omega), Option.getD_some]
  have hmeta7 : scr7[4224 + 33 * mv.toNat + nc.toNat]?.getD 0#32 = (1#32 ||| 0x40000000#32) := by
    dsimp only [scr7, assignD7bScr7]
    rw [List.getElem?_set_ne (by unfold fkhNc; omega), List.getElem?_set_ne (by omega),
      List.getElem?_set_self (by simp [hlb]; omega), Option.getD_some]
  have haux7 : scr7[4224 + 37 * mv.toNat + nc.toNat]?.getD 0#32 = nant := by
    dsimp only [scr7, assignD7bScr7]
    rw [List.getElem?_set_ne (by unfold fkhNc; omega),
      List.getElem?_set_self (by simp [hlb]; omega), Option.getD_some]
  have har07 : scr7[4224 + 47 * mv.toNat + off.toNat]?.getD 0#32 = lit := by
    dsimp only [scr7, assignD7bScr7]
    rw [List.getElem?_set_ne (by unfold fkhNc; omega), List.getElem?_set_ne (by omega),
      List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
      List.getElem?_set_ne (by unfold fkhAlen; omega), List.getElem?_set_ne (by omega),
      List.getElem?_set_self (by simp [hlb]; omega), Option.getD_some]
  have har17 : scr7[4224 + 47 * mv.toNat + off.toNat + 1]?.getD 0#32 = rsn_cid := by
    dsimp only [scr7, assignD7bScr7]
    rw [List.getElem?_set_ne (by unfold fkhNc; omega), List.getElem?_set_ne (by omega),
      List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
      List.getElem?_set_ne (by unfold fkhAlen; omega),
      List.getElem?_set_self (by simp [hlb]; omega), Option.getD_some]
  have hnu_eq' : scr7[fkhNunits]? = scr0[fkhNunits]? := by
    have h1 : scr7[fkhNunits]? = scrb[fkhNunits]? := by
      dsimp only [scr7, assignD7bScr7]; unfold fkhNunits
      rw [List.getElem?_set_ne (by unfold fkhNc; omega),
        List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
        List.getElem?_set_ne (by omega), List.getElem?_set_ne (by unfold fkhAlen; omega),
        List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
        List.getElem?_set_ne (by unfold fkhTicks; omega)]
    exact h1.trans (hinv.pre.pres fkhNunits (by unfold fkhNunits; omega)
      (by unfold fkhNunits; omega) (by unfold fkhNunits; omega)
      (by unfold fkhNunits; omega) (by unfold fkhNunits; omega))
  refine ⟨hlen7, hnu_eq, ?_, fun hnu_lt => ?_⟩
  · exact assign_d7b_commit_ok hmv_eq hok hlit_lt hlvl0 hrsn_ne hnc_eq hoff_eq hroff_eq
      hrsz_eq hrsn_lt hnc_lt hoff_fit hinv hlen7
      (fun idx hi h1 h2 h3 h4 h5 h6 h7 _ h9 h10 => hpres7 idx hi h1 h2 h3 h4 h5 h6 h7 h9 h10)
      hnc7 hal7 hoff7 hmeta7 haux7 har07 har17 (Or.inl hnu_eq')
  · exact assign_d7b_commit_ok hmv_eq hok hlit_lt hlvl0 hrsn_ne hnc_eq hoff_eq hroff_eq
      hrsz_eq hrsn_lt hnc_lt hoff_fit hinv (by rw [List.length_set, List.length_set, hlen7])
      (fun idx hi h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 => by
        rw [List.getElem?_set_ne h4.symm, List.getElem?_set_ne (h8 hnu_lt).symm]
        exact hpres7 idx hi h1 h2 h3 h4 h5 h6 h7 h9 h10)
      (by rw [List.getElem?_set_ne (by decide), List.getElem?_set_ne (by unfold fkhNc; omega)]
          exact hnc7)
      (by rw [List.getElem?_set_ne (by decide), List.getElem?_set_ne (by unfold fkhAlen; omega)]
          exact hal7)
      (by rw [List.getElem?_set_ne (by unfold fkhNunits; omega), List.getElem?_set_ne (by omega)]
          exact hoff7)
      (by rw [List.getElem?_set_ne (by unfold fkhNunits; omega), List.getElem?_set_ne (by omega)]
          exact hmeta7)
      (by rw [List.getElem?_set_ne (by unfold fkhNunits; omega), List.getElem?_set_ne (by omega)]
          exact haux7)
      (by rw [List.getElem?_set_ne (by unfold fkhNunits; omega), List.getElem?_set_ne (by omega)]
          exact har07)
      (by rw [List.getElem?_set_ne (by unfold fkhNunits; omega), List.getElem?_set_ne (by omega)]
          exact har17)
      (Or.inr ⟨hnu_lt,
        by rw [List.getElem?_set_self (by rw [List.length_set, hlen7]; unfold fkhNunits; omega),
          Option.getD_some],
        by rw [List.getElem?_set_ne (by unfold fkhNunits; omega),
          List.getElem?_set_self (by rw [hlen7]; omega), Option.getD_some]⟩)

private theorem assign_pre3_ok {scr pk1 pk2 pk3 : List (BitVec 32)} {mv lit te : BitVec 32}
    (_hmv_lo : 256 ≤ mv.toNat) (hlit_lt : lit.toNat < 2 * mv.toNat)
    (hfit : 4224 + 47 * mv.toNat + (scr[fkhAcap]?.getD 0#32).toNat ≤ scr.length)
    (hpk1 : pk1 = scr.set (4224 + 9 * mv.toNat + lit.toNat) 1#32)
    (hpk2 : pk2 = pk1.set (4224 + 9 * mv.toNat + (lit ^^^ 1#32).toNat) 2#32)
    (hpk3 : pk3 = pk2.set (4224 + lit.toNat / 2)
      (pk2[4195]'(by rw [hpk2, hpk1, List.length_set, List.length_set]; omega))) :
    pk2[4195]'(by rw [hpk2, hpk1, List.length_set, List.length_set]; omega) =
      scr[fkhLvl]?.getD 0#32 ∧ AssignPreKeep scr mv lit te pk3 := by
  have hxor_eq : (lit ^^^ 1#32).toNat = lit.toNat ^^^ 1 := by
    rw [fa1_bv32_xor1_toNat, fa1_nat_xor1_eq]
  have hxor_lt : lit.toNat ^^^ 1 < 2 * mv.toNat := fa1_nat_xor1_lt hlit_lt
  have hne_lx : lit.toNat ≠ lit.toNat ^^^ 1 := by have := fa1_nat_xor1_eq lit.toNat; omega
  have hpk1_len : pk1.length = scr.length := by rw [hpk1, List.length_set]
  have hpk2_len : pk2.length = scr.length := by rw [hpk2, List.length_set, hpk1_len]
  have hpk3_len : pk3.length = scr.length := by rw [hpk3, List.length_set, hpk2_len]
  have hpk2_4195 : pk2[4195]'(by rw [hpk2_len]; omega) = scr[fkhLvl]?.getD 0#32 := by
    have h1 : pk2[4195]? = scr[4195]? := by
      rw [hpk2, hpk1, List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
    unfold fkhLvl
    rw [← Option.some_inj, ← List.getElem?_eq_getElem, h1,
      List.getElem?_eq_getElem (by omega), Option.getD_some]
  refine ⟨hpk2_4195, hpk3_len, fun idx hi h1 h2 h3 _ => ?_, ?_, ?_, ?_⟩
  · rw [hpk3, List.getElem?_set_ne (by omega), hpk2, hxor_eq,
      List.getElem?_set_ne (by omega), hpk1, List.getElem?_set_ne (by omega)]
  · rw [hpk3, List.getElem?_set_ne (by omega), hpk2, hxor_eq,
      List.getElem?_set_ne (by omega), hpk1, List.getElem?_set_self (by omega), Option.getD_some]
  · rw [hpk3, List.getElem?_set_ne (by omega), hpk2, hxor_eq,
      List.getElem?_set_self (by rw [hpk1_len]; omega), Option.getD_some]
  · rw [hpk3, List.getElem?_set_self (by rw [hpk2_len]; omega), Option.getD_some, hpk2_4195]

private theorem assignPreKeep_getElem {scr scra : List (BitVec 32)} {mv lit te : BitVec 32}
    (hk : AssignPreKeep scr mv lit te scra) {idx : Nat} (hi : idx < scra.length)
    (h1 : idx ≠ 4224 + 9 * mv.toNat + lit.toNat)
    (h2 : idx ≠ 4224 + 9 * mv.toNat + (lit.toNat ^^^ 1))
    (h3 : idx ≠ 4224 + lit.toNat / 2)
    (h4 : idx < 4224 + 47 * mv.toNat + (scr[fkhAlen]?.getD 0#32).toNat) :
    scra[idx]'hi = scr[idx]?.getD 0#32 := by
  have hp := hk.pres idx (hk.len ▸ hi) h3 h1 h2 h4
  rw [← Option.some_inj, ← List.getElem?_eq_getElem, hp,
    List.getElem?_eq_getElem (hk.len ▸ hi), Option.getD_some]

private theorem d7b_ol_sem {scr scrl : List (BitVec 32)}
    {mv lit te rsn_cid roff off nc rsz nant j : BitVec 32}
    (hmv_eq : scr[fkhMaxV]?.getD 0#32 = mv) (hlit_lt : lit.toNat < 2 * mv.toNat)
    (hnc_eq : nc = scr[fkhNc]?.getD 0#32)
    (hroff_eq : roff = scr[4224 + 29 * mv.toNat + rsn_cid.toNat]?.getD 0#32)
    (hrsz_eq : rsz = scr[4224 + 33 * mv.toNat + rsn_cid.toNat]?.getD 0#32 &&& 0xFFFF#32)
    (hrsn_lt : rsn_cid.toNat < nc.toNat) (hj_lt : j.toNat < rsz.toNat)
    (hinvl : D7bLoopInv scr mv lit te rsn_cid roff off nc rsz nant j true scrl)
    (hi_ol : 4224 + 47 * mv.toNat + roff.toNat + j.toNat < scrl.length)
    (hcl : DefK6ClausesOk scr) :
    scrl[4224 + 47 * mv.toNat + roff.toNat + j.toNat]'hi_ol =
      scr[4224 + 47 * mv.toNat + roff.toNat + j.toNat]?.getD 0#32 := by
  have hxor_lt : lit.toNat ^^^ 1 < 2 * mv.toNat := fa1_nat_xor1_lt hlit_lt
  have hlt_c := (hcl.2.2.1 rsn_cid.toNat (by rw [← hnc_eq]; exact hrsn_lt)).1
  have hlt_al : roff.toNat + j.toNat < (scr[fkhAlen]?.getD 0#32).toNat := by
    have h1 : dk6Off scr rsn_cid.toNat = roff.toNat := by
      dsimp only [dk6Off]; rw [hmv_eq, ← hroff_eq]
    have h2 : dk6Sz scr rsn_cid.toNat = rsz.toNat := by
      dsimp only [dk6Sz, dk6Meta]; rw [hmv_eq, ← hrsz_eq]
    dsimp only [dk6End] at hlt_c; rw [h1, h2] at hlt_c; split at hlt_c <;> omega
  exact assignPreKeep_getElem hinvl.pre hi_ol (by omega) (by omega) (by omega) (by omega)

private theorem d7b_dst_idx {mv off nant : BitVec 32}
    (hfit : 4224 + 47 * mv.toNat + off.toNat + 1 + nant.toNat < 2 ^ 32) :
    (((4224#32 + 47#32 * mv + off) + 1#32) + nant).toNat =
      4224 + 47 * mv.toNat + off.toNat + 1 + nant.toNat := by
  rw [scr_bv32_add (by rw [scr_bv32_add1 (by rw [scr_off_k_add 47 (by omega)]; omega),
        scr_off_k_add 47 (by omega)]; omega),
    scr_bv32_add1 (by rw [scr_off_k_add 47 (by omega)]; omega), scr_off_k_add 47 (by omega)]

private theorem assign_mid_inv_fwd {Γ : Env} {Q : Post []} {X : XPost}
    {h : FullHdr} {hp : BitVec 64}
    {R : Mem 64 → Prop} {scr : List (BitVec 32)} {mv lit rsn_cid : BitVec 32}
    (Jout : Cont [i32])
    (hJout : ∀ rsn' scrm mm, AssignMid scr mv lit rsn_cid rsn' scrm →
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scrm ⋆ R) mm → Jout (rsn', ()) mm)
    (e : Tup Cont [[i32]] → Expr Val Cont []) (me : Mem 64)
    (he : ∀ Jsub : Cont [i32],
      (∀ rsn' scrm mm, AssignMid scr mv lit rsn_cid rsn' scrm →
        (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scrm ⋆ R) mm → Jsub (rsn', ()) mm) →
      wp Γ Q X (e (Jsub, ())) me) :
    wp Γ Q X (Expr.group (fun _ : Tup Cont [[i32]] =>
      Blocks.cons (fun p : Tup Val [i32] => Expr.jump Jout (Arg.var p.fst, ())) Blocks.nil) e) me :=
  wp_join_state1 (t := i32) (α := BitVec 32 × List (BitVec 32)) (fun st => st.1)
    (fun st mj => AssignMid scr mv lit rsn_cid st.1 st.2 ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf st.2 ⋆ R) mj)
    (fun _ ⟨r', s'⟩ m' ⟨hm', hm'm⟩ => by
      rw [Blocks.get_here]; exact FC.Head.head_wp_jump rfl rfl (hJout r' s' m' hm' hm'm))
    (fun Js hJs => he Js fun r' s' m' hm' hm'm => hJs (r', s') m' ⟨hm', hm'm⟩)

private theorem assign_pkc_ok {scrm pka pkb pkc : List (BitVec 32)} {mv lit rsn' te : BitVec 32}
    (hmv_lo : 256 ≤ mv.toNat) (hlit_lt : lit.toNat < 2 * mv.toNat) (hte_lt : te.toNat < mv.toNat)
    (hlen : 4224 + 6 * mv.toNat ≤ scrm.length)
    (hpka : pka = scrm.set (4224 + mv.toNat + lit.toNat / 2) rsn')
    (hpkb : pkb = pka.set (4224 + 5 * mv.toNat + te.toNat) lit)
    (hpkc : pkc = pkb.set 4197 (te + 1#32)) :
    (∀ idx < scrm.length, idx ≠ fkhTrlEnd →
      idx ≠ 4224 + mv.toNat + lit.toNat / 2 →
      idx ≠ 4224 + 5 * mv.toNat + te.toNat → pkc[idx]? = scrm[idx]?) ∧
    pkc[4224 + mv.toNat + lit.toNat / 2]? = some rsn' ∧
    pkc[4224 + 5 * mv.toNat + te.toNat]?.getD 0#32 = lit ∧
    pkc[fkhTrlEnd]?.getD 0#32 = te + 1#32 := by
  refine ⟨fun idx _ h1 h2 h3 => ?_, ?_, ?_, ?_⟩
  · rw [hpkc, hpkb, hpka, List.getElem?_set_ne (by unfold fkhTrlEnd at h1; omega),
      List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
  · rw [hpkc, hpkb, hpka, List.getElem?_set_ne (by omega),
      List.getElem?_set_ne (by omega), List.getElem?_set_self (by omega)]
  · rw [hpkc, hpkb, List.getElem?_set_ne (by omega),
      List.getElem?_set_self (by rw [hpka, List.length_set]; omega), Option.getD_some]
  · unfold fkhTrlEnd
    rw [hpkc, List.getElem?_set_self
      (by rw [hpkb, hpka, List.length_set, List.length_set]; omega), Option.getD_some]

private c0_subexpr_slice! assignPrologueSub from kissat_def_kitten_assign_body at []
  cut [cont at [to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_group]]

private theorem assign_prologue_wp {Γ : Env} {Q : Post []} {X : XPost}
    {hp : BitVec 64} {lit : BitVec 32} {h : FullHdr}
    {scr : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    {cont : Val i64 → Val i32 → Val i32 → Val i32 → Val i32 → Val i32 → Val i32 →
      Val i32 → Expr Val Cont []}
    (hok : FidK6BufOk scr)
    (hm : (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr ⋆ R) m)
    (hnoop : (2 * (scr[fkhMaxV]?.getD 0#32).toNat ≤ lit.toNat ∨
      (scr[fkhMaxV]?.getD 0#32).toNat ≤ (scr[fkhTrlEnd]?.getD 0#32).toNat) → Q () m)
    (hCont : ∀ (mv te clvl : BitVec 32) (pk3 : List (BitVec 32)) (m3 : Mem 64),
      scr[fkhMaxV]?.getD 0#32 = mv →
      scr[fkhTrlEnd]?.getD 0#32 = te →
      scr[fkhLvl]?.getD 0#32 = clvl →
      256 ≤ mv.toNat → mv.toNat ≤ 8192 →
      lit.toNat < 2 * mv.toNat → te.toNat < mv.toNat →
      4224 + 47 * mv.toNat + (scr[fkhAcap]?.getD 0#32).toNat ≤ scr.length →
      pk3.length = scr.length →
      AssignPreKeep scr mv lit te pk3 →
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf pk3 ⋆ R) m3 →
      wp Γ Q X (cont h.scratch_buf mv te (lit >>> 1) (4224 + mv) (4224 + 5 * mv)
        (4224 + 6 * mv) clvl) m3) :
    wp Γ Q X (assignPrologueSub hp lit cont) m := by
  have hmv_lo := fidK6BufOk_mv_lo hok; have hmv_hi := fidK6BufOk_mv_hi hok
  have hfit := fidK6BufOk_fit hok
  have h4214 : 4214 < scr.length := by unfold fkhMaxV at *; omega
  have h4197 : 4197 < scr.length := by omega
  generalize hmv_def : scr[4214]'h4214 = mv
  generalize hte_def : scr[4197]'h4197 = te
  have hmv_eq : scr[fkhMaxV]?.getD 0#32 = mv := by
    unfold fkhMaxV; rw [List.getElem?_eq_getElem h4214, Option.getD_some, hmv_def]
  have hte_eq : scr[fkhTrlEnd]?.getD 0#32 = te := by
    unfold fkhTrlEnd; rw [List.getElem?_eq_getElem h4197, Option.getD_some, hte_def]
  rw [hmv_eq] at hmv_lo hmv_hi hfit
  have hret_noop : (2 * mv.toNat ≤ lit.toNat ∨ mv.toNat ≤ te.toNat) → Q () m := by
    rw [← hmv_eq, ← hte_eq]; exact hnoop
  unfold assignPrologueSub
  sym =>
    fsteps_nogrp
    · ftactic =>
        have h2 : (mv <<< 1#32).toNat = 2 * mv.toNat := fa1_bv32_shl1 (by omega)
        have hge : ((scr[4214]'h4214) <<< 1#32).toNat ≤ lit.toNat := by assumption
        rw [hmv_def] at hge
        exact hret_noop (Or.inl (by omega))
    · ftactic =>
        have hge : (scr[4214]'h4214).toNat ≤ (scr[4197]'h4197).toNat := by assumption
        rw [hmv_def, hte_def] at hge
        exact hret_noop (Or.inr hge)
    · ftactic =>
        have hlit_lt : lit.toNat < 2 * mv.toNat := by
          have h2 : (mv <<< 1#32).toNat = 2 * mv.toNat := fa1_bv32_shl1 (by omega)
          have hnot : ¬ ((scr[4214]'h4214) <<< 1#32).toNat ≤ lit.toNat := by assumption
          rw [hmv_def] at hnot; omega
        have hte_lt : te.toNat < mv.toNat := by
          have hnot : ¬ (scr[4214]'h4214).toNat ≤ (scr[4197]'h4197).toNat := by assumption
          rw [hmv_def, hte_def] at hnot; omega
        generalize hv_def : (lit >>> (1 : Nat)) = v
        have hv_def32 : lit >>> 1#32 = v := hv_def
        have hv_n : v.toNat = lit.toNat / 2 := by rw [← hv_def32]; exact fa1_bv32_lshr1 lit
        have hv_lt : v.toNat < mv.toNat := by omega
        have hln_lt : (lit ^^^ 1#32).toNat < 2 * mv.toNat := fa1_bv32_xor1_lt lit hlit_lt
        have hv0_n : (4224#32 + 9#32 * mv + lit).toNat = 4224 + 9 * mv.toNat + lit.toNat :=
          fa1_k6_off_add mv lit (k := 9) hmv_hi (by decide) (by omega)
        have hv1_n : (4224#32 + 9#32 * mv + (lit ^^^ 1#32)).toNat =
            4224 + 9 * mv.toNat + (lit ^^^ 1#32).toNat :=
          fa1_k6_off_add mv (lit ^^^ 1#32) (k := 9) hmv_hi (by decide) (by omega)
        have hlv_n : (4224#32 + v).toNat = 4224 + v.toNat := by
          have := fa1_k6_off_add mv v (k := 0) hmv_hi (by decide) (by omega); simpa using this
        have hv0_lt : (4224#32 + 9#32 * (scr[4214]'h4214) + lit).toNat < scr.length := by
          rw [hmv_def, hv0_n]; omega
        have hv1_lt : (4224#32 + 9#32 * (scr[4214]'h4214) + (lit ^^^ 1#32)).toNat < scr.length := by
          rw [hmv_def, hv1_n]; omega
        have hlv_lt : (4224#32 + (lit >>> (1 : Nat))).toNat < scr.length := by
          rw [hv_def, hlv_n]; omega
        sym =>
          fsteps_nogrp
          ftactic =>
            rename_i _ pk1 hpk1 _ _ _ pk2 hpk2 _ _ m3 pk3 hpk3 _ _
            have hpk1' : pk1 = scr.set (4224 + 9 * mv.toNat + lit.toNat) 1#32 := by
              simpa only [hmv_def] using hpk1
            have hpk2' : pk2 = pk1.set (4224 + 9 * mv.toNat + (lit ^^^ 1#32).toNat) 2#32 := by
              simpa only [hmv_def] using hpk2
            have hpk1_len : pk1.length = scr.length := by rw [hpk1', List.length_set]
            have hpk2_len : pk2.length = scr.length := by rw [hpk2', List.length_set, hpk1_len]
            have hpk3_len : pk3.length = scr.length := by rw [hpk3, List.length_set, hpk2_len]
            have h4195_pk2 : 4195 < pk2.length := by rw [hpk2_len]; omega
            have hpk3' : pk3 = pk2.set (4224 + lit.toNat / 2) (pk2[4195]'h4195_pk2) := by
              have hidx_v : (4224 + (lit >>> (1 : Nat)).toNat) % 2 ^ 32 = 4224 + lit.toNat / 2 := by
                rw [hv_def, hv_n]; omega
              have hidx_v2 : 4224 + v.toNat = 4224 + lit.toNat / 2 := by rw [hv_n]
              simpa only [hidx_v, hidx_v2, ← hpk2'] using hpk3
            have ⟨hpk2_4195, hpre3⟩ :=
              assign_pre3_ok (te := te) hmv_lo hlit_lt hfit hpk1' hpk2' hpk3'
            have hm3 : (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf pk3 ⋆ R) m3 := by framecalc
            dsimp only
            have hget_4195 :
                (pk1.set (4224 + 9 * (scr[4214]'h4214).toNat + (lit ^^^ 1#32).toNat) 2#32)[4195]'(by
                  rw [List.length_set, hpk1_len]; omega) = pk2[4195]'h4195_pk2 := by
              congr 1; exact hpk2.symm
            rw [hget_4195]
            have hc := hCont mv te (pk2[4195]'h4195_pk2) pk3 m3
              hmv_eq hte_eq hpk2_4195.symm hmv_lo hmv_hi hlit_lt hte_lt hfit
              hpk3_len hpre3 hm3
            rw [← hmv_def, ← hte_def, hv_def] at hc
            exact hc

/-- FrameCalc WP soundness proof of `kissat_def_kitten_assign` against `defKittenAssignSpec`. -/
public theorem kissat_def_kitten_assign_wp (Γ : Env)
    (hTicks : Γ.Has "kissat_def_kitten_add_ticks" defKittenAddTicksSpec) :
    ∀ a m Q X, defKittenAssignSpec a m Q X →
      Func.wp Γ kissat_def_kitten_assign_body a m Q X := by
  rintro ⟨hp, lit, rsn_cid, ⟨⟩⟩ m Q X ⟨h, scr, R, hok, hm, hQ⟩
  have hlen_lt := fidK6BufOk_len_lt hok
  have hnoop : (2 * (scr[fkhMaxV]?.getD 0#32).toNat ≤ lit.toNat ∨
      (scr[fkhMaxV]?.getD 0#32).toNat ≤ (scr[fkhTrlEnd]?.getD 0#32).toNat) → Q () m := fun hbad =>
    hQ scr m hok
      ⟨rfl, fun _ _ _ _ _ _ _ _ => rfl, Nat.le_refl _, Nat.le_refl _,
       fun _ _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl,
       fun _ _ => ⟨rfl, rfl, rfl⟩, fun _ _ => rfl⟩
      (Nat.le_refl _)
      (fun hpre => by
        have hnv_le := hpre.1.1
        have hlt := hpre.2.2.2.2.2.1
        have hte_lt_nv := dk6_te_lt_nv_of_unass hpre.2.2.2.2.1 hlt hpre.2.2.2.2.2.2.1
        rcases hbad with h1 | h2 <;> omega) hm
  unfold Func.wp
  rw [assignPrologueSub_eq]
  refine assign_prologue_wp hok hm hnoop ?_
  intro mv te clvl pk3 m3 hmv_eq hte_eq hclvl_eq hmv_lo hmv_hi hlit_lt hte_lt hfit
    hpk3_len hpre3 hm3
  let v := lit >>> 1#32
  have hv_n : v.toNat = lit.toNat / 2 := fa1_bv32_lshr1 lit
  have hv_lt : v.toNat < mv.toNat := by omega
  have hln_lt : (lit ^^^ 1#32).toNat < 2 * mv.toNat := fa1_bv32_xor1_lt lit hlit_lt
  have hxor_lt : lit.toNat ^^^ 1 < 2 * mv.toNat := fa1_nat_xor1_lt hlit_lt
  have hnc_le := hok.2.2.2.2.1; have hal_le := hok.2.2.2.2.2.1
  rw [hmv_eq] at hnc_le
  have hmid_skip : ∀ (scra : List (BitVec 32)), AssignPreKeep scr mv lit te scra →
      AssignMid scr mv lit rsn_cid rsn_cid scra :=
    fun scra hka => assignMid_of_preKeep hmv_eq hok hlit_lt hka
  exact (by
            refine wp_join_state1 (t := i32) (α := BitVec 32 × List (BitVec 32)) (fun st => st.1)
              (fun st mj => AssignMid scr mv lit rsn_cid st.1 st.2 ∧
                (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf st.2 ⋆ R) mj) ?_ ?_
            · rintro _ ⟨rsn', scrm⟩ mm ⟨hmid, hmm⟩
              dsimp only at hmid hmm
              rw [Blocks.get_here]
              have hlm : scrm.length = scr.length := hmid.frame.1
              have hte_m : scrm[fkhTrlEnd]?.getD 0#32 = te := by rw [hmid.te_eq, hte_eq]
              have hrs_n : (4224#32 + mv + v).toNat = 4224 + mv.toNat + v.toNat := by
                have := fa1_k6_off_add mv v (k := 1) hmv_hi (by decide) (by omega); simpa using this
              have htr_n : (4224#32 + 5#32 * mv + te).toNat = 4224 + 5 * mv.toNat + te.toNat :=
                fa1_k6_off_add mv te (k := 5) hmv_hi (by decide) (by omega)
              have hfl_n : (4224#32 + 6#32 * mv + v).toNat = 4224 + 6 * mv.toNat + v.toNat :=
                fa1_k6_off_add mv v (k := 6) hmv_hi (by decide) (by omega)
              have hrs_lt : (4224#32 + mv + v).toNat < scrm.length := by rw [hlm, hrs_n]; omega
              have htr_lt : (4224#32 + 5#32 * mv + te).toNat < scrm.length := by
                rw [hlm, htr_n]; omega
              sym =>
                fsteps_nogrp
                ftactic =>
                  rename_i _ pka hpka _ _ _ pkb hpkb _ _ _ pkc hpkc _ _
                  have hlc : pkc.length = scrm.length := by
                    rw [hpkc, hpkb, hpka, List.length_set, List.length_set, List.length_set]
                  refine wp_join0
                    (fun mj => ∃ scrj : List (BitVec 32), scrj.length = scrm.length ∧
                      (∀ idx < scrm.length, idx ≠ fkhTrlEnd → idx ≠ fkhUnass →
                        idx ≠ 4224 + mv.toNat + lit.toNat / 2 →
                        idx ≠ 4224 + 5 * mv.toNat + te.toNat →
                        scrj[idx]? = scrm[idx]?) ∧
                      scrj[4224 + mv.toNat + lit.toNat / 2]? = some rsn' ∧
                      scrj[4224 + 5 * mv.toNat + te.toNat]?.getD 0#32 = lit ∧
                      scrj[fkhTrlEnd]?.getD 0#32 = te + 1#32 ∧
                      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scrj ⋆ R) mj) ?_ ?_
                  · rintro _ mj ⟨scrj, hlj, hprj, hrsj, htrj, htej, hmj⟩
                    have hfl_lt : (4224#32 + 6#32 * mv + v).toNat < scrj.length := by
                      rw [hlj, hlm, hfl_n]; omega
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        refine wp_join_state_pure (ts := [i32]) (α := BitVec 32)
                          (fun nfl => (nfl, ()))
                          (fun nfl => (nfl &&& 2#32) =
                            (scrm[4224 + 6 * mv.toNat + lit.toNat / 2]?.getD 0#32 &&& 2#32)) ?_ ?_
                        · intro _ nfl hnfl
                          sym =>
                            fsteps
                            ftactic =>
                              rename_i pkf hpkf _ _
                              change pkf =
                                scrj.set (4224 + 6 * mv.toNat + lit.toNat / 2) nfl at hpkf
                              have ⟨hbuf', hfr', hnu', hsem'⟩ := assign_commit_finish (scr' := pkf)
                                hmv_eq hte_eq hok hlit_lt hte_lt hmid
                                (by rw [hpkf, List.length_set, hlj])
                                (fun idx hi h1 h2 h3 h4 h5 => by
                                  rw [hpkf, List.getElem?_set_ne (by omega)]
                                  exact hprj idx hi h1 h2 h3 h4)
                                (by rw [hpkf, List.getElem?_set_ne (by omega)]; exact hrsj)
                                (by rw [hpkf, List.getElem?_set_ne (by omega)]; exact htrj)
                                (by rw [hpkf, List.getElem?_set_ne (by unfold fkhTrlEnd; omega)]
                                    exact htej)
                                (by rw [hpkf, List.getElem?_set_self (by rw [hlj, hlm]; omega),
                                  Option.getD_some]; exact hnfl)
                              exact hQ pkf _ hbuf' hfr' hnu' hsem' (by framecalc)
                        · intro Jf hJf
                          have hfl_eq :
                              scrj[4224 + 6 * mv.toNat + lit.toNat / 2]'(by rw [hlj, hlm]; omega) =
                              scrm[4224 + 6 * mv.toNat + lit.toNat / 2]?.getD 0#32 := by
                            have h1 := hprj (4224 + 6 * mv.toNat + lit.toNat / 2)
                              (by rw [hlm]; omega)
                              (by unfold fkhTrlEnd; omega) (by unfold fkhUnass; omega)
                              (by omega) (by omega)
                            rw [← Option.some_inj, ← List.getElem?_eq_getElem, h1,
                              List.getElem?_eq_getElem (by rw [hlm]; omega), Option.getD_some]
                          sym =>
                            fsteps
                            · ftactic => rw [hfl_eq]; exact bit2_or1 _
                            · ftactic => rw [hfl_eq]; exact bit2_andnot1 _
                  · intro J0 hJ0
                    change pka = scrm.set (4224 + mv.toNat + lit.toNat / 2) rsn' at hpka
                    change pkb = pka.set (4224 + 5 * mv.toNat + te.toNat) lit at hpkb
                    change pkc = pkb.set 4197 (te + 1#32) at hpkc
                    have ⟨hpkc_base, hpkc_rs, hpkc_tr, hpkc_te⟩ :=
                      assign_pkc_ok hmv_lo hlit_lt hte_lt (by rw [hlm]; omega) hpka hpkb hpkc
                    sym =>
                      fsteps
                      · ftactic =>
                          rename_i pkd hpkd _ _
                          refine ⟨pkd, by rw [hpkd, List.length_set, hlc],
                            fun idx hi h1 h2 h3 h4 => by
                              rw [hpkd, List.getElem?_set_ne (by unfold fkhUnass at h2; omega)]
                              exact hpkc_base idx hi h1 h3 h4,
                            by rw [hpkd, List.getElem?_set_ne (by omega)]; exact hpkc_rs,
                            by rw [hpkd, List.getElem?_set_ne (by omega)]; exact hpkc_tr,
                            by rw [hpkd, List.getElem?_set_ne (by unfold fkhTrlEnd; omega)]
                               exact hpkc_te,
                            by framecalc⟩
                      · ftactic =>
                          exact ⟨pkc, hlc, fun idx hi h1 _ h3 h4 => hpkc_base idx hi h1 h3 h4,
                            hpkc_rs, hpkc_tr, hpkc_te, by framecalc⟩
            · intro Jd hJd
              have hJd_skip : ∀ (scra : List (BitVec 32)) (ma : Mem 64),
                  AssignPreKeep scr mv lit te scra →
                  (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scra ⋆ R) ma →
                  Jd (rsn_cid, ()) ma :=
                fun scra ma hka hma => hJd (rsn_cid, scra) ma ⟨hmid_skip scra hka, hma⟩
              open FC.Head in
              refine scr_jnz_eq_imm (fun hlvl0 => ?_)
                (fun _ => head_wp_jump rfl rfl (hJd_skip pk3 m3 hpre3 hm3))
              refine scr_jnz_ne (fun hrsn_ne => ?_)
                (fun _ => head_wp_jump rfl rfl (hJd_skip pk3 m3 hpre3 hm3))
              have hlvl0_s : scr[fkhLvl]?.getD 0#32 = 0#32 := hclvl_eq.trans hlvl0
              refine head_wp_shl_imm rfl rfl ?_
              refine scr_imm_load_wp (n := 4193) rfl (by rw [hpk3_len]; omega) hm3 ?_
              refine assign_mid_inv_fwd Jd
                (fun r' s' m' hm' hm'm => hJd (r', s') m' ⟨hm', hm'm⟩) _ _ fun J1 hJ1 => ?_
              refine scr_jnz_ult (fun hrsn_lt => ?_)
                (fun _ => head_wp_jump rfl rfl (hJ1 rsn_cid pk3 _ (hmid_skip pk3 hpre3) hm3))
              refine scr_jnz_ult (fun hnc_lt => ?_)
                (fun _ => head_wp_jump rfl rfl (hJ1 rsn_cid pk3 _ (hmid_skip pk3 hpre3) hm3))
              have hmc_n : (mv <<< (2 : Nat)).toNat = 4 * mv.toNat := by
                rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mul_comm,
                  Nat.mod_eq_of_lt (by omega)]
              let nc := pk3[4193]'(by rw [hpk3_len]; omega)
              change rsn_cid.toNat < nc.toNat at hrsn_lt
              change nc.toNat < (mv <<< (2 : Nat)).toNat at hnc_lt
              rw [hmc_n] at hnc_lt
              have hrsn_4 : rsn_cid.toNat < 4 * mv.toNat := Nat.lt_trans hrsn_lt hnc_lt
              have hnc_eq : nc = scr[fkhNc]?.getD 0#32 :=
                assignPreKeep_getElem hpre3 _ (by omega) (by omega) (by omega) (by omega)
              refine head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
                head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
                head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
                head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
                head_wp_mul rfl rfl <| head_wp_add rfl rfl ?_
              have hi33 := scr_reg_lt_ac 33 4 hrsn_4 (hpk3_len ▸ hfit)
              refine scr_off_load_wp (scr_off_k_add_lt 33 hi33 (hpk3_len ▸ hlen_lt)) hi33 hm3 ?_
              refine head_wp_and rfl rfl ?_
              refine assign_mid_inv_fwd J1 hJ1 _ _ fun J2 hJ2 => ?_
              refine scr_jnz_ugt_imm (fun hrsz_gt1 => ?_)
                (fun _ => head_wp_jump rfl rfl (hJ2 rsn_cid pk3 _ (hmid_skip pk3 hpre3) hm3))
              let rsz := (pk3[4224 + 33 * mv.toNat + rsn_cid.toNat]'hi33) &&& 0xFFFF#32
              change 1 < rsz.toNat at hrsz_gt1
              have hrsz_le : rsz.toNat ≤ 65535 := scr_bv32_and_ffff_le _
              have hrsz_eq :
                  rsz = scr[4224 + 33 * mv.toNat + rsn_cid.toNat]?.getD 0#32 &&& 0xFFFF#32 :=
                congrArg (· &&& 0xFFFF#32)
                  (assignPreKeep_getElem hpre3 _ (by omega) (by omega) (by omega) (by omega))
              refine scr_imm_load_wp (n := 4206) rfl (by rw [hpk3_len]; omega) hm3 ?_
              have hi29 := scr_reg_lt_ac 29 4 hrsn_4 (hpk3_len ▸ hfit)
              refine scr_off_load_wp (scr_off_k_add_lt 29 hi29 (hpk3_len ▸ hlen_lt)) hi29 hm3 ?_
              refine scr_imm_load_wp (n := 4207) rfl (by rw [hpk3_len]; omega) hm3 ?_
              refine head_wp_shl_imm rfl rfl ?_
              let off := pk3[4206]'(by rw [hpk3_len]; omega)
              let roff := pk3[4224 + 29 * mv.toNat + rsn_cid.toNat]'hi29
              let acap := pk3[4207]'(by rw [hpk3_len]; omega)
              have hoff_eq : off = scr[fkhAlen]?.getD 0#32 :=
                assignPreKeep_getElem hpre3 _ (by omega) (by omega) (by omega) (by omega)
              have hroff_eq : roff = scr[4224 + 29 * mv.toNat + rsn_cid.toNat]?.getD 0#32 :=
                assignPreKeep_getElem hpre3 _ (by omega) (by omega) (by omega) (by omega)
              have hacap_eq : acap = scr[fkhAcap]?.getD 0#32 :=
                assignPreKeep_getElem hpre3 _ (by omega) (by omega) (by omega) (by omega)
              have hcb_rsn := hok.2.2.2.2.2.2 rsn_cid.toNat (by rw [← hnc_eq]; exact hrsn_lt)
              dsimp only at hcb_rsn; rw [hmv_eq] at hcb_rsn
              refine assign_mid_inv_fwd J2 hJ2 _ _ fun J3 hJ3 => ?_
              refine head_wp_add rfl rfl <| head_wp_add rfl rfl ?_
              refine scr_jnz_ule (fun hoff_fit_raw => ?_)
                (fun _ => head_wp_jump rfl rfl (hJ3 rsn_cid pk3 _ (hmid_skip pk3 hpre3) hm3))
              refine head_wp_add rfl rfl ?_
              refine scr_jnz_ule (fun hroff_fit_raw => ?_)
                (fun _ => head_wp_jump rfl rfl (hJ3 rsn_cid pk3 _ (hmid_skip pk3 hpre3) hm3))
              have hoff_fit : off.toNat + 1 + rsz.toNat ≤ (scr[fkhAcap]?.getD 0#32).toNat := by
                dsimp only [Arg.val] at hoff_fit_raw
                change ((off + 1#32) + rsz).toNat ≤ acap.toNat at hoff_fit_raw
                rw [scr_bv32_add
                    (by rw [scr_bv32_add1 (by rw [hoff_eq]; omega)]; rw [hoff_eq]; omega),
                  scr_bv32_add1 (by rw [hoff_eq]; omega), hacap_eq] at hoff_fit_raw
                exact hoff_fit_raw
              have hroff_fit : roff.toNat + rsz.toNat ≤ (scr[fkhAcap]?.getD 0#32).toNat := by
                have h1 := hcb_rsn.1; rw [← hroff_eq, ← hrsz_eq] at h1; exact h1
              refine wp_loop_break_group (brkTs := [i32, i32, .bool]) (lpTs := [i32, i32])
                (fun (nant, j, au, ()) mb => ∃ scrb,
                  D7bLoopInv scr mv lit te rsn_cid roff off nc rsz nant j au scrb ∧
                  (au = true → j = rsz) ∧
                  (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scrb ⋆ R) mb)
                (fun rem (nant, j, ()) ml => ∃ scrl,
                  D7bLoopInv scr mv lit te rsn_cid roff off nc rsz nant j true scrl ∧
                  rem = rsz.toNat - j.toNat ∧
                  (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scrl ⋆ R) ml) ?_ ?_ ?_
              · rintro _ ⟨nant, j, au, ⟨⟩⟩ mb ⟨scrb, hinvb, hj_done, hmb⟩
                rw [Blocks.get_here]
                refine assign_mid_inv_fwd J3 hJ3 _ _ fun J4 hJ4 => ?_
                refine head_wp_jnz rfl (fun hau => ?_) (fun _ =>
                  head_wp_jump rfl rfl (hJ4 rsn_cid scrb _ (hmid_skip scrb hinvb.pre) hmb))
                have hj_eq : j = rsz := hj_done hau
                subst hj_eq; subst hau
                have hlb : scrb.length = scr.length := hinvb.pre.len
                refine wp_call_of_spec _ _ (hTicks _ _ _ X ?_)
                refine ⟨h, scrb, R,
                  by rw [hlb]; have := fidK6BufOk_min_len hok; exact this, hmb, ?_⟩
                intro tk' m_tk hm_tk
                have hsc_tk_len : (scrb.set fkhTicks tk').length = scr.length := by simp [hlb]
                have hnant_hi := hinvb.nant_hi
                have hi_off :
                    4224 + 47 * mv.toNat + off.toNat < (scrb.set fkhTicks tk').length := by
                  rw [hsc_tk_len]; omega
                refine scr_off_store_wp (scr_off_k_add_lt 47 hi_off (hsc_tk_len ▸ hlen_lt)) hi_off
                  hm_tk fun m1 hm1 => ?_
                have hi_off1 : 4224 + 47 * mv.toNat + off.toNat + 1 <
                    ((scrb.set fkhTicks tk').set
                      (4224 + 47 * mv.toNat + off.toNat) lit).length := by
                  rw [List.length_set, hsc_tk_len]; omega
                refine head_wp_add rfl rfl <| head_wp_add rfl rfl <|
                  scr_ptr_wp (by
                    dsimp only [Arg.val]
                    exact scr_off_k_add2 (mv := mv) (a := off) (b := 1#32) 47
                      (by show 4224 + 47 * mv.toNat + off.toNat + 1 < 2 ^ 32; omega)) <|
                  scr_store_at_wp hi_off1 hm1 fun m2 hm2 => ?_
                refine scr_imm_ptr_wp (n := fkhAlen) rfl <| head_wp_add rfl rfl <|
                  head_wp_add rfl rfl <| scr_store_at_wp
                    (by simp only [List.length_set, hsc_tk_len]; unfold fkhAlen; omega)
                    hm2 fun m3 hm3 => ?_
                have hi29_nc := scr_reg_lt_ac 29 4 hnc_lt hfit
                have hi33_nc := scr_reg_lt_ac 33 4 hnc_lt hfit
                have hi37_nc := scr_reg_lt_ac 37 4 hnc_lt hfit
                refine scr_off_store_wp (scr_off_k_add_lt 29 hi29_nc hlen_lt)
                  (by simp only [List.length_set, hsc_tk_len]; exact hi29_nc) hm3 fun m4 hm4 => ?_
                refine head_wp_add rfl rfl <|
                  scr_ptr_wp (scr_off_k_add_lt 33 hi33_nc hlen_lt) <|
                  head_wp_or rfl rfl <| scr_store_at_wp
                    (by simp only [List.length_set, hsc_tk_len]; exact hi33_nc) hm4 fun m5 hm5 => ?_
                refine scr_off_store_wp (scr_off_k_add_lt 37 hi37_nc hlen_lt)
                  (by simp only [List.length_set, hsc_tk_len]; exact hi37_nc) hm5 fun m6 hm6 => ?_
                refine scr_imm_ptr_wp (n := fkhNc) rfl <| head_wp_add rfl rfl <|
                  scr_store_at_wp (by simp only [List.length_set, hsc_tk_len]; unfold fkhNc; omega)
                    hm6 fun m7 hm7 => ?_
                refine scr_imm_load_wp (n := fkhNunits) rfl
                  (by simp only [List.length_set, hsc_tk_len]; unfold fkhNunits; omega) hm7 ?_
                have ⟨hlen7, hnu_gd, hmid7, hmid7_push⟩ := assign_d7b_scr7_mid (tk' := tk')
                  hmv_eq hok hlit_lt hlvl0_s hrsn_ne hnc_eq hoff_eq hroff_eq hrsz_eq
                  hrsn_lt hnc_lt hoff_fit hinvb
                let scr7 := assignD7bScr7 scrb mv lit rsn_cid off nc nant tk'
                have hnu_val : scr7[fkhNunits]'(by rw [hlen7]; unfold fkhNunits; omega) =
                    scr[fkhNunits]?.getD 0#32 := by
                  rw [← hnu_gd, List.getElem?_eq_getElem (by rw [hlen7]; unfold fkhNunits; omega),
                    Option.getD_some]
                have hmax_o : (mv <<< (1 : Nat)).toNat = 2 * mv.toNat := by
                  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mul_comm,
                    Nat.mod_eq_of_lt (by omega)]
                refine wp_join0 (fun mf => ∃ scrf, AssignMid scr mv lit rsn_cid nc scrf ∧
                    (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scrf ⋆ R) mf)
                  (fun _ mf ⟨scrf, hmf_mid, hmf⟩ => by
                    rw [Blocks.get_here]; exact head_wp_jump rfl rfl (hJ4 nc scrf mf hmf_mid hmf))
                  (fun Jnu hJnu => ?_)
                refine scr_jnz_ult (fun hnu_lt => ?_)
                  (fun _ => head_wp_jump rfl rfl (hJnu m7 ⟨scr7, hmid7, hm7⟩))
                change (scr7[fkhNunits]'(by rw [hlen7]; unfold fkhNunits; omega)).toNat <
                  (mv <<< (1 : Nat)).toNat at hnu_lt
                rw [hmax_o, hnu_val] at hnu_lt
                have hi41 := scr_reg_lt_ac 41 2 hnu_lt (hlen7 ▸ hfit)
                refine scr_off_store_wp
                  (n := 4224 + 41 * mv.toNat + (scr[fkhNunits]?.getD 0#32).toNat)
                  (by
                    dsimp only [Arg.val]
                    change (4224#32 + 41#32 * mv +
                      scr7[fkhNunits]'(by rw [hlen7]; unfold fkhNunits; omega)).toNat = _
                    rw [hnu_val]; exact scr_off_k_add_lt 41 hi41 (hlen7 ▸ hlen_lt))
                  hi41 hm7 fun m8 hm8 => ?_
                refine scr_imm_ptr_wp (n := fkhNunits) rfl <| head_wp_add rfl rfl <|
                  scr_store_at_wp (by rw [List.length_set, hlen7]; unfold fkhNunits; omega)
                    hm8 fun m9 hm9 => ?_
                refine head_wp_jump rfl rfl (hJnu m9 ⟨_, ?_, hm9⟩)
                change AssignMid scr mv lit rsn_cid nc
                  ((scr7.set (4224 + 41 * mv.toNat + (scr[fkhNunits]?.getD 0#32).toNat) nc).set
                    fkhNunits (scr7[fkhNunits]'(by rw [hlen7]; unfold fkhNunits; omega) + 1#32))
                rw [hnu_val]; exact hmid7_push hnu_lt
              · rintro Je Lt rem ⟨nant, j, ⟨⟩⟩ ml hJe hLt ⟨scrl, hinvl, hrem, hml⟩
                subst hrem
                rw [Blocks.get_here]
                have hll : scrl.length = scr.length := hinvl.pre.len
                refine scr_jnz_ult (fun hj_lt => ?_)
                  (fun hj_ge => head_wp_jump rfl rfl (hJe (nant, j, true, ()) ml
                    ⟨scrl, hinvl, fun _ => BitVec.eq_of_toNat_eq (by
                      change rsz.toNat ≤ j.toNat at hj_ge; have := hinvl.j_le; omega), hml⟩))
                change j.toNat < rsz.toNat at hj_lt
                have hj1 : (j + 1#32).toNat = j.toNat + 1 := scr_bv32_add1 (by omega)
                have hi_ol : 4224 + 47 * mv.toNat + roff.toNat + j.toNat < scrl.length := by
                  rw [hll]; omega
                refine scr_add2_load_wp
                  (scr_off_k_add2 (mv := mv) (a := roff) (b := j) 47 (by omega)) hi_ol hml ?_
                let ol := scrl[4224 + 47 * mv.toNat + roff.toNat + j.toNat]'hi_ol
                have hol_sem := d7b_ol_sem hmv_eq hlit_lt hnc_eq hroff_eq hrsz_eq hrsn_lt hj_lt
                  hinvl hi_ol
                refine wp_join_state (ts := [i32, .bool]) (α := BitVec 32 × List (BitVec 32))
                  (fun st => (st.1, true, ()))
                  (fun st mj =>
                    D7bLoopInv scr mv lit te rsn_cid roff off nc rsz st.1 (j + 1#32) true st.2 ∧
                    (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf st.2 ⋆ R) mj)
                  (fun _ ⟨nant', scr'⟩ mj ⟨hinv', hmj⟩ => by
                    rw [Blocks.get_here]
                    refine head_wp_add rfl rfl ?_
                    exact head_wp_jump rfl rfl (hLt (rsz.toNat - (j + 1#32).toNat)
                      (nant', j + 1#32, ()) mj (by omega) ⟨scr', hinv', rfl, hmj⟩))
                  (fun Jstep hJstep => ?_)
                refine scr_jnz_ne (fun hol_ne => ?_)
                  (fun hol_eq => head_wp_jump rfl rfl (hJstep (nant, scrl) ml
                    ⟨d7b_loop_step_skip hinvl hj_lt hrsz_le
                      (fun hcl => by rw [← hol_sem hcl]; exact hol_eq), hml⟩))
                have hfail := hJe (nant, j, false, ()) ml
                  ⟨scrl, d7b_loop_step_fail hinvl, (fun h => by cases h), hml⟩
                refine head_wp_lshr_imm rfl rfl ?_
                refine scr_jnz_ult (fun hov_lt => ?_) (fun _ => head_wp_jump rfl rfl hfail)
                have hov_n : (ol >>> (1 : Nat)).toNat = ol.toNat / 2 := scr_bv32_lshr1_nat ol
                change (ol >>> (1 : Nat)).toNat < mv.toNat at hov_lt
                have hi_rsn : 4224 + mv.toNat + (ol >>> (1 : Nat)).toNat < scrl.length := by
                  rw [hll]; omega
                refine scr_off_load_wp
                  (scr_off1_add (mv := mv) (x := ol >>> (1 : Nat)) hmv_hi (by omega))
                  hi_rsn hml ?_
                let orsn := scrl[4224 + mv.toNat + (ol >>> (1 : Nat)).toNat]'hi_rsn
                have horsn_eq : orsn = scr[4224 + mv.toNat + ol.toNat / 2]?.getD 0#32 := by
                  rw [← hov_n]
                  exact assignPreKeep_getElem hinvl.pre hi_rsn
                    (by omega) (by omega) (by omega) (by omega)
                refine scr_jnz_ult (fun hnant_lt => ?_) (fun _ => head_wp_jump rfl rfl hfail)
                refine scr_jnz_ult (fun horsn_lt => ?_) (fun _ => head_wp_jump rfl rfl hfail)
                change nant.toNat < rsz.toNat at hnant_lt
                change orsn.toNat < nc.toNat at horsn_lt
                have horsn_4 : orsn.toNat < 4 * mv.toNat := Nat.lt_trans horsn_lt hnc_lt
                have hi33_o := scr_reg_lt_ac 33 4 horsn_4 (hll ▸ hfit)
                refine scr_off_load_wp (scr_off_k_add_lt 33 hi33_o (hll ▸ hlen_lt)) hi33_o hml ?_
                refine head_wp_and rfl rfl ?_
                refine scr_jnz_eq_imm (fun hsz1 => ?_) (fun _ => head_wp_jump rfl rfl hfail)
                have hi_dst : 4224 + 47 * mv.toNat + off.toNat + 1 + nant.toNat < scrl.length := by
                  rw [hll]; omega
                refine head_wp_add rfl rfl <| head_wp_add rfl rfl <|
                  scr_off_store_wp (by
                    dsimp only [Arg.val]
                    exact d7b_dst_idx (mv := mv) (off := off) (nant := nant) (by omega))
                    hi_dst hml fun m_st hm_st => ?_
                refine head_wp_add rfl rfl ?_
                refine head_wp_jump rfl rfl (hJstep (nant + 1#32, _) m_st ⟨?_, hm_st⟩)
                refine d7b_loop_step_push hmv_lo hmv_hi hlit_lt hfit hoff_eq hoff_fit hrsz_le
                  hinvl hj_lt hnant_lt horsn_lt (fun hcl => ?_)
                have hol_s := hol_sem hcl
                have hmeta_o : scrl[4224 + 33 * mv.toNat + orsn.toNat]'hi33_o =
                    scr[4224 + 33 * mv.toNat + orsn.toNat]?.getD 0#32 :=
                  assignPreKeep_getElem hinvl.pre hi33_o (by omega) (by omega) (by omega) (by omega)
                rw [← hol_s]
                refine ⟨by rw [← hov_n]; exact hov_lt, horsn_eq, ?_⟩
                change (scr[4224 + 33 * mv.toNat + orsn.toNat]?.getD 0#32 &&& 0xFFFF#32).toNat = 1
                rw [← hmeta_o]; exact congrArg BitVec.toNat hsz1
              · intro _ Lt _ hLt
                exact head_wp_jump rfl rfl (hLt rsz.toNat (1#32, 0#32, ()) _
                  ⟨pk3, ⟨hpre3, Nat.le_refl _, by change 1 ≤ rsz.toNat; omega, Nat.zero_le _,
                    fun _ h1 h2 => by change _ < 1 at h2; omega,
                    fun _ _ k h => by change k < 0 at h; omega⟩, by simp, hm3⟩))

end LeanQbe.T.Examples.Kissat.Proofs.Definition
