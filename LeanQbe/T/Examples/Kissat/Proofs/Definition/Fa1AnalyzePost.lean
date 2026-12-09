/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proofs.Definition.Fa1AnalyzeHelpers
public import LeanQbe.T.Examples.Kissat.Proofs.Definition.Fa1PropHelpers
public import LeanQbe.T.Examples.Kissat.Proofs.Definition.KittenScrOff
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Definition.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Definition.Fa1Basic
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.HeadRules
import LeanQbe.T.Logic.ControlComb

/-!
# Helpers for `kissat_def_kitten_analyze` — Part 2 (`Proofs.Definition.Fa1AnalyzePost`)

Provides `fidAnaPostResExpr` and `fidAna_post_res_wp` (`D7c` + `D7e` + `DefK6AnaPost`)
over `(Eq (h.At hp) ⋆ array scr ⋆ R)` using `KittenScrOff` direct steps.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Kissat.Proofs.Definition

open LeanQbe.T
open LeanQbe.T.FC
open FC.Head
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Definition
open LeanQbe.T.Examples.Kissat.Ref

/-! ## 1. Pure Semantic Preservation Helpers -/

private theorem bv32_clear_bit2 (x : BitVec 32) : (x &&& ~~~2#32) &&& 2#32 = 0#32 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero, hi, decide_true,
    Bool.true_and]
  cases x.getLsbD i <;> cases (2#32 : BitVec 32).getLsbD i <;> rfl

/-- Generic preservation of `DefK6ClausesOk`, `DefK6UnitsOk`, `DefK6WatchesOk`, `DefK6TrailOk`,
and `DefK6OrigPres` across a single `scr.set idx v` in the flags (`6*mv..7*mv`), `o_kl`
(`8*mv..9*mv`), or `fkhTicks` (`4204`) region. -/
private theorem dk6_core_of_set_aux {scr0 scr : List (BitVec 32)} {mv idx : Nat} {v : BitVec 32}
    (hmv : (scr[fkhMaxV]?.getD 0#32).toNat = mv) (hmv_lo : 256 ≤ mv)
    (hidx : idx = 4204 ∨ (4224 + 6 * mv ≤ idx ∧ idx < 4224 + 7 * mv) ∨
      (4224 + 8 * mv ≤ idx ∧ idx < 4224 + 9 * mv))
    (hcl : DefK6ClausesOk scr) (hu : DefK6UnitsOk scr)
    (hw : DefK6WatchesOk scr) (htr : DefK6TrailOk scr) (horig : DefK6OrigPres scr0 scr) :
    let scr' := scr.set idx v
    DefK6ClausesOk scr' ∧ DefK6UnitsOk scr' ∧ DefK6WatchesOk scr' ∧
    DefK6TrailOk scr' ∧ DefK6OrigPres scr0 scr' := by
  intro scr'
  have hne : ∀ j, j ≠ idx → scr'[j]? = scr[j]? := fun _ h => List.getElem?_set_ne h.symm
  have hnv_le : (scr[fkhNv]?.getD 0#32).toNat ≤ mv := by have := hcl.1; omega
  have hte_le : (scr[fkhTrlEnd]?.getD 0#32).toNat ≤ mv := by have := htr.1; omega
  have hnu_le : (scr[fkhNunits]?.getD 0#32).toNat ≤ 2 * mv := by have := hu.1; omega
  have hmv' : scr'[fkhMaxV]? = scr[fkhMaxV]? := hne fkhMaxV (by unfold fkhMaxV; omega)
  have hnv' : scr'[fkhNv]? = scr[fkhNv]? := hne fkhNv (by unfold fkhNv; omega)
  have hnc' : scr'[fkhNc]? = scr[fkhNc]? := hne fkhNc (by unfold fkhNc; omega)
  have honc' : scr'[fkhOrigNc]? = scr[fkhOrigNc]? := hne fkhOrigNc (by unfold fkhOrigNc; omega)
  have hcl_eq : ∀ c < (scr[fkhNc]?.getD 0#32).toNat,
      scr'[4224 + 29 * (scr[fkhMaxV]?.getD 0#32).toNat + c]? =
        scr[4224 + 29 * (scr[fkhMaxV]?.getD 0#32).toNat + c]? ∧
      scr'[4224 + 33 * (scr[fkhMaxV]?.getD 0#32).toNat + c]? =
        scr[4224 + 33 * (scr[fkhMaxV]?.getD 0#32).toNat + c]? ∧
      scr'[4224 + 37 * (scr[fkhMaxV]?.getD 0#32).toNat + c]? =
        scr[4224 + 37 * (scr[fkhMaxV]?.getD 0#32).toNat + c]? := fun _ _ => by
    rw [hmv]; exact ⟨hne _ (by omega), hne _ (by omega), hne _ (by omega)⟩
  have hsz_eq : ∀ c < (scr[fkhNc]?.getD 0#32).toNat, dk6Sz scr' c = dk6Sz scr c := fun c hc => by
    dsimp only [dk6Sz, dk6Meta]; rw [hmv', (hcl_eq c hc).2.1]
  have hlit_eq : ∀ c < (scr[fkhNc]?.getD 0#32).toNat, ∀ k,
      dk6Lit scr' c k = dk6Lit scr c k := fun c hc k => by
    dsimp only [dk6Lit, dk6Off]; rw [hmv', (hcl_eq c hc).1]
    exact congrArg (fun o => (o.getD 0#32).toNat)
      (hne (4224 + 47 * (scr[fkhMaxV]?.getD 0#32).toNat +
        (scr[4224 + 29 * (scr[fkhMaxV]?.getD 0#32).toNat + c]?.getD 0#32).toNat + k)
        (by rw [hmv]; omega))
  refine ⟨dk6_clauses_congr hmv' hnv' hnc' honc' (hne fkhAlen (by unfold fkhAlen; omega)) hcl_eq
      (fun k _ => hne (4224 + 47 * (scr[fkhMaxV]?.getD 0#32).toNat + k) (by rw [hmv]; omega)) hcl,
    dk6_units_congr hmv' (by rw [hnc']; exact Nat.le_refl _)
      (hne fkhNunits (by unfold fkhNunits; omega))
      (fun u _ => hne (4224 + 41 * (scr[fkhMaxV]?.getD 0#32).toNat + u) (by rw [hmv]; omega))
      (fun c hc => by rw [(hcl_eq c hc).2.1]) hu,
    let ⟨chs, hch⟩ := hw
    ⟨chs, dk6_watches_congr hmv' hnv' (by rw [hnc']; exact Nat.le_refl _)
      (fun _ _ => by rw [hmv]; exact ⟨hne _ (by omega), hne _ (by omega)⟩)
      (fun _ _ => by rw [hmv]; exact ⟨hne _ (by omega), hne _ (by omega)⟩)
      (fun c hc => ⟨hsz_eq c hc, fun _ => ⟨hlit_eq c hc 0, hlit_eq c hc 1⟩⟩) hch⟩,
    dk6_trail_congr hmv' hnv' (by rw [hnc']; exact Nat.le_refl _)
      (hne fkhLvl (by unfold fkhLvl; omega)) (hne fkhTrlEnd (by unfold fkhTrlEnd; omega))
      (hne fkhIncons (by unfold fkhIncons; omega))
      (fun _ _ => by rw [hmv]; exact ⟨hne _ (by omega), hne _ (by omega)⟩)
      (fun _ _ => by rw [hmv]; exact hne _ (by omega))
      (fun _ _ => by rw [hmv]; exact hne _ (by omega))
      (fun c hc => ⟨hsz_eq c hc, fun j hj => ⟨j, hj, hlit_eq c hc j⟩,
        fun l ⟨m, hm, hlm⟩ =>
          ⟨m, by rw [hsz_eq c hc]; exact hm, by rw [hlit_eq c hc m]; exact hlm⟩⟩)
      htr,
    dk6_origPres_trans horig ⟨honc', hmv', fun c hc => by
      have hc_nc := Nat.lt_of_lt_of_le hc hcl.2.1
      exact ⟨by dsimp only [dk6Aux]; rw [hmv', (hcl_eq c hc_nc).2.2], hsz_eq c hc_nc,
        fun k hk => ⟨k, by rw [hsz_eq c hc_nc]; exact hk, hlit_eq c hc_nc k⟩⟩⟩⟩

private theorem dk6_sat_of_set_aux {scr : List (BitVec 32)} {mv idx c : Nat} {v : BitVec 32}
    {β : Nat → Bool} (hmv : (scr[fkhMaxV]?.getD 0#32).toNat = mv) (hmv_lo : 256 ≤ mv)
    (hidx : idx = 4204 ∨ (4224 + 6 * mv ≤ idx ∧ idx < 4224 + 7 * mv) ∨
      (4224 + 8 * mv ≤ idx ∧ idx < 4224 + 9 * mv)) :
    dk6Sat β (scr.set idx v) c ↔ dk6Sat β scr c := by
  have hne : ∀ j, j ≠ idx → (scr.set idx v)[j]? = scr[j]? := fun _ h => List.getElem?_set_ne h.symm
  have hmv' : (scr.set idx v)[fkhMaxV]? = scr[fkhMaxV]? := hne fkhMaxV (by unfold fkhMaxV; omega)
  have hsz : dk6Sz (scr.set idx v) c = dk6Sz scr c := by
    dsimp only [dk6Sz, dk6Meta]; rw [hmv', hne _ (by rw [hmv]; omega)]
  have hlit : ∀ k, dk6Lit (scr.set idx v) c k = dk6Lit scr c k := fun k => by
    dsimp only [dk6Lit, dk6Off]; rw [hmv', hne _ (by rw [hmv]; omega), hne _ (by rw [hmv]; omega)]
  dsimp only [dk6Sat]; simp only [hsz, hlit]

private theorem dk6_ready_of_mtf {scr0 scra scrb : List (BitVec 32)}
    {mv uip jlvl nkl nres : BitVec 32} (hok_b : FidK6BufOk scrb) (hlb : scrb.length = scra.length)
    (hmv : scra[fkhMaxV]?.getD 0#32 = mv) (hmv_lo : 256 ≤ mv.toNat)
    (hfr : ∀ idx < scra.length,
      (idx < 4200 ∨ idx = 4202 ∨ (4204 ≤ idx ∧ idx < 4224 + 2 * mv.toNat) ∨
        4224 + 5 * mv.toNat ≤ idx) → scrb[idx]? = scra[idx]?)
    (hready : AnaReadySem scr0 scra uip jlvl nkl nres) :
    AnaReadySem scr0 scrb uip jlvl nkl nres := by
  rcases hready with ⟨hinva, horiga, huip_lt, hjlvl_lt, huip_lvl, hjlvl_ex, hkl0, hkl_lt,
    hkl_bt, hres_lt, hent⟩
  have hfit := fidK6BufOk_fit hinva.1; rw [hmv] at hfit
  have hnc_le := fidK6BufOk_nc_le hinva.1; rw [hmv] at hnc_le
  have hnv_le := hinva.2.1.1; rw [hmv] at hnv_le
  have hte_le := hinva.2.2.2.2.1.1
  have hnu_le := hinva.2.2.1.1; rw [hmv] at hnu_le
  have hmv_b : scrb[fkhMaxV]? = scra[fkhMaxV]? :=
    hfr fkhMaxV (by unfold fkhMaxV; omega)
      (Or.inr (Or.inr (Or.inl ⟨by decide, by unfold fkhMaxV; omega⟩)))
  have hnv_b : scrb[fkhNv]? = scra[fkhNv]? :=
    hfr fkhNv (by unfold fkhNv; omega) (Or.inl (by decide))
  have hnc_b : scrb[fkhNc]? = scra[fkhNc]? :=
    hfr fkhNc (by unfold fkhNc; omega) (Or.inl (by decide))
  have honc_b : scrb[fkhOrigNc]? = scra[fkhOrigNc]? :=
    hfr fkhOrigNc (by unfold fkhOrigNc; omega) (Or.inl (by decide))
  have hal_b : scrb[fkhAlen]? = scra[fkhAlen]? :=
    hfr fkhAlen (by unfold fkhAlen; omega)
      (Or.inr (Or.inr (Or.inl ⟨by decide, by unfold fkhAlen; omega⟩)))
  have hge5 : ∀ idx < scra.length, 4224 + 5 * mv.toNat ≤ idx → scrb[idx]? = scra[idx]? :=
    fun idx hlt hge => hfr idx hlt (Or.inr (Or.inr (Or.inr hge)))
  have hlv : ∀ v < mv.toNat, scrb[4224 + v]? = scra[4224 + v]? := fun v hv =>
    hfr (4224 + v) (by omega) (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))
  have hcl_eq : ∀ c < (scra[fkhNc]?.getD 0#32).toNat,
      scrb[4224 + 29 * (scra[fkhMaxV]?.getD 0#32).toNat + c]? =
        scra[4224 + 29 * (scra[fkhMaxV]?.getD 0#32).toNat + c]? ∧
      scrb[4224 + 33 * (scra[fkhMaxV]?.getD 0#32).toNat + c]? =
        scra[4224 + 33 * (scra[fkhMaxV]?.getD 0#32).toNat + c]? ∧
      scrb[4224 + 37 * (scra[fkhMaxV]?.getD 0#32).toNat + c]? =
        scra[4224 + 37 * (scra[fkhMaxV]?.getD 0#32).toNat + c]? := fun c hc => by
    rw [hmv]
    exact ⟨hge5 _ (by omega) (by omega), hge5 _ (by omega) (by omega), hge5 _ (by omega) (by omega)⟩
  have har_eq : ∀ k < (scra[fkhAlen]?.getD 0#32).toNat,
      scrb[4224 + 47 * (scra[fkhMaxV]?.getD 0#32).toNat + k]? =
        scra[4224 + 47 * (scra[fkhMaxV]?.getD 0#32).toNat + k]? := fun k hk => by
    have hal_le := fidK6BufOk_alen_le hinva.1; rw [hmv]; exact hge5 _ (by omega) (by omega)
  have hsz_eq : ∀ c < (scra[fkhNc]?.getD 0#32).toNat, dk6Sz scrb c = dk6Sz scra c := fun c hc => by
    dsimp only [dk6Sz, dk6Meta]; rw [hmv_b, (hcl_eq c hc).2.1]
  have hlit_eq : ∀ c < (scra[fkhNc]?.getD 0#32).toNat, ∀ k < dk6Sz scra c,
      dk6Lit scrb c k = dk6Lit scra c k := fun c hc k hk => by
    have hend_le := (hinva.2.1.2.2.1 c hc).1
    dsimp only [dk6End] at hend_le
    dsimp only [dk6Lit, dk6Off]; rw [hmv_b, (hcl_eq c hc).1]
    have hlt : (scra[4224 + 29 * (scra[fkhMaxV]?.getD 0#32).toNat + c]?.getD 0#32).toNat + k <
        (scra[fkhAlen]?.getD 0#32).toNat := by
          dsimp only [dk6Off] at hend_le; split at hend_le <;> omega
    have h1 := har_eq _ hlt
    rw [show 4224 + 47 * (scra[fkhMaxV]?.getD 0#32).toNat +
      ((scra[4224 + 29 * (scra[fkhMaxV]?.getD 0#32).toNat + c]?.getD 0#32).toNat + k) =
      4224 + 47 * (scra[fkhMaxV]?.getD 0#32).toNat +
      (scra[4224 + 29 * (scra[fkhMaxV]?.getD 0#32).toNat + c]?.getD 0#32).toNat + k by omega] at h1
    rw [h1]
  have hcl_b := dk6_clauses_congr hmv_b hnv_b hnc_b honc_b hal_b hcl_eq har_eq hinva.2.1
  have hu_b := dk6_units_congr hmv_b (by rw [hnc_b]; exact Nat.le_refl _)
    (hfr fkhNunits (by unfold fkhNunits; omega)
      (Or.inr (Or.inr (Or.inl ⟨by decide, by unfold fkhNunits; omega⟩))))
    (fun u hu => by rw [hmv]; exact hge5 _ (by omega) (by omega))
    (fun c hc => by rw [(hcl_eq c hc).2.1]) hinva.2.2.1
  have hw_b : DefK6WatchesOk scrb :=
    let ⟨chs, hch⟩ := hinva.2.2.2.1
    ⟨chs, dk6_watches_congr hmv_b hnv_b (by rw [hnc_b]; exact Nat.le_refl _)
      (fun _ _ => by rw [hmv]; exact ⟨hge5 _ (by omega) (by omega), hge5 _ (by omega) (by omega)⟩)
      (fun _ _ => by rw [hmv]; exact ⟨hge5 _ (by omega) (by omega), hge5 _ (by omega) (by omega)⟩)
      (fun c hc => ⟨hsz_eq c hc, fun hge => ⟨hlit_eq c hc 0 (by omega), hlit_eq c hc 1 (by omega)⟩⟩)
      hch⟩
  have htr_b := dk6_trail_congr hmv_b hnv_b (by rw [hnc_b]; exact Nat.le_refl _)
    (hfr fkhLvl (by unfold fkhLvl; omega) (Or.inl (by decide)))
    (hfr fkhTrlEnd (by unfold fkhTrlEnd; omega) (Or.inl (by decide)))
    (hfr fkhIncons (by unfold fkhIncons; omega) (Or.inl (by decide)))
    (fun v hv => by
      rw [hmv]
      exact ⟨hlv v (by omega), hfr (4224 + mv.toNat + v) (by omega)
        (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))⟩)
    (fun _ _ => by rw [hmv]; exact hge5 _ (by omega) (by omega))
    (fun _ _ => by rw [hmv]; exact hge5 _ (by omega) (by omega))
    (fun c hc => ⟨hsz_eq c hc, fun j hj => ⟨j, hj, hlit_eq c hc j hj⟩,
      fun l ⟨m, hm, hlm⟩ =>
        ⟨m, by rw [hsz_eq c hc]; exact hm, by rw [hlit_eq c hc m hm]; exact hlm⟩⟩)
    hinva.2.2.2.2.1
  have hfl_b := dk6_flagsClean_congr hmv_b hnv_b
    (fun _ _ => by rw [hmv, hge5 _ (by omega) (by omega)]) hinva.2.2.2.2.2
  have horig_ab : DefK6OrigPres scra scrb :=
    ⟨honc_b, hmv_b, fun c hc => by
      have hc_nc := Nat.lt_of_lt_of_le hc hinva.2.1.2.1
      exact ⟨by dsimp only [dk6Aux]; rw [hmv_b, (hcl_eq c hc_nc).2.2], hsz_eq c hc_nc,
        fun k hk => ⟨k, by rw [hsz_eq c hc_nc]; exact hk, hlit_eq c hc_nc k hk⟩⟩⟩
  have hkl_eq : ∀ k < mv.toNat, scrb[4224 + 8 * mv.toNat + k]? = scra[4224 + 8 * mv.toNat + k]? :=
    fun k hk => hge5 _ (by omega) (by omega)
  have hres_eq :
      ∀ r < 2 * mv.toNat, scrb[4224 + 43 * mv.toNat + r]? = scra[4224 + 43 * mv.toNat + r]? :=
    fun r hr => hge5 _ (by omega) (by omega)
  have hlvl_b : scrb[fkhLvl]? = scra[fkhLvl]? :=
    hfr fkhLvl (by unfold fkhLvl; omega) (Or.inl (by decide))
  have hte_b : scrb[fkhTrlEnd]? = scra[fkhTrlEnd]? :=
    hfr fkhTrlEnd (by unfold fkhTrlEnd; omega) (Or.inl (by decide))
  refine ⟨⟨hok_b, hcl_b, hu_b, hw_b, htr_b, hfl_b⟩, dk6_origPres_trans horiga horig_ab,
    by rw [hnv_b]; exact huip_lt, by rw [hlvl_b]; exact hjlvl_lt,
    by rw [hlvl_b, hlv _ (by omega)]; exact huip_lvl, ?_,
    by rw [hmv_b, hmv, hge5 (4224 + 8 * mv.toNat) (by omega) (by omega)]
       simpa only [hmv] using hkl0,
    fun k hk => ?_, fun k hk1 hk2 => ?_, fun r hr => ?_, fun β hβ => ?_⟩
  · rcases hjlvl_ex with rfl | ⟨ti, hti, htl⟩
    · exact Or.inl rfl
    · refine Or.inr ⟨ti, by rw [hte_b]; exact hti, ?_⟩
      have hti_lt : (scra[4224 + 5 * mv.toNat + ti]?.getD 0#32).toNat <
          2 * (scra[fkhNv]?.getD 0#32).toNat := by
        have := (hinva.2.2.2.2.1.2.2.2.2.2.1 ti hti).1; rwa [hmv] at this
      rw [hmv_b, hmv, hge5 (4224 + 5 * mv.toNat + ti) (by omega) (by omega), hlv _ (by omega)]
      simpa only [hmv] using htl
  · rw [hmv_b, hmv, hnv_b]
    by_cases hkm : k < mv.toNat
    · rw [hkl_eq k hkm]; simpa only [hmv] using hkl_lt k hk
    · have hk_lt_a :
          4224 + 8 * mv.toNat + k < scra.length ∨ scra.length ≤ 4224 + 8 * mv.toNat + k :=
        Nat.lt_or_ge _ _
      rcases hk_lt_a with h1 | h1
      · rw [hge5 _ h1 (by omega)]; simpa only [hmv] using hkl_lt k hk
      · rw [List.getElem?_eq_none (by omega)]
        have hnone : scra[4224 + 8 * mv.toNat + k]? = none := List.getElem?_eq_none h1
        have hlt0 := hkl_lt k hk; rw [hmv, hnone] at hlt0; exact hlt0
  · rw [hmv_b, hmv]
    have hkm : 4224 + 8 * mv.toNat + k < scra.length ∨ scra.length ≤ 4224 + 8 * mv.toNat + k :=
      Nat.lt_or_ge _ _
    have hlk : scrb[4224 + 8 * mv.toNat + k]? = scra[4224 + 8 * mv.toNat + k]? := by
      rcases hkm with h1 | h1
      · exact hge5 _ h1 (by omega)
      · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none h1]
    have hkl_v := hkl_lt k (by omega); rw [hmv] at hkl_v
    have ⟨hlvl_k, j, hj, htrl_j⟩ := hkl_bt k hk1 hk2; rw [hmv] at hlvl_k htrl_j
    dsimp only; rw [hlk]
    exact ⟨by rw [hlv _ (by omega)]; exact hlvl_k,
      j, by rw [hte_b]; exact hj, by rw [hge5 _ (by omega) (by omega)]; exact htrl_j⟩
  · rw [hmv_b, hmv, hnc_b]
    have hrm : 4224 + 43 * mv.toNat + r < scra.length ∨ scra.length ≤ 4224 + 43 * mv.toNat + r :=
      Nat.lt_or_ge _ _
    rcases hrm with h1 | h1
    · rw [hge5 _ h1 (by omega)]; simpa only [hmv] using hres_lt r hr
    · rw [List.getElem?_eq_none (by omega)]
      have hnone : scra[4224 + 43 * mv.toNat + r]? = none := List.getElem?_eq_none h1
      have hlt0 := hres_lt r hr; rw [hmv, hnone] at hlt0; exact hlt0
  · have hβ' : ∀ r < nres.toNat,
        dk6Sat β scra
          (scra[4224 + 43 * (scra[fkhMaxV]?.getD 0#32).toNat + r]?.getD 0#32).toNat := by
      intro r hr
      have h1 := hβ r hr
      have hrm : 4224 + 43 * mv.toNat + r < scra.length ∨ scra.length ≤ 4224 + 43 * mv.toNat + r :=
        Nat.lt_or_ge _ _
      have hr_eq : scrb[4224 + 43 * mv.toNat + r]? = scra[4224 + 43 * mv.toNat + r]? := by
        rcases hrm with h2 | h2
        · exact hge5 _ h2 (by omega)
        · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none h2]
      rw [hmv_b, hmv, hr_eq] at h1
      have hc_lt := hres_lt r hr; rw [hmv] at hc_lt
      rcases h1 with ⟨k, hk, hev⟩
      rw [hsz_eq _ hc_lt] at hk
      rw [hmv]
      exact ⟨k, hk, by rw [← hlit_eq _ hc_lt k hk]; exact hev⟩
    obtain ⟨k, hk, hev⟩ := hent β hβ'
    refine ⟨k, hk, ?_⟩
    rw [hmv_b, hmv]
    have hkm : 4224 + 8 * mv.toNat + k < scra.length ∨ scra.length ≤ 4224 + 8 * mv.toNat + k :=
      Nat.lt_or_ge _ _
    have hlk : scrb[4224 + 8 * mv.toNat + k]? = scra[4224 + 8 * mv.toNat + k]? := by
      rcases hkm with h1 | h1
      · exact hge5 _ h1 (by omega)
      · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none h1]
    rw [hlk]; simpa only [hmv] using hev

private theorem dk6_ready_of_ticks {scr0 scra : List (BitVec 32)}
    {mv uip jlvl nkl nres tk' : BitVec 32} (hmv : scra[fkhMaxV]?.getD 0#32 = mv)
    (hmv_lo : 256 ≤ mv.toNat) (hready : AnaReadySem scr0 scra uip jlvl nkl nres) :
    AnaReadySem scr0 (scra.set fkhTicks tk') uip jlvl nkl nres := by
  rcases hready with ⟨hinva, horiga, huip_lt, hjlvl_lt, huip_lvl, hjlvl_ex, hkl0, hkl_lt,
    hkl_bt, hres_lt, hent⟩
  have ⟨hinv', horig'⟩ := dk6_inv_of_set_ticks (tk := tk') hinva.1 hinva
  have hne : ∀ j, j ≠ fkhTicks → (scra.set fkhTicks tk')[j]? = scra[j]? :=
    fun _ h => List.getElem?_set_ne h.symm
  have hmv_t : (scra.set fkhTicks tk')[fkhMaxV]? = scra[fkhMaxV]? := hne fkhMaxV (by decide)
  refine ⟨hinv', dk6_origPres_trans horiga horig',
    by rw [hne fkhNv (by decide)]; exact huip_lt,
    by rw [hne fkhLvl (by decide)]; exact hjlvl_lt,
    by rw [hne fkhLvl (by decide), hne _ (by unfold fkhTicks; omega)]; exact huip_lvl, ?_,
    by rw [hmv_t, hne _ (by unfold fkhTicks; omega)]; exact hkl0,
    fun k hk => by
      rw [hmv_t, hne fkhNv (by decide), hne _ (by unfold fkhTicks; omega)]; exact hkl_lt k hk,
    fun k hk1 hk2 => by
      dsimp only
      rw [hmv_t, hne _ (by unfold fkhTicks; omega), hne _ (by unfold fkhTicks; omega),
        hne fkhTrlEnd (by decide)]
      have ⟨h1, j, hj, h2⟩ := hkl_bt k hk1 hk2
      exact ⟨h1, j, hj, by rw [hne _ (by unfold fkhTicks; omega)]; exact h2⟩,
    fun r hr => by
      rw [hmv_t, hne fkhNc (by decide), hne _ (by unfold fkhTicks; omega)]; exact hres_lt r hr,
    fun β hβ => ?_⟩
  · rcases hjlvl_ex with rfl | ⟨ti, hti, htl⟩
    · exact Or.inl rfl
    · refine Or.inr ⟨ti, by rw [hne fkhTrlEnd (by decide)]; exact hti, ?_⟩
      rw [hmv_t, hne _ (by unfold fkhTicks; omega), hne _ (by unfold fkhTicks; omega)]; exact htl
  · have hβ' : ∀ r < nres.toNat,
        dk6Sat β scra
          (scra[4224 + 43 * (scra[fkhMaxV]?.getD 0#32).toNat + r]?.getD 0#32).toNat := by
      intro r hr
      have h1 := hβ r hr
      rw [hmv_t, hne _ (by unfold fkhTicks; omega)] at h1
      exact (dk6_sat_of_set_aux (mv := mv.toNat) (by rw [hmv]) hmv_lo (Or.inl rfl)).mp h1
    obtain ⟨k, hk, hev⟩ := hent β hβ'
    exact ⟨k, hk, by rw [hmv_t, hne _ (by unfold fkhTicks; omega)]; exact hev⟩

/-! ## 2. Compiled Post-Resolution AST (`fidAnaPostResExpr`) -/

@[expose] public noncomputable def fidAnaJlvlMtfExpr (pScr cHdr : BitVec 64)
    (mv nv nana nres nkl uip : BitVec 32) : Expr Val Cont [Ty.bool] :=
  let o_mv4 : BitVec 32 := mv <<< 2
  let o_bump : BitVec 32 := 4224 + 7 * mv
  let o_kl : BitVec 32 := 4224 + 8 * mv
  Expr.group (sig := [[i32, i32]]) (fun Js => Blocks.cons (fun p_74 =>
    Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ult i32 Ty.bool (by decide),
                args := (Arg.var p_74.snd.fst, Arg.var nkl, ()) } fun p_75 =>
    Expr.jnz (Arg.var p_75.fst)
      (scrOffPtr pScr (Arg.var o_kl) (Arg.var p_74.snd.fst) fun p =>
       Expr.load i32 (Arg.var p.fst) fun ld_8 =>
       Expr.let_ { sig := [i32, i32], code := OpCode.lshr i32,
                   args := (Arg.var ld_8, Arg.imm 1, ()) } fun p =>
       Expr.group (sig := [[i32]]) (fun _ => Blocks.cons (fun p =>
         Expr.let_ { sig := [i32, i32], code := OpCode.add i32,
                     args := (Arg.var p_74.snd.fst, Arg.imm 1, ()) } fun p_76 =>
         Expr.jump Js.fst (Arg.var p.fst, Arg.var p_76.fst, ())) Blocks.nil) fun Js =>
       Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ult i32 Ty.bool (by decide),
                   args := (Arg.var p.fst, Arg.var nv, ()) } fun p_76 =>
       Expr.jnz (Arg.var p_76.fst)
         (scrOffPtr pScr (Arg.imm 4224) (Arg.var p.fst) fun p =>
          Expr.load i32 (Arg.var p.fst) fun ld_9 =>
          Expr.group (sig := [[i32]]) (fun _ => Blocks.cons (fun p =>
            Expr.jump Js.fst (Arg.var p.fst, ())) Blocks.nil) fun Js =>
          Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ugt i32 Ty.bool (by decide),
                      args := (Arg.var ld_9, Arg.var p_74.fst, ()) } fun p =>
          Expr.jnz (Arg.var p.fst)
            (Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
               Expr.jump Js.fst (Arg.var ld_9, ())) Blocks.nil) fun Js =>
             Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ugt i32 Ty.bool (by decide),
                         args := (Arg.var p_74.snd.fst, Arg.imm 1, ()) } fun p =>
             Expr.jnz (Arg.var p.fst)
               (scrOffPtr pScr (Arg.var o_kl) (Arg.var p_74.snd.fst) fun p =>
                scrOffPtr pScr (Arg.var o_kl) (Arg.imm 1) fun p_80 =>
                Expr.load i32 (Arg.var p_80.fst) fun ld_10 =>
                Expr.store (Arg.var ld_10) (Arg.var p.fst)
                  (scrOffPtr pScr (Arg.var o_kl) (Arg.imm 1) fun p =>
                   Expr.store (Arg.var ld_8) (Arg.var p.fst) (Expr.jump Js.fst ())))
               (Expr.jump Js.fst ()))
            (Expr.jump Js.fst (Arg.var p_74.fst, ())))
         (Expr.jump Js.fst (Arg.var p_74.fst, ())))
      (Expr.group (sig := [[i32]]) (fun Js => Blocks.cons (fun p_76 =>
        Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ult i32 Ty.bool (by decide),
                    args := (Arg.var p_76.fst, Arg.var nana, ()) } fun p_77 =>
        Expr.jnz (Arg.var p_77.fst)
          (scrOffPtr pScr (Arg.var o_bump) (Arg.var p_76.fst) fun p_81 =>
           Expr.load i32 (Arg.var p_81.fst) fun ld =>
           Expr.call (as := [i64, i32]) (bs := []) "kissat_def_kitten_mtf"
             (Arg.var cHdr, Arg.var ld, PUnit.unit) fun _ =>
           Expr.let_ { sig := [i32, i32], code := OpCode.add i32,
                       args := (Arg.var p_76.fst, Arg.imm 1, ()) } fun p =>
           Expr.jump Js.fst (Arg.var p.fst, ()))
          (scrIdxPtr pScr (Arg.imm 4193) fun p_80 =>
           Expr.load i32 (Arg.var p_80.fst) fun ld_8 =>
           scrIdxPtr pScr (Arg.imm 4206) fun p_83 =>
           Expr.load i32 (Arg.var p_83.fst) fun ld_9 =>
           Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.uge i32 Ty.bool (by decide),
                       args := (Arg.var ld_8, Arg.var o_mv4, ()) } fun p_84 =>
           Expr.jnz (Arg.var p_84.fst) (Expr.ret (rs := [Ty.bool]) (Arg.imm false, ()))
             (Expr.let_ { sig := [i32, i32], code := OpCode.add i32,
                          args := (Arg.var ld_9, Arg.var nkl, ()) } fun p_85 =>
              Expr.let_ { sig := [i32, i32], code := OpCode.add i32,
                          args := (Arg.var p_85.fst, Arg.var nres, ()) } fun p_86 =>
              scrIdxPtr pScr (Arg.imm 4207) fun p_89 =>
              Expr.load i32 (Arg.var p_89.fst) fun ld_10 =>
              Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ugt i32 Ty.bool (by decide),
                          args := (Arg.var p_86.fst, Arg.var ld_10, ()) } fun p_90 =>
              Expr.jnz (Arg.var p_90.fst) (Expr.ret (rs := [Ty.bool]) (Arg.imm false, ()))
                (Expr.call (as := [i64, i64]) (bs := []) "kissat_def_kitten_add_ticks"
                   (Arg.var cHdr, Arg.imm 1, PUnit.unit) fun _ =>
                 fidAnaCommitExpr pScr cHdr mv nres nkl ld_8 ld_9 uip p_74.fst))))
        Blocks.nil) fun Js => Expr.jump Js.fst (Arg.imm 0, ()))) Blocks.nil)
  fun Js => Expr.jump Js.fst (Arg.imm 0, Arg.imm 1, ())

@[expose] public noncomputable def fidAnaPostResExpr (pScr cHdr : BitVec 64)
    (mv nv uip : BitVec 32) : Expr Val Cont [Ty.bool] :=
  let o_mv2 : BitVec 32 := mv <<< 1
  let o_seen : BitVec 32 := 4224 + 6 * mv
  let o_bump : BitVec 32 := 4224 + 7 * mv
  let o_kl : BitVec 32 := 4224 + 8 * mv
  scrIdxPtr pScr (Arg.imm 4208) fun p_55 => Expr.load i32 (Arg.var p_55.fst) fun ld_5 =>
  Expr.group (sig := [[i32]]) (fun _ => Blocks.cons (fun p_56 =>
    Expr.group (sig := [[i32]]) (fun Js => Blocks.cons (fun p_57 =>
      Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ult i32 Ty.bool (by decide),
                  args := (Arg.var p_57.fst, Arg.var p_56.fst, ()) } fun p_58 =>
      Expr.jnz (Arg.var p_58.fst)
        (scrOffPtr pScr (Arg.var o_bump) (Arg.var p_57.fst) fun p =>
         Expr.load i32 (Arg.var p.fst) fun ld_6 =>
         Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
           Expr.let_ { sig := [i32, i32], code := OpCode.add i32,
                       args := (Arg.var p_57.fst, Arg.imm 1, ()) } fun p =>
           Expr.jump Js.fst (Arg.var p.fst, ())) Blocks.nil) fun Js =>
         Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ult i32 Ty.bool (by decide),
                     args := (Arg.var ld_6, Arg.var nv, ()) } fun p =>
         Expr.jnz (Arg.var p.fst)
           (scrOffPtr pScr (Arg.var o_seen) (Arg.var ld_6) fun p =>
            scrOffPtr pScr (Arg.var o_seen) (Arg.var ld_6) fun p_62 =>
            Expr.load i32 (Arg.var p_62.fst) fun ld =>
            Expr.let_ { sig := [i32], code := OpCode.not i32, args := (Arg.imm 2, ()) } fun p_63 =>
            Expr.let_ { sig := [i32, i32], code := OpCode.and i32,
                        args := (Arg.var ld, Arg.var p_63.fst, ()) } fun p_64 =>
            Expr.store (Arg.var p_64.fst) (Arg.var p.fst) (Expr.jump Js.fst ()))
           (Expr.jump Js.fst ()))
        (scrIdxPtr pScr (Arg.imm 4210) fun p_61 => Expr.load i32 (Arg.var p_61.fst) fun ld_6 =>
         scrIdxPtr pScr (Arg.imm 4209) fun p_64 => Expr.load i32 (Arg.var p_64.fst) fun ld_7 =>
         Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool (by decide),
                     args := (Arg.var uip, Arg.imm 4294967295, ()) } fun p_65 =>
         Expr.jnz (Arg.var p_65.fst) (Expr.ret (rs := [Ty.bool]) (Arg.imm false, ()))
           (Expr.let_ { sig := [i32, i32], code := OpCode.shl i32,
                        args := (Arg.var nv, Arg.imm 1, ()) } fun p_66 =>
            Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.uge i32 Ty.bool (by decide),
                        args := (Arg.var uip, Arg.var p_66.fst, ()) } fun p_67 =>
            Expr.jnz (Arg.var p_67.fst) (Expr.ret (rs := [Ty.bool]) (Arg.imm false, ()))
              (Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ugt i32 Ty.bool (by decide),
                           args := (Arg.var ld_6, Arg.var o_mv2, ()) } fun p_68 =>
               Expr.jnz (Arg.var p_68.fst) (Expr.ret (rs := [Ty.bool]) (Arg.imm false, ()))
                 (Expr.let_ { sig := [i32, i32],
                              code := OpCode.cmp CmpOp.eq i32 Ty.bool (by decide),
                              args := (Arg.var ld_7, Arg.imm 0, ()) } fun p_69 =>
                  Expr.jnz (Arg.var p_69.fst) (Expr.ret (rs := [Ty.bool]) (Arg.imm false, ()))
                    (Expr.let_ { sig := [i32, i32],
                                 code := OpCode.cmp CmpOp.ugt i32 Ty.bool (by decide),
                                 args := (Arg.var ld_7, Arg.var mv, ()) } fun p_70 =>
                     Expr.jnz (Arg.var p_70.fst) (Expr.ret (rs := [Ty.bool]) (Arg.imm false, ()))
                       (scrIdxPtr pScr (Arg.var o_kl) fun p_73 =>
                        Expr.store (t := i32) (Arg.var uip) (Arg.var p_73.fst)
                          (fidAnaJlvlMtfExpr pScr cHdr mv nv p_56.fst ld_6 ld_7 uip))))))))
      Blocks.nil) fun Js => Expr.jump Js.fst (Arg.imm 0, ())) Blocks.nil) fun Js =>
  Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ugt i32 Ty.bool (by decide),
              args := (Arg.var ld_5, Arg.var mv, ()) } fun p =>
  Expr.jnz (Arg.var p.fst) (Expr.jump Js.fst (Arg.var mv, ()))
    (Expr.jump Js.fst (Arg.var ld_5, ()))

/-! ## 3. WP Proofs (`fidAna_jlvl_mtf_wp` & `fidAna_post_res_wp`) -/

private theorem fidAna_jlvl_mtf_wp (Γ : Env) (Fr : Fa1Frame) (h : FullHdr) (hp : BitVec 64)
    (R : Mem 64 → Prop) (Q : Post [Ty.bool]) (X : XPost) (scr0 scrb0 : List (BitVec 32))
    (confl_cid nv nana nres nkl uip : BitVec 32) (mb0 : Mem 64)
    (hTicks : Γ.Has "kissat_def_kitten_add_ticks" (defKittenAddTicksSpecWith Fr))
    (hBt : Γ.Has "kissat_def_kitten_backtrack" (fa1KittenBacktrackSpecWith Fr))
    (hMtf : Γ.Has "kissat_def_kitten_mtf" (defKittenMtfSpecWith Fr))
    (hWatch : Γ.Has "kissat_def_kitten_watch" (defKittenWatchSpecWith Fr))
    (hAssign : Γ.Has "kissat_def_kitten_assign" (fa1KittenAssignSpecWith Fr))
    (hFr : Fr hp h scr0.length R) (hok : FidK6BufOk scr0) (h4214 : 4214 < scr0.length) :
    let mv := scr0[4214]'h4214
    256 ≤ mv.toNat → mv.toNat ≤ 8192 → nv.toNat ≤ mv.toNat →
    scr0[fkhNv]?.getD 0#32 = nv →
    nana.toNat ≤ mv.toNat → nres.toNat ≤ 2 * mv.toNat →
    1 ≤ nkl.toNat → nkl.toNat ≤ mv.toNat →
    FidAnaInv scr0 mv.toNat scrb0 →
    (AnaPre scr0 confl_cid →
      DefK6Inv scrb0 ∧ DefK6OrigPres scr0 scrb0 ∧
      uip.toNat < 2 * nv.toNat ∧
      (scrb0[4224 + uip.toNat / 2]?.getD 0#32).toNat = (scrb0[fkhLvl]?.getD 0#32).toNat ∧
      0 < (scrb0[fkhLvl]?.getD 0#32).toNat ∧
      scrb0[4224 + 8 * mv.toNat]?.getD 0#32 = uip ∧
      (∀ k, 1 ≤ k → k < nkl.toNat →
        let l := (scrb0[4224 + 8 * mv.toNat + k]?.getD 0#32).toNat
        l < 2 * nv.toNat ∧
        (scrb0[4224 + l / 2]?.getD 0#32).toNat < (scrb0[fkhLvl]?.getD 0#32).toNat ∧
        ∃ j < (scrb0[fkhTrlEnd]?.getD 0#32).toNat,
          (scrb0[4224 + 5 * mv.toNat + j]?.getD 0#32).toNat = l ^^^ 1) ∧
      (∀ r < nres.toNat, (scrb0[4224 + 43 * mv.toNat + r]?.getD 0#32).toNat <
        (scrb0[fkhNc]?.getD 0#32).toNat) ∧
      (∀ β : Nat → Bool,
        (∀ r < nres.toNat, dk6Sat β scrb0 (scrb0[4224 + 43 * mv.toNat + r]?.getD 0#32).toNat) →
        ∃ k < nkl.toNat, evalLitVal β (scrb0[4224 + 8 * mv.toNat + k]?.getD 0#32).toNat = true)) →
    (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scrb0 ⋆ R) mb0 →
    (∀ (ok : Bool) (scrb : List (BitVec 32)) (mb : Mem 64),
      FidK6BufOk scrb → FidAnaPost scr0 mv.toNat scrb → DefK6AnaPost scr0 confl_cid scrb →
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scrb ⋆ R) mb → Q (ok, ()) mb) →
    wp Γ Q X (fidAnaJlvlMtfExpr h.scratch_buf hp mv nv nana nres nkl uip) mb0 := by
  intro mv hmv_lo hmv_hi hnv_le hnv_eq hnana_le hnres_hi hnkl_lo hnkl_hi hkb0 hsemb0 hmb0 hQret
  have hmv_eq : scr0[4214]?.getD 0#32 = mv := by
    rw [List.getElem?_eq_getElem h4214, Option.getD_some]
  have hmin : fidK6MinLen ≤ scr0.length := fidK6BufOk_min_len hok
  have hcap_lt : scr0.length < 2 ^ 30 := fidK6BufOk_len_lt hok
  have hfit_0 := fidK6BufOk_fit hok; unfold fkhMaxV at hfit_0; rw [hmv_eq] at hfit_0
  have hbge : 4224 + 47 * mv.toNat ≤ scr0.length := by omega
  let jlvlSem (scrb : List (BitVec 32)) (jlvl i : BitVec 32) : Prop :=
    AnaPre scr0 confl_cid →
      DefK6Inv scrb ∧ DefK6OrigPres scr0 scrb ∧
      uip.toNat < 2 * nv.toNat ∧ jlvl.toNat < (scrb[fkhLvl]?.getD 0#32).toNat ∧
      (scrb[4224 + uip.toNat / 2]?.getD 0#32).toNat = (scrb[fkhLvl]?.getD 0#32).toNat ∧
      (jlvl = 0#32 ∨ ∃ t < (scrb[fkhTrlEnd]?.getD 0#32).toNat,
        scrb[4224 + (scrb[4224 + 5 * mv.toNat + t]?.getD 0#32).toNat / 2]?.getD 0#32 = jlvl) ∧
      scrb[4224 + 8 * mv.toNat]?.getD 0#32 = uip ∧
      (∀ k, 1 ≤ k → k < nkl.toNat →
        let l := (scrb[4224 + 8 * mv.toNat + k]?.getD 0#32).toNat
        l < 2 * nv.toNat ∧ (scrb[4224 + l / 2]?.getD 0#32).toNat < (scrb[fkhLvl]?.getD 0#32).toNat ∧
        ∃ j < (scrb[fkhTrlEnd]?.getD 0#32).toNat,
          (scrb[4224 + 5 * mv.toNat + j]?.getD 0#32).toNat = l ^^^ 1) ∧
      (∀ k, 1 ≤ k → k < i.toNat →
        (scrb[4224 + (scrb[4224 + 8 * mv.toNat + k]?.getD 0#32).toNat / 2]?.getD 0#32).toNat ≤
          jlvl.toNat) ∧
      (∀ r < nres.toNat, (scrb[4224 + 43 * mv.toNat + r]?.getD 0#32).toNat <
        (scrb[fkhNc]?.getD 0#32).toNat) ∧
      (∀ β : Nat → Bool,
        (∀ r < nres.toNat, dk6Sat β scrb (scrb[4224 + 43 * mv.toNat + r]?.getD 0#32).toNat) →
        ∃ k < nkl.toNat, evalLitVal β (scrb[4224 + 8 * mv.toNat + k]?.getD 0#32).toNat = true)
  dsimp only [fidAnaJlvlMtfExpr]
  refine wp_loop_group (ts := [i32, i32])
    (fun rem (jlvl, i, ()) mb => ∃ scrb : List (BitVec 32), FidAnaInv scr0 mv.toNat scrb ∧
      jlvlSem scrb jlvl i ∧ 1 ≤ i.toNat ∧ i.toNat ≤ nkl.toNat ∧ rem = nkl.toNat - i.toNat ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scrb ⋆ R) mb)
    ?_ (fun L2 hL2 => head_wp_jump rfl rfl (hL2 (nkl.toNat - 1) (0#32, 1#32, ()) mb0
      ⟨scrb0, hkb0, fun hpre => by
        obtain ⟨hi0, ho0, hu0, hul0, hl0, hk0, hkr, hr0, he0⟩ := hsemb0 hpre
        exact ⟨hi0, ho0, hu0, hl0, hul0, Or.inl rfl, hk0, hkr, fun _ h1 h2 => by
          have : (1#32 : BitVec 32).toNat = 1 := rfl; omega, hr0, he0⟩,
        by decide, hnkl_lo, rfl, hmb0⟩))
  rintro L2 rem2 ⟨jlvl, i, ⟨⟩⟩ mb hL2 ⟨scrb, hkb, hsemb, hi_lo, hi_le, hrem2, hmb⟩
  subst hrem2
  have hlb : scrb.length = scr0.length := hkb.1
  have hmv_b : scrb[fkhMaxV]?.getD 0#32 = mv := by
    unfold fkhMaxV; rw [hkb.2.2.2.2.2.1 4214 (by omega) (by omega), hmv_eq]
  have hnv_b : scrb[fkhNv]?.getD 0#32 = nv := by
    unfold fkhNv; rw [hkb.2.1 4192 (by omega)]; exact hnv_eq
  refine scr_jnz_ult (fun hi_lt => ?_) (fun hi_ge => ?_)
  · change i.toNat < nkl.toNat at hi_lt
    have hi1 : (i + 1#32).toNat = i.toNat + 1 := scr_bv32_add1 (by omega)
    refine scr_off_load_wp (n := 4224 + 8 * mv.toNat + i.toNat)
      (scr_off_k_add 8 (mv := mv) (x := i) (by omega)) (by rw [hlb]; omega) hmb ?_
    let kl_l := scrb[4224 + 8 * mv.toNat + i.toNat]'(by rw [hlb]; omega)
    refine head_wp_lshr rfl rfl ?_
    let invI : BitVec 32 × List (BitVec 32) → Mem 64 → Prop := fun st mc =>
      FidAnaInv scr0 mv.toNat st.2 ∧ jlvlSem st.2 st.1 (i + 1#32) ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf st.2 ⋆ R) mc
    refine wp_join_state (ts := [i32]) (fun st : BitVec 32 × List (BitVec 32) => (st.1, ()))
      invI (fun _ ⟨jlvl', scrc⟩ mc ⟨hkc, hsemc, hmc⟩ =>
        head_wp_add rfl rfl <| head_wp_jump rfl rfl (hL2 (nkl.toNat - (i + 1#32).toNat)
          (jlvl', i + 1#32, ()) mc (by omega) ⟨scrc, hkc, hsemc, by omega, by omega, rfl, hmc⟩))
      (fun J3 hJ3 => ?_)
    have hkl_gd : scrb[4224 + 8 * mv.toNat + i.toNat]?.getD 0#32 = kl_l := by
      dsimp only [kl_l]; rw [List.getElem?_eq_getElem (by rw [hlb]; omega), Option.getD_some]
    refine scr_jnz_ult (fun hkv_lt => ?_) (fun hkv_ge => ?_)
    · change (kl_l >>> (1 : Nat)).toNat < nv.toNat at hkv_lt
      rw [scr_bv32_lshr1_nat] at hkv_lt
      refine scr_imm_off_load_wp (n := 4224 + kl_l.toNat / 2)
        (by change (4224#32 + (kl_l >>> (1 : Nat))).toNat = _
            rw [scr_off0_add (by rw [scr_bv32_lshr1_nat]; omega), scr_bv32_lshr1_nat])
        (by rw [hlb]; omega) hmb ?_
      let il := scrb[4224 + kl_l.toNat / 2]'(by rw [hlb]; omega)
      have hil_gd : scrb[4224 + kl_l.toNat / 2]?.getD 0#32 = il := by
        dsimp only [il]; rw [List.getElem?_eq_getElem (by rw [hlb]; omega), Option.getD_some]
      refine wp_join_state (ts := [i32]) (fun st : BitVec 32 × List (BitVec 32) => (st.1, ()))
        invI (fun _ st mc hst => head_wp_jump rfl rfl (hJ3 st mc hst)) (fun J4 hJ4 => ?_)
      refine scr_jnz_ugt (fun hil_gt => ?_) (fun hil_le => ?_)
      · change jlvl.toNat < il.toNat at hil_gt
        refine wp_join0 (fun mc => ∃ scrc, invI (il, scrc) mc)
          (fun _ mc ⟨scrc, hsc⟩ => head_wp_jump rfl rfl (hJ4 (il, scrc) mc hsc))
          (fun J5 hJ5 => ?_)
        refine scr_jnz_ugt_imm (fun hi_gt1 => ?_) (fun hi_le1 => ?_)
        · change 1 < i.toNat at hi_gt1
          refine head_wp_add rfl rfl <|
            scr_ptr_wp (n := 4224 + 8 * mv.toNat + i.toNat)
              (scr_off_k_add 8 (mv := mv) (x := i) (by omega)) <|
            head_wp_add rfl rfl <|
            scr_ptr_wp (n := 4224 + 8 * mv.toNat + 1)
              (scr_off_k_add 8 (mv := mv) (x := 1#32)
                (by change 4224 + 8 * mv.toNat + 1 < 2 ^ 32; omega)) <|
            scr_load_at_wp (n := 4224 + 8 * mv.toNat + 1) (by rw [hlb]; omega) hmb <|
            scr_store_at_wp (n := 4224 + 8 * mv.toNat + i.toNat) (by rw [hlb]; omega) hmb
              fun m1 hm1 =>
            head_wp_add rfl rfl <|
            scr_ptr_wp (n := 4224 + 8 * mv.toNat + 1)
              (scr_off_k_add 8 (mv := mv) (x := 1#32)
                (by change 4224 + 8 * mv.toNat + 1 < 2 ^ 32; omega)) <|
            scr_store_at_wp (n := 4224 + 8 * mv.toNat + 1)
              (by rw [List.length_set, hlb]; omega) hm1 fun m2 hm2 =>
            head_wp_jump rfl rfl (hJ5 m2 ?_)
          let l1 := scrb[4224 + 8 * mv.toNat + 1]'(by rw [hlb]; omega)
          let scrc1 := scrb.set (4224 + 8 * mv.toNat + i.toNat) l1
          let scrc := scrc1.set (4224 + 8 * mv.toNat + 1) kl_l
          have hkc1 : FidAnaInv scr0 mv.toNat scrc1 :=
            fidAnaInv_eq_set rfl (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))) hkb
          have hkc : FidAnaInv scr0 mv.toNat scrc :=
            fidAnaInv_eq_set rfl (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))) hkc1
          refine ⟨scrc, hkc, fun hpre => ?_, hm2⟩
          obtain ⟨hinvb, horigb, hu_lt, _, hu_lv, _, hk0, hkr, hk_le, hr_lt, hent⟩ := hsemb hpre
          have hcore1 := dk6_core_of_set_aux (mv := mv.toNat) (idx := 4224 + 8 * mv.toNat + i.toNat)
            (v := l1) (by rw [hmv_b]) hmv_lo (Or.inr (Or.inr ⟨by omega, by omega⟩))
            hinvb.2.1 hinvb.2.2.1 hinvb.2.2.2.1 hinvb.2.2.2.2.1 horigb
          have hfl1 : DefK6FlagsClean scrc1 := dk6_flagsClean_congr
            (List.getElem?_set_ne (by unfold fkhMaxV; omega))
            (List.getElem?_set_ne (by unfold fkhNv; omega))
            (fun v hv => by
              rw [List.getElem?_set_ne (by have := hinvb.2.1.1; rw [hmv_b] at this ⊢; omega)])
            hinvb.2.2.2.2.2
          have hmv_c1 : (scrc1[fkhMaxV]?.getD 0#32).toNat = mv.toNat := by
            dsimp only [scrc1]; rw [List.getElem?_set_ne (by unfold fkhMaxV; omega), hmv_b]
          have hcore2 := dk6_core_of_set_aux (mv := mv.toNat) (idx := 4224 + 8 * mv.toNat + 1)
            (v := kl_l) hmv_c1 hmv_lo (Or.inr (Or.inr ⟨by omega, by omega⟩))
            hcore1.1 hcore1.2.1 hcore1.2.2.1 hcore1.2.2.2.1 hcore1.2.2.2.2
          have hfl2 : DefK6FlagsClean scrc := dk6_flagsClean_congr
            (List.getElem?_set_ne (by unfold fkhMaxV; omega))
            (List.getElem?_set_ne (by unfold fkhNv; omega))
            (fun v hv => by
              have hnv_c1 : (scrc1[fkhNv]?.getD 0#32).toNat ≤ mv.toNat := by
                have := hcore1.1.1; rwa [hmv_c1] at this
              rw [List.getElem?_set_ne (by rw [hmv_c1]; omega)])
            hfl1
          have hne_c : ∀ idx, idx ≠ 4224 + 8 * mv.toNat + 1 → idx ≠ 4224 + 8 * mv.toNat + i.toNat →
              scrc[idx]? = scrb[idx]? := fun idx h1 h2 => by
            dsimp only [scrc, scrc1]
            rw [List.getElem?_set_ne h1.symm, List.getElem?_set_ne h2.symm]
          have hget_1 : scrc[4224 + 8 * mv.toNat + 1]?.getD 0#32 = kl_l := by
            dsimp only [scrc, scrc1]
            rw [List.getElem?_set_self (by rw [List.length_set, hlb]; omega), Option.getD_some]
          have hget_i : scrc[4224 + 8 * mv.toNat + i.toNat]?.getD 0#32 = l1 := by
            dsimp only [scrc, scrc1]
            rw [List.getElem?_set_ne (by omega), List.getElem?_set_self (by rw [hlb]; omega),
              Option.getD_some]
          have hl1_gd : scrb[4224 + 8 * mv.toNat + 1]?.getD 0#32 = l1 := by
            dsimp only [l1]; rw [List.getElem?_eq_getElem (by rw [hlb]; omega), Option.getD_some]
          have hki := hkr i.toNat hi_lo hi_lt; dsimp only at hki; rw [hkl_gd, hil_gd] at hki
          have hlv_eq : ∀ v < mv.toNat, scrc[4224 + v]? = scrb[4224 + v]? := fun v _ =>
            hne_c (4224 + v) (by omega) (by omega)
          have htrl_eq :
              ∀ t < mv.toNat, scrc[4224 + 5 * mv.toNat + t]? = scrb[4224 + 5 * mv.toNat + t]? :=
            fun t _ => hne_c (4224 + 5 * mv.toNat + t) (by omega) (by omega)
          have hlvl_c : scrc[fkhLvl]? = scrb[fkhLvl]? :=
            hne_c fkhLvl (by unfold fkhLvl; omega) (by unfold fkhLvl; omega)
          have hte_c : scrc[fkhTrlEnd]? = scrb[fkhTrlEnd]? :=
            hne_c fkhTrlEnd (by unfold fkhTrlEnd; omega) (by unfold fkhTrlEnd; omega)
          have hnc_c : scrc[fkhNc]? = scrb[fkhNc]? :=
            hne_c fkhNc (by unfold fkhNc; omega) (by unfold fkhNc; omega)
          have hbuf_c := fidAnaInv_bufOk hok h4214 hmv_eq hmv_hi hkc
          have hte_le : (scrb[fkhTrlEnd]?.getD 0#32).toNat ≤ mv.toNat := by
            have := hinvb.2.2.2.2.1.1; rw [hnv_b] at this; omega
          dsimp only
          refine ⟨⟨hbuf_c, hcore2.1, hcore2.2.1, hcore2.2.2.1, hcore2.2.2.2.1, hfl2⟩,
            hcore2.2.2.2.2, hu_lt, by rw [hlvl_c]; exact hki.2.1,
            by rw [hlvl_c, hlv_eq _ (by omega)]; exact hu_lv, ?_,
            by rw [hne_c (4224 + 8 * mv.toNat) (by omega) (by omega)]; exact hk0,
            fun k hk1 hk2 => ?_, fun k hk1 hk2 => ?_, fun r hr => ?_, fun β hβ => ?_⟩
          · obtain ⟨j, hj, htj⟩ := hki.2.2
            refine Or.inr ⟨j, by rw [hte_c]; exact hj, ?_⟩
            have hdiv : (kl_l.toNat ^^^ 1) / 2 = kl_l.toNat / 2 := by rw [fa1_nat_xor1_eq]; omega
            rw [htrl_eq j (by omega), htj, hdiv, hlv_eq _ (by omega)]; exact hil_gd
          · by_cases hk_1 : k = 1
            · subst hk_1; rw [hget_1, hlvl_c, hte_c, hlv_eq _ (by omega), hil_gd]
              refine ⟨hki.1, hki.2.1, let ⟨j, hj, htj⟩ := hki.2.2; ⟨j, hj, ?_⟩⟩
              rw [htrl_eq j (by omega)]; exact htj
            · by_cases hk_i : k = i.toNat
              · subst hk_i; rw [hget_i, hlvl_c, hte_c]
                have h1 := hkr 1 (by omega) (by omega); dsimp only at h1; rw [hl1_gd] at h1
                rw [hlv_eq _ (by omega)]
                refine ⟨h1.1, h1.2.1, let ⟨j, hj, htj⟩ := h1.2.2; ⟨j, hj, ?_⟩⟩
                rw [htrl_eq j (by omega)]; exact htj
              · rw [hne_c (4224 + 8 * mv.toNat + k) (by omega) (by omega), hlvl_c, hte_c]
                have hk0' := hkr k hk1 hk2; dsimp only at hk0'
                rw [hlv_eq _ (by omega)]
                refine ⟨hk0'.1, hk0'.2.1, let ⟨j, hj, htj⟩ := hk0'.2.2; ⟨j, hj, ?_⟩⟩
                rw [htrl_eq j (by omega)]; exact htj
          · rw [hi1] at hk2
            by_cases hk_1 : k = 1
            · subst hk_1; rw [hget_1, hlv_eq _ (by omega), hil_gd]; exact Nat.le_refl _
            · by_cases hk_i : k = i.toNat
              · subst hk_i; rw [hget_i]
                have h1 := hkr 1 (by omega) (by omega); dsimp only at h1; rw [hl1_gd] at h1
                rw [hlv_eq _ (by omega)]
                have hle1 := hk_le 1 (by omega) (by omega); rw [hl1_gd] at hle1; omega
              · rw [hne_c (4224 + 8 * mv.toNat + k) (by omega) (by omega)]
                have hk0' := hkr k hk1 (by omega); dsimp only at hk0'
                rw [hlv_eq _ (by omega)]
                have hlek := hk_le k hk1 (by omega); omega
          · rw [hnc_c, hne_c (4224 + 43 * mv.toNat + r) (by omega) (by omega)]; exact hr_lt r hr
          · have hβ' : ∀ r < nres.toNat,
                dk6Sat β scrb (scrb[4224 + 43 * mv.toNat + r]?.getD 0#32).toNat := by
              intro r hr
              have h1 := hβ r hr; rw [hne_c (4224 + 43 * mv.toNat + r) (by omega) (by omega)] at h1
              have h2 := (dk6_sat_of_set_aux (mv := mv.toNat)
                (idx := 4224 + 8 * mv.toNat + 1) hmv_c1
                hmv_lo (Or.inr (Or.inr ⟨by omega, by omega⟩))).mp h1
              exact (dk6_sat_of_set_aux (mv := mv.toNat) (idx := 4224 + 8 * mv.toNat + i.toNat)
                (by rw [hmv_b]) hmv_lo (Or.inr (Or.inr ⟨by omega, by omega⟩))).mp h2
            obtain ⟨k, hk, hev⟩ := hent β hβ'
            by_cases hk_1 : k = 1
            · subst hk_1; exact ⟨i.toNat, hi_lt, by rw [hget_i, ← hl1_gd]; exact hev⟩
            · by_cases hk_i : k = i.toNat
              · subst hk_i; exact ⟨1, by omega, by rw [hget_1, ← hkl_gd]; exact hev⟩
              · exact ⟨k, hk,
                  by rw [hne_c (4224 + 8 * mv.toNat + k) (by omega) (by omega)]; exact hev⟩
        · change i.toNat ≤ 1 at hi_le1
          have hi_eq1 : i.toNat = 1 := by omega
          refine head_wp_jump rfl rfl (hJ5 mb ⟨scrb, hkb, fun hpre => ?_, hmb⟩)
          obtain ⟨hinvb, horigb, hu_lt, _, hu_lv, _, hk0, hkr, _, hr_lt, hent⟩ := hsemb hpre
          have hki := hkr i.toNat hi_lo hi_lt; dsimp only at hki; rw [hkl_gd, hil_gd] at hki
          refine ⟨hinvb, horigb, hu_lt, hki.2.1, hu_lv, ?_, hk0, hkr,
            fun k hk1 hk2 => ?_, hr_lt, hent⟩
          · obtain ⟨j, hj, htj⟩ := hki.2.2
            have hdiv : (kl_l.toNat ^^^ 1) / 2 = kl_l.toNat / 2 := by rw [fa1_nat_xor1_eq]; omega
            exact Or.inr ⟨j, hj, by rw [htj, hdiv]; exact hil_gd⟩
          · rw [hi1] at hk2
            have hk_eq : k = i.toNat := by omega
            subst hk_eq; rw [hkl_gd, hil_gd]; exact Nat.le_refl _
      · change il.toNat ≤ jlvl.toNat at hil_le
        refine head_wp_jump rfl rfl (hJ4 (jlvl, scrb) mb ⟨hkb, fun hpre => ?_, hmb⟩)
        obtain ⟨hinvb, horigb, hu_lt, hjl_lt, hu_lv, hjl_ex, hk0, hkr, hk_le, hr_lt, hent⟩ :=
          hsemb hpre
        refine ⟨hinvb, horigb, hu_lt, hjl_lt, hu_lv, hjl_ex, hk0, hkr,
          fun k hk1 hk2 => ?_, hr_lt, hent⟩
        rw [hi1] at hk2
        by_cases hki : k < i.toNat
        · exact hk_le k hk1 hki
        · have hkeq : k = i.toNat := by omega
          subst hkeq; rw [hkl_gd, hil_gd]; exact hil_le
    · change nv.toNat ≤ (kl_l >>> (1 : Nat)).toNat at hkv_ge
      rw [scr_bv32_lshr1_nat] at hkv_ge
      refine head_wp_jump rfl rfl (hJ3 (jlvl, scrb) mb ⟨hkb, fun hpre => ?_, hmb⟩)
      exfalso
      have hki := (hsemb hpre).2.2.2.2.2.2.2.1 i.toNat hi_lo hi_lt
      rw [hkl_gd] at hki; omega
  · change nkl.toNat ≤ i.toNat at hi_ge
    have hi_eq : i.toNat = nkl.toNat := by omega
    have hready_b : AnaPre scr0 confl_cid →
        AnaReadySem scr0 scrb uip jlvl nkl nres := fun hpre => by
      obtain ⟨hinvb, horigb, hu_lt, hjl_lt, hu_lv, hjl_ex, hk0, hkr, hk_le, hr_lt, hent⟩ :=
        hsemb hpre
      refine ⟨hinvb, horigb, by rw [hnv_b]; exact hu_lt, hjl_lt, hu_lv,
        by simpa only [hmv_b] using hjl_ex,
        by simpa only [hmv_b] using hk0, fun k hk => ?_, fun k hk1 hk2 => ?_,
        fun r hr => by simpa only [hmv_b] using hr_lt r hr,
        fun β hβ => by simpa only [hmv_b] using hent β (by simpa only [hmv_b] using hβ)⟩
      · rw [hmv_b, hnv_b]
        by_cases hk0' : k = 0
        · subst hk0'; rw [Nat.add_zero, hk0]; exact hu_lt
        · exact (hkr k (by omega) hk).1
      · rw [hmv_b]; exact ⟨hk_le k hk1 (by omega), (hkr k hk1 hk2).2.2⟩
    refine wp_loop_group (ts := [i32])
      (fun rem (ai, ()) me => ∃ scre : List (BitVec 32), FidAnaInv scr0 mv.toNat scre ∧
        (AnaPre scr0 confl_cid → AnaReadySem scr0 scre uip jlvl nkl nres) ∧
        ai.toNat ≤ nana.toNat ∧ rem = nana.toNat - ai.toNat ∧
        (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scre ⋆ R) me)
      ?_ (fun L3 hL3 => head_wp_jump rfl rfl (hL3 nana.toNat (0#32, ()) mb
        ⟨scrb, hkb, hready_b, Nat.zero_le _, rfl, hmb⟩))
    rintro L3 rem3 ⟨ai, ⟨⟩⟩ me hL3 ⟨scre, hke, hseme, hai_le, hrem3, hme⟩
    subst hrem3
    have hle : scre.length = scr0.length := hke.1
    have hmv_e : scre[fkhMaxV]?.getD 0#32 = mv := by
      unfold fkhMaxV; rw [hke.2.2.2.2.2.1 4214 (by omega) (by omega), hmv_eq]
    obtain ⟨hpost_e, hbuf_e⟩ := fidAnaInv_to_post_ok hok h4214 hmv_eq hmv_hi hke
    refine scr_jnz_ult (fun hai_lt => ?_) (fun hai_ge => ?_)
    · change ai.toNat < nana.toNat at hai_lt
      have hai1 : (ai + 1#32).toNat = ai.toNat + 1 := scr_bv32_add1 (by omega)
      refine scr_off_load_wp (n := 4224 + 7 * mv.toNat + ai.toNat)
        (scr_off_k_add 7 (mv := mv) (x := ai) (by omega)) (by rw [hle]; omega) hme ?_
      refine fidAna_call_mtf hMtf hFr hok h4214 hmv_eq hmv_hi hme hke
        (fun scrf mf hkf hfr_m hmf => head_wp_add rfl rfl <| head_wp_jump rfl rfl
          (hL3 (nana.toNat - (ai + 1#32).toNat) (ai + 1#32, ()) mf (by omega)
            ⟨scrf, hkf, fun hpre => dk6_ready_of_mtf (fidAnaInv_bufOk hok h4214 hmv_eq hmv_hi hkf)
              (by rw [hkf.1, hle]) hmv_e hmv_lo hfr_m (hseme hpre), by omega, rfl, hmf⟩))
    · refine scr_imm_load_wp (n := 4193) rfl (by rw [hle]; omega) hme <|
        scr_imm_load_wp (n := 4206) rfl (by rw [hle]; omega) hme ?_
      let nc := scre[4193]'(by rw [hle]; omega)
      let alen := scre[4206]'(by rw [hle]; omega)
      refine scr_jnz_uge (fun _ => head_wp_ret rfl (hQret false scre me hbuf_e hpost_e
        (fun h1 h2 h3 h4 => let hr := hseme ⟨h1, h2, h3, h4⟩; ⟨hr.1, hr.2.1⟩) hme))
        (fun hnc_lt => ?_)
      change nc.toNat < (mv <<< 2#32).toNat at hnc_lt
      rw [fa1_bv32_shl2 (x := mv) (by omega)] at hnc_lt
      refine head_wp_add rfl rfl <| head_wp_add rfl rfl <|
        scr_imm_load_wp (n := 4207) rfl (by rw [hle]; omega) hme ?_
      let acap := scre[4207]'(by rw [hle]; omega)
      refine scr_jnz_ugt (fun _ => head_wp_ret rfl (hQret false scre me hbuf_e hpost_e
        (fun h1 h2 h3 h4 => let hr := hseme ⟨h1, h2, h3, h4⟩; ⟨hr.1, hr.2.1⟩) hme))
        (fun halen_le => ?_)
      change ((alen + nkl) + nres).toNat ≤ acap.toNat at halen_le
      have hnc_eq : scr0[4193]? = some nc := by
        rw [← hke.2.1 4193 (by omega)]; exact List.getElem?_eq_getElem (by rw [hle]; omega)
      have hal_eq : scr0[4206]? = some alen := by
        rw [← hke.2.2.2.1 4206 (by omega) (by omega)]
        exact List.getElem?_eq_getElem (by rw [hle]; omega)
      have hac_eq : scr0[4207]? = some acap := by
        rw [← hke.2.2.2.1 4207 (by omega) (by omega)]
        exact List.getElem?_eq_getElem (by rw [hle]; omega)
      have hac_get : scr0[4207]'(by omega) = acap :=
        Option.some.inj (by rw [← List.getElem?_eq_getElem, hac_eq])
      have halen_acap : alen.toNat ≤ acap.toNat := by
        have := fidK6BufOk_alen_le hbuf_e; unfold fkhAlen fkhAcap at this
        rwa [List.getElem?_eq_getElem (by rw [hle]; omega),
          List.getElem?_eq_getElem (by rw [hle]; omega), Option.getD_some, Option.getD_some] at this
      have hac_fit : 4224 + 47 * mv.toNat + acap.toNat ≤ scr0.length := by
        unfold fkhAcap at hfit_0; rwa [hac_eq, Option.getD_some] at hfit_0
      have hal_sum : ((alen + nkl) + nres).toNat = alen.toNat + nkl.toNat + nres.toNat := by
        rw [scr_bv32_add (by rw [scr_bv32_add (by omega)]; omega), scr_bv32_add (by omega)]
      rw [hal_sum] at halen_le
      refine fidAna_call_add_ticks hTicks hFr hmin hme hke (fun tk' mf hkf hmf => ?_)
      refine fidAna_commit_wp Γ Fr h hp R Q X scr0 (scre.set fkhTicks tk') confl_cid nres nkl nc
        alen uip jlvl mf hBt hWatch hAssign hFr hok h4214 hmv_lo hmv_hi
        (by change 4224 + 47 * mv.toNat + (scr0[4207]'_).toNat ≤ scr0.length
            rw [hac_get]; exact hac_fit)
        hcap_lt hnc_eq hal_eq (List.getElem?_eq_getElem _) hnc_lt hnkl_lo hnkl_hi hnres_hi
        (by change alen.toNat + nkl.toNat + nres.toNat ≤ (scr0[4207]'_).toNat
            rw [hac_get]; exact halen_le)
        hkf (fun hpre => dk6_ready_of_ticks hmv_e hmv_lo (hseme hpre)) hmf hQret

public theorem fidAna_post_res_wp (Γ : Env) (Fr : Fa1Frame) (h : FullHdr) (hp : BitVec 64)
    (R : Mem 64 → Prop) (Q : Post [Ty.bool]) (X : XPost) (scr0 scr_in : List (BitVec 32))
    (confl_cid nv uip : BitVec 32) (m_in : Mem 64)
    (hTicks : Γ.Has "kissat_def_kitten_add_ticks" (defKittenAddTicksSpecWith Fr))
    (hBt : Γ.Has "kissat_def_kitten_backtrack" (fa1KittenBacktrackSpecWith Fr))
    (hMtf : Γ.Has "kissat_def_kitten_mtf" (defKittenMtfSpecWith Fr))
    (hWatch : Γ.Has "kissat_def_kitten_watch" (defKittenWatchSpecWith Fr))
    (hAssign : Γ.Has "kissat_def_kitten_assign" (fa1KittenAssignSpecWith Fr))
    (hFr : Fr hp h scr0.length R) (hok : FidK6BufOk scr0) (h4214 : 4214 < scr0.length) :
    let mv := scr0[4214]'h4214
    nv.toNat ≤ mv.toNat → scr0[fkhNv]?.getD 0#32 = nv →
    FidAnaInv scr0 mv.toNat scr_in →
    (AnaPre scr0 confl_cid → AnaPostResSem scr0 scr_in uip) →
    (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr_in ⋆ R) m_in →
    (∀ (ok : Bool) (scrb : List (BitVec 32)) (mb : Mem 64),
      FidK6BufOk scrb → FidAnaPost scr0 mv.toNat scrb → DefK6AnaPost scr0 confl_cid scrb →
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scrb ⋆ R) mb → Q (ok, ()) mb) →
    wp Γ Q X (fidAnaPostResExpr h.scratch_buf hp mv nv uip) m_in := by
  intro mv hnv_le hnv_eq hkin hsemin hm_in hQret
  have hmv_eq : scr0[4214]?.getD 0#32 = mv := by
    rw [List.getElem?_eq_getElem h4214, Option.getD_some]
  have hmv_lo : 256 ≤ mv.toNat := by
    have := fidK6BufOk_mv_lo hok; unfold fkhMaxV at this; rwa [hmv_eq] at this
  have hmv_hi : mv.toNat ≤ 8192 := by
    have := fidK6BufOk_mv_hi hok; unfold fkhMaxV at this; rwa [hmv_eq] at this
  have hfit_0 := fidK6BufOk_fit hok; unfold fkhMaxV at hfit_0; rw [hmv_eq] at hfit_0
  have hbge : 4224 + 47 * mv.toNat ≤ scr0.length := by omega
  have hlin : scr_in.length = scr0.length := hkin.1
  dsimp only [fidAnaPostResExpr]
  refine scr_imm_load_wp (n := 4208) rfl (by rw [hlin]; omega) hm_in ?_
  let nana0 := scr_in[4208]'(by rw [hlin]; omega)
  have hnana0_gd : scr_in[fkhNana]?.getD 0#32 = nana0 := by
    dsimp only [fkhNana, nana0]
    rw [List.getElem?_eq_getElem (by rw [hlin]; omega), Option.getD_some]
  refine wp_join_state1 (fun x : Val i32 => x)
    (fun nana m => nana.toNat ≤ mv.toNat ∧
      (AnaPre scr0 confl_cid → nana.toNat = (scr_in[fkhNana]?.getD 0#32).toNat) ∧ m = m_in)
    ?_ (fun J hJ => scr_jnz_ugt
      (fun hgt => head_wp_jump rfl rfl (hJ mv m_in ⟨Nat.le_refl _, fun hpre => by
        exfalso
        have h1 := (hsemin hpre).2.2.2.2.2.2.1
        have hnv_in : (scr_in[fkhNv]?.getD 0#32).toNat = nv.toNat := by
          unfold fkhNv; rw [hkin.2.1 4192 (by omega)]; exact congrArg BitVec.toNat hnv_eq
        rw [hnv_in, hnana0_gd] at h1; change mv.toNat < nana0.toNat at hgt; omega, rfl⟩))
      (fun hle => head_wp_jump rfl rfl (hJ nana0 m_in ⟨hle, fun _ => by rw [hnana0_gd], rfl⟩)))
  rintro _ nana m ⟨hnana_le, hnana_sem, rfl⟩
  let unmarkSem (scra : List (BitVec 32)) (ai : BitVec 32) : Prop :=
    AnaPre scr0 confl_cid →
      DefK6ClausesOk scra ∧ DefK6UnitsOk scra ∧ DefK6WatchesOk scra ∧ DefK6TrailOk scra ∧
      DefK6OrigPres scr0 scra ∧ 0 < (scra[fkhLvl]?.getD 0#32).toNat ∧
      nana.toNat ≤ nv.toNat ∧ 1 ≤ (scra[fkhNkl]?.getD 0#32).toNat ∧
      (∀ k < nana.toNat, (scra[4224 + 7 * mv.toNat + k]?.getD 0#32).toNat < nv.toNat) ∧
      (∀ i j, i < j → j < nana.toNat →
        scra[4224 + 7 * mv.toNat + i]?.getD 0#32 ≠ scra[4224 + 7 * mv.toNat + j]?.getD 0#32) ∧
      (∀ v < nv.toNat, (scra[4224 + 6 * mv.toNat + v]?.getD 0#32 &&& 2#32) ≠ 0#32 ↔
        ∃ k, ai.toNat ≤ k ∧ k < nana.toNat ∧ (scra[4224 + 7 * mv.toNat + k]?.getD 0#32).toNat = v) ∧
      ((scra[fkhNres]?.getD 0#32).toNat ≤ 2 * mv.toNat →
        ∀ r < (scra[fkhNres]?.getD 0#32).toNat,
          (scra[4224 + 43 * mv.toNat + r]?.getD 0#32).toNat < (scra[fkhNc]?.getD 0#32).toNat) ∧
      (uip ≠ 0xFFFFFFFF#32 →
        uip.toNat < 2 * nv.toNat ∧
        (scra[4224 + uip.toNat / 2]?.getD 0#32).toNat = (scra[fkhLvl]?.getD 0#32).toNat ∧
        ((scra[fkhNkl]?.getD 0#32).toNat ≤ mv.toNat →
          (∀ k, 1 ≤ k → k < (scra[fkhNkl]?.getD 0#32).toNat →
            let l := (scra[4224 + 8 * mv.toNat + k]?.getD 0#32).toNat
            l < 2 * nv.toNat ∧
            (scra[4224 + l / 2]?.getD 0#32).toNat < (scra[fkhLvl]?.getD 0#32).toNat ∧
            ∃ j < (scra[fkhTrlEnd]?.getD 0#32).toNat,
              (scra[4224 + 5 * mv.toNat + j]?.getD 0#32).toNat = l ^^^ 1) ∧
          ((scra[fkhNres]?.getD 0#32).toNat ≤ 2 * mv.toNat → ∀ β : Nat → Bool,
            (∀ r < (scra[fkhNres]?.getD 0#32).toNat,
              dk6Sat β scra (scra[4224 + 43 * mv.toNat + r]?.getD 0#32).toNat) →
            evalLitVal β uip.toNat = true ∨
            ∃ k, 1 ≤ k ∧ k < (scra[fkhNkl]?.getD 0#32).toNat ∧
              evalLitVal β (scra[4224 + 8 * mv.toNat + k]?.getD 0#32).toNat = true)))
  refine wp_loop_group (ts := [i32])
    (fun rem (ai, ()) ma => ∃ scra : List (BitVec 32), FidAnaInv scr0 mv.toNat scra ∧
      unmarkSem scra ai ∧ ai.toNat ≤ nana.toNat ∧ rem = nana.toNat - ai.toNat ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scra ⋆ R) ma)
    ?_ (fun L1 hL1 => head_wp_jump rfl rfl (hL1 nana.toNat (0#32, ()) m
      ⟨scr_in, hkin, fun hpre => by
        have hs := hsemin hpre
        have hmv_in : scr_in[fkhMaxV]?.getD 0#32 = mv := by
          unfold fkhMaxV; rw [hkin.2.2.2.2.2.1 4214 (by omega) (by omega), hmv_eq]
        have hnv_in : scr_in[fkhNv]?.getD 0#32 = nv := by
          unfold fkhNv; rw [hkin.2.1 4192 (by omega)]; exact hnv_eq
        have hne := hnana_sem hpre
        rcases hs with
          ⟨hcl, hu, hw, htr, horig, hlvl, hna_le, hnkl, hana_lt, hana_nd, hfl, hres, huip⟩
        rw [hnv_in, ← hne] at hna_le
        rw [hmv_in, hnv_in, ← hne] at hana_lt hfl
        rw [hmv_in, ← hne] at hana_nd
        rw [hmv_in] at hres; rw [hmv_in, hnv_in] at huip
        exact ⟨hcl, hu, hw, htr, horig, hlvl, hna_le, hnkl, hana_lt, hana_nd,
          fun v hv => ⟨fun h1 => let ⟨k, hk, heq⟩ := (hfl v hv).mp h1; ⟨k, Nat.zero_le _, hk, heq⟩,
            fun ⟨k, _, hk, heq⟩ => (hfl v hv).mpr ⟨k, hk, heq⟩⟩, hres, huip⟩,
        Nat.zero_le _, rfl, hm_in⟩))
  rintro L1 rem1 ⟨ai, ⟨⟩⟩ ma hL1 ⟨scra, hka, hsema, hai_le, hrem1, hma⟩
  subst hrem1
  have hla : scra.length = scr0.length := hka.1
  have hmv_a : scra[fkhMaxV]?.getD 0#32 = mv := by
    unfold fkhMaxV; rw [hka.2.2.2.2.2.1 4214 (by omega) (by omega), hmv_eq]
  have hnv_a : scra[fkhNv]?.getD 0#32 = nv := by
    unfold fkhNv; rw [hka.2.1 4192 (by omega)]; exact hnv_eq
  obtain ⟨hpost_a, hbuf_a⟩ := fidAnaInv_to_post_ok hok h4214 hmv_eq hmv_hi hka
  refine scr_jnz_ult (fun hai_lt => ?_) (fun hai_ge => ?_)
  · change ai.toNat < nana.toNat at hai_lt
    have hai1 : (ai + 1#32).toNat = ai.toNat + 1 := scr_bv32_add1 (by omega)
    refine scr_off_load_wp (n := 4224 + 7 * mv.toNat + ai.toNat)
      (scr_off_k_add 7 (mv := mv) (x := ai) (by omega)) (by rw [hla]; omega) hma ?_
    let av := scra[4224 + 7 * mv.toNat + ai.toNat]'(by rw [hla]; omega)
    have hav_gd : scra[4224 + 7 * mv.toNat + ai.toNat]?.getD 0#32 = av := by
      dsimp only [av]; rw [List.getElem?_eq_getElem (by rw [hla]; omega), Option.getD_some]
    refine wp_join0 (fun mb => ∃ scrb, FidAnaInv scr0 mv.toNat scrb ∧
        unmarkSem scrb (ai + 1#32) ∧ (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scrb ⋆ R) mb)
      (fun _ mb ⟨scrb, hkb, hsemb, hmb⟩ => head_wp_add rfl rfl <| head_wp_jump rfl rfl
        (hL1 (nana.toNat - (ai + 1#32).toNat) (ai + 1#32, ()) mb (by omega)
          ⟨scrb, hkb, hsemb, by omega, rfl, hmb⟩))
      (fun J2 hJ2 => scr_jnz_ult (fun hav_lt => ?_) (fun hav_ge => ?_))
    · change av.toNat < nv.toNat at hav_lt
      refine head_wp_add rfl rfl <|
        scr_ptr_wp (n := 4224 + 6 * mv.toNat + av.toNat)
          (scr_off_k_add 6 (mv := mv) (x := av) (by omega)) <|
        scr_off_load_wp (n := 4224 + 6 * mv.toNat + av.toNat)
          (scr_off_k_add 6 (mv := mv) (x := av) (by omega)) (by rw [hla]; omega) hma <|
        head_wp_not_bits rfl <| head_wp_and rfl rfl <|
        scr_store_at_wp (n := 4224 + 6 * mv.toNat + av.toNat) (by rw [hla]; omega) hma
          fun mb hmb => head_wp_jump rfl rfl (hJ2 mb ?_)
      let fv' := scra[4224 + 6 * mv.toNat + av.toNat]'(by rw [hla]; omega) &&& ~~~2#32
      let scrb := scra.set (4224 + 6 * mv.toNat + av.toNat) fv'
      have hkb : FidAnaInv scr0 mv.toNat scrb :=
        fidAnaInv_eq_set rfl (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))) hka
      refine ⟨scrb, hkb, fun hpre => ?_, hmb⟩
      obtain ⟨hcl, hu, hw, htr, horig, hlvl, hna_le, hnkl, hana_lt, hana_nd, hfl, hres, huip⟩ :=
        hsema hpre
      have hcore := dk6_core_of_set_aux (mv := mv.toNat) (idx := 4224 + 6 * mv.toNat + av.toNat)
        (v := fv') (by rw [hmv_a]) hmv_lo (Or.inr (Or.inl ⟨by omega, by omega⟩)) hcl hu hw htr horig
      have hne : ∀ idx, idx ≠ 4224 + 6 * mv.toNat + av.toNat → scrb[idx]? = scra[idx]? :=
        fun _ h => List.getElem?_set_ne h.symm
      refine ⟨hcore.1, hcore.2.1, hcore.2.2.1, hcore.2.2.2.1, hcore.2.2.2.2,
        by rw [hne fkhLvl (by unfold fkhLvl; omega)]; exact hlvl, hna_le,
        by rw [hne fkhNkl (by unfold fkhNkl; omega)]; exact hnkl,
        fun k hk => by rw [hne _ (by omega)]; exact hana_lt k hk,
        fun i j hij hj => by rw [hne _ (by omega), hne _ (by omega)]; exact hana_nd i j hij hj,
        fun v hv => ?_,
        fun hnr r hr => by
          rw [hne fkhNres (by unfold fkhNres; omega)] at hnr hr
          rw [hne fkhNc (by unfold fkhNc; omega), hne _ (by omega)]; exact hres hnr r hr,
        fun huip_ne => ?_⟩
      · constructor
        · intro hnz
          by_cases hv_eq : v = av.toNat
          · subst hv_eq
            have hget : scrb[4224 + 6 * mv.toNat + av.toNat]?.getD 0#32 = fv' := by
              dsimp only [scrb]; rw [List.getElem?_set_self (by rw [hla]; omega), Option.getD_some]
            rw [hget] at hnz; exact absurd (bv32_clear_bit2 _) hnz
          · rw [hne _ (by omega)] at hnz
            obtain ⟨k, hk1, hk2, hkeq⟩ := (hfl v hv).mp hnz
            have hkne : k ≠ ai.toNat := fun heq => by
              subst heq; rw [hav_gd] at hkeq; exact hv_eq hkeq.symm
            exact ⟨k, by rw [hai1]; omega, hk2, by rw [hne _ (by omega)]; exact hkeq⟩
        · rintro ⟨k, hk1, hk2, hkeq⟩
          rw [hne _ (by omega)] at hkeq; rw [hai1] at hk1
          have hv_ne : v ≠ av.toNat := fun heq => by
            subst heq
            have hnd := hana_nd ai.toNat k (by omega) hk2
            rw [hav_gd] at hnd
            exact hnd (BitVec.eq_of_toNat_eq hkeq.symm)
          rw [hne _ (by omega)]
          exact (hfl v hv).mpr ⟨k, by omega, hk2, hkeq⟩
      · obtain ⟨hu_lt, hu_lv, hu_rest⟩ := huip huip_ne
        refine ⟨hu_lt, by rw [hne fkhLvl (by unfold fkhLvl; omega), hne _ (by omega)]; exact hu_lv,
          fun hnkl_le => ?_⟩
        rw [hne fkhNkl (by unfold fkhNkl; omega)] at hnkl_le
        obtain ⟨hkl_p, hent_p⟩ := hu_rest hnkl_le
        refine ⟨fun k hk1 hk2 => by
          dsimp only
          rw [hne fkhNkl (by unfold fkhNkl; omega)] at hk2
          have ⟨h1, h2, j, hj, h3⟩ := hkl_p k hk1 hk2
          have hte_le : (scra[fkhTrlEnd]?.getD 0#32).toNat ≤ mv.toNat := by
            have := htr.1; rw [hnv_a] at this; omega
          rw [hne fkhLvl (by unfold fkhLvl; omega), hne fkhTrlEnd (by unfold fkhTrlEnd; omega),
            hne (4224 + 8 * mv.toNat + k) (by omega),
            hne (4224 + (scra[4224 + 8 * mv.toNat + k]?.getD 0#32).toNat / 2) (by omega)]
          exact ⟨h1, h2, j, hj, by rw [hne (4224 + 5 * mv.toNat + j) (by omega)]; exact h3⟩,
          fun hnr β hβ => by
            rw [hne fkhNres (by unfold fkhNres; omega)] at hnr
            have hβ' : ∀ r < (scra[fkhNres]?.getD 0#32).toNat,
                dk6Sat β scra (scra[4224 + 43 * mv.toNat + r]?.getD 0#32).toNat := fun r hr => by
              have h1 := hβ r (by rw [hne fkhNres (by unfold fkhNres; omega)]; exact hr)
              rw [hne (4224 + 43 * mv.toNat + r) (by omega)] at h1
              exact (dk6_sat_of_set_aux (mv := mv.toNat) (idx := 4224 + 6 * mv.toNat + av.toNat)
                (by rw [hmv_a]) hmv_lo (Or.inr (Or.inl ⟨by omega, by omega⟩))).mp h1
            rcases hent_p hnr β hβ' with hl | ⟨k, hk1, hk2, hev⟩
            · exact Or.inl hl
            · exact Or.inr ⟨k, hk1, by rw [hne fkhNkl (by unfold fkhNkl; omega)]; exact hk2,
                by rw [hne (4224 + 8 * mv.toNat + k) (by omega)]; exact hev⟩⟩
    · change nv.toNat ≤ av.toNat at hav_ge
      refine head_wp_jump rfl rfl (hJ2 ma ⟨scra, hka, fun hpre => ?_, hma⟩)
      exfalso
      have h1 := (hsema hpre).2.2.2.2.2.2.2.2.1 ai.toNat hai_lt
      rw [hav_gd] at h1; omega
  · change nana.toNat ≤ ai.toNat at hai_ge
    have hai_eq : ai.toNat = nana.toNat := by omega
    have hclean : AnaPre scr0 confl_cid → DefK6Inv scra ∧ DefK6OrigPres scr0 scra := fun hpre => by
      obtain ⟨hcl, hu, hw, htr, horig, _, _, _, _, _, hfl, _, _⟩ := hsema hpre
      refine ⟨⟨hbuf_a, hcl, hu, hw, htr, fun v hv => ?_⟩, horig⟩
      rw [hmv_a]; rw [hnv_a] at hv
      by_cases h0 : (scra[4224 + 6 * mv.toNat + v]?.getD 0#32 &&& 2#32) = 0#32
      · exact h0
      · exfalso
        obtain ⟨k, hk1, hk2, _⟩ := (hfl v hv).mp h0
        omega
    have hret_false : wp Γ Q X (Expr.ret (rs := [Ty.bool]) (Arg.imm false, ())) ma :=
      head_wp_ret rfl (hQret false scra ma hbuf_a hpost_a
        (fun h1 h2 h3 h4 => hclean ⟨h1, h2, h3, h4⟩) hma)
    refine scr_imm_load_wp (n := 4210) rfl (by rw [hla]; omega) hma <|
      scr_imm_load_wp (n := 4209) rfl (by rw [hla]; omega) hma ?_
    let nres := scra[4210]'(by rw [hla]; omega)
    let nkl := scra[4209]'(by rw [hla]; omega)
    have hnres_gd : scra[fkhNres]?.getD 0#32 = nres := by
      dsimp only [fkhNres, nres]
      rw [List.getElem?_eq_getElem (by rw [hla]; omega), Option.getD_some]
    have hnkl_gd : scra[fkhNkl]?.getD 0#32 = nkl := by
      dsimp only [fkhNkl, nkl]; rw [List.getElem?_eq_getElem (by rw [hla]; omega), Option.getD_some]
    refine scr_jnz_eq_imm (fun _ => hret_false) (fun huip_ne => ?_)
    refine head_wp_shl rfl rfl <| scr_jnz_uge (fun _ => hret_false) (fun huip_lt => ?_)
    refine scr_jnz_ugt (fun _ => hret_false) (fun hnres_hi => ?_)
    refine scr_jnz_eq_imm (fun _ => hret_false) (fun hnkl_ne0 => ?_)
    refine scr_jnz_ugt (fun _ => hret_false) (fun hnkl_hi => ?_)
    change nres.toNat ≤ (mv <<< (1 : Nat)).toNat at hnres_hi
    rw [scr_bv32_shl1_nat (by omega)] at hnres_hi
    have hnkl_lo : 1 ≤ nkl.toNat := by
      have hne : nkl.toNat ≠ 0 := fun h0 => hnkl_ne0 (BitVec.eq_of_toNat_eq h0)
      omega
    change nkl.toNat ≤ mv.toNat at hnkl_hi
    have ho8 : (4224#32 + 8#32 * mv).toNat = 4224 + 8 * mv.toNat := by
      have h1 := scr_off_k_add 8 (mv := mv) (x := 0#32)
        (by change 4224 + 8 * mv.toNat + 0 < 2 ^ 32; omega)
      simpa using h1
    refine scr_ptr_wp (n := 4224 + 8 * mv.toNat) ho8 <|
      scr_store_at_wp (n := 4224 + 8 * mv.toNat) (by rw [hla]; omega) hma fun mb0 hmb0 => ?_
    let scrb0 := scra.set (4224 + 8 * mv.toNat) uip
    have hkb0 : FidAnaInv scr0 mv.toNat scrb0 :=
      fidAnaInv_eq_set rfl (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))) hka
    refine fidAna_jlvl_mtf_wp Γ Fr h hp R Q X scr0 scrb0 confl_cid nv nana nres nkl uip mb0
      hTicks hBt hMtf hWatch hAssign hFr hok h4214 hmv_lo hmv_hi hnv_le hnv_eq hnana_le
      hnres_hi hnkl_lo hnkl_hi hkb0 (fun hpre => ?_) hmb0 hQret
    have ⟨hinva, horiga⟩ := hclean hpre
    obtain ⟨_, _, _, _, _, hlvl, _, _, _, _, _, hres, huip⟩ := hsema hpre
    obtain ⟨hu_lt, hu_lv, hu_rest⟩ := huip huip_ne
    rw [hnkl_gd] at hu_rest; rw [hnres_gd] at hres hu_rest
    obtain ⟨hkl_p, hent_p⟩ := hu_rest hnkl_hi
    have hcore := dk6_core_of_set_aux (mv := mv.toNat) (idx := 4224 + 8 * mv.toNat) (v := uip)
      (by rw [hmv_a]) hmv_lo (Or.inr (Or.inr ⟨by omega, by omega⟩)) hinva.2.1 hinva.2.2.1
      hinva.2.2.2.1 hinva.2.2.2.2.1 horiga
    have hne : ∀ idx, idx ≠ 4224 + 8 * mv.toNat → scrb0[idx]? = scra[idx]? :=
      fun _ h => List.getElem?_set_ne h.symm
    have hfl0 : DefK6FlagsClean scrb0 := dk6_flagsClean_congr
      (hne fkhMaxV (by unfold fkhMaxV; omega)) (hne fkhNv (by unfold fkhNv; omega))
      (fun v hv => by rw [hne _ (by have := hinva.2.1.1; rw [hmv_a] at this ⊢; omega)])
      hinva.2.2.2.2.2
    have hget0 : scrb0[4224 + 8 * mv.toNat]?.getD 0#32 = uip := by
      dsimp only [scrb0]; rw [List.getElem?_set_self (by rw [hla]; omega), Option.getD_some]
    refine ⟨⟨fidAnaInv_bufOk hok h4214 hmv_eq hmv_hi hkb0,
      hcore.1, hcore.2.1, hcore.2.2.1, hcore.2.2.2.1, hfl0⟩, hcore.2.2.2.2,
      hu_lt, by rw [hne fkhLvl (by unfold fkhLvl; omega), hne _ (by omega)]; exact hu_lv,
      by rw [hne fkhLvl (by unfold fkhLvl; omega)]; exact hlvl, hget0,
      fun k hk1 hk2 => by
        dsimp only
        have ⟨h1, h2, j, hj, h3⟩ := hkl_p k hk1 hk2
        have hte_le : (scra[fkhTrlEnd]?.getD 0#32).toNat ≤ mv.toNat := by
          have := hinva.2.2.2.2.1.1; rw [hnv_a] at this; omega
        rw [hne fkhLvl (by unfold fkhLvl; omega), hne fkhTrlEnd (by unfold fkhTrlEnd; omega),
          hne (4224 + 8 * mv.toNat + k) (by omega),
          hne (4224 + (scra[4224 + 8 * mv.toNat + k]?.getD 0#32).toNat / 2) (by omega)]
        exact ⟨h1, h2, j, hj, by rw [hne (4224 + 5 * mv.toNat + j) (by omega)]; exact h3⟩,
      fun r hr => by
        rw [hne fkhNc (by unfold fkhNc; omega), hne (4224 + 43 * mv.toNat + r) (by omega)]
        exact hres hnres_hi r hr,
      fun β hβ => by
        have hβ' : ∀ r < nres.toNat,
            dk6Sat β scra (scra[4224 + 43 * mv.toNat + r]?.getD 0#32).toNat :=
          fun r hr => by
            have h1 := hβ r hr; rw [hne (4224 + 43 * mv.toNat + r) (by omega)] at h1
            exact (dk6_sat_of_set_aux (mv := mv.toNat) (idx := 4224 + 8 * mv.toNat) (by rw [hmv_a])
              hmv_lo (Or.inr (Or.inr ⟨by omega, by omega⟩))).mp h1
        rcases hent_p hnres_hi β hβ' with hl | ⟨k, hk1, hk2, hev⟩
        · exact ⟨0, by omega, by rw [Nat.add_zero, hget0]; exact hl⟩
        · exact ⟨k, hk2, by rw [hne (4224 + 8 * mv.toNat + k) (by omega)]; exact hev⟩⟩

end LeanQbe.T.Examples.Kissat.Proofs.Definition
