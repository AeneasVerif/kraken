/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Definition.kissat_def_kitten_add_ticks
public import LeanQbe.T.Examples.Kissat.Spec.Definition.kissat_def_kitten_analyze_clause
public import LeanQbe.T.Examples.Kissat.Spec.Definition.kissat_def_kitten_backtrack
public import LeanQbe.T.Examples.Kissat.Spec.Definition.kissat_def_kitten_mtf
public import LeanQbe.T.Examples.Kissat.Spec.Definition.kissat_def_kitten_watch
public import LeanQbe.T.Examples.Kissat.Spec.Definition.kissat_def_kitten_assign
public import LeanQbe.T.Examples.Kissat.Spec.Definition.kissat_def_kitten_analyze
public import LeanQbe.T.Examples.Kissat.Src.Definition
public import LeanQbe.T.Examples.Kissat.Proofs.Definition.Fa1PropHelpers
public import LeanQbe.T.Examples.Kissat.Proofs.Definition.Fa1AnalyzeHelpers
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Definition.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Definition.Fa1Basic
import LeanQbe.T.Examples.Kissat.Proofs.Definition.Fa1AnalyzePost
import LeanQbe.T.Examples.Kissat.Proofs.Definition.KittenScrOff
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.FrameCalcExt.SubExpr
import LeanQbe.T.Logic.ControlComb

/-!
# FrameCalc WP Proof of `kissat_def_kitten_analyze` (`Proofs.Definition.kissat_def_kitten_analyze`)

Provides both:
- `kissat_def_kitten_analyze_wp_framed` over any `Fr : Fa1Frame`
- `kissat_def_kitten_analyze_wp` against `defKittenAnalyzeSpec`
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.Kissat.Proofs.Definition

open LeanQbe.T
open LeanQbe.T.FC LeanQbe.T.FC.Ext
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Definition
open LeanQbe.T.Examples.Kissat.Src.Definition
open LeanQbe.T.Examples.Kissat.Ref

/-! ## 1. 1UIP Resolution Semantic Transition Lemmas -/

private theorem ana_origPres_of_ana_cl {scr0 scra scrb : List (BitVec 32)} {mv : Nat}
    (hmv : (scra[fkhMaxV]?.getD 0#32).toNat = mv) (hmv_lo : 256 ≤ mv)
    (hfit : 4224 + 47 * mv + (scra[fkhAcap]?.getD 0#32).toNat ≤ scra.length)
    (hok : FidK6BufOk scra) (hcl : DefK6ClausesOk scra)
    (horig : DefK6OrigPres scr0 scra)
    (hfr : ∀ idx < scra.length, idx ≠ fkhNana → idx ≠ fkhNkl → idx ≠ fkhNres → idx ≠ fkhOpen →
      (idx < 4224 + 6 * mv ∨ 4224 + 9 * mv ≤ idx) →
      (idx < 4224 + 43 * mv ∨ 4224 + 45 * mv ≤ idx) → scrb[idx]? = scra[idx]?) :
    DefK6OrigPres scr0 scrb := by
  have hnc_le := fidK6BufOk_nc_le hok; rw [hmv] at hnc_le
  have hal_le := fidK6BufOk_alen_le hok
  have hmv_eq : scrb[fkhMaxV]? = scra[fkhMaxV]? :=
    hfr fkhMaxV (by unfold fkhMaxV; omega) (by decide) (by decide) (by decide) (by decide)
      (Or.inl (by unfold fkhMaxV; omega)) (Or.inl (by unfold fkhMaxV; omega))
  have honc_eq : scrb[fkhOrigNc]? = scra[fkhOrigNc]? :=
    hfr fkhOrigNc (by unfold fkhOrigNc; omega) (by decide) (by decide) (by decide) (by decide)
      (Or.inl (by unfold fkhOrigNc; omega)) (Or.inl (by unfold fkhOrigNc; omega))
  refine dk6_origPres_trans horig ⟨honc_eq, hmv_eq, fun c hc => ?_⟩
  have hc_nc := Nat.lt_of_lt_of_le hc hcl.2.1
  have hof : scrb[4224 + 29 * mv + c]? = scra[4224 + 29 * mv + c]? :=
    hfr _ (by omega) (by unfold fkhNana; omega) (by unfold fkhNkl; omega)
      (by unfold fkhNres; omega) (by unfold fkhOpen; omega) (Or.inr (by omega)) (Or.inl (by omega))
  have hmt : scrb[4224 + 33 * mv + c]? = scra[4224 + 33 * mv + c]? :=
    hfr _ (by omega) (by unfold fkhNana; omega) (by unfold fkhNkl; omega)
      (by unfold fkhNres; omega) (by unfold fkhOpen; omega) (Or.inr (by omega)) (Or.inl (by omega))
  have hax : scrb[4224 + 37 * mv + c]? = scra[4224 + 37 * mv + c]? :=
    hfr _ (by omega) (by unfold fkhNana; omega) (by unfold fkhNkl; omega)
      (by unfold fkhNres; omega) (by unfold fkhOpen; omega) (Or.inr (by omega)) (Or.inl (by omega))
  have hsz : dk6Sz scrb c = dk6Sz scra c := by
    dsimp only [dk6Sz, dk6Meta]; rw [hmv_eq, hmv, hmt]
  refine ⟨by dsimp only [dk6Aux]; rw [hmv_eq, hmv, hax], hsz,
    fun k hk => ⟨k, by rw [hsz]; exact hk, ?_⟩⟩
  have hend_le := (hcl.2.2.1 c hc_nc).1
  dsimp only [dk6End] at hend_le
  have hlt : dk6Off scra c + k < (scra[fkhAlen]?.getD 0#32).toNat := by split at hend_le <;> omega
  dsimp only [dk6Lit, dk6Off]; rw [hmv_eq, hmv, hof]
  have har : scrb[4224 + 47 * mv + (scra[4224 + 29 * mv + c]?.getD 0#32).toNat + k]? =
      scra[4224 + 47 * mv + (scra[4224 + 29 * mv + c]?.getD 0#32).toNat + k]? :=
    hfr _ (by dsimp only [dk6Off] at hlt; rw [hmv] at hlt; omega)
      (by unfold fkhNana; omega) (by unfold fkhNkl; omega)
      (by unfold fkhNres; omega) (by unfold fkhOpen; omega) (Or.inr (by omega)) (Or.inr (by omega))
  rw [har]

private theorem ana_sat_of_ana_cl {scra scrb : List (BitVec 32)} {mv c : Nat} {β : Nat → Bool}
    (hmv : (scra[fkhMaxV]?.getD 0#32).toNat = mv) (hmv_lo : 256 ≤ mv)
    (hfit : 4224 + 47 * mv + (scra[fkhAcap]?.getD 0#32).toNat ≤ scra.length)
    (hok : FidK6BufOk scra) (hcl : DefK6ClausesOk scra)
    (hc : c < (scra[fkhNc]?.getD 0#32).toNat)
    (hfr : ∀ idx < scra.length, idx ≠ fkhNana → idx ≠ fkhNkl → idx ≠ fkhNres → idx ≠ fkhOpen →
      (idx < 4224 + 6 * mv ∨ 4224 + 9 * mv ≤ idx) →
      (idx < 4224 + 43 * mv ∨ 4224 + 45 * mv ≤ idx) → scrb[idx]? = scra[idx]?) :
    dk6Sat β scrb c ↔ dk6Sat β scra c := by
  have hnc_le := fidK6BufOk_nc_le hok; rw [hmv] at hnc_le
  have hal_le := fidK6BufOk_alen_le hok
  have hmv_eq : scrb[fkhMaxV]? = scra[fkhMaxV]? :=
    hfr fkhMaxV (by unfold fkhMaxV; omega) (by decide) (by decide) (by decide) (by decide)
      (Or.inl (by unfold fkhMaxV; omega)) (Or.inl (by unfold fkhMaxV; omega))
  have hof : scrb[4224 + 29 * mv + c]? = scra[4224 + 29 * mv + c]? :=
    hfr _ (by omega) (by unfold fkhNana; omega) (by unfold fkhNkl; omega)
      (by unfold fkhNres; omega) (by unfold fkhOpen; omega) (Or.inr (by omega)) (Or.inl (by omega))
  have hmt : scrb[4224 + 33 * mv + c]? = scra[4224 + 33 * mv + c]? :=
    hfr _ (by omega) (by unfold fkhNana; omega) (by unfold fkhNkl; omega)
      (by unfold fkhNres; omega) (by unfold fkhOpen; omega) (Or.inr (by omega)) (Or.inl (by omega))
  have hsz : dk6Sz scrb c = dk6Sz scra c := by
    dsimp only [dk6Sz, dk6Meta]; rw [hmv_eq, hmv, hmt]
  have hlit : ∀ k < dk6Sz scra c, dk6Lit scrb c k = dk6Lit scra c k := fun k hk => by
    have hend_le := (hcl.2.2.1 c hc).1
    dsimp only [dk6End] at hend_le
    have hlt : dk6Off scra c + k < (scra[fkhAlen]?.getD 0#32).toNat := by split at hend_le <;> omega
    dsimp only [dk6Lit, dk6Off]; rw [hmv_eq, hmv, hof]
    have har : scrb[4224 + 47 * mv + (scra[4224 + 29 * mv + c]?.getD 0#32).toNat + k]? =
        scra[4224 + 47 * mv + (scra[4224 + 29 * mv + c]?.getD 0#32).toNat + k]? :=
      hfr _ (by dsimp only [dk6Off] at hlt; rw [hmv] at hlt; omega)
        (by unfold fkhNana; omega) (by unfold fkhNkl; omega)
        (by unfold fkhNres; omega) (by unfold fkhOpen; omega)
        (Or.inr (by omega)) (Or.inr (by omega))
    rw [har]
  dsimp only [dk6Sat]
  constructor <;> rintro ⟨k, hk, hev⟩
  · rw [hsz] at hk; exact ⟨k, hk, by rw [← hlit k hk]; exact hev⟩
  · exact ⟨k, by rw [hsz]; exact hk, by rw [hlit k hk]; exact hev⟩

private theorem ana_init_sem {scr0 : List (BitVec 32)} {confl_cid : BitVec 32}
    (hpre : AnaPre scr0 confl_cid) :
    let scr4 := (((scr0.set 4209 1#32).set 4208 0#32).set 4210 0#32).set 4212 0#32
    DefK6AnaInv scr4 (scr0[fkhTrlEnd]?.getD 0#32).toNat ∧ DefK6OrigPres scr0 scr4 := by
  intro scr4
  rcases hpre with ⟨hinv, hlvl, _, _⟩
  have hmin := fidK6BufOk_min_len hinv.1
  have hmv_lo := fidK6BufOk_mv_lo hinv.1
  have hne : ∀ idx, idx ≠ 4208 → idx ≠ 4209 → idx ≠ 4210 → idx ≠ 4212 →
      scr4[idx]? = scr0[idx]? := fun idx h1 h2 h3 h4 => by
    dsimp only [scr4]
    rw [List.getElem?_set_ne h4.symm, List.getElem?_set_ne h3.symm,
      List.getElem?_set_ne h1.symm, List.getElem?_set_ne h2.symm]
  have hmv : scr4[fkhMaxV]? = scr0[fkhMaxV]? :=
    hne fkhMaxV (by decide) (by decide) (by decide) (by decide)
  have hnv : scr4[fkhNv]? = scr0[fkhNv]? :=
    hne fkhNv (by decide) (by decide) (by decide) (by decide)
  have hnc : scr4[fkhNc]? = scr0[fkhNc]? :=
    hne fkhNc (by decide) (by decide) (by decide) (by decide)
  have honc : scr4[fkhOrigNc]? = scr0[fkhOrigNc]? :=
    hne fkhOrigNc (by decide) (by decide) (by decide) (by decide)
  have hcl_eq : ∀ c < (scr0[fkhNc]?.getD 0#32).toNat,
      scr4[4224 + 29 * (scr0[fkhMaxV]?.getD 0#32).toNat + c]? =
        scr0[4224 + 29 * (scr0[fkhMaxV]?.getD 0#32).toNat + c]? ∧
      scr4[4224 + 33 * (scr0[fkhMaxV]?.getD 0#32).toNat + c]? =
        scr0[4224 + 33 * (scr0[fkhMaxV]?.getD 0#32).toNat + c]? ∧
      scr4[4224 + 37 * (scr0[fkhMaxV]?.getD 0#32).toNat + c]? =
        scr0[4224 + 37 * (scr0[fkhMaxV]?.getD 0#32).toNat + c]? := fun _ _ =>
    ⟨hne _ (by omega) (by omega) (by omega) (by omega),
     hne _ (by omega) (by omega) (by omega) (by omega),
     hne _ (by omega) (by omega) (by omega) (by omega)⟩
  have hsz_eq : ∀ c < (scr0[fkhNc]?.getD 0#32).toNat, dk6Sz scr4 c = dk6Sz scr0 c := fun c hc => by
    dsimp only [dk6Sz, dk6Meta]; rw [hmv, (hcl_eq c hc).2.1]
  have hlit_eq : ∀ c < (scr0[fkhNc]?.getD 0#32).toNat, ∀ k,
      dk6Lit scr4 c k = dk6Lit scr0 c k := fun c hc k => by
    dsimp only [dk6Lit, dk6Off]; rw [hmv, (hcl_eq c hc).1]
    exact congrArg (fun o => (o.getD 0#32).toNat)
      (hne (4224 + 47 * (scr0[fkhMaxV]?.getD 0#32).toNat +
        (scr0[4224 + 29 * (scr0[fkhMaxV]?.getD 0#32).toNat + c]?.getD 0#32).toNat + k)
        (by omega) (by omega) (by omega) (by omega))
  have hcl4 := dk6_clauses_congr hmv hnv hnc honc
    (hne fkhAlen (by decide) (by decide) (by decide) (by decide)) hcl_eq
    (fun k _ => hne (4224 + 47 * (scr0[fkhMaxV]?.getD 0#32).toNat + k)
      (by omega) (by omega) (by omega) (by omega)) hinv.2.1
  have hu4 := dk6_units_congr hmv (by rw [hnc]; exact Nat.le_refl _)
    (hne fkhNunits (by decide) (by decide) (by decide) (by decide))
    (fun u _ => hne (4224 + 41 * (scr0[fkhMaxV]?.getD 0#32).toNat + u)
      (by omega) (by omega) (by omega) (by omega))
    (fun c hc => by rw [(hcl_eq c hc).2.1]) hinv.2.2.1
  have hw4 : DefK6WatchesOk scr4 :=
    let ⟨chs, hch⟩ := hinv.2.2.2.1
    ⟨chs, dk6_watches_congr hmv hnv (by rw [hnc]; exact Nat.le_refl _)
      (fun l _ => ⟨hne (4224 + 11 * (scr0[fkhMaxV]?.getD 0#32).toNat + l)
          (by omega) (by omega) (by omega) (by omega),
        hne (4224 + 45 * (scr0[fkhMaxV]?.getD 0#32).toNat + l)
          (by omega) (by omega) (by omega) (by omega)⟩)
      (fun w _ => ⟨hne (4224 + 13 * (scr0[fkhMaxV]?.getD 0#32).toNat + w)
          (by omega) (by omega) (by omega) (by omega),
        hne (4224 + 21 * (scr0[fkhMaxV]?.getD 0#32).toNat + w)
          (by omega) (by omega) (by omega) (by omega)⟩)
      (fun c hc => ⟨hsz_eq c hc, fun _ => ⟨hlit_eq c hc 0, hlit_eq c hc 1⟩⟩) hch⟩
  have htr4 := dk6_trail_congr hmv hnv (by rw [hnc]; exact Nat.le_refl _)
    (hne fkhLvl (by decide) (by decide) (by decide) (by decide))
    (hne fkhTrlEnd (by decide) (by decide) (by decide) (by decide))
    (hne fkhIncons (by decide) (by decide) (by decide) (by decide))
    (fun v _ => ⟨hne (4224 + v) (by omega) (by omega) (by omega) (by omega),
      hne (4224 + (scr0[fkhMaxV]?.getD 0#32).toNat + v)
        (by omega) (by omega) (by omega) (by omega)⟩)
    (fun i _ => hne (4224 + 5 * (scr0[fkhMaxV]?.getD 0#32).toNat + i)
      (by omega) (by omega) (by omega) (by omega))
    (fun l _ => hne (4224 + 9 * (scr0[fkhMaxV]?.getD 0#32).toNat + l)
      (by omega) (by omega) (by omega) (by omega))
    (fun c hc => ⟨hsz_eq c hc, fun j hj => ⟨j, hj, hlit_eq c hc j⟩,
      fun l ⟨m, hm, hlm⟩ => ⟨m, by rw [hsz_eq c hc]; exact hm, by rw [hlit_eq c hc m]; exact hlm⟩⟩)
    hinv.2.2.2.2.1
  have hfl4 := dk6_flagsClean_congr hmv hnv
    (fun v _ => by rw [hne (4224 + 6 * (scr0[fkhMaxV]?.getD 0#32).toNat + v)
      (by omega) (by omega) (by omega) (by omega)]) hinv.2.2.2.2.2
  have h4208 : scr4[fkhNana]?.getD 0#32 = 0#32 := by
    dsimp only [scr4, fkhNana]
    rw [List.getElem?_set_ne (by decide), List.getElem?_set_ne (by decide),
      List.getElem?_set_self (by rw [List.length_set]; unfold fidK6MinLen at hmin; omega),
      Option.getD_some]
  have h4209 : scr4[fkhNkl]?.getD 0#32 = 1#32 := by
    dsimp only [scr4, fkhNkl]
    rw [List.getElem?_set_ne (by decide), List.getElem?_set_ne (by decide),
      List.getElem?_set_ne (by decide),
      List.getElem?_set_self (by unfold fidK6MinLen at hmin; omega), Option.getD_some]
  have h4210 : scr4[fkhNres]?.getD 0#32 = 0#32 := by
    dsimp only [scr4, fkhNres]; rw [List.getElem?_set_ne (by decide),
      List.getElem?_set_self (by simp only [List.length_set]; unfold fidK6MinLen at hmin; omega),
      Option.getD_some]
  have h4212 : scr4[fkhOpen]?.getD 0#32 = 0#32 := by
    dsimp only [scr4, fkhOpen]
    rw [List.getElem?_set_self (by simp only [List.length_set]; unfold fidK6MinLen at hmin; omega),
      Option.getD_some]
  have hte4 : scr4[fkhTrlEnd]? = scr0[fkhTrlEnd]? :=
    hne fkhTrlEnd (by decide) (by decide) (by decide) (by decide)
  have hfilt0 : ((List.range (scr0[fkhTrlEnd]?.getD 0#32).toNat).filter fun j =>
      let v := (scr4[4224 + 5 * (scr4[fkhMaxV]?.getD 0#32).toNat + j]?.getD 0#32).toNat / 2
      decide ((scr4[4224 + v]?.getD 0#32).toNat = (scr4[fkhLvl]?.getD 0#32).toNat ∧
        (scr4[4224 + 6 * (scr4[fkhMaxV]?.getD 0#32).toNat + v]?.getD 0#32 &&& 2#32) ≠
          0#32)).length = 0 := by
    rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
    intro j hj
    rw [List.mem_range] at hj
    have hv_lt : (scr4[4224 + 5 * (scr4[fkhMaxV]?.getD 0#32).toNat + j]?.getD 0#32).toNat / 2 <
        (scr4[fkhNv]?.getD 0#32).toNat := by
      have := (htr4.2.2.2.2.2.1 j (by rw [hte4]; exact hj)).1; omega
    have hfl0 := hfl4 _ hv_lt
    simp [hfl0]
  refine ⟨⟨hcl4, hu4, hw4, htr4,
    by rw [hne fkhLvl (by decide) (by decide) (by decide) (by decide)]; exact hlvl,
    by rw [hte4]; exact Nat.le_refl _,
    by rw [h4208]; exact Nat.zero_le _, by rw [h4209]; decide,
    fun ai hai => by rw [h4208] at hai; exact absurd hai (Nat.not_lt_zero _),
    fun _ j _ hj => by rw [h4208] at hj; exact absurd hj (Nat.not_lt_zero _),
    fun v hv => ⟨fun hnz => absurd (hfl4 v hv) hnz,
      fun ⟨ai, hai, _⟩ => by rw [h4208] at hai; exact absurd hai (Nat.not_lt_zero _)⟩,
    fun _ r hr => by rw [h4210] at hr; exact absurd hr (Nat.not_lt_zero _),
    fun _ => ⟨fun k h1 h2 => by rw [h4209] at h2; change k < 1 at h2; omega,
      fun v hv hnz => absurd (hfl4 v hv) hnz⟩,
    by rw [h4212, hfilt0]; rfl⟩,
    ⟨honc, hmv, fun c hc => by
      have hc_nc := Nat.lt_of_lt_of_le hc hinv.2.1.2.1
      exact ⟨by dsimp only [dk6Aux]; rw [hmv, (hcl_eq c hc_nc).2.2], hsz_eq c hc_nc,
        fun k hk => ⟨k, by rw [hsz_eq c hc_nc]; exact hk, hlit_eq c hc_nc k⟩⟩⟩⟩

private theorem ana_base_sem {scr0 scr4 scra : List (BitVec 32)} {mv : Nat} {confl_cid : BitVec 32}
    (hmv4 : (scr4[fkhMaxV]?.getD 0#32).toNat = mv) (hmv_lo : 256 ≤ mv) (hmv_hi : mv ≤ 8192)
    (hfit4 : 4224 + 47 * mv + (scr4[fkhAcap]?.getD 0#32).toNat ≤ scr4.length)
    (hok4 : FidK6BufOk scr4)
    (h4eq : scr4 = (((scr0.set 4209 1#32).set 4208 0#32).set 4210 0#32).set 4212 0#32)
    (hpre : AnaPre scr0 confl_cid)
    (hfr : ∀ idx < scr4.length, idx ≠ fkhNana → idx ≠ fkhNkl → idx ≠ fkhNres → idx ≠ fkhOpen →
      (idx < 4224 + 6 * mv ∨ 4224 + 9 * mv ≤ idx) →
      (idx < 4224 + 43 * mv ∨ 4224 + 45 * mv ≤ idx) → scra[idx]? = scr4[idx]?)
    (hpost : DefK6AnaClPost scr4 confl_cid 4294967295#32 scra) :
    AnaResSem scr0 scra (scr0[fkhTrlEnd]?.getD 0#32).toNat := by
  have ⟨hinv4, horig4⟩ := ana_init_sem hpre
  rw [← h4eq] at hinv4 horig4
  have hmin := fidK6BufOk_min_len hpre.1.1
  have hne4 : ∀ idx, idx ≠ 4208 → idx ≠ 4209 → idx ≠ 4210 → idx ≠ 4212 →
      scr4[idx]? = scr0[idx]? := fun idx h1 h2 h3 h4 => by
    rw [h4eq, List.getElem?_set_ne h4.symm, List.getElem?_set_ne h3.symm,
      List.getElem?_set_ne h1.symm, List.getElem?_set_ne h2.symm]
  have h4210 : (scr4[fkhNres]?.getD 0#32).toNat = 0 := by
    rw [h4eq]; dsimp only [fkhNres]
    rw [List.getElem?_set_ne (by decide),
      List.getElem?_set_self (by simp only [List.length_set]; unfold fidK6MinLen at hmin; omega),
      Option.getD_some]; rfl
  have hcid4 : confl_cid.toNat < (scr4[fkhNc]?.getD 0#32).toNat := by
    rw [hne4 fkhNc (by decide) (by decide) (by decide) (by decide)]; exact hpre.2.2.1
  have hsz4 : dk6Sz scr4 confl_cid.toNat = dk6Sz scr0 confl_cid.toNat := by
    dsimp only [dk6Sz, dk6Meta]
    rw [hne4 fkhMaxV (by decide) (by decide) (by decide) (by decide),
      hne4 _ (by omega) (by omega) (by omega) (by omega)]
  have hlit4 : ∀ k, dk6Lit scr4 confl_cid.toNat k = dk6Lit scr0 confl_cid.toNat k := fun k => by
    dsimp only [dk6Lit, dk6Off]
    rw [hne4 fkhMaxV (by decide) (by decide) (by decide) (by decide),
      hne4 (4224 + 29 * (scr0[fkhMaxV]?.getD 0#32).toNat + confl_cid.toNat)
        (by omega) (by omega) (by omega) (by omega)]
    exact congrArg (fun o => (o.getD 0#32).toNat)
      (hne4 (4224 + 47 * (scr0[fkhMaxV]?.getD 0#32).toNat +
        (scr0[4224 + 29 * (scr0[fkhMaxV]?.getD 0#32).toNat + confl_cid.toNat]?.getD 0#32).toNat + k)
        (by omega) (by omega) (by omega) (by omega))
  have hcf4 : ∀ k < dk6Sz scr4 confl_cid.toNat,
      dk6Lit scr4 confl_cid.toNat k / 2 ≠ (4294967295#32).toNat →
      ∃ j < (scr0[fkhTrlEnd]?.getD 0#32).toNat,
        (scr4[4224 + 5 * (scr4[fkhMaxV]?.getD 0#32).toNat + j]?.getD 0#32).toNat =
          dk6Lit scr4 confl_cid.toNat k ^^^ 1 := fun k hk _ => by
    rw [hsz4] at hk; rw [hlit4 k]
    obtain ⟨j, hj, htj⟩ := hpre.2.2.2 k hk
    exact ⟨j, hj, by rw [hne4 fkhMaxV (by decide) (by decide) (by decide) (by decide),
      hne4 _ (by omega) (by omega) (by omega) (by omega)]; exact htj⟩
  obtain ⟨hinva, hres_a, _, _, hmark_a⟩ := hpost (scr0[fkhTrlEnd]?.getD 0#32).toNat hinv4 hcid4 hcf4
  have horiga := ana_origPres_of_ana_cl hmv4 hmv_lo hfit4 hok4 hinv4.1 horig4 hfr
  refine ⟨hinva, horiga, fun hnr β hβ => ?_⟩
  have hmv_a : (scra[fkhMaxV]?.getD 0#32).toNat = mv := by
    rw [hfr fkhMaxV (by unfold fkhMaxV; omega) (by decide) (by decide) (by decide) (by decide)
      (Or.inl (by unfold fkhMaxV; omega)) (Or.inl (by unfold fkhMaxV; omega)), hmv4]
  have ⟨hnr_pos, _, hres0⟩ := hres_a (by rw [hmv4, ← hmv_a]; exact hnr)
  rw [h4210] at hnr_pos hres0
  have hsat_a := hβ 0 hnr_pos
  rw [hmv_a, ← hmv4, hres0] at hsat_a
  have hsat4 := (ana_sat_of_ana_cl hmv4 hmv_lo hfit4 hok4 hinv4.1 hcid4 hfr).mp hsat_a
  obtain ⟨k, hk, hev⟩ := hsat4
  have hl_lt : dk6Lit scr4 confl_cid.toNat k < 2 * (scr4[fkhNv]?.getD 0#32).toNat :=
    (hinv4.1.2.2.1 confl_cid.toNat hcid4).2.1 k hk
  have hnv_le := hinv4.1.1; rw [hmv4] at hnv_le
  have hne_skip : dk6Lit scr4 confl_cid.toNat k / 2 ≠ (4294967295#32).toNat := by
    have : (4294967295#32 : BitVec 32).toNat = 4294967295 := rfl; omega
  obtain ⟨j, hj, htj⟩ := hcf4 k hk hne_skip
  have hmk := hmark_a k hk hne_skip
  have hte_a : (scra[fkhTrlEnd]?.getD 0#32).toNat = (scr0[fkhTrlEnd]?.getD 0#32).toNat := by
    rw [hfr fkhTrlEnd (by unfold fkhTrlEnd; omega) (by decide) (by decide) (by decide) (by decide)
      (Or.inl (by unfold fkhTrlEnd; omega)) (Or.inl (by unfold fkhTrlEnd; omega)),
      hne4 fkhTrlEnd (by decide) (by decide) (by decide) (by decide)]
  have hnv_a : scra[fkhNv]? = scr4[fkhNv]? :=
    hfr fkhNv (by unfold fkhNv; omega) (by decide) (by decide) (by decide) (by decide)
      (Or.inl (by unfold fkhNv; omega)) (Or.inl (by unfold fkhNv; omega))
  have hte_le : (scr0[fkhTrlEnd]?.getD 0#32).toNat ≤ mv := by
    have := hinv4.2.2.2.1.1
    rw [hne4 fkhTrlEnd (by decide) (by decide) (by decide) (by decide)] at this; omega
  have htr_a : scra[4224 + 5 * mv + j]? = scr4[4224 + 5 * mv + j]? :=
    hfr _ (by omega) (by unfold fkhNana; omega) (by unfold fkhNkl; omega)
      (by unfold fkhNres; omega) (by unfold fkhOpen; omega) (Or.inl (by omega)) (Or.inl (by omega))
  have hdiv : (dk6Lit scr4 confl_cid.toNat k ^^^ 1) / 2 = dk6Lit scr4 confl_cid.toNat k / 2 := by
    rw [fa1_nat_xor1_eq]; omega
  refine ⟨j, by rw [hte_a]; exact hj, ?_⟩
  dsimp only
  rw [hmv_a, htr_a, ← hmv4, htj, hdiv, hnv_a]
  exact ⟨by omega, hmk, Or.inr hj,
    by rw [fa1_nat_xor1_inv]; exact hev⟩

private theorem ana_step_skip_sem {scr0 scrc : List (BitVec 32)} {mv idx' : Nat}
    (hmv : (scrc[fkhMaxV]?.getD 0#32).toNat = mv)
    (hsem : AnaResSem scr0 scrc (idx' + 1))
    (hskip : ¬ ((scrc[4224 + 5 * mv + idx']?.getD 0#32).toNat / 2 < (scrc[fkhNv]?.getD 0#32).toNat ∧
      (scrc[4224 + 6 * mv +
        (scrc[4224 + 5 * mv + idx']?.getD 0#32).toNat / 2]?.getD 0#32 &&& 2#32) ≠ 0#32 ∧
      (scrc[4224 + (scrc[4224 + 5 * mv + idx']?.getD 0#32).toNat / 2]?.getD 0#32).toNat =
        (scrc[fkhLvl]?.getD 0#32).toNat)) :
    AnaResSem scr0 scrc idx' := by
  rcases hsem with ⟨hinv, horig, hent⟩
  have htr_i := hinv.2.2.2.1.2.2.2.2.2.1 idx' (by have := hinv.2.2.2.2.2.1; omega)
  have hfilt : ((List.range (idx' + 1)).filter fun j =>
      let v := (scrc[4224 + 5 * (scrc[fkhMaxV]?.getD 0#32).toNat + j]?.getD 0#32).toNat / 2
      decide ((scrc[4224 + v]?.getD 0#32).toNat = (scrc[fkhLvl]?.getD 0#32).toNat ∧
        (scrc[4224 + 6 * (scrc[fkhMaxV]?.getD 0#32).toNat + v]?.getD 0#32 &&& 2#32) ≠
          0#32)).length =
      ((List.range idx').filter fun j =>
        let v := (scrc[4224 + 5 * (scrc[fkhMaxV]?.getD 0#32).toNat + j]?.getD 0#32).toNat / 2
        decide ((scrc[4224 + v]?.getD 0#32).toNat = (scrc[fkhLvl]?.getD 0#32).toNat ∧
          (scrc[4224 + 6 * (scrc[fkhMaxV]?.getD 0#32).toNat + v]?.getD 0#32 &&& 2#32) ≠
            0#32)).length := by
    rw [List.range_succ, List.filter_append, List.length_append]
    have hfalse : decide
        ((scrc[4224 +
          (scrc[4224 + 5 * (scrc[fkhMaxV]?.getD 0#32).toNat + idx']?.getD 0#32).toNat / 2]?.getD
          0#32).toNat =
        (scrc[fkhLvl]?.getD 0#32).toNat ∧
        (scrc[4224 + 6 * (scrc[fkhMaxV]?.getD 0#32).toNat +
          (scrc[4224 + 5 * (scrc[fkhMaxV]?.getD 0#32).toNat + idx']?.getD 0#32).toNat / 2]?.getD
          0#32 &&& 2#32) ≠ 0#32) = false := by
      rw [decide_eq_false_iff_not]
      intro ⟨h1, h2⟩
      apply hskip; rw [← hmv]
      exact ⟨by have := htr_i.1; omega, h2, h1⟩
    simp only [List.filter_cons, List.filter_nil]
    change _ + (if decide _ then [idx'] else []).length = _
    rw [hfalse]; simp
  refine ⟨⟨hinv.1, hinv.2.1, hinv.2.2.1, hinv.2.2.2.1, hinv.2.2.2.2.1,
    by have := hinv.2.2.2.2.2.1; omega,
    hinv.2.2.2.2.2.2.1, hinv.2.2.2.2.2.2.2.1, hinv.2.2.2.2.2.2.2.2.1,
    hinv.2.2.2.2.2.2.2.2.2.1, hinv.2.2.2.2.2.2.2.2.2.2.1, hinv.2.2.2.2.2.2.2.2.2.2.2.1,
    hinv.2.2.2.2.2.2.2.2.2.2.2.2.1, by rw [← hfilt]; exact hinv.2.2.2.2.2.2.2.2.2.2.2.2.2⟩,
    horig, fun hnr β hβ => ?_⟩
  obtain ⟨j, hj_te, hv_lt, hmk, hord, hev⟩ := hent hnr β hβ
  refine ⟨j, hj_te, hv_lt, hmk, ?_, hev⟩
  rcases hord with hlt_l | hlt_i
  · exact Or.inl hlt_l
  · by_cases hjeq : j = idx'
    · subst hjeq
      have hne_l :
          (scrc[4224 +
            (scrc[4224 + 5 * (scrc[fkhMaxV]?.getD 0#32).toNat + j]?.getD 0#32).toNat / 2]?.getD
            0#32).toNat ≠
          (scrc[fkhLvl]?.getD 0#32).toNat := fun heq =>
        hskip (by rw [← hmv]; exact ⟨hv_lt, hmk, heq⟩)
      have hle_l := htr_i.2.2.2.1
      exact Or.inl (by omega)
    · exact Or.inr (by omega)

private theorem ana_dec_open_inv {scr0 scrc : List (BitVec 32)} {mv idx' : Nat}
    {openC : BitVec 32} (hmv : (scrc[fkhMaxV]?.getD 0#32).toNat = mv) (hmv_lo : 256 ≤ mv)
    (hfit : 4224 + 47 * mv ≤ scrc.length)
    (hopen_gd : scrc[fkhOpen]?.getD 0#32 = openC)
    (hsem : AnaResSem scr0 scrc (idx' + 1))
    (hmatch : (scrc[4224 + 5 * mv + idx']?.getD 0#32).toNat / 2 < (scrc[fkhNv]?.getD 0#32).toNat ∧
      (scrc[4224 + 6 * mv +
        (scrc[4224 + 5 * mv + idx']?.getD 0#32).toNat / 2]?.getD 0#32 &&& 2#32) ≠ 0#32 ∧
      (scrc[4224 + (scrc[4224 + 5 * mv + idx']?.getD 0#32).toNat / 2]?.getD 0#32).toNat =
        (scrc[fkhLvl]?.getD 0#32).toNat) :
    let scrd := scrc.set 4212 (openC - 1#32)
    DefK6AnaInv scrd idx' ∧ DefK6OrigPres scr0 scrd ∧ AnaResEntails scrd (idx' + 1) := by
  intro scrd
  rcases hsem with ⟨hinv, horig, hent⟩
  have hfilt : ((List.range (idx' + 1)).filter fun j =>
      let v := (scrc[4224 + 5 * (scrc[fkhMaxV]?.getD 0#32).toNat + j]?.getD 0#32).toNat / 2
      decide ((scrc[4224 + v]?.getD 0#32).toNat = (scrc[fkhLvl]?.getD 0#32).toNat ∧
        (scrc[4224 + 6 * (scrc[fkhMaxV]?.getD 0#32).toNat + v]?.getD 0#32 &&& 2#32) ≠
          0#32)).length =
      ((List.range idx').filter fun j =>
        let v := (scrc[4224 + 5 * (scrc[fkhMaxV]?.getD 0#32).toNat + j]?.getD 0#32).toNat / 2
        decide ((scrc[4224 + v]?.getD 0#32).toNat = (scrc[fkhLvl]?.getD 0#32).toNat ∧
          (scrc[4224 + 6 * (scrc[fkhMaxV]?.getD 0#32).toNat + v]?.getD 0#32 &&& 2#32) ≠
            0#32)).length + 1 := by
    rw [List.range_succ, List.filter_append, List.length_append]
    have htrue : decide
        ((scrc[4224 +
          (scrc[4224 + 5 * (scrc[fkhMaxV]?.getD 0#32).toNat + idx']?.getD 0#32).toNat / 2]?.getD
          0#32).toNat =
        (scrc[fkhLvl]?.getD 0#32).toNat ∧
        (scrc[4224 + 6 * (scrc[fkhMaxV]?.getD 0#32).toNat +
          (scrc[4224 + 5 * (scrc[fkhMaxV]?.getD 0#32).toNat + idx']?.getD 0#32).toNat / 2]?.getD
          0#32 &&& 2#32) ≠ 0#32) = true := by
      rw [decide_eq_true_iff, hmv]; exact ⟨hmatch.2.2, hmatch.2.1⟩
    simp only [List.filter_cons, List.filter_nil]
    change _ + (if decide _ then [idx'] else []).length = _
    rw [htrue]; simp
  have hopen_pos : 0 < openC.toNat := by
    have h1 := hinv.2.2.2.2.2.2.2.2.2.2.2.2.2; rw [hopen_gd, hfilt] at h1; omega
  have hopen_sub : (openC - 1#32).toNat = openC.toNat - 1 := scr_bv32_sub1 hopen_pos
  have hne : ∀ idx, idx ≠ 4212 → scrd[idx]? = scrc[idx]? := fun _ h => List.getElem?_set_ne h.symm
  have hmv_d : scrd[fkhMaxV]? = scrc[fkhMaxV]? := hne fkhMaxV (by decide)
  have hnv_d : scrd[fkhNv]? = scrc[fkhNv]? := hne fkhNv (by decide)
  have hnc_d : scrd[fkhNc]? = scrc[fkhNc]? := hne fkhNc (by decide)
  have honc_d : scrd[fkhOrigNc]? = scrc[fkhOrigNc]? := hne fkhOrigNc (by decide)
  have hcl_eq : ∀ c < (scrc[fkhNc]?.getD 0#32).toNat,
      scrd[4224 + 29 * (scrc[fkhMaxV]?.getD 0#32).toNat + c]? =
        scrc[4224 + 29 * (scrc[fkhMaxV]?.getD 0#32).toNat + c]? ∧
      scrd[4224 + 33 * (scrc[fkhMaxV]?.getD 0#32).toNat + c]? =
        scrc[4224 + 33 * (scrc[fkhMaxV]?.getD 0#32).toNat + c]? ∧
      scrd[4224 + 37 * (scrc[fkhMaxV]?.getD 0#32).toNat + c]? =
        scrc[4224 + 37 * (scrc[fkhMaxV]?.getD 0#32).toNat + c]? := fun _ _ =>
    ⟨hne _ (by omega), hne _ (by omega), hne _ (by omega)⟩
  have hsz_eq : ∀ c, dk6Sz scrd c = dk6Sz scrc c := fun c => by
    dsimp only [dk6Sz, dk6Meta]; rw [hmv_d, hne _ (by omega)]
  have hlit_eq : ∀ c k, dk6Lit scrd c k = dk6Lit scrc c k := fun c k => by
    dsimp only [dk6Lit, dk6Off]
    rw [hmv_d, hne (4224 + 29 * (scrc[fkhMaxV]?.getD 0#32).toNat + c) (by omega)]
    exact congrArg (fun o => (o.getD 0#32).toNat)
      (hne (4224 + 47 * (scrc[fkhMaxV]?.getD 0#32).toNat +
        (scrc[4224 + 29 * (scrc[fkhMaxV]?.getD 0#32).toNat + c]?.getD 0#32).toNat + k) (by omega))
  have h4212 : scrd[fkhOpen]?.getD 0#32 = openC - 1#32 := by
    dsimp only [scrd, fkhOpen]; rw [List.getElem?_set_self (by omega), Option.getD_some]
  have hcl_d := dk6_clauses_congr hmv_d hnv_d hnc_d honc_d (hne fkhAlen (by decide)) hcl_eq
    (fun k _ => hne (4224 + 47 * (scrc[fkhMaxV]?.getD 0#32).toNat + k) (by omega)) hinv.1
  have hu_d := dk6_units_congr hmv_d (by rw [hnc_d]; exact Nat.le_refl _)
    (hne fkhNunits (by decide))
    (fun u _ => hne (4224 + 41 * (scrc[fkhMaxV]?.getD 0#32).toNat + u) (by omega))
    (fun c hc => by rw [(hcl_eq c hc).2.1]) hinv.2.1
  have hw_d : DefK6WatchesOk scrd :=
    let ⟨chs, hch⟩ := hinv.2.2.1
    ⟨chs, dk6_watches_congr hmv_d hnv_d (by rw [hnc_d]; exact Nat.le_refl _)
      (fun l _ => ⟨hne (4224 + 11 * (scrc[fkhMaxV]?.getD 0#32).toNat + l) (by omega),
        hne (4224 + 45 * (scrc[fkhMaxV]?.getD 0#32).toNat + l) (by omega)⟩)
      (fun w _ => ⟨hne (4224 + 13 * (scrc[fkhMaxV]?.getD 0#32).toNat + w) (by omega),
        hne (4224 + 21 * (scrc[fkhMaxV]?.getD 0#32).toNat + w) (by omega)⟩)
      (fun c _ => ⟨hsz_eq c, fun _ => ⟨hlit_eq c 0, hlit_eq c 1⟩⟩) hch⟩
  have htr_d := dk6_trail_congr hmv_d hnv_d (by rw [hnc_d]; exact Nat.le_refl _)
    (hne fkhLvl (by decide)) (hne fkhTrlEnd (by decide)) (hne fkhIncons (by decide))
    (fun v _ => ⟨hne (4224 + v) (by omega),
      hne (4224 + (scrc[fkhMaxV]?.getD 0#32).toNat + v) (by omega)⟩)
    (fun i _ => hne (4224 + 5 * (scrc[fkhMaxV]?.getD 0#32).toNat + i) (by omega))
    (fun l _ => hne (4224 + 9 * (scrc[fkhMaxV]?.getD 0#32).toNat + l) (by omega))
    (fun c _ => ⟨hsz_eq c, fun j hj => ⟨j, hj, hlit_eq c j⟩,
      fun l ⟨m, hm, hlm⟩ => ⟨m, by rw [hsz_eq c]; exact hm, by rw [hlit_eq c m]; exact hlm⟩⟩)
    hinv.2.2.2.1
  have hfilt_d : ((List.range idx').filter fun j =>
      let v := (scrd[4224 + 5 * (scrd[fkhMaxV]?.getD 0#32).toNat + j]?.getD 0#32).toNat / 2
      decide ((scrd[4224 + v]?.getD 0#32).toNat = (scrd[fkhLvl]?.getD 0#32).toNat ∧
        (scrd[4224 + 6 * (scrd[fkhMaxV]?.getD 0#32).toNat + v]?.getD 0#32 &&& 2#32) ≠ 0#32)) =
      ((List.range idx').filter fun j =>
        let v := (scrc[4224 + 5 * (scrc[fkhMaxV]?.getD 0#32).toNat + j]?.getD 0#32).toNat / 2
        decide ((scrc[4224 + v]?.getD 0#32).toNat = (scrc[fkhLvl]?.getD 0#32).toNat ∧
          (scrc[4224 + 6 * (scrc[fkhMaxV]?.getD 0#32).toNat + v]?.getD 0#32 &&& 2#32) ≠ 0#32)) := by
    congr 1; funext j; dsimp only
    rw [hmv_d, hne fkhLvl (by decide),
      hne (4224 + 5 * (scrc[fkhMaxV]?.getD 0#32).toNat + j) (by omega),
      hne (4224 + (scrc[4224 + 5 * (scrc[fkhMaxV]?.getD 0#32).toNat + j]?.getD 0#32).toNat / 2)
        (by omega),
      hne (4224 + 6 * (scrc[fkhMaxV]?.getD 0#32).toNat +
        (scrc[4224 + 5 * (scrc[fkhMaxV]?.getD 0#32).toNat + j]?.getD 0#32).toNat / 2) (by omega)]
  refine ⟨⟨hcl_d, hu_d, hw_d, htr_d,
    by rw [hne fkhLvl (by decide)]; exact hinv.2.2.2.2.1,
    by rw [hne fkhTrlEnd (by decide)]; have := hinv.2.2.2.2.2.1; omega,
    by rw [hne fkhNana (by decide), hnv_d]; exact hinv.2.2.2.2.2.2.1,
    by rw [hne fkhNkl (by decide)]; exact hinv.2.2.2.2.2.2.2.1,
    fun ai hai => by
      rw [hne fkhNana (by decide)] at hai; rw [hmv_d, hnv_d, hne _ (by omega)]
      exact hinv.2.2.2.2.2.2.2.2.1 ai hai,
    fun i j hij hj => by
      rw [hne fkhNana (by decide)] at hj; rw [hmv_d, hne _ (by omega), hne _ (by omega)]
      exact hinv.2.2.2.2.2.2.2.2.2.1 i j hij hj,
    fun v hv => by
      rw [hnv_d] at hv; rw [hmv_d, hne fkhNana (by decide), hne _ (by omega)]
      have h1 := hinv.2.2.2.2.2.2.2.2.2.2.1 v hv
      exact ⟨fun h => let ⟨ai, hai, heq⟩ := h1.mp h; ⟨ai, hai, by rw [hne _ (by omega)]; exact heq⟩,
        fun ⟨ai, hai, heq⟩ => h1.mpr ⟨ai, hai, by rw [hne _ (by omega)] at heq; exact heq⟩⟩,
    fun hnr r hr => by
      rw [hmv_d, hne fkhNres (by decide)] at hnr; rw [hne fkhNres (by decide)] at hr
      rw [hmv_d, hnc_d, hne (4224 + 43 * (scrc[fkhMaxV]?.getD 0#32).toNat + r) (by omega)]
      exact hinv.2.2.2.2.2.2.2.2.2.2.2.1 hnr r hr,
    fun hnkl => by
      rw [hmv_d, hne fkhNkl (by decide)] at hnkl
      have ⟨h1, h2⟩ := hinv.2.2.2.2.2.2.2.2.2.2.2.2.1 hnkl
      refine ⟨fun k hk1 hk2 => by
        rw [hne fkhNkl (by decide)] at hk2
        dsimp only; rw [hmv_d, hnv_d, hne fkhLvl (by decide), hne fkhTrlEnd (by decide),
          hne _ (by omega), hne _ (by omega)]
        have ⟨a, b, j, hj, c⟩ := h1 k hk1 hk2
        exact ⟨a, b, j, hj, by rw [hne _ (by omega)]; exact c⟩,
        fun v hv hmk hlv l hdiv hval => by
          rw [hnv_d] at hv; rw [hmv_d, hne _ (by omega)] at hmk hval
          rw [hne fkhLvl (by decide), hne _ (by omega)] at hlv
          obtain ⟨k, hk1, hk2, hkl⟩ := h2 v hv hmk hlv l hdiv hval
          exact ⟨k, hk1, by rw [hne fkhNkl (by decide)]; exact hk2,
            by rw [hmv_d, hne _ (by omega)]; exact hkl⟩⟩,
    by rw [h4212, hopen_sub, hfilt_d]; have := hinv.2.2.2.2.2.2.2.2.2.2.2.2.2
       rw [hopen_gd, hfilt] at this; omega⟩,
    dk6_origPres_trans horig ⟨honc_d, hmv_d, fun c hc => by
      have hc_nc := Nat.lt_of_lt_of_le hc hinv.1.2.1
      exact ⟨by dsimp only [dk6Aux]; rw [hmv_d, (hcl_eq c hc_nc).2.2], hsz_eq c,
        fun k hk => ⟨k, by rw [hsz_eq c]; exact hk, hlit_eq c k⟩⟩⟩,
    fun hnr β hβ => by
      rw [hmv_d, hne fkhNres (by decide)] at hnr
      have hβ' : ∀ r < (scrc[fkhNres]?.getD 0#32).toNat, dk6Sat β scrc
        (scrc[4224 + 43 * (scrc[fkhMaxV]?.getD 0#32).toNat + r]?.getD 0#32).toNat := fun r hr => by
        have h1 := hβ r (by rw [hne fkhNres (by decide)]; exact hr)
        rw [hmv_d, hne _ (by omega)] at h1
        dsimp only [dk6Sat] at h1 ⊢
        simp only [hsz_eq, hlit_eq] at h1; exact h1
      obtain ⟨j, hj, hv_lt, hmk, hord, hev⟩ := hent hnr β hβ'
      refine ⟨j, by rw [hne fkhTrlEnd (by decide)]; exact hj, ?_⟩
      dsimp only
      rw [hmv_d, hnv_d, hne fkhLvl (by decide),
        hne _ (by omega), hne _ (by omega), hne _ (by omega)]
      exact ⟨hv_lt, hmk, hord, hev⟩⟩

private theorem ana_break_uip_sem {scr0 scrd : List (BitVec 32)} {mv idx' : Nat}
    {p : BitVec 32} (hmv : (scrd[fkhMaxV]?.getD 0#32).toNat = mv)
    (hp_gd : scrd[4224 + 5 * mv + idx']?.getD 0#32 = p)
    (hinv : DefK6AnaInv scrd idx') (horig : DefK6OrigPres scr0 scrd)
    (hent : AnaResEntails scrd (idx' + 1))
    (hi_te : idx' < (scrd[fkhTrlEnd]?.getD 0#32).toNat)
    (hlvl_p : (scrd[4224 + p.toNat / 2]?.getD 0#32).toNat = (scrd[fkhLvl]?.getD 0#32).toNat)
    (hstop : scrd[fkhOpen]?.getD 0#32 = 0#32 ∨
      scrd[4224 + mv + p.toNat / 2]?.getD 0#32 = 0xFFFFFFFF#32) :
    AnaPostResSem scr0 scrd (p ^^^ 1#32) := by
  have htr_i := hinv.2.2.2.1.2.2.2.2.2.1 idx' hi_te
  rw [hmv, hp_gd] at htr_i
  have huip_n : (p ^^^ 1#32).toNat = p.toNat ^^^ 1 := by
    rw [fa1_bv32_xor1_toNat, fa1_nat_xor1_eq]
  have huip_div : (p ^^^ 1#32).toNat / 2 = p.toNat / 2 := by
    rw [huip_n, fa1_nat_xor1_eq]; omega
  have huip_lt : (p ^^^ 1#32).toNat < 2 * (scrd[fkhNv]?.getD 0#32).toNat :=
    fa1_bv32_xor1_lt p htr_i.1
  have hno_clvl : ∀ j < idx',
      (scrd[4224 + 6 * mv +
        (scrd[4224 + 5 * mv + j]?.getD 0#32).toNat / 2]?.getD 0#32 &&& 2#32) ≠ 0#32 →
      (scrd[4224 + (scrd[4224 + 5 * mv + j]?.getD 0#32).toNat / 2]?.getD 0#32).toNat <
        (scrd[fkhLvl]?.getD 0#32).toNat := by
    intro j hj hmk
    have htr_j := hinv.2.2.2.1.2.2.2.2.2.1 j (Nat.lt_trans hj hi_te)
    have hle_j : (scrd[4224 + (scrd[4224 + 5 * mv + j]?.getD 0#32).toNat / 2]?.getD 0#32).toNat ≤
        (scrd[fkhLvl]?.getD 0#32).toNat := by rw [← hmv]; exact htr_j.2.2.2.1
    rcases hstop with hopen0 | hrsn_inv
    · have hfilt0 := hinv.2.2.2.2.2.2.2.2.2.2.2.2.2
      rw [hopen0] at hfilt0
      have hnil := List.filter_eq_nil_iff.mp (List.length_eq_zero_iff.mp hfilt0.symm)
      have hff := hnil j (List.mem_range.mpr hj)
      dsimp only at hff; rw [decide_eq_true_iff, hmv] at hff
      have hne_l : (scrd[4224 + (scrd[4224 + 5 * mv + j]?.getD 0#32).toNat / 2]?.getD 0#32).toNat ≠
          (scrd[fkhLvl]?.getD 0#32).toNat := fun heq => hff ⟨heq, hmk⟩
      omega
    · have hdec := hinv.2.2.2.1.2.2.2.2.2.2.2.2.1 idx' j hj hi_te
      dsimp only at hdec; rw [hmv, hp_gd] at hdec
      have hne_l : scrd[4224 + (scrd[4224 + 5 * mv + j]?.getD 0#32).toNat / 2]?.getD 0#32 ≠
          scrd[4224 + p.toNat / 2]?.getD 0#32 := fun heq =>
        hdec (by rw [hlvl_p]; exact hinv.2.2.2.2.1) heq hrsn_inv
      have hne_n : (scrd[4224 + (scrd[4224 + 5 * mv + j]?.getD 0#32).toNat / 2]?.getD 0#32).toNat ≠
          (scrd[fkhLvl]?.getD 0#32).toNat := fun heq =>
        hne_l (BitVec.eq_of_toNat_eq (by rw [heq, hlvl_p]))
      omega
  refine ⟨hinv.1, hinv.2.1, hinv.2.2.1, hinv.2.2.2.1, horig, hinv.2.2.2.2.1,
    hinv.2.2.2.2.2.2.1, hinv.2.2.2.2.2.2.2.1, hinv.2.2.2.2.2.2.2.2.1,
    hinv.2.2.2.2.2.2.2.2.2.1, hinv.2.2.2.2.2.2.2.2.2.2.1, hinv.2.2.2.2.2.2.2.2.2.2.2.1,
    fun _ => ⟨huip_lt, by rw [huip_div]; exact hlvl_p, fun hnkl =>
      ⟨(hinv.2.2.2.2.2.2.2.2.2.2.2.2.1 hnkl).1, fun hnr β hβ => ?_⟩⟩⟩
  obtain ⟨j, hj_te, hv_lt, hmk, hord, hev⟩ := hent hnr β hβ
  by_cases hjeq : j = idx'
  · subst hjeq; left; rw [hmv, hp_gd] at hev; rw [huip_n]; exact hev
  · right
    have hlt_clvl :
        (scrd[4224 +
          (scrd[4224 + 5 * (scrd[fkhMaxV]?.getD 0#32).toNat + j]?.getD 0#32).toNat / 2]?.getD
          0#32).toNat <
        (scrd[fkhLvl]?.getD 0#32).toNat := by
      rcases hord with h1 | h1
      · exact h1
      · rw [hmv] at hmk ⊢; exact hno_clvl j (by omega) hmk
    have htr_j := hinv.2.2.2.1.2.2.2.2.2.1 j hj_te
    have hdiv_j :
        ((scrd[4224 + 5 * (scrd[fkhMaxV]?.getD 0#32).toNat + j]?.getD 0#32).toNat ^^^ 1) / 2 =
        (scrd[4224 + 5 * (scrd[fkhMaxV]?.getD 0#32).toNat + j]?.getD 0#32).toNat / 2 := by
      rw [fa1_nat_xor1_eq]; omega
    obtain ⟨k, hk1, hk2, hkl⟩ := (hinv.2.2.2.2.2.2.2.2.2.2.2.2.1 hnkl).2 _ hv_lt hmk hlt_clvl
      ((scrd[4224 + 5 * (scrd[fkhMaxV]?.getD 0#32).toNat + j]?.getD 0#32).toNat ^^^ 1)
      hdiv_j htr_j.2.2.1
    exact ⟨k, hk1, hk2, by rw [hkl]; exact hev⟩

private theorem ana_step_res_sem {scr0 scrd scre : List (BitVec 32)} {mv idx' : Nat}
    {p rsn : BitVec 32} (hmv : (scrd[fkhMaxV]?.getD 0#32).toNat = mv) (hmv_lo : 256 ≤ mv)
    (hfit : 4224 + 47 * mv + (scrd[fkhAcap]?.getD 0#32).toNat ≤ scrd.length)
    (hokd : FidK6BufOk scrd)
    (hp_gd : scrd[4224 + 5 * mv + idx']?.getD 0#32 = p)
    (hrsn_gd : scrd[4224 + mv + p.toNat / 2]?.getD 0#32 = rsn)
    (hrsn_ne : rsn ≠ 4294967295#32)
    (hinvd : DefK6AnaInv scrd idx') (horigd : DefK6OrigPres scr0 scrd)
    (hentd : AnaResEntails scrd (idx' + 1))
    (hi_te : idx' < (scrd[fkhTrlEnd]?.getD 0#32).toNat)
    (hfr : ∀ idx < scrd.length, idx ≠ fkhNana → idx ≠ fkhNkl → idx ≠ fkhNres → idx ≠ fkhOpen →
      (idx < 4224 + 6 * mv ∨ 4224 + 9 * mv ≤ idx) →
      (idx < 4224 + 43 * mv ∨ 4224 + 45 * mv ≤ idx) → scre[idx]? = scrd[idx]?)
    (hpost : DefK6AnaClPost scrd rsn (p >>> 1#32) scre) :
    AnaResSem scr0 scre idx' := by
  have htr_i := hinvd.2.2.2.1.2.2.2.2.2.1 idx' hi_te
  have hrsn_prop := hinvd.2.2.2.1.2.2.2.2.2.2.2.2.2.1 idx' hi_te
  dsimp only at htr_i hrsn_prop
  rw [hmv, hp_gd] at htr_i hrsn_prop
  have hrsn_d : scrd[4224 + mv + p.toNat / 2]?.getD 0xFFFFFFFF#32 = rsn := by
    have hlt_r : 4224 + mv + p.toNat / 2 < scrd.length := by
      have := hinvd.1.1; rw [hmv] at this; omega
    rw [List.getElem?_eq_getElem hlt_r, Option.getD_some] at hrsn_gd ⊢; exact hrsn_gd
  rw [hrsn_d] at hrsn_prop
  have hrsn_ok : rsn.toNat < (scrd[fkhNc]?.getD 0#32).toNat ∧
      (∃ k < dk6Sz scrd rsn.toNat, dk6Lit scrd rsn.toNat k = p.toNat) ∧
      ∀ k < dk6Sz scrd rsn.toNat, dk6Lit scrd rsn.toNat k ≠ p.toNat →
        ∃ j < idx', (scrd[4224 + 5 * mv + j]?.getD 0#32).toNat = dk6Lit scrd rsn.toNat k ^^^ 1 := by
    rcases hrsn_prop with ⟨hinv_r, _⟩ | hok_r
    · exact absurd hinv_r hrsn_ne
    · exact hok_r
  have hskip_n : (p >>> 1#32).toNat = p.toNat / 2 := scr_bv32_lshr1_nat p
  have hpre_cl : ∀ k < dk6Sz scrd rsn.toNat, dk6Lit scrd rsn.toNat k / 2 ≠ (p >>> 1#32).toNat →
      ∃ j < idx', (scrd[4224 + 5 * (scrd[fkhMaxV]?.getD 0#32).toNat + j]?.getD 0#32).toNat =
        dk6Lit scrd rsn.toNat k ^^^ 1 := fun k hk hne => by
    rw [hmv]; exact hrsn_ok.2.2 k hk (fun heq => hne (by rw [heq, hskip_n]))
  obtain ⟨hinve, hres_e, _, hmk_mono, hmk_cl⟩ := hpost idx' hinvd hrsn_ok.1 hpre_cl
  have horige := ana_origPres_of_ana_cl hmv hmv_lo hfit hokd hinvd.1 horigd hfr
  refine ⟨hinve, horige, fun hnr β hβ => ?_⟩
  have hmv_e : (scre[fkhMaxV]?.getD 0#32).toNat = mv := by
    rw [hfr fkhMaxV (by unfold fkhMaxV; omega) (by decide) (by decide) (by decide) (by decide)
      (Or.inl (by unfold fkhMaxV; omega)) (Or.inl (by unfold fkhMaxV; omega)), hmv]
  have hnv_e : scre[fkhNv]? = scrd[fkhNv]? :=
    hfr fkhNv (by unfold fkhNv; omega) (by decide) (by decide) (by decide) (by decide)
      (Or.inl (by unfold fkhNv; omega)) (Or.inl (by unfold fkhNv; omega))
  have hlvl_e : scre[fkhLvl]? = scrd[fkhLvl]? :=
    hfr fkhLvl (by unfold fkhLvl; omega) (by decide) (by decide) (by decide) (by decide)
      (Or.inl (by unfold fkhLvl; omega)) (Or.inl (by unfold fkhLvl; omega))
  have hte_e : scre[fkhTrlEnd]? = scrd[fkhTrlEnd]? :=
    hfr fkhTrlEnd (by unfold fkhTrlEnd; omega) (by decide) (by decide) (by decide) (by decide)
      (Or.inl (by unfold fkhTrlEnd; omega)) (Or.inl (by unfold fkhTrlEnd; omega))
  have hte_le : (scrd[fkhTrlEnd]?.getD 0#32).toNat ≤ mv := by
    have := hinvd.2.2.2.1.1; have := hinvd.1.1; rw [hmv] at this; omega
  have hnv_le : (scrd[fkhNv]?.getD 0#32).toNat ≤ mv := by have := hinvd.1.1; rwa [hmv] at this
  have htr_e : ∀ j < mv, scre[4224 + 5 * mv + j]? = scrd[4224 + 5 * mv + j]? := fun j _ =>
    hfr _ (by omega) (by unfold fkhNana; omega) (by unfold fkhNkl; omega)
      (by unfold fkhNres; omega) (by unfold fkhOpen; omega) (Or.inl (by omega)) (Or.inl (by omega))
  have hlv_e : ∀ v < mv, scre[4224 + v]? = scrd[4224 + v]? := fun v _ =>
    hfr _ (by omega) (by unfold fkhNana; omega) (by unfold fkhNkl; omega)
      (by unfold fkhNres; omega) (by unfold fkhOpen; omega) (Or.inl (by omega)) (Or.inl (by omega))
  have ⟨hnr_lt, hres_old, hres_new⟩ := hres_e (by rw [hmv, ← hmv_e]; exact hnr)
  have hβd : ∀ r < (scrd[fkhNres]?.getD 0#32).toNat, dk6Sat β scrd
      (scrd[4224 + 43 * (scrd[fkhMaxV]?.getD 0#32).toNat + r]?.getD 0#32).toNat := fun r hr => by
    have h1 := hβ r (Nat.lt_trans hr hnr_lt)
    rw [hmv_e, ← hmv, hres_old r hr] at h1
    have hrc := hinvd.2.2.2.2.2.2.2.2.2.2.2.1 (by omega) r hr
    exact (ana_sat_of_ana_cl hmv hmv_lo hfit hokd hinvd.1 hrc hfr).mp h1
  have hsat_rsn : dk6Sat β scrd rsn.toNat := by
    have h1 := hβ (scrd[fkhNres]?.getD 0#32).toNat hnr_lt
    rw [hmv_e, ← hmv, hres_new] at h1
    exact (ana_sat_of_ana_cl hmv hmv_lo hfit hokd hinvd.1 hrsn_ok.1 hfr).mp h1
  obtain ⟨j, hj_te, hv_lt, hmk, hord, hev⟩ := hentd (by omega) β hβd
  by_cases hjeq : j = idx'
  · subst hjeq
    rw [hmv, hp_gd] at hev
    have hfp : evalLitVal β p.toNat = false := by
      dsimp only [evalLitVal, litVar, litSign] at hev ⊢
      have hdiv_p : (p.toNat ^^^ 1) / 2 = p.toNat / 2 := by rw [fa1_nat_xor1_eq]; omega
      have hmod_p : (p.toNat ^^^ 1) % 2 = 1 - p.toNat % 2 := by rw [fa1_nat_xor1_eq]; omega
      rw [hdiv_p, hmod_p] at hev
      by_cases hpm : p.toNat % 2 = 0
      · rw [hpm] at hev ⊢; cases hβv : β (p.toNat / 2) <;> simp [hβv] at hev ⊢
      · have h1 : p.toNat % 2 = 1 := by omega
        rw [h1] at hev ⊢; cases hβv : β (p.toNat / 2) <;> simp [hβv] at hev ⊢
    obtain ⟨k, hk, hev_k⟩ := hsat_rsn
    have hne_p : dk6Lit scrd rsn.toNat k ≠ p.toNat := fun heq => by
      rw [heq, hfp] at hev_k; exact Bool.false_ne_true hev_k
    obtain ⟨j', hj'_lt, htj'⟩ := hrsn_ok.2.2 k hk hne_p
    have hne_div : dk6Lit scrd rsn.toNat k / 2 ≠ (p >>> 1#32).toNat := fun heq => by
      rw [hskip_n] at heq
      have hdiv_k : (dk6Lit scrd rsn.toNat k ^^^ 1) / 2 = dk6Lit scrd rsn.toNat k / 2 := by
        rw [fa1_nat_xor1_eq]; omega
      have hnd := (hinvd.2.2.2.1.2.2.2.2.2.2.1 j' j hj'_lt hi_te).1
      rw [hmv, hp_gd, htj', hdiv_k] at hnd
      exact hnd heq
    have hmk' := hmk_cl k hk hne_div
    have hl_lt := (hinvd.1.2.2.1 rsn.toNat hrsn_ok.1).2.1 k hk
    have hdiv_k : (dk6Lit scrd rsn.toNat k ^^^ 1) / 2 = dk6Lit scrd rsn.toNat k / 2 := by
      rw [fa1_nat_xor1_eq]; omega
    refine ⟨j', by rw [hte_e]; exact Nat.lt_trans hj'_lt hi_te, ?_⟩
    dsimp only
    rw [hmv_e, htr_e j' (by omega), htj', hdiv_k, hnv_e]
    exact ⟨by omega, by rw [← hmv]; exact hmk', Or.inr hj'_lt,
      by rw [fa1_nat_xor1_inv]; exact hev_k⟩
  · refine ⟨j, by rw [hte_e]; exact hj_te, ?_⟩
    dsimp only
    rw [hmv_e, htr_e j (by omega), hnv_e, hlvl_e]
    rw [hmv] at hv_lt hmk hord hev
    exact ⟨hv_lt,
      by rw [← hmv]; exact hmk_mono _ (by rw [hmv]; exact hv_lt) (by rw [hmv]; exact hmk),
      by rw [hlv_e _ (by omega)]; exact hord.imp id (fun h => by omega), hev⟩

private theorem ana_break_step {scr0 scrc : List (BitVec 32)} {mv : BitVec 32} {idx' : Nat}
    {nv clvl slit openC : BitVec 32}
    (hmv_c : (scrc[fkhMaxV]?.getD 0#32).toNat = mv.toNat) (hmv_lo : 256 ≤ mv.toNat)
    (hfit : 4224 + 47 * mv.toNat ≤ scrc.length)
    (hnv_c : scrc[fkhNv]?.getD 0#32 = nv) (hopen_gd : scrc[fkhOpen]?.getD 0#32 = openC)
    (hslit_gd : scrc[4224 + 5 * mv.toNat + idx']?.getD 0#32 = slit)
    (hpv_lt : slit.toNat / 2 < nv.toNat)
    (hfl_nz : (scrc[4224 + 6 * mv.toNat + slit.toNat / 2]?.getD 0#32 &&& 2#32) ≠ 0#32)
    (hlv_eq : scrc[4224 + slit.toNat / 2]?.getD 0#32 = clvl)
    (hsem1 : AnaResSem scr0 scrc (idx' + 1)) (hlvl1 : scrc[fkhLvl]?.getD 0#32 = clvl)
    (hstop : openC - 1#32 = 0#32 ∨
      (scrc.set 4212 (openC - 1#32))[4224 + mv.toNat + slit.toNat / 2]?.getD 0#32 = 4294967295#32) :
    AnaPostResSem scr0 (scrc.set 4212 (openC - 1#32)) (slit ^^^ 1#32) := by
  have hmatch :
      (scrc[4224 + 5 * mv.toNat + idx']?.getD 0#32).toNat / 2 < (scrc[fkhNv]?.getD 0#32).toNat ∧
      (scrc[4224 + 6 * mv.toNat +
        (scrc[4224 + 5 * mv.toNat + idx']?.getD 0#32).toNat / 2]?.getD 0#32 &&& 2#32) ≠ 0#32 ∧
      (scrc[4224 + (scrc[4224 + 5 * mv.toNat + idx']?.getD 0#32).toNat / 2]?.getD 0#32).toNat =
        (scrc[fkhLvl]?.getD 0#32).toNat := by
    rw [hslit_gd, hnv_c, hlvl1, hlv_eq]; exact ⟨hpv_lt, hfl_nz, rfl⟩
  have ⟨hinvd, horigd, hentd⟩ := ana_dec_open_inv hmv_c hmv_lo hfit hopen_gd hsem1 hmatch
  have hne_d : ∀ idx, idx ≠ 4212 → (scrc.set 4212 (openC - 1#32))[idx]? = scrc[idx]? :=
    fun _ h => List.getElem?_set_ne h.symm
  exact ana_break_uip_sem
    (hmv := by rw [hne_d fkhMaxV (by decide), hmv_c])
    (hp_gd := by rw [hne_d _ (by omega)]; exact hslit_gd)
    hinvd horigd hentd
    (by have := hsem1.1.2.2.2.2.2.1; rw [hne_d fkhTrlEnd (by decide)]; omega)
    (by rw [hne_d _ (by omega), hne_d fkhLvl (by decide), hlvl1, hlv_eq])
    (hstop.imp (fun h0 => by
      dsimp only [fkhOpen]; rw [List.getElem?_set_self (by omega), Option.getD_some, h0]) id)

private theorem ana_call_step {scr0 scrc scre : List (BitVec 32)} {mv : BitVec 32} {idx' : Nat}
    {nv clvl slit openC rsn : BitVec 32}
    (hmv_c : (scrc[fkhMaxV]?.getD 0#32).toNat = mv.toNat) (hmv_lo : 256 ≤ mv.toNat)
    (hbufd : FidK6BufOk (scrc.set 4212 (openC - 1#32)))
    (hnv_c : scrc[fkhNv]?.getD 0#32 = nv) (hopen_gd : scrc[fkhOpen]?.getD 0#32 = openC)
    (hslit_gd : scrc[4224 + 5 * mv.toNat + idx']?.getD 0#32 = slit)
    (hpv_lt : slit.toNat / 2 < nv.toNat)
    (hfl_nz : (scrc[4224 + 6 * mv.toNat + slit.toNat / 2]?.getD 0#32 &&& 2#32) ≠ 0#32)
    (hlv_eq : scrc[4224 + slit.toNat / 2]?.getD 0#32 = clvl)
    (hrsn_gd : (scrc.set 4212 (openC - 1#32))[4224 + mv.toNat + slit.toNat / 2]?.getD 0#32 = rsn)
    (hrsn_ne : rsn ≠ 4294967295#32)
    (hsem1 : AnaResSem scr0 scrc (idx' + 1)) (hlvl1 : scrc[fkhLvl]?.getD 0#32 = clvl)
    (hfr_e : ∀ idx < (scrc.set 4212 (openC - 1#32)).length,
      idx ≠ fkhNana → idx ≠ fkhNkl → idx ≠ fkhNres → idx ≠ fkhOpen →
      (idx < 4224 + 6 * mv.toNat ∨ 4224 + 9 * mv.toNat ≤ idx) →
      (idx < 4224 + 43 * mv.toNat ∨ 4224 + 45 * mv.toNat ≤ idx) →
      scre[idx]? = (scrc.set 4212 (openC - 1#32))[idx]?)
    (hpost_e : DefK6AnaClPost (scrc.set 4212 (openC - 1#32)) rsn (slit >>> 1#32) scre) :
    AnaResSem scr0 scre idx' ∧ scre[fkhLvl]?.getD 0#32 = clvl := by
  have hne_d : ∀ idx, idx ≠ 4212 → (scrc.set 4212 (openC - 1#32))[idx]? = scrc[idx]? :=
    fun _ h => List.getElem?_set_ne h.symm
  have hmv_d : ((scrc.set 4212 (openC - 1#32))[fkhMaxV]?.getD 0#32).toNat = mv.toNat := by
    rw [hne_d fkhMaxV (by decide), hmv_c]
  have hfitd := fidK6BufOk_fit hbufd; rw [hmv_d] at hfitd
  have hfit_c : 4224 + 47 * mv.toNat ≤ scrc.length := by rw [List.length_set] at hfitd; omega
  have hmatch :
      (scrc[4224 + 5 * mv.toNat + idx']?.getD 0#32).toNat / 2 < (scrc[fkhNv]?.getD 0#32).toNat ∧
      (scrc[4224 + 6 * mv.toNat +
        (scrc[4224 + 5 * mv.toNat + idx']?.getD 0#32).toNat / 2]?.getD 0#32 &&& 2#32) ≠ 0#32 ∧
      (scrc[4224 + (scrc[4224 + 5 * mv.toNat + idx']?.getD 0#32).toNat / 2]?.getD 0#32).toNat =
        (scrc[fkhLvl]?.getD 0#32).toNat := by
    rw [hslit_gd, hnv_c, hlvl1, hlv_eq]; exact ⟨hpv_lt, hfl_nz, rfl⟩
  have ⟨hinvd, horigd, hentd⟩ := ana_dec_open_inv hmv_c hmv_lo hfit_c hopen_gd hsem1 hmatch
  refine ⟨ana_step_res_sem hmv_d hmv_lo hfitd hbufd
    (by rw [hne_d _ (by omega)]; exact hslit_gd) hrsn_gd hrsn_ne hinvd horigd hentd
    (by have := hsem1.1.2.2.2.2.2.1; rw [hne_d fkhTrlEnd (by decide)]; omega)
    hfr_e hpost_e, ?_⟩
  rw [hfr_e fkhLvl (by unfold fkhLvl; omega) (by decide) (by decide) (by decide) (by decide)
    (Or.inl (by unfold fkhLvl; omega)) (Or.inl (by unfold fkhLvl; omega)),
    hne_d fkhLvl (by decide), hlvl1]

/-! ## 2. FrameCalc WP Proof of `kissat_def_kitten_analyze` -/

private theorem anaPost_to_ret {h : FullHdr} {hp : BitVec 64} {R : Mem 64 → Prop}
    {scr0 scrd : List (BitVec 32)} {mv confl_cid : BitVec 32} (_h4214 : 4214 < scr0.length)
    (hmv_eq : scr0[4214]?.getD 0#32 = mv)
    (hokd : FidK6BufOk scrd) (hpd : FidAnaPost scr0 mv.toNat scrd)
    (hsemd : DefK6AnaPost scr0 confl_cid scrd)
    {Q : Post [Ty.bool]} {ok : Bool} {md : Mem 64}
    (hmd : (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scrd ⋆ R) md)
    (hK : ∀ (ok : Bool) (scr' : List (BitVec 32)) (m' : Mem 64),
      FidK6BufOk scr' → scr'.length = scr0.length →
      (∀ i < 4193, scr'[i]? = scr0[i]?) →
      scr'[fkhOrigNc]? = scr0[fkhOrigNc]? →
      (scr0[fkhNc]?.getD 0#32).toNat ≤ (scr'[fkhNc]?.getD 0#32).toNat →
      (∀ cid < (scr0[fkhNc]?.getD 0#32).toNat,
        scr'[4224 + 37 * (scr0[fkhMaxV]?.getD 0#32).toNat + cid]? =
          scr0[4224 + 37 * (scr0[fkhMaxV]?.getD 0#32).toNat + cid]?) →
      scr'[fkhIncons]? = scr0[fkhIncons]? → scr'[fkhTickLim]? = scr0[fkhTickLim]? →
      scr'[fkhAcap]? = scr0[fkhAcap]? →
      scr'[fkhPhase]? = scr0[fkhPhase]? → scr'[fkhMaxV]? = scr0[fkhMaxV]? →
      scr'[fkhMaxCl]? = scr0[fkhMaxCl]? → scr'[fkhMaxOrig]? = scr0[fkhMaxOrig]? →
      DefK6AnaPost scr0 confl_cid scr' →
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr' ⋆ R) m' → Q (ok, ()) m') :
    Q (ok, ()) md := by
  have hmv_nat : (scr0[fkhMaxV]?.getD 0#32).toNat = mv.toNat := by
    unfold fkhMaxV; rw [hmv_eq]
  rw [hmv_nat] at hK
  exact hK ok scrd md hokd hpd.1 hpd.2.1 hpd.2.2.1 hpd.2.2.2.1 hpd.2.2.2.2.1
    hpd.2.2.2.2.2.1 hpd.2.2.2.2.2.2.1 hpd.2.2.2.2.2.2.2.1
    hpd.2.2.2.2.2.2.2.2.1 hpd.2.2.2.2.2.2.2.2.2.1 hpd.2.2.2.2.2.2.2.2.2.2.1
    hpd.2.2.2.2.2.2.2.2.2.2.2 hsemd hmd

private theorem ana_slit_facts {scrc : List (BitVec 32)} {mv i slit : BitVec 32}
    (hmv_hi : mv.toNat ≤ 8192) (hi_pos : 1 ≤ i.toNat) (hi_le : i.toNat ≤ mv.toNat)
    (hi1 : (i - 1#32).toNat = i.toNat - 1)
    (hana_lt : 4224 + 5 * mv.toNat + (i - 1#32).toNat < scrc.length)
    (hslit : slit = scrc[4224 + 5 * mv.toNat + (i - 1#32).toNat]'hana_lt) :
    (4294967295 + i.toNat) % 4294967296 = (i - 1#32).toNat ∧
    (4224 + 5 * mv.toNat + (2 ^ 32 - 1 + i.toNat)) % 2 ^ 32 =
      4224 + 5 * mv.toNat + (i - 1#32).toNat ∧
    (4224 + 5 * mv.toNat + (2 ^ 32 - 1 + i.toNat) % 2 ^ 32) % 2 ^ 32 =
      4224 + 5 * mv.toNat + (i - 1#32).toNat ∧
    (∀ h', scrc[(4224 + 5 * mv.toNat + (2 ^ 32 - 1 + i.toNat)) % 2 ^ 32]'h' = slit) ∧
    (∀ h', scrc[4224 + 5 * mv.toNat + (4294967295 + i.toNat) % 4294967296]'h' = slit) ∧
    (∀ h', scrc[(4224 + 5 * mv.toNat + (2 ^ 32 - 1 + i.toNat) % 2 ^ 32) % 2 ^ 32]'h' = slit) ∧
    (slit >>> 1#32).toNat = slit.toNat / 2 := by
  have hshr : (slit >>> 1#32).toNat = slit.toNat / 2 := by
    change (slit >>> (1 : Nat)).toNat = _; exact scr_bv32_lshr1_nat slit
  subst hslit
  have hsub_mod : (4294967295 + i.toNat) % 4294967296 = (i - 1#32).toNat := by omega
  have hmod1 : (4224 + 5 * mv.toNat + (2 ^ 32 - 1 + i.toNat)) % 2 ^ 32 =
      4224 + 5 * mv.toNat + (i - 1#32).toNat := by omega
  have hmod2 : (4224 + 5 * mv.toNat + (2 ^ 32 - 1 + i.toNat) % 2 ^ 32) % 2 ^ 32 =
      4224 + 5 * mv.toNat + (i - 1#32).toNat := by omega
  exact ⟨hsub_mod, hmod1, hmod2,
    fun _ => by simp only [hmod1],
    fun _ => by simp only [hsub_mod],
    fun _ => by simp only [hmod2], hshr⟩

private def AnaUipJoinInv (h : FullHdr) (hp : BitVec 64) (R : Mem 64 → Prop)
    (scr0 : List (BitVec 32)) (mv confl_cid clvl i : BitVec 32) :
    Tup Val [i32] → Mem 64 → Prop :=
  fun _ md => ∃ scrd,
    FidAnaInv scr0 mv.toNat scrd ∧
    (AnaPre scr0 confl_cid → AnaResSem scr0 scrd (i - 1#32).toNat ∧
      scrd[fkhLvl]?.getD 0#32 = clvl) ∧
    (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scrd ⋆ R) md

private c0_subexpr_slice! anaPrologueSub from kissat_def_kitten_analyze_body at []
  cut [cont at [to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF,
                to_store, storeSkip, to_store, storeSkip,
                to_store, storeSkip, to_store, storeSkip]]

private theorem ana_prologue_wp {Γ : Env} {Q : Post [Ty.bool]} {X : XPost}
    {hp : BitVec 64} {h : FullHdr}
    {scr0 : List (BitVec 32)} {R : Mem 64 → Prop} {m0 : Mem 64}
    {cont : Val i64 → Val i32 → Val i32 → Val i32 → Val i32 → Val i32 → Val i32 →
      Val i32 → Val i32 → Val i32 → Val i32 → Val i32 → Val i32 → Val i32 →
      Val i32 → Expr Val Cont [Ty.bool]}
    (hok : FidK6BufOk scr0)
    (h4214 : 4214 < scr0.length) (h4192 : 4192 < scr0.length)
    (hm0 : (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr0 ⋆ R) m0)
    (hret_false : Q (false, ()) m0)
    (hCont : ∀ (scr4 : List (BitVec 32)) (m4 : Mem 64),
      (scr0[4192]'h4192).toNat ≤ (scr0[4214]'h4214).toNat →
      FidAnaInv scr0 (scr0[4214]'h4214).toNat scr4 →
      scr4 = (((scr0.set 4209 1#32).set 4208 0#32).set 4210 0#32).set 4212 0#32 →
      scr4[fkhTrlEnd]? = scr0[fkhTrlEnd]? →
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr4 ⋆ R) m4 →
      wp Γ Q X (cont h.scratch_buf (scr0[4214]'h4214) (scr0[4192]'h4192)
        ((scr0[4214]'h4214) <<< 2#32) ((scr0[4214]'h4214) <<< 1#32)
        (4224#32 + (scr0[4214]'h4214)) (4224#32 + 5#32 * (scr0[4214]'h4214))
        (4224#32 + 6#32 * (scr0[4214]'h4214)) (4224#32 + 7#32 * (scr0[4214]'h4214))
        (4224#32 + 8#32 * (scr0[4214]'h4214)) (4224#32 + 29#32 * (scr0[4214]'h4214))
        (4224#32 + 33#32 * (scr0[4214]'h4214)) (4224#32 + 37#32 * (scr0[4214]'h4214))
        (4224#32 + 43#32 * (scr0[4214]'h4214)) (4224#32 + 47#32 * (scr0[4214]'h4214))) m4) :
    wp Γ Q X (anaPrologueSub hp cont) m0 := by
  have hmin : fidK6MinLen ≤ scr0.length := fidK6BufOk_min_len hok
  have h4209_lt : 4209 < scr0.length := by unfold fidK6MinLen at hmin; omega
  have h4208_lt : 4208 < (scr0.set 4209 1#32).length := by simp only [List.length_set]; omega
  have h4210_lt : 4210 < ((scr0.set 4209 1#32).set 4208 0#32).length := by
    simp only [List.length_set]; omega
  have h4212_lt : 4212 < (((scr0.set 4209 1#32).set 4208 0#32).set 4210 0#32).length := by
    simp only [List.length_set]; omega
  unfold anaPrologueSub
  sym =>
    fsteps_nogrp
    ftactic =>
      have hnv_le : (scr0[4192]'h4192).toNat ≤ (scr0[4214]'h4214).toNat := by
        have hnot : ¬ (scr0[4214]'h4214).toNat < (scr0[4192]'h4192).toNat := by assumption
        omega
      generalize hscr4_def :
        ((((scr0.set 4209 1#32).set 4208 0#32).set 4210 0#32).set 4212 0#32) = scr4
      have hk4 : FidAnaInv scr0 (scr0[4214]'h4214).toNat scr4 :=
        fidAnaInv_eq_set hscr4_def.symm (Or.inr (Or.inr (Or.inl rfl)))
          (fidAnaInv_eq_set rfl (Or.inr (Or.inl ⟨by omega, by omega⟩))
            (fidAnaInv_eq_set rfl (Or.inr (Or.inl ⟨by omega, by omega⟩))
              (fidAnaInv_eq_set rfl (Or.inr (Or.inl ⟨by omega, by omega⟩))
                (fidAnaInv_refl _ _))))
      have hte4 : scr4[fkhTrlEnd]? = scr0[fkhTrlEnd]? := by
        rw [← hscr4_def]; unfold fkhTrlEnd
        rw [List.getElem?_set_ne (by decide), List.getElem?_set_ne (by decide),
          List.getElem?_set_ne (by decide), List.getElem?_set_ne (by decide)]
      dsimp only
      refine hCont scr4 _ hnv_le hk4 hscr4_def.symm hte4 ?_
      rw [← hscr4_def]; subst_vars; fperm

/-- Framed FrameCalc WP soundness proof of `kissat_def_kitten_analyze` parameterized by
`Fr : Fa1Frame`. -/
private theorem kissat_def_kitten_analyze_wp_framed (Γ : Env) (Fr : Fa1Frame)
    (hTicks : Γ.Has "kissat_def_kitten_add_ticks" (defKittenAddTicksSpecWith Fr))
    (hAnaCl : Γ.Has "kissat_def_kitten_analyze_clause" (defKittenAnaClSpecWith Fr))
    (hBt : Γ.Has "kissat_def_kitten_backtrack" (fa1KittenBacktrackSpecWith Fr))
    (hMtf : Γ.Has "kissat_def_kitten_mtf" (defKittenMtfSpecWith Fr))
    (hWatch : Γ.Has "kissat_def_kitten_watch" (defKittenWatchSpecWith Fr))
    (hAssign : Γ.Has "kissat_def_kitten_assign" (fa1KittenAssignSpecWith Fr)) :
    ∀ a m Q X, fa1KittenAnalyzeSpecWith Fr a m Q X →
      Func.wp Γ kissat_def_kitten_analyze_body a m Q X := by
  rintro ⟨hp, confl_cid, ⟨⟩⟩ m0 Q X ⟨h, scr0, R, hok, hFr, hm0, hK⟩
  have hmv_lo : 256 ≤ (scr0[fkhMaxV]?.getD 0#32).toNat := fidK6BufOk_mv_lo hok
  have hmv_hi' : (scr0[fkhMaxV]?.getD 0#32).toNat ≤ 8192 := fidK6BufOk_mv_hi hok
  have hfit := fidK6BufOk_fit hok
  have hmin : fidK6MinLen ≤ scr0.length := fidK6BufOk_min_len hok
  have h4214 : 4214 < scr0.length := by unfold fidK6MinLen at hmin; omega
  have h4192 : 4192 < scr0.length := by omega
  let mv := scr0[4214]'h4214
  let nv := scr0[4192]'h4192
  have hmv_eq : scr0[4214]?.getD 0#32 = mv := by
    rw [List.getElem?_eq_getElem h4214, Option.getD_some]
  have hnv_eq : scr0[fkhNv]?.getD 0#32 = nv := by
    unfold fkhNv; rw [List.getElem?_eq_getElem h4192, Option.getD_some]
  have hmv_lo' : 256 ≤ mv.toNat := by unfold fkhMaxV at hmv_lo; rwa [hmv_eq] at hmv_lo
  have hmv_hi : mv.toNat ≤ 8192 := by unfold fkhMaxV at hmv_hi'; rwa [hmv_eq] at hmv_hi'
  have hlen_scr : 4224 + 47 * mv.toNat ≤ scr0.length := by
    unfold fkhMaxV at hfit; rw [hmv_eq] at hfit; omega
  have hret_false : Q (false, ()) m0 := by
    obtain ⟨hp0, _⟩ := fidAnaInv_to_post_ok hok h4214 hmv_eq hmv_hi (fidAnaInv_refl _ _)
    exact anaPost_to_ret h4214 hmv_eq hok hp0 (fun hinv _ _ _ => ⟨hinv, dk6_origPres_refl scr0⟩)
      hm0 hK
  unfold Func.wp
  rw [anaPrologueSub_eq]
  refine ana_prologue_wp hok h4214 h4192 hm0 hret_false ?_
  intro scr4 m4 hnv_le hk4 hscr4_eq hte4 hm4
  change nv.toNat ≤ mv.toNat at hnv_le
  dsimp only
  refine wp_call_of_spec _ _ (hAnaCl (hp, confl_cid, 4294967295#32, ()) m4 _ X
    ⟨h, scr4, R, fidAnaInv_bufOk hok h4214 hmv_eq hmv_hi hk4, by rw [hk4.1]; exact hFr, hm4,
      fun scra ma hla4 hfr_a' hpost_a hma => ?_⟩)
  have hmv_nat : scr0[4214]?.getD 0#32 = BitVec.ofNat 32 mv.toNat := by
    rw [hmv_eq, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hmva : (scr4[fkhMaxV]?.getD 0#32).toNat = mv.toNat := by
    unfold fkhMaxV; rw [hk4.2.2.2.2.2.1 4214 (by omega) (by omega), hmv_eq]
  have hka := fidAnaInv_of_ana_cl hk4 h4214 hmv_nat hmv_hi hla4 hfr_a'
  have hfr_a : ∀ idx < scr4.length, idx ≠ fkhNana → idx ≠ fkhNkl → idx ≠ fkhNres → idx ≠ fkhOpen →
      (idx < 4224 + 6 * mv.toNat ∨ 4224 + 9 * mv.toNat ≤ idx) →
      (idx < 4224 + 43 * mv.toNat ∨ 4224 + 45 * mv.toNat ≤ idx) → scra[idx]? = scr4[idx]? := by
    simpa only [hmva] using hfr_a'
  have hla : scra.length = scr0.length := hka.1
  have h4195_lt : 4195 < scra.length := by omega
  have h4197_lt : 4197 < scra.length := by omega
  let clvl := scra[4195]'h4195_lt
  let trail_end := scra[4197]'h4197_lt
  have hsem_a :
      AnaPre scr0 confl_cid → AnaResSem scr0 scra (scr0[fkhTrlEnd]?.getD 0#32).toNat :=
    fun hpre => ana_base_sem (mv := mv.toNat)
      (by unfold fkhMaxV; rw [hk4.2.2.2.2.2.1 4214 (by omega) (by omega), hmv_eq])
      hmv_lo' hmv_hi
      (by have hbuf4 := fidAnaInv_bufOk hok h4214 hmv_eq hmv_hi hk4
          have hf4 := fidK6BufOk_fit hbuf4
          unfold fkhMaxV at hf4
          rwa [hk4.2.2.2.2.2.1 4214 (by omega) (by omega), hmv_eq] at hf4)
      (fidAnaInv_bufOk hok h4214 hmv_eq hmv_hi hk4) hscr4_eq hpre hfr_a hpost_a
  have hte_a : trail_end = scr0[fkhTrlEnd]?.getD 0#32 := by
    have h1 := hfr_a fkhTrlEnd (by rw [hk4.1]; unfold fkhTrlEnd; omega) (by decide)
      (by decide) (by decide) (by decide) (Or.inl (by unfold fkhTrlEnd; omega))
      (Or.inl (by unfold fkhTrlEnd; omega))
    dsimp only [trail_end]
    rw [← Option.some_inj, ← List.getElem?_eq_getElem h4197_lt]
    change scra[fkhTrlEnd]? = some (scr0[fkhTrlEnd]?.getD 0#32)
    rw [h1, hte4, List.getElem?_eq_getElem (by unfold fkhTrlEnd; omega), Option.getD_some]
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_join_state1 (fun x : Val i32 => x)
        (fun max_b mb => max_b.toNat ≤ mv.toNat ∧
          (AnaPre scr0 confl_cid → max_b.toNat = (scr0[fkhTrlEnd]?.getD 0#32).toNat) ∧
          mb = ma) ?_ ?_
      · rintro J0 max_b m' ⟨hmax_le, hmax_sem, rfl⟩
        refine wp_join_state (ts := [i32, i32])
          (fun st : BitVec 32 × BitVec 32 × List (BitVec 32) => (st.1, st.2.1, ()))
          (fun st mc => FidAnaInv scr0 mv.toNat st.2.2 ∧
            (AnaPre scr0 confl_cid → AnaPostResSem scr0 st.2.2 st.2.1) ∧
            (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf st.2.2 ⋆ R) mc) ?_ ?_
        · rintro _ ⟨_, uip, scrc⟩ mc ⟨hkc, hsemc, hmc⟩
          exact fidAna_post_res_wp Γ Fr h hp R Q X scr0 scrc confl_cid nv uip mc
            hTicks hBt hMtf hWatch hAssign hFr hok h4214 hnv_le hnv_eq hkc hsemc hmc
            (fun ok scrd md hokd hpd hsemd hmd =>
              anaPost_to_ret h4214 hmv_eq hokd hpd hsemd hmd hK)
        · intro J hJ
          refine wp_loop_group (ts := [i32])
            (fun rem (i, ()) mc => ∃ scrc, FidAnaInv scr0 mv.toNat scrc ∧
              (AnaPre scr0 confl_cid → AnaResSem scr0 scrc i.toNat ∧
                scrc[fkhLvl]?.getD 0#32 = clvl) ∧
              i.toNat ≤ mv.toNat ∧ rem = i.toNat ∧
              (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scrc ⋆ R) mc)
            ?_ (fun L1 hL1 =>
              FC.Head.head_wp_jump rfl rfl (hL1 max_b.toNat (max_b, ()) m'
                ⟨scra, hka, fun hpre =>
                  ⟨hmax_sem hpre ▸ hsem_a hpre,
                    by dsimp only [clvl, fkhLvl]
                       rw [List.getElem?_eq_getElem h4195_lt, Option.getD_some]⟩,
                  hmax_le, rfl, hma⟩))
          rintro L1 rem1 ⟨i, ⟨⟩⟩ mc hL1 ⟨scrc, hkc, hsemc, hi_le, hrem1, hmc⟩
          subst hrem1
          have hlc : scrc.length = scr0.length := hkc.1
          have h4212_ltc : 4212 < scrc.length := by omega
          have hmv_c : (scrc[fkhMaxV]?.getD 0#32).toNat = mv.toNat := by
            unfold fkhMaxV; rw [hkc.2.2.2.2.2.1 4214 (by omega) (by omega), hmv_eq]
          have hno_uip : AnaPre scr0 confl_cid →
              AnaPostResSem scr0 scrc 4294967295#32 := fun hpre => by
            obtain ⟨⟨hinv, horig, _⟩, _⟩ := hsemc hpre
            exact ⟨hinv.1, hinv.2.1, hinv.2.2.1, hinv.2.2.2.1, horig, hinv.2.2.2.2.1,
              hinv.2.2.2.2.2.2.1, hinv.2.2.2.2.2.2.2.1, hinv.2.2.2.2.2.2.2.2.1,
              hinv.2.2.2.2.2.2.2.2.2.1, hinv.2.2.2.2.2.2.2.2.2.2.1,
              hinv.2.2.2.2.2.2.2.2.2.2.2.1, fun hne => absurd rfl hne⟩
          sym =>
            fsteps_nogrp
            · ftactic => exact hJ (i, 4294967295#32, scrc) mc ⟨hkc, hno_uip, hmc⟩
            · ftactic =>
                have hc' : i ≠ 0#32 := by assumption
                have hi_pos : 1 ≤ i.toNat := by
                  have : i.toNat ≠ 0 := fun h0 => hc' (BitVec.eq_of_toNat_eq h0)
                  omega
                have hi1 : (i - 1#32).toNat = i.toNat - 1 := scr_bv32_sub1 hi_pos
                have hi_step : i.toNat = (i - 1#32).toNat + 1 := by omega
                have hana_lt : 4224 + 5 * mv.toNat + (i - 1#32).toNat < scrc.length := by
                  rw [hlc]; omega
                generalize hslit_def :
                  scrc[4224 + 5 * mv.toNat + (i - 1#32).toNat]'hana_lt = slit
                have hslit_gd :
                    scrc[4224 + 5 * mv.toNat + (i - 1#32).toNat]?.getD 0#32 = slit := by
                  rw [List.getElem?_eq_getElem hana_lt, Option.getD_some, hslit_def]
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    refine wp_join_group (ts := [i32])
                      (AnaUipJoinInv h hp R scr0 mv confl_cid clvl i) ?_ ?_
                    · rintro _ _ md ⟨scrd, hkd, hsemd, hmd⟩
                      exact FC.Head.head_wp_jump rfl rfl
                        (hL1 (i.toNat - 1) (i - 1#32, ()) md
                          (by omega) ⟨scrd, hkd, hsemd, by omega, hi1.symm, hmd⟩)
                    · intro J2 hJ2
                      generalize hscrd_def :
                        scrc.set 4212 (scrc[4212]'h4212_ltc - 1#32) = scrd
                      have hld : scrd.length = scrc.length := by
                        rw [← hscrd_def, List.length_set]
                      have hkd : FidAnaInv scr0 mv.toNat scrd :=
                        fidAnaInv_eq_set hscrd_def.symm (Or.inr (Or.inr (Or.inl rfl))) hkc
                      have hm_d : ∀ (x : List (BitVec 32)) (mx : Mem 64),
                          x = scrd →
                          (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf x ⋆ R) mx →
                          (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scrd ⋆ R) mx := by
                        intro x mx rfl hmx; exact hmx
                      have hopen_gd : scrc[fkhOpen]?.getD 0#32 = scrc[4212]'h4212_ltc := by
                        unfold fkhOpen
                        rw [List.getElem?_eq_getElem h4212_ltc, Option.getD_some]
                      have hnv_c : scrc[fkhNv]?.getD 0#32 = nv := by
                        unfold fkhNv; rw [hkc.2.1 4192 (by omega)]; exact hnv_eq
                      have hfl_lt_of : slit.toNat / 2 < nv.toNat →
                          4224 + 6 * mv.toNat + slit.toNat / 2 < scrc.length :=
                        fun _ => by rw [hlc]; omega
                      have hlv_lt_of : slit.toNat / 2 < nv.toNat →
                          4224 + slit.toNat / 2 < scrc.length :=
                        fun _ => by rw [hlc]; omega
                      have hrsn_lt_of : slit.toNat / 2 < nv.toNat →
                          4224 + mv.toNat + slit.toNat / 2 < scrd.length :=
                        fun _ => by rw [hld, hlc]; omega
                      have hlen_scrc : 4224 + 47 * mv.toNat ≤ scrc.length := by
                        rwa [hlc]
                      sym =>
                        fsteps_nogrp
                        · ftactic =>
                            obtain ⟨hsub_mod, hmod1, _, hslit_c1, hslit_c2, hslit_c3,
                              hslit_shr⟩ :=
                              ana_slit_facts hmv_hi hi_pos hi_le hi1 hana_lt hslit_def.symm
                            have hpv_lt : slit.toNat / 2 < nv.toNat := by
                              have h1 : (scrc[(4224 + 5 * mv.toNat +
                                  (2 ^ 32 - 1 + i.toNat)) % 2 ^ 32]'(by
                                    rw [hmod1]; exact hana_lt) >>> 1#32).toNat < nv.toNat :=
                                by assumption
                              rwa [hslit_c1, hslit_shr] at h1
                            have hfl_nz :
                                (scrc[4224 + 6 * mv.toNat + slit.toNat / 2]?.getD 0#32 &&&
                                  2#32) ≠ 0#32 := by
                              have h1 : (scrc[4224 + 6 * mv.toNat +
                                  (scrc[4224 + 5 * mv.toNat +
                                    (4294967295 + i.toNat) % 4294967296]'(by
                                      rw [hsub_mod]; exact hana_lt)).toNat / 2]'(by
                                    rw [hslit_c2]; exact hfl_lt_of hpv_lt) &&& 2#32) ≠ 0#32 := by
                                assumption
                              rw [List.getElem?_eq_getElem (hfl_lt_of hpv_lt), Option.getD_some]
                              simpa only [hslit_c2] using h1
                            have hlv_eq : scrc[4224 + slit.toNat / 2]?.getD 0#32 = clvl := by
                              have h1 : scrc[4224 + (scrc[4224 + 5 * mv.toNat +
                                  (4294967295 + i.toNat) % 4294967296]'(by
                                    rw [hsub_mod]; exact hana_lt)).toNat / 2]'(by
                                  rw [hslit_c2]; exact hlv_lt_of hpv_lt) = clvl := by assumption
                              rw [List.getElem?_eq_getElem (hlv_lt_of hpv_lt), Option.getD_some]
                              simpa only [hslit_c2] using h1
                            have hopen0 : scrc[4212]'h4212_ltc - 1#32 = 0#32 := by
                              have h1 : (scrc.set 4212
                                  (scrc[4212]'h4212_ltc - 1#32))[4212]'(by
                                    rw [List.length_set]; exact h4212_ltc) = 0#32 := by
                                assumption
                              rwa [List.getElem_set_self] at h1
                            refine hJ (i - 1#32, _, scrd) _ ⟨hkd, fun hpre => ?_,
                              by rw [← hscrd_def]; subst_vars; fperm⟩
                            dsimp only; rw [hslit_c3, ← hscrd_def]
                            obtain ⟨hsem1, hlvl1⟩ := hsemc hpre
                            exact ana_break_step hmv_c hmv_lo' hlen_scrc hnv_c
                              hopen_gd hslit_gd hpv_lt hfl_nz hlv_eq
                              (hi_step ▸ hsem1) hlvl1 (Or.inl hopen0)
                        · ftactic =>
                            obtain ⟨hsub_mod, hmod1, _, hslit_c1, hslit_c2, hslit_c3,
                              hslit_shr⟩ :=
                              ana_slit_facts hmv_hi hi_pos hi_le hi1 hana_lt hslit_def.symm
                            have hpv_lt : slit.toNat / 2 < nv.toNat := by
                              have h1 : (scrc[(4224 + 5 * mv.toNat +
                                  (2 ^ 32 - 1 + i.toNat)) % 2 ^ 32]'(by
                                    rw [hmod1]; exact hana_lt) >>> 1#32).toNat < nv.toNat :=
                                by assumption
                              rwa [hslit_c1, hslit_shr] at h1
                            have hfl_nz :
                                (scrc[4224 + 6 * mv.toNat + slit.toNat / 2]?.getD 0#32 &&&
                                  2#32) ≠ 0#32 := by
                              have h1 : (scrc[4224 + 6 * mv.toNat +
                                  (scrc[4224 + 5 * mv.toNat +
                                    (4294967295 + i.toNat) % 4294967296]'(by
                                      rw [hsub_mod]; exact hana_lt)).toNat / 2]'(by
                                    rw [hslit_c2]; exact hfl_lt_of hpv_lt) &&& 2#32) ≠ 0#32 := by
                                assumption
                              rw [List.getElem?_eq_getElem (hfl_lt_of hpv_lt), Option.getD_some]
                              simpa only [hslit_c2] using h1
                            have hlv_eq : scrc[4224 + slit.toNat / 2]?.getD 0#32 = clvl := by
                              have h1 : scrc[4224 + (scrc[4224 + 5 * mv.toNat +
                                  (4294967295 + i.toNat) % 4294967296]'(by
                                    rw [hsub_mod]; exact hana_lt)).toNat / 2]'(by
                                  rw [hslit_c2]; exact hlv_lt_of hpv_lt) = clvl := by assumption
                              rw [List.getElem?_eq_getElem (hlv_lt_of hpv_lt), Option.getD_some]
                              simpa only [hslit_c2] using h1
                            have hrsn_inv :
                                scrd[4224 + mv.toNat + slit.toNat / 2]?.getD 0#32 =
                                  4294967295#32 := by
                              have h1 : (scrc.set 4212 (scrc[4212]'h4212_ltc - 1#32))[4224 +
                                  mv.toNat + (scrc[4224 + 5 * mv.toNat +
                                    (4294967295 + i.toNat) % 4294967296]'(by
                                      rw [hsub_mod]; exact hana_lt)).toNat / 2]'(by
                                    rw [hslit_c2, hscrd_def]; exact hrsn_lt_of hpv_lt) =
                                  4294967295#32 := by
                                assumption
                              rw [List.getElem?_eq_getElem (hrsn_lt_of hpv_lt), Option.getD_some]
                              simpa only [hslit_c2, hscrd_def] using h1
                            refine hJ (i - 1#32, _, scrd) _ ⟨hkd, fun hpre => ?_,
                              by rw [← hscrd_def]; subst_vars; fperm⟩
                            dsimp only; rw [hslit_c3, ← hscrd_def]
                            obtain ⟨hsem1, hlvl1⟩ := hsemc hpre
                            exact ana_break_step hmv_c hmv_lo' hlen_scrc hnv_c
                              hopen_gd hslit_gd hpv_lt hfl_nz hlv_eq
                              (hi_step ▸ hsem1) hlvl1 (Or.inr (hscrd_def ▸ hrsn_inv))
                        · ftactic =>
                            rename_i pk pk_h _ _ _ _; subst pk_h
                            obtain ⟨hsub_mod, hmod1, hmod2, hslit_c1, hslit_c2, hslit_c3,
                              hslit_shr⟩ :=
                              ana_slit_facts hmv_hi hi_pos hi_le hi1 hana_lt hslit_def.symm
                            have hpv_lt : slit.toNat / 2 < nv.toNat := by
                              have h1 : (scrc[(4224 + 5 * mv.toNat +
                                  (2 ^ 32 - 1 + i.toNat)) % 2 ^ 32]'(by
                                    rw [hmod1]; exact hana_lt) >>> 1#32).toNat < nv.toNat :=
                                by assumption
                              rwa [hslit_c1, hslit_shr] at h1
                            have hfl_nz :
                                (scrc[4224 + 6 * mv.toNat + slit.toNat / 2]?.getD 0#32 &&&
                                  2#32) ≠ 0#32 := by
                              have h1 : (scrc[4224 + 6 * mv.toNat +
                                  (scrc[4224 + 5 * mv.toNat +
                                    (4294967295 + i.toNat) % 4294967296]'(by
                                      rw [hsub_mod]; exact hana_lt)).toNat / 2]'(by
                                    rw [hslit_c2]; exact hfl_lt_of hpv_lt) &&& 2#32) ≠ 0#32 := by
                                assumption
                              rw [List.getElem?_eq_getElem (hfl_lt_of hpv_lt), Option.getD_some]
                              simpa only [hslit_c2] using h1
                            have hlv_eq : scrc[4224 + slit.toNat / 2]?.getD 0#32 = clvl := by
                              have h1 : scrc[4224 + (scrc[4224 + 5 * mv.toNat +
                                  (4294967295 + i.toNat) % 4294967296]'(by
                                    rw [hsub_mod]; exact hana_lt)).toNat / 2]'(by
                                  rw [hslit_c2]; exact hlv_lt_of hpv_lt) = clvl := by assumption
                              rw [List.getElem?_eq_getElem (hlv_lt_of hpv_lt), Option.getD_some]
                              simpa only [hslit_c2] using h1
                            have hrsn_ne : scrd[4224 + mv.toNat + slit.toNat / 2]'(
                                hrsn_lt_of hpv_lt) ≠ 4294967295#32 := by
                              have h1 : (scrc.set 4212 (scrc[4212]'h4212_ltc - 1#32))[4224 +
                                  mv.toNat + (scrc[4224 + 5 * mv.toNat +
                                    (4294967295 + i.toNat) % 4294967296]'(by
                                      rw [hsub_mod]; exact hana_lt)).toNat / 2]'(by
                                    rw [hslit_c2, hscrd_def]; exact hrsn_lt_of hpv_lt) ≠
                                  4294967295#32 := by
                                assumption
                              simpa only [hslit_c2, hscrd_def] using h1
                            refine fidAna_call_ana_cl hAnaCl hFr hok h4214 hmv_eq hmv_hi
                              (by rw [← hscrd_def]; subst_vars; fperm) hkd ?_
                            intro scre me hke hfr_e hpost_e hme
                            refine FC.Head.head_wp_jump rfl rfl
                              (hJ2 _ _ ⟨scre, hke, fun hpre => ?_, hme⟩)
                            obtain ⟨hsem1, hlvl1⟩ := hsemc hpre
                            have hpost_e' : DefK6AnaClPost scrd
                                (scrd[4224 + mv.toNat + slit.toNat / 2]'(hrsn_lt_of hpv_lt))
                                (slit >>> 1#32) scre := by
                              have h1 : (scrc.set 4212 (scrc[4212]'h4212_ltc - 1#32))[4224 +
                                  mv.toNat + (scrc[4224 + 5 * mv.toNat +
                                    (4294967295 + i.toNat) % 4294967296]'(by
                                      rw [hsub_mod]; exact hana_lt)).toNat / 2]'(by
                                    rw [hslit_c2, hscrd_def]; exact hrsn_lt_of hpv_lt) =
                                  scrd[4224 + mv.toNat + slit.toNat / 2]'(hrsn_lt_of hpv_lt) := by
                                simp only [hslit_c2, hscrd_def]
                              have h2 : scrc[(4224 + 5 * mv.toNat +
                                  (2 ^ 32 - 1 + i.toNat) % 2 ^ 32) % 2 ^ 32]'(by
                                    rw [hmod2]; exact hana_lt) = slit := hslit_c3 _
                              exact (congrArg
                                (fun b => DefK6AnaClPost scrd _ (b >>> 1#32) scre) h2).mp
                                ((congrArg (fun a => DefK6AnaClPost scrd a _ scre) h1).mp
                                  hpost_e)
                            have hrsn_gd :
                                scrd[4224 + mv.toNat + slit.toNat / 2]?.getD 0#32 =
                                scrd[4224 + mv.toNat + slit.toNat / 2]'(hrsn_lt_of hpv_lt) := by
                              rw [List.getElem?_eq_getElem (hrsn_lt_of hpv_lt), Option.getD_some]
                            subst hscrd_def
                            exact ana_call_step hmv_c hmv_lo'
                              (fidAnaInv_bufOk hok h4214 hmv_eq hmv_hi hkd)
                              hnv_c hopen_gd hslit_gd hpv_lt hfl_nz hlv_eq
                              hrsn_gd hrsn_ne (hi_step ▸ hsem1) hlvl1 hfr_e hpost_e'
                        · ftactic =>
                            obtain ⟨hsub_mod, hmod1, _, hslit_c1, hslit_c2, _, hslit_shr⟩ :=
                              ana_slit_facts hmv_hi hi_pos hi_le hi1 hana_lt hslit_def.symm
                            have hpv_lt : slit.toNat / 2 < nv.toNat := by
                              have h1 : (scrc[(4224 + 5 * mv.toNat +
                                  (2 ^ 32 - 1 + i.toNat)) % 2 ^ 32]'(by
                                    rw [hmod1]; exact hana_lt) >>> 1#32).toNat < nv.toNat :=
                                by assumption
                              rwa [hslit_c1, hslit_shr] at h1
                            have hlv_ne :
                                scrc[4224 + slit.toNat / 2]'(hlv_lt_of hpv_lt) ≠ clvl := by
                              have h1 : scrc[4224 + (scrc[4224 + 5 * mv.toNat +
                                  (4294967295 + i.toNat) % 4294967296]'(by
                                    rw [hsub_mod]; exact hana_lt)).toNat / 2]'(by
                                  rw [hslit_c2]; exact hlv_lt_of hpv_lt) ≠ clvl := by assumption
                              simpa only [hslit_c2] using h1
                            refine ⟨scrc, hkc, fun hpre => ?_, hmc⟩
                            obtain ⟨hsem1, hlvl1⟩ := hsemc hpre
                            refine ⟨ana_step_skip_sem hmv_c (hi_step ▸ hsem1)
                              (fun ⟨_, _, hlv⟩ => ?_), hlvl1⟩
                            rw [hslit_gd, hlvl1,
                              List.getElem?_eq_getElem (hlv_lt_of hpv_lt),
                              Option.getD_some] at hlv
                            exact hlv_ne (BitVec.eq_of_toNat_eq hlv)
                        · ftactic =>
                            obtain ⟨hsub_mod, hmod1, _, hslit_c1, hslit_c2, _, hslit_shr⟩ :=
                              ana_slit_facts hmv_hi hi_pos hi_le hi1 hana_lt hslit_def.symm
                            have hpv_lt : slit.toNat / 2 < nv.toNat := by
                              have h1 : (scrc[(4224 + 5 * mv.toNat +
                                  (2 ^ 32 - 1 + i.toNat)) % 2 ^ 32]'(by
                                    rw [hmod1]; exact hana_lt) >>> 1#32).toNat < nv.toNat :=
                                by assumption
                              rwa [hslit_c1, hslit_shr] at h1
                            have hfl0 : (scrc[4224 + 6 * mv.toNat + slit.toNat / 2]'(
                                hfl_lt_of hpv_lt) &&& 2#32) = 0#32 := by
                              have h1 : (scrc[4224 + 6 * mv.toNat +
                                  (scrc[4224 + 5 * mv.toNat +
                                    (4294967295 + i.toNat) % 4294967296]'(by
                                      rw [hsub_mod]; exact hana_lt)).toNat / 2]'(by
                                    rw [hslit_c2]; exact hfl_lt_of hpv_lt) &&& 2#32) = 0#32 := by
                                assumption
                              simpa only [hslit_c2] using h1
                            refine ⟨scrc, hkc, fun hpre => ?_, hmc⟩
                            obtain ⟨hsem1, hlvl1⟩ := hsemc hpre
                            refine ⟨ana_step_skip_sem hmv_c (hi_step ▸ hsem1)
                              (fun ⟨_, hmk, _⟩ => ?_), hlvl1⟩
                            rw [hslit_gd, List.getElem?_eq_getElem (hfl_lt_of hpv_lt),
                              Option.getD_some] at hmk
                            exact hmk hfl0
                        · ftactic =>
                            obtain ⟨_, hmod1, _, hslit_c1, _, _, hslit_shr⟩ :=
                              ana_slit_facts hmv_hi hi_pos hi_le hi1 hana_lt hslit_def.symm
                            have hpv_ge : nv.toNat ≤ slit.toNat / 2 := by
                              have h1 : ¬ (scrc[(4224 + 5 * mv.toNat +
                                  (2 ^ 32 - 1 + i.toNat)) % 2 ^ 32]'(by
                                    rw [hmod1]; exact hana_lt) >>> 1#32).toNat < nv.toNat :=
                                by assumption
                              rw [hslit_c1, hslit_shr] at h1; omega
                            refine ⟨scrc, hkc, fun hpre => ?_, hmc⟩
                            obtain ⟨hsem1, hlvl1⟩ := hsemc hpre
                            refine ⟨ana_step_skip_sem hmv_c (hi_step ▸ hsem1)
                              (fun ⟨hlt, _, _⟩ => ?_), hlvl1⟩
                            rw [hslit_gd, hnv_c] at hlt; omega
            · ftactic => exact hJ (i, 4294967295#32, scrc) mc ⟨hkc, hno_uip, hmc⟩
      · intro J0 hJ0
        exact scr_jnz_ugt
          (fun hgt => FC.Head.head_wp_jump rfl rfl (hJ0 mv ma ⟨Nat.le_refl _, fun hpre => by
            exfalso; have hte_le := hpre.1.2.2.2.2.1.1; have hnv_0 := hpre.1.2.1.1
            unfold fkhMaxV at hnv_0; rw [hmv_eq] at hnv_0
            change mv.toNat < trail_end.toNat at hgt; rw [hte_a] at hgt; omega, rfl⟩))
          (fun hle => FC.Head.head_wp_jump rfl rfl (hJ0 trail_end ma ⟨hle, fun _ => by
            change trail_end.toNat = _; rw [hte_a], rfl⟩))

/-- FrameCalc WP soundness proof of `kissat_def_kitten_analyze` against `defKittenAnalyzeSpec`. -/
public theorem kissat_def_kitten_analyze_wp (Γ : Env)
    (hTicks : Γ.Has "kissat_def_kitten_add_ticks" defKittenAddTicksSpec)
    (hAnaCl : Γ.Has "kissat_def_kitten_analyze_clause" defKittenAnalyzeClauseSpec)
    (hBt : Γ.Has "kissat_def_kitten_backtrack" defKittenBacktrackSpec)
    (hMtf : Γ.Has "kissat_def_kitten_mtf" defKittenMtfSpec)
    (hWatch : Γ.Has "kissat_def_kitten_watch" defKittenWatchSpec)
    (hAssign : Γ.Has "kissat_def_kitten_assign" defKittenAssignSpec) :
    ∀ a m Q X, defKittenAnalyzeSpec a m Q X →
      Func.wp Γ kissat_def_kitten_analyze_body a m Q X :=
  fun a m Q X hs =>
    kissat_def_kitten_analyze_wp_framed Γ (fun _ _ _ _ => True)
      (fun a m Q X ⟨h, scr, R, hok, _, hm, hQ⟩ => hTicks a m Q X ⟨h, scr, R, hok, hm, hQ⟩)
      (fun a m Q X ⟨h, scr, R, hok, _, hm, hQ⟩ => hAnaCl a m Q X ⟨h, scr, R, hok, hm, hQ⟩)
      (fun a m Q X ⟨h, scr, R, hok, _, hm, hQ⟩ => hBt a m Q X ⟨h, scr, R, hok, hm, hQ⟩)
      (fun a m Q X ⟨h, scr, R, hok, _, hm, hQ⟩ => hMtf a m Q X ⟨h, scr, R, hok, hm, hQ⟩)
      (fun a m Q X ⟨h, scr, R, hok, _, hm, hQ⟩ => hWatch a m Q X ⟨h, scr, R, hok, hm, hQ⟩)
      (fun a m Q X ⟨h, scr, R, hok, _, hm, hQ⟩ =>
        hAssign a m Q X ⟨h, scr, R, hok, hm, fun scr' m' h1 h2 _ h3 hm' => hQ scr' m' h1 h2 h3 hm'⟩)
      a m Q X (defKittenAnalyzeSpec_le_with a m Q X hs)

end LeanQbe.T.Examples.Kissat.Proofs.Definition
