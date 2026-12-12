/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Definition.kissat_def_kitten_analyze_clause
public import LeanQbe.T.Examples.Kissat.Src.Definition
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Definition.Fa1Basic
import LeanQbe.T.Examples.Kissat.Proofs.Definition.KittenScrOff
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.HeadRules
import LeanQbe.T.Logic.FrameCalcExt.SubExpr
import LeanQbe.T.Logic.ControlComb

/-!
# FrameCalc WP Proof of `kissat_def_kitten_analyze_clause`
(`Proofs.Definition.kissat_def_kitten_analyze_clause`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Kissat.Proofs.Definition

open LeanQbe.T
open LeanQbe.T.FC LeanQbe.T.FC.Ext
open FC.Head
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Definition
open LeanQbe.T.Examples.Kissat.Src.Definition

/-! ## 1. Pure Helpers: Pigeonhole, Filter Flip, and `AnaClKeep` -/

private theorem or2_and2 (x : BitVec 32) : ((x ||| 2#32) &&& 2#32) = 2#32 := by
  apply BitVec.eq_of_getElem_eq
  intro i hi
  simp only [BitVec.getElem_and, BitVec.getElem_or]
  cases (2#32 : BitVec 32)[i] <;> simp

private theorem nodup_range_lt_of_not_mem {n nv v : Nat} {f : Nat → Nat}
    (hlt : ∀ i < n, f i < nv)
    (hinj : ∀ i j, i < j → j < n → f i ≠ f j)
    (hv : v < nv) (hnot : ∀ i < n, f i ≠ v) : n < nv := by
  have hnd : (v :: (List.range n).map f).Nodup := by
    rw [List.nodup_cons]
    refine ⟨?_, fa1_nodup_range_map hinj⟩
    intro hmem
    rcases List.mem_map.mp hmem with ⟨i, hi, hfi⟩
    exact hnot i (List.mem_range.mp hi) hfi
  have hlt_all : ∀ x ∈ v :: (List.range n).map f, x < nv := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hv
    · rcases List.mem_map.mp hx with ⟨i, hi, rfl⟩
      exact hlt i (List.mem_range.mp hi)
  have hle := fa1_nodup_lt_length_le hnd hlt_all
  simp only [List.length_cons, List.length_map, List.length_range] at hle
  omega

private theorem filter_range_eq_of_eq {n : Nat} {p q : Nat → Bool}
    (h : ∀ i < n, p i = q i) :
    ((List.range n).filter p).length = ((List.range n).filter q).length := by
  congr 1
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [List.range_succ, List.filter_append, List.filter_append,
      ih (fun i hi => h i (by omega))]
    simp only [List.filter, h k (by omega)]

private theorem filter_range_flip_one {n j : Nat} {p q : Nat → Bool}
    (hj : j < n) (hp : p j = false) (hq : q j = true)
    (hoth : ∀ i < n, i ≠ j → p i = q i) :
    ((List.range n).filter q).length = ((List.range n).filter p).length + 1 := by
  induction n with
  | zero => omega
  | succ k ih =>
    rw [List.range_succ, List.filter_append, List.filter_append,
      List.length_append, List.length_append]
    by_cases hjk : j = k
    · subst hjk
      have heq := filter_range_eq_of_eq (n := j) (fun i hi => (hoth i (by omega) (by omega)).symm)
      simp [hp, hq, heq]
    · have hj' : j < k := by omega
      have hrec := ih hj' (fun i hi hne => hoth i (by omega) hne)
      have hk := hoth k (by omega) (Ne.symm hjk)
      simp only [List.filter, hk]; omega

private structure AnaClKeep (scr0 : List (BitVec 32)) (mv : Nat)
    (scr : List (BitVec 32)) : Prop where
  len : scr.length = scr0.length
  pres : ∀ idx < scr0.length,
    idx ≠ fkhNana → idx ≠ fkhNkl → idx ≠ fkhNres → idx ≠ fkhOpen →
    (idx < 4224 + 6 * mv ∨ 4224 + 9 * mv ≤ idx) →
    (idx < 4224 + 43 * mv ∨ 4224 + 45 * mv ≤ idx) →
    scr[idx]? = scr0[idx]?

private theorem anaClKeep_refl (scr0 : List (BitVec 32)) (mv : Nat) :
    AnaClKeep scr0 mv scr0 := ⟨rfl, fun _ _ _ _ _ _ _ _ => rfl⟩

private theorem anaClKeep_set {scr0 scra : List (BitVec 32)} {mv idx : Nat} {v : BitVec 32}
    (hk : AnaClKeep scr0 mv scra)
    (hidx : idx = fkhNana ∨ idx = fkhNkl ∨ idx = fkhNres ∨ idx = fkhOpen ∨
      (4224 + 6 * mv ≤ idx ∧ idx < 4224 + 9 * mv) ∨
      (4224 + 43 * mv ≤ idx ∧ idx < 4224 + 45 * mv)) :
    AnaClKeep scr0 mv (scra.set idx v) :=
  ⟨by rw [List.length_set, hk.len], fun i hi h08 h09 h10 h12 ha hb => by
    rw [List.getElem?_set_ne
      (by rcases hidx with rfl | rfl | rfl | rfl | ⟨_, _⟩ | ⟨_, _⟩ <;> omega)]
    exact hk.pres i hi h08 h09 h10 h12 ha hb⟩

private theorem anaClKeep_base_congr {scr0 scr : List (BitVec 32)} {mv : BitVec 32}
    (hok : FidK6BufOk scr0) (hmv_eq : scr0[fkhMaxV]?.getD 0#32 = mv)
    (hk : AnaClKeep scr0 mv.toNat scr)
    (hcl : DefK6ClausesOk scr0) (hu : DefK6UnitsOk scr0)
    (hw : DefK6WatchesOk scr0) (htr : DefK6TrailOk scr0) :
    DefK6ClausesOk scr ∧ DefK6UnitsOk scr ∧ DefK6WatchesOk scr ∧ DefK6TrailOk scr := by
  have hmv_lo := fidK6BufOk_mv_lo hok; have hfit := fidK6BufOk_fit hok
  have hnc_le := hok.2.2.2.2.1; have hal_le := hok.2.2.2.2.2.1
  rw [hmv_eq] at hmv_lo hfit hnc_le
  have hnv_le := hcl.1; rw [hmv_eq] at hnv_le
  have hte_le := htr.1
  have hpr : ∀ i < scr0.length, i ≠ fkhNana → i ≠ fkhNkl → i ≠ fkhNres → i ≠ fkhOpen →
      (i < 4224 + 6 * mv.toNat ∨ 4224 + 9 * mv.toNat ≤ i) →
      (i < 4224 + 43 * mv.toNat ∨ 4224 + 45 * mv.toNat ≤ i) →
      scr[i]? = scr0[i]? := hk.pres
  have hlo : ∀ i < 4224, i ≠ fkhNana → i ≠ fkhNkl → i ≠ fkhNres → i ≠ fkhOpen →
      scr[i]? = scr0[i]? := fun i hi h1 h2 h3 h4 =>
    hpr i (by omega) h1 h2 h3 h4 (Or.inl (by omega)) (Or.inl (by omega))
  have hmv' := hlo fkhMaxV (by decide) (by decide) (by decide) (by decide) (by decide)
  have hnv' := hlo fkhNv (by decide) (by decide) (by decide) (by decide) (by decide)
  have hnc' := hlo fkhNc (by decide) (by decide) (by decide) (by decide) (by decide)
  have honc' := hlo fkhOrigNc (by decide) (by decide) (by decide) (by decide) (by decide)
  have hal' := hlo fkhAlen (by decide) (by decide) (by decide) (by decide) (by decide)
  have hcl_eq : ∀ c < (scr0[fkhNc]?.getD 0#32).toNat,
      scr[4224 + 29 * (scr0[fkhMaxV]?.getD 0#32).toNat + c]? =
        scr0[4224 + 29 * (scr0[fkhMaxV]?.getD 0#32).toNat + c]? ∧
      scr[4224 + 33 * (scr0[fkhMaxV]?.getD 0#32).toNat + c]? =
        scr0[4224 + 33 * (scr0[fkhMaxV]?.getD 0#32).toNat + c]? ∧
      scr[4224 + 37 * (scr0[fkhMaxV]?.getD 0#32).toNat + c]? =
        scr0[4224 + 37 * (scr0[fkhMaxV]?.getD 0#32).toNat + c]? := fun c hc => by
    rw [hmv_eq]
    refine ⟨hpr _ (by omega) (by unfold fkhNana; omega) (by unfold fkhNkl; omega)
        (by unfold fkhNres; omega) (by unfold fkhOpen; omega)
        (Or.inr (by omega)) (Or.inl (by omega)),
      hpr _ (by omega) (by unfold fkhNana; omega) (by unfold fkhNkl; omega)
        (by unfold fkhNres; omega) (by unfold fkhOpen; omega)
        (Or.inr (by omega)) (Or.inl (by omega)),
      hpr _ (by omega) (by unfold fkhNana; omega) (by unfold fkhNkl; omega)
        (by unfold fkhNres; omega) (by unfold fkhOpen; omega)
        (Or.inr (by omega)) (Or.inl (by omega))⟩
  have har_eq : ∀ k < (scr0[fkhAlen]?.getD 0#32).toNat,
      scr[4224 + 47 * (scr0[fkhMaxV]?.getD 0#32).toNat + k]? =
        scr0[4224 + 47 * (scr0[fkhMaxV]?.getD 0#32).toNat + k]? := fun k hk' => by
    rw [hmv_eq]
    exact hpr _ (by omega) (by unfold fkhNana; omega) (by unfold fkhNkl; omega)
      (by unfold fkhNres; omega) (by unfold fkhOpen; omega)
      (Or.inr (by omega)) (Or.inr (by omega))
  have hsz_eq : ∀ c < (scr0[fkhNc]?.getD 0#32).toNat, dk6Sz scr c = dk6Sz scr0 c := fun c hc => by
    dsimp only [dk6Sz, dk6Meta]; rw [hmv', (hcl_eq c hc).2.1]
  have hlit_eq : ∀ c < (scr0[fkhNc]?.getD 0#32).toNat, ∀ k < dk6Sz scr0 c,
      dk6Lit scr c k = dk6Lit scr0 c k := fun c hc k hk' => by
    have hlt := (hcl.2.2.1 c hc).1
    have hka : dk6Off scr0 c + k < (scr0[fkhAlen]?.getD 0#32).toNat := by
      unfold dk6End at hlt; split at hlt <;> omega
    dsimp only [dk6Lit, dk6Off]; rw [hmv', (hcl_eq c hc).1]
    have heq : 4224 + 47 * (scr0[fkhMaxV]?.getD 0#32).toNat +
        (scr0[4224 + 29 * (scr0[fkhMaxV]?.getD 0#32).toNat + c]?.getD 0#32).toNat + k =
        4224 + 47 * (scr0[fkhMaxV]?.getD 0#32).toNat + (dk6Off scr0 c + k) := by
      dsimp only [dk6Off]; omega
    rw [heq, har_eq _ hka]
  refine ⟨dk6_clauses_congr hmv' hnv' hnc' honc' hal' hcl_eq har_eq hcl,
    dk6_units_congr hmv' (by rw [hnc']; exact Nat.le_refl _)
      (hlo fkhNunits (by decide) (by decide) (by decide) (by decide) (by decide))
      (fun ui hui => by
        have := hu.1; rw [hmv_eq] at this ⊢
        exact hpr _ (by omega) (by unfold fkhNana; omega) (by unfold fkhNkl; omega)
          (by unfold fkhNres; omega) (by unfold fkhOpen; omega)
          (Or.inr (by omega)) (Or.inl (by omega)))
      (fun c hc => by rw [(hcl_eq c hc).2.1]) hu,
    let ⟨chs, hch⟩ := hw
    ⟨chs, dk6_watches_congr hmv' hnv' (by rw [hnc']; exact Nat.le_refl _)
      (fun l hl => by
        rw [hmv_eq]
        exact ⟨hpr _ (by omega) (by unfold fkhNana; omega) (by unfold fkhNkl; omega)
            (by unfold fkhNres; omega) (by unfold fkhOpen; omega)
            (Or.inr (by omega)) (Or.inl (by omega)),
          hpr _ (by omega) (by unfold fkhNana; omega) (by unfold fkhNkl; omega)
            (by unfold fkhNres; omega) (by unfold fkhOpen; omega)
            (Or.inr (by omega)) (Or.inr (by omega))⟩)
      (fun w hw' => by
        rw [hmv_eq]
        exact ⟨hpr _ (by omega) (by unfold fkhNana; omega) (by unfold fkhNkl; omega)
            (by unfold fkhNres; omega) (by unfold fkhOpen; omega)
            (Or.inr (by omega)) (Or.inl (by omega)),
          hpr _ (by omega) (by unfold fkhNana; omega) (by unfold fkhNkl; omega)
            (by unfold fkhNres; omega) (by unfold fkhOpen; omega)
            (Or.inr (by omega)) (Or.inl (by omega))⟩)
      (fun c hc => ⟨hsz_eq c hc, fun h2 =>
        ⟨hlit_eq c hc 0 (by omega), hlit_eq c hc 1 (by omega)⟩⟩) hch⟩,
    dk6_trail_congr hmv' hnv' (by rw [hnc']; exact Nat.le_refl _)
      (hlo fkhLvl (by decide) (by decide) (by decide) (by decide) (by decide))
      (hlo fkhTrlEnd (by decide) (by decide) (by decide) (by decide) (by decide))
      (hlo fkhIncons (by decide) (by decide) (by decide) (by decide) (by decide))
      (fun v hv => by
        rw [hmv_eq]
        exact ⟨hpr _ (by omega) (by unfold fkhNana; omega) (by unfold fkhNkl; omega)
            (by unfold fkhNres; omega) (by unfold fkhOpen; omega)
            (Or.inl (by omega)) (Or.inl (by omega)),
          hpr _ (by omega) (by unfold fkhNana; omega) (by unfold fkhNkl; omega)
            (by unfold fkhNres; omega) (by unfold fkhOpen; omega)
            (Or.inl (by omega)) (Or.inl (by omega))⟩)
      (fun i hi => by
        rw [hmv_eq]
        exact hpr _ (by omega) (by unfold fkhNana; omega) (by unfold fkhNkl; omega)
          (by unfold fkhNres; omega) (by unfold fkhOpen; omega)
          (Or.inl (by omega)) (Or.inl (by omega)))
      (fun l hl => by
        rw [hmv_eq]
        exact hpr _ (by omega) (by unfold fkhNana; omega) (by unfold fkhNkl; omega)
          (by unfold fkhNres; omega) (by unfold fkhOpen; omega)
          (Or.inr (by omega)) (Or.inl (by omega)))
      (fun c hc => ⟨hsz_eq c hc, fun j hj => ⟨j, hj, hlit_eq c hc j hj⟩,
        fun l ⟨m, hm, hlm⟩ =>
          ⟨m, by rw [hsz_eq c hc]; exact hm, by rw [hlit_eq c hc m hm]; exact hlm⟩⟩) htr⟩

/-! ## 2. Loop Invariant & Pure Transition Lemmas -/

private structure AnaClLoopInv (scr0 : List (BitVec 32)) (mv cid skip_v : BitVec 32)
    (i : Nat) (scrl : List (BitVec 32)) : Prop where
  keep : AnaClKeep scr0 mv.toNat scrl
  sem : ∀ idx : Nat,
    DefK6AnaInv scr0 idx → cid.toNat < (scr0[fkhNc]?.getD 0#32).toNat →
    (∀ k < dk6Sz scr0 cid.toNat, dk6Lit scr0 cid.toNat k / 2 ≠ skip_v.toNat →
      ∃ j < idx, (scr0[4224 + 5 * mv.toNat + j]?.getD 0#32).toNat =
        dk6Lit scr0 cid.toNat k ^^^ 1) →
    DefK6AnaInv scrl idx ∧
    ((scrl[fkhNres]?.getD 0#32).toNat ≤ 2 * mv.toNat →
      (scr0[fkhNres]?.getD 0#32).toNat < (scrl[fkhNres]?.getD 0#32).toNat ∧
      (∀ r < (scr0[fkhNres]?.getD 0#32).toNat,
        scrl[4224 + 43 * mv.toNat + r]? = scr0[4224 + 43 * mv.toNat + r]?) ∧
      (scrl[4224 + 43 * mv.toNat + (scr0[fkhNres]?.getD 0#32).toNat]?.getD 0#32).toNat =
        cid.toNat) ∧
    ((scrl[fkhNkl]?.getD 0#32).toNat ≤ mv.toNat →
      (scr0[fkhNkl]?.getD 0#32).toNat ≤ (scrl[fkhNkl]?.getD 0#32).toNat ∧
      ∀ k, 1 ≤ k → k < (scr0[fkhNkl]?.getD 0#32).toNat →
        scrl[4224 + 8 * mv.toNat + k]? = scr0[4224 + 8 * mv.toNat + k]?) ∧
    (∀ v < (scr0[fkhNv]?.getD 0#32).toNat,
      (scr0[4224 + 6 * mv.toNat + v]?.getD 0#32 &&& 2#32) ≠ 0#32 →
      (scrl[4224 + 6 * mv.toNat + v]?.getD 0#32 &&& 2#32) ≠ 0#32) ∧
    (∀ k < i, dk6Lit scr0 cid.toNat k / 2 ≠ skip_v.toNat →
      (scrl[4224 + 6 * mv.toNat + dk6Lit scr0 cid.toNat k / 2]?.getD 0#32 &&& 2#32) ≠ 0#32)

private theorem anaCl_init_push {scr0 : List (BitVec 32)} {mv cid skip_v nres0 : BitVec 32}
    (hok : FidK6BufOk scr0) (hmv_eq : scr0[fkhMaxV]?.getD 0#32 = mv)
    (hnres_eq : scr0[fkhNres]?.getD 0#32 = nres0) (hnres_lt : nres0.toNat < 2 * mv.toNat) :
    AnaClLoopInv scr0 mv cid skip_v 0
      ((scr0.set (4224 + 43 * mv.toNat + nres0.toNat) cid).set fkhNres (nres0 + 1#32)) := by
  have hmv_lo := fidK6BufOk_mv_lo hok; have hmv_hi := fidK6BufOk_mv_hi hok
  have hfit := fidK6BufOk_fit hok; rw [hmv_eq] at hmv_lo hmv_hi hfit
  let scr1 := (scr0.set (4224 + 43 * mv.toNat + nres0.toNat) cid).set fkhNres (nres0 + 1#32)
  have hk1 : AnaClKeep scr0 mv.toNat scr1 :=
    anaClKeep_set (anaClKeep_set (anaClKeep_refl scr0 mv.toNat)
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))))))
      (Or.inr (Or.inr (Or.inl rfl)))
  refine ⟨hk1, fun idx hana hcid _ => ?_⟩
  have ⟨hcl1, hu1, hw1, htr1⟩ := anaClKeep_base_congr hok hmv_eq hk1
    hana.1 hana.2.1 hana.2.2.1 hana.2.2.2.1
  have hne : ∀ i, i ≠ fkhNres → i ≠ 4224 + 43 * mv.toNat + nres0.toNat →
      scr1[i]? = scr0[i]? := fun i h1 h2 => by
    dsimp only [scr1]; rw [List.getElem?_set_ne h1.symm, List.getElem?_set_ne h2.symm]
  have hn1 : (nres0 + 1#32).toNat = nres0.toNat + 1 := scr_bv32_add1 (by omega)
  have hnres1 : scr1[fkhNres]?.getD 0#32 = nres0 + 1#32 := by
    dsimp only [scr1]; rw [List.getElem?_set_self (by rw [List.length_set]; unfold fkhNres; omega),
      Option.getD_some]
  have hres_lt : ∀ r < nres0.toNat,
      scr1[4224 + 43 * mv.toNat + r]? = scr0[4224 + 43 * mv.toNat + r]? := fun r hr =>
    hne _ (by unfold fkhNres; omega) (by omega)
  have hres_eq : scr1[4224 + 43 * mv.toNat + nres0.toNat]?.getD 0#32 = cid := by
    dsimp only [scr1]
    rw [List.getElem?_set_ne (by unfold fkhNres; omega),
      List.getElem?_set_self (by omega), Option.getD_some]
  have hmv1 : scr1[fkhMaxV]? = scr0[fkhMaxV]? := hne fkhMaxV (by decide) (by unfold fkhMaxV; omega)
  have hnv1 : scr1[fkhNv]? = scr0[fkhNv]? := hne fkhNv (by decide) (by unfold fkhNv; omega)
  have hnc1 : scr1[fkhNc]? = scr0[fkhNc]? := hne fkhNc (by decide) (by unfold fkhNc; omega)
  have hlvl1 : scr1[fkhLvl]? = scr0[fkhLvl]? := hne fkhLvl (by decide) (by unfold fkhLvl; omega)
  have hte1 : scr1[fkhTrlEnd]? = scr0[fkhTrlEnd]? :=
    hne fkhTrlEnd (by decide) (by unfold fkhTrlEnd; omega)
  have hnana1 : scr1[fkhNana]? = scr0[fkhNana]? :=
    hne fkhNana (by decide) (by unfold fkhNana; omega)
  have hnkl1 : scr1[fkhNkl]? = scr0[fkhNkl]? := hne fkhNkl (by decide) (by unfold fkhNkl; omega)
  have hopen1 : scr1[fkhOpen]? = scr0[fkhOpen]? :=
    hne fkhOpen (by decide) (by unfold fkhOpen; omega)
  have hlo43 : ∀ i < 4224 + 43 * mv.toNat, i ≠ fkhNres → scr1[i]? = scr0[i]? :=
    fun i hi h1 => hne i h1 (by omega)
  have hfl1 : ∀ v < (scr0[fkhNv]?.getD 0#32).toNat,
      scr1[4224 + 6 * mv.toNat + v]? = scr0[4224 + 6 * mv.toNat + v]? := fun v hv => by
    have := hcl1.1; rw [hnv1, hmv1, hmv_eq] at this
    exact hlo43 _ (by omega) (by unfold fkhNres; omega)
  have hana_arr : ∀ ai < (scr0[fkhNana]?.getD 0#32).toNat,
      scr1[4224 + 7 * mv.toNat + ai]? = scr0[4224 + 7 * mv.toNat + ai]? := fun ai hai => by
    have := hana.2.2.2.2.2.2.1; have := hcl1.1; rw [hnv1, hmv1, hmv_eq] at this
    exact hlo43 _ (by omega) (by unfold fkhNres; omega)
  refine ⟨?_, ?_, ?_, ?_, fun _ hk0 => by omega⟩
  · refine ⟨hcl1, hu1, hw1, htr1, by rw [hlvl1]; exact hana.2.2.2.2.1,
      by rw [hte1]; exact hana.2.2.2.2.2.1,
      by rw [hnana1, hnv1]; exact hana.2.2.2.2.2.2.1,
      by rw [hnkl1]; exact hana.2.2.2.2.2.2.2.1, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro ai hai; rw [hnana1] at hai; rw [hmv1, hmv_eq, hnv1, hana_arr ai hai]
      simpa only [hmv_eq] using hana.2.2.2.2.2.2.2.2.1 ai hai
    · intro i j hij hj; rw [hnana1] at hj; rw [hmv1, hmv_eq, hana_arr i (by omega), hana_arr j hj]
      simpa only [hmv_eq] using hana.2.2.2.2.2.2.2.2.2.1 i j hij hj
    · intro v hv; rw [hnv1] at hv; rw [hmv1, hmv_eq, hnana1, hfl1 v hv]
      have h0 := hana.2.2.2.2.2.2.2.2.2.2.1 v hv; rw [hmv_eq] at h0
      refine h0.trans ⟨fun ⟨ai, hai, heq⟩ => ⟨ai, hai, by rw [hana_arr ai hai]; exact heq⟩,
        fun ⟨ai, hai, heq⟩ => ⟨ai, hai, by rw [← hana_arr ai hai]; exact heq⟩⟩
    · intro _ r hr; rw [hnres1, hn1] at hr; rw [hmv1, hmv_eq, hnc1]
      by_cases hrl : r < nres0.toNat
      · rw [hres_lt r hrl]
        have h0 := hana.2.2.2.2.2.2.2.2.2.2.2.1 (by rw [hmv_eq, hnres_eq]; omega) r
          (by rw [hnres_eq]; exact hrl)
        rwa [hmv_eq] at h0
      · have hreq : r = nres0.toNat := by omega
        subst hreq; rw [hres_eq]; exact hcid
    · intro hnkl_le; rw [hnkl1, hmv1] at hnkl_le
      have h0 := hana.2.2.2.2.2.2.2.2.2.2.2.2.1 hnkl_le
      rw [hmv_eq] at h0 hnkl_le
      refine ⟨fun k hk1 hk2 => ?_, fun v hv hfl hlvl l hlv hval => ?_⟩
      · rw [hnkl1] at hk2; rw [hmv1, hmv_eq, hnv1, hlvl1, hte1]
        have hkl_k : scr1[4224 + 8 * mv.toNat + k]? = scr0[4224 + 8 * mv.toNat + k]? :=
          hlo43 _ (by omega) (by unfold fkhNres; omega)
        rw [hkl_k]
        obtain ⟨hl1, hl2, j, hj, hjeq⟩ := h0.1 k hk1 hk2
        have hv_le := hana.1.1; rw [hmv_eq] at hv_le
        refine ⟨hl1, ?_, j, hj, ?_⟩
        · rwa [hlo43 _ (by omega) (by unfold fkhNres; omega)]
        · have := hana.2.2.2.1.1
          rwa [hlo43 _ (by omega) (by unfold fkhNres; omega)]
      · rw [hnv1] at hv
        rw [hmv1, hmv_eq, hfl1 v hv] at hfl
        have hv_le := hana.1.1; rw [hmv_eq] at hv_le
        rw [hlvl1, hlo43 _ (by omega) (by unfold fkhNres; omega)] at hlvl
        rw [hmv1, hmv_eq, hlo43 _ (by omega) (by unfold fkhNres; omega)] at hval
        obtain ⟨k, hk1, hk2, hkeq⟩ := h0.2 v hv hfl hlvl l hlv hval
        refine ⟨k, hk1, by rw [hnkl1]; exact hk2, ?_⟩
        rw [hmv1, hmv_eq, hlo43 _ (by omega) (by unfold fkhNres; omega)]; exact hkeq
    · rw [hopen1]
      refine hana.2.2.2.2.2.2.2.2.2.2.2.2.2.trans (filter_range_eq_of_eq fun j hj => ?_)
      have hte_le := hana.2.2.2.1.1; have hv_le := hana.1.1; rw [hmv_eq] at hv_le
      have hj_te : j < (scr0[fkhTrlEnd]?.getD 0#32).toNat := Nat.lt_of_lt_of_le hj hana.2.2.2.2.2.1
      have hlj_lt := (hana.2.2.2.1.2.2.2.2.2.1 j hj_te).1
      rw [hmv_eq] at hlj_lt
      dsimp only
      rw [hmv1, hmv_eq, hlvl1,
        hlo43 (4224 + 5 * mv.toNat + j) (by omega) (by unfold fkhNres; omega),
        hlo43 _ (by omega) (by unfold fkhNres; omega),
        hlo43 _ (by omega) (by unfold fkhNres; omega)]
  · intro _; rw [hnres1, hn1, hnres_eq, hres_eq]
    exact ⟨by omega, hres_lt, rfl⟩
  · intro _; rw [hnkl1]; exact ⟨Nat.le_refl _, fun k hk1 hk2 => by
      rw [hnkl1] at *; exact hlo43 _ (by omega) (by unfold fkhNres; omega)⟩
  · intro v hv hfl; rwa [hfl1 v hv]

private theorem anaCl_init_overflow {scr0 : List (BitVec 32)} {mv cid skip_v : BitVec 32}
    (hok : FidK6BufOk scr0) (hmv_eq : scr0[fkhMaxV]?.getD 0#32 = mv) :
    AnaClLoopInv scr0 mv cid skip_v 0 (scr0.set fkhNres ((mv <<< (1 : Nat)) + 1#32)) := by
  have hmv_lo := fidK6BufOk_mv_lo hok; have hmv_hi := fidK6BufOk_mv_hi hok
  have hfit := fidK6BufOk_fit hok; rw [hmv_eq] at hmv_lo hmv_hi hfit
  let scr1 := scr0.set fkhNres ((mv <<< (1 : Nat)) + 1#32)
  have hk1 : AnaClKeep scr0 mv.toNat scr1 :=
    anaClKeep_set (anaClKeep_refl scr0 mv.toNat) (Or.inr (Or.inr (Or.inl rfl)))
  have hne : ∀ i, i ≠ fkhNres → scr1[i]? = scr0[i]? := fun i h => List.getElem?_set_ne h.symm
  have hnres_gt : ((scr1[fkhNres]?.getD 0#32).toNat) = 2 * mv.toNat + 1 := by
    dsimp only [scr1]
    rw [List.getElem?_set_self (by unfold fkhNres; omega), Option.getD_some,
      scr_bv32_add1 (by rw [scr_bv32_shl1_nat (by omega)]; omega), scr_bv32_shl1_nat (by omega)]
  refine ⟨hk1, fun idx hana _ _ => ?_⟩
  have ⟨hcl1, hu1, hw1, htr1⟩ := anaClKeep_base_congr hok hmv_eq hk1
    hana.1 hana.2.1 hana.2.2.1 hana.2.2.2.1
  have hmv1 := hne fkhMaxV (by decide); have hnv1 := hne fkhNv (by decide)
  have hlvl1 := hne fkhLvl (by decide); have hte1 := hne fkhTrlEnd (by decide)
  have hnana1 := hne fkhNana (by decide); have hnkl1 := hne fkhNkl (by decide)
  have hopen1 := hne fkhOpen (by decide)
  refine ⟨?_, fun hle => by rw [hnres_gt] at hle; omega,
    fun _ => ⟨by rw [hnkl1]; exact Nat.le_refl _,
      fun _ _ _ => hne _ (by unfold fkhNres; omega)⟩,
    fun v _ hfl => by rwa [hne _ (by unfold fkhNres; omega)], fun _ hk0 => by omega⟩
  refine ⟨hcl1, hu1, hw1, htr1, by rw [hlvl1]; exact hana.2.2.2.2.1,
    by rw [hte1]; exact hana.2.2.2.2.2.1,
    by rw [hnana1, hnv1]; exact hana.2.2.2.2.2.2.1,
    by rw [hnkl1]; exact hana.2.2.2.2.2.2.2.1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ai hai; rw [hnana1] at hai; rw [hmv1, hnv1, hne _ (by unfold fkhNres; omega)]
    exact hana.2.2.2.2.2.2.2.2.1 ai hai
  · intro i j hij hj; rw [hnana1] at hj
    rw [hmv1, hne _ (by unfold fkhNres; omega), hne _ (by unfold fkhNres; omega)]
    exact hana.2.2.2.2.2.2.2.2.2.1 i j hij hj
  · intro v hv; rw [hnv1] at hv; rw [hmv1, hnana1, hne _ (by unfold fkhNres; omega)]
    refine (hana.2.2.2.2.2.2.2.2.2.2.1 v hv).trans
      ⟨fun ⟨ai, hai, heq⟩ => ⟨ai, hai, by rw [hne _ (by unfold fkhNres; omega)]; exact heq⟩,
       fun ⟨ai, hai, heq⟩ => ⟨ai, hai, by rw [← hne _ (by unfold fkhNres; omega)]; exact heq⟩⟩
  · intro hle; rw [hmv1, hmv_eq, hnres_gt] at hle; omega
  · intro hnkl_le; rw [hnkl1, hmv1] at hnkl_le
    have h0 := hana.2.2.2.2.2.2.2.2.2.2.2.2.1 hnkl_le
    refine ⟨fun k hk1 hk2 => ?_, fun v hv hfl hlvl l hlv hval => ?_⟩
    · rw [hnkl1] at hk2
      rw [hmv1, hnv1, hlvl1, hte1, hne _ (by unfold fkhNres; omega)]
      obtain ⟨hl1, hl2, j, hj, hjeq⟩ := h0.1 k hk1 hk2
      exact ⟨hl1, by rwa [hne _ (by unfold fkhNres; omega)], j, hj,
        by rwa [hne _ (by unfold fkhNres; omega)]⟩
    · rw [hnv1] at hv
      rw [hmv1, hne _ (by unfold fkhNres; omega)] at hfl
      rw [hlvl1, hne _ (by unfold fkhNres; omega)] at hlvl
      rw [hmv1, hne _ (by unfold fkhNres; omega)] at hval
      obtain ⟨k, hk1, hk2, hkeq⟩ := h0.2 v hv hfl hlvl l hlv hval
      exact ⟨k, hk1, by rw [hnkl1]; exact hk2,
        by rw [hmv1, hne _ (by unfold fkhNres; omega)]; exact hkeq⟩
  · rw [hopen1]; refine hana.2.2.2.2.2.2.2.2.2.2.2.2.2.trans (filter_range_eq_of_eq fun j _ => ?_)
    dsimp only
    rw [hmv1, hlvl1, hne _ (by unfold fkhNres; omega), hne _ (by unfold fkhNres; omega),
      hne _ (by unfold fkhNres; omega)]

private theorem anaCl_step_skip {scr0 scrl : List (BitVec 32)} {mv cid skip_v : BitVec 32} {i : Nat}
    (_hok : FidK6BufOk scr0) (_hmv_eq : scr0[fkhMaxV]?.getD 0#32 = mv)
    (hi_lt : i < dk6Sz scr0 cid.toNat)
    (hinv : AnaClLoopInv scr0 mv cid skip_v i scrl)
    (hskip : DefK6ClausesOk scr0 → cid.toNat < (scr0[fkhNc]?.getD 0#32).toNat →
      dk6Lit scr0 cid.toNat i / 2 = skip_v.toNat ∨
      (scrl[4224 + 6 * mv.toNat + dk6Lit scr0 cid.toNat i / 2]?.getD 0#32 &&& 2#32) ≠ 0#32) :
    AnaClLoopInv scr0 mv cid skip_v (i + 1) scrl :=
  ⟨hinv.keep, fun idx hana hcid hcov => by
    have ⟨h1, h2, h3, h4, h5⟩ := hinv.sem idx hana hcid hcov
    refine ⟨h1, h2, h3, h4, fun k hk hne => ?_⟩
    by_cases hki : k < i
    · exact h5 k hki hne
    · have hkeq : k = i := by omega
      subst hkeq
      rcases hskip hana.1 hcid with hbad | hmk
      · exact absurd hbad hne
      · exact hmk⟩

private theorem anaCl_lit_info {scr0 scrl : List (BitVec 32)} {mv cid skip_v l : BitVec 32}
    {i idx : Nat}
    (hok : FidK6BufOk scr0) (hmv_eq : scr0[fkhMaxV]?.getD 0#32 = mv)
    (hinv : AnaClLoopInv scr0 mv cid skip_v i scrl)
    (hana : DefK6AnaInv scr0 idx) (hcid : cid.toNat < (scr0[fkhNc]?.getD 0#32).toNat)
    (hi_lt : i < dk6Sz scr0 cid.toNat)
    (hl_eq : l.toNat = dk6Lit scr0 cid.toNat i)
    (hcov : ∀ k < dk6Sz scr0 cid.toNat, dk6Lit scr0 cid.toNat k / 2 ≠ skip_v.toNat →
      ∃ j < idx, (scr0[4224 + 5 * mv.toNat + j]?.getD 0#32).toNat =
        dk6Lit scr0 cid.toNat k ^^^ 1)
    (hne_skip : l.toNat / 2 ≠ skip_v.toNat) :
    let v := l.toNat / 2
    let nv := (scr0[fkhNv]?.getD 0#32).toNat
    let clvl := (scr0[fkhLvl]?.getD 0#32).toNat
    l.toNat < 2 * nv ∧ v < nv ∧
    (scrl[4224 + v]?.getD 0#32).toNat ≤ clvl ∧
    scrl[4224 + 9 * mv.toNat + l.toNat]?.getD 0#32 = 2#32 ∧
    scrl[4224 + 9 * mv.toNat + (l.toNat ^^^ 1)]?.getD 0#32 = 1#32 ∧
    ∃ j < idx, (scrl[4224 + 5 * mv.toNat + j]?.getD 0#32).toNat = l.toNat ^^^ 1 ∧
      ∀ j' < idx, (scrl[4224 + 5 * mv.toNat + j']?.getD 0#32).toNat / 2 = v → j' = j := by
  have hmv_lo := fidK6BufOk_mv_lo hok; have hfit := fidK6BufOk_fit hok
  rw [hmv_eq] at hmv_lo hfit
  have ⟨hanal, _, _, _, _⟩ := hinv.sem idx hana hcid hcov
  have hmv_l : scrl[fkhMaxV]? = scr0[fkhMaxV]? :=
    hinv.keep.pres fkhMaxV (by unfold fkhMaxV; omega) (by decide) (by decide) (by decide)
      (by decide) (Or.inl (by unfold fkhMaxV; omega)) (Or.inl (by unfold fkhMaxV; omega))
  have hnv_l : scrl[fkhNv]? = scr0[fkhNv]? :=
    hinv.keep.pres fkhNv (by unfold fkhNv; omega) (by decide) (by decide) (by decide)
      (by decide) (Or.inl (by unfold fkhNv; omega)) (Or.inl (by unfold fkhNv; omega))
  have hte_l : scrl[fkhTrlEnd]? = scr0[fkhTrlEnd]? :=
    hinv.keep.pres fkhTrlEnd (by unfold fkhTrlEnd; omega) (by decide) (by decide) (by decide)
      (by decide) (Or.inl (by unfold fkhTrlEnd; omega)) (Or.inl (by unfold fkhTrlEnd; omega))
  have hlvl_l : scrl[fkhLvl]? = scr0[fkhLvl]? :=
    hinv.keep.pres fkhLvl (by unfold fkhLvl; omega) (by decide) (by decide) (by decide)
      (by decide) (Or.inl (by unfold fkhLvl; omega)) (Or.inl (by unfold fkhLvl; omega))
  have hnv_le := hana.1.1; rw [hmv_eq] at hnv_le
  have hl_lt : l.toNat < 2 * (scr0[fkhNv]?.getD 0#32).toNat := by
    rw [hl_eq]; exact (hana.1.2.2.1 cid.toNat hcid).2.1 i hi_lt
  have hv_lt : l.toNat / 2 < (scr0[fkhNv]?.getD 0#32).toNat := by omega
  obtain ⟨j, hj_idx, hj_eq⟩ := hcov i hi_lt (by rw [← hl_eq]; exact hne_skip)
  rw [← hl_eq] at hj_eq
  have hte_le := hana.2.2.2.1.1
  have hj_te : j < (scr0[fkhTrlEnd]?.getD 0#32).toNat := Nat.lt_of_lt_of_le hj_idx hana.2.2.2.2.2.1
  have htrl_j := hana.2.2.2.1.2.2.2.2.2.1 j hj_te
  rw [hmv_eq, hj_eq] at htrl_j
  have htr_eq : scrl[4224 + 5 * mv.toNat + j]? = scr0[4224 + 5 * mv.toNat + j]? :=
    hinv.keep.pres _ (by omega) (by unfold fkhNana; omega) (by unfold fkhNkl; omega)
      (by unfold fkhNres; omega) (by unfold fkhOpen; omega)
      (Or.inl (by omega)) (Or.inl (by omega))
  have hvl_eq : scrl[4224 + l.toNat / 2]? = scr0[4224 + l.toNat / 2]? :=
    hinv.keep.pres _ (by omega) (by unfold fkhNana; omega) (by unfold fkhNkl; omega)
      (by unfold fkhNres; omega) (by unfold fkhOpen; omega)
      (Or.inl (by omega)) (Or.inl (by omega))
  have hval_l : scrl[4224 + 9 * mv.toNat + l.toNat]? = scr0[4224 + 9 * mv.toNat + l.toNat]? :=
    hinv.keep.pres _ (by omega) (by unfold fkhNana; omega) (by unfold fkhNkl; omega)
      (by unfold fkhNres; omega) (by unfold fkhOpen; omega)
      (Or.inr (by omega)) (Or.inl (by omega))
  have hval_x : scrl[4224 + 9 * mv.toNat + (l.toNat ^^^ 1)]? =
      scr0[4224 + 9 * mv.toNat + (l.toNat ^^^ 1)]? := by
    have := fa1_nat_xor1_lt hl_lt
    exact hinv.keep.pres _ (by omega) (by unfold fkhNana; omega) (by unfold fkhNkl; omega)
      (by unfold fkhNres; omega) (by unfold fkhOpen; omega)
      (Or.inr (by omega)) (Or.inl (by omega))
  have hxdiv : (l.toNat ^^^ 1) / 2 = l.toNat / 2 := fa1_nat_xor1_div2 l.toNat
  have hxx : (l.toNat ^^^ 1) ^^^ 1 = l.toNat := fa1_nat_xor1_inv l.toNat
  dsimp only at htrl_j
  rw [hxdiv, hxx] at htrl_j
  refine ⟨hl_lt, hv_lt, by rw [hvl_eq]; exact htrl_j.2.2.2.1,
    by rw [hval_l]; exact htrl_j.2.2.1, by rw [hval_x]; exact htrl_j.2.1,
    j, hj_idx, by rw [htr_eq]; exact hj_eq, fun j' hj' hdiv => ?_⟩
  have hj'_te : j' < (scr0[fkhTrlEnd]?.getD 0#32).toNat := Nat.lt_of_lt_of_le hj' hana.2.2.2.2.2.1
  have htr_j' : scrl[4224 + 5 * mv.toNat + j']? = scr0[4224 + 5 * mv.toNat + j']? :=
    hinv.keep.pres _ (by omega) (by unfold fkhNana; omega) (by unfold fkhNkl; omega)
      (by unfold fkhNres; omega) (by unfold fkhOpen; omega)
      (Or.inl (by omega)) (Or.inl (by omega))
  rw [htr_j'] at hdiv
  by_cases hne : j' = j
  · exact hne
  · exfalso
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have hnd := (hana.2.2.2.1.2.2.2.2.2.2.1 j' j hlt hj_te).1; rw [hmv_eq, hj_eq, hxdiv] at hnd
      exact hnd hdiv
    · have hnd := (hana.2.2.2.1.2.2.2.2.2.2.1 j j' hgt hj'_te).1; rw [hmv_eq, hj_eq, hxdiv] at hnd
      exact hnd hdiv.symm

private theorem anaCl_step_mark_commit {scr0 scrl scr' : List (BitVec 32)}
    {mv cid skip_v l : BitVec 32} {i : Nat}
    (hok : FidK6BufOk scr0) (hmv_eq : scr0[fkhMaxV]?.getD 0#32 = mv)
    (hi_lt : i < dk6Sz scr0 cid.toNat) (hl_eq : l.toNat = dk6Lit scr0 cid.toNat i)
    (hne_skip : l.toNat / 2 ≠ skip_v.toNat)
    (hunmk : (scrl[4224 + 6 * mv.toNat + l.toNat / 2]?.getD 0#32 &&& 2#32) = 0#32)
    (hinv : AnaClLoopInv scr0 mv cid skip_v i scrl) (hk' : AnaClKeep scr0 mv.toNat scr')
    (hnana_lt : DefK6AnaInv scr0 (scr0[fkhTrlEnd]?.getD 0#32).toNat → True)
    (hstep : ∀ (idx : Nat), DefK6AnaInv scr0 idx → cid.toNat < (scr0[fkhNc]?.getD 0#32).toNat →
      (∀ k < dk6Sz scr0 cid.toNat, dk6Lit scr0 cid.toNat k / 2 ≠ skip_v.toNat →
        ∃ j < idx, (scr0[4224 + 5 * mv.toNat + j]?.getD 0#32).toNat =
          dk6Lit scr0 cid.toNat k ^^^ 1) →
      let nana := (scrl[fkhNana]?.getD 0#32).toNat
      let nkl := (scrl[fkhNkl]?.getD 0#32).toNat
      let openC := (scrl[fkhOpen]?.getD 0#32).toNat
      let clvl := (scr0[fkhLvl]?.getD 0#32).toNat
      let vlvl := (scrl[4224 + l.toNat / 2]?.getD 0#32).toNat
      scr'[fkhNres]? = scrl[fkhNres]? ∧
      (∀ r < 2 * mv.toNat, scr'[4224 + 43 * mv.toNat + r]? = scrl[4224 + 43 * mv.toNat + r]?) ∧
      (scr'[fkhNana]?.getD 0#32).toNat = nana + 1 ∧
      (∀ ai < nana, scr'[4224 + 7 * mv.toNat + ai]? = scrl[4224 + 7 * mv.toNat + ai]?) ∧
      (scr'[4224 + 7 * mv.toNat + nana]?.getD 0#32).toNat = l.toNat / 2 ∧
      (∀ u < mv.toNat, u ≠ l.toNat / 2 →
        scr'[4224 + 6 * mv.toNat + u]? = scrl[4224 + 6 * mv.toNat + u]?) ∧
      (scr'[4224 + 6 * mv.toNat + l.toNat / 2]?.getD 0#32 &&& 2#32) ≠ 0#32 ∧
      (if vlvl = clvl then
          (scr'[fkhOpen]?.getD 0#32).toNat = openC + 1 ∧
          scr'[fkhNkl]? = scrl[fkhNkl]? ∧
          ∀ k < mv.toNat, scr'[4224 + 8 * mv.toNat + k]? = scrl[4224 + 8 * mv.toNat + k]?
       else
          scr'[fkhOpen]? = scrl[fkhOpen]? ∧
          ((nkl < mv.toNat ∧ (scr'[fkhNkl]?.getD 0#32).toNat = nkl + 1 ∧
            (∀ k < nkl, scr'[4224 + 8 * mv.toNat + k]? = scrl[4224 + 8 * mv.toNat + k]?) ∧
            (scr'[4224 + 8 * mv.toNat + nkl]?.getD 0#32).toNat = l.toNat) ∨
           (mv.toNat ≤ nkl ∧ (scr'[fkhNkl]?.getD 0#32).toNat = mv.toNat + 1)))) :
    AnaClLoopInv scr0 mv cid skip_v (i + 1) scr' := by
  have _ := hnana_lt
  have hmv_lo := fidK6BufOk_mv_lo hok; have hmv_hi := fidK6BufOk_mv_hi hok
  have hfit := fidK6BufOk_fit hok; rw [hmv_eq] at hmv_lo hmv_hi hfit
  refine ⟨hk', fun idx hana hcid hcov => ?_⟩
  have ⟨hanal, hresl, hkll, hmonol, hcovl⟩ := hinv.sem idx hana hcid hcov
  have ⟨hl_lt, hv_lt, hvl_le, hval2, hval1, j0, hj0_idx, hj0_eq, hj0_uniq⟩ :=
    anaCl_lit_info hok hmv_eq hinv hana hcid hi_lt hl_eq hcov hne_skip
  have ⟨hnres', hores', hnana', hoana_lt, hoana_eq, hfl_ne, hfl_eq, hbranch⟩ :=
    hstep idx hana hcid hcov
  have ⟨hcl', hu', hw', htr'⟩ := anaClKeep_base_congr hok hmv_eq hk'
    hana.1 hana.2.1 hana.2.2.1 hana.2.2.2.1
  have hpr_l : ∀ k < scr0.length, k ≠ fkhNana → k ≠ fkhNkl → k ≠ fkhNres → k ≠ fkhOpen →
      (k < 4224 + 6 * mv.toNat ∨ 4224 + 9 * mv.toNat ≤ k) →
      (k < 4224 + 43 * mv.toNat ∨ 4224 + 45 * mv.toNat ≤ k) →
      scr'[k]? = scrl[k]? := fun k hk h1 h2 h3 h4 ha hb => by
    rw [hk'.pres k hk h1 h2 h3 h4 ha hb, hinv.keep.pres k hk h1 h2 h3 h4 ha hb]
  have hmv_l : scrl[fkhMaxV]? = scr0[fkhMaxV]? :=
    hinv.keep.pres fkhMaxV (by unfold fkhMaxV; omega) (by decide) (by decide) (by decide)
      (by decide) (Or.inl (by unfold fkhMaxV; omega)) (Or.inl (by unfold fkhMaxV; omega))
  have hmv' : scr'[fkhMaxV]? = scr0[fkhMaxV]? :=
    hk'.pres fkhMaxV (by unfold fkhMaxV; omega) (by decide) (by decide) (by decide)
      (by decide) (Or.inl (by unfold fkhMaxV; omega)) (Or.inl (by unfold fkhMaxV; omega))
  have hnv_l : scrl[fkhNv]? = scr0[fkhNv]? :=
    hinv.keep.pres fkhNv (by unfold fkhNv; omega) (by decide) (by decide) (by decide)
      (by decide) (Or.inl (by unfold fkhNv; omega)) (Or.inl (by unfold fkhNv; omega))
  have hnv' : scr'[fkhNv]? = scr0[fkhNv]? :=
    hk'.pres fkhNv (by unfold fkhNv; omega) (by decide) (by decide) (by decide)
      (by decide) (Or.inl (by unfold fkhNv; omega)) (Or.inl (by unfold fkhNv; omega))
  have hnc_l : scrl[fkhNc]? = scr0[fkhNc]? :=
    hinv.keep.pres fkhNc (by unfold fkhNc; omega) (by decide) (by decide) (by decide)
      (by decide) (Or.inl (by unfold fkhNc; omega)) (Or.inl (by unfold fkhNc; omega))
  have hnc' : scr'[fkhNc]? = scr0[fkhNc]? :=
    hk'.pres fkhNc (by unfold fkhNc; omega) (by decide) (by decide) (by decide)
      (by decide) (Or.inl (by unfold fkhNc; omega)) (Or.inl (by unfold fkhNc; omega))
  have hlvl_l : scrl[fkhLvl]? = scr0[fkhLvl]? :=
    hinv.keep.pres fkhLvl (by unfold fkhLvl; omega) (by decide) (by decide) (by decide)
      (by decide) (Or.inl (by unfold fkhLvl; omega)) (Or.inl (by unfold fkhLvl; omega))
  have hlvl' : scr'[fkhLvl]? = scr0[fkhLvl]? :=
    hk'.pres fkhLvl (by unfold fkhLvl; omega) (by decide) (by decide) (by decide)
      (by decide) (Or.inl (by unfold fkhLvl; omega)) (Or.inl (by unfold fkhLvl; omega))
  have hte_l : scrl[fkhTrlEnd]? = scr0[fkhTrlEnd]? :=
    hinv.keep.pres fkhTrlEnd (by unfold fkhTrlEnd; omega) (by decide) (by decide) (by decide)
      (by decide) (Or.inl (by unfold fkhTrlEnd; omega)) (Or.inl (by unfold fkhTrlEnd; omega))
  have hte' : scr'[fkhTrlEnd]? = scr0[fkhTrlEnd]? :=
    hk'.pres fkhTrlEnd (by unfold fkhTrlEnd; omega) (by decide) (by decide) (by decide)
      (by decide) (Or.inl (by unfold fkhTrlEnd; omega)) (Or.inl (by unfold fkhTrlEnd; omega))
  have hnv_le := hana.1.1; rw [hmv_eq] at hnv_le
  have hte_le := hana.2.2.2.1.1
  have hnot_in_ana : ∀ ai < (scrl[fkhNana]?.getD 0#32).toNat,
      (scrl[4224 + 7 * mv.toNat + ai]?.getD 0#32).toNat ≠ l.toNat / 2 := fun ai hai heq => by
    have hiff := hanal.2.2.2.2.2.2.2.2.2.2.1 (l.toNat / 2) (by rw [hnv_l]; exact hv_lt)
    rw [hmv_l, hmv_eq] at hiff
    exact hiff.mpr ⟨ai, hai, heq⟩ hunmk
  have hnana_lt_nv : (scrl[fkhNana]?.getD 0#32).toNat < (scr0[fkhNv]?.getD 0#32).toNat :=
    nodup_range_lt_of_not_mem
      (f := fun ai => (scrl[4224 + 7 * mv.toNat + ai]?.getD 0#32).toNat)
      (fun ai hai => by
        have h0 := hanal.2.2.2.2.2.2.2.2.1 ai hai; rw [hmv_l, hmv_eq, hnv_l] at h0; exact h0)
      (fun a b hab hb heq => by
        have h0 := hanal.2.2.2.2.2.2.2.2.2.1 a b hab hb; rw [hmv_l, hmv_eq] at h0
        have ha_lt :
            (scrl[4224 + 7 * mv.toNat + a]?.getD 0#32).toNat < (scr0[fkhNv]?.getD 0#32).toNat := by
          have := hanal.2.2.2.2.2.2.2.2.1 a (by omega); rwa [hmv_l, hmv_eq, hnv_l] at this
        have hb_lt :
            (scrl[4224 + 7 * mv.toNat + b]?.getD 0#32).toNat < (scr0[fkhNv]?.getD 0#32).toNat := by
          have := hanal.2.2.2.2.2.2.2.2.1 b hb; rwa [hmv_l, hmv_eq, hnv_l] at this
        have ha_el : 4224 + 7 * mv.toNat + a < scrl.length := by
          rw [hinv.keep.len]; have := hanal.2.2.2.2.2.2.1; rw [hnv_l] at this; omega
        have hb_el : 4224 + 7 * mv.toNat + b < scrl.length := by
          rw [hinv.keep.len]; have := hanal.2.2.2.2.2.2.1; rw [hnv_l] at this; omega
        rw [List.getElem?_eq_getElem ha_el, List.getElem?_eq_getElem hb_el, Option.getD_some,
          Option.getD_some] at heq
        rw [List.getElem?_eq_getElem ha_el, List.getElem?_eq_getElem hb_el] at h0
        exact h0 (by simpa only [Option.getD_some] using BitVec.eq_of_toNat_eq heq))
      hv_lt hnot_in_ana
  have hfl_mono : ∀ u < (scr0[fkhNv]?.getD 0#32).toNat,
      (scrl[4224 + 6 * mv.toNat + u]?.getD 0#32 &&& 2#32) ≠ 0#32 →
      (scr'[4224 + 6 * mv.toNat + u]?.getD 0#32 &&& 2#32) ≠ 0#32 := fun u hu hmk => by
    by_cases heq : u = l.toNat / 2
    · subst heq; exact hfl_eq
    · rw [hfl_ne u (by omega) heq]; exact hmk
  have hnkl_ge1 : 1 ≤ (scr'[fkhNkl]?.getD 0#32).toNat := by
    have h1 := hanal.2.2.2.2.2.2.2.1
    split at hbranch
    · rw [hbranch.2.1]; exact h1
    · rcases hbranch.2 with ⟨_, h2, _, _⟩ | ⟨_, h2⟩ <;> omega
  refine ⟨?_, ?_, ?_, fun v hv hmk => hfl_mono v hv (hmonol v hv hmk), fun k hk hne => ?_⟩
  · refine ⟨hcl', hu', hw', htr', by rw [hlvl']; exact hana.2.2.2.2.1,
      by rw [hte']; exact hana.2.2.2.2.2.1,
      by rw [hnana', hnv']; omega, hnkl_ge1, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro ai hai; rw [hnana'] at hai; rw [hmv', hmv_eq, hnv']
      by_cases hlt : ai < (scrl[fkhNana]?.getD 0#32).toNat
      · rw [hoana_lt ai hlt]
        have h0 := hanal.2.2.2.2.2.2.2.2.1 ai hlt; rwa [hmv_l, hmv_eq, hnv_l] at h0
      · have haieq : ai = (scrl[fkhNana]?.getD 0#32).toNat := by omega
        subst haieq; rw [hoana_eq]; exact hv_lt
    · intro a b hab hb; rw [hnana'] at hb; rw [hmv', hmv_eq]
      by_cases hblt : b < (scrl[fkhNana]?.getD 0#32).toNat
      · rw [hoana_lt a (by omega), hoana_lt b hblt]
        have h0 := hanal.2.2.2.2.2.2.2.2.2.1 a b hab hblt; rwa [hmv_l, hmv_eq] at h0
      · have hbeq : b = (scrl[fkhNana]?.getD 0#32).toNat := by omega
        subst hbeq; rw [hoana_lt a (by omega)]
        intro heq
        have hna := hnot_in_ana a (by omega)
        have hget := congrArg BitVec.toNat heq
        rw [hoana_eq] at hget; exact hna hget
    · intro u hu; rw [hnv'] at hu; rw [hmv', hmv_eq, hnana']
      by_cases hueq : u = l.toNat / 2
      · subst hueq
        exact ⟨fun _ => ⟨(scrl[fkhNana]?.getD 0#32).toNat, by omega, hoana_eq⟩, fun _ => hfl_eq⟩
      · rw [hfl_ne u (by omega) hueq]
        have h0 := hanal.2.2.2.2.2.2.2.2.2.2.1 u (by rw [hnv_l]; exact hu)
        rw [hmv_l, hmv_eq] at h0
        refine h0.trans
          ⟨fun ⟨ai, hai, haieq⟩ => ⟨ai, by omega, by rw [hoana_lt ai hai]; exact haieq⟩,
          fun ⟨ai, hai, haieq⟩ => ?_⟩
        by_cases hlt : ai < (scrl[fkhNana]?.getD 0#32).toNat
        · exact ⟨ai, hlt, by rw [← hoana_lt ai hlt]; exact haieq⟩
        · have haieq2 : ai = (scrl[fkhNana]?.getD 0#32).toNat := by omega
          subst haieq2; rw [hoana_eq] at haieq; exact absurd haieq.symm hueq
    · intro hnres_le r hr; rw [hmv', hmv_eq, hnres'] at hnres_le; rw [hnres'] at hr
      rw [hmv', hmv_eq, hnc', hores' r (by omega)]
      have h0 := hanal.2.2.2.2.2.2.2.2.2.2.2.1 (by rw [hmv_l, hmv_eq]; exact hnres_le) r hr
      rwa [hmv_l, hmv_eq, hnc_l] at h0
    · intro hnkl_le; rw [hmv', hmv_eq] at hnkl_le
      by_cases hveq : (scrl[4224 + l.toNat / 2]?.getD 0#32).toNat = (scr0[fkhLvl]?.getD 0#32).toNat
      · simp only [hveq, ite_true] at hbranch
        rw [hbranch.2.1] at hnkl_le
        have hnkl_le_l : (scrl[fkhNkl]?.getD 0#32).toNat ≤ (scrl[fkhMaxV]?.getD 0#32).toNat := by
          rw [hmv_l, hmv_eq]; exact hnkl_le
        have h0 := hanal.2.2.2.2.2.2.2.2.2.2.2.2.1 hnkl_le_l
        rw [hmv_l, hmv_eq, hnv_l, hlvl_l, hte_l] at h0
        refine ⟨fun k hk1 hk2 => ?_, fun u hu hfl hlvl_u l' hl' hval' => ?_⟩
        · rw [hbranch.2.1] at hk2
          rw [hmv', hmv_eq, hnv', hlvl', hte', hbranch.2.2 k (by omega)]
          obtain ⟨hl1, hl2, j, hj, hjeq⟩ := h0.1 k hk1 hk2
          exact ⟨hl1,
            by rwa [hpr_l _ (by omega) (by unfold fkhNana; omega) (by unfold fkhNkl; omega)
                 (by unfold fkhNres; omega) (by unfold fkhOpen; omega)
                 (Or.inl (by omega)) (Or.inl (by omega))],
            j, hj,
            by rwa [hpr_l _ (by omega) (by unfold fkhNana; omega) (by unfold fkhNkl; omega)
                 (by unfold fkhNres; omega) (by unfold fkhOpen; omega)
                 (Or.inl (by omega)) (Or.inl (by omega))]⟩
        · rw [hnv'] at hu; rw [hmv', hmv_eq] at hfl; rw [hlvl'] at hlvl_u
          rw [hpr_l _ (by omega) (by unfold fkhNana; omega) (by unfold fkhNkl; omega)
            (by unfold fkhNres; omega) (by unfold fkhOpen; omega)
            (Or.inl (by omega)) (Or.inl (by omega))] at hlvl_u
          have hne_u : u ≠ l.toNat / 2 := fun heq => by subst heq; omega
          rw [hfl_ne u (by omega) hne_u] at hfl
          rw [hmv', hmv_eq, hpr_l _ (by omega) (by unfold fkhNana; omega) (by unfold fkhNkl; omega)
            (by unfold fkhNres; omega) (by unfold fkhOpen; omega)
            (Or.inr (by omega)) (Or.inl (by omega))] at hval'
          obtain ⟨k, hk1, hk2, hkeq⟩ := h0.2 u hu hfl hlvl_u l' hl' hval'
          exact ⟨k, hk1, by rw [hbranch.2.1]; exact hk2,
            by rw [hmv', hmv_eq, hbranch.2.2 k (by omega)]; exact hkeq⟩
      · simp only [hveq, ite_false] at hbranch
        rcases hbranch.2 with ⟨hnkl_lt, hnkl', hokl_lt, hokl_eq⟩ | ⟨_, hnkl'⟩
        · have hnkl_le_l : (scrl[fkhNkl]?.getD 0#32).toNat ≤ (scrl[fkhMaxV]?.getD 0#32).toNat := by
            rw [hmv_l, hmv_eq]; omega
          have h0 := hanal.2.2.2.2.2.2.2.2.2.2.2.2.1 hnkl_le_l
          rw [hmv_l, hmv_eq, hnv_l, hlvl_l, hte_l] at h0
          have hj0_te : j0 < (scr0[fkhTrlEnd]?.getD 0#32).toNat :=
            Nat.lt_of_lt_of_le hj0_idx hana.2.2.2.2.2.1
          refine ⟨fun k hk1 hk2 => ?_, fun u hu hfl hlvl_u l' hl' hval' => ?_⟩
          · rw [hnkl'] at hk2; rw [hmv', hmv_eq, hnv', hlvl', hte']
            by_cases hk_old : k < (scrl[fkhNkl]?.getD 0#32).toNat
            · rw [hokl_lt k hk_old]
              obtain ⟨hl1, hl2, j, hj, hjeq⟩ := h0.1 k hk1 hk_old
              exact ⟨hl1,
                by rwa [hpr_l _ (by omega) (by unfold fkhNana; omega) (by unfold fkhNkl; omega)
                     (by unfold fkhNres; omega) (by unfold fkhOpen; omega)
                     (Or.inl (by omega)) (Or.inl (by omega))],
                j, hj,
                by rwa [hpr_l _ (by omega) (by unfold fkhNana; omega) (by unfold fkhNkl; omega)
                     (by unfold fkhNres; omega) (by unfold fkhOpen; omega)
                     (Or.inl (by omega)) (Or.inl (by omega))]⟩
            · have hkeq : k = (scrl[fkhNkl]?.getD 0#32).toNat := by omega
              subst hkeq; rw [hokl_eq]
              refine ⟨hl_lt, ?_, j0, hj0_te, ?_⟩
              · rw [hpr_l _ (by omega) (by unfold fkhNana; omega) (by unfold fkhNkl; omega)
                  (by unfold fkhNres; omega) (by unfold fkhOpen; omega)
                  (Or.inl (by omega)) (Or.inl (by omega))]; omega
              · rw [hpr_l _ (by omega) (by unfold fkhNana; omega) (by unfold fkhNkl; omega)
                  (by unfold fkhNres; omega) (by unfold fkhOpen; omega)
                  (Or.inl (by omega)) (Or.inl (by omega))]; exact hj0_eq
          · rw [hnv'] at hu; rw [hmv', hmv_eq] at hfl; rw [hlvl'] at hlvl_u
            rw [hpr_l _ (by omega) (by unfold fkhNana; omega) (by unfold fkhNkl; omega)
              (by unfold fkhNres; omega) (by unfold fkhOpen; omega)
              (Or.inl (by omega)) (Or.inl (by omega))] at hlvl_u
            rw [hmv', hmv_eq, hpr_l _ (by omega) (by unfold fkhNana; omega)
              (by unfold fkhNkl; omega) (by unfold fkhNres; omega) (by unfold fkhOpen; omega)
              (Or.inr (by omega)) (Or.inl (by omega))] at hval'
            by_cases hueq : u = l.toNat / 2
            · subst hueq
              have hl'_eq : l' = l.toNat := by
                have hcases : l' = l.toNat ∨ l' = l.toNat ^^^ 1 := by
                  have := fa1_nat_xor1_eq l.toNat; omega
                rcases hcases with rfl | rfl
                · rfl
                · rw [hval1] at hval'; cases hval'
              exact ⟨(scrl[fkhNkl]?.getD 0#32).toNat, hanal.2.2.2.2.2.2.2.1,
                by rw [hnkl']; omega, by rw [hmv', hmv_eq, hokl_eq, hl'_eq]⟩
            · rw [hfl_ne u (by omega) hueq] at hfl
              obtain ⟨k, hk1, hk2, hkeq⟩ := h0.2 u hu hfl hlvl_u l' hl' hval'
              exact ⟨k, hk1, by rw [hnkl']; omega, by rw [hmv', hmv_eq, hokl_lt k hk2]; exact hkeq⟩
        · omega
    · have hopen_l := hanal.2.2.2.2.2.2.2.2.2.2.2.2.2
      rw [hmv_l, hmv_eq, hlvl_l] at hopen_l
      rw [hmv', hmv_eq, hlvl']
      have hj0_te : j0 < (scr0[fkhTrlEnd]?.getD 0#32).toNat :=
        Nat.lt_of_lt_of_le hj0_idx hana.2.2.2.2.2.1
      by_cases hveq : (scrl[4224 + l.toNat / 2]?.getD 0#32).toNat = (scr0[fkhLvl]?.getD 0#32).toNat
      · simp only [hveq, ite_true] at hbranch
        rw [hbranch.1, hopen_l]
        refine (filter_range_flip_one hj0_idx ?_ ?_ fun j' hj' hne => ?_).symm
        · dsimp only; rw [hj0_eq, fa1_nat_xor1_div2, hunmk]; simp
        · dsimp only
          rw [hpr_l (4224 + 5 * mv.toNat + j0) (by omega) (by unfold fkhNana; omega)
              (by unfold fkhNkl; omega) (by unfold fkhNres; omega) (by unfold fkhOpen; omega)
              (Or.inl (by omega)) (Or.inl (by omega)), hj0_eq, fa1_nat_xor1_div2,
            hpr_l (4224 + l.toNat / 2) (by omega) (by unfold fkhNana; omega)
              (by unfold fkhNkl; omega) (by unfold fkhNres; omega) (by unfold fkhOpen; omega)
              (Or.inl (by omega)) (Or.inl (by omega))]
          exact decide_eq_true ⟨hveq, hfl_eq⟩
        · dsimp only
          have hj'_te : j' < (scr0[fkhTrlEnd]?.getD 0#32).toNat :=
            Nat.lt_of_lt_of_le hj' hana.2.2.2.2.2.1
          have hlj' := (hanal.2.2.2.1.2.2.2.2.2.1 j' (by rw [hte_l]; exact hj'_te)).1
          rw [hmv_l, hmv_eq, hnv_l] at hlj'
          have hdiv_ne : (scrl[4224 + 5 * mv.toNat + j']?.getD 0#32).toNat / 2 ≠ l.toNat / 2 :=
            fun heq => hne (hj0_uniq j' hj' heq)
          rw [hpr_l (4224 + 5 * mv.toNat + j') (by omega) (by unfold fkhNana; omega)
              (by unfold fkhNkl; omega) (by unfold fkhNres; omega) (by unfold fkhOpen; omega)
              (Or.inl (by omega)) (Or.inl (by omega)),
            hpr_l _ (by omega) (by unfold fkhNana; omega) (by unfold fkhNkl; omega)
              (by unfold fkhNres; omega) (by unfold fkhOpen; omega)
              (Or.inl (by omega)) (Or.inl (by omega)),
            hfl_ne _ (by omega) hdiv_ne]
      · simp only [hveq, ite_false] at hbranch
        rw [hbranch.1, hopen_l]
        refine filter_range_eq_of_eq fun j' hj' => ?_
        dsimp only
        have hj'_te : j' < (scr0[fkhTrlEnd]?.getD 0#32).toNat :=
          Nat.lt_of_lt_of_le hj' hana.2.2.2.2.2.1
        have hlj' := (hanal.2.2.2.1.2.2.2.2.2.1 j' (by rw [hte_l]; exact hj'_te)).1
        rw [hmv_l, hmv_eq, hnv_l] at hlj'
        rw [hpr_l (4224 + 5 * mv.toNat + j') (by omega) (by unfold fkhNana; omega)
            (by unfold fkhNkl; omega) (by unfold fkhNres; omega) (by unfold fkhOpen; omega)
            (Or.inl (by omega)) (Or.inl (by omega)),
          hpr_l _ (by omega) (by unfold fkhNana; omega) (by unfold fkhNkl; omega)
            (by unfold fkhNres; omega) (by unfold fkhOpen; omega)
            (Or.inl (by omega)) (Or.inl (by omega))]
        by_cases hdiv_eq : (scrl[4224 + 5 * mv.toNat + j']?.getD 0#32).toNat / 2 = l.toNat / 2
        · rw [hdiv_eq]
          simp [hveq]
        · rw [hfl_ne _ (by omega) hdiv_eq]
  · intro hnres_le; rw [hnres'] at hnres_le ⊢
    obtain ⟨h1, h2, h3⟩ := hresl hnres_le
    refine ⟨h1, fun r hr => (hores' r (by omega)).trans (h2 r hr), ?_⟩
    rw [hores' _ (by omega)]; exact h3
  · intro hnkl_le
    split at hbranch
    · rw [hbranch.2.1] at hnkl_le ⊢
      obtain ⟨h1, h2⟩ := hkll hnkl_le
      exact ⟨h1, fun k hk1 hk2 => (hbranch.2.2 k (by omega)).trans (h2 k hk1 hk2)⟩
    · rcases hbranch.2 with ⟨hnkl_lt, hnkl', hokl_lt, _⟩ | ⟨_, hnkl'⟩
      · obtain ⟨h1, h2⟩ := hkll (Nat.le_of_lt hnkl_lt)
        exact ⟨by omega, fun k hk1 hk2 => (hokl_lt k (by omega)).trans (h2 k hk1 hk2)⟩
      · omega
  · by_cases hki : k < i
    · have hv_k : dk6Lit scr0 cid.toNat k / 2 < (scr0[fkhNv]?.getD 0#32).toNat := by
        have := (hana.1.2.2.1 cid.toNat hcid).2.1 k (by omega); omega
      exact hfl_mono _ hv_k (hcovl k hki hne)
    · have hkeq : k = i := by omega
      subst hkeq; rw [← hl_eq]; exact hfl_eq

private theorem anaCl_open_le {scr scrl scra : List (BitVec 32)} {mv : BitVec 32} {idx : Nat}
    (hkeep : AnaClKeep scr mv.toNat scrl)
    (hmv_eq : scr[fkhMaxV]?.getD 0#32 = mv)
    (hmv_hi : mv.toNat ≤ 8192)
    (h4214 : 4214 < scr.length)
    (hanal : DefK6AnaInv scrl idx)
    (hi_op : fkhOpen < scra.length)
    (hopena : scra[fkhOpen]? = scrl[fkhOpen]?) :
    (scra[fkhOpen]'hi_op).toNat ≤ 8192 := by
  have h1 := hanal.2.2.2.2.2.2.2.2.2.2.2.2.2
  have h3 := hanal.2.2.2.2.2.1; have h4 := hanal.2.2.2.1.1; have h5 := hanal.1.1
  have hmv_l : scrl[fkhMaxV]? = scr[fkhMaxV]? :=
    hkeep.pres fkhMaxV (by unfold fkhMaxV; omega) (by decide) (by decide) (by decide) (by decide)
      (Or.inl (by unfold fkhMaxV; omega)) (Or.inl (by unfold fkhMaxV; omega))
  rw [hmv_l, hmv_eq] at h5
  have h2 := List.length_filter_le (l := List.range idx)
    (p := fun j =>
      let v := (scrl[4224 + 5 * (scrl[fkhMaxV]?.getD 0#32).toNat + j]?.getD 0#32).toNat / 2
      decide ((scrl[4224 + v]?.getD 0#32).toNat = (scrl[fkhLvl]?.getD 0#32).toNat ∧
        (scrl[4224 + 6 * (scrl[fkhMaxV]?.getD 0#32).toNat + v]?.getD 0#32 &&& 2#32) ≠ 0#32))
  rw [List.length_range] at h2
  rw [← Option.getD_some (a := scra[fkhOpen]'hi_op) (b := 0#32),
    ← List.getElem?_eq_getElem hi_op, hopena]
  omega

private theorem anaCl_nana_lt_nv {scr scrl : List (BitVec 32)} {mv nv : BitVec 32} {idx v_nat : Nat}
    (hkeep : AnaClKeep scr mv.toNat scrl)
    (hmv_eq : scr[fkhMaxV]?.getD 0#32 = mv)
    (hnv_eq : scr[fkhNv]?.getD 0#32 = nv)
    (hnv_le : nv.toNat ≤ mv.toNat)
    (hlen : 4224 + 8 * mv.toNat ≤ scr.length)
    (hanal : DefK6AnaInv scrl idx)
    (hv_lt : v_nat < nv.toNat)
    (hunmk' : (scrl[4224 + 6 * mv.toNat + v_nat]?.getD 0#32 &&& 2#32) = 0#32) :
    (scrl[fkhNana]?.getD 0#32).toNat < (scr[fkhNv]?.getD 0#32).toNat := by
  have hll : scrl.length = scr.length := hkeep.len
  have hmv_l : scrl[fkhMaxV]? = scr[fkhMaxV]? :=
    hkeep.pres fkhMaxV (by unfold fkhMaxV; omega) (by decide) (by decide) (by decide) (by decide)
      (Or.inl (by unfold fkhMaxV; omega)) (Or.inl (by unfold fkhMaxV; omega))
  have hnv_l : scrl[fkhNv]? = scr[fkhNv]? :=
    hkeep.pres fkhNv (by unfold fkhNv; omega) (by decide) (by decide) (by decide) (by decide)
      (Or.inl (by unfold fkhNv; omega)) (Or.inl (by unfold fkhNv; omega))
  exact nodup_range_lt_of_not_mem (v := v_nat)
    (f := fun ai => (scrl[4224 + 7 * mv.toNat + ai]?.getD 0#32).toNat)
    (fun ai hai => by
      have h0 := hanal.2.2.2.2.2.2.2.2.1 ai hai; rwa [hmv_l, hmv_eq, hnv_l] at h0)
    (fun a b hab hb heq => by
      have h0 := hanal.2.2.2.2.2.2.2.2.2.1 a b hab hb; rw [hmv_l, hmv_eq] at h0
      have hna_le := hanal.2.2.2.2.2.2.1; rw [hnv_l, hnv_eq] at hna_le
      have ha_el : 4224 + 7 * mv.toNat + a < scrl.length := by rw [hll]; omega
      have hb_el : 4224 + 7 * mv.toNat + b < scrl.length := by rw [hll]; omega
      rw [List.getElem?_eq_getElem ha_el, List.getElem?_eq_getElem hb_el,
        Option.getD_some, Option.getD_some] at heq
      rw [List.getElem?_eq_getElem ha_el, List.getElem?_eq_getElem hb_el] at h0
      exact h0 (by simpa only [Option.getD_some] using BitVec.eq_of_toNat_eq heq))
    (by rw [hnv_eq]; exact hv_lt)
    (fun ai hai heq => by
      have hiff := hanal.2.2.2.2.2.2.2.2.2.2.1 v_nat (by rw [hnv_l, hnv_eq]; exact hv_lt)
      rw [hmv_l, hmv_eq] at hiff
      exact hiff.mpr ⟨ai, hai, heq⟩ hunmk')

/-! ## 3. Main WP Proof (`kissat_def_kitten_analyze_clause_wp`) -/

private c0_subexpr_slice! anaClPrologueSub from kissat_def_kitten_analyze_clause_body at []
  cut [cont at [to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF,
                to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_group]]

private theorem anaCl_prologue_wp {Γ : Env} {Q : Post []} {X : XPost}
    {hp : BitVec 64} {cid : BitVec 32} {h : FullHdr}
    {scr : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    {cont : Val i64 → Val i32 → Val i32 → Val i32 → Val i32 → Val i32 → Val i32 →
      Val i32 → Val i32 → Val i32 → Val i32 → Val i32 → Expr Val Cont []}
    (hok : FidK6BufOk scr)
    (hm : (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr ⋆ R) m)
    (hnoop : ((scr[fkhNc]?.getD 0#32).toNat ≤ cid.toNat ∨
      (scr[fkhMaxV]?.getD 0#32).toNat < (scr[fkhNv]?.getD 0#32).toNat) → Q () m)
    (hCont : ∀ (mv nv clvl off sz : BitVec 32),
      4214 < scr.length →
      scr[fkhMaxV]?.getD 0#32 = mv →
      scr[fkhNv]?.getD 0#32 = nv →
      clvl = scr[fkhLvl]?.getD 0#32 →
      256 ≤ mv.toNat → mv.toNat ≤ 8192 → nv.toNat ≤ mv.toNat →
      sz.toNat ≤ 65535 →
      off.toNat + sz.toNat ≤ (scr[fkhAcap]?.getD 0#32).toNat →
      4224 + 47 * mv.toNat + (scr[fkhAcap]?.getD 0#32).toNat ≤ scr.length →
      dk6Sz scr cid.toNat = sz.toNat →
      dk6Off scr cid.toNat = off.toNat →
      wp Γ Q X (cont h.scratch_buf mv nv (mv <<< 1)
        (4224 + 6 * mv) (4224 + 7 * mv) (4224 + 8 * mv)
        (4224 + 43 * mv) (4224 + 47 * mv) clvl off sz) m) :
    wp Γ Q X (anaClPrologueSub hp cid cont) m := by
  have hmv_lo := fidK6BufOk_mv_lo hok; have hmv_hi := fidK6BufOk_mv_hi hok
  have hfit := fidK6BufOk_fit hok; have hnc_le := fidK6BufOk_nc_le hok
  have h4214 : 4214 < scr.length := by unfold fkhMaxV at *; omega
  have h4193 : 4193 < scr.length := (by omega); have h4192 : 4192 < scr.length := (by omega)
  have h4207 : 4207 < scr.length := (by omega); have h4195 : 4195 < scr.length := (by omega)
  generalize hmv_def : scr[4214]'h4214 = mv
  generalize hnc_def : scr[4193]'h4193 = nc
  generalize hnv_def : scr[4192]'h4192 = nv
  generalize hac_def : scr[4207]'h4207 = acap
  have hmv_eq : scr[fkhMaxV]?.getD 0#32 = mv := (scr_getElem_getD h4214).symm.trans hmv_def
  have hnc_eq : scr[fkhNc]?.getD 0#32 = nc := (scr_getElem_getD h4193).symm.trans hnc_def
  have hnv_eq : scr[fkhNv]?.getD 0#32 = nv := (scr_getElem_getD h4192).symm.trans hnv_def
  have hac_eq : scr[fkhAcap]?.getD 0#32 = acap := (scr_getElem_getD h4207).symm.trans hac_def
  rw [hmv_eq] at hmv_lo hmv_hi hfit hnc_le; rw [hnc_eq] at hnc_le
  have hret_noop : (nc.toNat ≤ cid.toNat ∨ mv.toNat < nv.toNat) → Q () m := by
    rw [← hnc_eq, ← hmv_eq, ← hnv_eq]; exact hnoop
  unfold anaClPrologueSub
  sym =>
    fsteps_nogrp
    · ftactic =>
        have h1 : (scr[16772 / 4]).toNat ≤ cid.toNat := by assumption
        change (scr[4193]'h4193).toNat ≤ cid.toNat at h1
        rw [hnc_def] at h1
        exact hret_noop (Or.inl h1)
    · ftactic =>
        have h1 : ((scr[16856 / 4]) <<< 2#32).toNat < (scr[16772 / 4]).toNat := by assumption
        change ((scr[4214]'h4214) <<< 2#32).toNat < (scr[4193]'h4193).toNat at h1
        rw [hmv_def, hnc_def, fa1_bv32_shl2 (by omega)] at h1; omega
    · ftactic =>
        have h1 : (scr[16856 / 4]).toNat < (scr[16768 / 4]).toNat := by assumption
        change (scr[4214]'h4214).toNat < (scr[4192]'h4192).toNat at h1
        rw [hmv_def, hnv_def] at h1
        exact hret_noop (Or.inr h1)
    · ftactic =>
        have hcid_lt : cid.toNat < nc.toNat := by
          have hnot : ¬ (scr[16772 / 4]).toNat ≤ cid.toNat := by assumption
          change ¬ (scr[4193]'h4193).toNat ≤ cid.toNat at hnot
          rw [hnc_def] at hnot; omega
        have hcl_buf := hok.2.2.2.2.2.2 cid.toNat (by rw [hnc_eq]; exact hcid_lt)
        dsimp only at hcl_buf; rw [hmv_eq, hac_eq] at hcl_buf
        have hi29 := scr_reg_lt_ac 29 4 (Nat.lt_of_lt_of_le hcid_lt hnc_le) hfit
        have hi33 := scr_reg_lt_ac 33 4 (Nat.lt_of_lt_of_le hcid_lt hnc_le) hfit
        rw [← scr_getElem_getD hi29, ← scr_getElem_getD hi33] at hcl_buf
        have hgt : (scr[4207]'h4207).toNat <
            (scr[4224 + 29 * (scr[4214]'h4214).toNat + cid.toNat]'(by
              simpa only [hmv_def] using hi29) +
            (scr[4224 + 33 * (scr[4214]'h4214).toNat + cid.toNat]'(by
              simpa only [hmv_def] using hi33) &&& 65535#32)).toNat := by assumption
        have hgt' : acap.toNat < (scr[4224 + 29 * mv.toNat + cid.toNat]'hi29 +
            (scr[4224 + 33 * mv.toNat + cid.toNat]'hi33 &&& 65535#32)).toNat := by
          simpa only [hmv_def, hac_def] using hgt
        rw [scr_bv32_add
          (by have := scr_bv32_and_ffff_le (scr[4224 + 33 * mv.toNat + cid.toNat]'hi33); omega)]
          at hgt'; omega
    · ftactic =>
        have hcid_lt : cid.toNat < nc.toNat := by
          have hnot : ¬ (scr[16772 / 4]).toNat ≤ cid.toNat := by assumption
          change ¬ (scr[4193]'h4193).toNat ≤ cid.toNat at hnot
          rw [hnc_def] at hnot; omega
        have hnv_le : nv.toNat ≤ mv.toNat := by
          have hnot : ¬ (scr[16856 / 4]).toNat < (scr[16768 / 4]).toNat := by assumption
          change ¬ (scr[4214]'h4214).toNat < (scr[4192]'h4192).toNat at hnot
          rw [hmv_def, hnv_def] at hnot; omega
        have hcid4 : cid.toNat < 4 * mv.toNat := Nat.lt_of_lt_of_le hcid_lt hnc_le
        have hi29 := scr_reg_lt_ac 29 4 hcid4 hfit
        have hi33 := scr_reg_lt_ac 33 4 hcid4 hfit
        let clvl := scr[4195]'h4195
        let off := scr[4224 + 29 * mv.toNat + cid.toNat]'hi29
        let sz : BitVec 32 := (scr[4224 + 33 * mv.toNat + cid.toNat]'hi33) &&& 65535
        have hsz_le : sz.toNat ≤ 65535 := scr_bv32_and_ffff_le _
        have hcl_buf := hok.2.2.2.2.2.2 cid.toNat (by rw [hnc_eq]; exact hcid_lt)
        dsimp only at hcl_buf; rw [hmv_eq] at hcl_buf
        have hoff_gd : scr[4224 + 29 * mv.toNat + cid.toNat]?.getD 0#32 = off :=
          scr_getElem_getD hi29 |>.symm
        have hcm_gd : scr[4224 + 33 * mv.toNat + cid.toNat]?.getD 0#32 =
            scr[4224 + 33 * mv.toNat + cid.toNat]'hi33 := scr_getElem_getD hi33 |>.symm
        rw [hoff_gd, hcm_gd] at hcl_buf
        have hos_le : off.toNat + sz.toNat ≤ (scr[fkhAcap]?.getD 0#32).toNat := hcl_buf.1
        have hsz_dk : dk6Sz scr cid.toNat = sz.toNat := by
          dsimp only [dk6Sz, dk6Meta]; rw [hmv_eq, hcm_gd]; rfl
        have hoff_dk : dk6Off scr cid.toNat = off.toNat := by
          dsimp only [dk6Off]; rw [hmv_eq, hoff_gd]
        dsimp only
        have hc := hCont mv nv clvl off sz h4214 hmv_eq hnv_eq (scr_getElem_getD h4195)
          hmv_lo hmv_hi hnv_le hsz_le hos_le hfit hsz_dk hoff_dk
        dsimp only [clvl, off, sz] at hc
        simpa only [hmv_def, hnv_def] using hc

/-- FrameCalc WP soundness proof of `kissat_def_kitten_analyze_clause` against
`defKittenAnalyzeClauseSpec`. -/
public theorem kissat_def_kitten_analyze_clause_wp (Γ : Env) :
    ∀ a m Q X, defKittenAnalyzeClauseSpec a m Q X →
      Func.wp Γ kissat_def_kitten_analyze_clause_body a m Q X := by
  rintro ⟨hp, cid, skip_v, ⟨⟩⟩ m Q X ⟨h, scr, R, hok, hm, hQ⟩
  have hlt30 := fidK6BufOk_len_lt hok
  have hnoop : ((scr[fkhNc]?.getD 0#32).toNat ≤ cid.toNat ∨
      (scr[fkhMaxV]?.getD 0#32).toNat < (scr[fkhNv]?.getD 0#32).toNat) → Q () m := fun hbad =>
    hQ scr m rfl (fun _ _ _ _ _ _ _ _ => rfl) (fun _ hana hcid _ => by
      have hnv_le := hana.1.1
      rcases hbad with h1 | h2 <;> omega) hm
  unfold Func.wp
  rw [anaClPrologueSub_eq]
  refine anaCl_prologue_wp hok hm hnoop ?_
  intro mv nv clvl off sz h4214 hmv_eq hnv_eq hcl_eq hmv_lo hmv_hi hnv_le hsz_le hos_le hfit
    hsz_dk hoff_dk
  exact (by
        refine wp_join0 (fun m1 => ∃ scr1, AnaClLoopInv scr mv cid skip_v 0 scr1 ∧
            (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr1 ⋆ R) m1)
          (fun _ m1 ⟨scr1, hinv1, hm1⟩ => ?_) (fun J1 hJ1 => ?_)
        · rw [Blocks.get_here]
          refine wp_loop_group (ts := [i32])
            (fun rem (i, ()) ml => ∃ scrl, i.toNat ≤ sz.toNat ∧ rem = sz.toNat - i.toNat ∧
              AnaClLoopInv scr mv cid skip_v i.toNat scrl ∧
              (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scrl ⋆ R) ml)
            ?_ (fun Li hLi => head_wp_jump rfl rfl (hLi sz.toNat (0#32, ()) m1
              ⟨scr1, Nat.zero_le _, by simp, hinv1, hm1⟩))
          rintro Li rem ⟨i, ⟨⟩⟩ ml hLi ⟨scrl, hi_le, hrem, hinvl, hml⟩
          subst hrem; rw [Blocks.get_here]
          have hll : scrl.length = scr.length := hinvl.keep.len
          refine scr_jnz_ult (fun hi_lt => ?_) (fun hi_ge => head_wp_ret rfl ?_)
          · change i.toNat < sz.toNat at hi_lt
            have hi1 : (i + 1#32).toNat = i.toNat + 1 := scr_bv32_add1 (by omega)
            have hi_ar : 4224 + 47 * mv.toNat + off.toNat + i.toNat < scrl.length := by
              rw [hll]; omega
            refine scr_add2_load_wp (scr_off_k_add2 (mv := mv) (a := off) (b := i) 47 (by omega))
              hi_ar hml ?_
            refine head_wp_lshr_imm rfl rfl ?_
            let l := scrl[4224 + 47 * mv.toNat + off.toNat + i.toNat]'hi_ar
            let v := l >>> (1 : Nat)
            have hv_n : v.toNat = l.toNat / 2 := scr_bv32_lshr1_nat l
            have hl_dk : l.toNat = dk6Lit scr cid.toNat i.toNat := by
              have h1 := hinvl.keep.pres (4224 + 47 * mv.toNat + off.toNat + i.toNat) (by omega)
                (by unfold fkhNana; omega) (by unfold fkhNkl; omega)
                (by unfold fkhNres; omega) (by unfold fkhOpen; omega)
                (Or.inr (by omega)) (Or.inr (by omega))
              dsimp only [dk6Lit]
              rw [hmv_eq, hoff_dk, ← h1, List.getElem?_eq_getElem hi_ar, Option.getD_some]
            refine wp_join0 (fun mj => ∃ scrj, AnaClLoopInv scr mv cid skip_v (i.toNat + 1) scrj ∧
                (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scrj ⋆ R) mj)
              (fun _ mj ⟨scrj, hinvj, hmj⟩ => by
                rw [Blocks.get_here]
                refine head_wp_add rfl rfl ?_
                exact head_wp_jump rfl rfl (hLi (sz.toNat - (i + 1#32).toNat) (i + 1#32, ()) mj
                  (by omega) ⟨scrj, by omega, rfl, by rw [hi1]; exact hinvj, hmj⟩))
              (fun Jstep hJstep => ?_)
            refine scr_jnz_ult (fun hv_lt => ?_)
              (fun hv_ge => head_wp_jump rfl rfl (hJstep ml ⟨scrl,
              anaCl_step_skip hok hmv_eq (hsz_dk ▸ hi_lt) hinvl (fun hcl hcid' => by
                change nv.toNat ≤ v.toNat at hv_ge
                have hl2 := (hcl.2.2.1 cid.toNat hcid').2.1 i.toNat (hsz_dk ▸ hi_lt)
                rw [hnv_eq, ← hl_dk] at hl2; omega), hml⟩))
            refine scr_jnz_ne (fun hv_ne => ?_) (fun hv_eq => head_wp_jump rfl rfl (hJstep ml ⟨scrl,
              anaCl_step_skip hok hmv_eq (hsz_dk ▸ hi_lt) hinvl (fun _ _ =>
                Or.inl (by change v = skip_v at hv_eq; rw [← hl_dk, ← hv_n, hv_eq])), hml⟩))
            change v.toNat < nv.toNat at hv_lt; change v ≠ skip_v at hv_ne
            have hv_ne_nat : l.toNat / 2 ≠ skip_v.toNat :=
              fun h => hv_ne (BitVec.eq_of_toNat_eq (by omega))
            have hi_fl := scr_reg_lt_ac 6 1 (x := v.toNat) (by omega) (hll ▸ hfit)
            refine scr_off_load_wp (scr_off_k_add_lt 6 hi_fl (hll ▸ hlt30)) hi_fl hml ?_
            refine scr_jnz_and_eq0 (fun hunmk => ?_)
              (fun hmk => head_wp_jump rfl rfl (hJstep ml ⟨scrl,
                anaCl_step_skip hok hmv_eq (hsz_dk ▸ hi_lt) hinvl (fun _ _ => Or.inr (by
                  rw [← hl_dk, ← hv_n, List.getElem?_eq_getElem hi_fl, Option.getD_some]
                  exact hmk)), hml⟩))
            have hunmk' : (scrl[4224 + 6 * mv.toNat + l.toNat / 2]?.getD 0#32 &&& 2#32) = 0#32 := by
              rw [← hv_n, List.getElem?_eq_getElem hi_fl, Option.getD_some]; exact hunmk
            refine head_wp_add rfl rfl <| scr_ptr_wp (scr_off_k_add_lt 6 hi_fl (hll ▸ hlt30)) <|
              scr_off_load_wp (scr_off_k_add_lt 6 hi_fl (hll ▸ hlt30)) hi_fl hml <|
              head_wp_or rfl rfl <| scr_store_at_wp hi_fl hml fun m_f hm_f => ?_
            let scrl1 := scrl.set (4224 + 6 * mv.toNat + v.toNat)
              ((scrl[4224 + 6 * mv.toNat + v.toNat]'hi_fl) ||| 2#32)
            have hl1 : scrl1.length = scr.length := by rw [List.length_set, hll]
            have hk_f : AnaClKeep scr mv.toNat scrl1 :=
              anaClKeep_set hinvl.keep
                (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))))
            refine wp_join0 (fun ma => ∃ scra, AnaClKeep scr mv.toNat scra ∧
                scra[fkhNres]? = scrl[fkhNres]? ∧ scra[fkhOpen]? = scrl[fkhOpen]? ∧
                scra[fkhNkl]? = scrl[fkhNkl]? ∧
                (∀ r < 2 * mv.toNat,
                  scra[4224 + 43 * mv.toNat + r]? = scrl[4224 + 43 * mv.toNat + r]?) ∧
                (∀ k < mv.toNat, scra[4224 + 8 * mv.toNat + k]? = scrl[4224 + 8 * mv.toNat + k]?) ∧
                (∀ u < mv.toNat, u ≠ l.toNat / 2 →
                  scra[4224 + 6 * mv.toNat + u]? = scrl[4224 + 6 * mv.toNat + u]?) ∧
                (scra[4224 + 6 * mv.toNat + l.toNat / 2]?.getD 0#32 &&& 2#32) ≠ 0#32 ∧
                (∀ idx, DefK6AnaInv scr idx → cid.toNat < (scr[fkhNc]?.getD 0#32).toNat →
                  (∀ k < dk6Sz scr cid.toNat, dk6Lit scr cid.toNat k / 2 ≠ skip_v.toNat →
                    ∃ j < idx, (scr[4224 + 5 * mv.toNat + j]?.getD 0#32).toNat =
                      dk6Lit scr cid.toNat k ^^^ 1) →
                  (scra[fkhNana]?.getD 0#32).toNat = (scrl[fkhNana]?.getD 0#32).toNat + 1 ∧
                  (∀ ai < (scrl[fkhNana]?.getD 0#32).toNat,
                    scra[4224 + 7 * mv.toNat + ai]? = scrl[4224 + 7 * mv.toNat + ai]?) ∧
                  (scra[4224 + 7 * mv.toNat + (scrl[fkhNana]?.getD 0#32).toNat]?.getD 0#32).toNat =
                    l.toNat / 2) ∧
                (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scra ⋆ R) ma)
              (fun _ ma ⟨scra, hka, hnresa, hopena, hnkla, horesa, hokla,
                hfl_nea, hfl_eqa, hanaa, hma⟩ => ?_)
              (fun Ja hJa => ?_)
            · rw [Blocks.get_here]
              have hla : scra.length = scr.length := hka.len
              have hi_vlvl : 4224 + v.toNat < scra.length := by rw [hla]; omega
              refine scr_off_load_wp (scr_off0_add (x := v) (by omega)) hi_vlvl hma ?_
              let vlvl := scra[4224 + v.toNat]'hi_vlvl
              have hvl_eq : vlvl = scrl[4224 + l.toNat / 2]?.getD 0#32 := by
                have h1 := hka.pres (4224 + v.toNat) (by omega)
                  (by unfold fkhNana; omega) (by unfold fkhNkl; omega)
                  (by unfold fkhNres; omega) (by unfold fkhOpen; omega)
                  (Or.inl (by omega)) (Or.inl (by omega))
                have h2 := hinvl.keep.pres (4224 + v.toNat) (by omega)
                  (by unfold fkhNana; omega) (by unfold fkhNkl; omega)
                  (by unfold fkhNres; omega) (by unfold fkhOpen; omega)
                  (Or.inl (by omega)) (Or.inl (by omega))
                rw [← hv_n, h2, ← h1, List.getElem?_eq_getElem hi_vlvl, Option.getD_some]
              refine wp_join0 (fun mj => ∃ scrj, AnaClLoopInv scr mv cid skip_v (i.toNat + 1) scrj ∧
                  (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scrj ⋆ R) mj)
                (fun _ mj h => by rw [Blocks.get_here]; exact head_wp_jump rfl rfl (hJstep mj h))
                fun Jif1 hJif1 => ?_
              refine head_wp_cmp_eq rfl rfl <| head_wp_jnz rfl
                (fun hvl_eq_c => ?_) (fun hvl_ne_c => ?_)
              · have hvl_eq_c : vlvl = clvl := beq_iff_eq.mp hvl_eq_c
                have hi_op : fkhOpen < scra.length := by rw [hla]; unfold fkhOpen; omega
                refine scr_imm_ptr_wp (n := fkhOpen) rfl <|
                  scr_imm_load_wp (n := fkhOpen) rfl hi_op hma <|
                  head_wp_add rfl rfl <| scr_store_at_wp hi_op hma fun m2 hm2 => ?_
                refine head_wp_jump rfl rfl (hJif1 m2 ⟨_, ?_, hm2⟩)
                refine anaCl_step_mark_commit hok hmv_eq (hsz_dk ▸ hi_lt) hl_dk hv_ne_nat hunmk'
                  hinvl (anaClKeep_set hka (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
                  (fun _ => trivial) fun idx hana hcid' hcov => ?_
                have ⟨hnana', hoana_lt, hoana_eq⟩ := hanaa idx hana hcid' hcov
                have hanal := (hinvl.sem idx hana hcid' hcov).1
                have hop_le := anaCl_open_le hinvl.keep hmv_eq hmv_hi h4214 hanal hi_op hopena
                have hop1 : ((scra[fkhOpen]'hi_op) + 1#32).toNat =
                    (scrl[fkhOpen]?.getD 0#32).toNat + 1 := by
                  rw [scr_bv32_add1 (by omega),
                    ← Option.getD_some (a := scra[fkhOpen]'hi_op) (b := 0#32),
                    ← List.getElem?_eq_getElem hi_op, hopena]
                have hveq_n :
                    (scrl[4224 + l.toNat / 2]?.getD 0#32).toNat = (scr[fkhLvl]?.getD 0#32).toNat :=
                  by rw [← hvl_eq, hvl_eq_c, hcl_eq]
                refine ⟨by rw [List.getElem?_set_ne (by decide)]; exact hnresa,
                  fun r hr => by
                    rw [List.getElem?_set_ne (by unfold fkhOpen; omega)]; exact horesa r hr,
                  by rw [List.getElem?_set_ne (by decide)]; exact hnana',
                  fun ai hai => by
                    rw [List.getElem?_set_ne (by unfold fkhOpen; omega)]; exact hoana_lt ai hai,
                  by rw [List.getElem?_set_ne (by unfold fkhOpen; omega)]; exact hoana_eq,
                  fun u hu hne => by
                    rw [List.getElem?_set_ne (by unfold fkhOpen; omega)]; exact hfl_nea u hu hne,
                  by rw [List.getElem?_set_ne (by unfold fkhOpen; omega)]; exact hfl_eqa, ?_⟩
                simp only [hveq_n, ite_true]
                exact ⟨by
                    rw [List.getElem?_set_self hi_op, Option.getD_some]
                    dsimp only [Arg.val]; exact hop1,
                  by rw [List.getElem?_set_ne (by decide)]; exact hnkla,
                  fun k hk => by
                    rw [List.getElem?_set_ne (by unfold fkhOpen; omega)]; exact hokla k hk⟩
              · have hvl_ne_c : vlvl ≠ clvl := beq_eq_false_iff_ne.mp hvl_ne_c
                have hvne_n :
                    (scrl[4224 + l.toNat / 2]?.getD 0#32).toNat ≠ (scr[fkhLvl]?.getD 0#32).toNat :=
                  fun h => hvl_ne_c (BitVec.eq_of_toNat_eq (by rw [hvl_eq, hcl_eq]; exact h))
                have hi_nkl : fkhNkl < scra.length := by rw [hla]; unfold fkhNkl; omega
                refine wp_join0
                  (fun mj => ∃ scrj, AnaClLoopInv scr mv cid skip_v (i.toNat + 1) scrj ∧
                    (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scrj ⋆ R) mj)
                  (fun _ mj h => by rw [Blocks.get_here]; exact head_wp_jump rfl rfl (hJif1 mj h))
                  fun Jif2 hJif2 => ?_
                refine scr_imm_load_wp (n := fkhNkl) rfl hi_nkl hma ?_
                refine scr_jnz_ult (fun hnkl_lt => ?_) (fun hnkl_ge => ?_)
                · let nkl := scra[fkhNkl]'hi_nkl
                  change nkl.toNat < mv.toNat at hnkl_lt
                  have hnkl_gd : nkl = scrl[fkhNkl]?.getD 0#32 := by
                    rw [← hnkla, List.getElem?_eq_getElem hi_nkl, Option.getD_some]
                  have hi_kl := scr_reg_lt_ac 8 1 (x := nkl.toNat) (by omega) (hla ▸ hfit)
                  refine scr_imm_load_wp (n := fkhNkl) rfl hi_nkl hma <|
                    scr_off_store_wp (scr_off_k_add_lt 8 hi_kl (hla ▸ hlt30)) hi_kl hma
                      fun m2 hm2 => ?_
                  have hi_nkl2 :
                      fkhNkl < (scra.set (4224 + 8 * mv.toNat + nkl.toNat) l).length := by
                    rw [List.length_set]; exact hi_nkl
                  refine scr_imm_ptr_wp (n := fkhNkl) rfl <|
                    scr_imm_load_wp (n := fkhNkl) rfl hi_nkl2 hm2 <|
                    head_wp_add rfl rfl <| scr_store_at_wp hi_nkl2 hm2 fun m3 hm3 => ?_
                  refine head_wp_jump rfl rfl (hJif2 m3 ⟨_, ?_, hm3⟩)
                  have hk3 : AnaClKeep scr mv.toNat
                      ((scra.set (4224 + 8 * mv.toNat + nkl.toNat) l).set fkhNkl
                        (((scra.set (4224 + 8 * mv.toNat + nkl.toNat) l)[fkhNkl]'hi_nkl2) +
                          1#32)) :=
                    anaClKeep_set (anaClKeep_set hka
                      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))))))
                      (Or.inr (Or.inl rfl))
                  have hget_nkl :
                      (scra.set (4224 + 8 * mv.toNat + nkl.toNat) l)[fkhNkl]'hi_nkl2 = nkl := by
                    rw [List.getElem_set_ne (by unfold fkhNkl; omega)]
                  refine anaCl_step_mark_commit hok hmv_eq (hsz_dk ▸ hi_lt) hl_dk hv_ne_nat hunmk'
                    hinvl hk3 (fun _ => trivial) fun idx hana hcid' hcov => ?_
                  have ⟨hnana', hoana_lt, hoana_eq⟩ := hanaa idx hana hcid' hcov
                  have hanal := (hinvl.sem idx hana hcid' hcov).1
                  have hna_le : (scrl[fkhNana]?.getD 0#32).toNat ≤ mv.toNat := by
                    have h1 := hanal.2.2.2.2.2.2.1
                    have hnv_l : scrl[fkhNv]? = scr[fkhNv]? :=
                      hinvl.keep.pres fkhNv (by unfold fkhNv; omega) (by decide) (by decide)
                        (by decide) (by decide)
                        (Or.inl (by unfold fkhNv; omega)) (Or.inl (by unfold fkhNv; omega))
                    rw [hnv_l, hnv_eq] at h1; omega
                  have hnkl_ge1 : 1 ≤ nkl.toNat := by rw [hnkl_gd]; exact hanal.2.2.2.2.2.2.2.1
                  refine ⟨
                    by rw [List.getElem?_set_ne (by decide),
                         List.getElem?_set_ne (by unfold fkhNres; omega)]
                       exact hnresa,
                    fun r hr => by
                      rw [List.getElem?_set_ne (by unfold fkhNkl; omega),
                        List.getElem?_set_ne (by omega)]
                      exact horesa r hr,
                    by rw [List.getElem?_set_ne (by decide),
                         List.getElem?_set_ne (by unfold fkhNana; omega)]
                       exact hnana',
                    fun ai hai => by
                      rw [List.getElem?_set_ne (by unfold fkhNkl; omega),
                        List.getElem?_set_ne (by omega)]
                      exact hoana_lt ai hai,
                    by rw [List.getElem?_set_ne (by unfold fkhNkl; omega),
                         List.getElem?_set_ne (by omega)]
                       exact hoana_eq,
                    fun u hu hne => by
                      rw [List.getElem?_set_ne (by unfold fkhNkl; omega),
                        List.getElem?_set_ne (by omega)]
                      exact hfl_nea u hu hne,
                    by rw [List.getElem?_set_ne (by unfold fkhNkl; omega),
                         List.getElem?_set_ne (by omega)]
                       exact hfl_eqa, ?_⟩
                  simp only [hvne_n, ite_false]
                  refine ⟨
                    by rw [List.getElem?_set_ne (by decide),
                         List.getElem?_set_ne (by unfold fkhOpen; omega)]
                       exact hopena,
                    Or.inl ⟨by rw [← hnkl_gd]; exact hnkl_lt, ?_, fun k hk => ?_, ?_⟩⟩
                  · rw [List.getElem?_set_self hi_nkl2, Option.getD_some, hget_nkl]
                    dsimp only [Arg.val]; change (nkl + 1#32).toNat = _
                    rw [scr_bv32_add1 (by omega), hnkl_gd]
                  · rw [List.getElem?_set_ne (by unfold fkhNkl; omega),
                      List.getElem?_set_ne (by rw [hnkl_gd]; omega)]
                    exact hokla k (by rw [← hnkl_gd] at hk; omega)
                  · rw [List.getElem?_set_ne (by unfold fkhNkl; omega), ← hnkl_gd,
                      List.getElem?_set_self hi_kl, Option.getD_some]
                · change mv.toNat ≤ (scra[fkhNkl]'hi_nkl).toNat at hnkl_ge
                  refine scr_imm_ptr_wp (n := fkhNkl) rfl <| head_wp_add rfl rfl <|
                    scr_store_at_wp hi_nkl hma fun m2 hm2 => ?_
                  refine head_wp_jump rfl rfl (hJif2 m2 ⟨_, ?_, hm2⟩)
                  refine anaCl_step_mark_commit hok hmv_eq (hsz_dk ▸ hi_lt) hl_dk hv_ne_nat hunmk'
                    hinvl (anaClKeep_set hka (Or.inr (Or.inl rfl))) (fun _ => trivial)
                    fun idx hana hcid' hcov => ?_
                  have ⟨hnana', hoana_lt, hoana_eq⟩ := hanaa idx hana hcid' hcov
                  have hnkl_gd : scra[fkhNkl]'hi_nkl = scrl[fkhNkl]?.getD 0#32 := by
                    rw [← hnkla, List.getElem?_eq_getElem hi_nkl, Option.getD_some]
                  refine ⟨by rw [List.getElem?_set_ne (by decide)]; exact hnresa,
                    fun r hr => by
                      rw [List.getElem?_set_ne (by unfold fkhNkl; omega)]; exact horesa r hr,
                    by rw [List.getElem?_set_ne (by decide)]; exact hnana',
                    fun ai hai => by
                      rw [List.getElem?_set_ne (by unfold fkhNkl; omega)]; exact hoana_lt ai hai,
                    by rw [List.getElem?_set_ne (by unfold fkhNkl; omega)]; exact hoana_eq,
                    fun u hu hne => by
                      rw [List.getElem?_set_ne (by unfold fkhNkl; omega)]; exact hfl_nea u hu hne,
                    by rw [List.getElem?_set_ne (by unfold fkhNkl; omega)]; exact hfl_eqa, ?_⟩
                  simp only [hvne_n, ite_false]
                  exact ⟨by rw [List.getElem?_set_ne (by decide)]; exact hopena,
                    Or.inr ⟨by rw [← hnkl_gd]; exact hnkl_ge,
                      by
                        rw [List.getElem?_set_self hi_nkl, Option.getD_some]
                        dsimp only [Arg.val]; change (mv + 1#32).toNat = _
                        rw [scr_bv32_add1 (by omega)]⟩⟩
            · have hi_nana : fkhNana < scrl1.length := by rw [hl1]; unfold fkhNana; omega
              refine scr_imm_load_wp (n := fkhNana) rfl hi_nana hm_f ?_
              have hnana_gd : scrl1[fkhNana]'hi_nana = scrl[fkhNana]?.getD 0#32 := by
                dsimp only [scrl1]
                rw [List.getElem_set_ne (by unfold fkhNana; omega), scr_getElem_getD]
              have hfl_eq1 :
                  (scrl1[4224 + 6 * mv.toNat + l.toNat / 2]?.getD 0#32 &&& 2#32) ≠ 0#32 := by
                dsimp only [scrl1]; rw [← hv_n, List.getElem?_set_self hi_fl, Option.getD_some,
                  or2_and2]; decide
              refine scr_jnz_ult (fun hnana_lt => ?_) (fun hnana_ge => ?_)
              · let na := scrl1[fkhNana]'hi_nana
                change na.toNat < mv.toNat at hnana_lt
                have hi_a := scr_reg_lt_ac 7 1 (x := na.toNat) (by omega) (hl1 ▸ hfit)
                refine scr_imm_load_wp (n := fkhNana) rfl hi_nana hm_f <|
                  scr_off_store_wp (scr_off_k_add_lt 7 hi_a (hl1 ▸ hlt30)) hi_a hm_f
                    fun m2 hm2 => ?_
                have hi_nana2 :
                    fkhNana < (scrl1.set (4224 + 7 * mv.toNat + na.toNat) v).length := by
                  rw [List.length_set]; exact hi_nana
                refine scr_imm_ptr_wp (n := fkhNana) rfl <|
                  scr_imm_load_wp (n := fkhNana) rfl hi_nana2 hm2 <|
                  head_wp_add rfl rfl <| scr_store_at_wp hi_nana2 hm2 fun m3 hm3 => ?_
                refine head_wp_jump rfl rfl (hJa m3 ⟨_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hm3⟩)
                · exact anaClKeep_set (anaClKeep_set hk_f
                    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))))) (Or.inl rfl)
                · rw [List.getElem?_set_ne (by decide),
                    List.getElem?_set_ne (by unfold fkhNres; omega)]
                  dsimp only [scrl1]; rw [List.getElem?_set_ne (by unfold fkhNres; omega)]
                · rw [List.getElem?_set_ne (by decide),
                    List.getElem?_set_ne (by unfold fkhOpen; omega)]
                  dsimp only [scrl1]; rw [List.getElem?_set_ne (by unfold fkhOpen; omega)]
                · rw [List.getElem?_set_ne (by decide),
                    List.getElem?_set_ne (by unfold fkhNkl; omega)]
                  dsimp only [scrl1]; rw [List.getElem?_set_ne (by unfold fkhNkl; omega)]
                · intro r hr
                  rw [List.getElem?_set_ne (by unfold fkhNana; omega),
                    List.getElem?_set_ne (by omega)]
                  dsimp only [scrl1]; rw [List.getElem?_set_ne (by omega)]
                · intro k hk
                  rw [List.getElem?_set_ne (by unfold fkhNana; omega),
                    List.getElem?_set_ne (by omega)]
                  dsimp only [scrl1]; rw [List.getElem?_set_ne (by omega)]
                · intro u hu hne
                  rw [List.getElem?_set_ne (by unfold fkhNana; omega),
                    List.getElem?_set_ne (by omega)]
                  dsimp only [scrl1]; rw [List.getElem?_set_ne (by omega)]
                · rw [List.getElem?_set_ne (by unfold fkhNana; omega),
                    List.getElem?_set_ne (by omega)]
                  exact hfl_eq1
                · intro _ _ _ _
                  have hget_na :
                      (scrl1.set (4224 + 7 * mv.toNat + na.toNat) v)[fkhNana]'hi_nana2 = na := by
                    rw [List.getElem_set_ne (by unfold fkhNana; omega)]
                  refine ⟨by
                      rw [List.getElem?_set_self hi_nana2, Option.getD_some, hget_na]
                      dsimp only [Arg.val]; change (na + 1#32).toNat = _
                      rw [scr_bv32_add1 (by omega)]; dsimp only [na]; rw [hnana_gd],
                    fun ai hai => by
                      rw [List.getElem?_set_ne (by unfold fkhNana; omega),
                        List.getElem?_set_ne (by dsimp only [na]; rw [hnana_gd]; omega)]
                      dsimp only [scrl1]; rw [List.getElem?_set_ne (by omega)],
                    by rw [List.getElem?_set_ne (by unfold fkhNana; omega), ← hnana_gd,
                      List.getElem?_set_self hi_a, Option.getD_some, hv_n]⟩
              · change mv.toNat ≤ (scrl1[fkhNana]'hi_nana).toNat at hnana_ge
                refine head_wp_jump rfl rfl (hJa m_f ⟨scrl1, hk_f,
                  by dsimp only [scrl1]; rw [List.getElem?_set_ne (by unfold fkhNres; omega)],
                  by dsimp only [scrl1]; rw [List.getElem?_set_ne (by unfold fkhOpen; omega)],
                  by dsimp only [scrl1]; rw [List.getElem?_set_ne (by unfold fkhNkl; omega)],
                  fun r _ => by dsimp only [scrl1]; rw [List.getElem?_set_ne (by omega)],
                  fun k _ => by dsimp only [scrl1]; rw [List.getElem?_set_ne (by omega)],
                  fun u _ hne => by dsimp only [scrl1]; rw [List.getElem?_set_ne (by omega)],
                  hfl_eq1, fun idx hana hcid' hcov => ?_, hm_f⟩)
                have ⟨hanal, _, _, _, _⟩ := hinvl.sem idx hana hcid' hcov
                have hlt_nv := anaCl_nana_lt_nv hinvl.keep hmv_eq hnv_eq hnv_le (by omega) hanal
                  (by rw [← hv_n]; exact hv_lt) hunmk'
                rw [hnana_gd] at hnana_ge; rw [hnv_eq] at hlt_nv; omega
          · change sz.toNat ≤ i.toNat at hi_ge
            have hi_eq : i.toNat = sz.toNat := by omega
            refine hQ scrl ml hll (fun idx hi h08 h09 h10 h12 ha hb => ?_)
              (fun idx hana hcid' hcov => ?_) hml
            · rw [hmv_eq] at ha hb; exact hinvl.keep.pres idx hi h08 h09 h10 h12 ha hb
            · rw [hmv_eq] at hcov ⊢
              have hres := hinvl.sem idx hana hcid' hcov
              rw [hi_eq, ← hsz_dk] at hres; exact hres
        · have h4210 : fkhNres < scr.length := by unfold fkhNres; omega
          refine scr_imm_load_wp (n := fkhNres) rfl h4210 hm ?_
          have hmax_o : (mv <<< (1 : Nat)).toNat = 2 * mv.toNat := scr_bv32_shl1_nat (by omega)
          refine scr_jnz_ult (fun hnres_lt => ?_) (fun _ => ?_)
          · change (scr[fkhNres]'h4210).toNat < (mv <<< (1 : Nat)).toNat at hnres_lt
            rw [hmax_o] at hnres_lt
            let nr := scr[fkhNres]'h4210
            have hi43 := scr_reg_lt_ac 43 2 hnres_lt hfit
            refine scr_imm_load_wp (n := fkhNres) rfl h4210 hm <|
              scr_off_store_wp (scr_off_k_add_lt 43 hi43 hlt30) hi43 hm fun m1 hm1 => ?_
            have h4210_1 : fkhNres < (scr.set (4224 + 43 * mv.toNat + nr.toNat) cid).length := by
              rw [List.length_set]; exact h4210
            refine scr_imm_ptr_wp (n := fkhNres) rfl <|
              scr_imm_load_wp (n := fkhNres) rfl h4210_1 hm1 <|
              head_wp_add rfl rfl <| scr_store_at_wp h4210_1 hm1 fun m2 hm2 => ?_
            have hget_nr :
                (scr.set (4224 + 43 * mv.toNat + nr.toNat) cid)[fkhNres]'h4210_1 = nr := by
              rw [List.getElem_set_ne (by unfold fkhNres; omega)]
            refine head_wp_jump rfl rfl (hJ1 m2 ⟨_, ?_, hm2⟩)
            rw [hget_nr]
            exact anaCl_init_push hok hmv_eq (scr_getElem_getD h4210 |>.symm) hnres_lt
          · refine scr_imm_ptr_wp (n := fkhNres) rfl <| head_wp_add rfl rfl <|
              scr_store_at_wp h4210 hm fun m1 hm1 => ?_
            exact head_wp_jump rfl rfl (hJ1 m1 ⟨_, anaCl_init_overflow hok hmv_eq, hm1⟩))

end LeanQbe.T.Examples.Kissat.Proofs.Definition
