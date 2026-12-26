/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proofs.Definition.Fa1Basic
public import LeanQbe.T.Examples.Kissat.Proofs.Definition.Fa2Helpers
public import LeanQbe.T.Examples.Kissat.Spec.Definition
import LeanQbe.T.Examples.Kissat.Proofs.Definition.KittenScrOff
import LeanQbe.T.Examples.Kissat.Proofs.Definition.RegBounds
import LeanQbe.T.Logic.FrameCalc.HeadRules
import LeanQbe.T.Logic.ControlComb

/-!
# Modular `FC.Head` Phases & Framed Contracts for `kissat_def_kitten_solve`
(`Proofs.Definition.Fa2SolvePhases`)

Provides:
1. Frame-parametric callee contracts (`defKitten{Backtrack,Assign,Propagate,Analyze,Solve}SpecWith`)
   with full `DefK6Inv`/`DefK6OrigPres` semantic postconditions.
2. Semantic step helpers (`dk6_inv_of_set_solve_hdr`, `dk6_inv_of_solve_bt0`,
   `dk6_origPres_of_assign_frame`, `dk6_inv_of_set_incons_lvl0`, `dk6_dec_step_ok`).
3. Call-site helpers and modular sub-WPs (`solve_unit_loop_wp`, `solve_scan_heap_wp`,
   `solve_pick_wp`) for `kissat_def_kitten_solve`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Definition

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open FC.Head
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Definition

/-! ## 1. Frame-Parametric Contracts & Canonical Bridges -/

/-- Abstract frame invariant parameterized over header pointer, header record, scratch length,
and untouched heap frame `Fr`. -/
public abbrev SolveFrame :=
  BitVec 64 → FullHdr → Nat → (Mem 64 → Prop) → Prop

/-- Semantic invariant carried across `kissat_def_kitten_solve`'s main CDCL loop. -/
@[expose] public def SolveConflSem (scr0 : List (BitVec 32)) (confl : BitVec 32)
    (scr : List (BitVec 32)) : Prop :=
  DefK6Inv scr0 →
    DefK6Inv scr ∧ DefK6OrigPres scr0 scr ∧
    (confl ≠ 0xFFFFFFFF#32 →
      confl.toNat < (scr[fkhNc]?.getD 0#32).toNat ∧
      ∀ k < dk6Sz scr confl.toNat,
        ∃ i < (scr[fkhTrlEnd]?.getD 0#32).toNat,
          (scr[4224 + 5 * (scr[fkhMaxV]?.getD 0#32).toNat + i]?.getD 0#32).toNat =
            dk6Lit scr confl.toNat k ^^^ 1)

@[expose] public def defKittenBacktrackSpecWith (P : SolveFrame) : Spec [i64, i32] [] :=
  fun (hp, target_lvl, ()) m Q _ =>
    ∃ (h : FullHdr) (scr : List (BitVec 32)) (Fr R : Mem 64 → Prop),
      let mv := (scr[fkhMaxV]?.getD 0#32).toNat
      P hp h scr.length Fr ∧ FidK6BufOk scr ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr ⋆ Fr ⋆ R) m ∧
      ∀ (scr' : List (BitVec 32)) (m' : Mem 64),
        scr'.length = scr.length →
        (∀ idx < scr.length,
          (idx < 4195 ∨ (4199 ≤ idx ∧ idx < 4202) ∨ (4203 ≤ idx ∧ idx < 4224) ∨
            (4224 + 2 * mv ≤ idx ∧ idx < 4224 + 9 * mv) ∨ 4224 + 11 * mv ≤ idx) →
          scr'[idx]? = scr[idx]?) →
        DefK6BtPost scr target_lvl scr' →
        (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr' ⋆ Fr ⋆ R) m' → Q () m'

@[expose] public def defKittenAssignSpecWith (P : SolveFrame) : Spec [i64, i32, i32] [] :=
  fun (hp, lit, rsn_cid, ()) m Q _ =>
    ∃ (h : FullHdr) (scr : List (BitVec 32)) (Fr R : Mem 64 → Prop),
      P hp h scr.length Fr ∧ FidK6BufOk scr ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr ⋆ Fr ⋆ R) m ∧
      ∀ (scr' : List (BitVec 32)) (m' : Mem 64),
        FidK6BufOk scr' →
        DefK6AssignFrame scr scr' →
        (scr[fkhNunits]?.getD 0#32).toNat ≤ (scr'[fkhNunits]?.getD 0#32).toNat →
        (DefK6AssignPre scr lit rsn_cid →
          DefK6Inv scr' ∧
          ∀ l < 2 * (scr[fkhNv]?.getD 0#32).toNat,
            scr[4224 + 9 * (scr[fkhMaxV]?.getD 0#32).toNat + l]?.getD 0#32 ≠ 0#32 →
            scr'[4224 + 9 * (scr[fkhMaxV]?.getD 0#32).toNat + l]? =
              scr[4224 + 9 * (scr[fkhMaxV]?.getD 0#32).toNat + l]?) →
        (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr' ⋆ Fr ⋆ R) m' → Q () m'

@[expose] public def defKittenPropagateSpecWith (P : SolveFrame) : Spec [i64] [i32] :=
  fun (hp, ()) m Q _ =>
    ∃ (h : FullHdr) (scr : List (BitVec 32)) (Fr R : Mem 64 → Prop),
      let mv := (scr[fkhMaxV]?.getD 0#32).toNat
      P hp h scr.length Fr ∧ FidK6BufOk scr ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr ⋆ Fr ⋆ R) m ∧
      ∀ (r : BitVec 32) (scr' : List (BitVec 32)) (m' : Mem 64),
        FidK6BufOk scr' → scr'.length = scr.length →
        (∀ i < 4193, scr'[i]? = scr[i]?) →
        scr'[fkhOrigNc]? = scr[fkhOrigNc]? →
        scr'[fkhLvl]? = scr[fkhLvl]? →
        (∀ i, 4199 ≤ i → i < 4204 → scr'[i]? = scr[i]?) →
        scr'[fkhTickLim]? = scr[fkhTickLim]? →
        scr'[fkhAcap]? = scr[fkhAcap]? →
        (∀ i, 4208 ≤ i → i < 4211 → scr'[i]? = scr[i]?) →
        (∀ i, 4212 ≤ i → i < 4224 → scr'[i]? = scr[i]?) →
        (scr[fkhNc]?.getD 0#32).toNat ≤ (scr'[fkhNc]?.getD 0#32).toNat →
        (∀ cid < (scr[fkhNc]?.getD 0#32).toNat,
          scr'[4224 + 37 * mv + cid]? = scr[4224 + 37 * mv + cid]?) →
        DefK6PropPost scr r scr' →
        (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr' ⋆ Fr ⋆ R) m' →
        Q (r, ()) m'

@[expose] public def defKittenAnalyzeSpecWith (P : SolveFrame) : Spec [i64, i32] [.bool] :=
  fun (hp, confl_cid, ()) m Q _ =>
    ∃ (h : FullHdr) (scr : List (BitVec 32)) (Fr R : Mem 64 → Prop),
      let mv := (scr[fkhMaxV]?.getD 0#32).toNat
      P hp h scr.length Fr ∧ FidK6BufOk scr ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr ⋆ Fr ⋆ R) m ∧
      ∀ (ok : Bool) (scr' : List (BitVec 32)) (m' : Mem 64),
        FidK6BufOk scr' → scr'.length = scr.length →
        (∀ i < 4193, scr'[i]? = scr[i]?) →
        scr'[fkhOrigNc]? = scr[fkhOrigNc]? →
        (scr[fkhNc]?.getD 0#32).toNat ≤ (scr'[fkhNc]?.getD 0#32).toNat →
        (∀ cid < (scr[fkhNc]?.getD 0#32).toNat,
          scr'[4224 + 37 * mv + cid]? = scr[4224 + 37 * mv + cid]?) →
        scr'[fkhIncons]? = scr[fkhIncons]? → scr'[fkhTickLim]? = scr[fkhTickLim]? →
        scr'[fkhAcap]? = scr[fkhAcap]? →
        scr'[fkhPhase]? = scr[fkhPhase]? → scr'[fkhMaxV]? = scr[fkhMaxV]? →
        scr'[fkhMaxCl]? = scr[fkhMaxCl]? → scr'[fkhMaxOrig]? = scr[fkhMaxOrig]? →
        DefK6AnaPost scr confl_cid scr' →
        (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr' ⋆ Fr ⋆ R) m' →
        Q (ok, ()) m'

@[expose] public def defKittenSolveSpecWith (P : SolveFrame) : Spec [i64, i32] [i64] :=
  fun (hp, _tick_lim, ()) m Q _ =>
    ∃ (h : FullHdr) (scr : List (BitVec 32)) (Fr R : Mem 64 → Prop),
      let mv := (scr[fkhMaxV]?.getD 0#32).toNat
      P hp h scr.length Fr ∧ FidK6BufOk scr ∧
      (scr[fkhOrigNc]?.getD 0#32).toNat ≤ (scr[fkhNc]?.getD 0#32).toNat ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr ⋆ Fr ⋆ R) m ∧
      ∀ (r : BitVec 64) (scr' : List (BitVec 32)) (fuel' : BitVec 64) (m' : Mem 64),
        let h' : FullHdr := h.set_fuel fuel'
        FidK6BufOk scr' → scr'.length = scr.length →
        (∀ i < fidK6Base, scr'[i]? = scr[i]?) →
        scr'[fkhOrigNc]? = scr[fkhOrigNc]? → scr'[fkhMaxV]? = scr[fkhMaxV]? →
        (scr[fkhOrigNc]?.getD 0#32).toNat ≤ (scr'[fkhNc]?.getD 0#32).toNat →
        (∀ cid < (scr[fkhOrigNc]?.getD 0#32).toNat,
          scr'[4224 + 37 * mv + cid]? = scr[4224 + 37 * mv + cid]?) →
        scr'[fkhNv]? = scr[fkhNv]? →
        fuel'.toNat ≤ h.fuel.toNat →
        (DefK6Inv scr →
          DefK6Inv scr' ∧ DefK6OrigPres scr scr' ∧
          (r = 20#64 → scr'[fkhIncons]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32)) →
        (Eq (h'.At hp) ⋆ array (t := i32) h.scratch_buf scr' ⋆ Fr ⋆ R) m' →
        Q (r, ()) m'

private theorem sep_r4 {A B C D : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C ⋆ D) m) : (A ⋆ B ⋆ (C ⋆ D)) m :=
  sep_assoc (A ⋆ B) C D ▸ h

private theorem sep_l4 {A B C D : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ (C ⋆ D)) m) : (A ⋆ B ⋆ C ⋆ D) m :=
  (sep_assoc (A ⋆ B) C D).symm ▸ h

public theorem backtrack_with_le_canon :
    (defKittenBacktrackSpecWith (fun _ _ _ _ => True)).Le defKittenBacktrackSpec := by
  rintro ⟨hp, tl, ⟨⟩⟩ m Q X ⟨h, scr, Fr, R, _, hok, hm, hQ⟩
  exact ⟨h, scr, Fr ⋆ R, hok, sep_r4 hm, fun scr' m' h1 h2 h3 hm' =>
    hQ scr' m' h1 h2 h3 (sep_l4 hm')⟩

public theorem assign_with_le_canon :
    (defKittenAssignSpecWith (fun _ _ _ _ => True)).Le defKittenAssignSpec := by
  rintro ⟨hp, lit, rsn, ⟨⟩⟩ m Q X ⟨h, scr, Fr, R, _, hok, hm, hQ⟩
  exact ⟨h, scr, Fr ⋆ R, hok, sep_r4 hm, fun scr' m' h1 h2 h3 h4 hm' =>
    hQ scr' m' h1 h2 h3 h4 (sep_l4 hm')⟩

public theorem propagate_with_le_canon :
    (defKittenPropagateSpecWith (fun _ _ _ _ => True)).Le defKittenPropagateSpec := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨h, scr, Fr, R, _, hok, hm, hQ⟩
  exact ⟨h, scr, Fr ⋆ R, hok, sep_r4 hm,
    fun r scr' m' h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 hm' =>
      hQ r scr' m' h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 (sep_l4 hm')⟩

public theorem analyze_with_le_canon :
    (defKittenAnalyzeSpecWith (fun _ _ _ _ => True)).Le defKittenAnalyzeSpec := by
  rintro ⟨hp, cid, ⟨⟩⟩ m Q X ⟨h, scr, Fr, R, _, hok, hm, hQ⟩
  exact ⟨h, scr, Fr ⋆ R, hok, sep_r4 hm,
    fun ok scr' m' h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 hm' =>
      hQ ok scr' m' h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 (sep_l4 hm')⟩

public theorem solve_canon_le_with :
    defKittenSolveSpec.Le (defKittenSolveSpecWith (fun _ _ _ _ => True)) := by
  rintro ⟨hp, tl, ⟨⟩⟩ m Q X ⟨h, scr, R, hok, hnc, hm, hQ⟩
  exact ⟨h, scr, emp, R, trivial, hok, hnc,
    by rw [sep_emp]; exact hm,
    fun r scr' fl' m' h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 hm' =>
      hQ r scr' fl' m' h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 (by rw [sep_emp] at hm'; exact hm')⟩

/-! ## 2. Semantic Step Helpers for `kissat_def_kitten_solve` -/

private theorem ne_hdr1 {i a : Nat} (hi : i < 4224) : 4224 + a ≠ i :=
  Nat.ne_of_gt (k_hdr_lt_kbase hi)

private theorem ne_hdr2 {i a b : Nat} (hi : i < 4224) : 4224 + a + b ≠ i :=
  (k_hdr_ne_reg hi).symm

private theorem ne_hdr3 {i a b c : Nat} (hi : i < 4224) : 4224 + a + b + c ≠ i :=
  Nat.ne_of_gt (Nat.lt_of_lt_of_le (k_hdr_lt_reg hi) (Nat.le_add_right _ _))

private theorem u32_reg (k c : Nat) {mv x : Nat} (hx : x < c * mv) (hmv : mv ≤ 8192)
    (h : 4224 + (k + c) * 8192 < 2 ^ 32 := by decide) :
    4224 + k * mv + x < 2 ^ 32 := by
  have h1 : k * mv + x < (k + c) * mv := by
    rw [Nat.add_mul]; exact Nat.add_lt_add_left hx _
  exact Nat.lt_of_lt_of_le (Nat.add_assoc 4224 (k * mv) x ▸ Nat.add_lt_add_left h1 4224)
    (Nat.le_of_lt (Nat.lt_of_le_of_lt
      (Nat.add_le_add_left (Nat.mul_le_mul_left _ hmv) 4224) h))

private theorem dk6_off_add_lt_alen {scr : List (BitVec 32)} {cid k : Nat}
    (hend : dk6End scr cid ≤ (scr[fkhAlen]?.getD 0#32).toNat) (hk : k < dk6Sz scr cid) :
    dk6Off scr cid + k < (scr[fkhAlen]?.getD 0#32).toNat :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk _) (Nat.le_trans (Nat.le_add_right _ _) hend)

private theorem dk6_set_hdr_core {scr : List (BitVec 32)} {idx : Nat} {val : BitVec 32}
    (hinv : DefK6Inv scr) (hlo : idx < 4224)
    (hmv_ne : fkhMaxV ≠ idx) (hnv_ne : fkhNv ≠ idx) (hnc_ne : fkhNc ≠ idx)
    (honc_ne : fkhOrigNc ≠ idx) (hal_ne : fkhAlen ≠ idx) (hac_ne : fkhAcap ≠ idx)
    (hnu_ne : fkhNunits ≠ idx) :
    let scr' := scr.set idx val
    FidK6BufOk scr' ∧ DefK6ClausesOk scr' ∧ DefK6UnitsOk scr' ∧
    (∃ chs, DefK6WatchesOkWith scr' chs) ∧ DefK6FlagsClean scr' ∧
    DefK6OrigPres scr scr' ∧
    (∀ c < (scr[fkhNc]?.getD 0#32).toNat,
      dk6Sz scr' c = dk6Sz scr c ∧ ∀ k, dk6Lit scr' c k = dk6Lit scr c k) := by
  intro scr'
  have hne : ∀ j, j ≠ idx → scr'[j]? = scr[j]? := fun _ h => List.getElem?_set_ne h.symm
  have hmv : scr'[fkhMaxV]? = scr[fkhMaxV]? := hne _ hmv_ne
  have hnv : scr'[fkhNv]? = scr[fkhNv]? := hne _ hnv_ne
  have hnc : scr'[fkhNc]? = scr[fkhNc]? := hne _ hnc_ne
  have honc : scr'[fkhOrigNc]? = scr[fkhOrigNc]? := hne _ honc_ne
  have hcl_eq : ∀ c < (scr[fkhNc]?.getD 0#32).toNat,
      scr'[4224 + 29 * (scr[fkhMaxV]?.getD 0#32).toNat + c]? =
        scr[4224 + 29 * (scr[fkhMaxV]?.getD 0#32).toNat + c]? ∧
      scr'[4224 + 33 * (scr[fkhMaxV]?.getD 0#32).toNat + c]? =
        scr[4224 + 33 * (scr[fkhMaxV]?.getD 0#32).toNat + c]? ∧
      scr'[4224 + 37 * (scr[fkhMaxV]?.getD 0#32).toNat + c]? =
        scr[4224 + 37 * (scr[fkhMaxV]?.getD 0#32).toNat + c]? :=
    fun _ _ => ⟨hne _ (ne_hdr2 hlo), hne _ (ne_hdr2 hlo), hne _ (ne_hdr2 hlo)⟩
  have hsz_eq : ∀ c < (scr[fkhNc]?.getD 0#32).toNat, dk6Sz scr' c = dk6Sz scr c := fun c h => by
    dsimp only [dk6Sz, dk6Meta]; rw [hmv, (hcl_eq c h).2.1]
  have hlit_eq : ∀ c < (scr[fkhNc]?.getD 0#32).toNat, ∀ k, dk6Lit scr' c k = dk6Lit scr c k :=
    fun c h k => by
      dsimp only [dk6Lit, dk6Off]; rw [hmv, (hcl_eq c h).1]
      exact congrArg (fun o => (o.getD 0#32).toNat) (hne _ (ne_hdr3 hlo))
  refine ⟨fidK6BufOk_of_pres hinv.1 List.length_set hmv hnc (hne _ hal_ne) (hne _ hac_ne)
      (fun c h => ⟨(hcl_eq c h).1, by rw [(hcl_eq c h).2.1], by rw [(hcl_eq c h).2.1],
        (hcl_eq c h).2.2⟩),
    dk6_clauses_congr hmv hnv hnc honc (hne _ hal_ne) hcl_eq
      (fun _ _ => hne _ (ne_hdr2 hlo)) hinv.2.1,
    dk6_units_congr hmv (by rw [hnc]; exact Nat.le_refl _) (hne _ hnu_ne)
      (fun _ _ => hne _ (ne_hdr2 hlo)) (fun c h => by rw [(hcl_eq c h).2.1]) hinv.2.2.1,
    let ⟨chs, hch⟩ := hinv.2.2.2.1
    ⟨chs, dk6_watches_congr hmv hnv (by rw [hnc]; exact Nat.le_refl _)
      (fun _ _ => ⟨hne _ (ne_hdr2 hlo), hne _ (ne_hdr2 hlo)⟩)
      (fun _ _ => ⟨hne _ (ne_hdr2 hlo), hne _ (ne_hdr2 hlo)⟩)
      (fun c h => ⟨hsz_eq c h, fun _ => ⟨hlit_eq c h 0, hlit_eq c h 1⟩⟩) hch⟩,
    dk6_flagsClean_congr hmv hnv (fun _ _ => by rw [hne _ (ne_hdr2 hlo)]) hinv.2.2.2.2.2,
    ⟨honc, hmv, fun c hc => by
      have hlt : c < (scr[fkhNc]?.getD 0#32).toNat := Nat.lt_of_lt_of_le hc hinv.2.1.2.1
      refine ⟨by dsimp only [dk6Aux]; rw [hmv, (hcl_eq c hlt).2.2], hsz_eq c hlt,
        fun k hk => ⟨k, by rw [hsz_eq c hlt]; exact hk, hlit_eq c hlt k⟩⟩⟩,
    fun c h => ⟨hsz_eq c h, hlit_eq c h⟩⟩

/-- Setting `fkhQsearch` (4202), `fkhTicks` (4204), or `fkhTickLim` (4205) preserves
`DefK6Inv` and `DefK6OrigPres`. -/
public theorem dk6_inv_of_set_solve_hdr {scr : List (BitVec 32)} {idx : Nat} {val : BitVec 32}
    (hidx : idx = fkhQsearch ∨ idx = fkhTicks ∨ idx = fkhTickLim)
    (hinv : DefK6Inv scr) :
    DefK6Inv (scr.set idx val) ∧ DefK6OrigPres scr (scr.set idx val) := by
  have hlo : idx < 4224 := by rcases hidx with rfl | rfl | rfl <;> decide
  have hneq : fkhMaxV ≠ idx ∧ fkhNv ≠ idx ∧ fkhNc ≠ idx ∧ fkhOrigNc ≠ idx ∧
      fkhAlen ≠ idx ∧ fkhAcap ≠ idx ∧ fkhNunits ≠ idx ∧ fkhLvl ≠ idx ∧
      fkhTrlEnd ≠ idx ∧ fkhIncons ≠ idx := by
    rcases hidx with rfl | rfl | rfl <;> decide
  have hne : ∀ j, j ≠ idx → (scr.set idx val)[j]? = scr[j]? :=
    fun _ h => List.getElem?_set_ne h.symm
  have ⟨hbuf, hcl, hun, hwa, hfl, horig, hsl⟩ :=
    dk6_set_hdr_core (val := val) hinv hlo hneq.1 hneq.2.1 hneq.2.2.1 hneq.2.2.2.1
      hneq.2.2.2.2.1 hneq.2.2.2.2.2.1 hneq.2.2.2.2.2.2.1
  have hnc : (scr.set idx val)[fkhNc]? = scr[fkhNc]? := hne _ hneq.2.2.1
  refine ⟨⟨hbuf, hcl, hun, hwa,
    dk6_trail_congr (hne _ hneq.1) (hne _ hneq.2.1) (by rw [hnc]; exact Nat.le_refl _)
      (hne _ hneq.2.2.2.2.2.2.2.1) (hne _ hneq.2.2.2.2.2.2.2.2.1) (hne _ hneq.2.2.2.2.2.2.2.2.2)
      (fun _ _ => ⟨hne _ (ne_hdr1 hlo), hne _ (ne_hdr2 hlo)⟩)
      (fun _ _ => hne _ (ne_hdr2 hlo)) (fun _ _ => hne _ (ne_hdr2 hlo))
      (fun c h => ⟨(hsl c h).1, fun j hj => ⟨j, hj, (hsl c h).2 j⟩,
        fun l ⟨m, hm, hlm⟩ =>
          ⟨m, by rw [(hsl c h).1]; exact hm, by rw [(hsl c h).2 m]; exact hlm⟩⟩)
      hinv.2.2.2.2.1, hfl⟩, horig⟩

/-- After `kissat_def_kitten_backtrack(h, 0)`, preserves `DefK6Inv`, `DefK6OrigPres`,
and sets `scr'[fkhLvl] = 0#32`. -/
private theorem dk6_inv_of_solve_bt0 {scra scrb : List (BitVec 32)}
    (hokb : FidK6BufOk scrb) (hinv : DefK6Inv scra) (_hlen : scrb.length = scra.length)
    (hpres : ∀ idx < scra.length,
      (idx < 4195 ∨ (4199 ≤ idx ∧ idx < 4202) ∨ (4203 ≤ idx ∧ idx < 4224) ∨
        (4224 + 2 * (scra[fkhMaxV]?.getD 0#32).toNat ≤ idx ∧
          idx < 4224 + 9 * (scra[fkhMaxV]?.getD 0#32).toNat) ∨
        4224 + 11 * (scra[fkhMaxV]?.getD 0#32).toNat ≤ idx) →
      scrb[idx]? = scra[idx]?)
    (hbt : DefK6BtPost scra 0#32 scrb) :
    DefK6Inv scrb ∧ DefK6OrigPres scra scrb ∧ scrb[fkhLvl]?.getD 0#32 = 0#32 := by
  have hfit := fidK6BufOk_fit hinv.1
  have hnc_le := hinv.1.2.2.2.2.1
  have hal_le := hinv.1.2.2.2.2.2.1
  have hbt' := hbt hinv.2.1 hinv.2.2.2.2.1 (Or.inl rfl)
  have hmv : scrb[fkhMaxV]? = scra[fkhMaxV]? :=
    hpres fkhMaxV (k_hdr_lt hfit rfl) (Or.inr (Or.inr (Or.inl (by decide))))
  have hnv : scrb[fkhNv]? = scra[fkhNv]? :=
    hpres fkhNv (k_hdr_lt hfit rfl) (Or.inl (by decide))
  have hnc : scrb[fkhNc]? = scra[fkhNc]? :=
    hpres fkhNc (k_hdr_lt hfit rfl) (Or.inl (by decide))
  have honc : scrb[fkhOrigNc]? = scra[fkhOrigNc]? :=
    hpres fkhOrigNc (k_hdr_lt hfit rfl) (Or.inl (by decide))
  have halen : scrb[fkhAlen]? = scra[fkhAlen]? :=
    hpres fkhAlen (k_hdr_lt hfit rfl) (Or.inr (Or.inr (Or.inl (by decide))))
  have hnu : scrb[fkhNunits]? = scra[fkhNunits]? :=
    hpres fkhNunits (k_hdr_lt hfit rfl) (Or.inr (Or.inr (Or.inl (by decide))))
  have hhi : ∀ idx < scra.length, 4224 + 11 * (scra[fkhMaxV]?.getD 0#32).toNat ≤ idx →
      scrb[idx]? = scra[idx]? :=
    fun idx hi hge => hpres idx hi (Or.inr (Or.inr (Or.inr (Or.inr hge))))
  have hcl_eq : ∀ cid < (scra[fkhNc]?.getD 0#32).toNat,
      scrb[4224 + 29 * (scra[fkhMaxV]?.getD 0#32).toNat + cid]? =
        scra[4224 + 29 * (scra[fkhMaxV]?.getD 0#32).toNat + cid]? ∧
      scrb[4224 + 33 * (scra[fkhMaxV]?.getD 0#32).toNat + cid]? =
        scra[4224 + 33 * (scra[fkhMaxV]?.getD 0#32).toNat + cid]? ∧
      scrb[4224 + 37 * (scra[fkhMaxV]?.getD 0#32).toNat + cid]? =
        scra[4224 + 37 * (scra[fkhMaxV]?.getD 0#32).toNat + cid]? := fun cid hc =>
    have hc4 := Nat.lt_of_lt_of_le hc hnc_le
    ⟨hhi _ (k_reg_lt_len 29 4 hc4 hfit rfl) (k_reg_ge_base 11 29 rfl),
     hhi _ (k_reg_lt_len 33 4 hc4 hfit rfl) (k_reg_ge_base 11 33 rfl),
     hhi _ (k_reg_lt_len 37 4 hc4 hfit rfl) (k_reg_ge_base 11 37 rfl)⟩
  have hsz_eq : ∀ cid < (scra[fkhNc]?.getD 0#32).toNat, dk6Sz scrb cid = dk6Sz scra cid :=
    fun cid h => by dsimp only [dk6Sz, dk6Meta]; rw [hmv, (hcl_eq cid h).2.1]
  have hlit_eq : ∀ cid < (scra[fkhNc]?.getD 0#32).toNat, ∀ k < dk6Sz scra cid,
      dk6Lit scrb cid k = dk6Lit scra cid k := fun cid h k hk => by
    have hka := dk6_off_add_lt_alen (hinv.2.1.2.2.1 cid h).1 hk
    dsimp only [dk6Lit, dk6Off] at hka ⊢; rw [hmv, (hcl_eq cid h).1]
    exact congrArg (fun o => (o.getD 0#32).toNat)
      (hhi _ (k_ar2_lt_len (Nat.lt_of_lt_of_le hka hal_le) hfit)
        (Nat.le_trans (k_reg_ge_base 11 47 rfl) (Nat.le_add_right _ _)))
  have hnv_le : (scra[fkhNv]?.getD 0#32).toNat ≤ (scra[fkhMaxV]?.getD 0#32).toNat := hinv.2.1.1
  refine ⟨⟨hokb,
    dk6_clauses_congr hmv hnv hnc honc halen hcl_eq
      (fun k hk => hhi _ (k_ar_lt_len (Nat.lt_of_lt_of_le hk hal_le) hfit)
        (k_reg_ge_base 11 47 rfl)) hinv.2.1,
    dk6_units_congr hmv (by rw [hnc]; exact Nat.le_refl _) hnu
      (fun ui hui => hhi _ (k_reg_lt_len 41 2 (Nat.lt_of_lt_of_le hui hinv.2.2.1.1) hfit rfl)
        (k_reg_ge_base 11 41 rfl))
      (fun cid h => by rw [(hcl_eq cid h).2.1]) hinv.2.2.1,
    let ⟨chs, hch⟩ := hinv.2.2.2.1
    ⟨chs, dk6_watches_congr hmv hnv (by rw [hnc]; exact Nat.le_refl _)
      (fun l hl =>
        have hl2 := Nat.lt_of_lt_of_le hl (n_mul2_le hnv_le)
        ⟨hhi _ (k_reg_lt_len 11 2 hl2 hfit rfl) (k_reg_ge_base 11 11 rfl),
         hhi _ (k_reg_lt_len 45 2 hl2 hfit rfl) (k_reg_ge_base 11 45 rfl)⟩)
      (fun w hw =>
        have hw8 := n_2lt8 hw hnc_le
        ⟨hhi _ (k_reg_lt_len 13 8 hw8 hfit rfl) (k_reg_ge_base 11 13 rfl),
         hhi _ (k_reg_lt_len 21 8 hw8 hfit rfl) (k_reg_ge_base 11 21 rfl)⟩)
      (fun cid h => ⟨hsz_eq cid h, fun h2 =>
        ⟨hlit_eq cid h 0 (Nat.lt_of_lt_of_le (by decide) h2),
         hlit_eq cid h 1 (Nat.lt_of_lt_of_le (by decide) h2)⟩⟩) hch⟩,
    hbt'.1,
    dk6_flagsClean_congr hmv hnv (fun v hv => by
      have hv1 := k_mul1 (Nat.lt_of_lt_of_le hv hnv_le)
      rw [hpres (4224 + 6 * (scra[fkhMaxV]?.getD 0#32).toNat + v) (k_reg_lt_len 6 1 hv1 hfit rfl)
        (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨k_reg_ge_base 2 6 rfl, k_reg_lt_base 6 1 9 hv1 rfl⟩))))]) hinv.2.2.2.2.2⟩,
    ⟨honc, hmv, fun cid hcid => by
      have hlt : cid < (scra[fkhNc]?.getD 0#32).toNat := Nat.lt_of_lt_of_le hcid hinv.2.1.2.1
      refine ⟨by dsimp only [dk6Aux]; rw [hmv, (hcl_eq cid hlt).2.2], hsz_eq cid hlt,
        fun k hk => ⟨k, by rw [hsz_eq cid hlt]; exact hk, hlit_eq cid hlt k hk⟩⟩⟩,
    hbt'.2.1⟩

/-- `DefK6AssignFrame` preserves all original clauses (`DefK6OrigPres`). -/
private theorem dk6_origPres_of_assign_frame {scra scrb : List (BitVec 32)}
    (hcl : DefK6ClausesOk scra) (hfr : DefK6AssignFrame scra scrb) :
    DefK6OrigPres scra scrb := by
  have honc : scrb[fkhOrigNc]? = scra[fkhOrigNc]? :=
    hfr.2.1 fkhOrigNc (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  have hmv : scrb[fkhMaxV]? = scra[fkhMaxV]? :=
    hfr.2.1 fkhMaxV (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  refine ⟨honc, hmv, fun cid hcid => ?_⟩
  have hlt : cid < (scra[fkhNc]?.getD 0#32).toNat := Nat.lt_of_lt_of_le hcid hcl.2.1
  have hce := hfr.2.2.2.2.2.2.2.2.1 cid hlt
  have hsz : dk6Sz scrb cid = dk6Sz scra cid := by
    dsimp only [dk6Sz, dk6Meta]; rw [hmv, hce.2.1]
  refine ⟨by dsimp only [dk6Aux]; rw [hmv, hce.2.2], hsz,
    fun k hk => ⟨k, by rw [hsz]; exact hk, ?_⟩⟩
  have hka := dk6_off_add_lt_alen (hcl.2.2.1 cid hlt).1 hk
  dsimp only [dk6Lit, dk6Off] at hka ⊢; rw [hmv, hce.1, Nat.add_assoc]
  exact congrArg (fun o => (o.getD 0#32).toNat) (hfr.2.2.2.2.2.2.2.2.2 _ hka)

/-- Recording a level-0 falsified clause `cid ≠ 0xFFFFFFFF` into `scr[fkhIncons]` preserves
`DefK6Inv`, `DefK6OrigPres`, and witnesses `scr'[fkhIncons] ≠ 0xFFFFFFFF`. -/
public theorem dk6_inv_of_set_incons_lvl0 {scr : List (BitVec 32)} {cid : BitVec 32}
    (hinv : DefK6Inv scr) (hlvl0 : scr[fkhLvl]?.getD 0#32 = 0#32)
    (hcid_ne : cid ≠ 0xFFFFFFFF#32) (hcid_lt : cid.toNat < (scr[fkhNc]?.getD 0#32).toNat)
    (hfals : ∀ k < dk6Sz scr cid.toNat,
      ∃ i < (scr[fkhTrlEnd]?.getD 0#32).toNat,
        (scr[4224 + 5 * (scr[fkhMaxV]?.getD 0#32).toNat + i]?.getD 0#32).toNat =
          dk6Lit scr cid.toNat k ^^^ 1) :
    let scr' := scr.set fkhIncons cid
    DefK6Inv scr' ∧ DefK6OrigPres scr scr' ∧
    scr'[fkhIncons]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32 := by
  intro scr'
  have hmin := fidK6BufOk_min_len hinv.1
  have hlo : fkhIncons < 4224 := by decide
  have hne : ∀ j, j ≠ fkhIncons → scr'[j]? = scr[j]? := fun _ h => List.getElem?_set_ne h.symm
  have ⟨hbuf, hcl, hun, hwa, hfl, horig, hsl⟩ :=
    dk6_set_hdr_core (val := cid) hinv hlo (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  have hinc_eq : scr'[fkhIncons]?.getD 0xFFFFFFFF#32 = cid := by
    rw [List.getElem?_set_self (Nat.lt_of_lt_of_le (by decide : fkhIncons < fidK6MinLen) hmin),
      Option.getD_some]
  have htr : DefK6TrailOk scr' := by
    have ht := hinv.2.2.2.2.1
    dsimp only [DefK6TrailOk, DefK6TrailOkAt] at ht ⊢
    rw [hne fkhMaxV (by decide), hne fkhNv (by decide), hne fkhNc (by decide),
      hne fkhLvl (by decide), hne fkhTrlEnd (by decide), hinc_eq]
    have hvar : ∀ v, scr'[4224 + v]? = scr[4224 + v]? := fun _ => hne _ (ne_hdr1 hlo)
    have hrsn : ∀ v, scr'[4224 + (scr[fkhMaxV]?.getD 0#32).toNat + v]? =
        scr[4224 + (scr[fkhMaxV]?.getD 0#32).toNat + v]? := fun _ => hne _ (ne_hdr2 hlo)
    have htrl : ∀ i, scr'[4224 + 5 * (scr[fkhMaxV]?.getD 0#32).toNat + i]? =
        scr[4224 + 5 * (scr[fkhMaxV]?.getD 0#32).toNat + i]? := fun _ => hne _ (ne_hdr2 hlo)
    have hval : ∀ l, scr'[4224 + 9 * (scr[fkhMaxV]?.getD 0#32).toNat + l]? =
        scr[4224 + 9 * (scr[fkhMaxV]?.getD 0#32).toNat + l]? := fun _ => hne _ (ne_hdr2 hlo)
    refine ⟨ht.1, ht.2.1, fun l hl => by rw [hval]; exact ht.2.2.1 l hl,
      fun l hl => by rw [hval, hval]; exact ht.2.2.2.1 l hl,
      fun l hl => by
        rw [hval]
        exact (ht.2.2.2.2.1 l hl).trans
          (exists_congr fun i => and_congr_right fun _ => by rw [htrl]),
      fun i hi => by rw [htrl, hval, hval, hvar]; exact ht.2.2.2.2.2.1 i hi,
      fun i j hij hj => by rw [htrl, htrl, hvar, hvar]; exact ht.2.2.2.2.2.2.1 i j hij hj,
      fun v hv => by rw [hval, hvar, hrsn]; exact ht.2.2.2.2.2.2.2.1 v hv,
      fun i j hji hi => by rw [htrl, htrl, hvar, hvar, hrsn]; exact ht.2.2.2.2.2.2.2.2.1 i j hji hi,
      fun i hi => by
        rw [htrl, hvar, hrsn]
        rcases ht.2.2.2.2.2.2.2.2.2.1 i hi with hdec | ⟨hrlt, ⟨k, hk, hlk⟩, hoth⟩
        · exact Or.inl hdec
        · refine Or.inr ⟨hrlt,
            ⟨k, by rw [(hsl _ hrlt).1]; exact hk, by rw [(hsl _ hrlt).2 k]; exact hlk⟩,
            fun k0 hk0 hne' => ?_⟩
          rw [(hsl _ hrlt).1] at hk0; rw [(hsl _ hrlt).2 k0] at hne' ⊢
          rcases hoth k0 hk0 hne' with ⟨j, hji, hj⟩
          exact ⟨j, hji, by rw [htrl]; exact hj⟩,
      fun _ => ⟨hcid_lt, fun k hk => ?_⟩⟩
    rw [(hsl _ hcid_lt).1] at hk; rw [(hsl _ hcid_lt).2 k]
    rcases hfals k hk with ⟨i, hi, hti⟩
    have hli_lv := (ht.2.2.2.2.2.1 i hi).2.2.2.1
    have hdv : dk6Lit scr cid.toNat k / 2 =
        (scr[4224 + 5 * (scr[fkhMaxV]?.getD 0#32).toNat + i]?.getD 0#32).toNat / 2 := by
      rw [hti, fa1_nat_xor1_div2]
    refine ⟨i, hi, by rw [htrl]; exact hti, ?_⟩
    rw [hvar, hdv]; rw [hlvl0, show (0#32 : BitVec 32).toNat = 0 from rfl] at hli_lv
    exact BitVec.eq_of_toNat_eq (Nat.eq_zero_of_le_zero hli_lv)
  exact ⟨⟨hbuf, hcl, hun, hwa, htr, hfl⟩, horig, by rw [hinc_eq]; exact hcid_ne⟩

/-- Decision-level increment step in `solvePickExpr`: establishes `DefK6AssignPre` for
`(best <<< 1) ||| ph` with reason `0xFFFFFFFF` and preserves `DefK6OrigPres`. -/
private theorem dk6_dec_step_ok {scra : List (BitVec 32)} {mv best ph lvl : BitVec 32}
    (hinv : DefK6Inv scra) (hmv : scra[fkhMaxV]?.getD 0#32 = mv)
    (hbest_lt : best.toNat < (scra[fkhNv]?.getD 0#32).toNat)
    (hunass : scra[4224 + 9 * mv.toNat + 2 * best.toNat]?.getD 0#32 = 0#32)
    (hph : ph.toNat ≤ 1) (hlvl : lvl = scra[fkhLvl]?.getD 0#32) :
    let scrb := scra.set fkhLvl (lvl + 1#32)
    let lit := (best <<< 1#32) ||| ph
    DefK6AssignPre scrb lit 0xFFFFFFFF#32 ∧ DefK6OrigPres scra scrb := by
  intro scrb lit
  have hmin := fidK6BufOk_min_len hinv.1
  have hmv_hi := fidK6BufOk_mv_hi hinv.1; rw [hmv] at hmv_hi
  have hnv_le := hinv.2.1.1; rw [hmv] at hnv_le
  have hlo : fkhLvl < 4224 := by decide
  have hne : ∀ j, j ≠ fkhLvl → scrb[j]? = scra[j]? := fun _ h => List.getElem?_set_ne h.symm
  have ⟨_, hcl, hun, hwa, hfl, horig, hsl⟩ :=
    dk6_set_hdr_core (val := lvl + 1#32) hinv hlo (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  have ht := hinv.2.2.2.2.1
  have hlvl_le_te : lvl.toNat ≤ (scra[fkhTrlEnd]?.getD 0#32).toNat := by rw [hlvl]; exact ht.2.1
  have hte_le_nv : (scra[fkhTrlEnd]?.getD 0#32).toNat ≤ (scra[fkhNv]?.getD 0#32).toNat := ht.1
  have hlvl1_n : (lvl + 1#32).toNat = lvl.toNat + 1 :=
    fa2_bv32_add1_toNat (Nat.lt_of_le_of_lt (Nat.succ_le_succ
      (Nat.le_trans hlvl_le_te (Nat.le_trans hte_le_nv (Nat.le_trans hnv_le hmv_hi)))) (by decide))
  have hlvl_b : scrb[fkhLvl]?.getD 0#32 = lvl + 1#32 := by
    rw [List.getElem?_set_self (Nat.lt_of_lt_of_le (by decide : fkhLvl < fidK6MinLen) hmin),
      Option.getD_some]
  have hlit_n : lit.toNat = 2 * best.toNat + ph.toNat := by
    have h2b : 2 * best.toNat + 1 < 2 ^ 32 :=
      Nat.lt_of_le_of_lt (Nat.succ_le_succ (Nat.mul_le_mul_left 2
        (Nat.le_trans (Nat.le_of_lt hbest_lt) (Nat.le_trans hnv_le hmv_hi)))) (by decide)
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hph with h0 | h1
    · have hp0 : ph = 0#32 := BitVec.eq_of_toNat_eq h0
      rw [h0, Nat.add_zero]; dsimp only [lit]; rw [hp0, BitVec.or_zero]
      exact fa1_bv32_shl1 (Nat.lt_of_le_of_lt (Nat.le_succ _) h2b)
    · have hp1 : ph = 1#32 := BitVec.eq_of_toNat_eq h1
      rw [h1]; dsimp only [lit]; rw [hp1]; exact fa1_bv32_shl1_or1 h2b
  have h2b_lt : 2 * best.toNat < 2 * (scra[fkhNv]?.getD 0#32).toNat :=
    Nat.mul_lt_mul_of_pos_left hbest_lt (by decide)
  have hlit_lt : lit.toNat < 2 * (scra[fkhNv]?.getD 0#32).toNat := by
    rw [hlit_n]
    have h1 : 2 * best.toNat + 2 ≤ 2 * (scra[fkhNv]?.getD 0#32).toNat := by
      have h := Nat.mul_le_mul_left 2 (Nat.succ_le_of_lt hbest_lt)
      rwa [Nat.mul_succ] at h
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.lt_succ_of_le hph) _) h1
  have hval_lit : scra[4224 + 9 * mv.toNat + lit.toNat]?.getD 0#32 = 0#32 := by
    refine Classical.byContradiction fun hne0 => ?_
    have ⟨i, hi, hdiv⟩ := (ht.2.2.2.2.1 lit.toNat hlit_lt).mp (by rw [hmv]; exact hne0)
    have hdiv_eq : lit.toNat / 2 = (2 * best.toNat) / 2 := by
      rw [hlit_n, Nat.mul_add_div (by decide : 0 < 2),
        Nat.div_eq_of_lt (Nat.lt_succ_of_le hph), Nat.add_zero,
        Nat.mul_div_right _ (by decide)]
    have hne2 := (ht.2.2.2.2.1 (2 * best.toNat) h2b_lt).mpr ⟨i, hi, hdiv.trans hdiv_eq⟩
    rw [hmv, hunass] at hne2; exact hne2 rfl
  have htr1 : DefK6TrailOkAt scrb 1 := by
    dsimp only [DefK6TrailOkAt] at ht ⊢
    rw [hne fkhMaxV (by decide), hne fkhNv (by decide), hne fkhNc (by decide),
      hlvl_b, hne fkhTrlEnd (by decide), hne fkhIncons (by decide)]
    have hvar : ∀ v, scrb[4224 + v]? = scra[4224 + v]? := fun _ => hne _ (ne_hdr1 hlo)
    have hrsn : ∀ v, scrb[4224 + (scra[fkhMaxV]?.getD 0#32).toNat + v]? =
        scra[4224 + (scra[fkhMaxV]?.getD 0#32).toNat + v]? := fun _ => hne _ (ne_hdr2 hlo)
    have htrl : ∀ i, scrb[4224 + 5 * (scra[fkhMaxV]?.getD 0#32).toNat + i]? =
        scra[4224 + 5 * (scra[fkhMaxV]?.getD 0#32).toNat + i]? := fun _ => hne _ (ne_hdr2 hlo)
    have hval : ∀ l, scrb[4224 + 9 * (scra[fkhMaxV]?.getD 0#32).toNat + l]? =
        scra[4224 + 9 * (scra[fkhMaxV]?.getD 0#32).toNat + l]? := fun _ => hne _ (ne_hdr2 hlo)
    refine ⟨ht.1, by rw [hlvl1_n]; exact Nat.add_le_add_right hlvl_le_te 1,
      fun l hl => by rw [hval]; exact ht.2.2.1 l hl,
      fun l hl => by rw [hval, hval]; exact ht.2.2.2.1 l hl,
      fun l hl => by
        rw [hval]
        exact (ht.2.2.2.2.1 l hl).trans
          (exists_congr fun i => and_congr_right fun _ => by rw [htrl]),
      fun i hi => by
        rw [htrl, hval, hval, hvar]
        have hi0 := ht.2.2.2.2.2.1 i hi
        refine ⟨hi0.1, hi0.2.1, hi0.2.2.1, ?_, hi0.2.2.2.2⟩
        rw [hlvl1_n]; exact Nat.le_trans (hlvl ▸ hi0.2.2.2.1) (Nat.le_succ _),
      fun i j hij hj => by rw [htrl, htrl, hvar, hvar]; exact ht.2.2.2.2.2.2.1 i j hij hj,
      fun v hv => by rw [hval, hvar, hrsn]; exact ht.2.2.2.2.2.2.2.1 v hv,
      fun i j hji hi => by rw [htrl, htrl, hvar, hvar, hrsn]; exact ht.2.2.2.2.2.2.2.2.1 i j hji hi,
      fun i hi => by
        rw [htrl, hvar, hrsn]
        rcases ht.2.2.2.2.2.2.2.2.2.1 i hi with hdec | ⟨hrlt, ⟨k, hk, hlk⟩, hoth⟩
        · exact Or.inl hdec
        · refine Or.inr ⟨hrlt,
            ⟨k, by rw [(hsl _ hrlt).1]; exact hk, by rw [(hsl _ hrlt).2 k]; exact hlk⟩,
            fun k0 hk0 hne' => ?_⟩
          rw [(hsl _ hrlt).1] at hk0; rw [(hsl _ hrlt).2 k0] at hne' ⊢
          rcases hoth k0 hk0 hne' with ⟨j, hji, hj⟩
          exact ⟨j, hji, by rw [htrl]; exact hj⟩,
      fun hinc => by
        have ⟨hielt, hiall⟩ := ht.2.2.2.2.2.2.2.2.2.2 hinc
        refine ⟨hielt, fun k hk => ?_⟩
        rw [(hsl _ hielt).1] at hk; rw [(hsl _ hielt).2 k]
        rcases hiall k hk with ⟨i, hi, hti, hl0⟩
        exact ⟨i, hi, by rw [htrl]; exact hti, by rw [hvar]; exact hl0⟩⟩
  refine ⟨⟨hcl, hun, hwa, hfl, by rw [ite_eq_left rfl]; exact htr1,
    by rw [hne fkhNv (by decide)]; exact hlit_lt,
    by rw [hne fkhMaxV (by decide), hmv, hne _ (ne_hdr2 hlo)]; exact hval_lit,
    Or.inl ⟨rfl, by rw [hlvl_b, hlvl1_n]; exact Nat.succ_pos _, fun i hi => by
      rw [hne fkhTrlEnd (by decide)] at hi
      rw [hne fkhMaxV (by decide), hlvl_b, hlvl1_n, hne _ (ne_hdr2 hlo), hne _ (ne_hdr1 hlo)]
      exact Nat.lt_succ_of_le (hlvl ▸ (ht.2.2.2.2.2.1 i hi).2.2.2.1)⟩⟩, horig⟩

/-! ## 3. Call-Site & Store-Step Helpers -/

public theorem solve_step_set {h : FullHdr} {hp : BitVec 64} {Fr R : Mem 64 → Prop}
    {scr0 scr pk : List (BitVec 32)} {mv nc0 idx : Nat} {val : BitVec 32} {m : Mem 64}
    (hk : FidSolveInv scr0 mv nc0 scr)
    (hlo : 4195 ≤ idx) (hhi : idx < 4224)
    (h4206 : idx ≠ fkhAlen) (h4207 : idx ≠ fkhAcap) (h4214 : idx ≠ fkhMaxV)
    (hpk : pk = scr.set idx val)
    (hm : (Eq (h.At hp) ⋆ (array (t := i32) h.scratch_buf pk ⋆ (Fr ⋆ R))) m) :
    FidSolveInv scr0 mv nc0 pk ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf pk ⋆ Fr ⋆ R) m :=
  ⟨hpk ▸ fidSolveInv_set hk idx val hlo hhi h4206 h4207 h4214,
    sep_l4 ((sep_assoc (Eq (h.At hp)) _ _).symm ▸ hm)⟩

public theorem solve_call_backtrack {Γ : Env} {P : SolveFrame} {hp : BitVec 64} {h : FullHdr}
    {Fr R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost} {scr0 scra : List (BitVec 32)}
    {ma : Mem 64} {lvl : BitVec 32} {k : Tup Val [] → Expr Val Cont [i64]}
    (hBt : Γ.Has "kissat_def_kitten_backtrack" (defKittenBacktrackSpecWith P))
    (hP : P hp h scr0.length Fr)
    (hka : FidSolveInv scr0 (scr0[fkhMaxV]?.getD 0#32).toNat
      (scr0[fkhOrigNc]?.getD 0#32).toNat scra)
    (hma : (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scra ⋆ Fr ⋆ R) ma)
    (hk : ∀ scrb mb,
      FidSolveInv scr0 (scr0[fkhMaxV]?.getD 0#32).toNat (scr0[fkhOrigNc]?.getD 0#32).toNat scrb →
      (lvl = 0#32 → DefK6Inv scra →
        DefK6Inv scrb ∧ DefK6OrigPres scra scrb ∧ scrb[fkhLvl]?.getD 0#32 = 0#32) →
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scrb ⋆ Fr ⋆ R) mb →
      wp Γ Q X (k ()) mb) :
    wp Γ Q X (Expr.call (as := [i64, i32]) (bs := []) "kissat_def_kitten_backtrack"
      (Arg.var hp, Arg.var lvl, ()) k) ma := by
  refine wp_call_of_spec _ _ (hBt _ ma _ X ?_)
  dsimp only [defKittenBacktrackSpecWith, vals, Arg.val]
  refine ⟨h, scra, Fr, R, hka.2.1.symm ▸ hP, hka.1, hma, fun scrb mb hlen hpres hbt hmb => ?_⟩
  have hkb := fidSolveInv_of_backtrack hka hlen hpres
  exact hk scrb mb hkb (fun hl0 hinv => dk6_inv_of_solve_bt0 hkb.1 hinv hlen hpres (hl0 ▸ hbt)) hmb

private theorem solve_call_assign {Γ : Env} {P : SolveFrame} {hp : BitVec 64} {h : FullHdr}
    {Fr R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost} {scr0 scra : List (BitVec 32)}
    {ma : Mem 64} {lit rsn : BitVec 32} {k : Tup Val [] → Expr Val Cont [i64]}
    (hAsgn : Γ.Has "kissat_def_kitten_assign" (defKittenAssignSpecWith P))
    (hP : P hp h scr0.length Fr)
    (hka : FidSolveInv scr0 (scr0[fkhMaxV]?.getD 0#32).toNat
      (scr0[fkhOrigNc]?.getD 0#32).toNat scra)
    (hma : (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scra ⋆ Fr ⋆ R) ma)
    (hk : ∀ scrb mb,
      FidSolveInv scr0 (scr0[fkhMaxV]?.getD 0#32).toNat (scr0[fkhOrigNc]?.getD 0#32).toNat scrb →
      DefK6AssignFrame scra scrb →
      (scra[fkhNunits]?.getD 0#32).toNat ≤ (scrb[fkhNunits]?.getD 0#32).toNat →
      (DefK6AssignPre scra lit rsn → DefK6Inv scrb ∧ DefK6OrigPres scra scrb) →
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scrb ⋆ Fr ⋆ R) mb →
      wp Γ Q X (k ()) mb) :
    wp Γ Q X (Expr.call (as := [i64, i32, i32]) (bs := []) "kissat_def_kitten_assign"
      (Arg.var hp, Arg.var lit, Arg.var rsn, ()) k) ma := by
  refine wp_call_of_spec _ _ (hAsgn _ ma _ X ?_)
  dsimp only [defKittenAssignSpecWith, vals, Arg.val]
  refine ⟨h, scra, Fr, R, hka.2.1.symm ▸ hP, hka.1, hma,
    fun scrb mb hokb hfr hnu hsem hmb => ?_⟩
  exact hk scrb mb (fidSolveInv_of_assign hka hokb hfr) hfr hnu
    (fun hpre => ⟨(hsem hpre).1, dk6_origPres_of_assign_frame hpre.1 hfr⟩) hmb

public theorem solve_call_propagate {Γ : Env} {P : SolveFrame} {hp : BitVec 64} {h : FullHdr}
    {Fr R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost} {scr0 scra : List (BitVec 32)}
    {ma : Mem 64} {k : Tup Val [i32] → Expr Val Cont [i64]}
    (hProp : Γ.Has "kissat_def_kitten_propagate" (defKittenPropagateSpecWith P))
    (hP : P hp h scr0.length Fr)
    (hka : FidSolveInv scr0 (scr0[fkhMaxV]?.getD 0#32).toNat
      (scr0[fkhOrigNc]?.getD 0#32).toNat scra)
    (hma : (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scra ⋆ Fr ⋆ R) ma)
    (hk : ∀ confl scrb mb,
      FidSolveInv scr0 (scr0[fkhMaxV]?.getD 0#32).toNat (scr0[fkhOrigNc]?.getD 0#32).toNat scrb →
      scrb[fkhLvl]? = scra[fkhLvl]? →
      DefK6PropPost scra confl scrb →
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scrb ⋆ Fr ⋆ R) mb →
      wp Γ Q X (k (confl, ())) mb) :
    wp Γ Q X (Expr.call (as := [i64]) (bs := [i32]) "kissat_def_kitten_propagate"
      (Arg.var hp, ()) k) ma := by
  refine wp_call_of_spec _ _ (hProp _ ma _ X ?_)
  dsimp only [defKittenPropagateSpecWith, vals, Arg.val]
  refine ⟨h, scra, Fr, R, hka.2.1.symm ▸ hP, hka.1, hma,
    fun confl scrb mb hokb hlen h1 h2 h3 _ _ _ _ h8 h9 h10 hpost hmb => ?_⟩
  exact hk confl scrb mb (fidSolveInv_of_propagate hka hokb hlen h1 h2 h8 h9 h10) h3 hpost hmb

public theorem solve_call_analyze {Γ : Env} {P : SolveFrame} {hp : BitVec 64} {h : FullHdr}
    {Fr R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost} {scr0 scra : List (BitVec 32)}
    {ma : Mem 64} {confl : BitVec 32} {k : Tup Val [.bool] → Expr Val Cont [i64]}
    (hAna : Γ.Has "kissat_def_kitten_analyze" (defKittenAnalyzeSpecWith P))
    (hP : P hp h scr0.length Fr)
    (hka : FidSolveInv scr0 (scr0[fkhMaxV]?.getD 0#32).toNat
      (scr0[fkhOrigNc]?.getD 0#32).toNat scra)
    (hma : (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scra ⋆ Fr ⋆ R) ma)
    (hk : ∀ ok scrb mb,
      FidSolveInv scr0 (scr0[fkhMaxV]?.getD 0#32).toNat (scr0[fkhOrigNc]?.getD 0#32).toNat scrb →
      DefK6AnaPost scra confl scrb →
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scrb ⋆ Fr ⋆ R) mb →
      wp Γ Q X (k (ok, ())) mb) :
    wp Γ Q X (Expr.call (as := [i64, i32]) (bs := [.bool]) "kissat_def_kitten_analyze"
      (Arg.var hp, Arg.var confl, ()) k) ma := by
  refine wp_call_of_spec _ _ (hAna _ ma _ X ?_)
  dsimp only [defKittenAnalyzeSpecWith, vals, Arg.val]
  refine ⟨h, scra, Fr, R, hka.2.1.symm ▸ hP, hka.1, hma,
    fun ok scrb mb hokb hlen h1 h2 h3 h4 _ _ _ _ h9 _ _ hpost hmb => ?_⟩
  exact hk ok scrb mb (fidSolveInv_of_analyze hka hokb hlen h1 h2 h3 h4 h9) hpost hmb

/-! ## 4. Sub-AST Combinators & Initial Unit-Scan Loop -/

@[reducible, expose] public noncomputable def solveScrPtr {ts : List Ty} (pScr : Val i64)
    (idx : Val i32)
    (k : Val i64 → Expr Val Cont ts) : Expr Val Cont ts :=
  Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var idx, ()) } fun p1 =>
  Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
              args := (Arg.var p1.fst, Arg.imm 4, ()) } fun p2 =>
  Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
              args := (Arg.var pScr, Arg.var p2.fst, ()) } fun p3 => k p3.fst

@[reducible, expose] public noncomputable def solveScrOffPtr {ts : List Ty} (pScr : Val i64)
    (base idx : Val i32) (k : Val i64 → Expr Val Cont ts) : Expr Val Cont ts :=
  Expr.let_ { sig := [i32, i32], code := OpCode.add i32,
              args := (Arg.var base, Arg.var idx, ()) } fun p =>
  solveScrPtr pScr p.fst k

@[reducible, expose] public noncomputable def solveScrImmPtr {ts : List Ty} (pScr : Val i64)
    (idx : BitVec 32)
    (k : Val i64 → Expr Val Cont ts) : Expr Val Cont ts :=
  Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.imm idx, ()) } fun p1 =>
  Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
              args := (Arg.var p1.fst, Arg.imm 4, ()) } fun p2 =>
  Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
              args := (Arg.var pScr, Arg.var p2.fst, ()) } fun p3 => k p3.fst

@[expose] public noncomputable def solveUnitLoopExpr (pScr hp : BitVec 64)
    (mv nv nc acap nuni : BitVec 32) (cont : Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  let o_vals2 : BitVec 32 := 4224 + 9 * mv; let o_off : BitVec 32 := 4224 + 29 * mv
  let o_uni : BitVec 32 := 4224 + 41 * mv; let o_ar : BitVec 32 := 4224 + 47 * mv
  Expr.group (sig := [[i32]]) (fun Js => Blocks.cons (fun p_47 =>
   Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ult i32 Ty.bool (by decide),
               args := (Arg.var p_47.fst, Arg.var nuni, ()) } fun p_48 =>
   Expr.jnz (Arg.var p_48.fst)
    (solveScrOffPtr pScr o_uni p_47.fst fun p_52 => Expr.load i32 (Arg.var p_52) fun ld_7 =>
     Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
      Expr.let_ { sig := [i32, i32], code := OpCode.add i32,
                  args := (Arg.var p_47.fst, Arg.imm 1, ()) } fun p =>
      Expr.jump Js.fst (Arg.var p.fst, ())) Blocks.nil) fun Js =>
     Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ult i32 Ty.bool (by decide),
                 args := (Arg.var ld_7, Arg.var nc, ()) } fun p_53 =>
     Expr.jnz (Arg.var p_53.fst)
      (solveScrOffPtr pScr o_off ld_7 fun p_57 => Expr.load i32 (Arg.var p_57) fun ld_8 =>
       Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ => Expr.jump Js.fst ())
        Blocks.nil) fun Js =>
       Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ult i32 Ty.bool (by decide),
                   args := (Arg.var ld_8, Arg.var acap, ()) } fun p_58 =>
       Expr.jnz (Arg.var p_58.fst)
        (solveScrOffPtr pScr o_ar ld_8 fun p_62 => Expr.load i32 (Arg.var p_62) fun ld_9 =>
         Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ => Expr.jump Js.fst ())
          Blocks.nil) fun Js =>
         Expr.let_ { sig := [i32, i32], code := OpCode.shl i32,
                     args := (Arg.var nv, Arg.imm 1, ()) } fun p_63 =>
         Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ult i32 Ty.bool (by decide),
                     args := (Arg.var ld_9, Arg.var p_63.fst, ()) } fun p_64 =>
         Expr.jnz (Arg.var p_64.fst)
          (solveScrOffPtr pScr o_vals2 ld_9 fun p_68 => Expr.load i32 (Arg.var p_68) fun ld_10 =>
           Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool (by decide),
                       args := (Arg.var ld_10, Arg.imm 2, ()) } fun p_69 =>
           Expr.jnz (Arg.var p_69.fst)
            (solveScrImmPtr pScr 4199 fun p => Expr.store (Arg.var ld_7) (Arg.var p)
              (Expr.ret (rs := [i64]) (Arg.imm 20, ())))
            (Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ => Expr.jump Js.fst ())
              Blocks.nil) fun Js =>
             Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool (by decide),
                         args := (Arg.var ld_10, Arg.imm 0, ()) } fun p_70 =>
             Expr.jnz (Arg.var p_70.fst)
              (Expr.call (as := [i64, i32, i32]) (bs := []) "kissat_def_kitten_assign"
                (Arg.var hp, Arg.var ld_9, Arg.var ld_7, PUnit.unit) fun _ =>
               Expr.jump Js.fst ())
              (Expr.jump Js.fst ())))
          (Expr.jump Js.fst ()))
        (Expr.jump Js.fst ()))
      (Expr.jump Js.fst ()))
    cont) Blocks.nil) fun Js => Expr.jump Js.fst (Arg.imm 0, ())

private theorem dk6_unit_step_incons {scra : List (BitVec 32)} {mv ucid off ul : BitVec 32}
    {ui : Nat} (hinv : DefK6Inv scra) (hmv : scra[fkhMaxV]?.getD 0#32 = mv)
    (hlvl0 : scra[fkhLvl]?.getD 0#32 = 0#32)
    (hui : ui < (scra[fkhNunits]?.getD 0#32).toNat)
    (hucid : ucid = scra[4224 + 41 * mv.toNat + ui]?.getD 0#32)
    (hoff : off = scra[4224 + 29 * mv.toNat + ucid.toNat]?.getD 0#32)
    (hul : ul = scra[4224 + 47 * mv.toNat + off.toNat]?.getD 0#32)
    (hul_lt : ul.toNat < 2 * (scra[fkhNv]?.getD 0#32).toNat)
    (hval2 : scra[4224 + 9 * mv.toNat + ul.toNat]?.getD 0#32 = 2#32) :
    DefK6Inv (scra.set fkhIncons ucid) ∧ DefK6OrigPres scra (scra.set fkhIncons ucid) ∧
    (scra.set fkhIncons ucid)[fkhIncons]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32 := by
  have hmv_hi := fidK6BufOk_mv_hi hinv.1; rw [hmv] at hmv_hi
  have hnc_le := hinv.1.2.2.2.2.1; rw [hmv] at hnc_le
  have ⟨hcid_lt, hsz1⟩ := hinv.2.2.1.2 ui hui
  rw [hmv, ← hucid] at hcid_lt hsz1
  have hcid_ne : ucid ≠ 0xFFFFFFFF#32 := fun h =>
    n_ne_lt_d (Nat.lt_of_lt_of_le hcid_lt (Nat.le_trans hnc_le (Nat.mul_le_mul_left 4 hmv_hi)))
      rfl (congrArg BitVec.toNat h)
  refine dk6_inv_of_set_incons_lvl0 hinv hlvl0 hcid_ne hcid_lt (fun k hk => ?_)
  have hk0 : k = 0 := Nat.lt_one_iff.mp (hsz1 ▸ hk)
  subst hk0
  have hlit0 : dk6Lit scra ucid.toNat 0 = ul.toNat := by
    dsimp only [dk6Lit, dk6Off]; rw [hmv, ← hoff, Nat.add_zero, ← hul]
  rw [hlit0]
  have ht := hinv.2.2.2.2.1
  have hval_xor : scra[4224 + 9 * mv.toNat + (ul.toNat ^^^ 1)]?.getD 0#32 = 1#32 := by
    have h := (ht.2.2.2.1 (ul.toNat ^^^ 1) (fa1_nat_xor1_lt hul_lt)).mpr
    rw [hmv, fa1_nat_xor1_inv] at h; exact h hval2
  have ⟨i, hi, hdiv⟩ := (ht.2.2.2.2.1 (ul.toNat ^^^ 1) (fa1_nat_xor1_lt hul_lt)).mp
    (by rw [hmv, hval_xor]; decide)
  have htrl1 := (ht.2.2.2.2.2.1 i hi).2.1
  rw [hmv] at htrl1 hdiv ⊢
  refine ⟨i, hi, ?_⟩
  rcases n_eq_or_xor1 hdiv with h1 | h2
  · exact h1
  · rw [fa1_nat_xor1_inv] at h2; rw [h2, hval2] at htrl1; cases htrl1

private theorem dk6_unit_step_assign_pre {scra : List (BitVec 32)} {mv ucid off ul : BitVec 32}
    {ui : Nat} (hinv : DefK6Inv scra) (hmv : scra[fkhMaxV]?.getD 0#32 = mv)
    (hui : ui < (scra[fkhNunits]?.getD 0#32).toNat)
    (hucid : ucid = scra[4224 + 41 * mv.toNat + ui]?.getD 0#32)
    (hoff : off = scra[4224 + 29 * mv.toNat + ucid.toNat]?.getD 0#32)
    (hul : ul = scra[4224 + 47 * mv.toNat + off.toNat]?.getD 0#32)
    (hul_lt : ul.toNat < 2 * (scra[fkhNv]?.getD 0#32).toNat)
    (hval0 : scra[4224 + 9 * mv.toNat + ul.toNat]?.getD 0#32 = 0#32) :
    DefK6AssignPre scra ul ucid := by
  have hmv_hi := fidK6BufOk_mv_hi hinv.1; rw [hmv] at hmv_hi
  have hnc_le := hinv.1.2.2.2.2.1; rw [hmv] at hnc_le
  have ⟨hcid_lt, hsz1⟩ := hinv.2.2.1.2 ui hui
  rw [hmv, ← hucid] at hcid_lt hsz1
  have hcid_ne : ucid ≠ 0xFFFFFFFF#32 := fun h =>
    n_ne_lt_d (Nat.lt_of_lt_of_le hcid_lt (Nat.le_trans hnc_le (Nat.mul_le_mul_left 4 hmv_hi)))
      rfl (congrArg BitVec.toNat h)
  have hlit0 : dk6Lit scra ucid.toNat 0 = ul.toNat := by
    dsimp only [dk6Lit, dk6Off]; rw [hmv, ← hoff, Nat.add_zero, ← hul]
  refine ⟨hinv.2.1, hinv.2.2.1, hinv.2.2.2.1, hinv.2.2.2.2.2,
    by rw [ite_eq_right hcid_ne]; exact hinv.2.2.2.2.1,
    hul_lt, by rw [hmv]; exact hval0,
    Or.inr ⟨hcid_ne, hcid_lt, ⟨0, hsz1 ▸ (by decide : 0 < 1), hlit0⟩, fun k hk hne => by
      have hk0 : k = 0 := Nat.lt_one_iff.mp (hsz1 ▸ hk)
      subst hk0; exact (hne hlit0).elim⟩⟩

public theorem solve_unit_loop_wp {Γ : Env} {P : SolveFrame} {hp : BitVec 64} {h : FullHdr}
    {Fr R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost} {scr0 scr_in : List (BitVec 32)}
    {mv nv nc acap nuni : BitVec 32} {m_in : Mem 64} {cont : Expr Val Cont [i64]}
    (hAsgn : Γ.Has "kissat_def_kitten_assign" (defKittenAssignSpecWith P))
    (hP : P hp h scr0.length Fr)
    (hmv_eq : scr0[fkhMaxV]?.getD 0#32 = mv) (hnv_eq : scr0[fkhNv]?.getD 0#32 = nv)
    (_hmv_lo : 256 ≤ mv.toNat) (_hmv_hi : mv.toNat ≤ 8192)
    (hnv_le : nv.toNat ≤ mv.toNat) (hnc_le : nc.toNat ≤ 4 * mv.toNat)
    (hnuni_le : nuni.toNat ≤ 2 * mv.toNat)
    (hfit : 4224 + 47 * mv.toNat + acap.toNat ≤ scr0.length)
    (hlt_cap : scr0.length < 2 ^ 30)
    (hnuni_in : nuni.toNat ≤ (scr_in[fkhNunits]?.getD 0#32).toNat)
    (hac_in : scr_in[fkhAcap]? = some acap)
    (hk_in : FidSolveInv scr0 (scr0[fkhMaxV]?.getD 0#32).toNat
      (scr0[fkhOrigNc]?.getD 0#32).toNat scr_in)
    (hsem_in : DefK6Inv scr0 →
      DefK6Inv scr_in ∧ DefK6OrigPres scr0 scr_in ∧ scr_in[fkhLvl]?.getD 0#32 = 0#32)
    (hm_in : (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr_in ⋆ Fr ⋆ R) m_in)
    (hQret : ∀ (r : BitVec 64) (scrf : List (BitVec 32)) (mf : Mem 64),
      FidSolveInv scr0 (scr0[fkhMaxV]?.getD 0#32).toNat (scr0[fkhOrigNc]?.getD 0#32).toNat scrf →
      (DefK6Inv scr0 → DefK6Inv scrf ∧ DefK6OrigPres scr0 scrf ∧
        (r = 20#64 → scrf[fkhIncons]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32)) →
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scrf ⋆ Fr ⋆ R) mf → Q (r, ()) mf)
    (hCont : ∀ (scrb : List (BitVec 32)) (mb : Mem 64),
      FidSolveInv scr0 (scr0[fkhMaxV]?.getD 0#32).toNat (scr0[fkhOrigNc]?.getD 0#32).toNat scrb →
      (DefK6Inv scr0 → DefK6Inv scrb ∧ DefK6OrigPres scr0 scrb ∧ scrb[fkhLvl]?.getD 0#32 = 0#32) →
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scrb ⋆ Fr ⋆ R) mb → wp Γ Q X cont mb) :
    wp Γ Q X (solveUnitLoopExpr h.scratch_buf hp mv nv nc acap nuni cont) m_in := by
  let UMem : List (BitVec 32) → Mem 64 → Prop := fun scr m =>
    FidSolveInv scr0 (scr0[fkhMaxV]?.getD 0#32).toNat (scr0[fkhOrigNc]?.getD 0#32).toNat scr ∧
    nuni.toNat ≤ (scr[fkhNunits]?.getD 0#32).toNat ∧ scr[fkhAcap]? = some acap ∧
    (DefK6Inv scr0 → DefK6Inv scr ∧ DefK6OrigPres scr0 scr ∧ scr[fkhLvl]?.getD 0#32 = 0#32) ∧
    (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr ⋆ Fr ⋆ R) m
  dsimp only [solveUnitLoopExpr, solveScrOffPtr, solveScrImmPtr, solveScrPtr]
  refine wp_while_state1 (α := BitVec 32 × List (BitVec 32))
    (fun st => st.1) (fun st => nuni.toNat - st.1.toNat)
    (fun st ma => st.1.toNat ≤ nuni.toNat ∧ UMem st.2 ma)
    (fun _ hL1 => head_wp_jump rfl rfl (hL1 (0#32, scr_in) m_in
      ⟨Nat.zero_le _, hk_in, hnuni_in, hac_in, hsem_in, hm_in⟩)) ?_
  rintro _ ⟨idx, scra⟩ ma ⟨hidx_le, hka, hnuna, haca, hsema, hma⟩ hL1
  dsimp only at hidx_le hka hnuna haca hsema hma hL1
  rw [Blocks.get_here]; dsimp only
  have hla : scra.length = scr0.length := hka.2.1
  have hmv_a : scra[fkhMaxV]?.getD 0#32 = mv := by rw [hka.2.2.2.2.1, hmv_eq]
  have hnv_a : scra[fkhNv]?.getD 0#32 = nv := by rw [hka.2.2.2.2.2.2.2, hnv_eq]
  refine scr_jnz_ult (fun hidx_lt => ?_) (fun _ => hCont scra ma hka hsema hma)
  have hma' : (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scra ⋆ (Fr ⋆ R)) ma := sep_r4 hma
  have hmv_hi : mv.toNat ≤ 8192 := by have := fidK6BufOk_mv_hi hka.1; rwa [hmv_a] at this
  have hidx_2m := Nat.lt_of_lt_of_le hidx_lt hnuni_le
  have hidx1 : (idx + 1#32).toNat = idx.toNat + 1 :=
    fa2_bv32_add1_toNat (n_succ_lt_u32 2 hidx_2m hmv_hi rfl)
  have hi_uni : 4224 + 41 * mv.toNat + idx.toNat < scra.length :=
    hla.symm ▸ k_reg_lt_len 41 2 hidx_2m hfit rfl
  refine scr_off_load_wp (scr_off_k_add_lt 41 (hla ▸ hi_uni) hlt_cap) hi_uni hma' ?_
  generalize huc : scra[4224 + 41 * mv.toNat + idx.toNat]'hi_uni = ucid
  refine wp_join0 (fun mb => ∃ scrb, UMem scrb mb)
    (fun _ mb ⟨scrb, hkb, hnunb, hacb, hsemb, hmb⟩ => by
      rw [Blocks.get_here]
      refine head_wp_add (va := idx) (vb := 1#32) rfl rfl ?_; dsimp only
      exact head_wp_jump rfl rfl (hL1 (idx + 1#32, scrb) mb
        (by dsimp only; rw [hidx1]; exact Nat.sub_lt_sub_left hidx_lt (Nat.lt_succ_self _))
        ⟨by dsimp only; rw [hidx1]; exact Nat.succ_le_of_lt hidx_lt,
          hkb, hnunb, hacb, hsemb, hmb⟩))
    (fun _ hJ1 => ?_)
  refine scr_jnz_ult (fun huc_lt => ?_)
    (fun _ => head_wp_jump rfl rfl (hJ1 ma ⟨scra, hka, hnuna, haca, hsema, hma⟩))
  have hi_off : 4224 + 29 * mv.toNat + ucid.toNat < scra.length :=
    hla.symm ▸ k_reg_lt_len 29 4 (Nat.lt_of_lt_of_le huc_lt hnc_le) hfit rfl
  refine scr_off_load_wp (scr_off_k_add_lt 29 (hla ▸ hi_off) hlt_cap) hi_off hma' ?_
  generalize hoff : scra[4224 + 29 * mv.toNat + ucid.toNat]'hi_off = off
  refine wp_join0 (fun mb => ∃ scrb, UMem scrb mb)
    (fun _ mb h_pack => by rw [Blocks.get_here]; exact head_wp_jump rfl rfl (hJ1 mb h_pack))
    (fun _ hJ2 => ?_)
  refine scr_jnz_ult (fun hoff_lt => ?_)
    (fun _ => head_wp_jump rfl rfl (hJ2 ma ⟨scra, hka, hnuna, haca, hsema, hma⟩))
  have hi_ar : 4224 + 47 * mv.toNat + off.toNat < scra.length :=
    hla.symm ▸ k_ar_lt_len hoff_lt hfit
  refine scr_off_load_wp (scr_off_k_add_lt 47 (hla ▸ hi_ar) hlt_cap) hi_ar hma' ?_
  generalize hul : scra[4224 + 47 * mv.toNat + off.toNat]'hi_ar = ul
  refine wp_join0 (fun mb => ∃ scrb, UMem scrb mb)
    (fun _ mb h_pack => by rw [Blocks.get_here]; exact head_wp_jump rfl rfl (hJ2 mb h_pack))
    (fun _ hJ3 => ?_)
  have h2nv : (nv <<< (1 : Nat)).toNat = 2 * nv.toNat :=
    scr_bv32_shl1_nat (n_mul_u32 2 (Nat.le_trans hnv_le hmv_hi) rfl)
  refine head_wp_shl_imm (va := nv) (c := 1) rfl rfl ?_; dsimp only
  refine scr_jnz_ult (fun hul_lt => ?_)
    (fun _ => head_wp_jump rfl rfl (hJ3 ma ⟨scra, hka, hnuna, haca, hsema, hma⟩))
  have hul_2nv : ul.toNat < 2 * nv.toNat := by rw [← h2nv]; exact hul_lt
  have hi_val : 4224 + 9 * mv.toNat + ul.toNat < scra.length :=
    hla.symm ▸ k_reg_lt_len 9 2 (Nat.lt_of_lt_of_le hul_2nv (n_mul2_le hnv_le)) hfit rfl
  refine scr_off_load_wp (scr_off_k_add_lt 9 (hla ▸ hi_val) hlt_cap) hi_val hma' ?_
  generalize huv : scra[4224 + 9 * mv.toNat + ul.toNat]'hi_val = uv
  refine scr_jnz_eq_imm (fun huv2 => ?_) (fun _ => ?_)
  · have h4199 : 4199 < scra.length := hla.symm ▸ k_hdr_lt hfit rfl
    refine scr_imm_store_wp (n := 4199) rfl h4199 hma' fun mf hmf => head_wp_ret rfl ?_
    refine hQret 20#64 (scra.set 4199 ucid) mf
      (fidSolveInv_set hka 4199 ucid (by decide) (by decide) (by decide) (by decide) (by decide))
      (fun hinv0 => ?_) (sep_l4 hmf)
    have ⟨hinva, horiga, hlvl0⟩ := hsema hinv0
    have h1 := dk6_unit_step_incons (ucid := ucid) (off := off) (ul := ul) hinva hmv_a hlvl0
      (Nat.lt_of_lt_of_le hidx_lt hnuna)
      (by rw [← huc, fa2_list_getElem?_getD_eq hi_uni])
      (by rw [← hoff, fa2_list_getElem?_getD_eq hi_off])
      (by rw [← hul, fa2_list_getElem?_getD_eq hi_ar])
      (by rw [hnv_a]; exact hul_2nv)
      (by rw [fa2_list_getElem?_getD_eq hi_val, huv]; exact huv2)
    exact ⟨h1.1, dk6_origPres_trans horiga h1.2.1, fun _ => h1.2.2⟩
  · refine wp_join0 (fun mb => ∃ scrb, UMem scrb mb)
      (fun _ mb h_pack => by rw [Blocks.get_here]; exact head_wp_jump rfl rfl (hJ3 mb h_pack))
      (fun _ hJ4 => ?_)
    refine scr_jnz_eq_imm (fun huv0 => ?_)
      (fun _ => head_wp_jump rfl rfl (hJ4 ma ⟨scra, hka, hnuna, haca, hsema, hma⟩))
    refine solve_call_assign hAsgn hP hka hma ?_
    intro scrb mb hkb hfr hnu_ab hsem_ab hmb
    have hacb : scrb[fkhAcap]? = some acap := by
      rw [hfr.2.1 fkhAcap (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide)]; exact haca
    have hlvl_eq : scrb[fkhLvl]? = scra[fkhLvl]? :=
      hfr.2.1 fkhLvl (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide)
    refine head_wp_jump rfl rfl (hJ4 mb ⟨scrb, hkb, Nat.le_trans hnuna hnu_ab, hacb,
      fun hinv0 => ?_, hmb⟩)
    have ⟨hinva, horiga, hlvl0⟩ := hsema hinv0
    have hpre := dk6_unit_step_assign_pre (ucid := ucid) (off := off) (ul := ul) hinva hmv_a
      (Nat.lt_of_lt_of_le hidx_lt hnuna)
      (by rw [← huc, fa2_list_getElem?_getD_eq hi_uni])
      (by rw [← hoff, fa2_list_getElem?_getD_eq hi_off])
      (by rw [← hul, fa2_list_getElem?_getD_eq hi_ar])
      (by rw [hnv_a]; exact hul_2nv)
      (by rw [fa2_list_getElem?_getD_eq hi_val, huv]; exact huv0)
    have ⟨hinvb, horig_ab⟩ := hsem_ab hpre
    exact ⟨hinvb, dk6_origPres_trans horiga horig_ab, by rw [hlvl_eq]; exact hlvl0⟩

/-! ## 5. Decision-Variable Picker (`solve_scan_heap_wp` & `solve_pick_wp`) -/

@[expose] public noncomputable def solveScanHeapExpr (J_exit : Cont [i32, i32, i32])
    (pScr : BitVec 64) (mv nv miss start : BitVec 32) : Expr Val Cont [i64] :=
  let o_vals : BitVec 32 := 4224 + 2 * mv; let o_vals2 : BitVec 32 := 4224 + 9 * mv
  Expr.group (sig := [[i32, i32]]) (fun Js_h => Blocks.cons (fun p =>
   Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ult i32 Ty.bool (by decide),
               args := (Arg.var p.fst, Arg.var nv, ()) } fun p_a =>
   Expr.jnz (Arg.var p_a.fst)
    (Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ult i32 Ty.bool (by decide),
                 args := (Arg.var p.snd.fst, Arg.var nv, ()) } fun p_b =>
     Expr.jnz (Arg.var p_b.fst)
      (Expr.let_ { sig := [i32, i32], code := OpCode.shl i32,
                   args := (Arg.var p.fst, Arg.imm 1, ()) } fun p_c =>
       solveScrOffPtr pScr o_vals2 p_c.fst fun p_d => Expr.load i32 (Arg.var p_d) fun ld_v =>
       Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool (by decide),
                   args := (Arg.var ld_v, Arg.imm 0, ()) } fun p_e =>
       Expr.jnz (Arg.var p_e.fst)
        (Expr.jump J_exit (Arg.var p.fst, Arg.var p.fst, Arg.var p.snd.fst, ()))
        (solveScrOffPtr pScr o_vals p.fst fun p_f => Expr.load i32 (Arg.var p_f) fun ld_nxt =>
         Expr.let_ { sig := [i32, i32], code := OpCode.add i32,
                     args := (Arg.var p.snd.fst, Arg.imm 1, ()) } fun p_g =>
         Expr.jump Js_h.fst (Arg.var ld_nxt, Arg.var p_g.fst, ())))
      (Expr.jump J_exit (Arg.var p.fst, Arg.var miss, Arg.var p.snd.fst, ())))
    (Expr.jump J_exit (Arg.var p.fst, Arg.var miss, Arg.var p.snd.fst, ())))
   Blocks.nil) fun Js => Expr.jump Js.fst (Arg.var start, Arg.imm 0, ())

@[expose] public noncomputable def solvePickExpr (J_main : Cont [i32]) (pScr hp : BitVec 64)
    (mv nv cur0 : BitVec 32) : Expr Val Cont [i64] :=
  let o_ph : BitVec 32 := 4224 + 6 * mv; let o_vals2 : BitVec 32 := 4224 + 9 * mv
  Expr.group (sig := [[i32, i32, i32]]) (fun _ => Blocks.cons (fun p_72 =>
   Expr.group (sig := [[i32, i32, i32]]) (fun _ => Blocks.cons (fun p_73 =>
    Expr.group (sig := [[i32, i32]]) (fun _ => Blocks.cons (fun p_74 =>
     Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool (by decide),
                 args := (Arg.var p_74.snd.fst, Arg.imm 4294967295, ()) } fun p_75 =>
     Expr.jnz (Arg.var p_75.fst) (Expr.ret (rs := [i64]) (Arg.imm 10, ()))
      (solveScrImmPtr pScr 4202 fun p_78 => Expr.store (Arg.var p_74.snd.fst) (Arg.var p_78)
       (solveScrOffPtr pScr o_ph p_74.snd.fst fun p_82 => Expr.load i32 (Arg.var p_82) fun ld_13 =>
        solveScrImmPtr pScr 4213 fun p_85 => Expr.load i32 (Arg.var p_85) fun ld_14 =>
        Expr.let_ { sig := [i32, i32], code := OpCode.xor i32,
                    args := (Arg.var ld_13, Arg.var ld_14, ()) } fun p_86 =>
        Expr.let_ { sig := [i32, i32], code := OpCode.and i32,
                    args := (Arg.var p_86.fst, Arg.imm 1, ()) } fun p_87 =>
        solveScrImmPtr pScr 4195 fun p_90 =>
        solveScrImmPtr pScr 4195 fun p_93 => Expr.load i32 (Arg.var p_93) fun ld =>
        Expr.let_ { sig := [i32, i32], code := OpCode.add i32,
                    args := (Arg.var ld, Arg.imm 1, ()) } fun p_94 =>
        Expr.store (Arg.var p_94.fst) (Arg.var p_90)
         (Expr.let_ { sig := [i32, i32], code := OpCode.shl i32,
                      args := (Arg.var p_74.snd.fst, Arg.imm 1, ()) } fun p_95 =>
          Expr.let_ { sig := [i32, i32], code := OpCode.or i32,
                      args := (Arg.var p_95.fst, Arg.var p_87.fst, ()) } fun p_96 =>
          Expr.call (as := [i64, i32, i32]) (bs := []) "kissat_def_kitten_assign"
            (Arg.var hp, Arg.var p_96.fst, Arg.imm 4294967295, PUnit.unit) fun _ =>
          Expr.call (as := [i64]) (bs := [i32]) "kissat_def_kitten_propagate"
            (Arg.var hp, PUnit.unit) fun p => Expr.jump J_main (Arg.var p.fst, ())))))
    Blocks.nil) fun Js =>
    Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool (by decide),
                args := (Arg.var p_73.snd.fst, Arg.imm 4294967295, ()) } fun p =>
    Expr.jnz (Arg.var p.fst)
     (Expr.group (sig := [[i32, i32]]) (fun _ => Blocks.cons (fun p =>
       Expr.jump Js.fst (Arg.var p.fst, Arg.var p.snd.fst, ())) Blocks.nil) fun Js =>
      Expr.group (sig := [[i32]]) (fun Js_3 => Blocks.cons (fun p =>
       Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ult i32 Ty.bool (by decide),
                   args := (Arg.var p.fst, Arg.var nv, ()) } fun p_74 =>
       Expr.jnz (Arg.var p_74.fst)
        (Expr.let_ { sig := [i32, i32], code := OpCode.shl i32,
                     args := (Arg.var p.fst, Arg.imm 1, ()) } fun p_75 =>
         solveScrOffPtr pScr o_vals2 p_75.fst fun p_79 => Expr.load i32 (Arg.var p_79) fun ld =>
         Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool (by decide),
                     args := (Arg.var ld, Arg.imm 0, ()) } fun p_80 =>
         Expr.jnz (Arg.var p_80.fst)
          (Expr.jump Js.fst (Arg.var p.fst, Arg.var p.fst, ()))
          (Expr.let_ { sig := [i32, i32], code := OpCode.add i32,
                       args := (Arg.var p.fst, Arg.imm 1, ()) } fun p =>
           Expr.jump Js_3.fst (Arg.var p.fst, ())))
        (Expr.jump Js.fst (Arg.var p.fst, Arg.var p_73.snd.fst, ()))) Blocks.nil) fun Js =>
      Expr.jump Js.fst (Arg.imm 0, ()))
     (Expr.jump Js.fst (Arg.var p_73.fst, Arg.var p_73.snd.fst, ())))
   Blocks.nil) fun Js =>
   Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool (by decide),
               args := (Arg.var p_72.snd.fst, Arg.imm 4294967295, ()) } fun p =>
   Expr.jnz (Arg.var p.fst)
    (solveScrImmPtr pScr 4201 fun p => Expr.load i32 (Arg.var p) fun ld_13 =>
     Expr.group (sig := [[i32, i32, i32]]) (fun _ => Blocks.cons (fun p =>
      Expr.jump Js.fst (Arg.var p.fst, Arg.var p.snd.fst, Arg.var p.snd.snd.fst, ()))
      Blocks.nil) fun Js => solveScanHeapExpr Js.fst pScr mv nv p_72.snd.fst ld_13)
    (Expr.jump Js.fst (Arg.var p_72.fst, Arg.var p_72.snd.fst, Arg.var p_72.snd.snd.fst, ())))
  Blocks.nil) fun Js => solveScanHeapExpr Js.fst pScr mv nv 4294967295 cur0

private theorem solve_scan_heap_wp {Γ : Env} {hp : BitVec 64} {h : FullHdr}
    {Fr R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost} {J_exit : Cont [i32, i32, i32]}
    {scr : List (BitVec 32)} {mv nv miss start : BitVec 32} {m_in : Mem 64}
    (hmv_hi : mv.toNat ≤ 8192) (hnv_le : nv.toNat ≤ mv.toNat)
    (hlen : 4224 + 47 * mv.toNat ≤ scr.length)
    (hm : (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr ⋆ Fr ⋆ R) m_in)
    (hmiss : miss = 4294967295#32)
    (hJ : ∀ cur best cnt,
      (best ≠ 4294967295#32 →
        best.toNat < nv.toNat ∧ scr[4224 + 9 * mv.toNat + 2 * best.toNat]?.getD 0#32 = 0#32) →
      J_exit (cur, best, cnt, ()) m_in) :
    wp Γ Q X (solveScanHeapExpr J_exit h.scratch_buf mv nv miss start) m_in := by
  have hm' : (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr ⋆ (Fr ⋆ R)) m_in := sep_r4 hm
  dsimp only [solveScanHeapExpr, solveScrOffPtr, solveScrPtr]
  refine wp_while_state_pure (ts := [i32, i32]) (α := BitVec 32 × BitVec 32)
    (fun st => (st.1, st.2, ())) (fun st => nv.toNat - st.2.toNat)
    (fun st => st.2.toNat ≤ nv.toNat)
    (fun _ hLh => head_wp_jump rfl rfl (hLh (start, 0#32) (Nat.zero_le _))) ?_
  rintro _ ⟨cur, cnt⟩ hcnt_le hLh
  dsimp only at hcnt_le hLh; rw [Blocks.get_here]; dsimp only
  refine scr_jnz_ult (fun hcur_lt => ?_)
    (fun _ => head_wp_jump rfl rfl (hJ cur miss cnt fun hn => (hn hmiss).elim))
  refine scr_jnz_ult (fun hcnt_lt => ?_)
    (fun _ => head_wp_jump rfl rfl (hJ cur miss cnt fun hn => (hn hmiss).elim))
  have hcur_mv := Nat.lt_of_lt_of_le hcur_lt hnv_le
  have h2cur_lt : 2 * cur.toNat < 2 * mv.toNat := Nat.mul_lt_mul_of_pos_left hcur_mv (by decide)
  have hsh : (cur <<< (1 : Nat)).toNat = 2 * cur.toNat :=
    scr_bv32_shl1_nat (n_mul_u32 2 (Nat.le_trans (Nat.le_of_lt hcur_mv) hmv_hi) rfl)
  refine head_wp_shl_imm (va := cur) (c := 1) rfl rfl ?_; dsimp only
  have hi_v2 : 4224 + 9 * mv.toNat + 2 * cur.toNat < scr.length :=
    k_reg_lt_len0 9 2 h2cur_lt hlen rfl
  have ho_v2 : (4224#32 + 9#32 * mv + (cur <<< (1 : Nat))).toNat =
      4224 + 9 * mv.toNat + 2 * cur.toNat := by
    rw [← hsh]; exact scr_off_k_add 9 (hsh.symm ▸ u32_reg 9 2 h2cur_lt hmv_hi)
  refine scr_off_load_wp ho_v2 hi_v2 hm' ?_
  refine scr_jnz_eq_imm
    (fun hv0 => head_wp_jump rfl rfl (hJ cur cur cnt fun _ =>
      ⟨hcur_lt, by rw [fa2_list_getElem?_getD_eq hi_v2]; exact hv0⟩))
    (fun _ => ?_)
  have hi_nxt : 4224 + 2 * mv.toNat + cur.toNat < scr.length :=
    k_reg_lt_len0 2 1 (k_mul1 hcur_mv) hlen rfl
  refine scr_off_load_wp (scr_off_k_add 2 (u32_reg 2 1 (k_mul1 hcur_mv) hmv_hi)) hi_nxt hm' ?_
  have hcnt1 : (cnt + 1#32).toNat = cnt.toNat + 1 :=
    fa2_bv32_add1_toNat (n_succ_lt_u32 1 (k_mul1 (Nat.lt_of_lt_of_le hcnt_lt hnv_le)) hmv_hi rfl)
  refine head_wp_add (va := cnt) (vb := 1#32) rfl rfl ?_; dsimp only
  exact head_wp_jump rfl rfl (hLh (_, cnt + 1#32)
    (by dsimp only; rw [hcnt1]; exact Nat.sub_lt_sub_left hcnt_lt (Nat.lt_succ_self _))
    (by dsimp only; rw [hcnt1]; exact Nat.succ_le_of_lt hcnt_lt))

public theorem solve_pick_wp {Γ : Env} {P : SolveFrame} {hp : BitVec 64} {h : FullHdr}
    {Fr R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost} {J_main : Cont [i32]}
    {scr0 scra : List (BitVec 32)} {mv nv cur0 : BitVec 32} {ma : Mem 64}
    (hAsgn : Γ.Has "kissat_def_kitten_assign" (defKittenAssignSpecWith P))
    (hProp : Γ.Has "kissat_def_kitten_propagate" (defKittenPropagateSpecWith P))
    (hP : P hp h scr0.length Fr)
    (hmv_eq : scr0[fkhMaxV]?.getD 0#32 = mv) (hnv_eq : scr0[fkhNv]?.getD 0#32 = nv)
    (hmv_lo : 256 ≤ mv.toNat) (hmv_hi : mv.toNat ≤ 8192)
    (hnv_le : nv.toNat ≤ mv.toNat)
    (hka : FidSolveInv scr0 (scr0[fkhMaxV]?.getD 0#32).toNat
      (scr0[fkhOrigNc]?.getD 0#32).toNat scra)
    (hsema : DefK6Inv scr0 → DefK6Inv scra ∧ DefK6OrigPres scr0 scra)
    (hma : (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scra ⋆ Fr ⋆ R) ma)
    (hQret : ∀ (r : BitVec 64) (scrf : List (BitVec 32)) (mf : Mem 64),
      FidSolveInv scr0 (scr0[fkhMaxV]?.getD 0#32).toNat (scr0[fkhOrigNc]?.getD 0#32).toNat scrf →
      (DefK6Inv scr0 → DefK6Inv scrf ∧ DefK6OrigPres scr0 scrf ∧
        (r = 20#64 → scrf[fkhIncons]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32)) →
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scrf ⋆ Fr ⋆ R) mf → Q (r, ()) mf)
    (hJmain : ∀ confl scrb mb,
      FidSolveInv scr0 (scr0[fkhMaxV]?.getD 0#32).toNat (scr0[fkhOrigNc]?.getD 0#32).toNat scrb →
      SolveConflSem scr0 confl scrb →
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scrb ⋆ Fr ⋆ R) mb →
      J_main (confl, ()) mb) :
    wp Γ Q X (solvePickExpr J_main h.scratch_buf hp mv nv cur0) ma := by
  have _ := hmv_lo
  have hmv_s : scra[fkhMaxV]?.getD 0#32 = mv := by rw [hka.2.2.2.2.1, hmv_eq]
  have hnv_s : scra[fkhNv]?.getD 0#32 = nv := by rw [hka.2.2.2.2.2.2.2, hnv_eq]
  have hlen_scr : 4224 + 47 * mv.toNat ≤ scra.length :=
    Nat.le_trans (Nat.le_add_right _ _) (hmv_s ▸ hka.1.2.2.1)
  have hma' : (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scra ⋆ (Fr ⋆ R)) ma := sep_r4 hma
  let PickOk : BitVec 32 → Prop := fun b =>
    b ≠ 4294967295#32 →
      b.toNat < nv.toNat ∧ scra[4224 + 9 * mv.toNat + 2 * b.toNat]?.getD 0#32 = 0#32
  dsimp only [solvePickExpr, solveScrOffPtr, solveScrImmPtr, solveScrPtr]
  refine wp_join_state_pure (ts := [i32, i32, i32]) (α := BitVec 32 × BitVec 32 × BitVec 32)
    (fun st => (st.1, st.2.1, st.2.2, ())) (fun st => PickOk st.2.1) ?_
    (fun _ hJ1 => solve_scan_heap_wp hmv_hi hnv_le hlen_scr hma rfl
      fun cur best cnt hb => hJ1 (cur, best, cnt) hb)
  rintro _ ⟨cur1, best1, cnt1⟩ hbest1
  dsimp only at hbest1; rw [Blocks.get_here]; dsimp only
  refine wp_join_state_pure (ts := [i32, i32, i32]) (α := BitVec 32 × BitVec 32 × BitVec 32)
    (fun st => (st.1, st.2.1, st.2.2, ())) (fun st => PickOk st.2.1) ?_ (fun _ hJ2 => ?_)
  · rintro _ ⟨cur2, best2, cnt2⟩ hbest2
    dsimp only at hbest2; rw [Blocks.get_here]; dsimp only
    refine wp_join_state_pure (ts := [i32, i32]) (α := BitVec 32 × BitVec 32)
      (fun st => (st.1, st.2, ())) (fun st => PickOk st.2) ?_ (fun _ hJ3 => ?_)
    · rintro _ ⟨_, best⟩ hbest
      dsimp only at hbest; rw [Blocks.get_here]; dsimp only
      refine scr_jnz_eq_imm
        (fun _ => head_wp_ret rfl (hQret 10#64 scra ma hka
          (fun hinv0 => let ⟨hi, ho⟩ := hsema hinv0; ⟨hi, ho, fun h => by cases h⟩) hma))
        (fun hbest_ne => ?_)
      have ⟨hbest_lt, hbest_un⟩ := hbest hbest_ne
      have hbest_mv := Nat.lt_of_lt_of_le hbest_lt hnv_le
      have h4202 : 4202 < scra.length := k_hdr_lt0 hlen_scr rfl
      refine scr_imm_store_wp (n := 4202) rfl h4202 hma' fun m1 hm1 => ?_
      have hi_ph : 4224 + 6 * mv.toNat + best.toNat < (scra.set 4202 best).length :=
        scr_len_set_lt (k_reg_lt_len0 6 1 (k_mul1 hbest_mv) hlen_scr rfl)
      refine scr_off_load_wp (scr_off_k_add 6 (u32_reg 6 1 (k_mul1 hbest_mv) hmv_hi)) hi_ph hm1 ?_
      have h4213 : 4213 < (scra.set 4202 best).length :=
        scr_len_set_lt (k_hdr_lt0 hlen_scr rfl)
      refine scr_imm_load_wp (n := 4213) rfl h4213 hm1 ?_
      refine head_wp_xor rfl rfl <| head_wp_and rfl rfl ?_; dsimp only
      refine scr_imm_ptr_wp (n := 4195) rfl ?_
      have h4195 : 4195 < (scra.set 4202 best).length :=
        scr_len_set_lt (k_hdr_lt0 hlen_scr rfl)
      refine scr_imm_load_wp (n := 4195) rfl h4195 hm1 ?_
      refine head_wp_add rfl rfl ?_; dsimp only
      refine scr_store_at_wp h4195 hm1 fun m2 hm2 => ?_
      refine head_wp_shl_imm (va := best) (c := 1) rfl rfl <| head_wp_or rfl rfl ?_; dsimp only
      have hka1 := fidSolveInv_set hka 4202 best (by decide) (by decide)
        (by decide) (by decide) (by decide)
      refine solve_call_assign hAsgn hP
        (fidSolveInv_set hka1 4195 _ (by decide) (by decide) (by decide) (by decide) (by decide))
        (sep_l4 hm2) ?_
      intro scrc mc hkc _ _ hsem_bc hmc
      refine solve_call_propagate hProp hP hkc hmc ?_
      intro confl scrd md hkd _ hprop_cd hmd
      refine hJmain confl scrd md hkd (fun hinv0 => ?_) hmd
      have ⟨hinva, horiga⟩ := hsema hinv0
      have ⟨hinva1, horig_a1⟩ :=
        dk6_inv_of_set_solve_hdr (idx := 4202) (val := best) (Or.inl rfl) hinva
      have hmv_a1 : (scra.set 4202 best)[fkhMaxV]?.getD 0#32 = mv := by
        rw [List.getElem?_set_ne (by decide), hmv_s]
      have hnv_a1 : (scra.set 4202 best)[fkhNv]?.getD 0#32 = nv := by
        rw [List.getElem?_set_ne (by decide), hnv_s]
      have hun_a1 : (scra.set 4202 best)[4224 + 9 * mv.toNat + 2 * best.toNat]?.getD 0#32 =
          0#32 := by
        rw [List.getElem?_set_ne (k_hdr_ne_reg_d rfl)]; exact hbest_un
      have hph_le : ((((scra.set 4202 best)[4224 + 6 * mv.toNat + best.toNat]'hi_ph ^^^
          (scra.set 4202 best)[4213]'h4213) &&& 1#32) : BitVec 32).toNat ≤ 1 := by
        rw [BitVec.toNat_and]; exact Nat.and_le_right
      have hlvl_a1 : (scra.set 4202 best)[4195]'h4195 =
          (scra.set 4202 best)[fkhLvl]?.getD 0#32 :=
        (fa2_list_getElem?_getD_eq h4195).symm
      have ⟨hpre_b, horig_12⟩ :=
        dk6_dec_step_ok hinva1 hmv_a1 (by rw [hnv_a1]; exact hbest_lt) hun_a1 hph_le hlvl_a1
      have ⟨hinvc, horig_bc⟩ := hsem_bc hpre_b
      have ⟨hinvd, horig_cd, hconfl⟩ := hprop_cd hinvc
      refine ⟨hinvd,
        dk6_origPres_trans horiga (dk6_origPres_trans horig_a1
          (dk6_origPres_trans horig_12 (dk6_origPres_trans horig_bc horig_cd))),
        by rw [horig_cd.2.1]; exact hconfl⟩
    · refine scr_jnz_eq_imm (fun hmiss => ?_)
        (fun _ => head_wp_jump rfl rfl (hJ3 (cur2, best2) hbest2))
      refine wp_join_state_pure (ts := [i32, i32]) (α := BitVec 32 × BitVec 32)
        (fun st => (st.1, st.2, ())) (fun st => PickOk st.2)
        (fun _ ⟨cur3, best3⟩ h3 => by
          rw [Blocks.get_here]; exact head_wp_jump rfl rfl (hJ3 (cur3, best3) h3))
        (fun _ hJ3i => ?_)
      refine wp_while_state_pure (ts := [i32]) (α := BitVec 32)
        (fun cur => (cur, ())) (fun cur => nv.toNat - cur.toNat)
        (fun cur => cur.toNat ≤ nv.toNat)
        (fun _ hL3 => head_wp_jump rfl rfl (hL3 0#32 (Nat.zero_le _))) ?_
      rintro _ cur hcur_le hL3
      rw [Blocks.get_here]; dsimp only
      refine scr_jnz_ult (fun hcur_lt => ?_)
        (fun _ => head_wp_jump rfl rfl (hJ3i (cur, best2) fun hn => (hn hmiss).elim))
      have hcur_mv := Nat.lt_of_lt_of_le hcur_lt hnv_le
      have h2cur_lt : 2 * cur.toNat < 2 * mv.toNat := Nat.mul_lt_mul_of_pos_left hcur_mv (by decide)
      have hsh : (cur <<< (1 : Nat)).toNat = 2 * cur.toNat :=
        scr_bv32_shl1_nat (n_mul_u32 2 (Nat.le_trans (Nat.le_of_lt hcur_mv) hmv_hi) rfl)
      refine head_wp_shl_imm (va := cur) (c := 1) rfl rfl ?_; dsimp only
      have hi_v2 : 4224 + 9 * mv.toNat + 2 * cur.toNat < scra.length :=
        k_reg_lt_len0 9 2 h2cur_lt hlen_scr rfl
      have ho_v2 : (4224#32 + 9#32 * mv + (cur <<< (1 : Nat))).toNat =
          4224 + 9 * mv.toNat + 2 * cur.toNat := by
        rw [← hsh]; exact scr_off_k_add 9 (hsh.symm ▸ u32_reg 9 2 h2cur_lt hmv_hi)
      refine scr_off_load_wp ho_v2 hi_v2 hma' ?_
      refine scr_jnz_eq_imm
        (fun hv0 => head_wp_jump rfl rfl (hJ3i (cur, cur) fun _ =>
          ⟨hcur_lt, by rw [fa2_list_getElem?_getD_eq hi_v2]; exact hv0⟩))
        (fun _ => ?_)
      have hcur1 : (cur + 1#32).toNat = cur.toNat + 1 :=
        fa2_bv32_add1_toNat (n_succ_lt_u32 1 (k_mul1 hcur_mv) hmv_hi rfl)
      refine head_wp_add (va := cur) (vb := 1#32) rfl rfl ?_; dsimp only
      exact head_wp_jump rfl rfl (hL3 (cur + 1#32)
        (by rw [hcur1]; exact Nat.sub_lt_sub_left hcur_lt (Nat.lt_succ_self _))
        (by rw [hcur1]; exact Nat.succ_le_of_lt hcur_lt))
  · refine scr_jnz_eq_imm (fun hmiss => ?_)
      (fun _ => head_wp_jump rfl rfl (hJ2 (cur1, best1, cnt1) hbest1))
    refine scr_imm_load_wp (n := 4201) rfl (k_hdr_lt0 hlen_scr rfl) hma' ?_
    refine wp_join_state_pure (ts := [i32, i32, i32]) (α := BitVec 32 × BitVec 32 × BitVec 32)
      (fun st => (st.1, st.2.1, st.2.2, ())) (fun st => PickOk st.2.1)
      (fun _ ⟨cur2, best2, cnt2⟩ h2 => by
        rw [Blocks.get_here]; exact head_wp_jump rfl rfl (hJ2 (cur2, best2, cnt2) h2))
      (fun _ hJ2i => solve_scan_heap_wp hmv_hi hnv_le hlen_scr hma hmiss
        fun cur best cnt hb => hJ2i (cur, best, cnt) hb)

end LeanQbe.T.Examples.Kissat.Proofs.Definition
