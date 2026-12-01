/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Definition.Base
public import LeanQbe.T.Examples.Kissat.Spec.Definition.kissat_def_kitten_analyze_clause
public import LeanQbe.T.Examples.Kissat.Spec.Definition.kissat_def_kitten_backtrack
public import LeanQbe.T.Examples.Kissat.Spec.Definition.kissat_def_kitten_mtf
public import LeanQbe.T.Examples.Kissat.Spec.Definition.kissat_def_kitten_watch
public import LeanQbe.T.Examples.Kissat.Spec.Definition.kissat_def_kitten_assign
public import LeanQbe.T.Examples.Kissat.Spec.Definition.kissat_def_kitten_analyze
public import LeanQbe.T.Examples.Kissat.Proofs.Definition.Fa1PropHelpers
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Definition.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Definition.Fa1Basic
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb

/-!
# Helpers for `kissat_def_kitten_analyze` — Part 1 (`Proofs.Definition.Fa1AnalyzeHelpers`)

Provides:
1. Frame-parameterized specs `defKitten{AnaCl,Backtrack,Mtf,Watch,Analyze}SpecWith`.
2. `FidAnaInv`, `FidAnaPost`, `FidK6BufOk` preservation, and callee call wrappers.
3. Commit helper `fidAnaCommitExpr` and `fidAna_commit_wp`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Definition

open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Definition

/-! ## 1. Frame-Parameterized Specs -/

@[expose] public def defKittenAnaClSpecWith (Fr : Fa1Frame) : Spec [i64, i32, i32] [] :=
  fun (hp, _cid, _skip_v, ()) m Q _ =>
    ∃ (h : FullHdr) (scr : List (BitVec 32)) (R : Mem 64 → Prop),
      let mv := (scr[fkhMaxV]?.getD 0#32).toNat
      FidK6BufOk scr ∧ Fr hp h scr.length R ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr ⋆ R) m ∧
      ∀ (scr' : List (BitVec 32)) (m' : Mem 64),
        scr'.length = scr.length →
        (∀ idx < scr.length,
          idx ≠ fkhNana → idx ≠ fkhNkl → idx ≠ fkhNres → idx ≠ fkhOpen →
          (idx < 4224 + 6 * mv ∨ 4224 + 9 * mv ≤ idx) →
          (idx < 4224 + 43 * mv ∨ 4224 + 45 * mv ≤ idx) →
          scr'[idx]? = scr[idx]?) →
        (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr' ⋆ R) m' → Q () m'

@[expose] public def fa1KittenBacktrackSpecWith (Fr : Fa1Frame) : Spec [i64, i32] [] :=
  fun (hp, _target_lvl, ()) m Q _ =>
    ∃ (h : FullHdr) (scr : List (BitVec 32)) (R : Mem 64 → Prop),
      let mv := (scr[fkhMaxV]?.getD 0#32).toNat
      FidK6BufOk scr ∧ Fr hp h scr.length R ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr ⋆ R) m ∧
      ∀ (scr' : List (BitVec 32)) (m' : Mem 64),
        scr'.length = scr.length →
        (∀ idx < scr.length,
          (idx < 4195 ∨ (4199 ≤ idx ∧ idx < 4224) ∨
            (4224 + 2 * mv ≤ idx ∧ idx < 4224 + 9 * mv) ∨ 4224 + 11 * mv ≤ idx) →
          scr'[idx]? = scr[idx]?) →
        (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr' ⋆ R) m' → Q () m'

@[expose] public def defKittenMtfSpecWith (Fr : Fa1Frame) : Spec [i64, i32] [] :=
  fun (hp, _v, ()) m Q _ =>
    ∃ (h : FullHdr) (scr : List (BitVec 32)) (R : Mem 64 → Prop),
      let mv := (scr[fkhMaxV]?.getD 0#32).toNat
      FidK6BufOk scr ∧ Fr hp h scr.length R ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr ⋆ R) m ∧
      ∀ (scr' : List (BitVec 32)) (m' : Mem 64),
        scr'.length = scr.length →
        (∀ idx < scr.length,
          (idx < 4200 ∨ (4204 ≤ idx ∧ idx < 4224 + 2 * mv) ∨ 4224 + 5 * mv ≤ idx) →
          scr'[idx]? = scr[idx]?) →
        (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr' ⋆ R) m' → Q () m'

@[expose] public def defKittenWatchSpecWith (Fr : Fa1Frame) :
    Spec [i64, i32, i32, i32, i32] [] :=
  fun (hp, _cid, _l0, _l1, _sz, ()) m Q _ =>
    ∃ (h : FullHdr) (scr : List (BitVec 32)) (R : Mem 64 → Prop),
      let mv := (scr[fkhMaxV]?.getD 0#32).toNat
      FidK6BufOk scr ∧ Fr hp h scr.length R ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr ⋆ R) m ∧
      ∀ (scr' : List (BitVec 32)) (m' : Mem 64),
        scr'.length = scr.length →
        (∀ idx < scr.length, (idx < 4224 + 11 * mv ∨ 4224 + 29 * mv ≤ idx) →
          scr'[idx]? = scr[idx]?) →
        (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr' ⋆ R) m' → Q () m'

@[expose] public def fa1KittenAnalyzeSpecWith (Fr : Fa1Frame) : Spec [i64, i32] [.bool] :=
  fun (hp, _confl_cid, ()) m Q _ =>
    ∃ (h : FullHdr) (scr : List (BitVec 32)) (R : Mem 64 → Prop),
      let mv := (scr[fkhMaxV]?.getD 0#32).toNat
      FidK6BufOk scr ∧ Fr hp h scr.length R ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr ⋆ R) m ∧
      ∀ (ok : Bool) (scr' : List (BitVec 32)) (m' : Mem 64),
        FidK6BufOk scr' → scr'.length = scr.length →
        (∀ i < 4193, scr'[i]? = scr[i]?) →
        scr'[fkhOrigNc]? = scr[fkhOrigNc]? →
        (scr[fkhNc]?.getD 0#32).toNat ≤ (scr'[fkhNc]?.getD 0#32).toNat →
        (∀ cid < (scr[fkhNc]?.getD 0#32).toNat,
          scr'[4224 + 37 * mv + cid]? = scr[4224 + 37 * mv + cid]?) →
        scr'[fkhIncons]? = scr[fkhIncons]? → scr'[fkhTickLim]? = scr[fkhTickLim]? →
        scr'[fkhAcap]? = scr[fkhAcap]? → scr'[fkhNunits]? = scr[fkhNunits]? →
        scr'[fkhPhase]? = scr[fkhPhase]? → scr'[fkhMaxV]? = scr[fkhMaxV]? →
        scr'[fkhMaxCl]? = scr[fkhMaxCl]? → scr'[fkhMaxOrig]? = scr[fkhMaxOrig]? →
        (∀ i, 4224 + 41 * mv ≤ i → i < 4224 + 43 * mv → scr'[i]? = scr[i]?) →
        (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr' ⋆ R) m' →
        Q (ok, ()) m'

public theorem defKittenAnalyzeSpec_le_with :
    defKittenAnalyzeSpec.Le (fa1KittenAnalyzeSpecWith (fun _ _ _ _ => True)) :=
  fun _ _ _ _ ⟨h, scr, R, hok, hm, hQ⟩ => ⟨h, scr, R, hok, trivial, hm, hQ⟩

/-! ## 2. `FidAnaInv`, `FidAnaPost` & Preservation Helpers -/

@[expose] public def FidAnaInv (scr0 : List (BitVec 32)) (mv : Nat) (scr : List (BitVec 32)) :
    Prop :=
  scr.length = scr0.length ∧
  (∀ i, i < 4195 → scr[i]? = scr0[i]?) ∧
  scr[4199]? = scr0[4199]? ∧
  (∀ i, 4204 ≤ i → i < 4208 → scr[i]? = scr0[i]?) ∧
  scr[4211]? = scr0[4211]? ∧
  (∀ i, 4213 ≤ i → i < 4224 → scr[i]? = scr0[i]?) ∧
  (∀ i, 4224 + 29 * mv ≤ i → i < 4224 + 43 * mv → scr[i]? = scr0[i]?)

@[expose] public def FidAnaPost (scr0 : List (BitVec 32)) (mv : Nat) (scr : List (BitVec 32)) :
    Prop :=
  scr.length = scr0.length ∧
  (∀ i, i < 4193 → scr[i]? = scr0[i]?) ∧
  scr[4194]? = scr0[4194]? ∧
  (scr0[4193]?.getD 0#32).toNat ≤ (scr[4193]?.getD 0#32).toNat ∧
  (∀ cid < (scr0[4193]?.getD 0#32).toNat,
    scr[4224 + 37 * mv + cid]? = scr0[4224 + 37 * mv + cid]?) ∧
  scr[4199]? = scr0[4199]? ∧ scr[4205]? = scr0[4205]? ∧
  scr[4207]? = scr0[4207]? ∧ scr[4211]? = scr0[4211]? ∧
  scr[4213]? = scr0[4213]? ∧ scr[4214]? = scr0[4214]? ∧
  scr[4215]? = scr0[4215]? ∧ scr[4216]? = scr0[4216]? ∧
  (∀ i, 4224 + 41 * mv ≤ i → i < 4224 + 43 * mv → scr[i]? = scr0[i]?)

public theorem fidAnaInv_refl (scr0 : List (BitVec 32)) (mv : Nat) :
    FidAnaInv scr0 mv scr0 :=
  ⟨rfl, fun _ _ => rfl, rfl, fun _ _ _ => rfl, rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩

public theorem fidAnaInv_to_post {scr0 scra : List (BitVec 32)} {mv : Nat}
    (hnc : (scr0[4193]?.getD 0#32).toNat ≤ 4 * mv)
    (hk : FidAnaInv scr0 mv scra) : FidAnaPost scr0 mv scra :=
  ⟨hk.1, fun i hi => hk.2.1 i (by omega), hk.2.1 4194 (by omega),
    by rw [hk.2.1 4193 (by omega)]; exact Nat.le_refl _,
    fun cid hcid => hk.2.2.2.2.2.2 _ (by omega) (by omega),
    hk.2.2.1, hk.2.2.2.1 4205 (by omega) (by omega),
    hk.2.2.2.1 4207 (by omega) (by omega), hk.2.2.2.2.1,
    hk.2.2.2.2.2.1 4213 (by omega) (by omega),
    hk.2.2.2.2.2.1 4214 (by omega) (by omega),
    hk.2.2.2.2.2.1 4215 (by omega) (by omega),
    hk.2.2.2.2.2.1 4216 (by omega) (by omega),
    fun i h1 h2 => hk.2.2.2.2.2.2 i (by omega) h2⟩

public theorem fidAnaInv_eq_set {scr0 scra scr' : List (BitVec 32)} {mv idx : Nat}
    {v : BitVec 32} (heq : scr' = scra.set idx v)
    (hidx : (4208 ≤ idx ∧ idx < 4211) ∨ idx = 4212 ∨
      (4224 + 6 * mv ≤ idx ∧ idx < 4224 + 9 * mv) ∨ 4224 + 45 * mv ≤ idx)
    (hk : FidAnaInv scr0 mv scra) :
    FidAnaInv scr0 mv scr' := by
  refine heq ▸ ⟨by simp [hk.1], fun i hi => ?_, ?_, fun i h1 h2 => ?_, ?_,
    fun i h1 h2 => ?_, fun i h1 h2 => ?_⟩
  · rw [List.getElem?_set_ne (by omega)]; exact hk.2.1 i hi
  · rw [List.getElem?_set_ne (by omega)]; exact hk.2.2.1
  · rw [List.getElem?_set_ne (by omega)]; exact hk.2.2.2.1 i h1 h2
  · rw [List.getElem?_set_ne (by omega)]; exact hk.2.2.2.2.1
  · rw [List.getElem?_set_ne (by omega)]; exact hk.2.2.2.2.2.1 i h1 h2
  · rw [List.getElem?_set_ne (by omega)]; exact hk.2.2.2.2.2.2 i h1 h2

public theorem fidAnaInv_bufOk {scr0 scra : List (BitVec 32)} {mv : BitVec 32}
    (hok : FidK6BufOk scr0) (_h4214 : 4214 < scr0.length) (hmv_eq : scr0[4214]?.getD 0#32 = mv)
    (_hmv_hi : mv.toNat ≤ 8192) (hk : FidAnaInv scr0 mv.toNat scra) :
    FidK6BufOk scra := by
  refine fidK6BufOk_of_pres hok hk.1 ?_ (hk.2.1 4193 (by omega))
    (hk.2.2.2.1 4206 (by omega) (by omega)) (hk.2.2.2.1 4207 (by omega) (by omega)) ?_
  · unfold fkhMaxV; exact hk.2.2.2.2.2.1 4214 (by omega) (by omega)
  · intro cid hcid
    have hnc_le := fidK6BufOk_nc_le hok
    unfold fkhNc fkhMaxV at hnc_le
    rw [hmv_eq] at hnc_le
    unfold fkhNc at hcid
    unfold fkhMaxV
    rw [hmv_eq]
    refine ⟨hk.2.2.2.2.2.2 _ (by omega) (by omega),
      by rw [hk.2.2.2.2.2.2 _ (by omega) (by omega)],
      by rw [hk.2.2.2.2.2.2 _ (by omega) (by omega)],
      hk.2.2.2.2.2.2 _ (by omega) (by omega)⟩

public theorem fidAnaInv_to_post_ok {scr0 scra : List (BitVec 32)} {mv : BitVec 32}
    (hok : FidK6BufOk scr0) (h4214 : 4214 < scr0.length) (hmv : scr0[4214]?.getD 0#32 = mv)
    (hmv_hi : mv.toNat ≤ 8192) (hk : FidAnaInv scr0 mv.toNat scra) :
    FidAnaPost scr0 mv.toNat scra ∧ FidK6BufOk scra := by
  have hnc : (scr0[4193]?.getD 0#32).toNat ≤ 4 * mv.toNat := by
    have := fidK6BufOk_nc_le hok; unfold fkhNc fkhMaxV at this; rwa [hmv] at this
  exact ⟨fidAnaInv_to_post hnc hk, fidAnaInv_bufOk hok h4214 hmv hmv_hi hk⟩

public theorem fidAnaInv_of_ana_cl {scr0 scra scrb : List (BitVec 32)} {mv : Nat}
    (hk : FidAnaInv scr0 mv scra) (h4214 : 4214 < scr0.length)
    (hmv_eq : scr0[4214]?.getD 0#32 = BitVec.ofNat 32 mv) (hmv_hi : mv ≤ 8192)
    (hlb : scrb.length = scra.length)
    (ha : ∀ idx < scra.length, idx ≠ fkhNana → idx ≠ fkhNkl → idx ≠ fkhNres → idx ≠ fkhOpen →
      (idx < 4224 + 6 * (scra[fkhMaxV]?.getD 0#32).toNat ∨
        4224 + 9 * (scra[fkhMaxV]?.getD 0#32).toNat ≤ idx) →
      (idx < 4224 + 43 * (scra[fkhMaxV]?.getD 0#32).toNat ∨
        4224 + 45 * (scra[fkhMaxV]?.getD 0#32).toNat ≤ idx) →
      scrb[idx]? = scra[idx]?) :
    FidAnaInv scr0 mv scrb := by
  have _ := h4214
  have hlen_a : scra.length = scr0.length := hk.1
  have hmva : (scra[fkhMaxV]?.getD 0#32).toNat = mv := by
    unfold fkhMaxV
    rw [hk.2.2.2.2.2.1 4214 (by omega) (by omega), hmv_eq, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega)]
  rw [hmva] at ha
  unfold fkhNana fkhNkl fkhNres fkhOpen at ha
  refine ⟨hlb.trans hlen_a, fun i hi => ?_, ?_, fun i h1 h2 => ?_, ?_,
    fun i h1 h2 => ?_, fun i h1 h2 => ?_⟩
  · rw [ha i (by omega) (by omega) (by omega) (by omega) (by omega) (Or.inl (by omega))
      (Or.inl (by omega))]; exact hk.2.1 i hi
  · rw [ha 4199 (by omega) (by omega) (by omega) (by omega) (by omega) (Or.inl (by omega))
      (Or.inl (by omega))]; exact hk.2.2.1
  · rw [ha i (by omega) (by omega) (by omega) (by omega) (by omega) (Or.inl (by omega))
      (Or.inl (by omega))]; exact hk.2.2.2.1 i h1 h2
  · rw [ha 4211 (by omega) (by omega) (by omega) (by omega) (by omega) (Or.inl (by omega))
      (Or.inl (by omega))]; exact hk.2.2.2.2.1
  · by_cases hi : i < scra.length
    · rw [ha i hi (by omega) (by omega) (by omega) (by omega) (Or.inl (by omega))
        (Or.inl (by omega))]; exact hk.2.2.2.2.2.1 i h1 h2
    · rw [List.getElem?_eq_none (by omega), ← hk.2.2.2.2.2.1 i h1 h2,
        List.getElem?_eq_none (by omega)]
  · by_cases hi : i < scra.length
    · rw [ha i hi (by omega) (by omega) (by omega) (by omega) (Or.inr (by omega))
        (Or.inl (by omega))]; exact hk.2.2.2.2.2.2 i h1 h2
    · rw [List.getElem?_eq_none (by omega), ← hk.2.2.2.2.2.2 i h1 h2,
        List.getElem?_eq_none (by omega)]

public theorem fidAnaInv_of_backtrack {scr0 scra scrb : List (BitVec 32)} {mv : Nat}
    (hk : FidAnaInv scr0 mv scra) (h4214 : 4214 < scr0.length)
    (hmv_eq : scr0[4214]?.getD 0#32 = BitVec.ofNat 32 mv) (hmv_hi : mv ≤ 8192)
    (hlb : scrb.length = scra.length)
    (hb : ∀ idx < scra.length,
      (idx < 4195 ∨ (4199 ≤ idx ∧ idx < 4224) ∨
        (4224 + 2 * (scra[fkhMaxV]?.getD 0#32).toNat ≤ idx ∧
          idx < 4224 + 9 * (scra[fkhMaxV]?.getD 0#32).toNat) ∨
        4224 + 11 * (scra[fkhMaxV]?.getD 0#32).toNat ≤ idx) → scrb[idx]? = scra[idx]?) :
    FidAnaInv scr0 mv scrb := by
  have _ := h4214
  have hlen_a : scra.length = scr0.length := hk.1
  have hmva : (scra[fkhMaxV]?.getD 0#32).toNat = mv := by
    unfold fkhMaxV
    rw [hk.2.2.2.2.2.1 4214 (by omega) (by omega), hmv_eq, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega)]
  rw [hmva] at hb
  refine ⟨hlb.trans hlen_a, fun i hi => ?_, ?_, fun i h1 h2 => ?_, ?_,
    fun i h1 h2 => ?_, fun i h1 h2 => ?_⟩
  · rw [hb i (by omega) (Or.inl hi)]; exact hk.2.1 i hi
  · rw [hb 4199 (by omega) (Or.inr (Or.inl ⟨by omega, by omega⟩))]; exact hk.2.2.1
  · rw [hb i (by omega) (Or.inr (Or.inl ⟨by omega, by omega⟩))]; exact hk.2.2.2.1 i h1 h2
  · rw [hb 4211 (by omega) (Or.inr (Or.inl ⟨by omega, by omega⟩))]; exact hk.2.2.2.2.1
  · by_cases hi : i < scra.length
    · rw [hb i hi (Or.inr (Or.inl ⟨by omega, by omega⟩))]; exact hk.2.2.2.2.2.1 i h1 h2
    · rw [List.getElem?_eq_none (by omega), ← hk.2.2.2.2.2.1 i h1 h2,
        List.getElem?_eq_none (by omega)]
  · by_cases hi : i < scra.length
    · rw [hb i hi (Or.inr (Or.inr (Or.inr (by omega))))]; exact hk.2.2.2.2.2.2 i h1 h2
    · rw [List.getElem?_eq_none (by omega), ← hk.2.2.2.2.2.2 i h1 h2,
        List.getElem?_eq_none (by omega)]

public theorem fidAnaInv_of_mtf {scr0 scra scrb : List (BitVec 32)} {mv : Nat}
    (hk : FidAnaInv scr0 mv scra) (h4214 : 4214 < scr0.length)
    (hmv_eq : scr0[4214]?.getD 0#32 = BitVec.ofNat 32 mv) (hmv_hi : mv ≤ 8192)
    (hlb : scrb.length = scra.length)
    (hm : ∀ idx < scra.length,
      (idx < 4200 ∨ (4204 ≤ idx ∧ idx < 4224 + 2 * (scra[fkhMaxV]?.getD 0#32).toNat) ∨
        4224 + 5 * (scra[fkhMaxV]?.getD 0#32).toNat ≤ idx) → scrb[idx]? = scra[idx]?) :
    FidAnaInv scr0 mv scrb := by
  have _ := h4214
  have hlen_a : scra.length = scr0.length := hk.1
  have hmva : (scra[fkhMaxV]?.getD 0#32).toNat = mv := by
    unfold fkhMaxV
    rw [hk.2.2.2.2.2.1 4214 (by omega) (by omega), hmv_eq, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega)]
  rw [hmva] at hm
  refine ⟨hlb.trans hlen_a, fun i hi => ?_, ?_, fun i h1 h2 => ?_, ?_,
    fun i h1 h2 => ?_, fun i h1 h2 => ?_⟩
  · rw [hm i (by omega) (Or.inl (by omega))]; exact hk.2.1 i hi
  · rw [hm 4199 (by omega) (Or.inl (by omega))]; exact hk.2.2.1
  · rw [hm i (by omega) (Or.inr (Or.inl ⟨by omega, by omega⟩))]; exact hk.2.2.2.1 i h1 h2
  · rw [hm 4211 (by omega) (Or.inr (Or.inl ⟨by omega, by omega⟩))]; exact hk.2.2.2.2.1
  · by_cases hi : i < scra.length
    · rw [hm i hi (Or.inr (Or.inl ⟨by omega, by omega⟩))]; exact hk.2.2.2.2.2.1 i h1 h2
    · rw [List.getElem?_eq_none (by omega), ← hk.2.2.2.2.2.1 i h1 h2,
        List.getElem?_eq_none (by omega)]
  · by_cases hi : i < scra.length
    · rw [hm i hi (Or.inr (Or.inr (by omega)))]; exact hk.2.2.2.2.2.2 i h1 h2
    · rw [List.getElem?_eq_none (by omega), ← hk.2.2.2.2.2.2 i h1 h2,
        List.getElem?_eq_none (by omega)]

public theorem fidAnaPost_of_watch {scr0 scra scrb : List (BitVec 32)} {mv : Nat}
    (hp : FidAnaPost scr0 mv scra) (hok : FidK6BufOk scra)
    (h4214 : 4214 < scr0.length) (hbge : 4224 + 45 * mv ≤ scr0.length)
    (hmv_eq : scr0[4214]?.getD 0#32 = BitVec.ofNat 32 mv)
    (_hmv_hi : mv ≤ 8192) (hlb : scrb.length = scra.length)
    (hw : ∀ idx < scra.length,
      (idx < 4224 + 11 * (scra[fkhMaxV]?.getD 0#32).toNat ∨
        4224 + 29 * (scra[fkhMaxV]?.getD 0#32).toNat ≤ idx) → scrb[idx]? = scra[idx]?) :
    FidAnaPost scr0 mv scrb ∧ FidK6BufOk scrb := by
  have _ := h4214
  have hla : scra.length = scr0.length := hp.1
  have hmva : (scra[fkhMaxV]?.getD 0#32).toNat = mv := by
    unfold fkhMaxV
    rw [hp.2.2.2.2.2.2.2.2.2.2.1, hmv_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [hmva] at hw
  have h1 : FidAnaPost scr0 mv scrb :=
    ⟨hlb.trans hla,
      fun i hi => by rw [hw i (by omega) (Or.inl (by omega))]; exact hp.2.1 i hi,
      by rw [hw 4194 (by omega) (Or.inl (by omega))]; exact hp.2.2.1,
      by rw [hw 4193 (by omega) (Or.inl (by omega))]; exact hp.2.2.2.1,
      fun cid hcid => by
        by_cases hlt : 4224 + 37 * mv + cid < scra.length
        · rw [hw _ hlt (Or.inr (by omega))]; exact hp.2.2.2.2.1 cid hcid
        · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)],
      by rw [hw 4199 (by omega) (Or.inl (by omega))]; exact hp.2.2.2.2.2.1,
      by rw [hw 4205 (by omega) (Or.inl (by omega))]; exact hp.2.2.2.2.2.2.1,
      by rw [hw 4207 (by omega) (Or.inl (by omega))]; exact hp.2.2.2.2.2.2.2.1,
      by rw [hw 4211 (by omega) (Or.inl (by omega))]; exact hp.2.2.2.2.2.2.2.2.1,
      by rw [hw 4213 (by omega) (Or.inl (by omega))]; exact hp.2.2.2.2.2.2.2.2.2.1,
      by rw [hw 4214 (by omega) (Or.inl (by omega))]; exact hp.2.2.2.2.2.2.2.2.2.2.1,
      by rw [hw 4215 (by omega) (Or.inl (by omega))]; exact hp.2.2.2.2.2.2.2.2.2.2.2.1,
      by rw [hw 4216 (by omega) (Or.inl (by omega))]; exact hp.2.2.2.2.2.2.2.2.2.2.2.2.1,
      fun i h1 h2 => by
        rw [hw i (by omega) (Or.inr (by omega))]
        exact hp.2.2.2.2.2.2.2.2.2.2.2.2.2 i h1 h2⟩
  refine ⟨h1, fidK6BufOk_of_pres hok hlb ?_
    (hw 4193 (by omega) (Or.inl (by omega))) (hw 4206 (by omega) (Or.inl (by omega)))
    (hw 4207 (by omega) (Or.inl (by omega))) ?_⟩
  · unfold fkhMaxV; exact hw 4214 (by omega) (Or.inl (by omega))
  · intro cid hcid
    have hnc_le := fidK6BufOk_nc_le hok
    unfold fkhNc fkhMaxV at hnc_le
    have hmva' : (scra[4214]?.getD 0#32).toNat = mv := by simpa [fkhMaxV] using hmva
    unfold fkhNc at hcid
    rw [hmva'] at hnc_le
    unfold fkhMaxV; rw [hmva']
    refine ⟨hw _ (by omega) (Or.inr (by omega)), by rw [hw _ (by omega) (Or.inr (by omega))],
      by rw [hw _ (by omega) (Or.inr (by omega))], hw _ (by omega) (Or.inr (by omega))⟩

public theorem fidAnaPost_of_assign {scr0 scra scrb : List (BitVec 32)} {mv : Nat}
    (hp : FidAnaPost scr0 mv scra) (hok : FidK6BufOk scra)
    (h4214 : 4214 < scr0.length) (_hbge : 4224 + 45 * mv ≤ scr0.length)
    (hmv_eq : scr0[4214]?.getD 0#32 = BitVec.ofNat 32 mv)
    (_hmv_hi : mv ≤ 8192) (hlb : scrb.length = scra.length)
    (ha : ∀ idx < scra.length, idx ≠ fkhTrlEnd → idx ≠ fkhUnass →
      (idx < 4224 ∨ 4224 + 2 * (scra[fkhMaxV]?.getD 0#32).toNat ≤ idx) →
      (idx < 4224 + 5 * (scra[fkhMaxV]?.getD 0#32).toNat ∨
        4224 + 7 * (scra[fkhMaxV]?.getD 0#32).toNat ≤ idx) →
      (idx < 4224 + 9 * (scra[fkhMaxV]?.getD 0#32).toNat ∨
        4224 + 11 * (scra[fkhMaxV]?.getD 0#32).toNat ≤ idx) → scrb[idx]? = scra[idx]?) :
    FidAnaPost scr0 mv scrb ∧ FidK6BufOk scrb := by
  have _ := h4214
  have hla : scra.length = scr0.length := hp.1
  have hmva : (scra[fkhMaxV]?.getD 0#32).toNat = mv := by
    unfold fkhMaxV
    rw [hp.2.2.2.2.2.2.2.2.2.2.1, hmv_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [hmva] at ha
  unfold fkhTrlEnd fkhUnass at ha
  have ha' : ∀ idx < scra.length, (idx < 4197 ∨ (4199 ≤ idx ∧ idx < 4224) ∨
      4224 + 11 * mv ≤ idx) → scrb[idx]? = scra[idx]? := by
    intro idx hlt hr
    rcases hr with h1 | ⟨h1, h2⟩ | h1
    · exact ha idx hlt (by omega) (by omega) (Or.inl (by omega)) (Or.inl (by omega))
        (Or.inl (by omega))
    · exact ha idx hlt (by omega) (by omega) (Or.inl h2) (Or.inl (by omega)) (Or.inl (by omega))
    · exact ha idx hlt (by omega) (by omega) (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr h1)
  have h1 : FidAnaPost scr0 mv scrb :=
    ⟨hlb.trans hla,
      fun i hi => by rw [ha' i (by omega) (Or.inl (by omega))]; exact hp.2.1 i hi,
      by rw [ha' 4194 (by omega) (Or.inl (by omega))]; exact hp.2.2.1,
      by rw [ha' 4193 (by omega) (Or.inl (by omega))]; exact hp.2.2.2.1,
      fun cid hcid => by
        by_cases hlt : 4224 + 37 * mv + cid < scra.length
        · rw [ha' _ hlt (Or.inr (Or.inr (by omega)))]; exact hp.2.2.2.2.1 cid hcid
        · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)],
      by rw [ha' 4199 (by omega) (Or.inr (Or.inl ⟨by omega, by omega⟩))]; exact hp.2.2.2.2.2.1,
      by rw [ha' 4205 (by omega) (Or.inr (Or.inl ⟨by omega, by omega⟩))]; exact hp.2.2.2.2.2.2.1,
      by rw [ha' 4207 (by omega) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
         exact hp.2.2.2.2.2.2.2.1,
      by rw [ha' 4211 (by omega) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
         exact hp.2.2.2.2.2.2.2.2.1,
      by rw [ha' 4213 (by omega) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
         exact hp.2.2.2.2.2.2.2.2.2.1,
      by rw [ha' 4214 (by omega) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
         exact hp.2.2.2.2.2.2.2.2.2.2.1,
      by rw [ha' 4215 (by omega) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
         exact hp.2.2.2.2.2.2.2.2.2.2.2.1,
      by rw [ha' 4216 (by omega) (Or.inr (Or.inl ⟨by omega, by omega⟩))]
         exact hp.2.2.2.2.2.2.2.2.2.2.2.2.1,
      fun i h1 h2 => by
        rw [ha' i (by omega) (Or.inr (Or.inr (by omega)))]
        exact hp.2.2.2.2.2.2.2.2.2.2.2.2.2 i h1 h2⟩
  refine ⟨h1, fidK6BufOk_of_pres hok hlb ?_
    (ha' 4193 (by omega) (Or.inl (by omega)))
    (ha' 4206 (by omega) (Or.inr (Or.inl ⟨by omega, by omega⟩)))
    (ha' 4207 (by omega) (Or.inr (Or.inl ⟨by omega, by omega⟩))) ?_⟩
  · unfold fkhMaxV; exact ha' 4214 (by omega) (Or.inr (Or.inl ⟨by omega, by omega⟩))
  · intro cid hcid
    have hnc_le := fidK6BufOk_nc_le hok
    unfold fkhNc fkhMaxV at hnc_le
    have hmva' : (scra[4214]?.getD 0#32).toNat = mv := by simpa [fkhMaxV] using hmva
    unfold fkhNc at hcid
    rw [hmva'] at hnc_le
    unfold fkhMaxV; rw [hmva']
    refine ⟨ha' _ (by omega) (Or.inr (Or.inr (by omega))),
      by rw [ha' _ (by omega) (Or.inr (Or.inr (by omega)))],
      by rw [ha' _ (by omega) (Or.inr (Or.inr (by omega)))],
      ha' _ (by omega) (Or.inr (Or.inr (by omega)))⟩

public theorem fidAnaCommit_fin {scr0 scrb : List (BitVec 32)}
    {mv nc alen acap nkl nres : BitVec 32}
    (hok : FidK6BufOk scr0) (hk : FidAnaInv scr0 mv.toNat scrb) (h4214 : 4214 < scr0.length)
    (hmv_eq : scr0[4214]?.getD 0#32 = mv) (hmv_lo : 256 ≤ mv.toNat) (hmv_hi : mv.toNat ≤ 8192)
    (_hbge : 4224 + 45 * mv.toNat ≤ scr0.length) (hnc_eq : scr0[4193]? = some nc)
    (hac_eq : scr0[4207]? = some acap) (hnc_lt : nc.toNat < 4 * mv.toNat)
    (hnkl_lo : 1 ≤ nkl.toNat) (hnkl_hi : nkl.toNat ≤ mv.toNat)
    (_hnres_hi : nres.toNat ≤ 2 * mv.toNat)
    (halen_le : alen.toNat + nkl.toNat + nres.toNat ≤ acap.toNat)
    (hof_e : (4224#32 + 29#32 * mv + nc).toNat = 4224 + 29 * mv.toNat + nc.toNat)
    (hmt_e : (4224#32 + 33#32 * mv + nc).toNat = 4224 + 33 * mv.toNat + nc.toNat)
    (hax_e : (4224#32 + 37#32 * mv + nc).toNat = 4224 + 37 * mv.toNat + nc.toNat) :
    let scrc := ((((scrb.set 4206 ((alen + nkl) + nres)).set
      (4224#32 + 29#32 * mv + nc).toNat alen).set
      (4224#32 + 33#32 * mv + nc).toNat (nkl ||| 1073741824#32)).set
      (4224#32 + 37#32 * mv + nc).toNat nres).set 4193 (nc + 1#32)
    FidAnaPost scr0 mv.toNat scrc ∧ FidK6BufOk scrc := by
  intro scrc
  have hnc1 : (nc + 1#32).toNat = nc.toNat + 1 := fa1_bv32_add1 (by omega)
  have hcm_sz : ((nkl ||| 1073741824#32) &&& 65535#32) = nkl := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, BitVec.toNat_or,
      show (1073741824#32 : BitVec 32).toNat = 2 ^ 30 from rfl,
      show (65535#32 : BitVec 32).toNat = 2 ^ 16 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_mod_two_pow, Nat.testBit_or, Nat.testBit_two_pow]
    rcases Nat.lt_or_ge i 16 with hi | hi
    · simp [hi, show 30 ≠ i from by omega]
    · have hn : nkl.toNat.testBit i = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by omega) (Nat.pow_le_pow_right (by decide) hi))
      simp [Nat.not_lt_of_ge hi, hn]
  have hfit := fidK6BufOk_fit hok; unfold fkhMaxV fkhAcap at hfit
  rw [hmv_eq, hac_eq, Option.getD_some] at hfit
  have hal_sum : ((alen + nkl) + nres).toNat = alen.toNat + nkl.toNat + nres.toNat := by
    have hlt := fidK6BufOk_len_lt hok
    rw [BitVec.toNat_add, BitVec.toNat_add]
    have hs1 : alen.toNat + nkl.toNat < 2 ^ 32 := by omega
    rw [Nat.mod_eq_of_lt hs1, Nat.mod_eq_of_lt (by omega)]
  have hpres : ∀ idx, idx ≠ 4206 → idx ≠ 4193 →
      idx ≠ 4224 + 29 * mv.toNat + nc.toNat → idx ≠ 4224 + 33 * mv.toNat + nc.toNat →
      idx ≠ 4224 + 37 * mv.toNat + nc.toNat → scrc[idx]? = scrb[idx]? := by
    intro idx ha hb hc hd he
    dsimp only [scrc]
    rw [List.getElem?_set_ne hb.symm, List.getElem?_set_ne (by rw [hax_e]; exact he.symm),
      List.getElem?_set_ne (by rw [hmt_e]; exact hd.symm),
      List.getElem?_set_ne (by rw [hof_e]; exact hc.symm), List.getElem?_set_ne ha.symm]
  have hlc : scrc.length = scr0.length := by dsimp only [scrc]; simp [hk.1]
  have h4193c : scrc[4193]? = some (nc + 1#32) := by
    dsimp only [scrc]; apply List.getElem?_set_self; simp [hk.1]; omega
  have h4206c : scrc[4206]? = some ((alen + nkl) + nres) := by
    dsimp only [scrc]
    rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by rw [hax_e]; omega),
      List.getElem?_set_ne (by rw [hmt_e]; omega), List.getElem?_set_ne (by rw [hof_e]; omega)]
    apply List.getElem?_set_self; rw [hk.1]; omega
  have h4207c : scrc[4207]? = some acap := by
    rw [hpres 4207 (by omega) (by omega) (by omega) (by omega) (by omega)]
    rw [hk.2.2.2.1 4207 (by omega) (by omega), hac_eq]
  have h4214c : scrc[4214]? = some mv := by
    rw [hpres 4214 (by omega) (by omega) (by omega) (by omega) (by omega)]
    rw [hk.2.2.2.2.2.1 4214 (by omega) (by omega), ← hmv_eq, List.getElem?_eq_getElem h4214,
      Option.getD_some]
  have hpost : FidAnaPost scr0 mv.toNat scrc := by
    refine ⟨hlc, fun i hi => ?_, ?_, ?_, fun cid hcid => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      fun i h1 h2 => ?_⟩
    · rw [hpres i (by omega) (by omega) (by omega) (by omega) (by omega)]
      exact hk.2.1 i (by omega)
    · rw [hpres 4194 (by omega) (by omega) (by omega) (by omega) (by omega)]
      exact hk.2.1 4194 (by omega)
    · rw [hnc_eq, h4193c, Option.getD_some, Option.getD_some, hnc1]; omega
    · rw [hnc_eq, Option.getD_some] at hcid
      rw [hpres _ (by omega) (by omega) (by omega) (by omega) (by omega)]
      exact hk.2.2.2.2.2.2 _ (by omega) (by omega)
    · rw [hpres 4199 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact hk.2.2.1
    · rw [hpres 4205 (by omega) (by omega) (by omega) (by omega) (by omega)]
      exact hk.2.2.2.1 4205 (by omega) (by omega)
    · rw [h4207c, hac_eq]
    · rw [hpres 4211 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact hk.2.2.2.2.1
    · rw [hpres 4213 (by omega) (by omega) (by omega) (by omega) (by omega)]
      exact hk.2.2.2.2.2.1 4213 (by omega) (by omega)
    · rw [h4214c, List.getElem?_eq_getElem h4214]
      congr 1; simpa [List.getElem?_eq_getElem h4214] using hmv_eq.symm
    · rw [hpres 4215 (by omega) (by omega) (by omega) (by omega) (by omega)]
      exact hk.2.2.2.2.2.1 4215 (by omega) (by omega)
    · rw [hpres 4216 (by omega) (by omega) (by omega) (by omega) (by omega)]
      exact hk.2.2.2.2.2.1 4216 (by omega) (by omega)
    · rw [hpres i (by omega) (by omega) (by omega) (by omega) (by omega)]
      exact hk.2.2.2.2.2.2 i (by omega) h2
  refine ⟨hpost, ⟨?_, ?_, ?_, ?_, ?_, ?_, fun cid hcid => ?_⟩⟩
  · unfold fkhMaxV; rw [h4214c, Option.getD_some]; exact hmv_lo
  · unfold fkhMaxV; rw [h4214c, Option.getD_some]; exact hmv_hi
  · unfold fkhMaxV fkhAcap; rw [h4214c, h4207c, Option.getD_some, Option.getD_some, hlc]; exact hfit
  · rw [hlc]; exact fidK6BufOk_len_lt hok
  · unfold fkhNc fkhMaxV; rw [h4193c, h4214c, Option.getD_some, Option.getD_some, hnc1]; omega
  · unfold fkhAlen fkhAcap; rw [h4206c, h4207c, Option.getD_some, Option.getD_some, hal_sum]
    exact halen_le
  · unfold fkhNc at hcid; rw [h4193c, Option.getD_some, hnc1] at hcid
    unfold fkhMaxV fkhAcap; rw [h4214c, h4207c, Option.getD_some, Option.getD_some]
    by_cases hlt : cid < nc.toNat
    · have h0 := hok.2.2.2.2.2.2 cid (by unfold fkhNc; rw [hnc_eq, Option.getD_some]; exact hlt)
      unfold fkhMaxV fkhAcap at h0; rw [hmv_eq, hac_eq, Option.getD_some] at h0
      rw [hpres _ (by omega) (by omega) (by omega) (by omega) (by omega),
        hpres _ (by omega) (by omega) (by omega) (by omega) (by omega),
        hpres _ (by omega) (by omega) (by omega) (by omega) (by omega),
        hk.2.2.2.2.2.2 _ (by omega) (by omega), hk.2.2.2.2.2.2 _ (by omega) (by omega),
        hk.2.2.2.2.2.2 _ (by omega) (by omega)]
      exact h0
    · have hcid_eq : cid = nc.toNat := by omega
      subst hcid_eq
      have hofc : scrc[4224 + 29 * mv.toNat + nc.toNat]? = some alen := by
        dsimp only [scrc]
        rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by rw [hax_e]; omega),
          List.getElem?_set_ne (by rw [hmt_e]; omega), ← hof_e]
        apply List.getElem?_set_self; simp [hk.1]; omega
      have hmtc : scrc[4224 + 33 * mv.toNat + nc.toNat]? = some (nkl ||| 1073741824#32) := by
        dsimp only [scrc]
        rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by rw [hax_e]; omega), ← hmt_e]
        apply List.getElem?_set_self; simp [hk.1]; omega
      have haxc : scrc[4224 + 37 * mv.toNat + nc.toNat]? = some nres := by
        dsimp only [scrc]
        rw [List.getElem?_set_ne (by omega), ← hax_e]
        apply List.getElem?_set_self; simp [hk.1]; omega
      rw [hofc, hmtc, haxc, Option.getD_some, Option.getD_some, Option.getD_some]
      dsimp only; rw [hcm_sz]; exact ⟨by omega, fun _ => halen_le⟩

/-! ## 3. Callee Call Wrappers -/

public theorem fidAna_call_ana_cl {Γ : Env} {Fr : Fa1Frame} {h : FullHdr} {hp : BitVec 64}
    {R : Mem 64 → Prop} {scr0 scra : List (BitVec 32)} {mv cid skip_v : BitVec 32} {m : Mem 64}
    {k : Tup Val [] → Expr Val Cont [Ty.bool]} {Q : Post [Ty.bool]} {X : XPost}
    (hAna : Γ.Has "kissat_def_kitten_analyze_clause" (defKittenAnaClSpecWith Fr))
    (hFr : Fr hp h scr0.length R) (hok : FidK6BufOk scr0)
    (h4214 : 4214 < scr0.length) (hmv_eq : scr0[4214]?.getD 0#32 = mv) (hmv_hi : mv.toNat ≤ 8192)
    (hm : (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scra ⋆ R) m)
    (hk : FidAnaInv scr0 mv.toNat scra)
    (hK : ∀ (scrb : List (BitVec 32)) (mb : Mem 64), FidAnaInv scr0 mv.toNat scrb →
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scrb ⋆ R) mb → wp Γ Q X (k ()) mb) :
    wp Γ Q X (Expr.call (as := [i64, i32, i32]) (bs := []) "kissat_def_kitten_analyze_clause"
      (Arg.var hp, Arg.var cid, Arg.var skip_v, PUnit.unit) k) m := by
  refine wp_call_of_spec _ _ (hAna (hp, cid, skip_v, ()) m _ X
    ⟨h, scra, R, fidAnaInv_bufOk hok h4214 hmv_eq hmv_hi hk, by rw [hk.1]; exact hFr, hm,
      fun scrb mb hlb ha hmb => ?_⟩)
  have hmv_nat : scr0[4214]?.getD 0#32 = BitVec.ofNat 32 mv.toNat := by
    rw [hmv_eq]; exact BitVec.eq_of_toNat_eq (by simp)
  exact hK scrb mb (fidAnaInv_of_ana_cl hk h4214 hmv_nat hmv_hi hlb ha) hmb

public theorem fidAna_call_backtrack {Γ : Env} {Fr : Fa1Frame} {h : FullHdr} {hp : BitVec 64}
    {R : Mem 64 → Prop} {scr0 scra : List (BitVec 32)} {mv lvl : BitVec 32} {m : Mem 64}
    {k : Tup Val [] → Expr Val Cont [Ty.bool]} {Q : Post [Ty.bool]} {X : XPost}
    (hBt : Γ.Has "kissat_def_kitten_backtrack" (fa1KittenBacktrackSpecWith Fr))
    (hFr : Fr hp h scr0.length R) (hok : FidK6BufOk scr0)
    (h4214 : 4214 < scr0.length) (hmv_eq : scr0[4214]?.getD 0#32 = mv) (hmv_hi : mv.toNat ≤ 8192)
    (hm : (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scra ⋆ R) m)
    (hk : FidAnaInv scr0 mv.toNat scra)
    (hK : ∀ (scrb : List (BitVec 32)) (mb : Mem 64), FidAnaInv scr0 mv.toNat scrb →
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scrb ⋆ R) mb → wp Γ Q X (k ()) mb) :
    wp Γ Q X (Expr.call (as := [i64, i32]) (bs := []) "kissat_def_kitten_backtrack"
      (Arg.var hp, Arg.var lvl, PUnit.unit) k) m := by
  refine wp_call_of_spec _ _ (hBt (hp, lvl, ()) m _ X
    ⟨h, scra, R, fidAnaInv_bufOk hok h4214 hmv_eq hmv_hi hk, by rw [hk.1]; exact hFr, hm,
      fun scrb mb hlb hb hmb => ?_⟩)
  have hmv_nat : scr0[4214]?.getD 0#32 = BitVec.ofNat 32 mv.toNat := by
    rw [hmv_eq]; exact BitVec.eq_of_toNat_eq (by simp)
  exact hK scrb mb (fidAnaInv_of_backtrack hk h4214 hmv_nat hmv_hi hlb hb) hmb

public theorem fidAna_call_mtf {Γ : Env} {Fr : Fa1Frame} {h : FullHdr} {hp : BitVec 64}
    {R : Mem 64 → Prop} {scr0 scra : List (BitVec 32)} {mv v : BitVec 32} {m : Mem 64}
    {k : Tup Val [] → Expr Val Cont [Ty.bool]} {Q : Post [Ty.bool]} {X : XPost}
    (hMtf : Γ.Has "kissat_def_kitten_mtf" (defKittenMtfSpecWith Fr))
    (hFr : Fr hp h scr0.length R) (hok : FidK6BufOk scr0)
    (h4214 : 4214 < scr0.length) (hmv_eq : scr0[4214]?.getD 0#32 = mv) (hmv_hi : mv.toNat ≤ 8192)
    (hm : (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scra ⋆ R) m)
    (hk : FidAnaInv scr0 mv.toNat scra)
    (hK : ∀ (scrb : List (BitVec 32)) (mb : Mem 64), FidAnaInv scr0 mv.toNat scrb →
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scrb ⋆ R) mb → wp Γ Q X (k ()) mb) :
    wp Γ Q X (Expr.call (as := [i64, i32]) (bs := []) "kissat_def_kitten_mtf"
      (Arg.var hp, Arg.var v, PUnit.unit) k) m := by
  refine wp_call_of_spec _ _ (hMtf (hp, v, ()) m _ X
    ⟨h, scra, R, fidAnaInv_bufOk hok h4214 hmv_eq hmv_hi hk, by rw [hk.1]; exact hFr, hm,
      fun scrb mb hlb hmt hmb => ?_⟩)
  have hmv_nat : scr0[4214]?.getD 0#32 = BitVec.ofNat 32 mv.toNat := by
    rw [hmv_eq]; exact BitVec.eq_of_toNat_eq (by simp)
  exact hK scrb mb (fidAnaInv_of_mtf hk h4214 hmv_nat hmv_hi hlb hmt) hmb

public theorem fidAna_call_watch {Γ : Env} {Fr : Fa1Frame} {h : FullHdr} {hp : BitVec 64}
    {R : Mem 64 → Prop} {scr0 scra : List (BitVec 32)} {mv cid l0 l1 sz : BitVec 32} {m : Mem 64}
    {k : Tup Val [] → Expr Val Cont [Ty.bool]} {Q : Post [Ty.bool]} {X : XPost}
    (hWatch : Γ.Has "kissat_def_kitten_watch" (defKittenWatchSpecWith Fr))
    (hFr : Fr hp h scr0.length R) (hok : FidK6BufOk scra)
    (h4214 : 4214 < scr0.length) (hmv_eq : scr0[4214]?.getD 0#32 = mv) (hmv_hi : mv.toNat ≤ 8192)
    (hm : (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scra ⋆ R) m)
    (hp_a : FidAnaPost scr0 mv.toNat scra)
    (hK : ∀ (scrb : List (BitVec 32)) (mb : Mem 64),
      FidAnaPost scr0 mv.toNat scrb → FidK6BufOk scrb →
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scrb ⋆ R) mb → wp Γ Q X (k ()) mb) :
    wp Γ Q X (Expr.call (as := [i64, i32, i32, i32, i32]) (bs := []) "kissat_def_kitten_watch"
      (Arg.var hp, Arg.var cid, Arg.var l0, Arg.var l1, Arg.var sz, PUnit.unit) k) m := by
  refine wp_call_of_spec _ _ (hWatch (hp, cid, l0, l1, sz, ()) m _ X
    ⟨h, scra, R, hok, by rw [hp_a.1]; exact hFr, hm, fun scrb mb hlb hw hmb => ?_⟩)
  have hmv_nat : scr0[4214]?.getD 0#32 = BitVec.ofNat 32 mv.toNat := by
    rw [hmv_eq]; exact BitVec.eq_of_toNat_eq (by simp)
  have hbge : 4224 + 45 * mv.toNat ≤ scr0.length := by
    have := fidK6BufOk_fit hok; unfold fkhMaxV at this
    rw [hp_a.2.2.2.2.2.2.2.2.2.2.1, hmv_eq] at this; rw [hp_a.1] at this; omega
  obtain ⟨hp', hok'⟩ := fidAnaPost_of_watch hp_a hok h4214 hbge hmv_nat hmv_hi hlb hw
  exact hK scrb mb hp' hok' hmb

public theorem fidAna_call_assign {Γ : Env} {Fr : Fa1Frame} {h : FullHdr} {hp : BitVec 64}
    {R : Mem 64 → Prop} {scr0 scra : List (BitVec 32)} {mv lit rsn : BitVec 32} {m : Mem 64}
    {k : Tup Val [] → Expr Val Cont [Ty.bool]} {Q : Post [Ty.bool]} {X : XPost}
    (hAssign : Γ.Has "kissat_def_kitten_assign" (fa1KittenAssignSpecWith Fr))
    (hFr : Fr hp h scr0.length R) (hok : FidK6BufOk scra)
    (h4214 : 4214 < scr0.length) (hmv_eq : scr0[4214]?.getD 0#32 = mv) (hmv_hi : mv.toNat ≤ 8192)
    (hm : (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scra ⋆ R) m)
    (hp_a : FidAnaPost scr0 mv.toNat scra)
    (hK : ∀ (scrb : List (BitVec 32)) (mb : Mem 64),
      FidAnaPost scr0 mv.toNat scrb → FidK6BufOk scrb →
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scrb ⋆ R) mb → wp Γ Q X (k ()) mb) :
    wp Γ Q X (Expr.call (as := [i64, i32, i32]) (bs := []) "kissat_def_kitten_assign"
      (Arg.var hp, Arg.var lit, Arg.var rsn, PUnit.unit) k) m := by
  refine wp_call_of_spec _ _ (hAssign (hp, lit, rsn, ()) m _ X
    ⟨h, scra, R, hok, by rw [hp_a.1]; exact hFr, hm, fun scrb mb hlb ha hmb => ?_⟩)
  have hmv_nat : scr0[4214]?.getD 0#32 = BitVec.ofNat 32 mv.toNat := by
    rw [hmv_eq]; exact BitVec.eq_of_toNat_eq (by simp)
  have hbge : 4224 + 45 * mv.toNat ≤ scr0.length := by
    have := fidK6BufOk_fit hok; unfold fkhMaxV at this
    rw [hp_a.2.2.2.2.2.2.2.2.2.2.1, hmv_eq] at this; rw [hp_a.1] at this; omega
  obtain ⟨hp', hok'⟩ := fidAnaPost_of_assign hp_a hok h4214 hbge hmv_nat hmv_hi hlb ha
  exact hK scrb mb hp' hok' hmb

/-! ## 4. Commit Helper (`fidAnaCommitExpr` & `fidAna_commit_wp`) -/

@[expose, reducible] public def fidScrPtr {ts : List Ty} (pScr : Val i64) (idx : Val i32)
    (k : Val i64 → Expr Val Cont ts) : Expr Val Cont ts :=
  Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var idx, ()) } fun p1 =>
  Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
              args := (Arg.var p1.fst, Arg.imm 4, ()) } fun p2 =>
  Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
              args := (Arg.var pScr, Arg.var p2.fst, ()) } fun p3 => k p3.fst

@[expose, reducible] public def fidScrOffPtr {ts : List Ty} (pScr : Val i64) (base idx : Val i32)
    (k : Val i64 → Expr Val Cont ts) : Expr Val Cont ts :=
  Expr.let_ { sig := [i32, i32], code := OpCode.add i32,
              args := (Arg.var base, Arg.var idx, ()) } fun p =>
  fidScrPtr pScr p.fst k

@[expose, reducible] public def fidScrImmPtr {ts : List Ty} (pScr : Val i64) (idx : BitVec 32)
    (k : Val i64 → Expr Val Cont ts) : Expr Val Cont ts :=
  Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.imm idx, ()) } fun p1 =>
  Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
              args := (Arg.var p1.fst, Arg.imm 4, ()) } fun p2 =>
  Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
              args := (Arg.var pScr, Arg.var p2.fst, ()) } fun p3 => k p3.fst

@[expose] public def fidAnaCommitExpr (pScr cHdr : BitVec 64)
    (mv nres nkl nc alen uip : BitVec 32) : Expr Val Cont [Ty.bool] :=
  let o_kl := 4224 + 8 * mv; let o_off := 4224 + 29 * mv; let o_mt := 4224 + 33 * mv
  let o_ax := 4224 + 37 * mv; let o_res := 4224 + 43 * mv; let o_ar := 4224 + 45 * mv
  Expr.group (sig := [[i32]]) (fun Js => Blocks.cons (fun p_93 =>
   Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ult i32 Ty.bool (by decide),
               args := (Arg.var p_93.fst, Arg.var nkl, ()) } fun p_94 =>
   Expr.jnz (Arg.var p_94.fst)
    (Expr.let_ { sig := [i32, i32], code := OpCode.add i32,
                 args := (Arg.var o_ar, Arg.var alen, ()) } fun p =>
     fidScrOffPtr pScr p.fst p_93.fst fun pa =>
     fidScrOffPtr pScr o_kl p_93.fst fun pk =>
     Expr.load i32 (Arg.var pk) fun ld =>
     Expr.store (Arg.var ld) (Arg.var pa)
      (Expr.let_ { sig := [i32, i32], code := OpCode.add i32,
                   args := (Arg.var p_93.fst, Arg.imm 1, ()) } fun p =>
       Expr.jump Js.fst (Arg.var p.fst, ())))
    (Expr.group (sig := [[i32]]) (fun Js => Blocks.cons (fun p_95 =>
      Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ult i32 Ty.bool (by decide),
                  args := (Arg.var p_95.fst, Arg.var nres, ()) } fun p_96 =>
      Expr.jnz (Arg.var p_96.fst)
       (Expr.let_ { sig := [i32, i32], code := OpCode.add i32,
                    args := (Arg.var o_ar, Arg.var alen, ()) } fun p =>
        Expr.let_ { sig := [i32, i32], code := OpCode.add i32,
                    args := (Arg.var p.fst, Arg.var nkl, ()) } fun p =>
        fidScrOffPtr pScr p.fst p_95.fst fun pa =>
        fidScrOffPtr pScr o_res p_95.fst fun pr =>
        Expr.load i32 (Arg.var pr) fun ld =>
        Expr.store (Arg.var ld) (Arg.var pa)
         (Expr.let_ { sig := [i32, i32], code := OpCode.add i32,
                      args := (Arg.var p_95.fst, Arg.imm 1, ()) } fun p =>
          Expr.jump Js.fst (Arg.var p.fst, ())))
       (fidScrImmPtr pScr 4206 fun p_99 =>
        Expr.let_ { sig := [i32, i32], code := OpCode.add i32,
                    args := (Arg.var alen, Arg.var nkl, ()) } fun p_100 =>
        Expr.let_ { sig := [i32, i32], code := OpCode.add i32,
                    args := (Arg.var p_100.fst, Arg.var nres, ()) } fun p_101 =>
        Expr.store (Arg.var p_101.fst) (Arg.var p_99)
         (fidScrOffPtr pScr o_off nc fun p_105 =>
          Expr.store (t := i32) (Arg.var alen) (Arg.var p_105)
           (fidScrOffPtr pScr o_mt nc fun p_109 =>
            Expr.let_ { sig := [i32, i32], code := OpCode.or i32,
                        args := (Arg.var nkl, Arg.imm 1073741824, ()) } fun p_110 =>
            Expr.store (Arg.var p_110.fst) (Arg.var p_109)
             (fidScrOffPtr pScr o_ax nc fun p_114 =>
              Expr.store (t := i32) (Arg.var nres) (Arg.var p_114)
               (fidScrImmPtr pScr 4193 fun p_117 =>
                Expr.let_ { sig := [i32, i32], code := OpCode.add i32,
                            args := (Arg.var nc, Arg.imm 1, ()) } fun p_118 =>
                Expr.store (Arg.var p_118.fst) (Arg.var p_117)
                 (Expr.let_ { sig := [i32, i32],
                              code := OpCode.cmp CmpOp.eq i32 Ty.bool (by decide),
                              args := (Arg.var nkl, Arg.imm 1, ()) } fun p_119 =>
                  Expr.jnz (Arg.var p_119.fst)
                   (Expr.call (as := [i64, i32, i32]) (bs := []) "kissat_def_kitten_assign"
                     (Arg.var cHdr, Arg.var uip, Arg.var nc, PUnit.unit) fun _ =>
                    Expr.ret (rs := [Ty.bool]) (Arg.imm true, ()))
                   (fidScrPtr pScr o_kl fun p_122 =>
                    Expr.load i32 (Arg.var p_122) fun ld_11 =>
                    Expr.let_ { sig := [i32, i32], code := OpCode.add i32,
                                args := (Arg.var o_kl, Arg.imm 1, ()) } fun p_123 =>
                    fidScrPtr pScr p_123.fst fun p_126 =>
                    Expr.load i32 (Arg.var p_126) fun ld =>
                    Expr.call (as := [i64, i32, i32, i32, i32]) (bs := [])
                     "kissat_def_kitten_watch"
                     (Arg.var cHdr, Arg.var nc, Arg.var ld_11, Arg.var ld, Arg.var nkl,
                      PUnit.unit) fun _ =>
                    Expr.call (as := [i64, i32, i32]) (bs := []) "kissat_def_kitten_assign"
                     (Arg.var cHdr, Arg.var uip, Arg.var nc, PUnit.unit) fun _ =>
                    Expr.ret (rs := [Ty.bool]) (Arg.imm true, ())))))))))
      Blocks.nil) fun Js => Expr.jump Js.fst (Arg.imm 0, ()))) Blocks.nil)
  fun Js => Expr.jump Js.fst (Arg.imm 0, ())

public theorem fidAna_commit_wp (Γ : Env) (Fr : Fa1Frame) (h : FullHdr) (hp : BitVec 64)
    (R : Mem 64 → Prop) (Q : Post [Ty.bool]) (X : XPost) (scr0 scr_in : List (BitVec 32))
    (nres nkl nc alen uip : BitVec 32) (m_in : Mem 64)
    (hWatch : Γ.Has "kissat_def_kitten_watch" (defKittenWatchSpecWith Fr))
    (hAssign : Γ.Has "kissat_def_kitten_assign" (fa1KittenAssignSpecWith Fr))
    (hFr : Fr hp h scr0.length R) (hok : FidK6BufOk scr0) (h4214 : 4214 < scr0.length) :
    let mv := scr0[4214]'h4214
    let acap := scr0[4207]'(by have := fidK6BufOk_fit hok; unfold fkhMaxV at *; omega)
    256 ≤ mv.toNat → mv.toNat ≤ 8192 → 4224 + 45 * mv.toNat + acap.toNat ≤ scr0.length →
    scr0.length < 2 ^ 30 → scr0[4193]? = some nc → scr0[4207]? = some acap →
    nc.toNat < 4 * mv.toNat → 1 ≤ nkl.toNat → nkl.toNat ≤ mv.toNat →
    nres.toNat ≤ 2 * mv.toNat → alen.toNat + nkl.toNat + nres.toNat ≤ acap.toNat →
    FidAnaInv scr0 mv.toNat scr_in →
    (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr_in ⋆ R) m_in →
    (∀ (ok : Bool) (scrb : List (BitVec 32)) (mb : Mem 64),
      FidK6BufOk scrb → FidAnaPost scr0 mv.toNat scrb →
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scrb ⋆ R) mb → Q (ok, ()) mb) →
    wp Γ Q X (fidAnaCommitExpr h.scratch_buf hp mv nres nkl nc alen uip) m_in := by
  intro mv acap hmv_lo hmv_hi hlen_scr hcap_lt hnc_eq hac_eq hnc_lt hnkl_lo hnkl_hi
    hnres_hi halen_le hkin hm_in hQret
  have hmv_eq : scr0[4214]?.getD 0#32 = mv := by
    rw [List.getElem?_eq_getElem h4214, Option.getD_some]
  dsimp only [fidAnaCommitExpr, fidScrPtr, fidScrOffPtr, fidScrImmPtr]
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_loop_group (ts := [i32])
        (fun rem (i, ()) m => ∃ scra : List (BitVec 32), FidAnaInv scr0 mv.toNat scra ∧
          i.toNat ≤ nkl.toNat ∧ rem = nkl.toNat - i.toNat ∧
          (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scra ⋆ R) m)
        ?_ (fun L1 hL1 => by
          sym =>
            fsteps
            ftactic => exact hL1 nkl.toNat (0#32, ()) m_in ⟨scr_in, hkin, by simp, rfl, hm_in⟩)
      rintro L1 rem ⟨i, ⟨⟩⟩ m hL1 ⟨scra, hka, hi_le, hrem, hma⟩
      subst hrem
      have hla : scra.length = scr0.length := hka.1
      sym =>
        fsteps_nogrp
        · ftactic =>
            have hi_lt : i.toNat < nkl.toNat := by assumption
            have hi1 : (i + 1#32).toNat = i.toNat + 1 := fa1_bv32_add1 (by omega)
            have har_n : (4224#32 + 45#32 * mv + alen + i).toNat =
                4224 + 45 * mv.toNat + alen.toNat + i.toNat :=
              fa1_k6_off_add2 mv alen i (k := 45) hmv_hi (by decide) (by omega)
            have hkl_n : (4224#32 + 8#32 * mv + i).toNat = 4224 + 8 * mv.toNat + i.toNat :=
              fa1_k6_off_add mv i (k := 8) hmv_hi (by decide) (by omega)
            have hkl_lt : (4224#32 + 8#32 * mv + i).toNat < scra.length := by
              rw [hla, hkl_n]; omega
            have har_lt : (4224#32 + 45#32 * mv + alen + i).toNat < scra.length := by
              rw [hla, har_n]; omega
            sym =>
              fsteps
              ftactic =>
                refine hL1 (nkl.toNat - (i + 1#32).toNat) (i + 1#32, ()) _ (by omega)
                  ⟨_, ?_, by omega, rfl, by framecalc⟩
                exact fidAnaInv_eq_set (by assumption)
                  (Or.inr (Or.inr (Or.inr (by rw [har_n]; omega)))) hka
        · ftactic =>
            refine wp_loop_group (ts := [i32])
              (fun rem (j, ()) mb => ∃ scrb : List (BitVec 32), FidAnaInv scr0 mv.toNat scrb ∧
                j.toNat ≤ nres.toNat ∧ rem = nres.toNat - j.toNat ∧
                (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scrb ⋆ R) mb)
              ?_ (fun L2 hL2 => by
                sym =>
                  fsteps
                  ftactic => exact hL2 nres.toNat (0#32, ()) m ⟨scra, hka, by simp, rfl, hma⟩)
            rintro L2 rem2 ⟨j, ⟨⟩⟩ mb hL2 ⟨scrb, hkb, hj_le, hrem2, hmb⟩
            subst hrem2
            have hlb : scrb.length = scr0.length := hkb.1
            have hof_n : (4224#32 + 29#32 * mv + nc).toNat =
                4224 + 29 * mv.toNat + nc.toNat :=
              fa1_k6_off_add mv nc (k := 29) hmv_hi (by decide) (by omega)
            have hmt_n : (4224#32 + 33#32 * mv + nc).toNat =
                4224 + 33 * mv.toNat + nc.toNat :=
              fa1_k6_off_add mv nc (k := 33) hmv_hi (by decide) (by omega)
            have hax_n : (4224#32 + 37#32 * mv + nc).toNat =
                4224 + 37 * mv.toNat + nc.toNat :=
              fa1_k6_off_add mv nc (k := 37) hmv_hi (by decide) (by omega)
            have hfin := fidAnaCommit_fin hok hkb h4214 hmv_eq hmv_lo hmv_hi (by omega)
              hnc_eq hac_eq hnc_lt hnkl_lo hnkl_hi hnres_hi halen_le hof_n hmt_n hax_n
            let scrc := ((((scrb.set 4206 ((alen + nkl) + nres)).set
              (4224#32 + 29#32 * mv + nc).toNat alen).set
              (4224#32 + 33#32 * mv + nc).toNat (nkl ||| 1073741824#32)).set
              (4224#32 + 37#32 * mv + nc).toNat nres).set 4193 (nc + 1#32)
            have hm_c : ∀ (x : List (BitVec 32)) (mx : Mem 64),
                x = scrc → (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf x ⋆ R) mx →
                (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scrc ⋆ R) mx := by
              intro x mx rfl hmx; exact hmx
            sym =>
              fsteps_nogrp
              · ftactic =>
                  have hj_lt : j.toNat < nres.toNat := by assumption
                  have hj1 : (j + 1#32).toNat = j.toNat + 1 := fa1_bv32_add1 (by omega)
                  have h2_n : (alen + nkl).toNat = alen.toNat + nkl.toNat := by
                    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
                  have har_n : (4224#32 + 45#32 * mv + (alen + nkl) + j).toNat =
                      4224 + 45 * mv.toNat + (alen.toNat + nkl.toNat) + j.toNat := by
                    have h := fa1_k6_off_add2 mv (alen + nkl) j (k := 45) hmv_hi (by decide)
                      (by rw [h2_n]; omega)
                    rwa [h2_n] at h
                  have har_eq : 4224#32 + 45#32 * mv + alen + nkl + j =
                      4224#32 + 45#32 * mv + (alen + nkl) + j := by
                    rw [BitVec.add_assoc (4224#32 + 45#32 * mv) alen nkl]
                  refine hL2 (nres.toNat - (j + 1#32).toNat) (j + 1#32, ()) _ (by omega)
                    ⟨_, ?_, by omega, rfl, by framecalc⟩
                  exact fidAnaInv_eq_set (by assumption)
                    (Or.inr (Or.inr (Or.inr (by rw [har_eq, har_n]; omega)))) hkb
              · ftactic =>
                  refine fidAna_call_assign hAssign hFr hfin.2 h4214 hmv_eq hmv_hi ?_
                    hfin.1 (fun scrd md hpd hokd hmd => by
                      sym =>
                        fsteps
                        ftactic => exact hQret true scrd md hokd hpd hmd)
                  exact hm_c _ _ (by subst_vars; rfl) (by framecalc)
              · ftactic =>
                  refine fidAna_call_watch hWatch hFr hfin.2 h4214 hmv_eq hmv_hi ?_
                    hfin.1 (fun scrd md hpd hokd hmd =>
                      fidAna_call_assign hAssign hFr hokd h4214 hmv_eq hmv_hi hmd hpd
                        (fun scre me hpe hoke hme => by
                          sym =>
                            fsteps
                            ftactic => exact hQret true scre me hoke hpe hme))
                  exact hm_c _ _ (by subst_vars; rfl) (by framecalc)

end LeanQbe.T.Examples.Kissat.Proofs.Definition
