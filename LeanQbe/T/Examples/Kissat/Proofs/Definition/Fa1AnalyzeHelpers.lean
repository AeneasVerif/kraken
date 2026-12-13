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
public import LeanQbe.T.Examples.Kissat.Proofs.Definition.KittenScrOff
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Definition.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Definition.Fa1Basic
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.HeadRules
import LeanQbe.T.Logic.ControlComb

/-!
# Helpers for `kissat_def_kitten_analyze` — Part 1 (`Proofs.Definition.Fa1AnalyzeHelpers`)

Provides:
1. Frame-parameterized specs `defKitten{AnaCl,Backtrack,Mtf,Watch,Analyze}SpecWith`.
2. `FidAnaInv`, `FidAnaPost`, 1UIP semantic invariants (`AnaResSem`, `AnaPostResSem`,
   `AnaReadySem`), and `DefK6Inv` commit/unit-push/watch/backtrack/assign lemmas (`D7c`, `D7e`).
3. Callee call wrappers and `fidAnaCommitExpr` / `fidAna_commit_wp`.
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

/-! ## 1. Frame-Parameterized Specs -/

@[expose] public def defKittenAnaClSpecWith (Fr : Fa1Frame) : Spec [i64, i32, i32] [] :=
  fun (hp, cid, skip_v, ()) m Q _ =>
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
        DefK6AnaClPost scr cid skip_v scr' →
        (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr' ⋆ R) m' → Q () m'

@[expose] public def fa1KittenBacktrackSpecWith (Fr : Fa1Frame) : Spec [i64, i32] [] :=
  fun (hp, target_lvl, ()) m Q _ =>
    ∃ (h : FullHdr) (scr : List (BitVec 32)) (R : Mem 64 → Prop),
      let mv := (scr[fkhMaxV]?.getD 0#32).toNat
      FidK6BufOk scr ∧ Fr hp h scr.length R ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr ⋆ R) m ∧
      ∀ (scr' : List (BitVec 32)) (m' : Mem 64),
        scr'.length = scr.length →
        (∀ idx < scr.length,
          (idx < 4195 ∨ (4199 ≤ idx ∧ idx < 4202) ∨ (4203 ≤ idx ∧ idx < 4224) ∨
            (4224 + 2 * mv ≤ idx ∧ idx < 4224 + 9 * mv) ∨ 4224 + 11 * mv ≤ idx) →
          scr'[idx]? = scr[idx]?) →
        DefK6BtPost scr target_lvl scr' →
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
          (idx < 4200 ∨ idx = 4202 ∨ (4204 ≤ idx ∧ idx < 4224 + 2 * mv) ∨
            4224 + 5 * mv ≤ idx) →
          scr'[idx]? = scr[idx]?) →
        (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr' ⋆ R) m' → Q () m'

@[expose] public def defKittenWatchSpecWith (Fr : Fa1Frame) :
    Spec [i64, i32, i32, i32, i32] [] :=
  fun (hp, cid, l0, l1, sz, ()) m Q _ =>
    ∃ (h : FullHdr) (scr : List (BitVec 32)) (R : Mem 64 → Prop),
      let mv := (scr[fkhMaxV]?.getD 0#32).toNat
      FidK6BufOk scr ∧ Fr hp h scr.length R ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr ⋆ R) m ∧
      ∀ (scr' : List (BitVec 32)) (m' : Mem 64),
        scr'.length = scr.length →
        (∀ idx < scr.length,
          (idx < 4224 + 11 * mv ∨
            (4224 + 29 * mv ≤ idx ∧ idx < 4224 + 45 * mv) ∨ 4224 + 47 * mv ≤ idx) →
          scr'[idx]? = scr[idx]?) →
        DefK6WatchPost scr cid l0 l1 sz scr' →
        (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr' ⋆ R) m' → Q () m'

@[expose] public def fa1KittenAnalyzeSpecWith (Fr : Fa1Frame) : Spec [i64, i32] [.bool] :=
  fun (hp, confl_cid, ()) m Q _ =>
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
        scr'[fkhAcap]? = scr[fkhAcap]? →
        scr'[fkhPhase]? = scr[fkhPhase]? → scr'[fkhMaxV]? = scr[fkhMaxV]? →
        scr'[fkhMaxCl]? = scr[fkhMaxCl]? → scr'[fkhMaxOrig]? = scr[fkhMaxOrig]? →
        DefK6AnaPost scr confl_cid scr' →
        (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr' ⋆ R) m' →
        Q (ok, ()) m'

public theorem defKittenAnalyzeSpec_le_with :
    defKittenAnalyzeSpec.Le (fa1KittenAnalyzeSpecWith (fun _ _ _ _ => True)) :=
  fun _ _ _ _ ⟨h, scr, R, hok, hm, hQ⟩ => ⟨h, scr, R, hok, trivial, hm, hQ⟩

/-! ## 2. Frame Predicates & 1UIP Semantic Invariants -/

@[expose] public def FidAnaInv (scr0 : List (BitVec 32)) (mv : Nat) (scr : List (BitVec 32)) :
    Prop :=
  scr.length = scr0.length ∧
  (∀ i, i < 4195 → scr[i]? = scr0[i]?) ∧
  scr[4199]? = scr0[4199]? ∧
  (∀ i, 4205 ≤ i → i < 4208 → scr[i]? = scr0[i]?) ∧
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
  scr[4207]? = scr0[4207]? ∧
  scr[4213]? = scr0[4213]? ∧ scr[4214]? = scr0[4214]? ∧
  scr[4215]? = scr0[4215]? ∧ scr[4216]? = scr0[4216]?

/-- Resolution frontier entailment at trail cursor `idx`: every model of `o_res[0..nres)`
satisfies the negated literal of some marked trail variable at level `< clvl`
or position `< idx`. -/
@[expose] public def AnaResEntails (scr : List (BitVec 32)) (idx : Nat) : Prop :=
  let mv := (scr[fkhMaxV]?.getD 0#32).toNat
  let nv := (scr[fkhNv]?.getD 0#32).toNat
  let clvl := (scr[fkhLvl]?.getD 0#32).toNat
  let te := (scr[fkhTrlEnd]?.getD 0#32).toNat
  let nres := (scr[fkhNres]?.getD 0#32).toNat
  nres ≤ 2 * mv →
  ∀ β : Nat → Bool,
    (∀ r < nres, dk6Sat β scr (scr[4224 + 43 * mv + r]?.getD 0#32).toNat) →
    ∃ j < te,
      let tl := (scr[4224 + 5 * mv + j]?.getD 0#32).toNat
      let v := tl / 2
      v < nv ∧ (scr[4224 + 6 * mv + v]?.getD 0#32 &&& 2#32) ≠ 0#32 ∧
      ((scr[4224 + v]?.getD 0#32).toNat < clvl ∨ j < idx) ∧
      evalLitVal β (tl ^^^ 1) = true

/-- Combined structural + entailment invariant during the 1UIP resolution loop. -/
@[expose] public def AnaResSem (scr0 scra : List (BitVec 32)) (idx : Nat) : Prop :=
  DefK6AnaInv scra idx ∧ DefK6OrigPres scr0 scra ∧ AnaResEntails scra idx

/-- Semantic invariant at exit of the resolution loop (before unmarking `o_ana[0..nana)`). -/
@[expose] public def AnaPostResSem (scr0 scra : List (BitVec 32)) (uip : BitVec 32) : Prop :=
  let mv := (scra[fkhMaxV]?.getD 0#32).toNat
  let nv := (scra[fkhNv]?.getD 0#32).toNat
  let nc := (scra[fkhNc]?.getD 0#32).toNat
  let clvl := (scra[fkhLvl]?.getD 0#32).toNat
  let te := (scra[fkhTrlEnd]?.getD 0#32).toNat
  let nana := (scra[fkhNana]?.getD 0#32).toNat
  let nkl := (scra[fkhNkl]?.getD 0#32).toNat
  let nres := (scra[fkhNres]?.getD 0#32).toNat
  DefK6ClausesOk scra ∧ DefK6UnitsOk scra ∧ DefK6WatchesOk scra ∧ DefK6TrailOk scra ∧
  DefK6OrigPres scr0 scra ∧ 0 < clvl ∧ nana ≤ nv ∧ 1 ≤ nkl ∧
  (∀ ai < nana, (scra[4224 + 7 * mv + ai]?.getD 0#32).toNat < nv) ∧
  (∀ i j, i < j → j < nana →
    scra[4224 + 7 * mv + i]?.getD 0#32 ≠ scra[4224 + 7 * mv + j]?.getD 0#32) ∧
  (∀ v < nv, (scra[4224 + 6 * mv + v]?.getD 0#32 &&& 2#32) ≠ 0#32 ↔
    ∃ ai < nana, (scra[4224 + 7 * mv + ai]?.getD 0#32).toNat = v) ∧
  (nres ≤ 2 * mv → ∀ r < nres, (scra[4224 + 43 * mv + r]?.getD 0#32).toNat < nc) ∧
  (uip ≠ 0xFFFFFFFF#32 →
    uip.toNat < 2 * nv ∧
    (scra[4224 + uip.toNat / 2]?.getD 0#32).toNat = clvl ∧
    (nkl ≤ mv →
      (∀ k, 1 ≤ k → k < nkl →
        let l := (scra[4224 + 8 * mv + k]?.getD 0#32).toNat
        l < 2 * nv ∧ (scra[4224 + l / 2]?.getD 0#32).toNat < clvl ∧
        ∃ j < te, (scra[4224 + 5 * mv + j]?.getD 0#32).toNat = l ^^^ 1) ∧
      (nres ≤ 2 * mv → ∀ β : Nat → Bool,
        (∀ r < nres, dk6Sat β scra (scra[4224 + 43 * mv + r]?.getD 0#32).toNat) →
        evalLitVal β uip.toNat = true ∨
        ∃ k, 1 ≤ k ∧ k < nkl ∧
          evalLitVal β (scra[4224 + 8 * mv + k]?.getD 0#32).toNat = true)))

/-- Semantic invariant right before `fidAnaCommitExpr` (flags clean, `o_kl[0] = uip`, `jlvl`
computed, MTF + `add_ticks(1)` done). -/
@[expose] public def AnaReadySem (scr0 scra : List (BitVec 32))
    (uip jlvl nkl nres : BitVec 32) : Prop :=
  let mv := (scra[fkhMaxV]?.getD 0#32).toNat
  let nv := (scra[fkhNv]?.getD 0#32).toNat
  let nc := (scra[fkhNc]?.getD 0#32).toNat
  let clvl := (scra[fkhLvl]?.getD 0#32).toNat
  let te := (scra[fkhTrlEnd]?.getD 0#32).toNat
  DefK6Inv scra ∧ DefK6OrigPres scr0 scra ∧
  uip.toNat < 2 * nv ∧ jlvl.toNat < clvl ∧
  (scra[4224 + uip.toNat / 2]?.getD 0#32).toNat = clvl ∧
  (jlvl = 0#32 ∨
    ∃ i < te, scra[4224 + (scra[4224 + 5 * mv + i]?.getD 0#32).toNat / 2]?.getD 0#32 = jlvl) ∧
  scra[4224 + 8 * mv]?.getD 0#32 = uip ∧
  (∀ k < nkl.toNat, (scra[4224 + 8 * mv + k]?.getD 0#32).toNat < 2 * nv) ∧
  (∀ k, 1 ≤ k → k < nkl.toNat →
    let l := (scra[4224 + 8 * mv + k]?.getD 0#32).toNat
    (scra[4224 + l / 2]?.getD 0#32).toNat ≤ jlvl.toNat ∧
    ∃ j < te, (scra[4224 + 5 * mv + j]?.getD 0#32).toNat = l ^^^ 1) ∧
  (∀ r < nres.toNat, (scra[4224 + 43 * mv + r]?.getD 0#32).toNat < nc) ∧
  (∀ β : Nat → Bool,
    (∀ r < nres.toNat, dk6Sat β scra (scra[4224 + 43 * mv + r]?.getD 0#32).toNat) →
    ∃ k < nkl.toNat, evalLitVal β (scra[4224 + 8 * mv + k]?.getD 0#32).toNat = true)

/-- Helper predicate expressing the precondition of `DefK6AnaPost`. -/
@[expose] public def AnaPre (scr0 : List (BitVec 32)) (confl_cid : BitVec 32) : Prop :=
  let mv := (scr0[fkhMaxV]?.getD 0#32).toNat
  let nc := (scr0[fkhNc]?.getD 0#32).toNat
  let te := (scr0[fkhTrlEnd]?.getD 0#32).toNat
  DefK6Inv scr0 ∧ 0 < (scr0[fkhLvl]?.getD 0#32).toNat ∧ confl_cid.toNat < nc ∧
  ∀ k < dk6Sz scr0 confl_cid.toNat,
    ∃ j < te, (scr0[4224 + 5 * mv + j]?.getD 0#32).toNat = dk6Lit scr0 confl_cid.toNat k ^^^ 1

public theorem fidAnaInv_refl (scr0 : List (BitVec 32)) (mv : Nat) :
    FidAnaInv scr0 mv scr0 :=
  ⟨rfl, fun _ _ => rfl, rfl, fun _ _ _ => rfl, rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩

private theorem fidAnaInv_to_post {scr0 scra : List (BitVec 32)} {mv : Nat}
    (hnc : (scr0[4193]?.getD 0#32).toNat ≤ 4 * mv)
    (hk : FidAnaInv scr0 mv scra) : FidAnaPost scr0 mv scra :=
  ⟨hk.1, fun i hi => hk.2.1 i (by omega), hk.2.1 4194 (by omega),
    by rw [hk.2.1 4193 (by omega)]; exact Nat.le_refl _,
    fun cid hcid => hk.2.2.2.2.2.2 _ (by omega) (by omega),
    hk.2.2.1, hk.2.2.2.1 4205 (by omega) (by omega),
    hk.2.2.2.1 4207 (by omega) (by omega),
    hk.2.2.2.2.2.1 4213 (by omega) (by omega),
    hk.2.2.2.2.2.1 4214 (by omega) (by omega),
    hk.2.2.2.2.2.1 4215 (by omega) (by omega),
    hk.2.2.2.2.2.1 4216 (by omega) (by omega)⟩

public theorem fidAnaInv_eq_set {scr0 scra scr' : List (BitVec 32)} {mv idx : Nat}
    {v : BitVec 32} (heq : scr' = scra.set idx v)
    (hidx : idx = 4204 ∨ (4208 ≤ idx ∧ idx < 4211) ∨ idx = 4212 ∨
      (4224 + 6 * mv ≤ idx ∧ idx < 4224 + 9 * mv) ∨ 4224 + 47 * mv ≤ idx)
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
    (hmv_eq : scr0[4214]?.getD 0#32 = BitVec.ofNat 32 mv) (_hmv_hi : mv ≤ 8192)
    (hlb : scrb.length = scra.length)
    (ha : ∀ idx < scra.length, idx ≠ fkhNana → idx ≠ fkhNkl → idx ≠ fkhNres → idx ≠ fkhOpen →
      (idx < 4224 + 6 * (scra[fkhMaxV]?.getD 0#32).toNat ∨
        4224 + 9 * (scra[fkhMaxV]?.getD 0#32).toNat ≤ idx) →
      (idx < 4224 + 43 * (scra[fkhMaxV]?.getD 0#32).toNat ∨
        4224 + 45 * (scra[fkhMaxV]?.getD 0#32).toNat ≤ idx) →
      scrb[idx]? = scra[idx]?) :
    FidAnaInv scr0 mv scrb := by
  have hlen_a : scra.length = scr0.length := hk.1
  have hmva : (scra[fkhMaxV]?.getD 0#32).toNat = mv := by
    unfold fkhMaxV; rw [hk.2.2.2.2.2.1 4214 (by omega) (by omega), hmv_eq,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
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

private theorem fidAnaInv_of_mtf {scr0 scra scrb : List (BitVec 32)} {mv : Nat}
    (hk : FidAnaInv scr0 mv scra) (h4214 : 4214 < scr0.length)
    (hmv_eq : scr0[4214]?.getD 0#32 = BitVec.ofNat 32 mv) (_hmv_hi : mv ≤ 8192)
    (hlb : scrb.length = scra.length)
    (hm : ∀ idx < scra.length,
      (idx < 4200 ∨ idx = 4202 ∨ (4204 ≤ idx ∧ idx < 4224 + 2 * (scra[fkhMaxV]?.getD 0#32).toNat) ∨
        4224 + 5 * (scra[fkhMaxV]?.getD 0#32).toNat ≤ idx) → scrb[idx]? = scra[idx]?) :
    FidAnaInv scr0 mv scrb := by
  have hlen_a : scra.length = scr0.length := hk.1
  have hmva : (scra[fkhMaxV]?.getD 0#32).toNat = mv := by
    unfold fkhMaxV; rw [hk.2.2.2.2.2.1 4214 (by omega) (by omega), hmv_eq,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [hmva] at hm
  refine ⟨hlb.trans hlen_a, fun i hi => ?_, ?_, fun i h1 h2 => ?_, ?_,
    fun i h1 h2 => ?_, fun i h1 h2 => ?_⟩
  · rw [hm i (by omega) (Or.inl (by omega))]; exact hk.2.1 i hi
  · rw [hm 4199 (by omega) (Or.inl (by omega))]; exact hk.2.2.1
  · rw [hm i (by omega) (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))]; exact hk.2.2.2.1 i h1 h2
  · rw [hm 4211 (by omega) (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))]; exact hk.2.2.2.2.1
  · by_cases hi : i < scra.length
    · rw [hm i hi (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))]; exact hk.2.2.2.2.2.1 i h1 h2
    · rw [List.getElem?_eq_none (by omega), ← hk.2.2.2.2.2.1 i h1 h2,
        List.getElem?_eq_none (by omega)]
  · by_cases hi : i < scra.length
    · rw [hm i hi (Or.inr (Or.inr (Or.inr (by omega))))]; exact hk.2.2.2.2.2.2 i h1 h2
    · rw [List.getElem?_eq_none (by omega), ← hk.2.2.2.2.2.2 i h1 h2,
        List.getElem?_eq_none (by omega)]

private theorem fidAnaPost_of_backtrack {scr0 scra scrb : List (BitVec 32)} {mv : Nat}
    (hp : FidAnaPost scr0 mv scra) (hok : FidK6BufOk scra)
    (h4214 : 4214 < scr0.length) (_hbge : 4224 + 47 * mv ≤ scr0.length)
    (hmv_eq : scr0[4214]?.getD 0#32 = BitVec.ofNat 32 mv)
    (_hmv_hi : mv ≤ 8192) (hlb : scrb.length = scra.length)
    (hb : ∀ idx < scra.length,
      (idx < 4195 ∨ (4199 ≤ idx ∧ idx < 4202) ∨ (4203 ≤ idx ∧ idx < 4224) ∨
        (4224 + 2 * (scra[fkhMaxV]?.getD 0#32).toNat ≤ idx ∧
          idx < 4224 + 9 * (scra[fkhMaxV]?.getD 0#32).toNat) ∨
        4224 + 11 * (scra[fkhMaxV]?.getD 0#32).toNat ≤ idx) → scrb[idx]? = scra[idx]?) :
    FidAnaPost scr0 mv scrb ∧ FidK6BufOk scrb := by
  have hla : scra.length = scr0.length := hp.1
  have hmva : (scra[fkhMaxV]?.getD 0#32).toNat = mv := by
    unfold fkhMaxV; rw [hp.2.2.2.2.2.2.2.2.2.1, hmv_eq,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [hmva] at hb
  have h1 : FidAnaPost scr0 mv scrb :=
    ⟨hlb.trans hla,
      fun i hi => by rw [hb i (by omega) (Or.inl (by omega))]; exact hp.2.1 i hi,
      by rw [hb 4194 (by omega) (Or.inl (by omega))]; exact hp.2.2.1,
      by rw [hb 4193 (by omega) (Or.inl (by omega))]; exact hp.2.2.2.1,
      fun cid hcid => by
        by_cases hlt : 4224 + 37 * mv + cid < scra.length
        · rw [hb _ hlt (Or.inr (Or.inr (Or.inr (Or.inr (by omega)))))]; exact hp.2.2.2.2.1 cid hcid
        · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)],
      by rw [hb 4199 (by omega) (Or.inr (Or.inl ⟨by omega, by omega⟩))]; exact hp.2.2.2.2.2.1,
      by rw [hb 4205 (by omega) (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))]
         exact hp.2.2.2.2.2.2.1,
      by rw [hb 4207 (by omega) (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))]
         exact hp.2.2.2.2.2.2.2.1,
      by rw [hb 4213 (by omega) (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))]
         exact hp.2.2.2.2.2.2.2.2.1,
      by rw [hb 4214 (by omega) (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))]
         exact hp.2.2.2.2.2.2.2.2.2.1,
      by rw [hb 4215 (by omega) (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))]
         exact hp.2.2.2.2.2.2.2.2.2.2.1,
      by rw [hb 4216 (by omega) (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))]
         exact hp.2.2.2.2.2.2.2.2.2.2.2⟩
  refine ⟨h1, fidK6BufOk_of_pres hok hlb
    (by unfold fkhMaxV; exact hb 4214 (by omega) (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))))
    (hb 4193 (by omega) (Or.inl (by omega)))
    (hb 4206 (by omega) (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))))
    (hb 4207 (by omega) (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))) (fun cid hcid => ?_)⟩
  have hnc_le := fidK6BufOk_nc_le hok
  unfold fkhNc fkhMaxV at hnc_le
  have hmva' : (scra[4214]?.getD 0#32).toNat = mv := by simpa [fkhMaxV] using hmva
  unfold fkhNc at hcid; rw [hmva'] at hnc_le; unfold fkhMaxV; rw [hmva']
  refine ⟨hb _ (by omega) (Or.inr (Or.inr (Or.inr (Or.inr (by omega))))),
    by rw [hb _ (by omega) (Or.inr (Or.inr (Or.inr (Or.inr (by omega)))))],
    by rw [hb _ (by omega) (Or.inr (Or.inr (Or.inr (Or.inr (by omega)))))],
    hb _ (by omega) (Or.inr (Or.inr (Or.inr (Or.inr (by omega)))))⟩

private theorem fidAnaPost_of_watch {scr0 scra scrb : List (BitVec 32)} {mv : Nat}
    (hp : FidAnaPost scr0 mv scra) (hok : FidK6BufOk scra)
    (h4214 : 4214 < scr0.length) (hbge : 4224 + 47 * mv ≤ scr0.length)
    (hmv_eq : scr0[4214]?.getD 0#32 = BitVec.ofNat 32 mv)
    (_hmv_hi : mv ≤ 8192) (hlb : scrb.length = scra.length)
    (hw : ∀ idx < scra.length,
      (idx < 4224 + 11 * (scra[fkhMaxV]?.getD 0#32).toNat ∨
        (4224 + 29 * (scra[fkhMaxV]?.getD 0#32).toNat ≤ idx ∧
          idx < 4224 + 45 * (scra[fkhMaxV]?.getD 0#32).toNat) ∨
        4224 + 47 * (scra[fkhMaxV]?.getD 0#32).toNat ≤ idx) → scrb[idx]? = scra[idx]?) :
    FidAnaPost scr0 mv scrb ∧ FidK6BufOk scrb := by
  have hla : scra.length = scr0.length := hp.1
  have hmva : (scra[fkhMaxV]?.getD 0#32).toNat = mv := by
    unfold fkhMaxV; rw [hp.2.2.2.2.2.2.2.2.2.1, hmv_eq,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [hmva] at hw
  have h1 : FidAnaPost scr0 mv scrb :=
    ⟨hlb.trans hla,
      fun i hi => by rw [hw i (by omega) (Or.inl (by omega))]; exact hp.2.1 i hi,
      by rw [hw 4194 (by omega) (Or.inl (by omega))]; exact hp.2.2.1,
      by rw [hw 4193 (by omega) (Or.inl (by omega))]; exact hp.2.2.2.1,
      fun cid hcid => by
        by_cases hlt : 4224 + 37 * mv + cid < scra.length
        · have hnc_le := fidK6BufOk_nc_le hok
          unfold fkhNc fkhMaxV at hnc_le
          have hmva' : (scra[4214]?.getD 0#32).toNat = mv := by simpa [fkhMaxV] using hmva
          rw [hmva'] at hnc_le
          have hcid_le : cid < 4 * mv := by have := hp.2.2.2.1; unfold fkhNc at *; omega
          rw [hw _ hlt (Or.inr (Or.inl ⟨by omega, by omega⟩))]; exact hp.2.2.2.2.1 cid hcid
        · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)],
      by rw [hw 4199 (by omega) (Or.inl (by omega))]; exact hp.2.2.2.2.2.1,
      by rw [hw 4205 (by omega) (Or.inl (by omega))]; exact hp.2.2.2.2.2.2.1,
      by rw [hw 4207 (by omega) (Or.inl (by omega))]; exact hp.2.2.2.2.2.2.2.1,
      by rw [hw 4213 (by omega) (Or.inl (by omega))]; exact hp.2.2.2.2.2.2.2.2.1,
      by rw [hw 4214 (by omega) (Or.inl (by omega))]; exact hp.2.2.2.2.2.2.2.2.2.1,
      by rw [hw 4215 (by omega) (Or.inl (by omega))]; exact hp.2.2.2.2.2.2.2.2.2.2.1,
      by rw [hw 4216 (by omega) (Or.inl (by omega))]; exact hp.2.2.2.2.2.2.2.2.2.2.2⟩
  refine ⟨h1, fidK6BufOk_of_pres hok hlb
    (by unfold fkhMaxV; exact hw 4214 (by omega) (Or.inl (by omega)))
    (hw 4193 (by omega) (Or.inl (by omega))) (hw 4206 (by omega) (Or.inl (by omega)))
    (hw 4207 (by omega) (Or.inl (by omega))) (fun cid hcid => ?_)⟩
  have hnc_le := fidK6BufOk_nc_le hok
  unfold fkhNc fkhMaxV at hnc_le
  have hmva' : (scra[4214]?.getD 0#32).toNat = mv := by simpa [fkhMaxV] using hmva
  unfold fkhNc at hcid; rw [hmva'] at hnc_le; unfold fkhMaxV; rw [hmva']
  refine ⟨hw _ (by omega) (Or.inr (Or.inl ⟨by omega, by omega⟩)),
    by rw [hw _ (by omega) (Or.inr (Or.inl ⟨by omega, by omega⟩))],
    by rw [hw _ (by omega) (Or.inr (Or.inl ⟨by omega, by omega⟩))],
    hw _ (by omega) (Or.inr (Or.inl ⟨by omega, by omega⟩))⟩

private theorem fidAnaPost_of_assign {scr0 scra scrb : List (BitVec 32)} {mv : Nat}
    (hp : FidAnaPost scr0 mv scra) (hok : FidK6BufOk scrb)
    (_h4214 : 4214 < scr0.length) (hmv_eq : scr0[4214]?.getD 0#32 = BitVec.ofNat 32 mv)
    (_hmv_hi : mv ≤ 8192) (hfr : DefK6AssignFrame scra scrb) :
    FidAnaPost scr0 mv scrb ∧ FidK6BufOk scrb := by
  have hla : scra.length = scr0.length := hp.1
  have hmva : (scra[fkhMaxV]?.getD 0#32).toNat = mv := by
    unfold fkhMaxV; rw [hp.2.2.2.2.2.2.2.2.2.1, hmv_eq,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hhd := hfr.2.1
  have hcl := hfr.2.2.2.2.2.2.2.2.1
  rw [hmva] at hcl
  refine ⟨⟨hfr.1.trans hla,
    fun i hi => by
      rw [hhd i (by omega) (by unfold fkhNc; omega) (by unfold fkhTrlEnd; omega)
        (by unfold fkhUnass; omega) (by unfold fkhTicks; omega)
        (by unfold fkhAlen; omega) (by unfold fkhNunits; omega)]
      exact hp.2.1 i hi,
    by rw [hhd 4194 (by omega) (by decide) (by decide) (by decide) (by decide)
             (by decide) (by decide)]
       exact hp.2.2.1,
    Nat.le_trans hp.2.2.2.1 hfr.2.2.1,
    fun cid hcid => by
      have hcid_a : cid < (scra[fkhNc]?.getD 0#32).toNat := Nat.lt_of_lt_of_le hcid hp.2.2.2.1
      rw [(hcl cid hcid_a).2.2]; exact hp.2.2.2.2.1 cid hcid,
    by rw [hhd 4199 (by omega) (by decide) (by decide) (by decide) (by decide)
             (by decide) (by decide)]
       exact hp.2.2.2.2.2.1,
    by rw [hhd 4205 (by omega) (by decide) (by decide) (by decide) (by decide)
             (by decide) (by decide)]
       exact hp.2.2.2.2.2.2.1,
    by rw [hhd 4207 (by omega) (by decide) (by decide) (by decide) (by decide)
             (by decide) (by decide)]
       exact hp.2.2.2.2.2.2.2.1,
    by rw [hhd 4213 (by omega) (by decide) (by decide) (by decide) (by decide)
             (by decide) (by decide)]
       exact hp.2.2.2.2.2.2.2.2.1,
    by rw [hhd 4214 (by omega) (by decide) (by decide) (by decide) (by decide)
             (by decide) (by decide)]
       exact hp.2.2.2.2.2.2.2.2.2.1,
    by rw [hhd 4215 (by omega) (by decide) (by decide) (by decide) (by decide)
             (by decide) (by decide)]
       exact hp.2.2.2.2.2.2.2.2.2.2.1,
    by rw [hhd 4216 (by omega) (by decide) (by decide) (by decide) (by decide)
             (by decide) (by decide)]
       exact hp.2.2.2.2.2.2.2.2.2.2.2⟩, hok⟩

private theorem fidAnaPost_of_unit_push {scr0 scra : List (BitVec 32)} {mv nu nc : Nat}
    (hp : FidAnaPost scr0 mv scra) (hok : FidK6BufOk scra)
    (_h4214 : 4214 < scr0.length) (hmv_eq : scr0[4214]?.getD 0#32 = BitVec.ofNat 32 mv)
    (hmv_hi : mv ≤ 8192) (hnu_lt : nu < 2 * mv) :
    let scrb := (scra.set (4224 + 41 * mv + nu) (BitVec.ofNat 32 nc)).set
      4211 (BitVec.ofNat 32 (nu + 1))
    FidAnaPost scr0 mv scrb ∧ FidK6BufOk scrb := by
  intro scrb
  have hla : scra.length = scr0.length := hp.1
  have hmva : (scra[fkhMaxV]?.getD 0#32).toNat = mv := by
    unfold fkhMaxV; rw [hp.2.2.2.2.2.2.2.2.2.1, hmv_eq,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hmva' : (scra[4214]?.getD 0#32).toNat = mv := by simpa [fkhMaxV] using hmva
  have hne : ∀ idx, idx ≠ 4211 → idx ≠ 4224 + 41 * mv + nu → scrb[idx]? = scra[idx]? := by
    intro idx h1 h2; dsimp only [scrb]
    rw [List.getElem?_set_ne h1.symm, List.getElem?_set_ne h2.symm]
  have hlb : scrb.length = scra.length := by dsimp only [scrb]; simp
  refine ⟨⟨hlb.trans hla,
    fun i hi => by rw [hne i (by omega) (by omega)]; exact hp.2.1 i hi,
    by rw [hne 4194 (by omega) (by omega)]; exact hp.2.2.1,
    by rw [hne 4193 (by omega) (by omega)]; exact hp.2.2.2.1,
    fun cid hcid => by
      have hnc_le := fidK6BufOk_nc_le hok
      unfold fkhNc fkhMaxV at hnc_le
      have hcid_4 : cid < 4 * mv := by
        have := hp.2.2.2.1; unfold fkhNc at *; rw [hmva'] at hnc_le; omega
      rw [hne _ (by omega) (by omega)]; exact hp.2.2.2.2.1 cid hcid,
    by rw [hne 4199 (by omega) (by omega)]; exact hp.2.2.2.2.2.1,
    by rw [hne 4205 (by omega) (by omega)]; exact hp.2.2.2.2.2.2.1,
    by rw [hne 4207 (by omega) (by omega)]; exact hp.2.2.2.2.2.2.2.1,
    by rw [hne 4213 (by omega) (by omega)]; exact hp.2.2.2.2.2.2.2.2.1,
    by rw [hne 4214 (by omega) (by omega)]; exact hp.2.2.2.2.2.2.2.2.2.1,
    by rw [hne 4215 (by omega) (by omega)]; exact hp.2.2.2.2.2.2.2.2.2.2.1,
    by rw [hne 4216 (by omega) (by omega)]; exact hp.2.2.2.2.2.2.2.2.2.2.2⟩,
    fidK6BufOk_of_pres hok hlb (by unfold fkhMaxV; exact hne 4214 (by omega) (by omega))
      (hne 4193 (by omega) (by omega)) (hne 4206 (by omega) (by omega))
      (hne 4207 (by omega) (by omega)) (fun cid hcid => by
        have hnc_le := fidK6BufOk_nc_le hok
        unfold fkhNc fkhMaxV at hnc_le; rw [hmva'] at hnc_le
        unfold fkhNc at hcid; unfold fkhMaxV; rw [hmva']
        exact ⟨hne _ (by omega) (by omega), by rw [hne _ (by omega) (by omega)],
          by rw [hne _ (by omega) (by omega)], hne _ (by omega) (by omega)⟩)⟩

/-! ## 3. Semantic Commit, Unit-Push, Watch, Backtrack & Assign Lemmas -/

private theorem fidAnaCommit_fin {scr0 scrb : List (BitVec 32)}
    {mv nc alen acap nkl nres : BitVec 32}
    (hok : FidK6BufOk scr0) (hk : FidAnaInv scr0 mv.toNat scrb) (h4214 : 4214 < scr0.length)
    (hmv_eq : scr0[4214]?.getD 0#32 = mv) (hmv_lo : 256 ≤ mv.toNat) (hmv_hi : mv.toNat ≤ 8192)
    (hnc_eq : scr0[4193]? = some nc) (hac_eq : scr0[4207]? = some acap)
    (hnc_lt : nc.toNat < 4 * mv.toNat) (hnkl_lo : 1 ≤ nkl.toNat) (hnkl_hi : nkl.toNat ≤ mv.toNat)
    (halen_le : alen.toNat + nkl.toNat + nres.toNat ≤ acap.toNat) :
    let scrc := ((((scrb.set 4206 ((alen + nkl) + nres)).set
      (4224 + 29 * mv.toNat + nc.toNat) alen).set
      (4224 + 33 * mv.toNat + nc.toNat) (nkl ||| 1073741824#32)).set
      (4224 + 37 * mv.toNat + nc.toNat) nres).set 4193 (nc + 1#32)
    FidAnaPost scr0 mv.toNat scrc ∧ FidK6BufOk scrc := by
  intro scrc
  have hnc1 : (nc + 1#32).toNat = nc.toNat + 1 := scr_bv32_add1 (by omega)
  have hcm_sz : ((nkl ||| 1073741824#32) &&& 65535#32) = nkl := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, BitVec.toNat_or, show (1073741824#32 : BitVec 32).toNat = 2 ^ 30 from rfl,
      show (65535#32 : BitVec 32).toNat = 2 ^ 16 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
      Nat.or_mod_two_pow, show 2 ^ 30 % 2 ^ 16 = 0 from by decide, Nat.or_zero]
    exact Nat.mod_eq_of_lt (by omega)
  have hfit := fidK6BufOk_fit hok; unfold fkhMaxV fkhAcap at hfit
  rw [hmv_eq, hac_eq, Option.getD_some] at hfit
  have hlen_lt := fidK6BufOk_len_lt hok
  have hal_sum : ((alen + nkl) + nres).toNat = alen.toNat + nkl.toNat + nres.toNat := by
    rw [scr_bv32_add (by rw [scr_bv32_add (by omega)]; omega), scr_bv32_add (by omega)]
  have hpres : ∀ idx, idx ≠ 4206 → idx ≠ 4193 →
      idx ≠ 4224 + 29 * mv.toNat + nc.toNat → idx ≠ 4224 + 33 * mv.toNat + nc.toNat →
      idx ≠ 4224 + 37 * mv.toNat + nc.toNat → scrc[idx]? = scrb[idx]? := by
    intro idx ha hb hc hd he; dsimp only [scrc]
    rw [List.getElem?_set_ne hb.symm, List.getElem?_set_ne he.symm,
      List.getElem?_set_ne hd.symm, List.getElem?_set_ne hc.symm, List.getElem?_set_ne ha.symm]
  have hlc : scrc.length = scr0.length := by dsimp only [scrc]; simp [hk.1]
  have h4193c : scrc[4193]? = some (nc + 1#32) := by
    dsimp only [scrc]; apply List.getElem?_set_self; simp [hk.1]; omega
  have h4206c : scrc[4206]? = some ((alen + nkl) + nres) := by
    dsimp only [scrc]
    rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
      List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
    apply List.getElem?_set_self; rw [hk.1]; omega
  have h4207c : scrc[4207]? = some acap := by
    rw [hpres 4207 (by omega) (by omega) (by omega) (by omega) (by omega),
      hk.2.2.2.1 4207 (by omega) (by omega), hac_eq]
  have h4214c : scrc[4214]? = some mv := by
    rw [hpres 4214 (by omega) (by omega) (by omega) (by omega) (by omega),
      hk.2.2.2.2.2.1 4214 (by omega) (by omega), ← hmv_eq, List.getElem?_eq_getElem h4214,
      Option.getD_some]
  have hpost : FidAnaPost scr0 mv.toNat scrc :=
    ⟨hlc,
      fun i hi => by
        rw [hpres i (by omega) (by omega) (by omega) (by omega) (by omega)]
        exact hk.2.1 i (by omega),
      by rw [hpres 4194 (by omega) (by omega) (by omega) (by omega) (by omega)]
         exact hk.2.1 4194 (by omega),
      by rw [hnc_eq, h4193c, Option.getD_some, Option.getD_some, hnc1]; omega,
      fun cid hcid => by
        rw [hnc_eq, Option.getD_some] at hcid
        rw [hpres _ (by omega) (by omega) (by omega) (by omega) (by omega)]
        exact hk.2.2.2.2.2.2 _ (by omega) (by omega),
      by rw [hpres 4199 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact hk.2.2.1,
      by rw [hpres 4205 (by omega) (by omega) (by omega) (by omega) (by omega)]
         exact hk.2.2.2.1 4205 (by omega) (by omega),
      by rw [h4207c, hac_eq],
      by rw [hpres 4213 (by omega) (by omega) (by omega) (by omega) (by omega)]
         exact hk.2.2.2.2.2.1 4213 (by omega) (by omega),
      by rw [h4214c, List.getElem?_eq_getElem h4214]
         congr 1; simpa [List.getElem?_eq_getElem h4214] using hmv_eq.symm,
      by rw [hpres 4215 (by omega) (by omega) (by omega) (by omega) (by omega)]
         exact hk.2.2.2.2.2.1 4215 (by omega) (by omega),
      by rw [hpres 4216 (by omega) (by omega) (by omega) (by omega) (by omega)]
         exact hk.2.2.2.2.2.1 4216 (by omega) (by omega)⟩
  refine ⟨hpost, ⟨?_, ?_, ?_, ?_, ?_, ?_, fun cid hcid => ?_⟩⟩
  · unfold fkhMaxV; rw [h4214c, Option.getD_some]; exact hmv_lo
  · unfold fkhMaxV; rw [h4214c, Option.getD_some]; exact hmv_hi
  · unfold fkhMaxV fkhAcap; rw [h4214c, h4207c, Option.getD_some, Option.getD_some, hlc]; exact hfit
  · rw [hlc]; exact hlen_lt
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
        rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
          List.getElem?_set_ne (by omega)]
        apply List.getElem?_set_self; simp [hk.1]; omega
      have hmtc : scrc[4224 + 33 * mv.toNat + nc.toNat]? = some (nkl ||| 1073741824#32) := by
        dsimp only [scrc]
        rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
        apply List.getElem?_set_self; simp [hk.1]; omega
      have haxc : scrc[4224 + 37 * mv.toNat + nc.toNat]? = some nres := by
        dsimp only [scrc]
        rw [List.getElem?_set_ne (by omega)]
        apply List.getElem?_set_self; simp [hk.1]; omega
      rw [hofc, hmtc, haxc, Option.getD_some, Option.getD_some, Option.getD_some]
      dsimp only; rw [hcm_sz]; exact ⟨by omega, fun _ => halen_le⟩

/-- Semantic preservation across committing the new learned clause `nc` in `fidAnaCommitExpr`. -/
private theorem dk6_inv_of_ana_commit {scr0 scra scrb : List (BitVec 32)}
    {mv nc alen acap uip jlvl nkl nres : BitVec 32}
    (hmv_a : scra[fkhMaxV]?.getD 0#32 = mv) (hnc_a : scra[fkhNc]?.getD 0#32 = nc)
    (hal_a : scra[fkhAlen]?.getD 0#32 = alen) (hac_a : scra[fkhAcap]?.getD 0#32 = acap)
    (hmv_lo : 256 ≤ mv.toNat) (hmv_hi : mv.toNat ≤ 8192) (hnc_lt : nc.toNat < 4 * mv.toNat)
    (hnkl_lo : 1 ≤ nkl.toNat) (hnkl_hi : nkl.toNat ≤ mv.toNat)
    (halen_le : alen.toNat + nkl.toNat + nres.toNat ≤ acap.toNat)
    (hready : AnaReadySem scr0 scra uip jlvl nkl nres)
    (hlb : scrb.length = scra.length)
    (hpre_b : ∀ idx < 4224 + 47 * mv.toNat + alen.toNat, scrb[idx]? = scra[idx]?)
    (hkl_cp : ∀ k < nkl.toNat,
      scrb[4224 + 47 * mv.toNat + alen.toNat + k]? = scra[4224 + 8 * mv.toNat + k]?)
    (hres_cp : ∀ r < nres.toNat,
      scrb[4224 + 47 * mv.toNat + alen.toNat + nkl.toNat + r]? = scra[4224 + 43 * mv.toNat + r]?) :
    let scrc := ((((scrb.set 4206 ((alen + nkl) + nres)).set
      (4224 + 29 * mv.toNat + nc.toNat) alen).set
      (4224 + 33 * mv.toNat + nc.toNat) (nkl ||| 1073741824#32)).set
      (4224 + 37 * mv.toNat + nc.toNat) nres).set 4193 (nc + 1#32)
    DefK6ClausesOk scrc ∧ DefK6UnitsOk scrc ∧
    (∃ chains, DefK6WatchesOkWith scrc chains ∧
      2 * nc.toNat ∉ chains.flatten ∧ 2 * nc.toNat + 1 ∉ chains.flatten) ∧
    DefK6TrailOk scrc ∧ DefK6FlagsClean scrc ∧ DefK6OrigPres scr0 scrc ∧
    dk6Sz scrc nc.toNat = nkl.toNat ∧
    (∀ k < nkl.toNat, dk6Lit scrc nc.toNat k = (scra[4224 + 8 * mv.toNat + k]?.getD 0#32).toNat) ∧
    (∀ idx < 4224 + 29 * mv.toNat, idx ≠ fkhNc → idx ≠ fkhAlen → scrc[idx]? = scra[idx]?) := by
  intro scrc
  rcases hready with ⟨hinva, horiga, huip_lt, hjlvl_lt, huip_lvl, hjlvl_ex, hkl0, hkl_lt,
    hkl_bt, hres_lt, hent⟩
  have hfit := fidK6BufOk_fit hinva.1; rw [hmv_a, hac_a] at hfit
  have hlen_lt := fidK6BufOk_len_lt hinva.1
  have hnc1 : (nc + 1#32).toNat = nc.toNat + 1 := scr_bv32_add1 (by omega)
  have hal_sum : ((alen + nkl) + nres).toNat = alen.toNat + nkl.toNat + nres.toNat := by
    rw [scr_bv32_add (by rw [scr_bv32_add (by omega)]; omega), scr_bv32_add (by omega)]
  have hpres : ∀ idx, idx ≠ 4206 → idx ≠ 4193 →
      idx ≠ 4224 + 29 * mv.toNat + nc.toNat → idx ≠ 4224 + 33 * mv.toNat + nc.toNat →
      idx ≠ 4224 + 37 * mv.toNat + nc.toNat → scrc[idx]? = scrb[idx]? := by
    intro idx ha hb hc hd he; dsimp only [scrc]
    rw [List.getElem?_set_ne hb.symm, List.getElem?_set_ne he.symm,
      List.getElem?_set_ne hd.symm, List.getElem?_set_ne hc.symm, List.getElem?_set_ne ha.symm]
  have hpre_c : ∀ idx < 4224 + 47 * mv.toNat + alen.toNat,
      idx ≠ 4206 → idx ≠ 4193 →
      idx ≠ 4224 + 29 * mv.toNat + nc.toNat → idx ≠ 4224 + 33 * mv.toNat + nc.toNat →
      idx ≠ 4224 + 37 * mv.toNat + nc.toNat → scrc[idx]? = scra[idx]? :=
    fun idx hlt h1 h2 h3 h4 h5 => (hpres idx h1 h2 h3 h4 h5).trans (hpre_b idx hlt)
  have hmv_c : scrc[fkhMaxV]? = scra[fkhMaxV]? :=
    hpre_c fkhMaxV (by unfold fkhMaxV; omega) (by decide) (by decide)
      (by unfold fkhMaxV; omega) (by unfold fkhMaxV; omega) (by unfold fkhMaxV; omega)
  have hnv_c : scrc[fkhNv]? = scra[fkhNv]? :=
    hpre_c fkhNv (by unfold fkhNv; omega) (by decide) (by decide)
      (by unfold fkhNv; omega) (by unfold fkhNv; omega) (by unfold fkhNv; omega)
  have honc_c : scrc[fkhOrigNc]? = scra[fkhOrigNc]? :=
    hpre_c fkhOrigNc (by unfold fkhOrigNc; omega) (by decide) (by decide)
      (by unfold fkhOrigNc; omega) (by unfold fkhOrigNc; omega) (by unfold fkhOrigNc; omega)
  have hnc_c : scrc[fkhNc]? = some (nc + 1#32) := by
    dsimp only [scrc, fkhNc]; apply List.getElem?_set_self; simp [hlb]; omega
  have hal_c : scrc[fkhAlen]? = some ((alen + nkl) + nres) := by
    dsimp only [scrc, fkhAlen]
    rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
      List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
    apply List.getElem?_set_self; rw [hlb]; omega
  have hof_nc : scrc[4224 + 29 * mv.toNat + nc.toNat]? = some alen := by
    dsimp only [scrc]
    rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
      List.getElem?_set_ne (by omega)]
    apply List.getElem?_set_self; simp [hlb]; omega
  have hmt_nc : scrc[4224 + 33 * mv.toNat + nc.toNat]? = some (nkl ||| 1073741824#32) := by
    dsimp only [scrc]
    rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
    apply List.getElem?_set_self; simp [hlb]; omega
  have hax_nc : scrc[4224 + 37 * mv.toNat + nc.toNat]? = some nres := by
    dsimp only [scrc]
    rw [List.getElem?_set_ne (by omega)]
    apply List.getElem?_set_self; simp [hlb]; omega
  have hcl_old : ∀ c < nc.toNat,
      scrc[4224 + 29 * mv.toNat + c]? = scra[4224 + 29 * mv.toNat + c]? ∧
      scrc[4224 + 33 * mv.toNat + c]? = scra[4224 + 33 * mv.toNat + c]? ∧
      scrc[4224 + 37 * mv.toNat + c]? = scra[4224 + 37 * mv.toNat + c]? := fun c hc =>
    ⟨hpre_c _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
     hpre_c _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
     hpre_c _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)⟩
  have har_old : ∀ k < alen.toNat,
      scrc[4224 + 47 * mv.toNat + k]? = scra[4224 + 47 * mv.toNat + k]? := fun k hk =>
    hpre_c _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hsz_old : ∀ c < nc.toNat, dk6Sz scrc c = dk6Sz scra c := fun c hc => by
    dsimp only [dk6Sz, dk6Meta]; rw [hmv_c, hmv_a, (hcl_old c hc).2.1]
  have hoff_old : ∀ c < nc.toNat, dk6Off scrc c = dk6Off scra c := fun c hc => by
    dsimp only [dk6Off]; rw [hmv_c, hmv_a, (hcl_old c hc).1]
  have haux_old : ∀ c < nc.toNat, dk6Aux scrc c = dk6Aux scra c := fun c hc => by
    dsimp only [dk6Aux]; rw [hmv_c, hmv_a, (hcl_old c hc).2.2]
  have hlrn_old : ∀ c < nc.toNat, dk6IsLrn scrc c = dk6IsLrn scra c := fun c hc => by
    dsimp only [dk6IsLrn, dk6Meta]; rw [hmv_c, hmv_a, (hcl_old c hc).2.1]
  have hend_old : ∀ c < nc.toNat, dk6End scrc c = dk6End scra c := fun c hc => by
    dsimp only [dk6End]; rw [hoff_old c hc, hsz_old c hc, haux_old c hc]
    have hmeta : dk6Meta scrc c = dk6Meta scra c := by
      dsimp only [dk6Meta]; rw [hmv_c, hmv_a, (hcl_old c hc).2.1]
    rw [hmeta]
  have hlit_old : ∀ c < nc.toNat, ∀ k < dk6Sz scra c, dk6Lit scrc c k = dk6Lit scra c k := by
    intro c hc k hk
    have hend_le : dk6End scra c ≤ alen.toNat := by
      have := (hinva.2.1.2.2.1 c (by rw [hnc_a]; exact hc)).1; rwa [hal_a] at this
    dsimp only [dk6End] at hend_le
    dsimp only [dk6Lit]; rw [hmv_c, hmv_a, hoff_old c hc]
    have hlt : dk6Off scra c + k < alen.toNat := by split at hend_le <;> omega
    rw [show 4224 + 47 * mv.toNat + dk6Off scra c + k =
      4224 + 47 * mv.toNat + (dk6Off scra c + k) by omega, har_old _ hlt]
  have hant_old : ∀ c < nc.toNat, dk6IsLrn scra c → ∀ j < dk6Aux scra c,
      dk6Ant scrc c j = dk6Ant scra c j := by
    intro c hc hlrn j hj
    have hend_le : dk6End scra c ≤ alen.toNat := by
      have := (hinva.2.1.2.2.1 c (by rw [hnc_a]; exact hc)).1; rwa [hal_a] at this
    dsimp only [dk6End] at hend_le
    have hlrn' : (dk6Meta scra c &&& 0x40000000#32) ≠ 0#32 := hlrn
    have hite : (if (dk6Meta scra c &&& 0x40000000#32) ≠ 0#32 then dk6Aux scra c else 0) =
        dk6Aux scra c := by split <;> first | rfl | contradiction
    rw [hite] at hend_le
    dsimp only [dk6Ant]; rw [hmv_c, hmv_a, hoff_old c hc, hsz_old c hc]
    have hlt : dk6Off scra c + dk6Sz scra c + j < alen.toNat := by omega
    rw [show 4224 + 47 * mv.toNat + dk6Off scra c + dk6Sz scra c + j =
      4224 + 47 * mv.toNat + (dk6Off scra c + dk6Sz scra c + j) by omega, har_old _ hlt]
  have hsat_old : ∀ β c, c < nc.toNat → (dk6Sat β scrc c ↔ dk6Sat β scra c) := by
    intro β c hc; dsimp only [dk6Sat]
    constructor <;> rintro ⟨k, hk, hev⟩
    · rw [hsz_old c hc] at hk; exact ⟨k, hk, by rw [← hlit_old c hc k hk]; exact hev⟩
    · exact ⟨k, by rw [hsz_old c hc]; exact hk, by rw [hlit_old c hc k hk]; exact hev⟩
  have hcm_sz : ((nkl ||| 1073741824#32) &&& 65535#32).toNat = nkl.toNat := by
    rw [BitVec.toNat_and, BitVec.toNat_or, show (1073741824#32 : BitVec 32).toNat = 2 ^ 30 from rfl,
      show (65535#32 : BitVec 32).toNat = 2 ^ 16 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
      Nat.or_mod_two_pow, show 2 ^ 30 % 2 ^ 16 = 0 from by decide, Nat.or_zero]
    exact Nat.mod_eq_of_lt (by omega)
  have hcm_lrn : ((nkl ||| 1073741824#32) &&& 1073741824#32) ≠ 0#32 := by
    intro h0
    have h1 := congrArg (fun v => v.getLsbD 30) h0
    simp at h1
  have hsz_nc : dk6Sz scrc nc.toNat = nkl.toNat := by
    dsimp only [dk6Sz, dk6Meta]; rw [hmv_c, hmv_a, hmt_nc, Option.getD_some]; exact hcm_sz
  have hlrn_nc : dk6IsLrn scrc nc.toNat := by
    dsimp only [dk6IsLrn, dk6Meta]; rw [hmv_c, hmv_a, hmt_nc, Option.getD_some]; exact hcm_lrn
  have hoff_nc : dk6Off scrc nc.toNat = alen.toNat := by
    dsimp only [dk6Off]; rw [hmv_c, hmv_a, hof_nc, Option.getD_some]
  have haux_nc : dk6Aux scrc nc.toNat = nres.toNat := by
    dsimp only [dk6Aux]; rw [hmv_c, hmv_a, hax_nc, Option.getD_some]
  have hlit_nc : ∀ k < nkl.toNat,
      dk6Lit scrc nc.toNat k = (scra[4224 + 8 * mv.toNat + k]?.getD 0#32).toNat := by
    intro k hk; dsimp only [dk6Lit]; rw [hmv_c, hmv_a, hoff_nc]
    rw [hpres _ (by omega) (by omega) (by omega) (by omega) (by omega), hkl_cp k hk]
  have hant_nc : ∀ r < nres.toNat,
      dk6Ant scrc nc.toNat r = (scra[4224 + 43 * mv.toNat + r]?.getD 0#32).toNat := by
    intro r hr; dsimp only [dk6Ant]; rw [hmv_c, hmv_a, hoff_nc, hsz_nc]
    rw [hpres _ (by omega) (by omega) (by omega) (by omega) (by omega), hres_cp r hr]
  have hcl_c : DefK6ClausesOk scrc := by
    refine ⟨by rw [hnv_c, hmv_c]; exact hinva.2.1.1,
      by rw [honc_c, hnc_c, Option.getD_some, hnc1]
         have := hinva.2.1.2.1; rw [hnc_a] at this; omega,
      fun c hc => ?_, fun c1 c2 h12 h2 => ?_⟩
    · rw [hnc_c, Option.getD_some, hnc1] at hc
      by_cases hlt : c < nc.toNat
      · have h0 := hinva.2.1.2.2.1 c (by rw [hnc_a]; exact hlt)
        refine ⟨by rw [hend_old c hlt, hal_c, Option.getD_some, hal_sum]
                   have := h0.1; rw [hal_a] at this; omega,
          fun k hk => by
            rw [hsz_old c hlt] at hk; rw [hlit_old c hlt k hk, hnv_c]; exact h0.2.1 k hk,
          by rw [honc_c, hlrn_old c hlt]; exact h0.2.2.1,
          fun hlrn => by
            rw [hlrn_old c hlt] at hlrn
            have ha0 := h0.2.2.2 hlrn
            refine ⟨fun j hj => by
                rw [haux_old c hlt] at hj; rw [hant_old c hlt hlrn j hj]; exact ha0.1 j hj,
              fun β hβ => (hsat_old β c hlt).mpr (ha0.2 β fun j hj => by
                have hltj : dk6Ant scra c j < nc.toNat := Nat.lt_trans (ha0.1 j hj) hlt
                have h1 := hβ j (by rw [haux_old c hlt]; exact hj)
                rw [hant_old c hlt hlrn j hj] at h1
                exact (hsat_old β _ hltj).mp h1)⟩⟩
      · have hceq : c = nc.toNat := by omega
        subst hceq
        refine ⟨by dsimp only [dk6End]; rw [hoff_nc, hsz_nc, haux_nc]
                   have hlrn' : (dk6Meta scrc nc.toNat &&& 0x40000000#32) ≠ 0#32 := hlrn_nc
                   have hite : (if (dk6Meta scrc nc.toNat &&& 0x40000000#32) ≠ 0#32
                       then nres.toNat else 0) = nres.toNat := by
                     split <;> first | rfl | contradiction
                   rw [hite, hal_c, Option.getD_some, hal_sum]; omega,
          fun k hk => by
            rw [hsz_nc] at hk; rw [hlit_nc k hk, hnv_c]
            have := hkl_lt k hk; rwa [hmv_a] at this,
          by rw [honc_c]; constructor
             · intro hlt_o; have := hinva.2.1.2.1; rw [hnc_a] at this; omega
             · intro hn; exact absurd hlrn_nc hn,
          fun _ => ⟨fun r hr => by
              rw [haux_nc] at hr; rw [hant_nc r hr]
              have := hres_lt r hr; rwa [hmv_a, hnc_a] at this,
            fun β hβ => by
              have hβ' : ∀ r < nres.toNat,
                  dk6Sat β scra (scra[4224 + 43 * mv.toNat + r]?.getD 0#32).toNat := by
                intro r hr
                have h1 := hβ r (by rw [haux_nc]; exact hr)
                rw [hant_nc r hr] at h1
                have hr_lt : (scra[4224 + 43 * mv.toNat + r]?.getD 0#32).toNat < nc.toNat := by
                  have := hres_lt r hr; rwa [hmv_a, hnc_a] at this
                exact (hsat_old β _ hr_lt).mp h1
              obtain ⟨k, hk, hev⟩ := hent β (by simpa only [hmv_a] using hβ')
              exact ⟨k, by rw [hsz_nc]; exact hk, by rw [hlit_nc k hk]; rwa [hmv_a] at hev⟩⟩⟩
    · rw [hnc_c, Option.getD_some, hnc1] at h2
      by_cases hlt2 : c2 < nc.toNat
      · rw [hend_old c1 (Nat.lt_trans h12 hlt2), hoff_old c2 hlt2]
        exact hinva.2.1.2.2.2 c1 c2 h12 (by rw [hnc_a]; exact hlt2)
      · have hc2 : c2 = nc.toNat := by omega
        subst hc2
        rw [hend_old c1 h12, hoff_nc]
        have := (hinva.2.1.2.2.1 c1 (by rw [hnc_a]; exact h12)).1
        rwa [hal_a] at this
  have hu_c : DefK6UnitsOk scrc :=
    dk6_units_congr hmv_c
      (by rw [hnc_c, Option.getD_some, hnc_a, hnc1]; omega)
      (hpre_c fkhNunits (by unfold fkhNunits; omega) (by decide) (by decide)
        (by unfold fkhNunits; omega) (by unfold fkhNunits; omega) (by unfold fkhNunits; omega))
      (fun u hu => by
        have hnu_le := hinva.2.2.1.1; rw [hmv_a] at hnu_le ⊢
        exact hpre_c _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
      (fun c hc => by rw [hmv_a, hnc_a] at *; rw [(hcl_old c hc).2.1])
      hinva.2.2.1
  have hw_c : ∃ chains, DefK6WatchesOkWith scrc chains ∧
      2 * nc.toNat ∉ chains.flatten ∧ 2 * nc.toNat + 1 ∉ chains.flatten := by
    obtain ⟨chains, hch⟩ := hinva.2.2.2.1
    refine ⟨chains, dk6_watches_congr hmv_c hnv_c
      (by rw [hnc_c, Option.getD_some, hnc_a, hnc1]; omega)
      (fun l hl => by
        have hnv_le := hinva.2.1.1; rw [hmv_a] at hnv_le ⊢
        exact ⟨hpre_c _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
          hpre_c _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)⟩)
      (fun w hw => by
        rw [hmv_a, hnc_a] at *
        exact ⟨hpre_c _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
          hpre_c _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)⟩)
      (fun c hc => by
        rw [hnc_a] at hc
        exact ⟨hsz_old c hc, fun hge => ⟨hlit_old c hc 0 (by omega), hlit_old c hc 1 (by omega)⟩⟩)
      hch, ?_, ?_⟩
    · intro hmem
      obtain ⟨ch, hch_mem, hw_in⟩ := List.mem_flatten.mp hmem
      obtain ⟨l, hl, rfl⟩ := List.mem_iff_getElem.mp hch_mem
      have hhl : l < 2 * (scra[fkhNv]?.getD 0#32).toNat := by rw [← hch.1]; exact hl
      have hinfo := (hch.2.2.2.1 l hhl (2 * nc.toNat)
        (by rw [List.getElem?_eq_getElem hl, Option.getD_some]; exact hw_in)).1
      rw [hnc_a] at hinfo; omega
    · intro hmem
      obtain ⟨ch, hch_mem, hw_in⟩ := List.mem_flatten.mp hmem
      obtain ⟨l, hl, rfl⟩ := List.mem_iff_getElem.mp hch_mem
      have hhl : l < 2 * (scra[fkhNv]?.getD 0#32).toNat := by rw [← hch.1]; exact hl
      have hinfo := (hch.2.2.2.1 l hhl (2 * nc.toNat + 1)
        (by rw [List.getElem?_eq_getElem hl, Option.getD_some]; exact hw_in)).1
      rw [hnc_a] at hinfo; omega
  have htr_c : DefK6TrailOk scrc :=
    dk6_trail_congr hmv_c hnv_c
      (by rw [hnc_c, Option.getD_some, hnc_a, hnc1]; omega)
      (hpre_c fkhLvl (by unfold fkhLvl; omega) (by decide) (by decide)
        (by unfold fkhLvl; omega) (by unfold fkhLvl; omega) (by unfold fkhLvl; omega))
      (hpre_c fkhTrlEnd (by unfold fkhTrlEnd; omega) (by decide) (by decide)
        (by unfold fkhTrlEnd; omega) (by unfold fkhTrlEnd; omega) (by unfold fkhTrlEnd; omega))
      (hpre_c fkhIncons (by unfold fkhIncons; omega) (by decide) (by decide)
        (by unfold fkhIncons; omega) (by unfold fkhIncons; omega) (by unfold fkhIncons; omega))
      (fun v hv => by
        have hnv_le := hinva.2.1.1; rw [hmv_a] at hnv_le ⊢
        exact ⟨hpre_c _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
          hpre_c _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)⟩)
      (fun i hi => by
        have hnv_le := hinva.2.1.1; have hte_le := hinva.2.2.2.2.1.1; rw [hmv_a] at hnv_le ⊢
        exact hpre_c _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
      (fun l hl => by
        have hnv_le := hinva.2.1.1; rw [hmv_a] at hnv_le ⊢
        exact hpre_c _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
      (fun c hc => by
        rw [hnc_a] at hc
        exact ⟨hsz_old c hc,
          fun j hj => ⟨j, hj, hlit_old c hc j hj⟩,
          fun l ⟨m, hm, hlm⟩ =>
            ⟨m, by rw [hsz_old c hc]; exact hm, by rw [hlit_old c hc m hm]; exact hlm⟩⟩)
      hinva.2.2.2.2.1
  have hfl_c : DefK6FlagsClean scrc :=
    dk6_flagsClean_congr hmv_c hnv_c
      (fun v hv => by
        have hnv_le := hinva.2.1.1; rw [hmv_a] at hnv_le ⊢
        rw [hpre_c _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)])
      hinva.2.2.2.2.2
  have horig_ac : DefK6OrigPres scra scrc :=
    ⟨honc_c, hmv_c, fun c hc => by
      have hc_nc : c < nc.toNat := by have := hinva.2.1.2.1; rw [hnc_a] at this; omega
      exact ⟨haux_old c hc_nc, hsz_old c hc_nc, fun k hk => ⟨k, by rw [hsz_old c hc_nc]; exact hk,
        hlit_old c hc_nc k hk⟩⟩⟩
  refine ⟨hcl_c, hu_c, hw_c, htr_c, hfl_c, dk6_origPres_trans horiga horig_ac,
    hsz_nc, hlit_nc, fun idx hlt h1 h2 =>
      hpre_c idx (by omega) h2 h1 (by omega) (by omega) (by omega)⟩

/-- Semantic preservation across `D7c` unit push (`nkl = 1`, `nu < 2 * mv`). -/
private theorem dk6_inv_of_ana_unit_push {scr0 scrc : List (BitVec 32)}
    {mv nc nu : BitVec 32} (hok : FidK6BufOk scrc)
    (hmv : scrc[fkhMaxV]?.getD 0#32 = mv) (hnc_gt : nc.toNat < (scrc[fkhNc]?.getD 0#32).toNat)
    (hnu : scrc[fkhNunits]?.getD 0#32 = nu) (hnu_lt : nu.toNat < 2 * mv.toNat)
    (hsz1 : dk6Sz scrc nc.toNat = 1)
    (hinv : DefK6Inv scrc) (horig : DefK6OrigPres scr0 scrc) :
    let scrd := (scrc.set (4224 + 41 * mv.toNat + nu.toNat) nc).set 4211 (nu + 1#32)
    DefK6Inv scrd ∧ DefK6OrigPres scr0 scrd ∧
    dk6Sz scrd nc.toNat = 1 ∧ dk6Lit scrd nc.toNat 0 = dk6Lit scrc nc.toNat 0 ∧
    (∀ idx < 4224 + 29 * mv.toNat, idx ≠ fkhNunits → scrd[idx]? = scrc[idx]?) := by
  intro scrd
  have hfit := fidK6BufOk_fit hok; rw [hmv] at hfit
  have hmv_lo := fidK6BufOk_mv_lo hok; rw [hmv] at hmv_lo
  have hmv_hi := fidK6BufOk_mv_hi hok; rw [hmv] at hmv_hi
  have hnc_le := fidK6BufOk_nc_le hok; rw [hmv] at hnc_le
  have hnu1 : (nu + 1#32).toNat = nu.toNat + 1 := scr_bv32_add1 (by omega)
  have hne : ∀ idx, idx ≠ 4211 → idx ≠ 4224 + 41 * mv.toNat + nu.toNat →
      scrd[idx]? = scrc[idx]? := by
    intro idx h1 h2; dsimp only [scrd]
    rw [List.getElem?_set_ne h1.symm, List.getElem?_set_ne h2.symm]
  have hmv_d : scrd[fkhMaxV]? = scrc[fkhMaxV]? :=
    hne fkhMaxV (by decide) (by unfold fkhMaxV; omega)
  have hnv_d : scrd[fkhNv]? = scrc[fkhNv]? :=
    hne fkhNv (by decide) (by unfold fkhNv; omega)
  have hnc_d : scrd[fkhNc]? = scrc[fkhNc]? :=
    hne fkhNc (by decide) (by unfold fkhNc; omega)
  have hcl_eq : ∀ c < (scrc[fkhNc]?.getD 0#32).toNat,
      scrd[4224 + 29 * (scrc[fkhMaxV]?.getD 0#32).toNat + c]? =
        scrc[4224 + 29 * (scrc[fkhMaxV]?.getD 0#32).toNat + c]? ∧
      scrd[4224 + 33 * (scrc[fkhMaxV]?.getD 0#32).toNat + c]? =
        scrc[4224 + 33 * (scrc[fkhMaxV]?.getD 0#32).toNat + c]? ∧
      scrd[4224 + 37 * (scrc[fkhMaxV]?.getD 0#32).toNat + c]? =
        scrc[4224 + 37 * (scrc[fkhMaxV]?.getD 0#32).toNat + c]? := fun c hc => by
    rw [hmv]
    exact ⟨hne _ (by omega) (by omega), hne _ (by omega) (by omega), hne _ (by omega) (by omega)⟩
  have hsz_eq : ∀ c < (scrc[fkhNc]?.getD 0#32).toNat, dk6Sz scrd c = dk6Sz scrc c := fun c hc => by
    dsimp only [dk6Sz, dk6Meta]; rw [hmv_d, (hcl_eq c hc).2.1]
  have hlit_eq : ∀ c < (scrc[fkhNc]?.getD 0#32).toNat, ∀ k,
      dk6Lit scrd c k = dk6Lit scrc c k := fun c hc k => by
    dsimp only [dk6Lit, dk6Off]; rw [hmv_d, (hcl_eq c hc).1]
    have hidx_ne : 4224 + 47 * (scrc[fkhMaxV]?.getD 0#32).toNat +
        (scrc[4224 + 29 * (scrc[fkhMaxV]?.getD 0#32).toNat + c]?.getD 0#32).toNat + k ≠
        4224 + 41 * mv.toNat + nu.toNat := by rw [hmv]; omega
    exact congrArg (fun o => (o.getD 0#32).toNat) (hne _ (by omega) hidx_ne)
  have hbuf_d : FidK6BufOk scrd :=
    fidK6BufOk_of_pres hok (by dsimp only [scrd]; simp) hmv_d hnc_d
      (hne fkhAlen (by decide) (by unfold fkhAlen; omega))
      (hne fkhAcap (by decide) (by unfold fkhAcap; omega))
      (fun c hc => ⟨(hcl_eq c hc).1, by rw [(hcl_eq c hc).2.1], by rw [(hcl_eq c hc).2.1],
        (hcl_eq c hc).2.2⟩)
  have hcl_d : DefK6ClausesOk scrd :=
    dk6_clauses_congr hmv_d hnv_d hnc_d (hne fkhOrigNc (by decide) (by unfold fkhOrigNc; omega))
      (hne fkhAlen (by decide) (by unfold fkhAlen; omega)) hcl_eq
      (fun k _ => hne _ (by omega) (by rw [hmv]; omega)) hinv.2.1
  have h4211_d : scrd[fkhNunits]? = some (nu + 1#32) := by
    dsimp only [scrd, fkhNunits]; apply List.getElem?_set_self; rw [List.length_set]; omega
  have hu_d : DefK6UnitsOk scrd := by
    refine ⟨by rw [h4211_d, Option.getD_some, hmv_d, hmv, hnu1]; omega, fun ui hui => ?_⟩
    rw [h4211_d, Option.getD_some, hnu1] at hui
    rw [hmv_d, hmv, hnc_d]
    by_cases hlt : ui < nu.toNat
    · have h0 := hinv.2.2.1.2 ui (by rw [hnu]; exact hlt)
      rw [hmv] at h0
      have hget : scrd[4224 + 41 * mv.toNat + ui]? = scrc[4224 + 41 * mv.toNat + ui]? :=
        hne _ (by omega) (by omega)
      rw [hget]
      refine ⟨h0.1, ?_⟩
      rw [hsz_eq _ h0.1]; exact h0.2
    · have hui_eq : ui = nu.toNat := by omega
      subst hui_eq
      have hget : scrd[4224 + 41 * mv.toNat + nu.toNat]? = some nc := by
        dsimp only [scrd]; rw [List.getElem?_set_ne (by omega)]
        apply List.getElem?_set_self; omega
      rw [hget, Option.getD_some]
      exact ⟨hnc_gt, by rw [hsz_eq _ hnc_gt]; exact hsz1⟩
  have hnv_le := hinv.2.1.1; rw [hmv] at hnv_le
  have hte_le := hinv.2.2.2.2.1.1
  have hw_d : DefK6WatchesOk scrd :=
    let ⟨chs, hch⟩ := hinv.2.2.2.1
    ⟨chs, dk6_watches_congr hmv_d hnv_d (by rw [hnc_d]; exact Nat.le_refl _)
      (fun _ _ => by rw [hmv]; exact ⟨hne _ (by omega) (by omega), hne _ (by omega) (by omega)⟩)
      (fun _ _ => by rw [hmv]; exact ⟨hne _ (by omega) (by omega), hne _ (by omega) (by omega)⟩)
      (fun c hc => ⟨hsz_eq c hc, fun _ => ⟨hlit_eq c hc 0, hlit_eq c hc 1⟩⟩) hch⟩
  have htr_d : DefK6TrailOk scrd :=
    dk6_trail_congr hmv_d hnv_d (by rw [hnc_d]; exact Nat.le_refl _)
      (hne fkhLvl (by decide) (by unfold fkhLvl; omega))
      (hne fkhTrlEnd (by decide) (by unfold fkhTrlEnd; omega))
      (hne fkhIncons (by decide) (by unfold fkhIncons; omega))
      (fun _ _ => by rw [hmv]; exact ⟨hne _ (by omega) (by omega), hne _ (by omega) (by omega)⟩)
      (fun _ _ => by rw [hmv]; exact hne _ (by omega) (by omega))
      (fun _ _ => by rw [hmv]; exact hne _ (by omega) (by omega))
      (fun c hc => ⟨hsz_eq c hc, fun j hj => ⟨j, hj, hlit_eq c hc j⟩,
        fun l ⟨m, hm, hlm⟩ =>
          ⟨m, by rw [hsz_eq c hc]; exact hm, by rw [hlit_eq c hc m]; exact hlm⟩⟩)
      hinv.2.2.2.2.1
  have hfl_d : DefK6FlagsClean scrd :=
    dk6_flagsClean_congr hmv_d hnv_d (fun _ _ => by rw [hmv, hne _ (by omega) (by omega)])
      hinv.2.2.2.2.2
  have horig_cd : DefK6OrigPres scrc scrd :=
    ⟨hne fkhOrigNc (by decide) (by unfold fkhOrigNc; omega), hmv_d, fun c hc => by
      have hc_nc := Nat.lt_of_lt_of_le hc hinv.2.1.2.1
      exact ⟨by dsimp only [dk6Aux]; rw [hmv_d, (hcl_eq c hc_nc).2.2], hsz_eq c hc_nc,
        fun k hk => ⟨k, by rw [hsz_eq c hc_nc]; exact hk, hlit_eq c hc_nc k⟩⟩⟩
  exact ⟨⟨hbuf_d, hcl_d, hu_d, hw_d, htr_d, hfl_d⟩, dk6_origPres_trans horig horig_cd,
    by rw [hsz_eq _ hnc_gt]; exact hsz1, hlit_eq _ hnc_gt 0,
    fun idx hlt h1 => hne idx h1 (by omega)⟩

/-- Semantic preservation across `kissat_def_kitten_watch` for the new learned clause `nc`. -/
private theorem dk6_inv_of_ana_watch {scr0 scrc scrd : List (BitVec 32)}
    {mv nc l0 l1 nkl : BitVec 32}
    (hok_d : FidK6BufOk scrd)
    (hmv : scrc[fkhMaxV]?.getD 0#32 = mv) (hnc_gt : nc.toNat < (scrc[fkhNc]?.getD 0#32).toNat)
    (hl0 : l0.toNat = dk6Lit scrc nc.toNat 0) (hl1 : l1.toNat = dk6Lit scrc nc.toNat 1)
    (hl0_lt : l0.toNat < 2 * (scrc[fkhNv]?.getD 0#32).toNat)
    (hl1_lt : l1.toNat < 2 * (scrc[fkhNv]?.getD 0#32).toNat)
    (hsz_eq : dk6Sz scrc nc.toNat = nkl.toNat) (hnkl_ge2 : 2 ≤ nkl.toNat)
    (hcl : DefK6ClausesOk scrc) (hu : DefK6UnitsOk scrc) (htr : DefK6TrailOk scrc)
    (hfl : DefK6FlagsClean scrc) (horig : DefK6OrigPres scr0 scrc)
    (hch_ex : ∃ chains, DefK6WatchesOkWith scrc chains ∧
      2 * nc.toNat ∉ chains.flatten ∧ 2 * nc.toNat + 1 ∉ chains.flatten)
    (hfr : ∀ idx < scrc.length,
      (idx < 4224 + 11 * mv.toNat ∨
        (4224 + 29 * mv.toNat ≤ idx ∧ idx < 4224 + 45 * mv.toNat) ∨
        4224 + 47 * mv.toNat ≤ idx) → scrd[idx]? = scrc[idx]?)
    (hwp : DefK6WatchPost scrc nc l0 l1 nkl scrd) (hfit : 4224 + 47 * mv.toNat ≤ scrc.length)
    (hfit_ac : 4224 + 47 * mv.toNat + (scrc[fkhAcap]?.getD 0#32).toNat ≤ scrc.length) :
    DefK6Inv scrd ∧ DefK6OrigPres scr0 scrd ∧
    dk6Sz scrd nc.toNat = nkl.toNat ∧
    (∀ k < nkl.toNat, dk6Lit scrd nc.toNat k = dk6Lit scrc nc.toNat k) ∧
    (∀ idx < 4224 + 11 * mv.toNat, scrd[idx]? = scrc[idx]?) := by
  have hmv_d : scrd[fkhMaxV]? = scrc[fkhMaxV]? :=
    hfr fkhMaxV (by unfold fkhMaxV; omega) (Or.inl (by unfold fkhMaxV; omega))
  have hnv_d : scrd[fkhNv]? = scrc[fkhNv]? :=
    hfr fkhNv (by unfold fkhNv; omega) (Or.inl (by unfold fkhNv; omega))
  have hnc_d : scrd[fkhNc]? = scrc[fkhNc]? :=
    hfr fkhNc (by unfold fkhNc; omega) (Or.inl (by unfold fkhNc; omega))
  have hnc_le : (scrc[fkhNc]?.getD 0#32).toNat ≤ 4 * mv.toNat := by
    have := fidK6BufOk_nc_le hok_d; rwa [hmv_d, hnc_d, hmv] at this
  have hcl_eq : ∀ c < (scrc[fkhNc]?.getD 0#32).toNat,
      scrd[4224 + 29 * (scrc[fkhMaxV]?.getD 0#32).toNat + c]? =
        scrc[4224 + 29 * (scrc[fkhMaxV]?.getD 0#32).toNat + c]? ∧
      scrd[4224 + 33 * (scrc[fkhMaxV]?.getD 0#32).toNat + c]? =
        scrc[4224 + 33 * (scrc[fkhMaxV]?.getD 0#32).toNat + c]? ∧
      scrd[4224 + 37 * (scrc[fkhMaxV]?.getD 0#32).toNat + c]? =
        scrc[4224 + 37 * (scrc[fkhMaxV]?.getD 0#32).toNat + c]? := fun c hc => by
    rw [hmv]
    exact ⟨hfr _ (by omega) (Or.inr (Or.inl ⟨by omega, by omega⟩)),
      hfr _ (by omega) (Or.inr (Or.inl ⟨by omega, by omega⟩)),
      hfr _ (by omega) (Or.inr (Or.inl ⟨by omega, by omega⟩))⟩
  have har_eq : ∀ k < (scrc[fkhAlen]?.getD 0#32).toNat,
      scrd[4224 + 47 * (scrc[fkhMaxV]?.getD 0#32).toNat + k]? =
        scrc[4224 + 47 * (scrc[fkhMaxV]?.getD 0#32).toNat + k]? := fun k hk => by
    have hal_le : (scrc[fkhAlen]?.getD 0#32).toNat ≤ (scrc[fkhAcap]?.getD 0#32).toNat := by
      have := fidK6BufOk_alen_le hok_d
      rwa [hfr fkhAlen (by unfold fkhAlen; omega) (Or.inl (by unfold fkhAlen; omega)),
        hfr fkhAcap (by unfold fkhAcap; omega) (Or.inl (by unfold fkhAcap; omega))] at this
    rw [hmv]; exact hfr _ (by omega) (Or.inr (Or.inr (by omega)))
  have hsz_c : ∀ c < (scrc[fkhNc]?.getD 0#32).toNat, dk6Sz scrd c = dk6Sz scrc c := fun c hc => by
    dsimp only [dk6Sz, dk6Meta]; rw [hmv_d, (hcl_eq c hc).2.1]
  have hlit_c : ∀ c < (scrc[fkhNc]?.getD 0#32).toNat, ∀ k < dk6Sz scrc c,
      dk6Lit scrd c k = dk6Lit scrc c k := fun c hc k hk => by
    have hend_le := (hcl.2.2.1 c hc).1
    dsimp only [dk6End] at hend_le
    dsimp only [dk6Lit, dk6Off]; rw [hmv_d, (hcl_eq c hc).1]
    have hlt : (scrc[4224 + 29 * (scrc[fkhMaxV]?.getD 0#32).toNat + c]?.getD 0#32).toNat + k <
        (scrc[fkhAlen]?.getD 0#32).toNat := by
          dsimp only [dk6Off] at hend_le; split at hend_le <;> omega
    have h1 := har_eq _ hlt
    rw [show 4224 + 47 * (scrc[fkhMaxV]?.getD 0#32).toNat +
      ((scrc[4224 + 29 * (scrc[fkhMaxV]?.getD 0#32).toNat + c]?.getD 0#32).toNat + k) =
      4224 + 47 * (scrc[fkhMaxV]?.getD 0#32).toNat +
      (scrc[4224 + 29 * (scrc[fkhMaxV]?.getD 0#32).toNat + c]?.getD 0#32).toNat + k by omega] at h1
    rw [h1]
  have hcl_d : DefK6ClausesOk scrd :=
    dk6_clauses_congr hmv_d hnv_d hnc_d
      (hfr fkhOrigNc (by unfold fkhOrigNc; omega) (Or.inl (by unfold fkhOrigNc; omega)))
      (hfr fkhAlen (by unfold fkhAlen; omega) (Or.inl (by unfold fkhAlen; omega)))
      hcl_eq har_eq hcl
  have hu_d : DefK6UnitsOk scrd :=
    dk6_units_congr hmv_d (by rw [hnc_d]; exact Nat.le_refl _)
      (hfr fkhNunits (by unfold fkhNunits; omega) (Or.inl (by unfold fkhNunits; omega)))
      (fun u hui => by
        have hnu_le := hu.1; rw [hmv] at hnu_le ⊢
        exact hfr _ (by omega) (Or.inr (Or.inl ⟨by omega, by omega⟩)))
      (fun c hc => by rw [(hcl_eq c hc).2.1]) hu
  have hw_d : DefK6WatchesOk scrd := by
    obtain ⟨chains, hch, hne0, hne1⟩ := hch_ex
    exact ⟨dk6WatchChains chains l0.toNat l1.toNat nc.toNat,
      hwp chains hch hcl.1 hnc_gt hl0_lt hl1_lt (by rw [hsz_eq]; exact hnkl_ge2)
        hsz_eq.symm hl0 hl1 hne0 hne1⟩
  have htr_d : DefK6TrailOk scrd :=
    dk6_trail_congr hmv_d hnv_d (by rw [hnc_d]; exact Nat.le_refl _)
      (hfr fkhLvl (by unfold fkhLvl; omega) (Or.inl (by unfold fkhLvl; omega)))
      (hfr fkhTrlEnd (by unfold fkhTrlEnd; omega) (Or.inl (by unfold fkhTrlEnd; omega)))
      (hfr fkhIncons (by unfold fkhIncons; omega) (Or.inl (by unfold fkhIncons; omega)))
      (fun v hv => by
        have hnv_le := hcl.1; rw [hmv] at hnv_le ⊢
        exact ⟨hfr _ (by omega) (Or.inl (by omega)), hfr _ (by omega) (Or.inl (by omega))⟩)
      (fun i hi => by
        have hnv_le := hcl.1; have hte_le := htr.1; rw [hmv] at hnv_le ⊢
        exact hfr _ (by omega) (Or.inl (by omega)))
      (fun l hl => by
        have hnv_le := hcl.1; rw [hmv] at hnv_le ⊢
        exact hfr _ (by omega) (Or.inl (by omega)))
      (fun c hc => ⟨hsz_c c hc, fun j hj => ⟨j, hj, hlit_c c hc j hj⟩,
        fun l ⟨m, hm, hlm⟩ =>
          ⟨m, by rw [hsz_c c hc]; exact hm, by rw [hlit_c c hc m hm]; exact hlm⟩⟩)
      htr
  have hfl_d : DefK6FlagsClean scrd :=
    dk6_flagsClean_congr hmv_d hnv_d (fun v hv => by
      have hnv_le := hcl.1; rw [hmv] at hnv_le ⊢
      rw [hfr _ (by omega) (Or.inl (by omega))]) hfl
  have horig_cd : DefK6OrigPres scrc scrd :=
    ⟨hfr fkhOrigNc (by unfold fkhOrigNc; omega) (Or.inl (by unfold fkhOrigNc; omega)), hmv_d,
      fun c hc => by
        have hc_nc := Nat.lt_of_lt_of_le hc hcl.2.1
        exact ⟨by dsimp only [dk6Aux]; rw [hmv_d, (hcl_eq c hc_nc).2.2], hsz_c c hc_nc,
          fun k hk => ⟨k, by rw [hsz_c c hc_nc]; exact hk, hlit_c c hc_nc k hk⟩⟩⟩
  exact ⟨⟨hok_d, hcl_d, hu_d, hw_d, htr_d, hfl_d⟩, dk6_origPres_trans horig horig_cd,
    by rw [hsz_c _ hnc_gt]; exact hsz_eq,
    fun k hk => hlit_c _ hnc_gt k (by rw [hsz_eq]; exact hk),
    fun idx hlt => hfr idx (by omega) (Or.inl hlt)⟩

/-- After `backtrack(h, jlvl)`, establishes `DefK6AssignPre scre uip nc` and `DefK6OrigPres`. -/
private theorem dk6_assign_pre_after_bt {scr0 scrd scre : List (BitVec 32)}
    {mv nc uip jlvl nkl : BitVec 32} (_hok_e : FidK6BufOk scre)
    (hmv : scrd[fkhMaxV]?.getD 0#32 = mv) (hnc_gt : nc.toNat < (scrd[fkhNc]?.getD 0#32).toNat)
    (hinv_d : DefK6Inv scrd) (horig_d : DefK6OrigPres scr0 scrd)
    (huip_lt : uip.toNat < 2 * (scrd[fkhNv]?.getD 0#32).toNat)
    (hjlvl_lt : jlvl.toNat < (scrd[fkhLvl]?.getD 0#32).toNat)
    (huip_lvl : (scrd[4224 + uip.toNat / 2]?.getD 0#32).toNat = (scrd[fkhLvl]?.getD 0#32).toNat)
    (hjlvl_ex : jlvl = 0#32 ∨
      ∃ i < (scrd[fkhTrlEnd]?.getD 0#32).toNat,
        scrd[4224 + (scrd[4224 + 5 * mv.toNat + i]?.getD 0#32).toNat / 2]?.getD 0#32 = jlvl)
    (hnkl_lo : 1 ≤ nkl.toNat) (hsz_d : dk6Sz scrd nc.toNat = nkl.toNat)
    (hlit0 : dk6Lit scrd nc.toNat 0 = uip.toNat)
    (hlit_rest : ∀ k, 1 ≤ k → k < nkl.toNat →
      let l := dk6Lit scrd nc.toNat k
      (scrd[4224 + l / 2]?.getD 0#32).toNat ≤ jlvl.toNat ∧
      ∃ j < (scrd[fkhTrlEnd]?.getD 0#32).toNat,
        (scrd[4224 + 5 * mv.toNat + j]?.getD 0#32).toNat = l ^^^ 1)
    (hfr : ∀ idx < scrd.length,
      (idx < 4195 ∨ (4199 ≤ idx ∧ idx < 4202) ∨ (4203 ≤ idx ∧ idx < 4224) ∨
        (4224 + 2 * mv.toNat ≤ idx ∧ idx < 4224 + 9 * mv.toNat) ∨
        4224 + 11 * mv.toNat ≤ idx) → scre[idx]? = scrd[idx]?)
    (hbt : DefK6BtPost scrd jlvl scre) :
    DefK6AssignPre scre uip nc ∧ DefK6OrigPres scr0 scre ∧
    (∀ cid < (scrd[fkhNc]?.getD 0#32).toNat, dk6Sz scre cid = dk6Sz scrd cid) := by
  have hfit := fidK6BufOk_fit hinv_d.1; rw [hmv] at hfit
  have hmv_lo := fidK6BufOk_mv_lo hinv_d.1; rw [hmv] at hmv_lo
  have hnc_le := fidK6BufOk_nc_le hinv_d.1; rw [hmv] at hnc_le
  have hmv_e : scre[fkhMaxV]? = scrd[fkhMaxV]? :=
    hfr fkhMaxV (by unfold fkhMaxV; omega) (Or.inr (Or.inr (Or.inl ⟨by decide, by decide⟩)))
  have hnv_e : scre[fkhNv]? = scrd[fkhNv]? :=
    hfr fkhNv (by unfold fkhNv; omega) (Or.inl (by decide))
  have hnc_e : scre[fkhNc]? = scrd[fkhNc]? :=
    hfr fkhNc (by unfold fkhNc; omega) (Or.inl (by decide))
  have hcl_eq : ∀ c < (scrd[fkhNc]?.getD 0#32).toNat,
      scre[4224 + 29 * (scrd[fkhMaxV]?.getD 0#32).toNat + c]? =
        scrd[4224 + 29 * (scrd[fkhMaxV]?.getD 0#32).toNat + c]? ∧
      scre[4224 + 33 * (scrd[fkhMaxV]?.getD 0#32).toNat + c]? =
        scrd[4224 + 33 * (scrd[fkhMaxV]?.getD 0#32).toNat + c]? ∧
      scre[4224 + 37 * (scrd[fkhMaxV]?.getD 0#32).toNat + c]? =
        scrd[4224 + 37 * (scrd[fkhMaxV]?.getD 0#32).toNat + c]? := fun c hc => by
    rw [hmv]
    exact ⟨hfr _ (by omega) (Or.inr (Or.inr (Or.inr (Or.inr (by omega))))),
      hfr _ (by omega) (Or.inr (Or.inr (Or.inr (Or.inr (by omega))))),
      hfr _ (by omega) (Or.inr (Or.inr (Or.inr (Or.inr (by omega)))))⟩
  have har_eq : ∀ k < (scrd[fkhAlen]?.getD 0#32).toNat,
      scre[4224 + 47 * (scrd[fkhMaxV]?.getD 0#32).toNat + k]? =
        scrd[4224 + 47 * (scrd[fkhMaxV]?.getD 0#32).toNat + k]? := fun k hk => by
    have hal_le := fidK6BufOk_alen_le hinv_d.1
    rw [hmv]; exact hfr _ (by omega) (Or.inr (Or.inr (Or.inr (Or.inr (by omega)))))
  have hsz_e : ∀ c < (scrd[fkhNc]?.getD 0#32).toNat, dk6Sz scre c = dk6Sz scrd c := fun c hc => by
    dsimp only [dk6Sz, dk6Meta]; rw [hmv_e, (hcl_eq c hc).2.1]
  have hlit_e : ∀ c < (scrd[fkhNc]?.getD 0#32).toNat, ∀ k < dk6Sz scrd c,
      dk6Lit scre c k = dk6Lit scrd c k := fun c hc k hk => by
    have hend_le := (hinv_d.2.1.2.2.1 c hc).1
    dsimp only [dk6End] at hend_le
    dsimp only [dk6Lit, dk6Off]; rw [hmv_e, (hcl_eq c hc).1]
    have hlt : (scrd[4224 + 29 * (scrd[fkhMaxV]?.getD 0#32).toNat + c]?.getD 0#32).toNat + k <
        (scrd[fkhAlen]?.getD 0#32).toNat := by
          dsimp only [dk6Off] at hend_le; split at hend_le <;> omega
    have h1 := har_eq _ hlt
    rw [show 4224 + 47 * (scrd[fkhMaxV]?.getD 0#32).toNat +
      ((scrd[4224 + 29 * (scrd[fkhMaxV]?.getD 0#32).toNat + c]?.getD 0#32).toNat + k) =
      4224 + 47 * (scrd[fkhMaxV]?.getD 0#32).toNat +
      (scrd[4224 + 29 * (scrd[fkhMaxV]?.getD 0#32).toNat + c]?.getD 0#32).toNat + k by omega] at h1
    rw [h1]
  have hcl_e : DefK6ClausesOk scre :=
    dk6_clauses_congr hmv_e hnv_e hnc_e
      (hfr fkhOrigNc (by unfold fkhOrigNc; omega) (Or.inl (by decide)))
      (hfr fkhAlen (by unfold fkhAlen; omega) (Or.inr (Or.inr (Or.inl ⟨by decide, by decide⟩))))
      hcl_eq har_eq hinv_d.2.1
  have hu_e : DefK6UnitsOk scre :=
    dk6_units_congr hmv_e (by rw [hnc_e]; exact Nat.le_refl _)
      (hfr fkhNunits (by unfold fkhNunits; omega) (Or.inr (Or.inr (Or.inl ⟨by decide, by decide⟩))))
      (fun u hu => by
        have hnu_le := hinv_d.2.2.1.1; rw [hmv] at hnu_le ⊢
        exact hfr _ (by omega) (Or.inr (Or.inr (Or.inr (Or.inr (by omega))))))
      (fun c hc => by rw [(hcl_eq c hc).2.1]) hinv_d.2.2.1
  have hw_e : DefK6WatchesOk scre :=
    let ⟨chs, hch⟩ := hinv_d.2.2.2.1
    ⟨chs, dk6_watches_congr hmv_e hnv_e (by rw [hnc_e]; exact Nat.le_refl _)
      (fun l hl => by
        have hnv_le := hinv_d.2.1.1; rw [hmv] at hnv_le ⊢
        exact ⟨hfr _ (by omega) (Or.inr (Or.inr (Or.inr (Or.inr (by omega))))),
          hfr _ (by omega) (Or.inr (Or.inr (Or.inr (Or.inr (by omega)))))⟩)
      (fun w hw => by
        rw [hmv]
        exact ⟨hfr _ (by omega) (Or.inr (Or.inr (Or.inr (Or.inr (by omega))))),
          hfr _ (by omega) (Or.inr (Or.inr (Or.inr (Or.inr (by omega)))))⟩)
      (fun c hc => ⟨hsz_e c hc, fun hge => ⟨hlit_e c hc 0 (by omega), hlit_e c hc 1 (by omega)⟩⟩)
      hch⟩
  have hfl_e : DefK6FlagsClean scre :=
    dk6_flagsClean_congr hmv_e hnv_e (fun v hv => by
      have hnv_le := hinv_d.2.1.1; rw [hmv] at hnv_le ⊢
      rw [hfr _ (by omega) (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))))])
      hinv_d.2.2.2.2.2
  have hbt_res := hbt hinv_d.2.1 hinv_d.2.2.2.2.1 (by simpa only [hmv] using hjlvl_ex)
  have hnc_ne : nc ≠ 0xFFFFFFFF#32 := fun heq => by
    rw [heq] at hnc_gt
    have : (0xFFFFFFFF#32 : BitVec 32).toNat = 4294967295 := rfl
    have hmv_hi := fidK6BufOk_mv_hi hinv_d.1; rw [hmv] at hmv_hi; omega
  have huip_v0 := hbt_res.2.2.2.2.2 (uip.toNat / 2) (by omega) (by rw [huip_lvl]; omega)
  have huip_val0 : scre[4224 + 9 * mv.toNat + uip.toNat]?.getD 0#32 = 0#32 := by
    rw [hmv] at huip_v0
    have hparity : uip.toNat = 2 * (uip.toNat / 2) ∨ uip.toNat = 2 * (uip.toNat / 2) + 1 := by omega
    rcases hparity with hp | hp
    · rw [hp]; exact huip_v0.1
    · rw [hp]; exact huip_v0.2
  have horig_de : DefK6OrigPres scrd scre :=
    ⟨hfr fkhOrigNc (by unfold fkhOrigNc; omega) (Or.inl (by decide)), hmv_e, fun c hc => by
      have hc_nc := Nat.lt_of_lt_of_le hc hinv_d.2.1.2.1
      exact ⟨by dsimp only [dk6Aux]; rw [hmv_e, (hcl_eq c hc_nc).2.2], hsz_e c hc_nc,
        fun k hk => ⟨k, by rw [hsz_e c hc_nc]; exact hk, hlit_e c hc_nc k hk⟩⟩⟩
  refine ⟨⟨hcl_e, hu_e, hw_e, hfl_e, ?_, by rw [hnv_e]; exact huip_lt,
    by rw [hmv_e, hmv]; exact huip_val0, Or.inr ⟨hnc_ne, by rw [hnc_e]; exact hnc_gt,
      ⟨0, by rw [hsz_e _ hnc_gt, hsz_d]; omega, by rw [hlit_e _ hnc_gt 0 (by omega)]; exact hlit0⟩,
      fun k hk hkne => ?_⟩⟩, dk6_origPres_trans horig_d horig_de, hsz_e⟩
  · simp only [hnc_ne, ite_false]; exact hbt_res.1
  · rw [hsz_e _ hnc_gt, hsz_d] at hk
    have hk_pos : 1 ≤ k := by
      by_cases h0 : k = 0
      · subst h0; rw [hlit_e _ hnc_gt 0 (by omega), hlit0] at hkne; exact absurd rfl hkne
      · omega
    have ⟨hlvl_le, j, hj_te, htrl_j⟩ := hlit_rest k hk_pos hk
    have hlit_k : dk6Lit scre nc.toNat k = dk6Lit scrd nc.toNat k :=
      hlit_e _ hnc_gt k (by omega)
    have hdiv : (dk6Lit scrd nc.toNat k ^^^ 1) / 2 = dk6Lit scrd nc.toNat k / 2 := by
      rw [fa1_nat_xor1_eq]; omega
    have hj_te' : j < (scre[fkhTrlEnd]?.getD 0#32).toNat := by
      have hiff := hbt_res.2.2.2.2.1 j hj_te
      dsimp only at hiff; rw [hmv, htrl_j, hdiv] at hiff
      exact hiff.mp hlvl_le
    refine ⟨j, hj_te', ?_⟩
    have htrj := hbt_res.2.2.2.1 j hj_te'
    rw [hmv] at htrj
    rw [hmv_e, hmv, htrj, htrl_j, hlit_k]

/-! ## 4. Callee Call Wrappers -/

public theorem fidAna_call_ana_cl {Γ : Env} {Fr : Fa1Frame} {h : FullHdr} {hp : BitVec 64}
    {R : Mem 64 → Prop} {scr0 scra : List (BitVec 32)} {mv cid skip_v : BitVec 32} {m : Mem 64}
    {k : Tup Val [] → Expr Val Cont [Ty.bool]} {Q : Post [Ty.bool]} {X : XPost}
    (hAna : Γ.Has "kissat_def_kitten_analyze_clause" (defKittenAnaClSpecWith Fr))
    (hFr : Fr hp h scr0.length R) (hok : FidK6BufOk scr0)
    (h4214 : 4214 < scr0.length) (hmv_eq : scr0[4214]?.getD 0#32 = mv) (hmv_hi : mv.toNat ≤ 8192)
    (hm : (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scra ⋆ R) m)
    (hk : FidAnaInv scr0 mv.toNat scra)
    (hK : ∀ (scrb : List (BitVec 32)) (mb : Mem 64),
      FidAnaInv scr0 mv.toNat scrb →
      (∀ idx < scra.length, idx ≠ fkhNana → idx ≠ fkhNkl → idx ≠ fkhNres → idx ≠ fkhOpen →
        (idx < 4224 + 6 * mv.toNat ∨ 4224 + 9 * mv.toNat ≤ idx) →
        (idx < 4224 + 43 * mv.toNat ∨ 4224 + 45 * mv.toNat ≤ idx) → scrb[idx]? = scra[idx]?) →
      DefK6AnaClPost scra cid skip_v scrb →
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scrb ⋆ R) mb → wp Γ Q X (k ()) mb) :
    wp Γ Q X (Expr.call (as := [i64, i32, i32]) (bs := []) "kissat_def_kitten_analyze_clause"
      (Arg.var hp, Arg.var cid, Arg.var skip_v, PUnit.unit) k) m := by
  refine wp_call_of_spec _ _ (hAna (hp, cid, skip_v, ()) m _ X
    ⟨h, scra, R, fidAnaInv_bufOk hok h4214 hmv_eq hmv_hi hk, by rw [hk.1]; exact hFr, hm,
      fun scrb mb hlb ha hsem hmb => ?_⟩)
  have hmv_nat : scr0[4214]?.getD 0#32 = BitVec.ofNat 32 mv.toNat := by
    rw [hmv_eq, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hmva : (scra[fkhMaxV]?.getD 0#32).toNat = mv.toNat := by
    unfold fkhMaxV; rw [hk.2.2.2.2.2.1 4214 (by omega) (by omega), hmv_eq]
  exact hK scrb mb (fidAnaInv_of_ana_cl hk h4214 hmv_nat hmv_hi hlb ha)
    (by simpa only [hmva] using ha) hsem hmb

private theorem fidAna_call_backtrack {Γ : Env} {Fr : Fa1Frame} {h : FullHdr} {hp : BitVec 64}
    {R : Mem 64 → Prop} {scr0 scra : List (BitVec 32)} {mv lvl : BitVec 32} {m : Mem 64}
    {k : Tup Val [] → Expr Val Cont [Ty.bool]} {Q : Post [Ty.bool]} {X : XPost}
    (hBt : Γ.Has "kissat_def_kitten_backtrack" (fa1KittenBacktrackSpecWith Fr))
    (hFr : Fr hp h scr0.length R) (hok : FidK6BufOk scra)
    (h4214 : 4214 < scr0.length) (hmv_eq : scr0[4214]?.getD 0#32 = mv) (hmv_hi : mv.toNat ≤ 8192)
    (hm : (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scra ⋆ R) m)
    (hp_a : FidAnaPost scr0 mv.toNat scra)
    (hK : ∀ (scrb : List (BitVec 32)) (mb : Mem 64),
      FidAnaPost scr0 mv.toNat scrb → FidK6BufOk scrb →
      (∀ idx < scra.length,
        (idx < 4195 ∨ (4199 ≤ idx ∧ idx < 4202) ∨ (4203 ≤ idx ∧ idx < 4224) ∨
          (4224 + 2 * mv.toNat ≤ idx ∧ idx < 4224 + 9 * mv.toNat) ∨
          4224 + 11 * mv.toNat ≤ idx) → scrb[idx]? = scra[idx]?) →
      DefK6BtPost scra lvl scrb →
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scrb ⋆ R) mb → wp Γ Q X (k ()) mb) :
    wp Γ Q X (Expr.call (as := [i64, i32]) (bs := []) "kissat_def_kitten_backtrack"
      (Arg.var hp, Arg.var lvl, PUnit.unit) k) m := by
  refine wp_call_of_spec _ _ (hBt (hp, lvl, ()) m _ X
    ⟨h, scra, R, hok, by rw [hp_a.1]; exact hFr, hm, fun scrb mb hlb hb hbt hmb => ?_⟩)
  have hmv_nat : scr0[4214]?.getD 0#32 = BitVec.ofNat 32 mv.toNat := by
    rw [hmv_eq, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hmva : (scra[fkhMaxV]?.getD 0#32).toNat = mv.toNat := by
    unfold fkhMaxV; rw [hp_a.2.2.2.2.2.2.2.2.2.1, hmv_eq]
  have hbge : 4224 + 47 * mv.toNat ≤ scr0.length := by
    have := fidK6BufOk_fit hok; rw [hmva, hp_a.1] at this; omega
  obtain ⟨hp', hok'⟩ := fidAnaPost_of_backtrack hp_a hok h4214 hbge hmv_nat hmv_hi hlb hb
  exact hK scrb mb hp' hok' (by simpa only [hmva] using hb) hbt hmb

public theorem fidAna_call_mtf {Γ : Env} {Fr : Fa1Frame} {h : FullHdr} {hp : BitVec 64}
    {R : Mem 64 → Prop} {scr0 scra : List (BitVec 32)} {mv v : BitVec 32} {m : Mem 64}
    {k : Tup Val [] → Expr Val Cont [Ty.bool]} {Q : Post [Ty.bool]} {X : XPost}
    (hMtf : Γ.Has "kissat_def_kitten_mtf" (defKittenMtfSpecWith Fr))
    (hFr : Fr hp h scr0.length R) (hok : FidK6BufOk scr0)
    (h4214 : 4214 < scr0.length) (hmv_eq : scr0[4214]?.getD 0#32 = mv) (hmv_hi : mv.toNat ≤ 8192)
    (hm : (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scra ⋆ R) m)
    (hk : FidAnaInv scr0 mv.toNat scra)
    (hK : ∀ (scrb : List (BitVec 32)) (mb : Mem 64),
      FidAnaInv scr0 mv.toNat scrb →
      (∀ idx < scra.length,
        (idx < 4200 ∨ idx = 4202 ∨ (4204 ≤ idx ∧ idx < 4224 + 2 * mv.toNat) ∨
          4224 + 5 * mv.toNat ≤ idx) → scrb[idx]? = scra[idx]?) →
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scrb ⋆ R) mb → wp Γ Q X (k ()) mb) :
    wp Γ Q X (Expr.call (as := [i64, i32]) (bs := []) "kissat_def_kitten_mtf"
      (Arg.var hp, Arg.var v, PUnit.unit) k) m := by
  refine wp_call_of_spec _ _ (hMtf (hp, v, ()) m _ X
    ⟨h, scra, R, fidAnaInv_bufOk hok h4214 hmv_eq hmv_hi hk, by rw [hk.1]; exact hFr, hm,
      fun scrb mb hlb hmt hmb => ?_⟩)
  have hmv_nat : scr0[4214]?.getD 0#32 = BitVec.ofNat 32 mv.toNat := by
    rw [hmv_eq, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hmva : (scra[fkhMaxV]?.getD 0#32).toNat = mv.toNat := by
    unfold fkhMaxV; rw [hk.2.2.2.2.2.1 4214 (by omega) (by omega), hmv_eq]
  exact hK scrb mb (fidAnaInv_of_mtf hk h4214 hmv_nat hmv_hi hlb hmt)
    (by simpa only [hmva] using hmt) hmb

private theorem fidAna_call_watch {Γ : Env} {Fr : Fa1Frame} {h : FullHdr} {hp : BitVec 64}
    {R : Mem 64 → Prop} {scr0 scra : List (BitVec 32)} {mv cid l0 l1 sz : BitVec 32} {m : Mem 64}
    {k : Tup Val [] → Expr Val Cont [Ty.bool]} {Q : Post [Ty.bool]} {X : XPost}
    (hWatch : Γ.Has "kissat_def_kitten_watch" (defKittenWatchSpecWith Fr))
    (hFr : Fr hp h scr0.length R) (hok : FidK6BufOk scra)
    (h4214 : 4214 < scr0.length) (hmv_eq : scr0[4214]?.getD 0#32 = mv) (hmv_hi : mv.toNat ≤ 8192)
    (hm : (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scra ⋆ R) m)
    (hp_a : FidAnaPost scr0 mv.toNat scra)
    (hK : ∀ (scrb : List (BitVec 32)) (mb : Mem 64),
      FidAnaPost scr0 mv.toNat scrb → FidK6BufOk scrb →
      (∀ idx < scra.length,
        (idx < 4224 + 11 * mv.toNat ∨
          (4224 + 29 * mv.toNat ≤ idx ∧ idx < 4224 + 45 * mv.toNat) ∨
          4224 + 47 * mv.toNat ≤ idx) → scrb[idx]? = scra[idx]?) →
      DefK6WatchPost scra cid l0 l1 sz scrb →
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scrb ⋆ R) mb → wp Γ Q X (k ()) mb) :
    wp Γ Q X (Expr.call (as := [i64, i32, i32, i32, i32]) (bs := []) "kissat_def_kitten_watch"
      (Arg.var hp, Arg.var cid, Arg.var l0, Arg.var l1, Arg.var sz, PUnit.unit) k) m := by
  refine wp_call_of_spec _ _ (hWatch (hp, cid, l0, l1, sz, ()) m _ X
    ⟨h, scra, R, hok, by rw [hp_a.1]; exact hFr, hm, fun scrb mb hlb hw hwp hmb => ?_⟩)
  have hmv_nat : scr0[4214]?.getD 0#32 = BitVec.ofNat 32 mv.toNat := by
    rw [hmv_eq, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hmva : (scra[fkhMaxV]?.getD 0#32).toNat = mv.toNat := by
    unfold fkhMaxV; rw [hp_a.2.2.2.2.2.2.2.2.2.1, hmv_eq]
  have hbge : 4224 + 47 * mv.toNat ≤ scr0.length := by
    have := fidK6BufOk_fit hok; rw [hmva, hp_a.1] at this; omega
  obtain ⟨hp', hok'⟩ := fidAnaPost_of_watch hp_a hok h4214 hbge hmv_nat hmv_hi hlb hw
  exact hK scrb mb hp' hok' (by simpa only [hmva] using hw) hwp hmb

private theorem fidAna_call_assign {Γ : Env} {Fr : Fa1Frame} {h : FullHdr} {hp : BitVec 64}
    {R : Mem 64 → Prop} {scr0 scra : List (BitVec 32)} {mv lit rsn : BitVec 32} {m : Mem 64}
    {k : Tup Val [] → Expr Val Cont [Ty.bool]} {Q : Post [Ty.bool]} {X : XPost}
    (hAssign : Γ.Has "kissat_def_kitten_assign" (fa1KittenAssignSpecWith Fr))
    (hFr : Fr hp h scr0.length R) (hok : FidK6BufOk scra)
    (h4214 : 4214 < scr0.length) (hmv_eq : scr0[4214]?.getD 0#32 = mv) (hmv_hi : mv.toNat ≤ 8192)
    (hm : (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scra ⋆ R) m)
    (hp_a : FidAnaPost scr0 mv.toNat scra)
    (hK : ∀ (scrb : List (BitVec 32)) (mb : Mem 64),
      FidAnaPost scr0 mv.toNat scrb → FidK6BufOk scrb →
      DefK6AssignFrame scra scrb →
      (DefK6AssignPre scra lit rsn → DefK6Inv scrb) →
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scrb ⋆ R) mb → wp Γ Q X (k ()) mb) :
    wp Γ Q X (Expr.call (as := [i64, i32, i32]) (bs := []) "kissat_def_kitten_assign"
      (Arg.var hp, Arg.var lit, Arg.var rsn, PUnit.unit) k) m := by
  refine wp_call_of_spec _ _ (hAssign (hp, lit, rsn, ()) m _ X
    ⟨h, scra, R, hok, by rw [hp_a.1]; exact hFr, hm, fun scrb mb hokb hfr hsem hmb => ?_⟩)
  have hmv_nat : scr0[4214]?.getD 0#32 = BitVec.ofNat 32 mv.toNat := by
    rw [hmv_eq, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  obtain ⟨hp', hok'⟩ := fidAnaPost_of_assign hp_a hokb h4214 hmv_nat hmv_hi hfr
  exact hK scrb mb hp' hok' hfr (fun hpre => (hsem hpre).1) hmb

public theorem fidAna_call_add_ticks {Γ : Env} {Fr : Fa1Frame} {h : FullHdr} {hp : BitVec 64}
    {R : Mem 64 → Prop} {scr0 scra : List (BitVec 32)} {mv : BitVec 32} {m : Mem 64}
    {k : Tup Val [] → Expr Val Cont [Ty.bool]} {Q : Post [Ty.bool]} {X : XPost}
    (hTicks : Γ.Has "kissat_def_kitten_add_ticks" (defKittenAddTicksSpecWith Fr))
    (hFr : Fr hp h scr0.length R) (hmin : fidK6MinLen ≤ scr0.length)
    (hm : (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scra ⋆ R) m)
    (hk : FidAnaInv scr0 mv.toNat scra)
    (hK : ∀ (tk' : BitVec 32) (mb : Mem 64),
      FidAnaInv scr0 mv.toNat (scra.set fkhTicks tk') →
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf (scra.set fkhTicks tk') ⋆ R) mb →
      wp Γ Q X (k ()) mb) :
    wp Γ Q X (Expr.call (as := [i64, i64]) (bs := []) "kissat_def_kitten_add_ticks"
      (Arg.var hp, Arg.imm 1, PUnit.unit) k) m := by
  refine wp_call_of_spec _ _ (hTicks (hp, 1#64, ()) m _ X
    ⟨h, scra, R, by rw [hk.1]; exact hmin, by rw [hk.1]; exact hFr, hm, fun tk' mb hmb => ?_⟩)
  exact hK tk' mb (fidAnaInv_eq_set rfl (Or.inl rfl) hk) hmb

/-! ## 5. Commit Helper (`fidAnaCommitExpr` & `fidAna_commit_wp`) -/

@[expose] public noncomputable def fidAnaCommitExpr (pScr cHdr : BitVec 64)
    (mv nres nkl nc alen uip jlvl : BitVec 32) : Expr Val Cont [Ty.bool] :=
  let o_mv2 : BitVec 32 := mv <<< 1
  let o_kl : BitVec 32 := 4224 + 8 * mv
  let o_off : BitVec 32 := 4224 + 29 * mv
  let o_mt : BitVec 32 := 4224 + 33 * mv
  let o_ax : BitVec 32 := 4224 + 37 * mv
  let o_res : BitVec 32 := 4224 + 43 * mv
  let o_ar : BitVec 32 := 4224 + 47 * mv
  Expr.group (sig := [[i32]]) (fun Js => Blocks.cons (fun p_92 =>
    Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ult i32 Ty.bool (by decide),
                args := (Arg.var p_92.fst, Arg.var nkl, ()) } fun p_93 =>
    Expr.jnz (Arg.var p_93.fst)
      (Expr.let_ { sig := [i32, i32], code := OpCode.add i32,
                   args := (Arg.var o_ar, Arg.var alen, ()) } fun p =>
       scrOffPtr pScr (Arg.var p.fst) (Arg.var p_92.fst) fun pa =>
       scrOffPtr pScr (Arg.var o_kl) (Arg.var p_92.fst) fun pk =>
       Expr.load i32 (Arg.var pk.fst) fun ld =>
       Expr.store (Arg.var ld) (Arg.var pa.fst)
         (Expr.let_ { sig := [i32, i32], code := OpCode.add i32,
                      args := (Arg.var p_92.fst, Arg.imm 1, ()) } fun p =>
          Expr.jump Js.fst (Arg.var p.fst, ())))
      (Expr.group (sig := [[i32]]) (fun Js => Blocks.cons (fun p_94 =>
        Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ult i32 Ty.bool (by decide),
                    args := (Arg.var p_94.fst, Arg.var nres, ()) } fun p_95 =>
        Expr.jnz (Arg.var p_95.fst)
          (Expr.let_ { sig := [i32, i32], code := OpCode.add i32,
                       args := (Arg.var o_ar, Arg.var alen, ()) } fun p =>
           Expr.let_ { sig := [i32, i32], code := OpCode.add i32,
                       args := (Arg.var p.fst, Arg.var nkl, ()) } fun p =>
           scrOffPtr pScr (Arg.var p.fst) (Arg.var p_94.fst) fun pa =>
           scrOffPtr pScr (Arg.var o_res) (Arg.var p_94.fst) fun pr =>
           Expr.load i32 (Arg.var pr.fst) fun ld =>
           Expr.store (Arg.var ld) (Arg.var pa.fst)
             (Expr.let_ { sig := [i32, i32], code := OpCode.add i32,
                          args := (Arg.var p_94.fst, Arg.imm 1, ()) } fun p =>
              Expr.jump Js.fst (Arg.var p.fst, ())))
          (scrIdxPtr pScr (Arg.imm 4206) fun p_98 =>
           Expr.let_ { sig := [i32, i32], code := OpCode.add i32,
                       args := (Arg.var alen, Arg.var nkl, ()) } fun p_99 =>
           Expr.let_ { sig := [i32, i32], code := OpCode.add i32,
                       args := (Arg.var p_99.fst, Arg.var nres, ()) } fun p_100 =>
           Expr.store (Arg.var p_100.fst) (Arg.var p_98.fst)
             (scrOffPtr pScr (Arg.var o_off) (Arg.var nc) fun p_104 =>
              Expr.store (t := i32) (Arg.var alen) (Arg.var p_104.fst)
                (scrOffPtr pScr (Arg.var o_mt) (Arg.var nc) fun p_108 =>
                 Expr.let_ { sig := [i32, i32], code := OpCode.or i32,
                             args := (Arg.var nkl, Arg.imm 1073741824, ()) } fun p_109 =>
                 Expr.store (Arg.var p_109.fst) (Arg.var p_108.fst)
                   (scrOffPtr pScr (Arg.var o_ax) (Arg.var nc) fun p_113 =>
                    Expr.store (t := i32) (Arg.var nres) (Arg.var p_113.fst)
                      (scrIdxPtr pScr (Arg.imm 4193) fun p_116 =>
                       Expr.let_ { sig := [i32, i32], code := OpCode.add i32,
                                   args := (Arg.var nc, Arg.imm 1, ()) } fun p_117 =>
                       Expr.store (Arg.var p_117.fst) (Arg.var p_116.fst)
                         (Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
                            Expr.call (as := [i64, i32]) (bs := []) "kissat_def_kitten_backtrack"
                              (Arg.var cHdr, Arg.var jlvl, PUnit.unit) fun _ =>
                            Expr.call (as := [i64, i32, i32]) (bs := []) "kissat_def_kitten_assign"
                              (Arg.var cHdr, Arg.var uip, Arg.var nc, PUnit.unit) fun _ =>
                            Expr.ret (rs := [Ty.bool]) (Arg.imm true, ())) Blocks.nil) fun Js =>
                          Expr.let_ { sig := [i32, i32],
                                      code := OpCode.cmp CmpOp.eq i32 Ty.bool (by decide),
                                      args := (Arg.var nkl, Arg.imm 1, ()) } fun p_118 =>
                          Expr.jnz (Arg.var p_118.fst)
                            (Expr.let_ { sig := [i32, i32], code := OpCode.mul i32,
                                         args := (Arg.imm 41, Arg.var mv, ()) } fun p =>
                             Expr.let_ { sig := [i32, i32], code := OpCode.add i32,
                                         args := (Arg.imm 4224, Arg.var p.fst, ()) } fun p =>
                             scrIdxPtr pScr (Arg.imm 4211) fun p_121 =>
                             Expr.load i32 (Arg.var p_121.fst) fun ld_11 =>
                             Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
                               Expr.jump Js.fst ()) Blocks.nil) fun Js2 =>
                             Expr.let_ { sig := [i32, i32],
                                         code := OpCode.cmp CmpOp.ult i32 Ty.bool (by decide),
                                         args := (Arg.var ld_11, Arg.var o_mv2, ()) } fun p_122 =>
                             Expr.jnz (Arg.var p_122.fst)
                               (scrOffPtr pScr (Arg.var p.fst) (Arg.var ld_11) fun pa =>
                                Expr.store (t := i32) (Arg.var nc) (Arg.var pa.fst)
                                  (scrIdxPtr pScr (Arg.imm 4211) fun pb =>
                                   Expr.let_ { sig := [i32, i32], code := OpCode.add i32,
                                               args := (Arg.var ld_11, Arg.imm 1, ()) } fun p_123 =>
                                   Expr.store (Arg.var p_123.fst) (Arg.var pb.fst)
                                     (Expr.jump Js2.fst ())))
                               (Expr.jump Js2.fst ()))
                            (scrIdxPtr pScr (Arg.var o_kl) fun p_121 =>
                             Expr.load i32 (Arg.var p_121.fst) fun ld_11 =>
                             scrOffPtr pScr (Arg.var o_kl) (Arg.imm 1) fun p_125 =>
                             Expr.load i32 (Arg.var p_125.fst) fun ld =>
                             Expr.call (as := [i64, i32, i32, i32, i32]) (bs := [])
                               "kissat_def_kitten_watch"
                               (Arg.var cHdr, Arg.var nc, Arg.var ld_11, Arg.var ld, Arg.var nkl,
                                PUnit.unit) fun _ =>
                             Expr.jump Js.fst ()))))))))
        Blocks.nil) fun Js => Expr.jump Js.fst (Arg.imm 0, ()))) Blocks.nil)
  fun Js => Expr.jump Js.fst (Arg.imm 0, ())

public theorem fidAna_commit_wp (Γ : Env) (Fr : Fa1Frame) (h : FullHdr) (hp : BitVec 64)
    (R : Mem 64 → Prop) (Q : Post [Ty.bool]) (X : XPost) (scr0 scr_in : List (BitVec 32))
    (confl_cid nres nkl nc alen uip jlvl : BitVec 32) (m_in : Mem 64)
    (hBt : Γ.Has "kissat_def_kitten_backtrack" (fa1KittenBacktrackSpecWith Fr))
    (hWatch : Γ.Has "kissat_def_kitten_watch" (defKittenWatchSpecWith Fr))
    (hAssign : Γ.Has "kissat_def_kitten_assign" (fa1KittenAssignSpecWith Fr))
    (hFr : Fr hp h scr0.length R) (hok : FidK6BufOk scr0) (h4214 : 4214 < scr0.length) :
    let mv := scr0[4214]'h4214
    let acap := scr0[4207]'(by have := fidK6BufOk_fit hok; unfold fkhMaxV at *; omega)
    256 ≤ mv.toNat → mv.toNat ≤ 8192 → 4224 + 47 * mv.toNat + acap.toNat ≤ scr0.length →
    scr0.length < 2 ^ 30 → scr0[4193]? = some nc → scr0[4206]? = some alen →
    scr0[4207]? = some acap →
    nc.toNat < 4 * mv.toNat → 1 ≤ nkl.toNat → nkl.toNat ≤ mv.toNat →
    nres.toNat ≤ 2 * mv.toNat → alen.toNat + nkl.toNat + nres.toNat ≤ acap.toNat →
    FidAnaInv scr0 mv.toNat scr_in →
    (AnaPre scr0 confl_cid → AnaReadySem scr0 scr_in uip jlvl nkl nres) →
    (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr_in ⋆ R) m_in →
    (∀ (ok : Bool) (scrb : List (BitVec 32)) (mb : Mem 64),
      FidK6BufOk scrb → FidAnaPost scr0 mv.toNat scrb → DefK6AnaPost scr0 confl_cid scrb →
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scrb ⋆ R) mb → Q (ok, ()) mb) →
    wp Γ Q X (fidAnaCommitExpr h.scratch_buf hp mv nres nkl nc alen uip jlvl) m_in := by
  intro mv acap hmv_lo hmv_hi hlen_scr hcap_lt hnc_eq hal_eq hac_eq hnc_lt hnkl_lo hnkl_hi
    hnres_hi halen_le hkin hsemin hm_in hQret
  have hmv_eq : scr0[4214]?.getD 0#32 = mv := by
    rw [List.getElem?_eq_getElem h4214, Option.getD_some]
  have hmv_in : scr_in[fkhMaxV]?.getD 0#32 = mv := by
    unfold fkhMaxV; rw [hkin.2.2.2.2.2.1 4214 (by omega) (by omega), hmv_eq]
  have hnc_in : scr_in[fkhNc]?.getD 0#32 = nc := by
    unfold fkhNc; rw [hkin.2.1 4193 (by omega), hnc_eq, Option.getD_some]
  have hal_in : scr_in[fkhAlen]?.getD 0#32 = alen := by
    unfold fkhAlen; rw [hkin.2.2.2.1 4206 (by omega) (by omega), hal_eq, Option.getD_some]
  have hac_in : scr_in[fkhAcap]?.getD 0#32 = acap := by
    unfold fkhAcap; rw [hkin.2.2.2.1 4207 (by omega) (by omega), hac_eq, Option.getD_some]
  dsimp only [fidAnaCommitExpr]
  refine wp_loop_group (ts := [i32])
    (fun rem (i, ()) m => ∃ scra : List (BitVec 32), FidAnaInv scr0 mv.toNat scra ∧
      (∀ idx < 4224 + 47 * mv.toNat + alen.toNat, scra[idx]? = scr_in[idx]?) ∧
      (∀ k < i.toNat,
        scra[4224 + 47 * mv.toNat + alen.toNat + k]? = scr_in[4224 + 8 * mv.toNat + k]?) ∧
      i.toNat ≤ nkl.toNat ∧ rem = nkl.toNat - i.toNat ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scra ⋆ R) m)
    ?_ (fun L1 hL1 => head_wp_jump rfl rfl (hL1 nkl.toNat (0#32, ()) m_in
      ⟨scr_in, hkin, fun _ _ => rfl, fun _ h => absurd h (Nat.not_lt_zero _),
        Nat.zero_le _, rfl, hm_in⟩))
  rintro L1 rem ⟨i, ⟨⟩⟩ m hL1 ⟨scra, hka, hpre_a, hcp_a, hi_le, hrem, hma⟩
  subst hrem
  have hla : scra.length = scr0.length := hka.1
  refine scr_jnz_ult (fun hi_lt => ?_) (fun hi_ge => ?_)
  · change i.toNat < nkl.toNat at hi_lt
    have hi1 : (i + 1#32).toNat = i.toNat + 1 := scr_bv32_add1 (by omega)
    have h47 : (4224#32 + 47#32 * mv + alen).toNat = 4224 + 47 * mv.toNat + alen.toNat :=
      scr_off_k_add 47 (mv := mv) (x := alen) (by omega)
    refine scr_add2_ptr_wp (n := 4224 + 47 * mv.toNat + alen.toNat + i.toNat)
      (by rw [BitVec.toNat_add]; change ((4224#32 + 47#32 * mv + alen).toNat + i.toNat) % 2 ^ 32 = _
          rw [h47]; exact Nat.mod_eq_of_lt (by omega)) ?_
    refine scr_off_load_wp (n := 4224 + 8 * mv.toNat + i.toNat)
      (scr_off_k_add 8 (mv := mv) (x := i) (by omega)) (by rw [hla]; omega) hma ?_
    refine scr_store_at_wp (n := 4224 + 47 * mv.toNat + alen.toNat + i.toNat) (by rw [hla]; omega)
      hma fun ma' hma' => ?_
    refine head_wp_add rfl rfl <| head_wp_jump rfl rfl ?_
    refine hL1 (nkl.toNat - (i + 1#32).toNat) (i + 1#32, ()) ma' (by omega)
      ⟨_, fidAnaInv_eq_set rfl (Or.inr (Or.inr (Or.inr (Or.inr (by omega))))) hka,
        fun idx hlt => by rw [List.getElem?_set_ne (by omega)]; exact hpre_a idx hlt,
        fun k hk => ?_, by omega, rfl, hma'⟩
    rw [hi1] at hk
    by_cases hki : k < i.toNat
    · rw [List.getElem?_set_ne (by omega)]; exact hcp_a k hki
    · have hkeq : k = i.toNat := by omega
      subst hkeq
      rw [List.getElem?_set_self (by rw [hla]; omega), ← hpre_a _ (by omega),
        List.getElem?_eq_getElem (by rw [hla]; omega)]
  · change nkl.toNat ≤ i.toNat at hi_ge
    have hi_eq : i.toNat = nkl.toNat := by omega
    rw [hi_eq] at hcp_a
    refine wp_loop_group (ts := [i32])
      (fun rem (j, ()) mb => ∃ scrb : List (BitVec 32), FidAnaInv scr0 mv.toNat scrb ∧
        (∀ idx < 4224 + 47 * mv.toNat + alen.toNat, scrb[idx]? = scr_in[idx]?) ∧
        (∀ k < nkl.toNat,
          scrb[4224 + 47 * mv.toNat + alen.toNat + k]? = scr_in[4224 + 8 * mv.toNat + k]?) ∧
        (∀ r < j.toNat,
          scrb[4224 + 47 * mv.toNat + alen.toNat + nkl.toNat + r]? =
            scr_in[4224 + 43 * mv.toNat + r]?) ∧
        j.toNat ≤ nres.toNat ∧ rem = nres.toNat - j.toNat ∧
        (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scrb ⋆ R) mb)
      ?_ (fun L2 hL2 => head_wp_jump rfl rfl (hL2 nres.toNat (0#32, ()) m
        ⟨scra, hka, hpre_a, hcp_a, fun _ h => absurd h (Nat.not_lt_zero _),
          Nat.zero_le _, rfl, hma⟩))
    rintro L2 rem2 ⟨j, ⟨⟩⟩ mb hL2 ⟨scrb, hkb, hpre_b, hkl_b, hres_b, hj_le, hrem2, hmb⟩
    subst hrem2
    have hlb : scrb.length = scr0.length := hkb.1
    refine scr_jnz_ult (fun hj_lt => ?_) (fun hj_ge => ?_)
    · change j.toNat < nres.toNat at hj_lt
      have hj1 : (j + 1#32).toNat = j.toNat + 1 := scr_bv32_add1 (by omega)
      have h47 : (4224#32 + 47#32 * mv + alen).toNat = 4224 + 47 * mv.toNat + alen.toNat :=
        scr_off_k_add 47 (mv := mv) (x := alen) (by omega)
      have h47k : (4224#32 + 47#32 * mv + alen + nkl).toNat =
          4224 + 47 * mv.toNat + alen.toNat + nkl.toNat := by
        rw [BitVec.toNat_add, h47]; exact Nat.mod_eq_of_lt (by omega)
      refine head_wp_add rfl rfl <|
        scr_add2_ptr_wp (n := 4224 + 47 * mv.toNat + alen.toNat + nkl.toNat + j.toNat)
          (by rw [BitVec.toNat_add]
              change ((4224#32 + 47#32 * mv + alen + nkl).toNat + j.toNat) % 2 ^ 32 = _
              rw [h47k]; exact Nat.mod_eq_of_lt (by omega)) ?_
      refine scr_off_load_wp (n := 4224 + 43 * mv.toNat + j.toNat)
        (scr_off_k_add 43 (mv := mv) (x := j) (by omega)) (by rw [hlb]; omega) hmb ?_
      refine scr_store_at_wp (n := 4224 + 47 * mv.toNat + alen.toNat + nkl.toNat + j.toNat)
        (by rw [hlb]; omega) hmb fun mb' hmb' => ?_
      refine head_wp_add rfl rfl <| head_wp_jump rfl rfl ?_
      refine hL2 (nres.toNat - (j + 1#32).toNat) (j + 1#32, ()) mb' (by omega)
        ⟨_, fidAnaInv_eq_set rfl (Or.inr (Or.inr (Or.inr (Or.inr (by omega))))) hkb,
          fun idx hlt => by rw [List.getElem?_set_ne (by omega)]; exact hpre_b idx hlt,
          fun k hk => by rw [List.getElem?_set_ne (by omega)]; exact hkl_b k hk,
          fun r hr => ?_, by omega, rfl, hmb'⟩
      rw [hj1] at hr
      by_cases hrj : r < j.toNat
      · rw [List.getElem?_set_ne (by omega)]; exact hres_b r hrj
      · have hreq : r = j.toNat := by omega
        subst hreq
        rw [List.getElem?_set_self (by rw [hlb]; omega), ← hpre_b _ (by omega),
          List.getElem?_eq_getElem (by rw [hlb]; omega)]
    · change nres.toNat ≤ j.toNat at hj_ge
      have hj_eq : j.toNat = nres.toNat := by omega
      rw [hj_eq] at hres_b
      refine scr_imm_ptr_wp (n := 4206) rfl <|
        head_wp_add rfl rfl <| head_wp_add rfl rfl <|
        scr_store_at_wp (n := 4206) (by rw [hlb]; omega) hmb fun m1 hm1 =>
        scr_off_store_wp (n := 4224 + 29 * mv.toNat + nc.toNat)
          (scr_off_k_add 29 (mv := mv) (x := nc) (by omega))
          (by rw [List.length_set, hlb]; omega) hm1 fun m2 hm2 =>
        head_wp_add rfl rfl <|
        scr_ptr_wp (n := 4224 + 33 * mv.toNat + nc.toNat)
          (scr_off_k_add 33 (mv := mv) (x := nc) (by omega)) <|
        head_wp_or rfl rfl <|
        scr_store_at_wp (n := 4224 + 33 * mv.toNat + nc.toNat)
          (by simp only [List.length_set]; rw [hlb]; omega) hm2 fun m3 hm3 =>
        scr_off_store_wp (n := 4224 + 37 * mv.toNat + nc.toNat)
          (scr_off_k_add 37 (mv := mv) (x := nc) (by omega))
          (by simp only [List.length_set]; rw [hlb]; omega) hm3 fun m4 hm4 =>
        scr_imm_ptr_wp (n := 4193) rfl <|
        head_wp_add rfl rfl <|
        scr_store_at_wp (n := 4193)
          (by simp only [List.length_set]; rw [hlb]; omega) hm4 fun m5 hm5 => ?_
      let scrc := ((((scrb.set 4206 ((alen + nkl) + nres)).set
        (4224 + 29 * mv.toNat + nc.toNat) alen).set
        (4224 + 33 * mv.toNat + nc.toNat) (nkl ||| 1073741824#32)).set
        (4224 + 37 * mv.toNat + nc.toNat) nres).set 4193 (nc + 1#32)
      have hfin := fidAnaCommit_fin hok hkb h4214 hmv_eq hmv_lo hmv_hi hnc_eq hac_eq
        hnc_lt hnkl_lo hnkl_hi halen_le
      have hnc1 : (nc + 1#32).toNat = nc.toNat + 1 := scr_bv32_add1 (by omega)
      have h4193c : scrc[fkhNc]?.getD 0#32 = nc + 1#32 := by
        dsimp only [scrc, fkhNc]
        rw [List.getElem?_set_self (by simp [hlb]; omega), Option.getD_some]
      have hmv_c : scrc[fkhMaxV]?.getD 0#32 = mv := by
        unfold fkhMaxV; rw [hfin.1.2.2.2.2.2.2.2.2.2.1, hmv_eq]
      let invAfter : Mem 64 → Prop := fun md => ∃ scrd : List (BitVec 32),
        FidAnaPost scr0 mv.toNat scrd ∧ FidK6BufOk scrd ∧
        (AnaPre scr0 confl_cid →
          DefK6Inv scrd ∧ DefK6OrigPres scr0 scrd ∧
          nc.toNat < (scrd[fkhNc]?.getD 0#32).toNat ∧
          dk6Sz scrd nc.toNat = nkl.toNat ∧
          (∀ k < nkl.toNat, dk6Lit scrd nc.toNat k =
            (scr_in[4224 + 8 * mv.toNat + k]?.getD 0#32).toNat) ∧
          (∀ idx < 4224 + 11 * mv.toNat, idx ≠ fkhNc → idx ≠ fkhAlen → idx ≠ fkhNunits →
            scrd[idx]? = scr_in[idx]?)) ∧
        (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scrd ⋆ R) md
      refine wp_join0 invAfter (fun _ md ⟨scrd, hpd, hokd, hsemd, hmd⟩ => ?_) (fun J hJ => ?_)
      · refine fidAna_call_backtrack hBt hFr hokd h4214 hmv_eq hmv_hi hmd hpd
          (fun scre me hpe hoke hfr_bt hbt_sem hme => ?_)
        refine fidAna_call_assign hAssign hFr hoke h4214 hmv_eq hmv_hi hme hpe
          (fun scrf mf hpf hokf hfr_as hsem_as hmf => head_wp_ret rfl ?_)
        refine hQret true scrf mf hokf hpf (fun hinv0 hlvl0 hcid0 hcf0 => ?_) hmf
        have hpre0 : AnaPre scr0 confl_cid := ⟨hinv0, hlvl0, hcid0, hcf0⟩
        have hready := hsemin hpre0
        obtain ⟨hinvd, horigd, hnc_d, hsz_d, hlit_d, hidx_d⟩ := hsemd hpre0
        have hmv_d : scrd[fkhMaxV]?.getD 0#32 = mv := by
          unfold fkhMaxV; rw [hpd.2.2.2.2.2.2.2.2.2.1, hmv_eq]
        have hnv_d : scrd[fkhNv]?.getD 0#32 = scr_in[fkhNv]?.getD 0#32 := by
          rw [hidx_d fkhNv (by unfold fkhNv; omega) (by decide) (by decide) (by decide)]
        have hlvl_d : scrd[fkhLvl]?.getD 0#32 = scr_in[fkhLvl]?.getD 0#32 := by
          rw [hidx_d fkhLvl (by unfold fkhLvl; omega) (by decide) (by decide) (by decide)]
        have hte_d : scrd[fkhTrlEnd]?.getD 0#32 = scr_in[fkhTrlEnd]?.getD 0#32 := by
          rw [hidx_d fkhTrlEnd (by unfold fkhTrlEnd; omega) (by decide) (by decide) (by decide)]
        have hlv_eq : ∀ v < mv.toNat, scrd[4224 + v]?.getD 0#32 = scr_in[4224 + v]?.getD 0#32 :=
          fun v hv => by
            rw [hidx_d (4224 + v) (by omega) (by unfold fkhNc; omega) (by unfold fkhAlen; omega)
              (by unfold fkhNunits; omega)]
        have htrl_eq : ∀ i < mv.toNat,
            scrd[4224 + 5 * mv.toNat + i]?.getD 0#32 = scr_in[4224 + 5 * mv.toNat + i]?.getD 0#32 :=
          fun i hi => by
            rw [hidx_d (4224 + 5 * mv.toNat + i) (by omega) (by unfold fkhNc; omega)
              (by unfold fkhAlen; omega) (by unfold fkhNunits; omega)]
        have hnv_le : (scr_in[fkhNv]?.getD 0#32).toNat ≤ mv.toNat := by
          have := hready.1.2.1.1; rwa [hmv_in] at this
        have hte_le : (scr_in[fkhTrlEnd]?.getD 0#32).toNat ≤ mv.toNat := by
          have := hready.1.2.2.2.2.1.1; omega
        have ⟨hpre_as, horige, _⟩ := dk6_assign_pre_after_bt (uip := uip) hoke hmv_d hnc_d hinvd
          horigd
          (by rw [hnv_d]; exact hready.2.2.1)
          (by rw [hlvl_d]; exact hready.2.2.2.1)
          (by rw [hlvl_d, hlv_eq _ (by have := hready.2.2.1; omega)]; exact hready.2.2.2.2.1)
          (by rcases hready.2.2.2.2.2.1 with rfl | ⟨ti, hti, htl⟩
              · exact Or.inl rfl
              · refine Or.inr ⟨ti, by rw [hte_d]; exact hti, ?_⟩
                rw [htrl_eq ti (by omega), hlv_eq _ (by
                  have := (hready.1.2.2.2.2.1.2.2.2.2.2.1 ti hti).1; rw [hmv_in] at this; omega)]
                simpa only [hmv_in] using htl)
          hnkl_lo hsz_d
          (by rw [hlit_d 0 (by omega), Nat.add_zero]
              have h0 := hready.2.2.2.2.2.2.1; rw [hmv_in] at h0; rw [h0])
          (fun k hk1 hk2 => by
            rw [hlit_d k (by omega)]
            have hkl_k := hready.2.2.2.2.2.2.2.1 k (by omega)
            have ⟨hlvl_k, j, hj, htrl_j⟩ := hready.2.2.2.2.2.2.2.2.1 k hk1 hk2
            rw [hmv_in] at hkl_k hlvl_k htrl_j
            exact ⟨by rw [hlv_eq _ (by omega)]; exact hlvl_k,
              j, by rw [hte_d]; exact hj, by rw [htrl_eq j (by omega)]; exact htrl_j⟩)
          hfr_bt hbt_sem
        have horig_ef : DefK6OrigPres scre scrf := by
          have honce : (scre[fkhOrigNc]?.getD 0#32).toNat ≤ (scre[fkhNc]?.getD 0#32).toNat :=
            hpre_as.1.2.1
          have hmve : (scre[fkhMaxV]?.getD 0#32).toNat = mv.toNat := by
            unfold fkhMaxV; rw [hpe.2.2.2.2.2.2.2.2.2.1, hmv_eq]
          have hmv_ef : scrf[fkhMaxV]? = scre[fkhMaxV]? :=
            hfr_as.2.1 fkhMaxV (by decide) (by decide) (by decide) (by decide) (by decide)
              (by decide) (by decide)
          refine ⟨hfr_as.2.1 fkhOrigNc (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide), hmv_ef, fun c hc => ?_⟩
          have hc_nc := Nat.lt_of_lt_of_le hc honce
          have hcl_c := hfr_as.2.2.2.2.2.2.2.2.1 c hc_nc
          have hend_le := (hpre_as.1.2.2.1 c hc_nc).1
          dsimp only [dk6End] at hend_le
          refine ⟨by dsimp only [dk6Aux]; rw [hmv_ef, hcl_c.2.2],
            by dsimp only [dk6Sz, dk6Meta]; rw [hmv_ef, hcl_c.2.1], fun k hk => ?_⟩
          refine ⟨k, by dsimp only [dk6Sz, dk6Meta]; rw [hmv_ef, hcl_c.2.1]; exact hk, ?_⟩
          dsimp only [dk6Lit, dk6Off]; rw [hmv_ef, hcl_c.1]
          have hlt : (scre[4224 + 29 * (scre[fkhMaxV]?.getD 0#32).toNat + c]?.getD 0#32).toNat + k <
              (scre[fkhAlen]?.getD 0#32).toNat := by
            dsimp only [dk6Off] at hend_le; split at hend_le <;> omega
          have h1 := hfr_as.2.2.2.2.2.2.2.2.2 _ hlt
          rw [show 4224 + 47 * (scre[fkhMaxV]?.getD 0#32).toNat +
            ((scre[4224 + 29 * (scre[fkhMaxV]?.getD 0#32).toNat + c]?.getD 0#32).toNat + k) =
            4224 + 47 * (scre[fkhMaxV]?.getD 0#32).toNat +
            (scre[4224 + 29 * (scre[fkhMaxV]?.getD 0#32).toNat + c]?.getD 0#32).toNat + k
            by omega] at h1
          rw [h1]
        exact ⟨hsem_as hpre_as, dk6_origPres_trans horige horig_ef⟩
      · refine scr_jnz_eq_imm (fun hnkl1 => ?_) (fun hnkl_ne => ?_)
        · have hnkl1' : nkl.toNat = 1 := by
            have := congrArg BitVec.toNat hnkl1; exact this
          refine head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
            scr_imm_load_wp (n := 4211) rfl (by simp only [List.length_set]; rw [hlb]; omega)
              hm5 ?_
          let nu := scrc[4211]'(by simp only [scrc, List.length_set]; rw [hlb]; omega)
          refine wp_join0 invAfter (fun _ m' hm' => head_wp_jump rfl rfl (hJ m' hm'))
            (fun J2 hJ2 => ?_)
          refine scr_jnz_ult (fun hnu_lt => ?_) (fun hnu_ge => ?_)
          · change nu.toNat < (mv <<< (1 : Nat)).toNat at hnu_lt
            rw [scr_bv32_shl1_nat (by omega)] at hnu_lt
            have ho41 : (4224#32 + 41#32 * mv).toNat = 4224 + 41 * mv.toNat := by
              have h1 := scr_off_k_add 41 (mv := mv) (x := 0#32)
                (by change 4224 + 41 * mv.toNat + 0 < 2 ^ 32; omega)
              simpa using h1
            have hnu_off : (4224#32 + 41#32 * mv + nu).toNat = 4224 + 41 * mv.toNat + nu.toNat := by
              rw [BitVec.toNat_add, ho41]; exact Nat.mod_eq_of_lt (by omega)
            refine scr_off_store_wp (n := 4224 + 41 * mv.toNat + nu.toNat) hnu_off
              (by simp only [List.length_set]; rw [hlb]; omega) hm5 fun m6 hm6 =>
              scr_imm_ptr_wp (n := 4211) rfl <|
              head_wp_add rfl rfl <|
              scr_store_at_wp (n := 4211)
                (by simp only [List.length_set]; rw [hlb]; omega) hm6 fun m7 hm7 =>
              head_wp_jump rfl rfl (hJ2 m7 ?_)
            have hmv_nat : scr0[4214]?.getD 0#32 = BitVec.ofNat 32 mv.toNat := by
              rw [hmv_eq, BitVec.ofNat_toNat, BitVec.setWidth_eq]
            have hup := fidAnaPost_of_unit_push (nc := nc.toNat) hfin.1 hfin.2 h4214 hmv_nat
              hmv_hi hnu_lt
            have hnu1 : BitVec.ofNat 32 (nu.toNat + 1) = nu + 1#32 := by
              apply BitVec.eq_of_toNat_eq
              rw [BitVec.toNat_ofNat, scr_bv32_add1 (by omega), Nat.mod_eq_of_lt (by omega)]
            have hnc_bv : BitVec.ofNat 32 nc.toNat = nc := by
              rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
            rw [hnu1, hnc_bv] at hup
            refine ⟨_, hup.1, hup.2, fun hpre0 => ?_, hm7⟩
            have hcm := dk6_inv_of_ana_commit hmv_in hnc_in hal_in hac_in hmv_lo hmv_hi hnc_lt
              hnkl_lo hnkl_hi halen_le (hsemin hpre0) (by rw [hlb, hkin.1]) hpre_b hkl_b hres_b
            have ⟨hcl_c, hu_c, ⟨chs, hw_c, _, _⟩, htr_c, hfl_c, horig_c, hsz_c, hlit_c, hidx_c⟩ :=
              hcm
            have hnu_gd : scrc[fkhNunits]?.getD 0#32 = nu := by
              dsimp only [fkhNunits, nu]; rw [List.getElem?_eq_getElem, Option.getD_some]
            have hnc_gt : nc.toNat < (scrc[fkhNc]?.getD 0#32).toNat := by
              rw [h4193c, hnc1]; omega
            have ⟨hinv_d, horig_d, hsz_d, hlit_d, hidx_d⟩ := dk6_inv_of_ana_unit_push hfin.2 hmv_c
              hnc_gt hnu_gd hnu_lt (by rw [hsz_c, hnkl1'])
              ⟨hfin.2, hcl_c, hu_c, ⟨chs, hw_c⟩, htr_c, hfl_c⟩ horig_c
            exact ⟨hinv_d, horig_d,
              by rw [hidx_d fkhNc (by unfold fkhNc; omega) (by decide)]; exact hnc_gt,
              by rw [hsz_d, hnkl1'],
              fun k hk => by
                have hk0 : k = 0 := by omega
                subst hk0; rw [hlit_d, hlit_c 0 (by omega)],
              fun idx hlt h1 h2 h3 =>
                (hidx_d idx (by omega) h3).trans (hidx_c idx (by omega) h1 h2)⟩
          · refine head_wp_jump rfl rfl (hJ2 m5 ⟨scrc, hfin.1, hfin.2, fun hpre0 => ?_, hm5⟩)
            have ⟨hcl_c, hu_c, ⟨chs, hw_c, _, _⟩, htr_c, hfl_c, horig_c, hsz_c, hlit_c, hidx_c⟩ :=
              dk6_inv_of_ana_commit hmv_in hnc_in hal_in hac_in hmv_lo hmv_hi hnc_lt
                hnkl_lo hnkl_hi halen_le (hsemin hpre0) (by rw [hlb, hkin.1]) hpre_b hkl_b hres_b
            exact ⟨⟨hfin.2, hcl_c, hu_c, ⟨chs, hw_c⟩, htr_c, hfl_c⟩, horig_c,
              by rw [h4193c, hnc1]; omega, hsz_c, hlit_c,
              fun idx hlt h1 h2 _ => hidx_c idx (by omega) h1 h2⟩
        · have hnkl_ge2 : 2 ≤ nkl.toNat := by
            have hne : nkl.toNat ≠ 1 := fun h1 => hnkl_ne (BitVec.eq_of_toNat_eq h1)
            omega
          have ho8 : (4224#32 + 8#32 * mv).toNat = 4224 + 8 * mv.toNat := by
            have h1 := scr_off_k_add 8 (mv := mv) (x := 0#32)
              (by change 4224 + 8 * mv.toNat + 0 < 2 ^ 32; omega)
            simpa using h1
          have hscrc_len : scrc.length = scr0.length := hfin.1.1
          refine scr_ptr_wp (n := 4224 + 8 * mv.toNat) ho8 <|
            scr_load_at_wp (n := 4224 + 8 * mv.toNat)
              (by simp only [List.length_set]; rw [hlb]; omega) hm5 <|
            head_wp_add rfl rfl <|
            scr_ptr_wp (n := 4224 + 8 * mv.toNat + 1)
              (scr_off_k_add 8 (mv := mv) (x := 1#32)
                (by change 4224 + 8 * mv.toNat + 1 < 2 ^ 32; omega)) <|
            scr_load_at_wp (n := 4224 + 8 * mv.toNat + 1)
              (by simp only [List.length_set]; rw [hlb]; omega) hm5 ?_
          refine fidAna_call_watch hWatch hFr hfin.2 h4214 hmv_eq hmv_hi hm5 hfin.1
            (fun scrd md hpd hokd hfr_w hwp_w hmd => head_wp_jump rfl rfl (hJ md ?_))
          refine ⟨scrd, hpd, hokd, fun hpre0 => ?_, hmd⟩
          have hready := hsemin hpre0
          have ⟨hcl_c, hu_c, hch_c, htr_c, hfl_c, horig_c, hsz_c, hlit_c, hidx_c⟩ :=
            dk6_inv_of_ana_commit hmv_in hnc_in hal_in hac_in hmv_lo hmv_hi hnc_lt
              hnkl_lo hnkl_hi halen_le hready (by rw [hlb, hkin.1]) hpre_b hkl_b hres_b
          have hnc_gt : nc.toNat < (scrc[fkhNc]?.getD 0#32).toNat := by
            rw [h4193c, hnc1]; omega
          have hnv_c : scrc[fkhNv]?.getD 0#32 = scr_in[fkhNv]?.getD 0#32 := by
            rw [hidx_c fkhNv (by unfold fkhNv; omega) (by decide) (by decide)]
          have hl0_eq : (scrc[4224 + 8 * mv.toNat]'(by rw [hscrc_len]; omega)).toNat =
              dk6Lit scrc nc.toNat 0 := by
            rw [hlit_c 0 (by omega), Nat.add_zero,
              ← hidx_c (4224 + 8 * mv.toNat) (by omega)
                (by unfold fkhNc; omega) (by unfold fkhAlen; omega),
              List.getElem?_eq_getElem (by rw [hscrc_len]; omega), Option.getD_some]
          have hl1_eq : (scrc[4224 + 8 * mv.toNat + 1]'(by rw [hscrc_len]; omega)).toNat =
              dk6Lit scrc nc.toNat 1 := by
            rw [hlit_c 1 (by omega),
              ← hidx_c (4224 + 8 * mv.toNat + 1) (by omega)
                (by unfold fkhNc; omega) (by unfold fkhAlen; omega),
              List.getElem?_eq_getElem (by rw [hscrc_len]; omega), Option.getD_some]
          have ⟨hinv_d, horig_d, hsz_d, hlit_d, hidx_d⟩ := dk6_inv_of_ana_watch hokd hmv_c hnc_gt
            hl0_eq hl1_eq
            (by rw [hl0_eq, hlit_c 0 (by omega), hnv_c]
                have := hready.2.2.2.2.2.2.2.1 0 (by omega); rwa [hmv_in] at this)
            (by rw [hl1_eq, hlit_c 1 (by omega), hnv_c]
                have := hready.2.2.2.2.2.2.2.1 1 (by omega); rwa [hmv_in] at this)
            hsz_c hnkl_ge2 hcl_c hu_c htr_c hfl_c horig_c hch_c hfr_w hwp_w
            (by rw [hscrc_len]; omega)
            (by rw [hscrc_len, hidx_c fkhAcap (by unfold fkhAcap; omega) (by decide) (by decide),
                  hac_in]
                exact hlen_scr)
          exact ⟨hinv_d, horig_d, by rw [hidx_d fkhNc (by unfold fkhNc; omega)]; exact hnc_gt,
            hsz_d, fun k hk => (hlit_d k hk).trans (hlit_c k hk),
            fun idx hlt h1 h2 _ => (hidx_d idx hlt).trans (hidx_c idx (by omega) h1 h2)⟩

end LeanQbe.T.Examples.Kissat.Proofs.Definition
