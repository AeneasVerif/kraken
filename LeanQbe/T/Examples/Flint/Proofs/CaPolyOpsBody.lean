/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Src.CaPoly
public import LeanQbe.T.Examples.Flint.Spec.CaFull
public import LeanQbe.T.Examples.Flint.Proofs.CaMath
public import LeanQbe.T.Examples.Flint.Proofs.CaHeap
public import LeanQbe.T.Examples.Flint.Proofs.CaTailKit
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.Std.Loop
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.WPLemmas
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
import Init.Omega

/-!
# FrameCalc WP Soundness Proofs for Calcium `CaPoly` Ops (`Flint/Proofs/CaPolyOps.lean`)

`Γ`-parametric FrameCalc WP soundness (`set_option framecalc.check true`, `<= std3`, `0` `sorry`)
for `ca_poly_mul` (Fn 92) and `ca_poly_set_roots` (Fn 93) of `Flint/Src/CaPoly.lean`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Flint.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.FC.Ext
open LeanQbe.T.C0Grind
open LeanQbe.T.Std.BigNum
open LeanQbe.T.Std.BigNum.Proofs
open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Src.CaPoly
open LeanQbe.T.Examples.Flint.Spec
open LeanQbe.T.Examples.Flint.Spec.CaDeps
open scoped LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.C0Grind

public section

/-! ## 1. `ca_poly_mul_wp` (Fn 92) -/

private def caPolyMulRest (resPtr aPtr bPtr : BitVec 64) (csA csB : List CaElemRef)
    (st : PoolState) : Mem 64 → Prop :=
  if resPtr = aPtr then if resPtr = bPtr then emp else CaPolyFullAt st bPtr csB
  else if resPtr = bPtr then CaPolyFullAt st aPtr csA
  else if aPtr = bPtr then CaPolyFullAt st aPtr csA
  else CaPolyFullAt st aPtr csA ⋆ CaPolyFullAt st bPtr csB

/-- Unify all 5 aliasing cases of `caPolyMulFullSpec` with fixed `(cA, cB)` backing pointers. -/
private theorem caPolyMul_unpack_raw {st : PoolState} {resPtr aPtr bPtr : BitVec 64}
    {csRes csA csB : List CaElemRef} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : ((if resPtr = aPtr then
        if resPtr = bPtr then fun m0 => csRes = csA ∧ csA = csB ∧ CaPolyFullAt st resPtr csA m0
        else fun m0 => csRes = csA ∧ (CaPolyFullAt st resPtr csA ⋆ CaPolyFullAt st bPtr csB) m0
      else if resPtr = bPtr then
        fun m0 => csRes = csB ∧ (CaPolyFullAt st resPtr csB ⋆ CaPolyFullAt st aPtr csA) m0
      else if aPtr = bPtr then
        fun m0 => csA = csB ∧ (CaPolyFullAt st resPtr csRes ⋆ CaPolyFullAt st aPtr csA) m0
      else CaPolyFullAt st resPtr csRes ⋆ CaPolyFullAt st aPtr csA ⋆ CaPolyFullAt st bPtr csB) ⋆
      R) m) :
    ∃ (cA cB : BitVec 64) (Pack : PoolState → Mem 64 → Prop),
      csA.length < 2 ^ 24 ∧ csB.length < 2 ^ 24 ∧ (Pack st ⋆ R) m ∧
      (∀ st0 st1, st0.Extends st1 → ∀ mx, Pack st0 mx → Pack st1 mx) ∧
      (∀ st' F mx, (Pack st' ⋆ F) mx →
        (CaPolyFullAt st' resPtr csRes ⋆ caPolyMulRest resPtr aPtr bPtr csA csB st' ⋆ F) mx) ∧
      (∀ st' F mx, (Pack st' ⋆ F) mx →
        loadVal mx i64 aPtr = some cA ∧
        loadVal mx i64 (aPtr + 8#64) = some (BitVec.ofNat 64 csA.length) ∧
        loadVal mx i64 bPtr = some cB ∧
        loadVal mx i64 (bPtr + 8#64) = some (BitVec.ofNat 64 csB.length) ∧
        (∀ i (hi : i < csA.length), CaReads st' mx (cA + BitVec.ofNat 64 (144 * i)) (csA[i]'hi)) ∧
        (∀ j (hj : j < csB.length), CaReads st' mx (cB + BitVec.ofNat 64 (144 * j)) (csB[j]'hj))) :=
          by
  by_cases h1 : resPtr = aPtr
  · by_cases h2 : resPtr = bPtr
    · subst h1; subst h2; simp only [↓reduceIte] at hm
      obtain ⟨m1, m2, hu, hd, ⟨hRA, hAB, hP⟩, hR⟩ := sep_iff.mp hm; subst hRA; subst hAB
      obtain ⟨cA, allocA, hleA, hltA, hRaw⟩ := caPolyFullAt_to_raw
        (sep_iff.mpr ⟨m1, m2, hu, hd, hP, hR⟩)
      refine ⟨cA, cA, fun st' => CaPolyRaw st' resPtr cA csRes.length allocA csRes,
        by omega, by omega, hRaw, fun _ _ hE _ hx => CaPolyRaw.mono hE hx,
        fun st' F mx hmx => by
          dsimp only at hmx; unfold caPolyMulRest; simp only [↓reduceIte]
          have hF := caPolyRaw_to_full rfl hleA hltA hmx; framecalc using hF,
        fun st' F mx hmx => by
          dsimp only at hmx
          exact ⟨caPolyRaw_load_coeffs _ _ _ _ _ _ hmx, caPolyRaw_load_len _ _ _ _ _ _ hmx,
            caPolyRaw_load_coeffs _ _ _ _ _ _ hmx, caPolyRaw_load_len _ _ _ _ _ _ hmx,
            fun i hi => caPolyRaw_getElem_reads _ _ _ _ _ _ hi hmx,
            fun j hj => caPolyRaw_getElem_reads _ _ _ _ _ _ hj hmx⟩⟩
    · subst h1; simp only [↓reduceIte, h2] at hm
      obtain ⟨m1, m2, hu, hd, ⟨hRA, hP⟩, hR⟩ := sep_iff.mp hm; subst hRA
      have h0 := sep_iff.mpr ⟨m1, m2, hu, hd, hP, hR⟩
      obtain ⟨cA, allocA, hleA, hltA, hRawA⟩ := caPolyFullAt_to_raw
        (by framecalc using h0 : (CaPolyFullAt st resPtr csRes ⋆ (CaPolyFullAt st bPtr csB ⋆ R)) m)
      obtain ⟨cB, allocB, hleB, hltB, hRawB⟩ := caPolyFullAt_to_raw
        (by framecalc using hRawA : (CaPolyFullAt st bPtr csB ⋆
          (CaPolyRaw st resPtr cA csRes.length allocA csRes ⋆ R)) m)
      refine ⟨cA, cB, fun st' => CaPolyRaw st' resPtr cA csRes.length allocA csRes ⋆
          CaPolyRaw st' bPtr cB csB.length allocB csB, by omega, by omega,
        by dsimp only; framecalc using hRawB,
        fun _ _ hE _ hx => by
          obtain ⟨mA, mB, rfl, hd, hA, hB⟩ := sep_iff.mp hx
          exact sep_iff.mpr ⟨mA, mB, rfl, hd, CaPolyRaw.mono hE hA, CaPolyRaw.mono hE hB⟩,
        fun st' F mx hmx => by
          dsimp only at hmx; unfold caPolyMulRest; simp only [↓reduceIte, h2]
          have h1' := caPolyRaw_to_full rfl hleA hltA
            (by framecalc using hmx : (CaPolyRaw st' resPtr cA csRes.length allocA csRes ⋆
              (CaPolyRaw st' bPtr cB csB.length allocB csB ⋆ F)) mx)
          have h2' := caPolyRaw_to_full rfl hleB hltB
            (by framecalc using h1' : (CaPolyRaw st' bPtr cB csB.length allocB csB ⋆
              (CaPolyFullAt st' resPtr csRes ⋆ F)) mx)
          framecalc using h2',
        fun st' F mx hmx => by
          dsimp only at hmx
          have hA : (CaPolyRaw st' resPtr cA csRes.length allocA csRes ⋆
              (CaPolyRaw st' bPtr cB csB.length allocB csB ⋆ F)) mx := by framecalc using hmx
          have hB : (CaPolyRaw st' bPtr cB csB.length allocB csB ⋆
              (CaPolyRaw st' resPtr cA csRes.length allocA csRes ⋆ F)) mx := by framecalc using hmx
          exact ⟨caPolyRaw_load_coeffs _ _ _ _ _ _ hA, caPolyRaw_load_len _ _ _ _ _ _ hA,
            caPolyRaw_load_coeffs _ _ _ _ _ _ hB, caPolyRaw_load_len _ _ _ _ _ _ hB,
            fun i hi => caPolyRaw_getElem_reads _ _ _ _ _ _ hi hA,
            fun j hj => caPolyRaw_getElem_reads _ _ _ _ _ _ hj hB⟩⟩
  · by_cases h2 : resPtr = bPtr
    · subst h2; simp only [h1, ↓reduceIte] at hm
      obtain ⟨m1, m2, hu, hd, ⟨hRB, hP⟩, hR⟩ := sep_iff.mp hm; subst hRB
      have h0 := sep_iff.mpr ⟨m1, m2, hu, hd, hP, hR⟩
      obtain ⟨cB, allocB, hleB, hltB, hRawB⟩ := caPolyFullAt_to_raw
        (by framecalc using h0 : (CaPolyFullAt st resPtr csRes ⋆ (CaPolyFullAt st aPtr csA ⋆ R)) m)
      obtain ⟨cA, allocA, hleA, hltA, hRawA⟩ := caPolyFullAt_to_raw
        (by framecalc using hRawB : (CaPolyFullAt st aPtr csA ⋆
          (CaPolyRaw st resPtr cB csRes.length allocB csRes ⋆ R)) m)
      refine ⟨cA, cB, fun st' => CaPolyRaw st' resPtr cB csRes.length allocB csRes ⋆
          CaPolyRaw st' aPtr cA csA.length allocA csA, by omega, by omega,
        by dsimp only; framecalc using hRawA,
        fun _ _ hE _ hx => by
          obtain ⟨mB, mA, rfl, hd, hB, hA⟩ := sep_iff.mp hx
          exact sep_iff.mpr ⟨mB, mA, rfl, hd, CaPolyRaw.mono hE hB, CaPolyRaw.mono hE hA⟩,
        fun st' F mx hmx => by
          dsimp only at hmx; unfold caPolyMulRest; simp only [h1, ↓reduceIte]
          have h1' := caPolyRaw_to_full rfl hleB hltB
            (by framecalc using hmx : (CaPolyRaw st' resPtr cB csRes.length allocB csRes ⋆
              (CaPolyRaw st' aPtr cA csA.length allocA csA ⋆ F)) mx)
          have h2' := caPolyRaw_to_full rfl hleA hltA
            (by framecalc using h1' : (CaPolyRaw st' aPtr cA csA.length allocA csA ⋆
              (CaPolyFullAt st' resPtr csRes ⋆ F)) mx)
          framecalc using h2',
        fun st' F mx hmx => by
          dsimp only at hmx
          have hA : (CaPolyRaw st' aPtr cA csA.length allocA csA ⋆
              (CaPolyRaw st' resPtr cB csRes.length allocB csRes ⋆ F)) mx := by framecalc using hmx
          have hB : (CaPolyRaw st' resPtr cB csRes.length allocB csRes ⋆
              (CaPolyRaw st' aPtr cA csA.length allocA csA ⋆ F)) mx := by framecalc using hmx
          exact ⟨caPolyRaw_load_coeffs _ _ _ _ _ _ hA, caPolyRaw_load_len _ _ _ _ _ _ hA,
            caPolyRaw_load_coeffs _ _ _ _ _ _ hB, caPolyRaw_load_len _ _ _ _ _ _ hB,
            fun i hi => caPolyRaw_getElem_reads _ _ _ _ _ _ hi hA,
            fun j hj => caPolyRaw_getElem_reads _ _ _ _ _ _ hj hB⟩⟩
    · by_cases h3 : aPtr = bPtr
      · subst h3; simp only [h1, ↓reduceIte] at hm
        obtain ⟨m1, m2, hu, hd, ⟨hAB, hP⟩, hR⟩ := sep_iff.mp hm; subst hAB
        have h0 := sep_iff.mpr ⟨m1, m2, hu, hd, hP, hR⟩
        obtain ⟨cA, allocA, hleA, hltA, hRawA⟩ := caPolyFullAt_to_raw
          (by framecalc using h0 :
            (CaPolyFullAt st aPtr csA ⋆ (CaPolyFullAt st resPtr csRes ⋆ R)) m)
        refine ⟨cA, cA, fun st' => CaPolyFullAt st' resPtr csRes ⋆
            CaPolyRaw st' aPtr cA csA.length allocA csA, by omega, by omega,
          by dsimp only; framecalc using hRawA,
          fun _ _ hE _ hx => by
            obtain ⟨mR, mA, rfl, hd, hR, hA⟩ := sep_iff.mp hx
            exact sep_iff.mpr ⟨mR, mA, rfl, hd, CaPolyFullAt.mono hE hR, CaPolyRaw.mono hE hA⟩,
          fun st' F mx hmx => by
            dsimp only at hmx; unfold caPolyMulRest; simp only [h1, ↓reduceIte]
            have h1' := caPolyRaw_to_full rfl hleA hltA
              (by framecalc using hmx : (CaPolyRaw st' aPtr cA csA.length allocA csA ⋆
                (CaPolyFullAt st' resPtr csRes ⋆ F)) mx)
            framecalc using h1',
          fun st' F mx hmx => by
            dsimp only at hmx
            have hA : (CaPolyRaw st' aPtr cA csA.length allocA csA ⋆
                (CaPolyFullAt st' resPtr csRes ⋆ F)) mx := by framecalc using hmx
            exact ⟨caPolyRaw_load_coeffs _ _ _ _ _ _ hA, caPolyRaw_load_len _ _ _ _ _ _ hA,
              caPolyRaw_load_coeffs _ _ _ _ _ _ hA, caPolyRaw_load_len _ _ _ _ _ _ hA,
              fun i hi => caPolyRaw_getElem_reads _ _ _ _ _ _ hi hA,
              fun j hj => caPolyRaw_getElem_reads _ _ _ _ _ _ hj hA⟩⟩
      · simp only [h1, h2, h3, ↓reduceIte] at hm
        obtain ⟨cA, allocA, hleA, hltA, hRawA⟩ := caPolyFullAt_to_raw
          (by framecalc using hm : (CaPolyFullAt st aPtr csA ⋆
            (CaPolyFullAt st resPtr csRes ⋆ CaPolyFullAt st bPtr csB ⋆ R)) m)
        obtain ⟨cB, allocB, hleB, hltB, hRawB⟩ := caPolyFullAt_to_raw
          (by framecalc using hRawA : (CaPolyFullAt st bPtr csB ⋆
            (CaPolyFullAt st resPtr csRes ⋆ CaPolyRaw st aPtr cA csA.length allocA csA ⋆ R)) m)
        refine ⟨cA, cB, fun st' => CaPolyFullAt st' resPtr csRes ⋆
            CaPolyRaw st' aPtr cA csA.length allocA csA ⋆
            CaPolyRaw st' bPtr cB csB.length allocB csB, by omega, by omega,
          by dsimp only; framecalc using hRawB,
          fun st0 st1 hE mx hx => by
            dsimp only at hx ⊢
            obtain ⟨mR, mAB, hu1, hd1, hR, hAB⟩ := sep_iff.mp
              (by framecalc using hx : (CaPolyFullAt st0 resPtr csRes ⋆
                (CaPolyRaw st0 aPtr cA csA.length allocA csA ⋆
                 CaPolyRaw st0 bPtr cB csB.length allocB csB)) mx)
            obtain ⟨mA, mB, rfl, hd2, hA, hB⟩ := sep_iff.mp hAB
            have h0 := sep_iff.mpr ⟨mR, mA.union mB, hu1, hd1, CaPolyFullAt.mono hE hR,
              sep_iff.mpr ⟨mA, mB, rfl, hd2, CaPolyRaw.mono hE hA, CaPolyRaw.mono hE hB⟩⟩
            framecalc using h0,
          fun st' F mx hmx => by
            dsimp only at hmx; unfold caPolyMulRest; simp only [h1, h2, h3, ↓reduceIte]
            have h1' := caPolyRaw_to_full rfl hleA hltA
              (by framecalc using hmx : (CaPolyRaw st' aPtr cA csA.length allocA csA ⋆
                (CaPolyRaw st' bPtr cB csB.length allocB csB ⋆
                 CaPolyFullAt st' resPtr csRes ⋆ F)) mx)
            have h2' := caPolyRaw_to_full rfl hleB hltB
              (by framecalc using h1' : (CaPolyRaw st' bPtr cB csB.length allocB csB ⋆
                (CaPolyFullAt st' aPtr csA ⋆ CaPolyFullAt st' resPtr csRes ⋆ F)) mx)
            framecalc using h2',
          fun st' F mx hmx => by
            dsimp only at hmx
            have hA : (CaPolyRaw st' aPtr cA csA.length allocA csA ⋆
                (CaPolyFullAt st' resPtr csRes ⋆
                 CaPolyRaw st' bPtr cB csB.length allocB csB ⋆ F)) mx := by framecalc using hmx
            have hB : (CaPolyRaw st' bPtr cB csB.length allocB csB ⋆
                (CaPolyFullAt st' resPtr csRes ⋆
                 CaPolyRaw st' aPtr cA csA.length allocA csA ⋆ F)) mx := by framecalc using hmx
            exact ⟨caPolyRaw_load_coeffs _ _ _ _ _ _ hA, caPolyRaw_load_len _ _ _ _ _ _ hA,
              caPolyRaw_load_coeffs _ _ _ _ _ _ hB, caPolyRaw_load_len _ _ _ _ _ _ hB,
              fun i hi => caPolyRaw_getElem_reads _ _ _ _ _ _ hi hA,
              fun j hj => caPolyRaw_getElem_reads _ _ _ _ _ _ hj hB⟩⟩

private def cMulConvTerm (denA denB : List CComplex) (k i : Nat) : CComplex :=
  if i ≤ k ∧ k - i < denB.length then
    CComplex.cMul (denA.getD i (0, 0)) (denB.getD (k - i) (0, 0))
  else (0, 0)

private theorem cPolyMul_finish_eval {denA denB denOut : List CComplex}
    (haPos : 0 < denA.length) (hbPos : 0 < denB.length)
    (hlen : denOut.length = denA.length + denB.length - 1)
    (hEntry : ∀ k (hk : k < denOut.length),
      denOut[k]'hk = cSum (cMulConvTerm denA denB k) denA.length) (z : CComplex) :
    evalCPoly denOut z = CComplex.cMul (evalCPoly denA z) (evalCPoly denB z) := by
  have heq : denOut = cPolyMul denA denB := by
    have hna : denA.isEmpty = false := by cases denA with | nil => simp at haPos | cons _ _ => rfl
    have hnb : denB.isEmpty = false := by cases denB with | nil => simp at hbPos | cons _ _ => rfl
    apply List.ext_getElem (by simp [cPolyMul, hna, hnb, hlen])
    intro k hk1 hk2
    rw [hEntry k hk1]; simp only [cPolyMul, hna, hnb, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
      List.getElem_ofFn]; rfl
  rw [heq]; exact evalCPoly_mul denA denB z

private theorem cPolyMul_zero_row {denA denB : List CComplex} {i k : Nat}
    (ha0 : denA.getD i (0, 0) = (0, 0)) :
    cSum (cMulConvTerm denA denB k) (i + 1) = cSum (cMulConvTerm denA denB k) i := by
  simp only [cSum, cMulConvTerm, ha0]
  by_cases hc : i ≤ k ∧ k - i < denB.length
  · rw [ite_eq_left_iff.mpr (fun h => absurd hc h), zero_cMul_pair]; change _ + 0 = _; grind
  · rw [ite_eq_right_iff.mpr (fun h => absurd h hc)]; change _ + 0 = _; grind

private theorem cPolyMul_inner_done {denA denB : List CComplex} {i k : Nat} :
    cSum (cMulConvTerm denA denB k) (if i ≤ k ∧ k < i + denB.length then i + 1 else i) =
      cSum (cMulConvTerm denA denB k) (i + 1) := by
  by_cases hc : i ≤ k ∧ k < i + denB.length
  · rw [ite_eq_left_iff.mpr (fun h => absurd hc h)]
  · rw [ite_eq_right_iff.mpr (fun h => absurd h hc)]
    simp only [cSum, cMulConvTerm]
    have hno : ¬ (i ≤ k ∧ k - i < denB.length) := by omega
    rw [ite_eq_right_iff.mpr (fun h => absurd h hno)]; change _ = _ + 0; grind

private theorem caPolyMul_retire_tmp_prod {L : CaCtxLayout}
    {ctx resPtr aPtr bPtr tmp prod : BitVec 64}
    {st : PoolState} {ar : ArenaState} {cs : CaCtxState}
    {csRes csA csB tmpEs : List CaElemRef} {R : Mem 64 → Prop} {m : Mem 64} (har : ar.Wf)
    (hm : (CaCtxFullAt L ctx st ar cs ⋆ CaFullArrayAt st tmp tmpEs ⋆ CaFullSlot prod ⋆
      CaPolyFullAt st resPtr csRes ⋆ caPolyMulRest resPtr aPtr bPtr csA csB st ⋆ R) m) :
    ∃ ar' : ArenaState, ar'.Wf ∧ ar.Extends ar' ∧
      (CaCtxFullAt L ctx st ar' cs ⋆ CaPolySlot resPtr ⋆
       caPolyMulRest resPtr aPtr bPtr csA csB st ⋆ R) m := by
  obtain ⟨ar1, har1, h1, hm1⟩ := caCtxFullAt_retire_array har
    (by framecalc using hm : (CaCtxFullAt L ctx st ar cs ⋆ CaFullArrayAt st tmp tmpEs ⋆
      (CaFullSlot prod ⋆ CaPolyFullAt st resPtr csRes ⋆
       caPolyMulRest resPtr aPtr bPtr csA csB st ⋆ R)) m)
  obtain ⟨ar2, har2, h2, hm2⟩ := caCtxFullAt_retire_fullSlot har1
    (by framecalc using hm1 : (CaCtxFullAt L ctx st ar1 cs ⋆ CaFullSlot prod ⋆
      (CaPolyFullAt st resPtr csRes ⋆ caPolyMulRest resPtr aPtr bPtr csA csB st ⋆ R)) m)
  have hS := sep_mono (P' := CaPolySlot resPtr) (fun _ h => caPolyFullAt_to_caPolySlot h)
    (by framecalc using hm2 : (CaPolyFullAt st resPtr csRes ⋆
      (CaCtxFullAt L ctx st ar2 cs ⋆ caPolyMulRest resPtr aPtr bPtr csA csB st ⋆ R)) m)
  exact ⟨ar2, har2, ArenaState.Extends.trans h1 h2, by framecalc using hS⟩

/-- Reassemble `CaFullArrayAt` after `ca_add` succeeds inside `ca_poly_mul`. -/
private theorem caPolyMul_add_succ_pack {L : CaCtxLayout} {ctx tmp prod : BitVec 64}
    {st2 st3 : PoolState} {ar3 : ArenaState} {cs3 : CaCtxState}
    {pe sumE : CaElemRef} {tsj : List CaElemRef} {idx : Nat}
    {Pack : PoolState → Mem 64 → Prop} {R : Mem 64 → Prop} {m3 : Mem 64}
    (hExt : st2.Extends st3) (hidx : idx < tsj.length)
    (hPackMono : ∀ s0 s1, s0.Extends s1 → ∀ mx, Pack s0 mx → Pack s1 mx)
    (hm3 : (CaCtxFullAt L ctx st3 ar3 cs3 ⋆
      CaFullAt st3 (tmp + BitVec.ofNat 64 (144 * idx)) sumE ⋆
      CaFullAt st2 prod pe ⋆ CaFullArrayAt st2 tmp (tsj.take idx) ⋆
      CaFullArrayAt st2 (tmp + BitVec.ofNat 64 (144 * (idx + 1))) (tsj.drop (idx + 1)) ⋆
      Pack st2 ⋆ R) m3) :
    (CaCtxFullAt L ctx st3 ar3 cs3 ⋆ CaFullArrayAt st3 tmp (tsj.set idx sumE) ⋆
      CaFullSlot prod ⋆ Pack st3 ⋆ R) m3 := by
  have h1 := sep_mono (P' := CaFullSlot prod) (fun _ h => caFullAt_to_caFullSlot h)
    (by framecalc using hm3 : (CaFullAt st2 prod pe ⋆
      (CaCtxFullAt L ctx st3 ar3 cs3 ⋆ CaFullAt st3 (tmp + BitVec.ofNat 64 (144 * idx)) sumE ⋆
       CaFullArrayAt st2 tmp (tsj.take idx) ⋆
       CaFullArrayAt st2 (tmp + BitVec.ofNat 64 (144 * (idx + 1))) (tsj.drop (idx + 1)) ⋆
       Pack st2 ⋆ R)) m3)
  have h2 := sep_mono (P' := CaFullArrayAt st3 tmp (tsj.take idx))
    (fun _ h => CaFullArrayAt.mono hExt h)
    (by framecalc using h1 : (CaFullArrayAt st2 tmp (tsj.take idx) ⋆
      (CaFullSlot prod ⋆ CaCtxFullAt L ctx st3 ar3 cs3 ⋆
       CaFullAt st3 (tmp + BitVec.ofNat 64 (144 * idx)) sumE ⋆
       CaFullArrayAt st2 (tmp + BitVec.ofNat 64 (144 * (idx + 1))) (tsj.drop (idx + 1)) ⋆
       Pack st2 ⋆ R)) m3)
  have h3 := sep_mono (P' := CaFullArrayAt st3
      (tmp + BitVec.ofNat 64 (144 * (idx + 1))) (tsj.drop (idx + 1)))
    (fun _ h => CaFullArrayAt.mono hExt h)
    (by framecalc using h2 : (CaFullArrayAt st2
      (tmp + BitVec.ofNat 64 (144 * (idx + 1))) (tsj.drop (idx + 1)) ⋆
      (CaFullArrayAt st3 tmp (tsj.take idx) ⋆ CaFullSlot prod ⋆
       CaCtxFullAt L ctx st3 ar3 cs3 ⋆
       CaFullAt st3 (tmp + BitVec.ofNat 64 (144 * idx)) sumE ⋆ Pack st2 ⋆ R)) m3)
  have h4 := sep_mono (P' := Pack st3) (fun _ h => hPackMono st2 st3 hExt _ h)
    (by framecalc using h3 : (Pack st2 ⋆
      (CaFullArrayAt st3 (tmp + BitVec.ofNat 64 (144 * (idx + 1))) (tsj.drop (idx + 1)) ⋆
       CaFullArrayAt st3 tmp (tsj.take idx) ⋆ CaFullSlot prod ⋆
       CaCtxFullAt L ctx st3 ar3 cs3 ⋆
       CaFullAt st3 (tmp + BitVec.ofNat 64 (144 * idx)) sumE ⋆ R)) m3)
  obtain ⟨mArr, mO, hu, hd, hArr, hO⟩ := sep_iff.mp
    (by framecalc using h4 :
      ((CaFullArrayAt st3 tmp (tsj.take idx) ⋆
        CaFullAt st3 (tmp + BitVec.ofNat 64 (144 * idx)) sumE ⋆
        CaFullArrayAt st3 (tmp + BitVec.ofNat 64 (144 * (idx + 1))) (tsj.drop (idx + 1))) ⋆
       (CaCtxFullAt L ctx st3 ar3 cs3 ⋆ CaFullSlot prod ⋆ Pack st3 ⋆ R)) m3)
  have hTot := sep_iff.mpr ⟨mArr, mO, hu, hd, caFullArrayAt_set hidx sumE hArr, hO⟩
  framecalc using hTot

/-- Retire split `tmp` + `prod` after `ca_add` fails inside `ca_poly_mul`. -/
private theorem caPolyMul_add_fail_retire {L : CaCtxLayout} {ctx tmp prod : BitVec 64}
    {st2 st3 : PoolState} {ar3 : ArenaState} {cs3 : CaCtxState}
    {pe : CaElemRef} {tsj : List CaElemRef} {idx : Nat}
    {Pack : PoolState → Mem 64 → Prop} {R : Mem 64 → Prop} {m3 : Mem 64}
    (har3 : ar3.Wf) (hExt : st2.Extends st3)
    (hPackMono : ∀ s0 s1, s0.Extends s1 → ∀ mx, Pack s0 mx → Pack s1 mx)
    (hm3 : (CaCtxFullAt L ctx st3 ar3 cs3 ⋆ CaFullSlot (tmp + BitVec.ofNat 64 (144 * idx)) ⋆
      CaFullAt st2 prod pe ⋆ CaFullArrayAt st2 tmp (tsj.take idx) ⋆
      CaFullArrayAt st2 (tmp + BitVec.ofNat 64 (144 * (idx + 1))) (tsj.drop (idx + 1)) ⋆
      Pack st2 ⋆ R) m3) :
    ∃ ar7 : ArenaState, ar7.Wf ∧ ar3.Extends ar7 ∧
      (CaCtxFullAt L ctx st3 ar7 cs3 ⋆ Pack st3 ⋆ R) m3 := by
  have h1 := sep_mono (P' := CaFullSlot prod) (fun _ h => caFullAt_to_caFullSlot h)
    (by framecalc using hm3 : (CaFullAt st2 prod pe ⋆
      (CaCtxFullAt L ctx st3 ar3 cs3 ⋆ CaFullSlot (tmp + BitVec.ofNat 64 (144 * idx)) ⋆
       CaFullArrayAt st2 tmp (tsj.take idx) ⋆
       CaFullArrayAt st2 (tmp + BitVec.ofNat 64 (144 * (idx + 1))) (tsj.drop (idx + 1)) ⋆
       Pack st2 ⋆ R)) m3)
  have h2 := sep_mono (P' := CaFullArrayAt st3 tmp (tsj.take idx))
    (fun _ h => CaFullArrayAt.mono hExt h)
    (by framecalc using h1 : (CaFullArrayAt st2 tmp (tsj.take idx) ⋆
      (CaFullSlot prod ⋆ CaCtxFullAt L ctx st3 ar3 cs3 ⋆
       CaFullSlot (tmp + BitVec.ofNat 64 (144 * idx)) ⋆
       CaFullArrayAt st2 (tmp + BitVec.ofNat 64 (144 * (idx + 1))) (tsj.drop (idx + 1)) ⋆
       Pack st2 ⋆ R)) m3)
  have h3 := sep_mono (P' := CaFullArrayAt st3
      (tmp + BitVec.ofNat 64 (144 * (idx + 1))) (tsj.drop (idx + 1)))
    (fun _ h => CaFullArrayAt.mono hExt h)
    (by framecalc using h2 : (CaFullArrayAt st2
      (tmp + BitVec.ofNat 64 (144 * (idx + 1))) (tsj.drop (idx + 1)) ⋆
      (CaFullArrayAt st3 tmp (tsj.take idx) ⋆ CaFullSlot prod ⋆ CaCtxFullAt L ctx st3 ar3 cs3 ⋆
       CaFullSlot (tmp + BitVec.ofNat 64 (144 * idx)) ⋆ Pack st2 ⋆ R)) m3)
  have h4 := sep_mono (P' := Pack st3) (fun _ h => hPackMono st2 st3 hExt _ h)
    (by framecalc using h3 : (Pack st2 ⋆
      (CaFullArrayAt st3 (tmp + BitVec.ofNat 64 (144 * (idx + 1))) (tsj.drop (idx + 1)) ⋆
       CaFullArrayAt st3 tmp (tsj.take idx) ⋆ CaFullSlot prod ⋆ CaCtxFullAt L ctx st3 ar3 cs3 ⋆
       CaFullSlot (tmp + BitVec.ofNat 64 (144 * idx)) ⋆ R)) m3)
  obtain ⟨ar4, har4, h4a, hm4⟩ := caCtxFullAt_retire_array har3
    (by framecalc using h4 : (CaCtxFullAt L ctx st3 ar3 cs3 ⋆
      CaFullArrayAt st3 tmp (tsj.take idx) ⋆
      (CaFullSlot (tmp + BitVec.ofNat 64 (144 * idx)) ⋆
       CaFullArrayAt st3 (tmp + BitVec.ofNat 64 (144 * (idx + 1))) (tsj.drop (idx + 1)) ⋆
       CaFullSlot prod ⋆ Pack st3 ⋆ R)) m3)
  obtain ⟨ar5, har5, h5a, hm5⟩ := caCtxFullAt_retire_fullSlot har4
    (by framecalc using hm4 : (CaCtxFullAt L ctx st3 ar4 cs3 ⋆
      CaFullSlot (tmp + BitVec.ofNat 64 (144 * idx)) ⋆
      (CaFullArrayAt st3 (tmp + BitVec.ofNat 64 (144 * (idx + 1))) (tsj.drop (idx + 1)) ⋆
       CaFullSlot prod ⋆ Pack st3 ⋆ R)) m3)
  obtain ⟨ar6, har6, h6a, hm6⟩ := caCtxFullAt_retire_array har5
    (by framecalc using hm5 : (CaCtxFullAt L ctx st3 ar5 cs3 ⋆
      CaFullArrayAt st3 (tmp + BitVec.ofNat 64 (144 * (idx + 1))) (tsj.drop (idx + 1)) ⋆
      (CaFullSlot prod ⋆ Pack st3 ⋆ R)) m3)
  obtain ⟨ar7, har7, h7a, hm7⟩ := caCtxFullAt_retire_fullSlot har6
    (by framecalc using hm6 : (CaCtxFullAt L ctx st3 ar6 cs3 ⋆ CaFullSlot prod ⋆ (Pack st3 ⋆ R)) m3)
  exact ⟨ar7, har7,
    ArenaState.Extends.trans h4a (ArenaState.Extends.trans h5a (ArenaState.Extends.trans h6a h7a)),
    by framecalc using hm7⟩

/-- Helper for the tail of `ca_poly_mul`: `ca_poly_fit_length`, copy `tmp -> res`, normalise. -/
private theorem caPolyMul_copy_norm (Γ : Env)
    (hSet : Γ.Has "ca_set" caSetFullSpec)
    (hFit : Γ.Has "ca_poly_fit_length" caPolyFitLengthFullSpec)
    (hNorm : Γ.Has "ca_poly_normalise" caPolyNormaliseFullSpec)
    {L : CaCtxLayout} {ctx resPtr aPtr bPtr tmp prod : BitVec 64}
    {st st0 : PoolState} {ar ar0 : ArenaState} {cs cs0 : CaCtxState}
    {csRes csA csB ts : List CaElemRef} {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost}
    {m : Mem 64}
    (hlaPos : 0 < csA.length) (hlbPos : 0 < csB.length)
    (hlaLt : csA.length < 2 ^ 24) (hlbLt : csB.length < 2 ^ 24)
    (htsLen : ts.length = csA.length + csB.length - 1)
    (hStep0 : CaStep st0 st ar0 ar cs0 cs)
    (hwfR : ∀ c ∈ csRes, CaElemWf cs0 c)
    (hwfTs : ∀ c ∈ ts, CaElemWf cs c ∧ caFieldScale cs (caElemFieldIdx c) = 1)
    (hDenTs : (∀ c ∈ csA, ∃ v, caDen cs0.toRef c = some v) →
      (∀ d ∈ csB, ∃ v, caDen cs0.toRef d = some v) →
      ∀ idx (hidx : idx < csA.length + csB.length - 1),
        caDen cs.toRef (ts[idx]'(by omega)) =
          some (cSum (cMulConvTerm (csA.map fun c => (caDen cs0.toRef c).getD (0, 0))
            (csB.map fun d => (caDen cs0.toRef d).getD (0, 0)) idx) csA.length))
    (hm : (CaCtxFullAt L ctx st ar cs ⋆ CaFullArrayAt st tmp ts ⋆ CaFullSlot prod ⋆
      CaPolyFullAt st resPtr csRes ⋆ caPolyMulRest resPtr aPtr bPtr csA csB st ⋆ R) m)
    (hQ : ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState)
      (csOut : List CaElemRef) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → CaStep st0 st' ar0 ar' cs0 cs' →
      (rc = 1#64 → (∀ c ∈ csOut, CaElemWf cs' c ∧ caFieldScale cs' (caElemFieldIdx c) = 1) →
        ((∀ c ∈ csA, ∃ v, caDen cs0.toRef c = some v) →
         (∀ d ∈ csB, ∃ v, caDen cs0.toRef d = some v) →
          (∀ c ∈ csOut, ∃ v, caDen cs'.toRef c = some v) ∧
          ∀ z, evalCaPolyD cs'.toRef csOut z =
            CComplex.cMul (evalCaPolyD cs0.toRef csA z) (evalCaPolyD cs0.toRef csB z)) →
        (CaCtxFullAt L ctx st' ar' cs' ⋆ CaPolyFullAt st' resPtr csOut ⋆
         caPolyMulRest resPtr aPtr bPtr csA csB st' ⋆ R) m' → Q (1#64, ()) m') ∧
      (rc = 0#64 → (CaCtxFullAt L ctx st' ar' cs' ⋆ CaPolySlot resPtr ⋆
         caPolyMulRest resPtr aPtr bPtr csA csB st' ⋆ R) m' → Q (0#64, ()) m')) :
    let outLen := csA.length + csB.length - 1
    wp Γ Q X (.call (as := [i64, i64, i64]) (bs := [i64]) "ca_poly_fit_length"
        (Arg.var ctx, Arg.var resPtr, Arg.var (BitVec.ofNat 64 outLen), ()) fun rF =>
      .let_ { code := .cmp .eq i64 .bool rfl, args := (Arg.var rF.1, Arg.imm 0, ()) } fun cF =>
      .jnz (Arg.var cF.1) (.ret (Arg.imm 0, ()))
        (.group (sig := [[i64]]) (fun Jc => Blocks.cons (fun pk =>
          .let_ { code := .cmp .ult i64 .bool rfl
                  args := (Arg.var pk.1, Arg.var (BitVec.ofNat 64 outLen), ()) } fun ck =>
          .jnz (Arg.var ck.1)
            (.load i64 (Arg.var resPtr) fun cR =>
             .let_ { code := .mul i64, args := (Arg.var pk.1, Arg.imm 144, ()) } fun o1 =>
             .let_ { code := .add i64, args := (Arg.var cR, Arg.var o1.1, ()) } fun dst =>
             .let_ { code := .mul i64, args := (Arg.var pk.1, Arg.imm 144, ()) } fun o2 =>
             .let_ { code := .add i64, args := (Arg.var tmp, Arg.var o2.1, ()) } fun src =>
             .call (as := [i64, i64, i64]) (bs := [i64]) "ca_set"
               (Arg.var ctx, Arg.var dst.1, Arg.var src.1, ()) fun rS =>
             .let_ { code := .cmp .eq i64 .bool rfl
                     args := (Arg.var rS.1, Arg.imm 0, ()) } fun cS =>
             .jnz (Arg.var cS.1) (.ret (Arg.imm 0, ()))
               (.let_ { code := .add i64, args := (Arg.var pk.1, Arg.imm 1, ()) } fun pk1 =>
                .jump Jc.1 (Arg.var pk1.1, ())))
            (.let_ { code := .add i64, args := (Arg.var resPtr, Arg.imm 8, ()) } fun p8 =>
             .store (t := i64) (Arg.var (BitVec.ofNat 64 outLen)) (Arg.var p8.1)
               (.call (as := [i64, i64]) (bs := []) "ca_poly_normalise"
                  (Arg.var ctx, Arg.var resPtr, ()) fun _ =>
                .ret (Arg.imm 1, ())))) Blocks.nil) fun Jc => .jump Jc.1 (Arg.imm 0, ()))) m := by
  intro outLen
  have houtNat : (BitVec.ofNat 64 outLen).toNat = outLen := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  refine wp_call_spec hFit ?_; dsimp only [vals, Arg.val]
  refine ⟨L, st, ar, cs, csRes,
    CaFullArrayAt st tmp ts ⋆ CaFullSlot prod ⋆ caPolyMulRest resPtr aPtr bPtr csA csB st ⋆ R,
    hStep0.1, hStep0.2.2.1, fun c hc => caElemWf_mono_ctx hStep0.2.2.2.2.1 (hwfR c hc),
    by framecalc using hm, fun rc arF mF hrc harF hExtF => ?_⟩
  dsimp only; refine ⟨fun h1 ⟨cR, allocR, hleR, houtLeR, hltR, hmF⟩ => ?_, fun h0 hmF => ?_⟩
  · subst h1; fbranch hbad _hok; · exact absurd hbad (by decide)
    rw [houtNat] at houtLeR
    have hRawR : (CaPolyRaw st resPtr cR csRes.length allocR csRes ⋆
        (CaCtxFullAt L ctx st arF cs ⋆ CaFullArrayAt st tmp ts ⋆ CaFullSlot prod ⋆
         caPolyMulRest resPtr aPtr bPtr csA csB st ⋆ R)) mF := by
      unfold CaPolyRaw; framecalc using hmF
    have hSlR := caPolyRaw_to_slots hleR hRawR
    let InvC : Nat × ArenaState → Prop := fun ⟨k, ark⟩ => k ≤ outLen ∧ ark.Wf ∧ arF.Extends ark
    let MemC : Nat × ArenaState → Mem 64 → Prop := fun ⟨k, ark⟩ =>
      CaCtxFullAt L ctx st ark cs ⋆ CaPolyRaw st resPtr cR csRes.length allocR (ts.take k) ⋆
      CaFullArrayAt st tmp ts ⋆ CaFullSlot prod ⋆ caPolyMulRest resPtr aPtr bPtr csA csB st ⋆ R
    refine wp_while_record (α := Nat × ArenaState)
      (proj := fun s => (BitVec.ofNat 64 s.1, ())) (μ := fun s => outLen - s.1) InvC MemC emp
      (fun Jc hJc => by
        wp_unfold; refine hJc (0, arF) mF ⟨Nat.zero_le _, harF, ArenaState.Extends.refl arF⟩ ?_
        dsimp only [MemC]
        obtain ⟨mP, mO, hu, hd, hP, hO⟩ := sep_iff.mp
          (by framecalc using hSlR :
            ((cell64 resPtr cR ⋆ cell64 (resPtr + 8#64) (BitVec.ofNat 64 csRes.length) ⋆
              cell64 (resPtr + 16#64) (BitVec.ofNat 64 allocR) ⋆ CaFullSlotsAt cR allocR) ⋆
             (CaCtxFullAt L ctx st arF cs ⋆ CaFullArrayAt st tmp ts ⋆ CaFullSlot prod ⋆
              caPolyMulRest resPtr aPtr bPtr csA csB st ⋆ R)) mF)
        have hPR : CaPolyRaw st resPtr cR csRes.length allocR [] mP := by
          unfold CaPolyRaw; simp only [List.length_nil, CaFullArrayAt, Nat.mul_zero, Nat.sub_zero,
            BitVec.add_zero]; framecalc using hP
        have hTot := sep_iff.mpr ⟨mP, mO, hu, hd, hPR, hO⟩
        rw [List.take_zero]; framecalc using hTot)
      (fun Jc ⟨k, ark⟩ mlc ⟨hkLe, hark, hExtFk⟩ hmlc ihc => ?_)
    have hkNat : (BitVec.ofNat 64 k).toNat = k := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    simp only [Blocks.get]; wp_unfold; fbranch hkLt hkGe
    · have hkLtN : k < outLen := by rw [hkNat, houtNat] at hkLt; exact hkLt
      have hldCR : loadVal mlc i64 resPtr = some cR :=
        caPolyRaw_load_coeffs st resPtr cR csRes.length allocR (ts.take k)
          (by dsimp only [MemC] at hmlc; framecalc using hmlc)
      refine ⟨cR, hldCR, ?_⟩
      rw [show BitVec.ofNat 64 k * 144 = BitVec.ofNat 64 (144 * k) from bv64_mul_144_eq k]
      have hPeel : (CaCtxFullAt L ctx st ark cs ⋆ CaFullSlot (cR + BitVec.ofNat 64 (144 * k)) ⋆
          (cell64 resPtr cR ⋆ cell64 (resPtr + 8#64) (BitVec.ofNat 64 csRes.length) ⋆
           cell64 (resPtr + 16#64) (BitVec.ofNat 64 allocR) ⋆ CaFullArrayAt st cR (ts.take k) ⋆
           CaFullSlotsAt (cR + BitVec.ofNat 64 (144 * (k + 1))) (allocR - (k + 1)) ⋆
           CaFullArrayAt st tmp ts ⋆ CaFullSlot prod ⋆
           caPolyMulRest resPtr aPtr bPtr csA csB st ⋆ R)) mlc := by
        dsimp only [MemC] at hmlc
        obtain ⟨mR0, mO0, hu0, hd0, hR0, hO0⟩ := sep_iff.mp
          (by framecalc using hmlc : (CaPolyRaw st resPtr cR csRes.length allocR (ts.take k) ⋆
            (CaCtxFullAt L ctx st ark cs ⋆ CaFullArrayAt st tmp ts ⋆ CaFullSlot prod ⋆
             caPolyMulRest resPtr aPtr bPtr csA csB st ⋆ R)) mlc)
        unfold CaPolyRaw at hR0
        rw [List.length_take_of_le (by omega : k ≤ ts.length),
          show allocR - k = 1 + (allocR - (k + 1)) by omega, caFullSlotsAt_add_eq,
          show 144 * 1 = 144 by decide, bv64_mul_144_succ] at hR0
        simp only [CaFullSlotsAt] at hR0
        have hTot := sep_iff.mpr ⟨mR0, mO0, hu0, hd0, hR0, hO0⟩; framecalc using hTot
      have hUp : (CaCtxFullAt L ctx st ark cs ⋆
          CaUnaryPre L st cs (cR + BitVec.ofNat 64 (144 * k))
            (tmp + BitVec.ofNat 64 (144 * k)) (ts[k]'(by omega))
            (cell64 resPtr cR ⋆ cell64 (resPtr + 8#64) (BitVec.ofNat 64 csRes.length) ⋆
             cell64 (resPtr + 16#64) (BitVec.ofNat 64 allocR) ⋆ CaFullArrayAt st cR (ts.take k) ⋆
             CaFullSlotsAt (cR + BitVec.ofNat 64 (144 * (k + 1))) (allocR - (k + 1)) ⋆
             CaFullArrayAt st tmp ts ⋆ CaFullSlot prod ⋆
             caPolyMulRest resPtr aPtr bPtr csA csB st ⋆ R)) mlc := by
        obtain ⟨mCtx, mB, hu, hd, hCtx, hB⟩ := sep_iff.mp
          (by framecalc using hPeel : (CaCtxFullAt L ctx st ark cs ⋆
            (CaFullSlot (cR + BitVec.ofNat 64 (144 * k)) ⋆
             (cell64 resPtr cR ⋆ cell64 (resPtr + 8#64) (BitVec.ofNat 64 csRes.length) ⋆
              cell64 (resPtr + 16#64) (BitVec.ofNat 64 allocR) ⋆ CaFullArrayAt st cR (ts.take k) ⋆
              CaFullSlotsAt (cR + BitVec.ofNat 64 (144 * (k + 1))) (allocR - (k + 1)) ⋆
              CaFullArrayAt st tmp ts ⋆ CaFullSlot prod ⋆
              caPolyMulRest resPtr aPtr bPtr csA csB st ⋆ R))) mlc)
        exact sep_iff.mpr ⟨mCtx, mB, hu, hd, hCtx,
          caFullSlot_caReads_to_unaryPre (L := L) (st := st) (cs := cs) hB
            (fun mR hR => caFullArrayAt_getElem_reads (by omega : k < ts.length)
              (by framecalc using hR : (CaFullArrayAt st tmp ts ⋆
                (cell64 resPtr cR ⋆ cell64 (resPtr + 8#64) (BitVec.ofNat 64 csRes.length) ⋆
                 cell64 (resPtr + 16#64) (BitVec.ofNat 64 allocR) ⋆
                 CaFullArrayAt st cR (ts.take k) ⋆
                 CaFullSlotsAt (cR + BitVec.ofNat 64 (144 * (k + 1))) (allocR - (k + 1)) ⋆
                 CaFullSlot prod ⋆ caPolyMulRest resPtr aPtr bPtr csA csB st ⋆ R)) mR))⟩
      refine wp_call_spec hSet ?_; dsimp only [vals, Arg.val]
      refine ⟨L, st, ark, cs, ts[k]'(by omega), _, hStep0.1, hark,
        (hwfTs _ (List.getElem_mem (by omega))).1, hUp, fun rc2 ark2 m3 hrc2 hark2 hExtk2 => ?_⟩
      dsimp only; refine ⟨fun h1' hm3 => ?_, fun h0' hm3 => ?_⟩
      · subst h1'; fbranch hbad' _hok'; · exact absurd hbad' (by decide)
        wp_unfold; rw [bv64_ofNat_add_one (by omega)]
        have hArr' : (MemC (k + 1, ark2) ⋆ emp) m3 := by
          obtain ⟨mP, mO, hu, hd, hP, hO⟩ := sep_iff.mp
            (by framecalc using hm3 :
              ((cell64 resPtr cR ⋆ cell64 (resPtr + 8#64) (BitVec.ofNat 64 csRes.length) ⋆
                cell64 (resPtr + 16#64) (BitVec.ofNat 64 allocR) ⋆ CaFullArrayAt st cR (ts.take k) ⋆
                CaFullAt st (cR + BitVec.ofNat 64 (144 * k)) (ts[k]'(by omega)) ⋆
                CaFullSlotsAt (cR + BitVec.ofNat 64 (144 * (k + 1))) (allocR - (k + 1))) ⋆
               (CaCtxFullAt L ctx st ark2 cs ⋆ CaFullArrayAt st tmp ts ⋆ CaFullSlot prod ⋆
                caPolyMulRest resPtr aPtr bPtr csA csB st ⋆ R)) m3)
          have hPR : CaPolyRaw st resPtr cR csRes.length allocR (ts.take (k + 1)) mP := by
            unfold CaPolyRaw
            rw [List.length_take_of_le (by omega : k + 1 ≤ ts.length),
              List.take_succ_eq_append_getElem (by omega : k < ts.length),
              caFullArrayAt_append_eq, List.length_take_of_le (by omega : k ≤ ts.length)]
            simp only [CaFullArrayAt]; framecalc using hP
          have hTot := sep_iff.mpr ⟨mP, mO, hu, hd, hPR, hO⟩
          dsimp only [MemC]; framecalc using hTot
        exact ihc (k + 1, ark2) m3 (by omega)
          ⟨by omega, hark2, ArenaState.Extends.trans hExtFk hExtk2⟩ hArr'
      · subst h0'; fbranch _hok' hbad'
        · wp_unfold
          have hS := sep_mono (P' := CaFullSlotsAt cR (ts.take k).length)
            (fun _ h => caFullArrayAt_to_caFullSlotsAt h)
            (by framecalc using hm3 : (CaFullArrayAt st cR (ts.take k) ⋆
              (CaCtxFullAt L ctx st ark2 cs ⋆ CaFullSlot (cR + BitVec.ofNat 64 (144 * k)) ⋆
               cell64 resPtr cR ⋆ cell64 (resPtr + 8#64) (BitVec.ofNat 64 csRes.length) ⋆
               cell64 (resPtr + 16#64) (BitVec.ofNat 64 allocR) ⋆
               CaFullSlotsAt (cR + BitVec.ofNat 64 (144 * (k + 1))) (allocR - (k + 1)) ⋆
               CaFullArrayAt st tmp ts ⋆ CaFullSlot prod ⋆
               caPolyMulRest resPtr aPtr bPtr csA csB st ⋆ R)) m3)
          rw [List.length_take_of_le (by omega : k ≤ ts.length)] at hS
          obtain ⟨mP, mO, hu, hd, hP, hO⟩ := sep_iff.mp
            (by framecalc using hS :
              ((cell64 resPtr cR ⋆ cell64 (resPtr + 8#64) (BitVec.ofNat 64 csRes.length) ⋆
                cell64 (resPtr + 16#64) (BitVec.ofNat 64 allocR) ⋆ CaFullSlotsAt cR k ⋆
                CaFullSlot (cR + BitVec.ofNat 64 (144 * k)) ⋆
                CaFullSlotsAt (cR + BitVec.ofNat 64 (144 * (k + 1))) (allocR - (k + 1))) ⋆
               (CaCtxFullAt L ctx st ark2 cs ⋆ CaFullArrayAt st tmp ts ⋆ CaFullSlot prod ⋆
                caPolyMulRest resPtr aPtr bPtr csA csB st ⋆ R)) m3)
          have hSlot : CaPolySlot resPtr mP := by
            refine ⟨cR, csRes.length, allocR, hleR, hltR, ?_⟩
            rw [show allocR = k + (1 + (allocR - (k + 1))) by omega,
              caFullSlotsAt_add_eq, caFullSlotsAt_add_eq, show 144 * 1 = 144 by decide,
              bv64_mul_144_succ]
            simp only [CaFullSlotsAt]; framecalc using hP
          have hTot := sep_iff.mpr ⟨mP, mO, hu, hd, hSlot, hO⟩
          obtain ⟨ar3, har3, h3a, hm3a⟩ := caCtxFullAt_retire_array hark2
            (by framecalc using hTot : (CaCtxFullAt L ctx st ark2 cs ⋆ CaFullArrayAt st tmp ts ⋆
              (CaPolySlot resPtr ⋆ CaFullSlot prod ⋆
               caPolyMulRest resPtr aPtr bPtr csA csB st ⋆ R)) m3)
          obtain ⟨ar4, har4, h4a, hm4a⟩ := caCtxFullAt_retire_fullSlot har3
            (by framecalc using hm3a : (CaCtxFullAt L ctx st ar3 cs ⋆ CaFullSlot prod ⋆
              (CaPolySlot resPtr ⋆ caPolyMulRest resPtr aPtr bPtr csA csB st ⋆ R)) m3)
          exact (hQ 0#64 st ar4 cs [] m3 (Or.inl rfl)
            (CaStep.trans hStep0 (CaStep.of_arena hStep0.1 har4
              (ArenaState.Extends.trans hExtF (ArenaState.Extends.trans hExtFk
                (ArenaState.Extends.trans hExtk2 (ArenaState.Extends.trans h3a h4a))))))).2 rfl
            (by framecalc using hm4a)
        · exact absurd rfl hbad'
    · have hkEq : k = outLen := by rw [hkNat, houtNat] at hkGe; omega
      subst hkEq; dsimp only [MemC] at hmlc
      rw [show ts.take outLen = ts by
        dsimp only [outLen]; rw [← htsLen, List.take_length]] at hmlc
      obtain ⟨mR0, mO0, hu0, hd0, hR0, hO0⟩ := sep_iff.mp
        (by framecalc using hmlc : (CaPolyRaw st resPtr cR csRes.length allocR ts ⋆
          (CaCtxFullAt L ctx st ark cs ⋆ CaFullArrayAt st tmp ts ⋆ CaFullSlot prod ⋆
           caPolyMulRest resPtr aPtr bPtr csA csB st ⋆ R)) mlc)
      unfold CaPolyRaw at hR0
      have hFlat0 := sep_iff.mpr ⟨mR0, mO0, hu0, hd0, hR0, hO0⟩
      obtain ⟨hstL, hm'⟩ := store_cell64 (m := mlc) (BitVec.ofNat 64 outLen)
        (by framecalc using hFlat0 : (cell64 (resPtr + 8#64) (BitVec.ofNat 64 csRes.length) ⋆
          (CaCtxFullAt L ctx st ark cs ⋆ cell64 resPtr cR ⋆
           cell64 (resPtr + 16#64) (BitVec.ofNat 64 allocR) ⋆ CaFullArrayAt st cR ts ⋆
           CaFullSlotsAt (cR + BitVec.ofNat 64 (144 * ts.length)) (allocR - ts.length) ⋆
           CaFullArrayAt st tmp ts ⋆ CaFullSlot prod ⋆
           caPolyMulRest resPtr aPtr bPtr csA csB st ⋆ R)) mlc)
      rw [show (8 : BitVec 64) = 8#64 from rfl]; refine ⟨hstL, ?_⟩
      let m' := storeMem mlc i64 (resPtr + 8#64) (BitVec.ofNat 64 outLen)
      have hm'0 : (cell64 (resPtr + 8#64) (BitVec.ofNat 64 outLen) ⋆
          (CaCtxFullAt L ctx st ark cs ⋆ cell64 resPtr cR ⋆
           cell64 (resPtr + 16#64) (BitVec.ofNat 64 allocR) ⋆ CaFullArrayAt st cR ts ⋆
           CaFullSlotsAt (cR + BitVec.ofNat 64 (144 * ts.length)) (allocR - ts.length) ⋆
           CaFullArrayAt st tmp ts ⋆ CaFullSlot prod ⋆
           caPolyMulRest resPtr aPtr bPtr csA csB st ⋆ R)) m' := hm'
      have hPolyTs : (CaCtxFullAt L ctx st ark cs ⋆ CaPolyFullAt st resPtr ts ⋆
          (CaFullArrayAt st tmp ts ⋆ CaFullSlot prod ⋆
           caPolyMulRest resPtr aPtr bPtr csA csB st ⋆ R)) m' := by
        obtain ⟨mP, mO, hu, hd, hP, hO⟩ := sep_iff.mp
          (by framecalc using hm'0 :
            ((cell64 resPtr cR ⋆ cell64 (resPtr + 8#64) (BitVec.ofNat 64 outLen) ⋆
              cell64 (resPtr + 16#64) (BitVec.ofNat 64 allocR) ⋆ CaFullArrayAt st cR ts ⋆
              CaFullSlotsAt (cR + BitVec.ofNat 64 (144 * ts.length)) (allocR - ts.length)) ⋆
             (CaCtxFullAt L ctx st ark cs ⋆ CaFullArrayAt st tmp ts ⋆ CaFullSlot prod ⋆
              caPolyMulRest resPtr aPtr bPtr csA csB st ⋆ R)) m')
        have hPF : CaPolyFullAt st resPtr ts mP :=
          ⟨cR, allocR, by omega, hltR, by rw [htsLen] at hP ⊢; exact hP⟩
        have hTot := sep_iff.mpr ⟨mP, mO, hu, hd, hPF, hO⟩; framecalc using hTot
      refine wp_call_spec hNorm ?_; dsimp only [vals, Arg.val]
      refine ⟨L, st, ark, cs, ts, _, hStep0.1, hark, fun c hc => (hwfTs c hc).1,
        hPolyTs, fun csOut mN hPref hOutLe hwfOut hEvalOut hmN => ?_⟩
      dsimp only; wp_unfold
      obtain ⟨ar3, har3, h3a, hm3a⟩ := caCtxFullAt_retire_array hark
        (by framecalc using hmN : (CaCtxFullAt L ctx st ark cs ⋆ CaFullArrayAt st tmp ts ⋆
          (CaPolyFullAt st resPtr csOut ⋆ CaFullSlot prod ⋆
           caPolyMulRest resPtr aPtr bPtr csA csB st ⋆ R)) mN)
      obtain ⟨ar4, har4, h4a, hm4a⟩ := caCtxFullAt_retire_fullSlot har3
        (by framecalc using hm3a : (CaCtxFullAt L ctx st ar3 cs ⋆ CaFullSlot prod ⋆
          (CaPolyFullAt st resPtr csOut ⋆ caPolyMulRest resPtr aPtr bPtr csA csB st ⋆ R)) mN)
      refine (hQ 1#64 st ar4 cs csOut mN (Or.inr rfl)
        (CaStep.trans hStep0 (CaStep.of_arena hStep0.1 har4
          (ArenaState.Extends.trans hExtF (ArenaState.Extends.trans hExtFk
            (ArenaState.Extends.trans h3a h4a)))))).1 rfl
        (fun c hc => hwfTs c (by rw [hPref] at hc; exact List.mem_of_mem_take hc))
        (fun hDA hDB => ⟨fun c hc => ?_, fun z => ?_⟩) (by framecalc using hm4a)
      · have hmem : c ∈ ts := by rw [hPref] at hc; exact List.mem_of_mem_take hc
        rcases List.mem_iff_getElem.mp hmem with ⟨idx, hidx, rfl⟩
        exact ⟨_, hDenTs hDA hDB idx (by omega)⟩
      · rw [hEvalOut z, evalCaPolyD_eq_evalCPoly, evalCaPolyD_eq_evalCPoly,
          evalCaPolyD_eq_evalCPoly]
        refine cPolyMul_finish_eval (by simp; omega) (by simp; omega)
          (by simp [htsLen]) (fun idx hidx => ?_) z
        simp only [List.getElem_map]
        rw [hDenTs hDA hDB idx (by simp [htsLen] at hidx; exact hidx), Option.getD_some,
          List.length_map]
  · subst h0; fbranch _hok hbad
    · wp_unfold
      obtain ⟨ar3, har3, h3a, hm3⟩ :=
        caPolyMul_retire_tmp_prod (m := mF) harF (by framecalc using hmF)
      exact (hQ 0#64 st ar3 cs [] mF (Or.inl rfl)
        (CaStep.trans hStep0
          (CaStep.of_arena hStep0.1 har3 (ArenaState.Extends.trans hExtF h3a)))).2
        rfl (by framecalc using hm3)
    · exact absurd rfl hbad

private theorem caPolyMul_add_pre {L : CaCtxLayout} {ctx p prod : BitVec 64}
    {st : PoolState} {ar : ArenaState} {cs : CaCtxState} {e1 e2 : CaElemRef}
    {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (CaCtxFullAt L ctx st ar cs ⋆ CaFullAt st p e1 ⋆ CaFullAt st prod e2 ⋆ F) m) :
    (CaCtxFullAt L ctx st ar cs ⋆
      CaBinPre L st cs p p prod e1 e2 (CaFullAt st prod e2 ⋆ F)) m := by
  obtain ⟨mCtx, mB, hu, hd, hCtx, hB⟩ := sep_iff.mp
    (by framecalc using hm : (CaCtxFullAt L ctx st ar cs ⋆ (CaFullAt st p e1 ⋆ _)) m)
  exact sep_iff.mpr ⟨mCtx, mB, hu, hd, hCtx,
    caFullAt_caReads_to_binPre_self (L := L) (st := st) (cs := cs) (by framecalc using hB)
      (fun _ hR => caFullAt_to_caReads (R := F) (by framecalc using hR))⟩

private theorem caPolyMul_mono_mul {st st' : PoolState} {tmp : BitVec 64}
    {tsj : List CaElemRef} {Pack : PoolState → Mem 64 → Prop} {F : Mem 64 → Prop} {m : Mem 64}
    (hExt : st.Extends st') (hPackMono : ∀ s1 s2, s1.Extends s2 → ∀ m0, Pack s1 m0 → Pack s2 m0)
    (hm : (CaFullArrayAt st tmp tsj ⋆ Pack st ⋆ F) m) :
    (CaFullArrayAt st' tmp tsj ⋆ Pack st' ⋆ F) m := by
  have h1 := sep_mono (P' := CaFullArrayAt st' tmp tsj)
    (fun _ h => CaFullArrayAt.mono hExt h)
    (by framecalc using hm : (CaFullArrayAt st tmp tsj ⋆ _) m)
  have h2 := sep_mono (P' := Pack st') (fun _ h => hPackMono st st' hExt _ h)
    (by framecalc using h1 : (Pack st ⋆ _) m)
  framecalc using h2

private theorem caPolyMul_add_den_step {L : CaCtxLayout} {cs csj cs2 cs3 : CaCtxState}
    {csA csB tsj : List CaElemRef} {pe sumE : CaElemRef} {i j idx outLen : Nat}
    (hcsWf : cs.Wf L) (hcsjWf : csj.Wf L) (hcsJ : cs.Extends csj) (hcs2 : csj.Extends cs2)
    (hcs23 : csj.Extends cs3) (hiLtN : i < csA.length) (hjLtN : j < csB.length)
    (hidx : idx < outLen) (htsjLen : tsj.length = outLen) (hijLt : i + j < outLen)
    (hDA : ∀ c ∈ csA, ∃ v, caDen cs.toRef c = some v)
    (hDB : ∀ d ∈ csB, ∃ v, caDen cs.toRef d = some v)
    (hDenPe : ∀ va vb, caDen csj.toRef (csA[i]'hiLtN) = some va →
      caDen csj.toRef (csB[j]'hjLtN) = some vb → caDen cs2.toRef pe = some (CComplex.cMul va vb))
    (hDenSum : ∀ vt vp, caDen cs2.toRef (tsj[i + j]'(by omega)) = some vt →
      caDen cs2.toRef pe = some vp → caDen cs3.toRef sumE = some (CComplex.cAdd vt vp))
    (hDenTsj : ∀ k, k < outLen → caDen csj.toRef (tsj.getD k (.rat 0)) =
      some (cSum (cMulConvTerm (csA.map fun c => (caDen cs.toRef c).getD (0, 0))
        (csB.map fun c => (caDen cs.toRef c).getD (0, 0)) k)
        (if i ≤ k ∧ k < i + j then i + 1 else i))) :
    caDen cs3.toRef ((tsj.set (i + j) sumE).getD idx (.rat 0)) =
      some (cSum (cMulConvTerm (csA.map fun c => (caDen cs.toRef c).getD (0, 0))
        (csB.map fun c => (caDen cs.toRef c).getD (0, 0)) idx)
        (if i ≤ idx ∧ idx < i + (j + 1) then i + 1 else i)) := by
  let denA := csA.map fun c => (caDen cs.toRef c).getD (0, 0)
  let denB := csB.map fun c => (caDen cs.toRef c).getD (0, 0)
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [htsjLen]; exact hidx),
    Option.getD_some]
  by_cases hkeq : idx = i + j
  · subst hkeq; rw [List.getElem_set_self]
    obtain ⟨va, hva⟩ := hDA _ (List.getElem_mem hiLtN)
    obtain ⟨vb, hvb⟩ := hDB _ (List.getElem_mem hjLtN)
    have hpeVal := hDenPe _ _ (caDen_mono_ctx hcsWf hcsJ hva) (caDen_mono_ctx hcsWf hcsJ hvb)
    have hTijVal := hDenTsj (i + j) hijLt
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : i + j < tsj.length),
      Option.getD_some] at hTijVal
    have hno : ¬ (i ≤ i + j ∧ i + j < i + j) := by omega
    rw [ite_eq_right_iff.mpr (fun h => absurd h hno)] at hTijVal
    rw [hDenSum _ _ (caDen_mono_ctx hcsjWf hcs2 hTijVal) hpeVal]
    have hyes : i ≤ i + j ∧ i + j < i + (j + 1) := by omega
    rw [ite_eq_left_iff.mpr (fun h => absurd hyes h)]
    simp only [cSum, cMulConvTerm]
    have hc2 : i ≤ i + j ∧ (i + j) - i < denB.length := by simp [denB]; omega
    rw [ite_eq_left_iff.mpr (fun h => absurd hc2 h), Nat.add_sub_cancel_left]
    congr 1; congr 1
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem hiLtN, List.getElem?_eq_getElem hjLtN,
      Option.map_some, Option.getD_some, hva, hvb]
  · rw [List.getElem_set_ne (by omega)]
    have hiff : (i ≤ idx ∧ idx < i + (j + 1)) ↔ (i ≤ idx ∧ idx < i + j) := by omega
    simp only [hiff]
    have hOld := hDenTsj idx hidx
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : idx < tsj.length),
      Option.getD_some] at hOld
    exact caDen_mono_ctx hcsjWf hcs23 hOld

private theorem caPolyMul_skipB_eq {L : CaCtxLayout} {cs csj : CaCtxState}
    {csA csB : List CaElemRef} {i j idx : Nat}
    (hcsWf : cs.Wf L) (hcsJ : cs.Extends csj) (hjLtN : j < csB.length)
    (hDB : ∀ d ∈ csB, ∃ v, caDen cs.toRef d = some v)
    (hz : (caDen csj.toRef (csB[j]'hjLtN)).getD (0, 0) = (0, 0)) :
    let denA := csA.map fun c => (caDen cs.toRef c).getD (0, 0)
    let denB := csB.map fun c => (caDen cs.toRef c).getD (0, 0)
    cSum (cMulConvTerm denA denB idx) (if i ≤ idx ∧ idx < i + j then i + 1 else i) =
    cSum (cMulConvTerm denA denB idx) (if i ≤ idx ∧ idx < i + (j + 1) then i + 1 else i) := by
  intro denA denB
  by_cases hkeq : idx = i + j
  · subst hkeq
    have hno : ¬ (i ≤ i + j ∧ i + j < i + j) := by omega
    have hyes : i ≤ i + j ∧ i + j < i + (j + 1) := by omega
    rw [ite_eq_right_iff.mpr (fun h => absurd h hno),
      ite_eq_left_iff.mpr (fun h => absurd hyes h)]
    simp only [cSum, cMulConvTerm]
    have hc2 : i ≤ i + j ∧ (i + j) - i < denB.length := by simp [denB]; omega
    rw [ite_eq_left_iff.mpr (fun h => absurd hc2 h), Nat.add_sub_cancel_left]
    have hb0 : denB.getD j (0, 0) = (0, 0) := by
      obtain ⟨vb, hvb⟩ := hDB _ (List.getElem_mem hjLtN)
      rw [caDen_mono_ctx hcsWf hcsJ hvb, Option.getD_some] at hz
      simp only [denB, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_eq_getElem hjLtN, Option.map_some, Option.getD_some, hvb, hz]
    rw [hb0]; change _ = _ + (denA.getD i (0, 0)) * (0 : CComplex); grind
  · have hiff : (i ≤ idx ∧ idx < i + (j + 1)) ↔ (i ≤ idx ∧ idx < i + j) := by omega
    simp only [hiff]

theorem ca_poly_mul_wp (Γ : Env)
    (hAlloc : Γ.Has "ca_field_arena_alloc" caFieldArenaAllocSpec)
    (hZero : Γ.Has "ca_zero" caZeroFullSpec)
    (hSet : Γ.Has "ca_set" caSetFullSpec)
    (hMul : Γ.Has "ca_mul" caMulFullSpec)
    (hAdd : Γ.Has "ca_add" caAddFullSpec)
    (hFit : Γ.Has "ca_poly_fit_length" caPolyFitLengthFullSpec)
    (hNorm : Γ.Has "ca_poly_normalise" caPolyNormaliseFullSpec) :
    ∀ xs m Q X, caPolyMulFullSpec xs m Q X → Func.wp Γ ca_poly_mul.body xs m Q X := by
  rintro ⟨ctx, resPtr, aPtr, bPtr, ⟨⟩⟩ m Q X
    ⟨L, st, ar, cs, csRes, csA, csB, R, hst, har, hwfR, hwfA, hwfB, hscA, hscB, hm, hQ⟩
  have hcsWf : cs.Wf L := (caCtxFullAt_unpack
    (by framecalc using hm : (CaCtxFullAt L ctx st ar cs ⋆ _) m)).1
  obtain ⟨cA, cB, Pack, hlaLt, hlbLt, hmPack, hPackMono, hPackToFull, hPackReads⟩ :=
    caPolyMul_unpack_raw (by framecalc using hm : (_ ⋆ (CaCtxFullAt L ctx st ar cs ⋆ R)) m)
  obtain ⟨_, hldLa0, _, hldLb0, _, _⟩ := hPackReads st (CaCtxFullAt L ctx st ar cs ⋆ R) m hmPack
  have hlaNat : (BitVec.ofNat 64 csA.length).toNat = csA.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hlbNat : (BitVec.ofNat 64 csB.length).toNat = csB.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  let denA : List CComplex := csA.map fun c => (caDen cs.toRef c).getD (0, 0)
  let denB : List CComplex := csB.map fun d => (caDen cs.toRef d).getD (0, 0)
  dsimp only [Func.wp, ca_poly_mul, ca_poly_mul_body]
  wp_unfold; refine ⟨BitVec.ofNat 64 csA.length, hldLa0, BitVec.ofNat 64 csB.length, hldLb0, ?_⟩
  refine wp_join0 (fun m0 => m0 = m ∧ (csA = [] ∨ csB = []))
    (fun _ m0 ⟨hm0, hZ⟩ => by
      subst m0; simp only [Blocks.get]; wp_unfold
      have hmUnp := hPackToFull st (CaCtxFullAt L ctx st ar cs ⋆ R) m hmPack
      obtain ⟨cR, allocR, hleR, hltR, hmRawR⟩ := caPolyFullAt_to_raw
        (by framecalc using hmUnp : (CaPolyFullAt st resPtr csRes ⋆
          (CaCtxFullAt L ctx st ar cs ⋆ caPolyMulRest resPtr aPtr bPtr csA csB st ⋆ R)) m)
      have hSl := caPolyRaw_to_slots hleR hmRawR
      obtain ⟨hstL, hm'⟩ := store_cell64 (m := m) 0#64
        (by framecalc using hSl : (cell64 (resPtr + 8#64) (BitVec.ofNat 64 csRes.length) ⋆
          (cell64 resPtr cR ⋆ cell64 (resPtr + 16#64) (BitVec.ofNat 64 allocR) ⋆
           CaFullSlotsAt cR allocR ⋆ CaCtxFullAt L ctx st ar cs ⋆
           caPolyMulRest resPtr aPtr bPtr csA csB st ⋆ R)) m)
      rw [show (8 : BitVec 64) = 8#64 from rfl, show (0 : BitVec 64) = 0#64 from rfl]
      refine ⟨hstL, ?_⟩
      let m' := storeMem m i64 (resPtr + 8#64) 0#64
      have hm'0 : (cell64 (resPtr + 8#64) 0#64 ⋆
          (cell64 resPtr cR ⋆ cell64 (resPtr + 16#64) (BitVec.ofNat 64 allocR) ⋆
           CaFullSlotsAt cR allocR ⋆ CaCtxFullAt L ctx st ar cs ⋆
           caPolyMulRest resPtr aPtr bPtr csA csB st ⋆ R)) m' := hm'
      have hm'1 : (CaPolyRaw st resPtr cR ([] : List CaElemRef).length allocR [] ⋆
          (CaCtxFullAt L ctx st ar cs ⋆ caPolyMulRest resPtr aPtr bPtr csA csB st ⋆ R)) m' := by
        unfold CaPolyRaw; simp only [List.length_nil, CaFullArrayAt, Nat.mul_zero, Nat.sub_zero,
          BitVec.add_zero]; framecalc using hm'0
      have hP0 := caPolyRaw_to_full rfl (Nat.zero_le _) hltR hm'1
      refine (hQ 1#64 st ar cs [] m' (Or.inr rfl) (CaStep.refl cs hst har)).1 rfl
        (fun _ h => nomatch h) (fun _ _ => ⟨(fun _ h => nomatch h), fun z => ?_⟩)
        (by unfold caPolyMulRest at hP0; framecalc using hP0)
      rcases hZ with rfl | rfl
      · simp only [evalCaPolyD]; exact (CComplex.zero_cMul _).symm
      · simp only [evalCaPolyD]; exact (CComplex.cMul_zero _).symm)
    (fun Jz hJz => ?_)
  fbranch hla0 hlaNz
  · exact hJz m ⟨rfl, Or.inl (List.eq_nil_of_length_eq_zero
      (by have := congrArg BitVec.toNat hla0; rwa [hlaNat] at this))⟩
  · fbranch hlb0 hlbNz
    · exact hJz m ⟨rfl, Or.inr (List.eq_nil_of_length_eq_zero
        (by have := congrArg BitVec.toNat hlb0; rwa [hlbNat] at this))⟩
    · have hlaPos : 0 < csA.length := by
        cases h : csA.length with
        | zero => exact absurd (by rw [h]; rfl) hlaNz
        | succ _ => exact Nat.zero_lt_succ _
      have hlbPos : 0 < csB.length := by
        cases h : csB.length with
        | zero => exact absurd (by rw [h]; rfl) hlbNz
        | succ _ => exact Nat.zero_lt_succ _
      let outLen := csA.length + csB.length - 1
      have houtBv : BitVec.ofNat 64 csA.length + BitVec.ofNat 64 csB.length - 1 =
          BitVec.ofNat 64 outLen := by
        apply BitVec.eq_of_toNat_eq
        have hsum : (BitVec.ofNat 64 csA.length + BitVec.ofNat 64 csB.length).toNat =
            csA.length + csB.length := by
          rw [BitVec.toNat_add, hlaNat, hlbNat, Nat.mod_eq_of_lt (by omega)]
        rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hsum]; show 1 ≤ _; omega), hsum,
          show (1 : BitVec 64).toNat = 1 from rfl, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have houtNat : (BitVec.ofNat 64 outLen).toNat = outLen := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have hmCtx0 : (CaCtxFullAt L ctx st ar cs ⋆ (Pack st ⋆ R)) m := by framecalc using hmPack
      refine
        ⟨L.polyPtr, caCtxFullAt_load_poly hmCtx0, L.arenaPtr, caCtxFullAt_load_arena hmCtx0, ?_⟩
      dsimp only; wp_unfold
      rw [houtBv,
        show BitVec.ofNat 64 outLen * 144 = BitVec.ofNat 64 (144 * outLen) from bv64_mul_144_eq _]
      have halTmp : ((if (BitVec.ofNat 64 (144 * outLen)).toNat = 0 then 8
          else (BitVec.ofNat 64 (144 * outLen)).toNat) + 7) / 8 * 8 = 144 * outLen := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; split <;> omega
      have hFailPack : ∀ (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState) (m' : Mem 64),
          CaStep st st' ar ar' cs cs' → (CaCtxFullAt L ctx st' ar' cs' ⋆ (Pack st' ⋆ R)) m' →
          Q (0#64, ()) m' :=
        fun st' ar' cs' m' hSt' hm' => by
          have h1 := hPackToFull st' (CaCtxFullAt L ctx st' ar' cs' ⋆ R) m' (by framecalc using hm')
          have hS := sep_mono (P' := CaPolySlot resPtr) (fun _ h => caPolyFullAt_to_caPolySlot h)
            (by framecalc using h1 : (CaPolyFullAt st' resPtr csRes ⋆
              (CaCtxFullAt L ctx st' ar' cs' ⋆ caPolyMulRest resPtr aPtr bPtr csA csB st' ⋆ R)) m')
          exact (hQ 0#64 st' ar' cs' [] m' (Or.inl rfl) hSt').2 rfl
            (by unfold caPolyMulRest at hS; framecalc using hS)
      refine wp_ca_arena_alloc (bytes := BitVec.ofNat 64 (144 * outLen)) (al := 144 * outLen)
        hAlloc har rfl rfl halTmp hmCtx0 (fun m1 hm1 => ?_)
        (fun tmp ar1 m1 htmpNe har1 hExt1 hm1 => ?_)
      · refine wp_ca_arena_alloc (bytes := 144#64) (al := 144) hAlloc har rfl rfl (by decide) hm1
          (fun m2 hm2 => by
            fbranch _h hne
            · wp_unfold; exact hFailPack st ar cs m2 (CaStep.refl cs hst har) hm2
            · exact absurd rfl hne)
          (fun prod ar2 m2 _ har2 hExt2 hm2 => by
            fbranch _h hne
            · wp_unfold
              obtain ⟨ar3, har3, h3, hm3⟩ := caCtxFullAt_retire_region har2 (by decide)
                (by framecalc using hm2 :
                  (CaCtxFullAt L ctx st ar2 cs ⋆ region prod 144 ⋆ (Pack st ⋆ R)) m2)
              exact hFailPack st ar3 cs m2
                (CaStep.of_arena hst har3 (ArenaState.Extends.trans hExt2 h3)) hm3
            · exact absurd rfl hne)
      · refine wp_ca_arena_alloc (bytes := 144#64) (al := 144) hAlloc har1 rfl rfl (by decide)
          (by framecalc using hm1 :
            (CaCtxFullAt L ctx st ar1 cs ⋆ (region tmp (144 * outLen) ⋆ Pack st ⋆ R)) m1)
          (fun m2 hm2 => by
            fbranch h0 _hne; · exact absurd h0 htmpNe
            fbranch _h hne
            · wp_unfold
              obtain ⟨ar3, har3, h3, hm3⟩ := caCtxFullAt_retire_region har1 (by omega)
                (by framecalc using hm2 : (CaCtxFullAt L ctx st ar1 cs ⋆
                  region tmp (144 * outLen) ⋆ (Pack st ⋆ R)) m2)
              exact hFailPack st ar3 cs m2
                (CaStep.of_arena hst har3 (ArenaState.Extends.trans hExt1 h3)) hm3
            · exact absurd rfl hne)
          (fun prod ar2 m2 hprodNe har2 hExt2 hm2 => ?_)
        fbranch h0 _hne; · exact absurd h0 htmpNe
        fbranch h0' _hne'; · exact absurd h0' hprodNe
        have hProdSlot : (CaCtxFullAt L ctx st ar2 cs ⋆ region tmp (144 * outLen) ⋆
            CaFullSlot prod ⋆ Pack st ⋆ R) m2 := by
          have hS := sep_mono (P' := CaFullSlot prod) (fun _ h => caHdrSlot_to_caFullSlot h)
            (by framecalc using hm2 : (region prod 144 ⋆ (CaCtxFullAt L ctx st ar2 cs ⋆
              region tmp (144 * outLen) ⋆ Pack st ⋆ R)) m2)
          framecalc using hS
        -- Loop 1: zero-init `tmp[0..outLen)`
        let InvZ : Nat × ArenaState → Prop := fun ⟨k, ark⟩ => k ≤ outLen ∧ ark.Wf ∧ ar2.Extends ark
        let MemZ : Nat × ArenaState → Mem 64 → Prop := fun ⟨k, ark⟩ =>
          CaCtxFullAt L ctx st ark cs ⋆ CaFullArrayAt st tmp (List.replicate k (.rat 0)) ⋆
          region (tmp + BitVec.ofNat 64 (144 * k)) (144 * (outLen - k)) ⋆
          CaFullSlot prod ⋆ Pack st ⋆ R
        refine wp_while_record (α := Nat × ArenaState)
          (proj := fun s => (BitVec.ofNat 64 s.1, ())) (μ := fun s => outLen - s.1) InvZ MemZ emp
          (fun Jz hJz => by
            wp_unfold; exact hJz (0, ar2) m2 ⟨Nat.zero_le _, har2, ArenaState.Extends.refl ar2⟩
              (by dsimp only [MemZ]; simp only [List.replicate_zero, CaFullArrayAt, Nat.mul_zero,
                    Nat.sub_zero, BitVec.add_zero]; framecalc using hProdSlot))
          (fun Jz ⟨k, ark⟩ mlz ⟨hkLe, hark, hExt2k⟩ hmlz ihz => ?_)
        have hkNat : (BitVec.ofNat 64 k).toNat = k := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        simp only [Blocks.get]; wp_unfold; fbranch hkLt hkGe
        · have hkLtN : k < outLen := by rw [hkNat, houtNat] at hkLt; exact hkLt
          have hSp : (CaCtxFullAt L ctx st ark cs ⋆ CaFullSlot (tmp + BitVec.ofNat 64 (144 * k)) ⋆
              (CaFullArrayAt st tmp (List.replicate k (.rat 0)) ⋆
               region (tmp + BitVec.ofNat 64 (144 * (k + 1))) (144 * (outLen - (k + 1))) ⋆
               CaFullSlot prod ⋆ Pack st ⋆ R)) mlz := by
            dsimp only [MemZ] at hmlz
            rw [show 144 * (outLen - k) = 144 + 144 * (outLen - (k + 1)) by omega,
              region_split (by omega), bv64_mul_144_succ] at hmlz
            have hS := sep_mono (P' := CaFullSlot (tmp + BitVec.ofNat 64 (144 * k)))
              (fun _ h => caHdrSlot_to_caFullSlot h)
              (by framecalc using hmlz : (region (tmp + BitVec.ofNat 64 (144 * k)) 144 ⋆
                (CaCtxFullAt L ctx st ark cs ⋆ CaFullArrayAt st tmp (List.replicate k (.rat 0)) ⋆
                 region (tmp + BitVec.ofNat 64 (144 * (k + 1))) (144 * (outLen - (k + 1))) ⋆
                 CaFullSlot prod ⋆ Pack st ⋆ R)) mlz)
            framecalc using hS
          refine wp_call_spec hZero ?_; dsimp only [vals, Arg.val]
          rw [show BitVec.ofNat 64 k * 144 = BitVec.ofNat 64 (144 * k) from bv64_mul_144_eq k]
          refine ⟨L, st, ark, cs, _, hst, hark, hSp, fun ark' m3 hark' hExtk' hm3 => ?_⟩
          dsimp only; wp_unfold; rw [bv64_ofNat_add_one (by omega)]
          have hArr' : (MemZ (k + 1, ark') ⋆ emp) m3 := by
            dsimp only [MemZ]
            rw [show List.replicate (k + 1) (CaElemRef.rat 0) =
                  List.replicate k (CaElemRef.rat 0) ++ [CaElemRef.rat 0] by
                  simp [List.replicate_succ'], caFullArrayAt_append_eq, List.length_replicate]
            simp only [CaFullArrayAt]; framecalc using hm3
          exact ihz (k + 1, ark') m3 (by omega)
            ⟨by omega, hark', ArenaState.Extends.trans hExt2k hExtk'⟩ hArr'
        · have hkEq : k = outLen := by rw [hkNat, houtNat] at hkGe; omega
          subst hkEq; dsimp only [MemZ] at hmlz
          simp only [Nat.sub_self, Nat.mul_zero, region_zero] at hmlz
          have hExt0z := ArenaState.Extends.trans hExt1 (ArenaState.Extends.trans hExt2 hExt2k)
          -- Loop 2 (outer `i = 0 .. csA.length`, inner `j = 0 .. csB.length`)
          let InvO : Nat × PoolState × ArenaState × CaCtxState × List CaElemRef → Prop :=
            fun ⟨i, sti, ari, csi, ts⟩ =>
              i ≤ csA.length ∧ ts.length = outLen ∧ CaStep st sti ar ari cs csi ∧
              (∀ c ∈ ts, CaElemWf csi c ∧ caFieldScale csi (caElemFieldIdx c) = 1) ∧
              ((∀ c ∈ csA, ∃ v, caDen cs.toRef c = some v) →
               (∀ d ∈ csB, ∃ v, caDen cs.toRef d = some v) →
               ∀ idx, idx < outLen →
                 caDen csi.toRef (ts.getD idx (.rat 0)) =
                   some (cSum (cMulConvTerm denA denB idx) i))
          let MemO : Nat × PoolState × ArenaState × CaCtxState × List CaElemRef → Mem 64 → Prop :=
            fun ⟨_, sti, ari, csi, ts⟩ =>
              CaCtxFullAt L ctx sti ari csi ⋆ CaFullArrayAt sti tmp ts ⋆
              CaFullSlot prod ⋆ Pack sti ⋆ R
          refine wp_while_record
            (α := Nat × PoolState × ArenaState × CaCtxState × List CaElemRef)
            (proj := fun s => (BitVec.ofNat 64 s.1, ())) (μ := fun s => csA.length - s.1)
            InvO MemO emp
            (fun Jo hJo => by
              wp_unfold
              refine hJo (0, st, ark, cs, List.replicate outLen (.rat 0)) mlz
                ⟨Nat.zero_le _, List.length_replicate, CaStep.of_arena hst hark hExt0z,
                 fun c hc => by
                   rcases List.mem_replicate.mp hc with ⟨_, rfl⟩
                   exact ⟨trivial, caFieldScale_zero hcsWf⟩,
                 fun _ _ idx hidx => by
                   rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; exact hidx),
                     Option.getD_some, List.getElem_replicate]
                   simp only [caDen, CReal.ofRat_zero, cSum]; rfl⟩
                (by dsimp only [MemO]; framecalc using hmlz))
            (fun Jo ⟨i, sti, ari, csi, ts⟩ mlo ⟨hiLe, htsLen, hStepI, hwfTs, hDenTs⟩ hmlo iho => ?_)
          have hiNat : (BitVec.ofNat 64 i).toNat = i := by
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
          simp only [Blocks.get]; wp_unfold; fbranch hiLt hiGe
          · have hiLtN : i < csA.length := by rw [hiNat, hlaNat] at hiLt; exact hiLt
            have hcsiWf : csi.Wf L := (caCtxFullAt_unpack
              (by dsimp only [MemO] at hmlo; framecalc using hmlo :
                (CaCtxFullAt L ctx sti ari csi ⋆ _) mlo)).1
            obtain ⟨hldCAi, _, _, _, hRdAi, _⟩ := hPackReads sti
              (CaCtxFullAt L ctx sti ari csi ⋆ CaFullArrayAt sti tmp ts ⋆ CaFullSlot prod ⋆ R) mlo
              (by dsimp only [MemO] at hmlo; framecalc using hmlo)
            have hwfAi := caElemWf_mono_ctx hStepI.2.2.2.2.1 (hwfA _ (List.getElem_mem hiLtN))
            obtain ⟨spA, fiA, qnA, hldSpA, hldFiA, hldQnA, hZeroA⟩ :=
              caReads_zero_check hcsiWf hwfAi (hRdAi i hiLtN)
            refine ⟨cA, hldCAi, ?_⟩
            rw [show BitVec.ofNat 64 i * 144 = BitVec.ofNat 64 (144 * i) from bv64_mul_144_eq i]
            refine wp_join0 (fun ml' => ∃ st' ar' cs' ts',
                InvO (i + 1, st', ar', cs', ts') ∧ (MemO (i + 1, st', ar', cs', ts') ⋆ emp) ml')
              (fun _ ml' ⟨st', ar', cs', ts', hInv', hMem'⟩ => by
                simp only [Blocks.get]; wp_unfold; rw [bv64_ofNat_add_one (by omega)]
                exact iho (i + 1, st', ar', cs', ts') ml' (by omega) hInv' hMem')
              (fun Jskip hJskip => ?_)
            refine wp_join0 (fun mlf => mlf = mlo) (fun _ mlf hmlf => ?_) (fun Jbody hJbody => ?_)
            · subst mlf; simp only [Blocks.get]
              let InvJ : Nat × PoolState × ArenaState × CaCtxState × List CaElemRef → Prop :=
                fun ⟨j, stj, arj, csj, tsj⟩ =>
                  j ≤ csB.length ∧ tsj.length = outLen ∧ CaStep st stj ar arj cs csj ∧
                  (∀ c ∈ tsj, CaElemWf csj c ∧ caFieldScale csj (caElemFieldIdx c) = 1) ∧
                  ((∀ c ∈ csA, ∃ v, caDen cs.toRef c = some v) →
                   (∀ d ∈ csB, ∃ v, caDen cs.toRef d = some v) →
                   ∀ idx, idx < outLen →
                     caDen csj.toRef (tsj.getD idx (.rat 0)) =
                       some (cSum (cMulConvTerm denA denB idx)
                         (if i ≤ idx ∧ idx < i + j then i + 1 else i)))
              refine wp_while_record
                (α := Nat × PoolState × ArenaState × CaCtxState × List CaElemRef)
                (proj := fun s => (BitVec.ofNat 64 s.1, ()))
                (μ := fun s => csB.length - s.1) InvJ MemO emp
                (fun Jj hJj => by
                  wp_unfold
                  refine hJj (0, sti, ari, csi, ts) mlo
                    ⟨Nat.zero_le _, htsLen, hStepI, hwfTs, fun hDA hDB idx hidx => ?_⟩ hmlo
                  have hno : ¬ (i ≤ idx ∧ idx < i + 0) := by omega
                  rw [ite_eq_right_iff.mpr (fun h => absurd h hno)]; exact hDenTs hDA hDB idx hidx)
                (fun Jj ⟨j, stj, arj, csj, tsj⟩ mlj ⟨hjLe, htsjLen, hStepJ, hwfTsj, hDenTsj⟩
                  hmlj ihj => ?_)
              have hjNat : (BitVec.ofNat 64 j).toNat = j := by
                rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
              simp only [Blocks.get]; wp_unfold; fbranch hjLt hjGe
              · have hjLtN : j < csB.length := by rw [hjNat, hlbNat] at hjLt; exact hjLt
                have hcsjWf : csj.Wf L := (caCtxFullAt_unpack
                  (by dsimp only [MemO] at hmlj; framecalc using hmlj :
                    (CaCtxFullAt L ctx stj arj csj ⋆ _) mlj)).1
                obtain ⟨_, _, hldCBj, _, _, hRdBj⟩ := hPackReads stj
                  (CaCtxFullAt L ctx stj arj csj ⋆ CaFullArrayAt stj tmp tsj ⋆ CaFullSlot prod ⋆ R)
                  mlj (by dsimp only [MemO] at hmlj; framecalc using hmlj)
                have hwfBj := caElemWf_mono_ctx hStepJ.2.2.2.2.1 (hwfB _ (List.getElem_mem hjLtN))
                have hscBj : caFieldScale csj (caElemFieldIdx (csB[j]'hjLtN)) = 1 := by
                  rw [caFieldScale_elem_mono hcsWf hStepJ.2.2.2.2.1
                    (hwfB _ (List.getElem_mem hjLtN))]
                  exact hscB _ (List.getElem_mem hjLtN)
                obtain ⟨spB, fiB, qnB, hldSpB, hldFiB, hldQnB, hZeroB⟩ :=
                  caReads_zero_check hcsjWf hwfBj (hRdBj j hjLtN)
                refine ⟨cB, hldCBj, ?_⟩
                rw [show BitVec.ofNat 64 j * 144 = BitVec.ofNat 64 (144 * j) from bv64_mul_144_eq j]
                refine wp_join0 (fun ml' => ∃ st' ar' cs' ts',
                    InvJ (j + 1, st', ar', cs', ts') ∧
                    (MemO (j + 1, st', ar', cs', ts') ⋆ emp) ml')
                  (fun _ ml' ⟨st', ar', cs', ts', hInv', hMem'⟩ => by
                    simp only [Blocks.get]; wp_unfold; rw [bv64_ofNat_add_one (by omega)]
                    exact ihj (j + 1, st', ar', cs', ts') ml' (by omega) hInv' hMem')
                  (fun JskipJ hJskipJ => ?_)
                refine wp_join0 (fun mlf => mlf = mlj) (fun _ mlf hmlf => ?_)
                  (fun JbodyJ hJbodyJ => ?_)
                · subst mlf; simp only [Blocks.get]
                  have hMulPre : (CaCtxFullAt L ctx stj arj csj ⋆
                      CaBinPre L stj csj prod (cA + BitVec.ofNat 64 (144 * i))
                        (cB + BitVec.ofNat 64 (144 * j)) (csA[i]'hiLtN) (csB[j]'hjLtN)
                        (CaFullArrayAt stj tmp tsj ⋆ Pack stj ⋆ R)) mlj := by
                    obtain ⟨mCtx, mB, hu, hd, hCtx, hB⟩ := sep_iff.mp
                      (by dsimp only [MemO] at hmlj; framecalc using hmlj :
                        (CaCtxFullAt L ctx stj arj csj ⋆
                         (CaFullSlot prod ⋆ (CaFullArrayAt stj tmp tsj ⋆ Pack stj ⋆ R))) mlj)
                    exact sep_iff.mpr ⟨mCtx, mB, hu, hd, hCtx,
                      caFullSlot_caReads_to_binPre_disj (L := L) (st := stj) (cs := csj) hB
                        (fun mR hR => (hPackReads stj (CaFullArrayAt stj tmp tsj ⋆ R) mR
                          (by framecalc using hR)).2.2.2.2.1 i hiLtN)
                        (fun mR hR => (hPackReads stj (CaFullArrayAt stj tmp tsj ⋆ R) mR
                          (by framecalc using hR)).2.2.2.2.2 j hjLtN)⟩
                  have hwfAj := caElemWf_mono_ctx hStepJ.2.2.2.2.1 (hwfA _ (List.getElem_mem hiLtN))
                  have hscAj : caFieldScale csj (caElemFieldIdx (csA[i]'hiLtN)) = 1 := by
                    rw [caFieldScale_elem_mono hcsWf hStepJ.2.2.2.2.1
                      (hwfA _ (List.getElem_mem hiLtN))]
                    exact hscA _ (List.getElem_mem hiLtN)
                  refine wp_call_spec hMul ?_; dsimp only [vals, Arg.val]
                  refine ⟨L, stj, arj, csj, csA[i]'hiLtN, csB[j]'hjLtN, _, hStepJ.1, hStepJ.2.2.1,
                    hwfAj, hwfBj, hMulPre, fun rc st2 ar2 cs2 pe m2 hrc hStep2 => ?_⟩
                  dsimp only; refine ⟨fun h1 hwfPe hscPe hDenPe _ hm2 => ?_, fun h0 hm2 => ?_⟩
                  · subst h1; fbranch hbad _hok; · exact absurd hbad (by decide)
                    have hscPe' := hscPe hscAj hscBj
                    have hijLt : i + j < outLen := by omega
                    have hijBv : BitVec.ofNat 64 i + BitVec.ofNat 64 j = BitVec.ofNat 64 (i + j) :=
                      by
                      apply BitVec.eq_of_toNat_eq
                      rw [BitVec.toNat_add, hiNat, hjNat, BitVec.toNat_ofNat]
                    wp_unfold
                    rw [hijBv, show BitVec.ofNat 64 (i + j) * 144 =
                        BitVec.ofNat 64 (144 * (i + j)) from bv64_mul_144_eq _]
                    have hm2Mono := caPolyMul_mono_mul (Pack := Pack) (m := m2) hStep2.2.1 hPackMono
                      (by framecalc using hm2)
                    rw [caFullArrayAt_split_elem (by omega : i + j < tsj.length)] at hm2Mono
                    have hAddPre := caPolyMul_add_pre (m := m2)
                      (F := CaFullArrayAt st2 tmp (tsj.take (i + j)) ⋆
                        CaFullArrayAt st2 (tmp + BitVec.ofNat 64 (144 * (i + j + 1)))
                          (tsj.drop (i + j + 1)) ⋆ Pack st2 ⋆ R)
                      (by framecalc using hm2Mono)
                    have hwfTij := hwfTsj _ (List.getElem_mem (by omega : i + j < tsj.length))
                    have hwfTij2 := caElemWf_mono_ctx hStep2.2.2.2.2.1 hwfTij.1
                    have hscTij2 : caFieldScale cs2 (caElemFieldIdx (tsj[i + j]'(by omega))) = 1 :=
                      by
                      rw [caFieldScale_elem_mono hcsjWf hStep2.2.2.2.2.1 hwfTij.1]; exact hwfTij.2
                    refine wp_call_spec hAdd ?_; dsimp only [vals, Arg.val]
                    refine ⟨L, st2, ar2, cs2, tsj[i + j]'(by omega), pe, _, hStep2.1, hStep2.2.2.1,
                      hwfTij2, hwfPe, hAddPre, fun rc3 st3 ar3 cs3 sumE m3 hrc3 hStep3 => ?_⟩
                    dsimp only
                    refine ⟨fun h1' hwfSum hscSum hDenSum _ hm3 => ?_, fun h0' hm3 => ?_⟩
                    · subst h1'; fbranch hbad' _hok'; · exact absurd hbad' (by decide)
                      wp_unfold
                      have hStep23 := CaStep.trans hStep2 hStep3
                      have hMem3 := caPolyMul_add_succ_pack (m3 := m3) hStep3.2.1
                        (by omega : i + j < tsj.length) hPackMono (by framecalc using hm3)
                      refine hJskipJ m3 ⟨st3, ar3, cs3, tsj.set (i + j) sumE,
                        ⟨by omega, by simp [htsjLen], CaStep.trans hStepJ hStep23, fun c hc => ?_,
                         fun hDA hDB idx hidx => ?_⟩, by dsimp only [MemO]; framecalc using hMem3⟩
                      · rcases List.mem_iff_getElem.mp hc with ⟨k, hk, rfl⟩
                        by_cases hkeq : k = i + j
                        · subst hkeq; rw [List.getElem_set_self]
                          exact ⟨hwfSum, hscSum hscTij2 hscPe'⟩
                        · rw [List.getElem_set_ne (by omega)]
                          have h0 := hwfTsj _ (List.getElem_mem (by simp at hk; omega))
                          exact ⟨caElemWf_mono_ctx hStep23.2.2.2.2.1 h0.1, by
                            rw [caFieldScale_elem_mono hcsjWf hStep23.2.2.2.2.1 h0.1]; exact h0.2⟩
                      · exact caPolyMul_add_den_step hcsWf hcsjWf hStepJ.2.2.2.2.1 hStep2.2.2.2.2.1
                          hStep23.2.2.2.2.1 hiLtN hjLtN hidx htsjLen hijLt hDA hDB
                          (hDenPe (caFieldCompatible_of_scale_one hscAj hscBj)).1
                          (fun vt vp h1 h2 =>
                            hDenSum (caFieldCompatible_of_scale_one hscTij2 hscPe') vt vp h1 h2
                              trivial)
                          (hDenTsj hDA hDB)
                    · subst h0'; fbranch _hok' hbad'
                      · wp_unfold
                        obtain ⟨ar7, har7, h7a, hm7⟩ := caPolyMul_add_fail_retire (m3 := m3)
                          hStep3.2.2.1 hStep3.2.1 hPackMono (by framecalc using hm3)
                        exact hFailPack st3 ar7 cs3 m3
                          (CaStep.trans (CaStep.trans hStepJ (CaStep.trans hStep2 hStep3))
                            (CaStep.of_arena hStep3.1 har7 h7a)) (by framecalc using hm7)
                      · exact absurd rfl hbad'
                  · subst h0; fbranch _hok hbad
                    · wp_unfold
                      have h2 := caPolyMul_mono_mul (Pack := Pack) (m := m2) hStep2.2.1 hPackMono
                        (by framecalc using hm2)
                      have hFull := hPackToFull st2 (CaCtxFullAt L ctx st2 ar2 cs2 ⋆
                        CaFullArrayAt st2 tmp tsj ⋆ CaFullSlot prod ⋆ R) m2 (by framecalc using h2)
                      obtain ⟨ar3, har3, h3a, hm3⟩ := caPolyMul_retire_tmp_prod (m := m2)
                        hStep2.2.2.1 (by framecalc using hFull)
                      exact (hQ 0#64 st2 ar3 cs2 [] m2 (Or.inl rfl)
                        (CaStep.trans (CaStep.trans hStepJ hStep2)
                          (CaStep.of_arena hStep2.1 har3 h3a))).2 rfl
                        (by unfold caPolyMulRest at hm3; framecalc using hm3)
                    · exact absurd rfl hbad
                · wp_unfold; refine ⟨spB, hldSpB, ?_⟩
                  fbranch hspB0 hspBNz
                  · refine ⟨fiB, hldFiB, ?_⟩
                    fbranch hfiB0 hfiBNz
                    · refine ⟨qnB, hldQnB, ?_⟩
                      fbranch hqnB1 hqnBNe
                      · refine hJskipJ mlj ⟨stj, arj, csj, tsj,
                          ⟨by omega, htsjLen, hStepJ, hwfTsj, fun hDA hDB idx hidx => ?_⟩, hmlj⟩
                        rw [hDenTsj hDA hDB idx hidx]; congr 1
                        exact caPolyMul_skipB_eq hcsWf hStepJ.2.2.2.2.1 hjLtN hDB
                          (hZeroB hspB0 hfiB0 hqnB1)
                      · exact hJbodyJ mlj rfl
                    · exact hJbodyJ mlj rfl
                  · exact hJbodyJ mlj rfl
              · have hjEq : j = csB.length := by rw [hjNat, hlbNat] at hjGe; omega
                subst hjEq
                refine hJskip mlj ⟨stj, arj, csj, tsj,
                  ⟨by omega, htsjLen, hStepJ, hwfTsj, fun hDA hDB idx hidx => ?_⟩, hmlj⟩
                rw [hDenTsj hDA hDB idx hidx]; congr 1
                simpa only [denB, List.length_map] using
                  cPolyMul_inner_done (denA := denA) (denB := denB) (i := i) (k := idx)
            · wp_unfold; refine ⟨spA, hldSpA, ?_⟩
              fbranch hspA0 hspANz
              · refine ⟨fiA, hldFiA, ?_⟩
                fbranch hfiA0 hfiANz
                · refine ⟨qnA, hldQnA, ?_⟩
                  fbranch hqnA1 hqnANe
                  · refine hJskip mlo ⟨sti, ari, csi, ts,
                      ⟨by omega, htsLen, hStepI, hwfTs, fun hDA hDB idx hidx => ?_⟩, hmlo⟩
                    rw [hDenTs hDA hDB idx hidx]; congr 1
                    have ha0 : denA.getD i (0, 0) = (0, 0) := by
                      obtain ⟨va, hva⟩ := hDA _ (List.getElem_mem hiLtN)
                      have hz := hZeroA hspA0 hfiA0 hqnA1
                      rw [caDen_mono_ctx hcsWf hStepI.2.2.2.2.1 hva, Option.getD_some] at hz
                      simp only [denA, List.getD_eq_getElem?_getD, List.getElem?_map,
                        List.getElem?_eq_getElem hiLtN, Option.map_some, Option.getD_some, hva, hz]
                    exact (cPolyMul_zero_row ha0).symm
                  · exact hJbody mlo rfl
                · exact hJbody mlo rfl
              · exact hJbody mlo rfl
          · have hiEq : i = csA.length := by rw [hiNat, hlaNat] at hiGe; omega
            subst hiEq; dsimp only [MemO] at hmlo
            have hmFullO := hPackToFull sti (CaCtxFullAt L ctx sti ari csi ⋆
              CaFullArrayAt sti tmp ts ⋆ CaFullSlot prod ⋆ R) mlo (by framecalc using hmlo)
            refine caPolyMul_copy_norm (m := mlo) Γ hSet hFit hNorm hlaPos hlbPos hlaLt hlbLt
              htsLen hStepI hwfR hwfTs (fun hDA hDB idx hidx => by
                have h := hDenTs hDA hDB idx hidx
                simpa only [List.getD_eq_getElem?_getD,
                  List.getElem?_eq_getElem (by omega : idx < ts.length), Option.getD_some] using h)
              (by framecalc using hmFullO)
              (fun rc st' ar' cs' csOut m' hrc hSt' => by
                have hq := hQ rc st' ar' cs' csOut m' hrc hSt'
                exact
                  ⟨fun h1 hw hd hm' =>
                    hq.1 h1 hw hd (by unfold caPolyMulRest at hm'; framecalc using hm'),
                  fun h0 hm' => hq.2 h0 (by unfold caPolyMulRest at hm'; framecalc using hm')⟩)


#assert_std3 ca_poly_mul_wp

end

end LeanQbe.T.Examples.Flint.Proofs
