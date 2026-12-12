/-
Copyright (c) 2026 LeanQbe Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanQbe Contributors
-/
module

public import LeanQbe.T.Examples.Flint.Src.FmpzMpoly
public import LeanQbe.T.Examples.Flint.Spec.FmpzMpolyFull
public import LeanQbe.T.Examples.Flint.Proofs.FmpzMpolyMath
import LeanQbe.T.Examples.Flint.Proofs.FrameCalcKit
import LeanQbe.T.Examples.Flint.Proofs.PolyHeap
import LeanQbe.T.Examples.Flint.Proofs.FmpzMpolyHeap
import LeanQbe.T.Examples.Flint.Proofs.FmpzMpolySortHelpers
import LeanQbe.T.Examples.Flint.Proofs.FmpzMpolyBin
import LeanQbe.T.Examples.Flint.Proofs.FmpzMpolyRing
import LeanQbe.T.Examples.Flint.Proofs.FmpzMpolyMul
import LeanQbe.T.Examples.Flint.Proofs.FmpzMpolyDiv
import LeanQbe.T.Examples.Flint.Proofs.FmpzMpolyQCore
import LeanQbe.T.Examples.Flint.Proofs.FmpzMpolyQBin
import LeanQbe.T.Std.BigNum.Proofs.BigIntMath
import LeanQbe.T.Std.BigNum.Proofs.BigRatMath

/-!
# FLINT `fmpz_mpoly_q`: Canonicalisation Helpers (`36`)

Pure `mpolyQEquiv` cancellation lemmas, coordinate-shift array step lemmas, and scratch-frame
arena conservation helpers (`<= std3`, `0` `sorry`) supporting `fmpz_mpoly_q_canonicalise` (`36`).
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
open LeanQbe.T.Examples.Flint.Src.FmpzMpoly
open LeanQbe.T.Examples.Flint.Spec
open scoped LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.C0Grind

public section

/-! ## 1. Pure `mpolyQEquiv` Helpers for `q_canonicalise` -/

theorem mpolyQEquiv_zero_of_nil {X : FmpzMpolyQ}
    (hnv : X.num.nvars = X.den.nvars) (hcanD : mpolyIsCanonical X.den) (hnil : X.num.terms = []) :
    mpolyQEquiv ⟨mpolyZero X.num.nvars, mpolyOne X.num.nvars⟩ X := by
  have hXn : X.num = mpolyZero X.num.nvars := by
    cases h : X.num with | mk nv ts => simp [h] at hnil; subst hnil; rfl
  unfold mpolyQEquiv; refine ⟨rfl, ?_⟩; dsimp only
  have h1 : mpolyMul (mpolyZero X.num.nvars) X.den = mpolyZero X.num.nvars := by
    rw [hnv]; exact mpolyZero_mul (fun t ht => (hcanD.1 t ht).2)
  have h2 : mpolyMul X.num (mpolyOne X.num.nvars) = mpolyZero X.num.nvars := by
    rw [hXn]; exact mpolyZero_mul (a := mpolyOne X.num.nvars)
      (fun t ht => ((mpolyOne_isCanonical X.num.nvars).1 t ht).2)
  rw [h1, h2]

theorem mpolyScale_direct_nz {P : FmpzMpoly} {k : Int}
    (hcan : mpolyIsCanonical P) (hk : k ≠ 0) :
    mpolyScaleSpec k P = ⟨P.nvars, P.terms.map fun t => ⟨k * t.coeff, t.exp⟩⟩ := by
  have hcan' : mpolyIsCanonical ⟨P.nvars, P.terms.map fun t => ⟨k * t.coeff, t.exp⟩⟩ := by
    refine ⟨fun u hu => ?_, ?_⟩
    · simp only [List.mem_map] at hu; rcases hu with ⟨t, ht, rfl⟩
      have h1 := hcan.1 t ht; exact ⟨Int.mul_ne_zero hk h1.1, h1.2⟩
    · have hs : ∀ ts : List MpolyTerm, mpolyTermsSorted ts →
          mpolyTermsSorted (ts.map fun t => ⟨k * t.coeff, t.exp⟩) := by
        intro ts; induction ts with
        | nil => intro _; trivial
        | cons t rest ih =>
          cases rest with | nil => intro _; trivial | cons t2 tl => intro h; exact ⟨h.1, ih h.2⟩
      exact hs P.terms hcan.2
  apply mpolyIsCanonical_ext (mpolyScale_isCanonical k (fun t ht => (hcan.1 t ht).2)) hcan' rfl
  intro e; rw [mpolyCoeffAt_scale]; unfold mpolyCoeffAt
  exact (mpolyTermsCoeffAt_map_scale k P.terms e).symm

theorem mpolyScale_mul_left {P Q : FmpzMpoly} (c : Int)
    (hP : mpolyExpLenOk P) (hQ : mpolyExpLenOk Q) (hnv : P.nvars = Q.nvars) :
    mpolyMul (mpolyScaleSpec c P) Q = mpolyScaleSpec c (mpolyMul P Q) := by
  change mpolyMul (mpolyScale c P) Q = mpolyScale c (mpolyMul P Q)
  have hC := mpolyConst_isCanonical P.nvars c
  have hCL : mpolyExpLenOk (mpolyConst P.nvars c) := fun t ht => (hC.1 t ht).2
  have hCNv : (mpolyConst P.nvars c).nvars = P.nvars := by unfold mpolyConst; split <;> rfl
  rw [mpolyScale_eq_mul_const c hP,
    mpolyScale_eq_mul_const c (fun t ht => ((mpolyMul_isCanonical hP hQ hnv).1 t ht).2)]
  exact mpolyMul_assoc hCL hP hQ hCNv hnv

theorem mpolyScale_mul_right {P Q : FmpzMpoly} (c : Int)
    (hP : mpolyExpLenOk P) (hQ : mpolyExpLenOk Q) (hnv : P.nvars = Q.nvars) :
    mpolyMul P (mpolyScaleSpec c Q) = mpolyScaleSpec c (mpolyMul P Q) := by
  change mpolyMul P (mpolyScale c Q) = mpolyScale c (mpolyMul P Q)
  rw [mpolyMul_comm hP (fun t ht => ((mpolyScale_isCanonical c hQ).1 t ht).2)
      (by dsimp [mpolyScale, mpolyCanon]; exact hnv)]
  exact (mpolyScale_mul_left c hQ hP hnv.symm).trans (by rw [mpolyMul_comm hQ hP hnv.symm]; rfl)

theorem mpolyQEquiv_divexact_pn_pd {X : FmpzMpolyQ} {PN PD Q : FmpzMpoly} {rn rd : Int}
    (hX : mpolyQIsCanonical X) (hXne : X.num.terms ≠ [])
    (hrn : 0 < rn) (hrd : 0 < rd)
    (hPN : mpolyIsCanonical PN) (hPD : mpolyIsCanonical PD) (hQ : mpolyIsCanonical Q)
    (_hPNnv : PN.nvars = X.num.nvars) (hPDnv : PD.nvars = X.num.nvars) (hQnv :
      Q.nvars = X.num.nvars)
    (hScN : mpolyScaleSpec rn PN = X.num) (hScD : mpolyScaleSpec rd PD = X.den)
    (hDiv : mpolyMul Q PD = PN) :
    let Qsc := mpolyScaleSpec rn Q
    let Den := mpolyConst X.num.nvars rd
    mpolyQIsCanonical ⟨Qsc, Den⟩ ∧ mpolyQEquiv ⟨Qsc, Den⟩ X := by
  have hQne : Q.terms ≠ [] := by
    intro h0
    have hQz : Q = mpolyZero PD.nvars := by
      cases h : Q with | mk nv ts => simp [h] at h0 hQnv hPDnv; subst h0; rw [hQnv, hPDnv]; rfl
    rw [hQz, mpolyZero_mul (fun t ht => (hPD.1 t ht).2)] at hDiv
    rw [← hDiv, mpolyScale_direct_nz (mpolyZero_isCanonical _) (by omega)] at hScN
    exact hXne (by rw [← hScN]; simp [mpolyZero])
  have hDenNe : (mpolyConst X.num.nvars rd).terms ≠ [] := by
    unfold mpolyConst; simp [show rd ≠ 0 by omega]
  have hDenPos : match (mpolyConst X.num.nvars rd).terms with
      | t :: _ => 0 < t.coeff
      | [] => False := by
    unfold mpolyConst; simp [show rd ≠ 0 by omega, hrd]
  have hDenNv : (mpolyConst X.num.nvars rd).nvars = X.num.nvars := by
    unfold mpolyConst; simp [show rd ≠ 0 by omega]
  have hQscNe : (mpolyScaleSpec rn Q).terms ≠ [] := by
    rw [mpolyScale_direct_nz hQ (by omega)]; simpa using hQne
  refine ⟨⟨by dsimp [mpolyScaleSpec, mpolyCanon]; rw [hQnv, hDenNv],
      mpolyScale_isCanonical rn (fun t ht => (hQ.1 t ht).2),
      mpolyConst_isCanonical _ rd, hDenNe, fun h => absurd h hQscNe, hDenPos⟩, ?_⟩
  unfold mpolyQEquiv; dsimp only
  refine ⟨by dsimp [mpolyScaleSpec, mpolyScale, mpolyCanon]; exact hQnv, ?_⟩
  have hQL : mpolyExpLenOk Q := fun t ht => (hQ.1 t ht).2
  have hPDL : mpolyExpLenOk PD := fun t ht => (hPD.1 t ht).2
  have hDL : mpolyExpLenOk X.den := fun t ht => (hX.2.2.1.1 t ht).2
  have hNL : mpolyExpLenOk X.num := fun t ht => (hX.2.1.1 t ht).2
  rw [mpolyScale_mul_left rn hQL hDL (by rw [hQnv, ← hX.1]), ← hScD,
    mpolyScale_mul_right rd hQL hPDL (by omega), hDiv]
  change mpolyScale rn (mpolyScale rd PN) = mpolyMul X.num (mpolyConst X.num.nvars rd)
  rw [mpolyScale_eq_mul_const rn (fun t ht =>
        ((mpolyScale_isCanonical rd (fun u hu => (hPN.1 u hu).2)).1 t ht).2),
    show mpolyMul (mpolyConst (mpolyScale rd PN).nvars rn) (mpolyScale rd PN) =
      mpolyScale rd (mpolyMul (mpolyConst PN.nvars rn) PN) from
      mpolyScale_mul_right rd (fun t ht => ((mpolyConst_isCanonical _ rn).1 t ht).2)
        (fun t ht => (hPN.1 t ht).2) (by unfold mpolyConst; simp [show rn ≠ 0 by omega]),
    ← mpolyScale_eq_mul_const rn (fun t ht => (hPN.1 t ht).2),
      show mpolyScale rn PN = X.num from hScN,
    mpolyScale_eq_mul_const rd hNL,
    mpolyMul_comm (fun t ht => ((mpolyConst_isCanonical X.num.nvars rd).1 t ht).2) hNL hDenNv]

theorem mpolyQEquiv_divexact_pd_pn {X : FmpzMpolyQ} {PN PD Q : FmpzMpoly} {rn rd : Int}
    (hX : mpolyQIsCanonical X) (_hXne : X.num.terms ≠ [])
    (hrn : 0 < rn) (hrd : 0 < rd)
    (hPN : mpolyIsCanonical PN) (hPD : mpolyIsCanonical PD) (hQ : mpolyIsCanonical Q)
    (hPNnv : PN.nvars = X.num.nvars) (_hPDnv : PD.nvars = X.num.nvars) (hQnv :
      Q.nvars = X.num.nvars)
    (hScN : mpolyScaleSpec rn PN = X.num) (hScD : mpolyScaleSpec rd PD = X.den)
    (hDiv : mpolyMul Q PN = PD) :
    let Num := mpolyConst X.num.nvars rn
    let Qsc := mpolyScaleSpec rd Q
    Qsc.terms ≠ [] ∧ Num.terms ≠ [] ∧ mpolyQEquiv ⟨Num, Qsc⟩ X := by
  have hQne : Q.terms ≠ [] := by
    intro h0
    have hQz : Q = mpolyZero PN.nvars := by
      cases h : Q with | mk nv ts => simp [h] at h0 hQnv hPNnv; subst h0; rw [hQnv, hPNnv]; rfl
    rw [hQz, mpolyZero_mul (fun t ht => (hPN.1 t ht).2)] at hDiv
    rw [← hDiv, mpolyScale_direct_nz (mpolyZero_isCanonical _) (by omega)] at hScD
    exact hX.2.2.2.1 (by rw [← hScD]; simp [mpolyZero])
  have hNumNe : (mpolyConst X.num.nvars rn).terms ≠ [] := by
    unfold mpolyConst; simp [show rn ≠ 0 by omega]
  have hNumNv : (mpolyConst X.num.nvars rn).nvars = X.num.nvars := by
    unfold mpolyConst; simp [show rn ≠ 0 by omega]
  have hQscNe : (mpolyScaleSpec rd Q).terms ≠ [] := by
    rw [mpolyScale_direct_nz hQ (by omega)]; simpa using hQne
  refine ⟨hQscNe, hNumNe, ?_⟩
  unfold mpolyQEquiv; dsimp only
  refine ⟨hNumNv, ?_⟩
  have hQL : mpolyExpLenOk Q := fun t ht => (hQ.1 t ht).2
  have hPNL : mpolyExpLenOk PN := fun t ht => (hPN.1 t ht).2
  have hDL : mpolyExpLenOk X.den := fun t ht => (hX.2.2.1.1 t ht).2
  have hNL : mpolyExpLenOk X.num := fun t ht => (hX.2.1.1 t ht).2
  change mpolyMul (mpolyConst X.num.nvars rn) X.den = mpolyMul X.num (mpolyScale rd Q)
  rw [mpolyMul_comm hNL (fun t ht => ((mpolyScale_isCanonical rd hQL).1 t ht).2)
      (by dsimp [mpolyScale, mpolyCanon]; exact hQnv.symm),
    show mpolyMul (mpolyScale rd Q) X.num = mpolyScale rd (mpolyMul Q X.num) from
      mpolyScale_mul_left rd hQL hNL hQnv, ← hScN,
    show mpolyMul Q (mpolyScaleSpec rn PN) = mpolyScale rn (mpolyMul Q PN) from
      mpolyScale_mul_right rn hQL hPNL (by omega), hDiv,
    mpolyScale_eq_mul_const rd (fun t ht =>
          ((mpolyScale_isCanonical rn (fun u hu => (hPD.1 u hu).2)).1 t ht).2),
    show mpolyMul (mpolyConst (mpolyScale rn PD).nvars rd) (mpolyScale rn PD) =
      mpolyScale rn (mpolyMul (mpolyConst PD.nvars rd) PD) from
      mpolyScale_mul_right rn (fun t ht => ((mpolyConst_isCanonical _ rd).1 t ht).2)
        (fun t ht => (hPD.1 t ht).2) (by unfold mpolyConst; simp [show rd ≠ 0 by omega]),
    ← mpolyScale_eq_mul_const rd (fun t ht => (hPD.1 t ht).2),
      show mpolyScale rd PD = X.den from hScD,
    hScN, hX.1, ← mpolyScale_eq_mul_const rn hDL]

theorem mpolyQIsCanonical_of_pos_lead {num den : FmpzMpoly}
    (hnv : num.nvars = den.nvars) (hN : mpolyIsCanonical num) (hD : mpolyIsCanonical den)
    (hNne : num.terms ≠ []) (hDne : den.terms ≠ [])
    (hPos : match den.terms with | t :: _ => 0 < t.coeff | [] => False) :
    mpolyQIsCanonical ⟨num, den⟩ :=
  ⟨hnv, hN, hD, hDne, fun h => absurd h hNne, hPos⟩

theorem mpolyQIsCanonical_neg_of_neg_lead {num den : FmpzMpoly}
    (hnv : num.nvars = den.nvars) (hN : mpolyIsCanonical num) (hD : mpolyIsCanonical den)
    (hNne : num.terms ≠ []) (hDne : den.terms ≠ [])
    (hNeg : match den.terms with | t :: _ => t.coeff < 0 | [] => False) :
    mpolyQIsCanonical ⟨mpolyNeg num, mpolyNeg den⟩ := by
  have hND := mpolyNeg_direct hN
  have hDD := mpolyNeg_direct hD
  refine ⟨by dsimp [mpolyNeg, mpolyCanon]; exact hnv,
    mpolyNeg_isCanonical (fun t ht => (hN.1 t ht).2),
    mpolyNeg_isCanonical (fun t ht => (hD.1 t ht).2),
    by rw [hDD]; simpa using hDne,
    fun h => by rw [hND] at h; exact absurd (by simpa using h) hNne, ?_⟩
  rw [hDD]
  cases hd : den.terms with
  | nil => exact absurd hd hDne
  | cons t tl => rw [hd] at hNeg; simp; omega

/-! ## 2. Coordinate-Shift Array Helpers (`exps[i * nv + v] -= min_e`) -/

theorem mpolyEncodeExps_subCoord_step {nv alloc i v m : Nat}
    {ts : List MpolyTerm} {esL eTail : List (BitVec 32)}
    (hi : i < ts.length) (hv : v < nv) (hE : ∀ t ∈ ts, t.exp.length = nv)
    (hu32 : mpolyExpsU32 ts) (hge : m ≤ (ts[i]'hi).exp.getD v 0)
    (hesLen : esL.length = alloc * nv) (hle : ts.length ≤ alloc)
    (hpref : esL.take (i * nv) = mpolyEncodeExps ((ts.take i).map fun t => ⟨t.coeff,
      mpolyExpSubCoord t.exp v m⟩))
    (hsuff : esL.drop (i * nv) = mpolyEncodeExps (ts.drop i) ++ eTail) :
    let idx := i * nv + v
    let oldW := esL[idx]'(by
      have h1 : (i + 1) * nv ≤ alloc * nv := Nat.mul_le_mul_right nv (by omega)
      rw [Nat.add_mul, Nat.one_mul] at h1; omega)
    let newW := oldW - BitVec.ofNat 32 m
    let esL' := esL.set idx newW
    oldW = BitVec.ofNat 32 ((ts[i]'hi).exp.getD v 0) ∧
    esL'.length = alloc * nv ∧
    esL'.take ((i + 1) * nv) =
      mpolyEncodeExps ((ts.take (i + 1)).map fun t => ⟨t.coeff, mpolyExpSubCoord t.exp v m⟩) ∧
    esL'.drop ((i + 1) * nv) = mpolyEncodeExps (ts.drop (i + 1)) ++ eTail := by
  have h1 : (i + 1) * nv ≤ alloc * nv := Nat.mul_le_mul_right nv (by omega)
  have hsum : i * nv + nv = (i + 1) * nv := by rw [Nat.add_mul, Nat.one_mul]
  have hidxLt : i * nv + v < esL.length := by omega
  have htiMem : ts[i]'hi ∈ ts := List.getElem_mem hi
  have htiLen : (ts[i]'hi).exp.length = nv := hE _ htiMem
  have hdropSplit : mpolyEncodeExps (ts.drop i) ++ eTail =
      (ts[i]'hi).exp.map (BitVec.ofNat 32) ++ (mpolyEncodeExps (ts.drop (i + 1)) ++ eTail) := by
    rw [List.drop_eq_getElem_cons hi, mpolyEncodeExps_cons, List.append_assoc]
  have holdEq : esL[i * nv + v]'hidxLt = BitVec.ofNat 32 ((ts[i]'hi).exp.getD v 0) := by
    have h1 := congrArg (·[v]?) hsuff
    rw [List.getElem?_drop, List.getElem?_eq_getElem hidxLt, hdropSplit,
      List.getElem?_append_left (by simp [htiLen, hv]), List.getElem?_map,
      List.getElem?_eq_getElem (by omega : v < (ts[i]'hi).exp.length)] at h1
    injection h1 with h2
    rw [h2]; congr 1
    simp [List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by omega : v < (ts[i]'hi).exp.length)]
  have hsubEq : BitVec.ofNat 32 ((ts[i]'hi).exp.getD v 0) - BitVec.ofNat 32 m =
      BitVec.ofNat 32 ((ts[i]'hi).exp.getD v 0 - m) := by
    have hlt32 : (ts[i]'hi).exp.getD v 0 < 2 ^ 32 := by
      have hm := hu32 _ htiMem
      have hmem : (ts[i]'hi).exp.getD v 0 ∈ (ts[i]'hi).exp := by
        rw [List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem (by omega : v < (ts[i]'hi).exp.length)]
        exact List.getElem_mem _
      exact hm _ hmem
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub_of_le (by
      rw [BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hlt32, Nat.mod_eq_of_lt (by omega)]; exact hge),
      BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hlt32, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  refine ⟨holdEq, by simp [hesLen], ?_, ?_⟩
  · rw [← hsum, List.take_add, list_take_set_of_le (by omega : i * nv ≤ i * nv + v), hpref,
      List.take_succ_eq_append_getElem hi, List.map_append, List.map_cons, List.map_nil,
      mpolyEncodeExps_append, mpolyEncodeExps_cons, mpolyEncodeExps_nil, List.append_nil]
    congr 1
    have hrow :
      ((esL.set (i * nv + v) (esL[i * nv + v]'hidxLt - BitVec.ofNat 32 m)).drop (i * nv)).take nv =
        ((esL.drop (i * nv)).take nv).set v (BitVec.ofNat 32 ((ts[i]'hi).exp.getD v 0 - m)) := by
      apply List.ext_getElem (by simp [hesLen])
      intro k hk _
      simp only [List.getElem_take, List.getElem_drop, List.length_set, List.length_take,
        List.length_drop, hesLen] at hk ⊢
      by_cases hkv : k = v
      · subst hkv; rw [List.getElem_set_self, List.getElem_set_self, holdEq, hsubEq]
      · rw [List.getElem_set_ne (by omega), List.getElem_set_ne (Ne.symm hkv)]
        simp [List.getElem_take, List.getElem_drop]
    rw [hrow, hsuff, hdropSplit, List.take_left' (by simp [htiLen])]
    unfold mpolyExpSubCoord
    rw [List.map_set]
  · apply List.ext_getElem
    · simp only [List.length_drop, List.length_set, hesLen]
      have hlenDrop : (esL.drop (i * nv)).length = (mpolyEncodeExps (ts.drop i) ++ eTail).length :=
        congrArg List.length hsuff
      rw [List.length_drop, hesLen, hdropSplit, List.length_append, List.length_map,
          htiLen] at hlenDrop
      omega
    · intro k hk1 hk2
      rw [List.getElem_drop, List.getElem_set_ne (by omega : i * nv + v ≠ (i + 1) * nv + k)]
      have h1' := congrArg (·[nv + k]?) hsuff
      rw [List.getElem?_drop, ← Nat.add_assoc, hsum,
        List.getElem?_eq_getElem (by simp [hesLen] at hk1 ⊢; omega),
        hdropSplit, List.getElem?_append_right (by simp [htiLen]),
        List.getElem?_eq_getElem (by simp [htiLen] at hk2 ⊢; omega)] at h1'
      injection h1' with h2'
      simpa [htiLen] using h2'

/-! ## 3. Standalone Arena Conservation Helpers for `q_canonicalise` -/

theorem arena_conserves_canon_retire3 {ar0 ar : ArenaState} {dX d1 d2 d3 : BitVec 64 → Prop}
    (_hExt : ar0.clearRetired.Extends ar)
    (hC : ar0.clearRetired.Conserves ar (fun _ => False) (fun k => d1 k ∨ d2 k ∨ d3 k)) :
    ar0.Conserves (((ar.retire ar0.retired).retire d1).retire d2 |>.retire d3) dX dX := by
  intro k; have hc := hC k
  dsimp only [ArenaState.clearRetired, ArenaState.retire, ArenaState.Delta] at hc ⊢; grind

theorem arena_conserves_canon_upd3 {ar0 ar1 ar2 : ArenaState} {dX dX' dDead : BitVec 64 → Prop}
    (hExt01 : ar0.clearRetired.Extends ar1) (hExt12 : ar1.Extends ar2) (hwf2 : ar2.Wf)
    (hC01 : ar0.clearRetired.Conserves ar1 (fun _ => False) dDead)
    (hC12 : ar1.Conserves ar2 dX dX') :
    ar0.Conserves ((ar2.retire ar0.retired).retire dDead) dX dX' := by
  intro k; have h1 := hC01 k; have h2 := hC12 k
  have hd := ArenaState.Delta.trans hExt01 hExt12 hwf2 k
  dsimp only [ArenaState.clearRetired, ArenaState.retire, ArenaState.Delta] at h1 h2 hd ⊢; grind

theorem fmpzMpolyQRawAt_to_caps {st : PoolState} {xPtr : BitVec 64} {X : FmpzMpolyQ}
    {dX : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (WithDom (FmpzMpolyQRawAt st xPtr X) dX ⋆ R) m) :
    X.num.nvars = X.den.nvars ∧ X.den.terms ≠ [] ∧ X.num.nvars < 2 ^ 64 ∧ 4 * X.num.nvars < 2 ^ 64 ∧
    ∃ (alN alD : Nat) (dN dD : BitVec 64 → Prop),
      (∀ k, dX k ↔ dN k ∨ dD k) ∧
      (WithDom (FmpzMpolyAtCap st xPtr X.num alN) dN ⋆
       WithDom (FmpzMpolyAtCap st (xPtr + 40#64) X.den alD) dD ⋆ R) m := by
  rcases sep_iff.mp hm with ⟨m1, m2, hu, hd, ⟨⟨hnv, hDne, hND⟩, hdom⟩, hR⟩
  have hm2 : (WithDom (FmpzMpolyAt st xPtr X.num ⋆ FmpzMpolyAt st (xPtr + 40#64) X.den) dX ⋆ R) m :=
    sep_iff.mpr ⟨m1, m2, hu, hd, ⟨hND, hdom⟩, hR⟩
  obtain ⟨dN, dD, hdSp, hmSp⟩ := withDom_sep_split hm2
  have h4nvLt : 4 * X.den.nvars < 2 ^ 64 := by
    rcases sep_iff.mp (by framecalc using hmSp :
        (WithDom (FmpzMpolyAt st (xPtr + 40#64) X.den) dD ⋆ _) m)
      with ⟨mD, mRest, huD, hdD,
            ⟨⟨cD, eD, hsD, cTailD, eTailD, hcanD, _, hlenD, _, hetD, _, hmD⟩, _⟩, hRest⟩
    have hDflat := sep_iff.mpr ⟨mD, mRest, huD, hdD, hmD, hRest⟩
    have hbytesLt := array32_sep_cell64_lt
      (by framecalc using hDflat :
        (cell64 (xPtr + 40#64) cD ⋆ array (t :=
              i32) eD (mpolyEncodeExps X.den.terms ++ eTailD) ⋆ _) m)
    have hlenE : ∀ t ∈ X.den.terms, t.exp.length = X.den.nvars := fun t ht => (hcanD.1 t ht).2
    have hpos : 0 < X.den.terms.length := list_length_pos_of_ne_nil hDne
    have hesLen : (mpolyEncodeExps X.den.terms ++ eTailD).length =
        (hsD.length + cTailD.length) * X.den.nvars := by
      rw [List.length_append, mpolyEncodeExps_length hlenE, hetD, hlenD, Nat.add_mul]
    rw [hesLen] at hbytesLt
    have halPos : 1 ≤ hsD.length + cTailD.length := by omega
    have hle : X.den.nvars ≤ (hsD.length + cTailD.length) * X.den.nvars := by
      calc X.den.nvars = 1 * X.den.nvars := (Nat.one_mul _).symm
        _ ≤ (hsD.length + cTailD.length) * X.den.nvars := Nat.mul_le_mul_right _ halPos
    omega
  have hnvLt : X.num.nvars < 2 ^ 64 := by omega
  obtain ⟨alN, hmN⟩ := fmpzMpolyAt_withDom_to_cap hnvLt
    (by framecalc using hmSp : (WithDom (FmpzMpolyAt st xPtr X.num) dN ⋆ _) m)
  obtain ⟨alD, hmND⟩ := fmpzMpolyAt_withDom_to_cap (by omega)
    (by framecalc using hmN : (WithDom (FmpzMpolyAt st (xPtr + 40#64) X.den) dD ⋆ _) m)
  exact ⟨hnv, hDne, hnvLt, by omega, alN, alD, dN, dD, hdSp, by framecalc using hmND⟩

/-! ## 1. Reusable `q_canonicalise` Packing & Scale-In-Place Helpers -/

theorem fmpzMpolyQRawAt_pack_at {st : PoolState} {xPtr : BitVec 64}
    {num den : FmpzMpoly} {alN alD : Nat} {dN dD : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hCan : mpolyQIsCanonical ⟨num, den⟩)
    (hm : (WithDom (FmpzMpolyAtCap st xPtr num alN) dN ⋆
      WithDom (FmpzMpolyAtCap st (xPtr + 40#64) den alD) dD ⋆ R) m) :
    (WithDom (FmpzMpolyQAt st xPtr ⟨num, den⟩) (fun k => dN k ∨ dD k) ⋆ R) m := by
  have h1 := withDom_mono_pred (fun _ ha => fmpzMpolyAtCap_to_at ha)
    (by framecalc using hm : (WithDom (FmpzMpolyAtCap st xPtr num alN) dN ⋆ _) m)
  have h2 := withDom_mono_pred (fun _ ha => fmpzMpolyAtCap_to_at ha)
    (by framecalc using h1 : (WithDom (FmpzMpolyAtCap st (xPtr + 40#64) den alD) dD ⋆ _) m)
  have hM := withDom_sep_merge (by framecalc using h2 :
    (WithDom (FmpzMpolyAt st xPtr num) dN ⋆ WithDom (FmpzMpolyAt st (xPtr + 40#64) den) dD ⋆ _) m)
  have hQ := withDom_mono_pred (P' := FmpzMpolyQAt st xPtr ⟨num, den⟩) (fun _ h => ⟨hCan, h⟩) hM
  framecalc using hQ

theorem fmpzMpolyQSlot_pack_caps {xPtr : BitVec 64} {alN alD : Nat}
    {dN dD : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (WithDom (FmpzMpolySlotCap xPtr alN) dN ⋆
      WithDom (FmpzMpolySlotCap (xPtr + 40#64) alD) dD ⋆ R) m) :
    (WithDom (FmpzMpolyQSlot xPtr) (fun k => dN k ∨ dD k) ⋆ R) m := by
  have h1 := withDom_mono_pred (fun _ hs => fmpzMpolySlotCap_to_slot hs)
    (by framecalc using hm : (WithDom (FmpzMpolySlotCap xPtr alN) dN ⋆ _) m)
  have h2 := withDom_mono_pred (fun _ hs => fmpzMpolySlotCap_to_slot hs)
    (by framecalc using h1 : (WithDom (FmpzMpolySlotCap (xPtr + 40#64) alD) dD ⋆ _) m)
  have hM := withDom_sep_merge (by framecalc using h2 :
    (WithDom (FmpzMpolySlot xPtr) dN ⋆ WithDom (FmpzMpolySlot (xPtr + 40#64)) dD ⋆ _) m)
  unfold FmpzMpolyQSlot; framecalc using hM

theorem fmpzMpolyAtCap_to_slotCap_wd {st : PoolState} {p : BitVec 64} {P : FmpzMpoly}
    {al : Nat} {d : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (WithDom (FmpzMpolyAtCap st p P al) d ⋆ R) m) :
    (WithDom (FmpzMpolySlotCap p al) d ⋆ R) m :=
  withDom_mono_pred (fun _ ha => fmpzMpolySlotCapNv_to_slotCap (fmpzMpolyAtCap_to_slotCapNv ha)) hm

theorem mpolyQCanon_equiv_step {X0 X1 X2 : FmpzMpolyQ}
    (h1 : mpolyQIsCanonical X1) (h2 : mpolyQIsCanonical X2)
    (h0N : mpolyExpLenOk X0.num) (h0D : mpolyExpLenOk X0.den) (h0nv : X0.num.nvars = X0.den.nvars)
    (hEq21 : mpolyQEquiv X2 X1) (hEq10 : mpolyQEquiv X1 X0) : mpolyQEquiv X2 X0 :=
  mpolyQEquiv_trans (fun t ht => (h2.2.1.1 t ht).2) (fun t ht => (h2.2.2.1.1 t ht).2) h2.1
    (fun t ht => (h1.2.1.1 t ht).2) h1.2.2.1 h1.1 h1.2.2.2.1 h0N h0D h0nv hEq21 hEq10

theorem mpolyQCanon_div_step {X : FmpzMpolyQ} {cg : Int}
    (hX : mpolyQIsCanonical X) (hXne : X.num.terms ≠ []) (hcgPos : 0 < cg)
    (hdvdN : ∀ t ∈ X.num.terms, cg ∣ t.coeff) (hdvdD : ∀ t ∈ X.den.terms, cg ∣ t.coeff)
    (hdvdCN : cg ∣ (mpolyContentSpec X.num : Int)) (hdvdCD : cg ∣ (mpolyContentSpec X.den : Int)) :
    let X' : FmpzMpolyQ := ⟨mpolyScalarDivSpec X.num cg, mpolyScalarDivSpec X.den cg⟩
    mpolyQIsCanonical X' ∧ X'.num.terms ≠ [] ∧ mpolyQEquiv X' X ∧
    (∀ t ∈ X'.num.terms, ((mpolyContentSpec X.num : Int).ediv cg) ∣ t.coeff) ∧
    (∀ t ∈ X'.den.terms, ((mpolyContentSpec X.den : Int).ediv cg) ∣ t.coeff) := by
  have hcgNz : cg ≠ 0 := by omega
  have hcanN' : mpolyIsCanonical (mpolyScalarDivSpec X.num cg) :=
    mpolyScalarDiv_isCanonical hX.2.1 hcgNz hdvdN
  have hcanD' : mpolyIsCanonical (mpolyScalarDivSpec X.den cg) :=
    mpolyScalarDiv_isCanonical hX.2.2.1 hcgNz hdvdD
  have hscN : mpolyScale cg (mpolyScalarDivSpec X.num cg) = X.num :=
    mpolyScale_scalarDiv_cancel hX.2.1 hcgNz hdvdN
  have hscD : mpolyScale cg (mpolyScalarDivSpec X.den cg) = X.den :=
    mpolyScale_scalarDiv_cancel hX.2.2.1 hcgNz hdvdD
  have hNne' : (mpolyScalarDivSpec X.num cg).terms ≠ [] := by
    unfold mpolyScalarDivSpec; simpa using hXne
  have hDne' : (mpolyScalarDivSpec X.den cg).terms ≠ [] := by
    unfold mpolyScalarDivSpec; simpa using hX.2.2.2.1
  have hDpos' : match (mpolyScalarDivSpec X.den cg).terms with
      | t :: _ => 0 < t.coeff
      | [] => False := by
    unfold mpolyScalarDivSpec
    cases hd : X.den.terms with
    | nil => exact absurd hd hX.2.2.2.1
    | cons t0 tr =>
      have hpos0 : 0 < t0.coeff := by have hp := hX.2.2.2.2.2; rw [hd] at hp; exact hp
      have hdvd0 : cg ∣ t0.coeff := hdvdD t0 (by rw [hd]; exact List.mem_cons_self ..)
      rcases hdvd0 with ⟨k, hk⟩
      have hq : t0.coeff.ediv cg = k := by rw [hk]; exact Int.mul_ediv_cancel_left k hcgNz
      have hkPos : 0 < k := by
        by_cases h : 0 < k
        · exact h
        · have : cg * k ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)
          omega
      simp [hq, hkPos]
  have hCan' : mpolyQIsCanonical ⟨mpolyScalarDivSpec X.num cg, mpolyScalarDivSpec X.den cg⟩ :=
    ⟨hX.1, hcanN', hcanD', hDne', fun h => absurd h hNne', hDpos'⟩
  have hEq' : mpolyQEquiv ⟨mpolyScalarDivSpec X.num cg, mpolyScalarDivSpec X.den cg⟩ X :=
    mpolyQEquiv_scale_cancel hcanN' hcanD' hX.1 hscN hscD
  have hdivHelper : ∀ (P : FmpzMpoly),
      cg ∣ (mpolyContentSpec P : Int) →
      ∀ t ∈ (mpolyScalarDivSpec P cg).terms, ((mpolyContentSpec P : Int).ediv cg) ∣ t.coeff := by
    intro P hdvC u hu
    unfold mpolyScalarDivSpec at hu; simp only [List.mem_map] at hu
    rcases hu with ⟨t, ht, rfl⟩
    have h1 : (mpolyContentSpec P : Int) ∣ t.coeff := mpolyContent_dvd ht
    rcases hdvC with ⟨q, hq⟩; rcases h1 with ⟨r, hr⟩
    have hqEq : (mpolyContentSpec P : Int).ediv cg = q := by
      rw [hq]; exact Int.mul_ediv_cancel_left q hcgNz
    have htEq : t.coeff.ediv cg = q * r := by
      rw [hr, hq, Int.mul_assoc]; exact Int.mul_ediv_cancel_left (q * r) hcgNz
    exact ⟨r, by dsimp only; rw [hqEq, htEq]⟩
  exact ⟨hCan', hNne', hEq', hdivHelper X.num hdvdCN, hdivHelper X.den hdvdCD⟩

theorem fmpzMpolyBufAt_write_const1 {st : PoolState} {p cPtr ePtr hVal : BitVec 64}
    {nv : Nat} {val : Int} {cs : List (BitVec 64)} {es : List (BitVec 32)}
    {dP : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hvalNz : val ≠ 0) (hdenV : BigInt.Denotes st hVal val)
    (hcs1 : 1 ≤ cs.length) (hnvLt : nv < 2 ^ 64) (hcsLt : cs.length < 2 ^ 56)
    (hesLen : es.length = cs.length * nv)
    (hD : ∀ k, dP k ↔ inRange p 40 k ∨ inRange cPtr (8 * cs.length) k ∨
      inRange ePtr (4 * (cs.length * nv)) k)
    (hflat : (cell64 p cPtr ⋆ cell64 (p + 8#64) ePtr ⋆
      cell64 (p + 16#64) (BitVec.ofNat 64 1) ⋆
      cell64 (p + 24#64) (BitVec.ofNat 64 cs.length) ⋆
      cell64 (p + 32#64) (BitVec.ofNat 64 nv) ⋆
      array64 cPtr (cs.set 0 hVal) ⋆
      array (t := i32) ePtr (List.replicate nv 0#32 ++ es.drop nv) ⋆ R) m) :
    (WithDom (FmpzMpolyAtCap st p (mpolyConst nv val) cs.length) dP ⋆ R) m := by
  have hcanC := mpolyConst_isCanonical nv val
  have hu32C : mpolyExpsU32 (mpolyConst nv val).terms := by
    unfold mpolyConst; simp only [hvalNz, ↓reduceIte]
    intro t ht; simp only [List.mem_singleton] at ht; subst ht
    intro e he; have := List.eq_of_mem_replicate he; subst this; decide
  have hcsSplit : cs.set 0 hVal = [hVal] ++ (cs.set 0 hVal).drop 1 := by
    cases hcs : cs with
    | nil => rw [hcs] at hcs1; simp at hcs1
    | cons _ _ => simp
  have hEncC : mpolyEncodeExps (mpolyConst nv val).terms = List.replicate nv 0#32 := by
    unfold mpolyConst; simp only [hvalNz, ↓reduceIte, mpolyEncodeExps, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, List.map_replicate]
  have hLenC : (mpolyConst nv val).terms.length = 1 := by
    unfold mpolyConst; simp [hvalNz]
  have hNvC : (mpolyConst nv val).nvars = nv := mpolyConst_nvars nv val
  have hMapC : (mpolyConst nv val).terms.map (·.coeff) = [val] := by
    unfold mpolyConst; simp [hvalNz]
  rw [hcsSplit, ← hEncC] at hflat
  exact fmpzMpolyAtCap_withDom_pack (p := p) (cPtr := cPtr) (ePtr := ePtr)
    (P := mpolyConst nv val) (alloc := cs.length) (hs := [hVal])
    (cTail := (cs.set 0 hVal).drop 1) (eTail := es.drop nv) (D := dP)
    hcanC hu32C (by rw [hNvC]; exact hnvLt) (by rw [hLenC]; rfl)
    (by simp; omega) hcsLt
    (by
      rw [List.length_drop, hesLen, hNvC, List.length_drop, List.length_set,
        Nat.sub_mul, Nat.one_mul])
    (by rw [hMapC]; exact ⟨hdenV, trivial⟩) (by intro k; rw [hD k, hNvC])
    (by rw [hLenC, hNvC]; exact hflat)

theorem mpolyQCanon_shift_pack {st : PoolState} {p cPtr ePtr : BitVec 64}
    {P : FmpzMpoly} {al v m : Nat} {hs cTail : List (BitVec 64)} {es eTail : List (BitVec 32)}
    {dP : BitVec 64 → Prop} {R : Mem 64 → Prop} {mem : Mem 64}
    (hcanP : mpolyIsCanonical P) (hu32P : mpolyExpsU32 P.terms) (hnvLt : P.nvars < 2 ^ 64)
    (hge : ∀ t ∈ P.terms, m ≤ t.exp.getD v 0)
    (hlenP : hs.length = P.terms.length) (halP : hs.length + cTail.length = al) (hltP : al < 2 ^ 56)
    (hetP : eTail.length = cTail.length * P.nvars)
    (hdenP : BigIntListDenotes st hs (P.terms.map (·.coeff)))
    (hesEq : es = mpolyEncodeExps (mpolyShiftCoord P v m).terms ++ eTail)
    (hDP : ∀ k,
      dP k ↔ inRange p 40 k ∨ inRange cPtr (8 * al) k ∨ inRange ePtr (4 * (al * P.nvars)) k)
    (hflat : (cell64 p cPtr ⋆ cell64 (p + 8#64) ePtr ⋆
      cell64 (p + 16#64) (BitVec.ofNat 64 P.terms.length) ⋆
      cell64 (p + 24#64) (BitVec.ofNat 64 al) ⋆
      cell64 (p + 32#64) (BitVec.ofNat 64 P.nvars) ⋆
      array64 cPtr (hs ++ cTail) ⋆ array (t := i32) ePtr es ⋆ R) mem) :
    (WithDom (FmpzMpolyAtCap st p (mpolyShiftCoord P v m) al) dP ⋆ R) mem := by
  have hcan' := mpolyShiftCoord_isCanonical hcanP hge
  have hu32' : mpolyExpsU32 (mpolyShiftCoord P v m).terms := by
    intro u hu; unfold mpolyShiftCoord at hu; simp only [List.mem_map] at hu
    rcases hu with ⟨t, ht, rfl⟩
    intro e he; unfold mpolyExpSubCoord at he
    have hmem : ∀ {l : List Nat} {idx val x : Nat}, x ∈ l.set idx val → x ∈ l ∨ x = val := by
      intro l; induction l with
      | nil => intro _ _ _ h; cases h
      | cons a as ih =>
        intro idx val x hx; cases idx with
        | zero => simp only [List.set_cons_zero, List.mem_cons] at hx
                  exact hx.elim Or.inr (fun h => Or.inl (List.mem_cons_of_mem a h))
        | succ i' => simp only [List.set_cons_succ, List.mem_cons] at hx
                     exact hx.elim (fun h => Or.inl (h ▸ List.mem_cons_self ..))
                       (fun h => (ih h).elim (fun h' => Or.inl (List.mem_cons_of_mem a h')) Or.inr)
    rcases hmem he with hOld | rfl
    · exact hu32P t ht e hOld
    · by_cases hv : v < t.exp.length
      · have h1 := hu32P t ht (t.exp[v]'hv) (List.getElem_mem hv)
        have h2 : t.exp.getD v 0 = t.exp[v]'hv := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hv]
        omega
      · have h2 : t.exp.getD v 0 = 0 := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hv)]
        omega
  have hLen' : (mpolyShiftCoord P v m).terms.length = P.terms.length := by
    unfold mpolyShiftCoord; simp
  have hMap' : (mpolyShiftCoord P v m).terms.map (·.coeff) = P.terms.map (·.coeff) := by
    unfold mpolyShiftCoord; simp [List.map_map]
  rw [hesEq] at hflat
  exact fmpzMpolyAtCap_withDom_pack (p := p) (cPtr := cPtr) (ePtr := ePtr)
    (P := mpolyShiftCoord P v m) (alloc := al) (hs := hs) (cTail := cTail) (eTail := eTail)
    (D := dP) hcan' hu32' hnvLt (by rw [hLen']; exact hlenP) halP hltP hetP
    (by rw [hMap']; exact hdenP) hDP (by rw [hLen']; exact hflat)

/-! ## 2. `fmpz_mpoly_q_canonicalise` (`36`) Phase-5 Conservation & Repack Helpers -/

theorem fmpzMpolyUnaryCapPre_self_q {st : PoolState} {p : BitVec 64} {P : FmpzMpoly}
    {al : Nat} {d : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (WithDom (FmpzMpolyAtCap st p P al) d ⋆ R) m) :
    (FmpzMpolyUnaryCapPre st p p P P.nvars al al d d ⋆ R) m := by
  unfold FmpzMpolyUnaryCapPre; simp only [↓reduceIte]
  exact sep_mono (M := m) (P' := fun m0 => True ∧ WithDom (FmpzMpolyAtCap st p P al) d m0)
    (fun _ h => ⟨trivial, h⟩) hm

theorem fmpzMpolyUnaryCapPost_self_q {st : PoolState} {p : BitVec 64} {P Res : FmpzMpoly}
    {al : Nat} {d : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (FmpzMpolyUnaryCapPost st p p P Res al al d d ⋆ R) m) :
    (WithDom (FmpzMpolyAtCap st p Res al) d ⋆ R) m := by
  unfold FmpzMpolyUnaryCapPost FmpzMpolyUnaryCapRest at hm; simp only [↓reduceIte, sep_emp] at hm;
  exact hm

theorem fmpzMpolyUnaryCapFail_self_q {st : PoolState} {p : BitVec 64} {P : FmpzMpoly}
    {al : Nat} {d : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (FmpzMpolyUnaryCapFail st p p P al al d d ⋆ R) m) :
    (WithDom (FmpzMpolySlotCap p al) d ⋆ R) m := by
  unfold FmpzMpolyUnaryCapFail FmpzMpolyUnaryCapRest at hm; simp only [↓reduceIte, sep_emp] at hm;
  exact hm

theorem fmpzMpolyUnaryCapPre_disj_q {st : PoolState} {r a : BitVec 64} {A : FmpzMpoly}
    {nvR alR alA : Nat} {dR dA : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hne : r ≠ a)
    (hm : (WithDom (FmpzMpolySlotCapNv r nvR alR) dR ⋆ WithDom (FmpzMpolyAtCap st a A alA) dA ⋆
          R) m) :
    (FmpzMpolyUnaryCapPre st r a A nvR alR alA dR dA ⋆ R) m := by
  unfold FmpzMpolyUnaryCapPre; simp only [hne, ↓reduceIte]; framecalc using hm

theorem fmpzMpolyUnaryCapPost_disj_q {st : PoolState} {r a : BitVec 64} {A Res : FmpzMpoly}
    {alR alA : Nat} {dR dA : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hne : r ≠ a)
    (hm : (FmpzMpolyUnaryCapPost st r a A Res alR alA dR dA ⋆ R) m) :
    (WithDom (FmpzMpolyAtCap st r Res alR) dR ⋆ WithDom (FmpzMpolyAtCap st a A alA) dA ⋆ R) m := by
  unfold FmpzMpolyUnaryCapPost FmpzMpolyUnaryCapRest at hm; simp only [hne, ↓reduceIte] at hm;
  framecalc using hm

theorem fmpzMpolyUnaryCapFail_disj_q {st : PoolState} {r a : BitVec 64} {A : FmpzMpoly}
    {alR alA : Nat} {dR dA : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hne : r ≠ a)
    (hm : (FmpzMpolyUnaryCapFail st r a A alR alA dR dA ⋆ R) m) :
    (WithDom (FmpzMpolySlotCap r alR) dR ⋆ WithDom (FmpzMpolyAtCap st a A alA) dA ⋆ R) m := by
  unfold FmpzMpolyUnaryCapFail FmpzMpolyUnaryCapRest at hm; simp only [hne, ↓reduceIte] at hm;
  framecalc using hm

theorem fmpzMpolyBinCapPre_disj_q {st : PoolState} {q a b : BitVec 64} {A B : FmpzMpoly}
    {alQ alA alB : Nat} {dQ dA dB : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hqa : q ≠ a) (hqb : q ≠ b) (hab : a ≠ b)
    (hm : (WithDom (FmpzMpolySlotCap q alQ) dQ ⋆ WithDom (FmpzMpolyAtCap st a A alA) dA ⋆
      WithDom (FmpzMpolyAtCap st b B alB) dB ⋆ R) m) :
    (FmpzMpolyBinCapPre st q a b A B alQ alA alB dQ dA dB ⋆ R) m := by
  unfold FmpzMpolyBinCapPre; simp only [hqa, hqb, hab, ↓reduceIte]; framecalc using hm

theorem fmpzMpolyBinCapPost_disj_q {st : PoolState} {q a b : BitVec 64} {A B Res : FmpzMpoly}
    {alQ alA alB : Nat} {dQ dA dB : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hqa : q ≠ a) (hqb : q ≠ b) (hab : a ≠ b)
    (hm : (FmpzMpolyBinCapPost st q a b A B Res alQ alA alB dQ dA dB ⋆ R) m) :
    (WithDom (FmpzMpolyAtCap st q Res alQ) dQ ⋆ WithDom (FmpzMpolyAtCap st a A alA) dA ⋆
      WithDom (FmpzMpolyAtCap st b B alB) dB ⋆ R) m := by
  unfold FmpzMpolyBinCapPost FmpzMpolyBinCapRest at hm; simp only [hqa, hqb, hab, ↓reduceIte] at hm;
  framecalc using hm

theorem fmpzMpolyBinCapFail_disj_q {st : PoolState} {q a b : BitVec 64} {A B : FmpzMpoly}
    {alQ alA alB : Nat} {dQ dA dB : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hqa : q ≠ a) (hqb : q ≠ b) (hab : a ≠ b)
    (hm : (FmpzMpolyBinCapFail st q a b A B alQ alA alB dQ dA dB ⋆ R) m) :
    (WithDom (FmpzMpolySlotCap q alQ) dQ ⋆ WithDom (FmpzMpolyAtCap st a A alA) dA ⋆
      WithDom (FmpzMpolyAtCap st b B alB) dB ⋆ R) m := by
  unfold FmpzMpolyBinCapFail FmpzMpolyBinCapRest at hm; simp only [hqa, hqb, hab, ↓reduceIte] at hm;
  framecalc using hm

theorem arena_conserves_qcanon_step2 {ar0 ar1 ar2 : ArenaState}
    {dN dD dN' dD' dDead : BitVec 64 → Prop}
    (hExt01 : ar0.clearRetired.Extends ar1) (hExt12 : ar1.Extends ar2) (hwf2 : ar2.Wf)
    (hC01 : ar0.clearRetired.Conserves ar1 (fun _ => False) dDead)
    (hC12 : ar1.Conserves ar2 (fun k => dN k ∨ dD k) (fun k => dN' k ∨ dD' k)) :
    ar0.Conserves ((ar2.retire ar0.retired).retire dDead)
      (fun k => dN k ∨ dD k) (fun k => dN' k ∨ dD' k) :=
  arena_conserves_canon_upd3 hExt01 hExt12 hwf2 hC01 hC12

theorem memDom_merge3_wd {P1 P2 P3 : Mem 64 → Prop} {d1 d2 d3 : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (WithDom P1 d1 ⋆ WithDom P2 d2 ⋆ WithDom P3 d3 ⋆ R) m) :
    (MemDom (fun k => d1 k ∨ d2 k ∨ d3 k) ⋆ R) m := by
  have h1 := withDom_sep_to_memDom (by framecalc using hm : (WithDom P1 d1 ⋆ _) m)
  have h2 := withDom_sep_to_memDom (by framecalc using h1 : (WithDom P2 d2 ⋆ _) m)
  have h3 := withDom_sep_to_memDom (by framecalc using h2 : (WithDom P3 d3 ⋆ _) m)
  have h4 := memDom_merge (by framecalc using h3 : (MemDom d2 ⋆ MemDom d3 ⋆ _) m)
  have h5 :=
    memDom_merge (by framecalc using h4 : (MemDom d1 ⋆ MemDom (fun k => d2 k ∨ d3 k) ⋆ _) m)
  framecalc using h5

theorem memDom_merge3_with_base {P1 P2 P3 : Mem 64 → Prop} {d1 d2 d3 dBase : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (WithDom P1 d1 ⋆ WithDom P2 d2 ⋆ WithDom P3 d3 ⋆ MemDom dBase ⋆ R) m) :
    (MemDom (fun k => d1 k ∨ d2 k ∨ d3 k ∨ dBase k) ⋆ R) m := by
  have h1 := withDom_sep_to_memDom (by framecalc using hm : (WithDom P1 d1 ⋆ _) m)
  have h2 := withDom_sep_to_memDom (by framecalc using h1 : (WithDom P2 d2 ⋆ _) m)
  have h3 := withDom_sep_to_memDom (by framecalc using h2 : (WithDom P3 d3 ⋆ _) m)
  have h4 := memDom_merge (by framecalc using h3 : (MemDom d3 ⋆ MemDom dBase ⋆ _) m)
  have h5 :=
    memDom_merge (by framecalc using h4 : (MemDom d2 ⋆ MemDom (fun k => d3 k ∨ dBase k) ⋆ _) m)
  have h6 :=
    memDom_merge (by framecalc using h5 : (MemDom d1 ⋆ MemDom (fun k =>
          d2 k ∨ d3 k ∨ dBase k) ⋆ _) m)
  framecalc using h6

end

end LeanQbe.T.Examples.Flint.Proofs
