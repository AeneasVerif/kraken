/-
Copyright (c) 2026 LeanQbe Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanQbe Contributors
-/
module

public import LeanQbe.T.Examples.Flint.Src.FmpzMpoly
public import LeanQbe.T.Examples.Flint.Spec.FmpzMpolyFull
import LeanQbe.T.Examples.Flint.Proofs.FrameCalcKit
import LeanQbe.T.Examples.Flint.Proofs.PolyHeap
import LeanQbe.T.Examples.Flint.Proofs.FmpzMpolyMath
import LeanQbe.T.Examples.Flint.Proofs.FmpzMpolyHeap
import LeanQbe.T.Std.BigNum.Proofs.BigIntMath
import LeanQbe.T.Std.BigNum.Proofs.BigRatMath

/-!
# FLINT `fmpz_mpoly`: Aliasing-Safe Binary Toolkit & `mul_term` WP Proof (`27`)

Reusable `FmpzMpolyBinCapPre`/`Post`/`Fail` read/write/steal helpers (shared by `addsub`, `mul`,
and `divexact`) plus the full FrameCalc WP proof (`<= std3`, `0` `sorry`) for:
* `27` `fmpz_mpoly_mul_term` — multiply canonical polynomial by `c * x^exp`, preserving lex order.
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

/-! ## 1. `FmpzMpolyBinCap` Aliasing-Safe Read, Unary, Zero & Steal Helpers -/

theorem fmpzMpolySlotCap_to_nv {p : BitVec 64} {alloc : Nat} {m : Mem 64}
    (hm : FmpzMpolySlotCap p alloc m) :
    ∃ nv : Nat, FmpzMpolySlotCapNv p nv alloc m := by
  obtain ⟨nv, hnvLt, cPtr, ePtr, n, cs, es, hle, hlen, hlt, hes, hmem⟩ :=
    fmpzMpolySlotCap_to_slotCapNv hm
  exact ⟨nv, n, cs, es, hlen, cPtr, ePtr, by omega, by omega, hnvLt, by rw [hlen]; exact hes,
    by rw [hlen]; exact hmem⟩

theorem FmpzMpolyBinCapPre.mono {st st' : PoolState} {resPtr aPtr bPtr : BitVec 64}
    {A B : FmpzMpoly} {allocRes allocA allocB : Nat} {dRes dA dB : BitVec 64 → Prop} {m : Mem 64}
    (hExt : st.Extends st')
    (hm : FmpzMpolyBinCapPre st resPtr aPtr bPtr A B allocRes allocA allocB dRes dA dB m) :
    FmpzMpolyBinCapPre st' resPtr aPtr bPtr A B allocRes allocA allocB dRes dA dB m := by
  unfold FmpzMpolyBinCapPre at hm ⊢
  by_cases hra : resPtr = aPtr
  · subst hra
    by_cases hrb : resPtr = bPtr
    · subst hrb; simp only [↓reduceIte] at hm ⊢
      exact ⟨hm.1, ⟨FmpzMpolyAtCap.mono hExt hm.2.1, hm.2.2⟩⟩
    · simp only [hrb, ↓reduceIte] at hm ⊢
      exact sep_mono2_mp (fun _ h => ⟨FmpzMpolyAtCap.mono hExt h.1, h.2⟩)
        (fun _ h => ⟨FmpzMpolyAtCap.mono hExt h.1, h.2⟩) hm
  · by_cases hrb : resPtr = bPtr
    · subst hrb; simp only [hra, ↓reduceIte] at hm ⊢
      exact sep_mono2_mp (fun _ h => ⟨FmpzMpolyAtCap.mono hExt h.1, h.2⟩)
        (fun _ h => ⟨FmpzMpolyAtCap.mono hExt h.1, h.2⟩) hm
    · by_cases hab : aPtr = bPtr
      · subst hab; simp only [hra, ↓reduceIte] at hm ⊢
        exact ⟨hm.1, sep_mono2_mp (fun _ h => h)
          (fun _ h => ⟨FmpzMpolyAtCap.mono hExt h.1, h.2⟩) hm.2⟩
      · simp only [hra, hrb, hab, ↓reduceIte] at hm ⊢
        exact sep_mono2_mp
          (fun _ h => sep_mono2_mp (fun _ h1 => h1)
            (fun _ h2 => ⟨FmpzMpolyAtCap.mono hExt h2.1, h2.2⟩) h)
          (fun _ h => ⟨FmpzMpolyAtCap.mono hExt h.1, h.2⟩) hm

theorem fmpzMpolyBinCapPre_to_unary_a {st : PoolState} {resPtr aPtr bPtr : BitVec 64}
    {A B : FmpzMpoly} {allocRes allocA allocB : Nat} {dRes dA dB : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (FmpzMpolyBinCapPre st resPtr aPtr bPtr A B allocRes allocA allocB dRes dA dB ⋆ R) m) :
    ∃ (nvRes : Nat) (F : PoolState → Mem 64 → Prop),
      (FmpzMpolyUnaryCapPre st resPtr aPtr A nvRes allocRes allocA dRes dA ⋆ F st ⋆ R) m ∧
      (∀ (st' : PoolState) (Res : FmpzMpoly) (allocRes' : Nat) (dRes' : BitVec 64 → Prop)
          (m' : Mem 64) (R' : Mem 64 → Prop), st.Extends st' →
        (FmpzMpolyUnaryCapPost st' resPtr aPtr A Res allocRes' allocA dRes' dA ⋆ F st ⋆ R') m' →
        (FmpzMpolyBinCapPost st' resPtr aPtr bPtr A B Res allocRes' allocA allocB dRes' dA dB ⋆
          R') m') ∧
      (∀ (st' : PoolState) (allocRes' : Nat) (dRes' : BitVec 64 → Prop)
          (m' : Mem 64) (R' : Mem 64 → Prop), st.Extends st' →
        (FmpzMpolyUnaryCapFail st' resPtr aPtr A allocRes' allocA dRes' dA ⋆ F st ⋆ R') m' →
        (FmpzMpolyBinCapFail st' resPtr aPtr bPtr A B allocRes' allocA allocB dRes' dA dB ⋆
          R') m') := by
  by_cases hra : resPtr = aPtr
  · subst hra
    by_cases hrb : resPtr = bPtr
    · subst hrb; unfold FmpzMpolyBinCapPre at hm; simp only [↓reduceIte] at hm
      rcases sep_iff.mp hm with ⟨m1, m2, hu, hd, ⟨_, hAt⟩, hr⟩
      refine ⟨A.nvars, fun _ => emp, ?_, ?_, ?_⟩
      · unfold FmpzMpolyUnaryCapPre; simp only [↓reduceIte]
        have h1 : ((fun m0 =>
              True ∧ WithDom (FmpzMpolyAtCap st resPtr A allocRes) dRes m0) ⋆ R) m :=
          sep_iff.mpr ⟨m1, m2, hu, hd, ⟨trivial, hAt⟩, hr⟩
        have h2 : ((fun m0 => True ∧ WithDom (FmpzMpolyAtCap st resPtr A allocRes) dRes m0) ⋆
            emp ⋆ R) m := by
          rw [sep_emp]; exact h1
        exact h2
      · intro st' Res allocRes' dRes' m' R' _ hpost
        unfold FmpzMpolyUnaryCapPost FmpzMpolyUnaryCapRest at hpost
        unfold FmpzMpolyBinCapPost FmpzMpolyBinCapRest
        simp only [↓reduceIte] at hpost ⊢; framecalc using hpost
      · intro st' allocRes' dRes' m' R' _ hfail
        unfold FmpzMpolyUnaryCapFail FmpzMpolyUnaryCapRest at hfail
        unfold FmpzMpolyBinCapFail FmpzMpolyBinCapRest
        simp only [↓reduceIte] at hfail ⊢; framecalc using hfail
    · unfold FmpzMpolyBinCapPre at hm; simp only [hrb, ↓reduceIte] at hm
      refine ⟨A.nvars, fun s => WithDom (FmpzMpolyAtCap s bPtr B allocB) dB, ?_, ?_, ?_⟩
      · unfold FmpzMpolyUnaryCapPre; simp only [↓reduceIte]
        have h1 : (WithDom (FmpzMpolyAtCap st resPtr A allocRes) dRes ⋆
            (WithDom (FmpzMpolyAtCap st bPtr B allocB) dB ⋆ R)) m := by framecalc using hm
        have h2 : ((fun m0 => True ∧ WithDom (FmpzMpolyAtCap st resPtr A allocRes) dRes m0) ⋆
            (WithDom (FmpzMpolyAtCap st bPtr B allocB) dB ⋆ R)) m :=
          sep_mono (fun _ ha => ⟨trivial, ha⟩) h1
        rw [← sep_assoc] at h2; exact h2
      · intro st' Res allocRes' dRes' m' R' hExt hpost
        unfold FmpzMpolyUnaryCapPost FmpzMpolyUnaryCapRest at hpost
        unfold FmpzMpolyBinCapPost FmpzMpolyBinCapRest
        simp only [hrb, ↓reduceIte] at hpost ⊢
        have h1 := withDom_mono_pred (fun _ ha => FmpzMpolyAtCap.mono hExt ha)
          (by framecalc using hpost :
            (WithDom (FmpzMpolyAtCap st bPtr B allocB) dB ⋆
             (WithDom (FmpzMpolyAtCap st' resPtr Res allocRes') dRes' ⋆ R')) m')
        framecalc using h1
      · intro st' allocRes' dRes' m' R' hExt hfail
        unfold FmpzMpolyUnaryCapFail FmpzMpolyUnaryCapRest at hfail
        unfold FmpzMpolyBinCapFail FmpzMpolyBinCapRest
        simp only [hrb, ↓reduceIte] at hfail ⊢
        have h1 := withDom_mono_pred (fun _ ha => FmpzMpolyAtCap.mono hExt ha)
          (by framecalc using hfail :
            (WithDom (FmpzMpolyAtCap st bPtr B allocB) dB ⋆
             (WithDom (FmpzMpolySlotCap resPtr allocRes') dRes' ⋆ R')) m')
        framecalc using h1
  · by_cases hrb : resPtr = bPtr
    · subst hrb; unfold FmpzMpolyBinCapPre at hm; simp only [hra, ↓reduceIte] at hm
      refine ⟨B.nvars, fun _ => emp, ?_, ?_, ?_⟩
      · unfold FmpzMpolyUnaryCapPre; simp only [hra, ↓reduceIte]
        have h1 := withDom_mono_pred (fun _ ha => fmpzMpolyAtCap_to_slotCapNv ha)
          (by framecalc using hm :
            (WithDom (FmpzMpolyAtCap st resPtr B allocRes) dRes ⋆
             (WithDom (FmpzMpolyAtCap st aPtr A allocA) dA ⋆ R)) m)
        framecalc using h1
      · intro st' Res allocRes' dRes' m' R' _ hpost
        unfold FmpzMpolyUnaryCapPost FmpzMpolyUnaryCapRest at hpost
        unfold FmpzMpolyBinCapPost FmpzMpolyBinCapRest
        simp only [hra, ↓reduceIte] at hpost ⊢; framecalc using hpost
      · intro st' allocRes' dRes' m' R' _ hfail
        unfold FmpzMpolyUnaryCapFail FmpzMpolyUnaryCapRest at hfail
        unfold FmpzMpolyBinCapFail FmpzMpolyBinCapRest
        simp only [hra, ↓reduceIte] at hfail ⊢; framecalc using hfail
    · by_cases hab : aPtr = bPtr
      · subst hab; unfold FmpzMpolyBinCapPre at hm; simp only [hra, ↓reduceIte] at hm
        rcases sep_iff.mp hm with ⟨m1, m2, hu, hd, ⟨_, hpre⟩, hr⟩
        have h1 : (WithDom (FmpzMpolySlotCap resPtr allocRes) dRes ⋆
            (WithDom (FmpzMpolyAtCap st aPtr A allocA) dA ⋆ R)) m := by
          have h := sep_iff.mpr ⟨m1, m2, hu, hd, hpre, hr⟩; framecalc using h
        rcases sep_iff.mp h1 with ⟨mS, mRest, huS, hdS, ⟨hSl, hDom⟩, hRest⟩
        obtain ⟨nvRes, hSlNv⟩ := fmpzMpolySlotCap_to_nv hSl
        refine ⟨nvRes, fun _ => emp, ?_, ?_, ?_⟩
        · unfold FmpzMpolyUnaryCapPre; simp only [hra, ↓reduceIte]
          have h2 : (WithDom (FmpzMpolySlotCapNv resPtr nvRes allocRes) dRes ⋆
              (WithDom (FmpzMpolyAtCap st aPtr A allocA) dA ⋆ R)) m :=
            sep_iff.mpr ⟨mS, mRest, huS, hdS, ⟨hSlNv, hDom⟩, hRest⟩
          framecalc using h2
        · intro st' Res allocRes' dRes' m' R' _ hpost
          unfold FmpzMpolyUnaryCapPost FmpzMpolyUnaryCapRest at hpost
          unfold FmpzMpolyBinCapPost FmpzMpolyBinCapRest
          simp only [hra, ↓reduceIte] at hpost ⊢; framecalc using hpost
        · intro st' allocRes' dRes' m' R' _ hfail
          unfold FmpzMpolyUnaryCapFail FmpzMpolyUnaryCapRest at hfail
          unfold FmpzMpolyBinCapFail FmpzMpolyBinCapRest
          simp only [hra, ↓reduceIte] at hfail ⊢; framecalc using hfail
      · unfold FmpzMpolyBinCapPre at hm; simp only [hra, hrb, hab, ↓reduceIte] at hm
        have h1 : (WithDom (FmpzMpolySlotCap resPtr allocRes) dRes ⋆
            (WithDom (FmpzMpolyAtCap st aPtr A allocA) dA ⋆
             WithDom (FmpzMpolyAtCap st bPtr B allocB) dB ⋆ R)) m := by framecalc using hm
        rcases sep_iff.mp h1 with ⟨mS, mRest, huS, hdS, ⟨hSl, hDom⟩, hRest⟩
        obtain ⟨nvRes, hSlNv⟩ := fmpzMpolySlotCap_to_nv hSl
        refine ⟨nvRes, fun s => WithDom (FmpzMpolyAtCap s bPtr B allocB) dB, ?_, ?_, ?_⟩
        · unfold FmpzMpolyUnaryCapPre; simp only [hra, ↓reduceIte]
          have h2 : (WithDom (FmpzMpolySlotCapNv resPtr nvRes allocRes) dRes ⋆
              (WithDom (FmpzMpolyAtCap st aPtr A allocA) dA ⋆
               WithDom (FmpzMpolyAtCap st bPtr B allocB) dB ⋆ R)) m :=
            sep_iff.mpr ⟨mS, mRest, huS, hdS, ⟨hSlNv, hDom⟩, hRest⟩
          framecalc using h2
        · intro st' Res allocRes' dRes' m' R' hExt hpost
          unfold FmpzMpolyUnaryCapPost FmpzMpolyUnaryCapRest at hpost
          unfold FmpzMpolyBinCapPost FmpzMpolyBinCapRest
          simp only [hra, hrb, hab, ↓reduceIte] at hpost ⊢
          have h2 := withDom_mono_pred (fun _ ha => FmpzMpolyAtCap.mono hExt ha)
            (by framecalc using hpost :
              (WithDom (FmpzMpolyAtCap st bPtr B allocB) dB ⋆
               (WithDom (FmpzMpolyAtCap st' resPtr Res allocRes') dRes' ⋆
                WithDom (FmpzMpolyAtCap st' aPtr A allocA) dA ⋆ R')) m')
          framecalc using h2
        · intro st' allocRes' dRes' m' R' hExt hfail
          unfold FmpzMpolyUnaryCapFail FmpzMpolyUnaryCapRest at hfail
          unfold FmpzMpolyBinCapFail FmpzMpolyBinCapRest
          simp only [hra, hrb, hab, ↓reduceIte] at hfail ⊢
          have h2 := withDom_mono_pred (fun _ ha => FmpzMpolyAtCap.mono hExt ha)
            (by framecalc using hfail :
              (WithDom (FmpzMpolyAtCap st bPtr B allocB) dB ⋆
               (WithDom (FmpzMpolySlotCap resPtr allocRes') dRes' ⋆
                WithDom (FmpzMpolyAtCap st' aPtr A allocA) dA ⋆ R')) m')
          framecalc using h2

theorem fmpzMpolyBinCapPre_to_unary_b {st : PoolState} {resPtr aPtr bPtr : BitVec 64}
    {A B : FmpzMpoly} {allocRes allocA allocB : Nat} {dRes dA dB : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (FmpzMpolyBinCapPre st resPtr aPtr bPtr A B allocRes allocA allocB dRes dA dB ⋆ R) m) :
    ∃ (nvRes allocB' : Nat) (dB' : BitVec 64 → Prop) (F : PoolState → Mem 64 → Prop),
      (FmpzMpolyUnaryCapPre st resPtr bPtr B nvRes allocRes allocB' dRes dB' ⋆ F st ⋆ R) m ∧
      (∀ (st' : PoolState) (Res : FmpzMpoly) (allocRes' : Nat) (dRes' : BitVec 64 → Prop)
          (m' : Mem 64) (R' : Mem 64 → Prop), st.Extends st' →
        (FmpzMpolyUnaryCapPost st' resPtr bPtr B Res allocRes' allocB' dRes' dB' ⋆ F st ⋆ R') m' →
        (FmpzMpolyBinCapPost st' resPtr aPtr bPtr A B Res allocRes' allocA allocB dRes' dA dB ⋆
          R') m') ∧
      (∀ (st' : PoolState) (allocRes' : Nat) (dRes' : BitVec 64 → Prop)
          (m' : Mem 64) (R' : Mem 64 → Prop), st.Extends st' →
        (FmpzMpolyUnaryCapFail st' resPtr bPtr B allocRes' allocB' dRes' dB' ⋆ F st ⋆ R') m' →
        (FmpzMpolyBinCapFail st' resPtr aPtr bPtr A B allocRes' allocA allocB dRes' dA dB ⋆
          R') m') := by
  by_cases hra : resPtr = aPtr
  · subst hra
    by_cases hrb : resPtr = bPtr
    · subst hrb; unfold FmpzMpolyBinCapPre at hm; simp only [↓reduceIte] at hm
      rcases sep_iff.mp hm with ⟨m1, m2, hu, hd, ⟨hAB, hAt⟩, hr⟩
      rw [hAB] at hAt
      refine ⟨B.nvars, allocB, dB, fun _ => emp, ?_, ?_, ?_⟩
      · unfold FmpzMpolyUnaryCapPre; simp only [↓reduceIte]
        have h1 : ((fun m0 =>
              True ∧ WithDom (FmpzMpolyAtCap st resPtr B allocRes) dRes m0) ⋆ R) m :=
          sep_iff.mpr ⟨m1, m2, hu, hd, ⟨trivial, hAt⟩, hr⟩
        have h2 : ((fun m0 => True ∧ WithDom (FmpzMpolyAtCap st resPtr B allocRes) dRes m0) ⋆
            emp ⋆ R) m := by
          rw [sep_emp]; exact h1
        exact h2
      · intro st' Res allocRes' dRes' m' R' _ hpost
        unfold FmpzMpolyUnaryCapPost FmpzMpolyUnaryCapRest at hpost
        unfold FmpzMpolyBinCapPost FmpzMpolyBinCapRest
        simp only [↓reduceIte] at hpost ⊢; framecalc using hpost
      · intro st' allocRes' dRes' m' R' _ hfail
        unfold FmpzMpolyUnaryCapFail FmpzMpolyUnaryCapRest at hfail
        unfold FmpzMpolyBinCapFail FmpzMpolyBinCapRest
        simp only [↓reduceIte] at hfail ⊢; framecalc using hfail
    · unfold FmpzMpolyBinCapPre at hm; simp only [hrb, ↓reduceIte] at hm
      refine ⟨A.nvars, allocB, dB, fun _ => emp, ?_, ?_, ?_⟩
      · unfold FmpzMpolyUnaryCapPre; simp only [hrb, ↓reduceIte]
        have h1 := withDom_mono_pred (fun _ ha => fmpzMpolyAtCap_to_slotCapNv ha)
          (by framecalc using hm :
            (WithDom (FmpzMpolyAtCap st resPtr A allocRes) dRes ⋆
             (WithDom (FmpzMpolyAtCap st bPtr B allocB) dB ⋆ R)) m)
        framecalc using h1
      · intro st' Res allocRes' dRes' m' R' _ hpost
        unfold FmpzMpolyUnaryCapPost FmpzMpolyUnaryCapRest at hpost
        unfold FmpzMpolyBinCapPost FmpzMpolyBinCapRest
        simp only [hrb, ↓reduceIte] at hpost ⊢; framecalc using hpost
      · intro st' allocRes' dRes' m' R' _ hfail
        unfold FmpzMpolyUnaryCapFail FmpzMpolyUnaryCapRest at hfail
        unfold FmpzMpolyBinCapFail FmpzMpolyBinCapRest
        simp only [hrb, ↓reduceIte] at hfail ⊢; framecalc using hfail
  · by_cases hrb : resPtr = bPtr
    · subst hrb; unfold FmpzMpolyBinCapPre at hm; simp only [hra, ↓reduceIte] at hm
      refine ⟨B.nvars, allocB, dB, fun s => WithDom (FmpzMpolyAtCap s aPtr A allocA) dA, ?_, ?_, ?_⟩
      · unfold FmpzMpolyUnaryCapPre; simp only [↓reduceIte]
        have h1 : (WithDom (FmpzMpolyAtCap st resPtr B allocRes) dRes ⋆
            (WithDom (FmpzMpolyAtCap st aPtr A allocA) dA ⋆ R)) m := by framecalc using hm
        have h2 : ((fun m0 => True ∧ WithDom (FmpzMpolyAtCap st resPtr B allocRes) dRes m0) ⋆
            (WithDom (FmpzMpolyAtCap st aPtr A allocA) dA ⋆ R)) m :=
          sep_mono (fun _ ha => ⟨trivial, ha⟩) h1
        rw [← sep_assoc] at h2; exact h2
      · intro st' Res allocRes' dRes' m' R' hExt hpost
        unfold FmpzMpolyUnaryCapPost FmpzMpolyUnaryCapRest at hpost
        unfold FmpzMpolyBinCapPost FmpzMpolyBinCapRest
        simp only [hra, ↓reduceIte] at hpost ⊢
        have h1 := withDom_mono_pred (fun _ ha => FmpzMpolyAtCap.mono hExt ha)
          (by framecalc using hpost :
            (WithDom (FmpzMpolyAtCap st aPtr A allocA) dA ⋆
             (WithDom (FmpzMpolyAtCap st' resPtr Res allocRes') dRes' ⋆ R')) m')
        framecalc using h1
      · intro st' allocRes' dRes' m' R' hExt hfail
        unfold FmpzMpolyUnaryCapFail FmpzMpolyUnaryCapRest at hfail
        unfold FmpzMpolyBinCapFail FmpzMpolyBinCapRest
        simp only [hra, ↓reduceIte] at hfail ⊢
        have h1 := withDom_mono_pred (fun _ ha => FmpzMpolyAtCap.mono hExt ha)
          (by framecalc using hfail :
            (WithDom (FmpzMpolyAtCap st aPtr A allocA) dA ⋆
             (WithDom (FmpzMpolySlotCap resPtr allocRes') dRes' ⋆ R')) m')
        framecalc using h1
    · by_cases hab : aPtr = bPtr
      · subst hab; unfold FmpzMpolyBinCapPre at hm; simp only [hra, ↓reduceIte] at hm
        rcases sep_iff.mp hm with ⟨m1, m2, hu, hd, ⟨hAB, hpre⟩, hr⟩
        have h1 : (WithDom (FmpzMpolySlotCap resPtr allocRes) dRes ⋆
            (WithDom (FmpzMpolyAtCap st aPtr A allocA) dA ⋆ R)) m := by
          have h := sep_iff.mpr ⟨m1, m2, hu, hd, hpre, hr⟩; framecalc using h
        rcases sep_iff.mp h1 with ⟨mS, mRest, huS, hdS, ⟨hSl, hDom⟩, hRest⟩
        obtain ⟨nvRes, hSlNv⟩ := fmpzMpolySlotCap_to_nv hSl
        refine ⟨nvRes, allocA, dA, fun _ => emp, ?_, ?_, ?_⟩
        · unfold FmpzMpolyUnaryCapPre; simp only [hra, ↓reduceIte]
          rw [← hAB]
          have h2 : (WithDom (FmpzMpolySlotCapNv resPtr nvRes allocRes) dRes ⋆
              (WithDom (FmpzMpolyAtCap st aPtr A allocA) dA ⋆ R)) m :=
            sep_iff.mpr ⟨mS, mRest, huS, hdS, ⟨hSlNv, hDom⟩, hRest⟩
          framecalc using h2
        · intro st' Res allocRes' dRes' m' R' _ hpost
          unfold FmpzMpolyUnaryCapPost FmpzMpolyUnaryCapRest at hpost
          unfold FmpzMpolyBinCapPost FmpzMpolyBinCapRest
          simp only [hra, ↓reduceIte] at hpost ⊢
          rw [← hAB] at hpost; framecalc using hpost
        · intro st' allocRes' dRes' m' R' _ hfail
          unfold FmpzMpolyUnaryCapFail FmpzMpolyUnaryCapRest at hfail
          unfold FmpzMpolyBinCapFail FmpzMpolyBinCapRest
          simp only [hra, ↓reduceIte] at hfail ⊢
          rw [← hAB] at hfail; framecalc using hfail
      · unfold FmpzMpolyBinCapPre at hm; simp only [hra, hrb, hab, ↓reduceIte] at hm
        have h1 : (WithDom (FmpzMpolySlotCap resPtr allocRes) dRes ⋆
            (WithDom (FmpzMpolyAtCap st aPtr A allocA) dA ⋆
             WithDom (FmpzMpolyAtCap st bPtr B allocB) dB ⋆ R)) m := by framecalc using hm
        rcases sep_iff.mp h1 with ⟨mS, mRest, huS, hdS, ⟨hSl, hDom⟩, hRest⟩
        obtain ⟨nvRes, hSlNv⟩ := fmpzMpolySlotCap_to_nv hSl
        refine ⟨nvRes, allocB, dB, fun s => WithDom (FmpzMpolyAtCap s aPtr A allocA) dA, ?_, ?_, ?_⟩
        · unfold FmpzMpolyUnaryCapPre; simp only [hrb, ↓reduceIte]
          have h2 : (WithDom (FmpzMpolySlotCapNv resPtr nvRes allocRes) dRes ⋆
              (WithDom (FmpzMpolyAtCap st aPtr A allocA) dA ⋆
               WithDom (FmpzMpolyAtCap st bPtr B allocB) dB ⋆ R)) m :=
            sep_iff.mpr ⟨mS, mRest, huS, hdS, ⟨hSlNv, hDom⟩, hRest⟩
          framecalc using h2
        · intro st' Res allocRes' dRes' m' R' hExt hpost
          unfold FmpzMpolyUnaryCapPost FmpzMpolyUnaryCapRest at hpost
          unfold FmpzMpolyBinCapPost FmpzMpolyBinCapRest
          simp only [hra, hrb, hab, ↓reduceIte] at hpost ⊢
          have h2 := withDom_mono_pred (fun _ ha => FmpzMpolyAtCap.mono hExt ha)
            (by framecalc using hpost :
              (WithDom (FmpzMpolyAtCap st aPtr A allocA) dA ⋆
               (WithDom (FmpzMpolyAtCap st' resPtr Res allocRes') dRes' ⋆
                WithDom (FmpzMpolyAtCap st' bPtr B allocB) dB ⋆ R')) m')
          framecalc using h2
        · intro st' allocRes' dRes' m' R' hExt hfail
          unfold FmpzMpolyUnaryCapFail FmpzMpolyUnaryCapRest at hfail
          unfold FmpzMpolyBinCapFail FmpzMpolyBinCapRest
          simp only [hra, hrb, hab, ↓reduceIte] at hfail ⊢
          have h2 := withDom_mono_pred (fun _ ha => FmpzMpolyAtCap.mono hExt ha)
            (by framecalc using hfail :
              (WithDom (FmpzMpolyAtCap st aPtr A allocA) dA ⋆
               (WithDom (FmpzMpolySlotCap resPtr allocRes') dRes' ⋆
                WithDom (FmpzMpolyAtCap st' bPtr B allocB) dB ⋆ R')) m')
          framecalc using h2

theorem fmpzMpolyBinCapPre_extract_res {st : PoolState} {resPtr aPtr bPtr : BitVec 64}
    {A B : FmpzMpoly} {allocRes allocA allocB : Nat} {dRes dA dB : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (FmpzMpolyBinCapPre st resPtr aPtr bPtr A B allocRes allocA allocB dRes dA dB ⋆ R) m) :
    ∃ nvRes : Nat,
      (WithDom (FmpzMpolySlotCapNv resPtr nvRes allocRes) dRes ⋆
       FmpzMpolyBinCapRest st resPtr aPtr bPtr A B allocA allocB dA dB ⋆ R) m := by
  unfold FmpzMpolyBinCapPre at hm; unfold FmpzMpolyBinCapRest
  by_cases hra : resPtr = aPtr
  · subst hra
    by_cases hrb : resPtr = bPtr
    · subst hrb; simp only [↓reduceIte] at hm ⊢
      rcases sep_iff.mp hm with ⟨m1, m2, hu, hd, ⟨_, hAt⟩, hr⟩
      have h1 := withDom_mono_pred (fun _ ha => fmpzMpolyAtCap_to_slotCapNv ha)
        (sep_iff.mpr ⟨m1, m2, hu, hd, hAt, hr⟩)
      exact ⟨A.nvars, by framecalc using h1⟩
    · simp only [hrb, ↓reduceIte] at hm ⊢
      have h1 := withDom_mono_pred (fun _ ha => fmpzMpolyAtCap_to_slotCapNv ha)
        (by framecalc using hm :
          (WithDom (FmpzMpolyAtCap st resPtr A allocRes) dRes ⋆
           (WithDom (FmpzMpolyAtCap st bPtr B allocB) dB ⋆ R)) m)
      exact ⟨A.nvars, by framecalc using h1⟩
  · by_cases hrb : resPtr = bPtr
    · subst hrb; simp only [hra, ↓reduceIte] at hm ⊢
      have h1 := withDom_mono_pred (fun _ ha => fmpzMpolyAtCap_to_slotCapNv ha)
        (by framecalc using hm :
          (WithDom (FmpzMpolyAtCap st resPtr B allocRes) dRes ⋆
           (WithDom (FmpzMpolyAtCap st aPtr A allocA) dA ⋆ R)) m)
      exact ⟨B.nvars, by framecalc using h1⟩
    · by_cases hab : aPtr = bPtr
      · subst hab; simp only [hra, ↓reduceIte] at hm ⊢
        rcases sep_iff.mp hm with ⟨m1, m2, hu, hd, ⟨_, hpre⟩, hr⟩
        have h1 : (WithDom (FmpzMpolySlotCap resPtr allocRes) dRes ⋆
            (WithDom (FmpzMpolyAtCap st aPtr A allocA) dA ⋆ R)) m := by
          have h := sep_iff.mpr ⟨m1, m2, hu, hd, hpre, hr⟩; framecalc using h
        rcases sep_iff.mp h1 with ⟨mS, mRest, huS, hdS, ⟨hSl, hDom⟩, hRest⟩
        obtain ⟨nvRes, hSlNv⟩ := fmpzMpolySlotCap_to_nv hSl
        exact ⟨nvRes, by
          have h2 : (WithDom (FmpzMpolySlotCapNv resPtr nvRes allocRes) dRes ⋆
              (WithDom (FmpzMpolyAtCap st aPtr A allocA) dA ⋆ R)) m :=
            sep_iff.mpr ⟨mS, mRest, huS, hdS, ⟨hSlNv, hDom⟩, hRest⟩
          framecalc using h2⟩
      · simp only [hra, hrb, hab, ↓reduceIte] at hm ⊢
        have h1 : (WithDom (FmpzMpolySlotCap resPtr allocRes) dRes ⋆
            (WithDom (FmpzMpolyAtCap st aPtr A allocA) dA ⋆
             WithDom (FmpzMpolyAtCap st bPtr B allocB) dB ⋆ R)) m := by framecalc using hm
        rcases sep_iff.mp h1 with ⟨mS, mRest, huS, hdS, ⟨hSl, hDom⟩, hRest⟩
        obtain ⟨nvRes, hSlNv⟩ := fmpzMpolySlotCap_to_nv hSl
        exact ⟨nvRes, by
          have h2 : (WithDom (FmpzMpolySlotCapNv resPtr nvRes allocRes) dRes ⋆
              (WithDom (FmpzMpolyAtCap st aPtr A allocA) dA ⋆
               WithDom (FmpzMpolyAtCap st bPtr B allocB) dB ⋆ R)) m :=
            sep_iff.mpr ⟨mS, mRest, huS, hdS, ⟨hSlNv, hDom⟩, hRest⟩
          framecalc using h2⟩

theorem fmpzMpolyBinCapPre_to_fail {st : PoolState} {resPtr aPtr bPtr : BitVec 64}
    {A B : FmpzMpoly} {allocRes allocA allocB : Nat} {dRes dA dB : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (FmpzMpolyBinCapPre st resPtr aPtr bPtr A B allocRes allocA allocB dRes dA dB ⋆ R) m) :
    (FmpzMpolyBinCapFail st resPtr aPtr bPtr A B allocRes allocA allocB dRes dA dB ⋆ R) m := by
  obtain ⟨nvRes, h1⟩ := fmpzMpolyBinCapPre_extract_res hm
  unfold FmpzMpolyBinCapFail
  have h2 := withDom_mono_pred (fun _ h => fmpzMpolySlotCapNv_to_slotCap h)
    (by framecalc using h1 : (WithDom (FmpzMpolySlotCapNv resPtr nvRes allocRes) dRes ⋆
      (FmpzMpolyBinCapRest st resPtr aPtr bPtr A B allocA allocB dA dB ⋆ R)) m)
  framecalc using h2

/-- Read-only view of `FmpzMpolyBinCapPre`: separates `a` (always) and `b` (either equal to `a`
with `A = B`, or disjoint from `a`), preserving the full `BinCapPre` as a repack closure. -/
theorem fmpzMpolyBinCapPre_view_ab {st : PoolState} {resPtr aPtr bPtr : BitVec 64}
    {A B : FmpzMpoly} {allocRes allocA allocB : Nat} {dRes dA dB : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (FmpzMpolyBinCapPre st resPtr aPtr bPtr A B allocRes allocA allocB dRes dA dB ⋆ R) m) :
    (aPtr = bPtr ∧ A = B ∧ ∃ (allocA' : Nat) (dA' : BitVec 64 → Prop) (F : Mem 64 → Prop),
      (WithDom (FmpzMpolyAtCap st aPtr A allocA') dA' ⋆ F ⋆ R) m ∧
      ∀ (m' : Mem 64) (R' : Mem 64 → Prop),
        (WithDom (FmpzMpolyAtCap st aPtr A allocA') dA' ⋆ F ⋆ R') m' →
        (FmpzMpolyBinCapPre st resPtr aPtr bPtr A B allocRes allocA allocB dRes dA dB ⋆ R') m') ∨
    (aPtr ≠ bPtr ∧ ∃ (allocA' allocB' : Nat) (dA' dB' : BitVec 64 → Prop) (F : Mem 64 → Prop),
      (WithDom (FmpzMpolyAtCap st aPtr A allocA') dA' ⋆
       WithDom (FmpzMpolyAtCap st bPtr B allocB') dB' ⋆ F ⋆ R) m ∧
      ∀ (m' : Mem 64) (R' : Mem 64 → Prop),
        (WithDom (FmpzMpolyAtCap st aPtr A allocA') dA' ⋆
         WithDom (FmpzMpolyAtCap st bPtr B allocB') dB' ⋆ F ⋆ R') m' →
        (FmpzMpolyBinCapPre st resPtr aPtr bPtr A B allocRes allocA allocB dRes dA dB ⋆ R') m') :=
          by
  by_cases hab : aPtr = bPtr
  · subst hab; left
    by_cases hra : resPtr = aPtr
    · subst hra; unfold FmpzMpolyBinCapPre at hm; simp only [↓reduceIte] at hm
      rcases sep_iff.mp hm with ⟨m1, m2, hu, hd, ⟨hAB, hAt⟩, hr⟩
      refine ⟨rfl, hAB, allocRes, dRes, emp, ?_, ?_⟩
      · have h1 := sep_iff.mpr ⟨m1, m2, hu, hd, hAt, hr⟩; framecalc using h1
      · intro m' R' hm'
        unfold FmpzMpolyBinCapPre; simp only [↓reduceIte]
        have h1 : (WithDom (FmpzMpolyAtCap st resPtr A allocRes) dRes ⋆ R') m' := by
          framecalc using hm'
        exact sep_mono (fun _ ha => ⟨hAB, ha⟩) h1
    · unfold FmpzMpolyBinCapPre at hm; simp only [hra, ↓reduceIte] at hm
      rcases sep_iff.mp hm with ⟨m1, m2, hu, hd, ⟨hAB, hpre⟩, hr⟩
      refine ⟨rfl, hAB, allocA, dA, WithDom (FmpzMpolySlotCap resPtr allocRes) dRes, ?_, ?_⟩
      · have h1 := sep_iff.mpr ⟨m1, m2, hu, hd, hpre, hr⟩; framecalc using h1
      · intro m' R' hm'
        unfold FmpzMpolyBinCapPre; simp only [hra, ↓reduceIte]
        have h1 : ((WithDom (FmpzMpolySlotCap resPtr allocRes) dRes ⋆
            WithDom (FmpzMpolyAtCap st aPtr A allocA) dA) ⋆ R') m' := by framecalc using hm'
        exact sep_mono (fun _ hp => ⟨hAB, hp⟩) h1
  · right
    by_cases hra : resPtr = aPtr
    · subst hra; unfold FmpzMpolyBinCapPre at hm; simp only [hab, ↓reduceIte] at hm
      refine ⟨hab, allocRes, allocB, dRes, dB, emp, by framecalc using hm, ?_⟩
      intro m' R' hm'
      unfold FmpzMpolyBinCapPre; simp only [hab, ↓reduceIte]; framecalc using hm'
    · by_cases hrb : resPtr = bPtr
      · subst hrb; unfold FmpzMpolyBinCapPre at hm; simp only [hra, ↓reduceIte] at hm
        refine ⟨hab, allocA, allocRes, dA, dRes, emp, by framecalc using hm, ?_⟩
        intro m' R' hm'
        unfold FmpzMpolyBinCapPre; simp only [hra, ↓reduceIte]; framecalc using hm'
      · unfold FmpzMpolyBinCapPre at hm; simp only [hra, hrb, hab, ↓reduceIte] at hm
        refine ⟨hab, allocA, allocB, dA, dB, WithDom (FmpzMpolySlotCap resPtr allocRes) dRes,
          by framecalc using hm, ?_⟩
        intro m' R' hm'
        unfold FmpzMpolyBinCapPre; simp only [hra, hrb, hab, ↓reduceIte]; framecalc using hm'

/-- Steal a freshly allocated arena temporary `tmpPtr` (holding canonical `Res`) into `resPtr`
via the 5 header stores `res->coeffs = tmp->coeffs; ... res->nvars = nv;`, retiring `tmp`'s
40-byte header, `dDead`, and `res`'s old `coeffs`/`exps` arrays into `ar'`. -/
theorem fmpzMpolyBinCap_steal_tmp {arena resPtr aPtr bPtr tmpPtr : BitVec 64}
    {st' : PoolState} {ar arF : ArenaState} {A B Res : FmpzMpoly}
    {nvRes allocRes allocA allocB allocT : Nat}
    {dRes dA dB dTmp dDead : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hwfF : arF.Wf) (hExtF : ar.clearRetired.Extends arF)
    (hConsF : ar.clearRetired.Conserves arF (fun _ => False) (fun k => dTmp k ∨ dDead k))
    (hm : (FlintArenaAt arena arF ⋆ MemDom ar.retired ⋆ MemDom dDead ⋆
      WithDom (FmpzMpolyAtCap st' tmpPtr Res allocT) dTmp ⋆
      WithDom (FmpzMpolySlotCapNv resPtr nvRes allocRes) dRes ⋆
      FmpzMpolyBinCapRest st' resPtr aPtr bPtr A B allocA allocB dA dB ⋆ R) m) :
    ∃ (cT eT : BitVec 64) (ar' : ArenaState) (dRes' : BitVec 64 → Prop),
      let m1 := storeMem m i64 resPtr cT
      let m2 := storeMem m1 i64 (resPtr + 8#64) eT
      let m3 := storeMem m2 i64 (resPtr + 16#64) (BitVec.ofNat 64 Res.terms.length)
      let m4 := storeMem m3 i64 (resPtr + 24#64) (BitVec.ofNat 64 allocT)
      let m5 := storeMem m4 i64 (resPtr + 32#64) (BitVec.ofNat 64 Res.nvars)
      loadVal m i64 tmpPtr = some cT ∧
      loadVal m1 i64 (tmpPtr + 8#64) = some eT ∧
      loadVal m2 i64 (tmpPtr + 16#64) = some (BitVec.ofNat 64 Res.terms.length) ∧
      loadVal m3 i64 (tmpPtr + 24#64) = some (BitVec.ofNat 64 allocT) ∧
      loadVal m4 i64 (tmpPtr + 32#64) = some (BitVec.ofNat 64 Res.nvars) ∧
      storeOk m i64 resPtr ∧ storeOk m1 i64 (resPtr + 8#64) ∧
      storeOk m2 i64 (resPtr + 16#64) ∧ storeOk m3 i64 (resPtr + 24#64) ∧
      storeOk m4 i64 (resPtr + 32#64) ∧
      ar'.Wf ∧ ar.Extends ar' ∧ ar.Conserves ar' dRes dRes' ∧
      (FlintArenaAt arena ar' ⋆
       FmpzMpolyBinCapPost st' resPtr aPtr bPtr A B Res allocT allocA allocB dRes' dA dB ⋆ R) m5 :=
         by
  have hcanT : mpolyIsCanonical Res := by
    have h : (WithDom (FmpzMpolyAtCap st' tmpPtr Res allocT) dTmp ⋆
        (FlintArenaAt arena arF ⋆ MemDom ar.retired ⋆ MemDom dDead ⋆
         WithDom (FmpzMpolySlotCapNv resPtr nvRes allocRes) dRes ⋆
         FmpzMpolyBinCapRest st' resPtr aPtr bPtr A B allocA allocB dA dB ⋆ R)) m := by
      framecalc using hm
    rcases sep_iff.mp h with ⟨_, _, _, _, ⟨ha, _⟩, _⟩; exact ha.1
  obtain ⟨cT, eT, hsT, cTailT, eTailT, _, hu32T, hnvTLt, hlenT, halT, hltT, hetT, _, hdenT,
      hDT, hflatT⟩ := fmpzMpolyRawAtCap_withDom_unpack (by
        have h : (WithDom (FmpzMpolyAtCap st' tmpPtr Res allocT) dTmp ⋆
            (FlintArenaAt arena arF ⋆ MemDom ar.retired ⋆ MemDom dDead ⋆
             WithDom (FmpzMpolySlotCapNv resPtr nvRes allocRes) dRes ⋆
             FmpzMpolyBinCapRest st' resPtr aPtr bPtr A B allocA allocB dA dB ⋆ R)) m := by
          framecalc using hm
        exact withDom_mono_pred (fun _ ha => ha.2) h)
  have hBufR : ∃ nR csR esR, csR.length = allocRes ∧
      (WithDom (FmpzMpolyBufAt resPtr nvRes nR csR esR) dRes ⋆
       (cell64 tmpPtr cT ⋆ cell64 (tmpPtr + 8#64) eT ⋆
        cell64 (tmpPtr + 16#64) (BitVec.ofNat 64 Res.terms.length) ⋆
        cell64 (tmpPtr + 24#64) (BitVec.ofNat 64 allocT) ⋆
        cell64 (tmpPtr + 32#64) (BitVec.ofNat 64 Res.nvars) ⋆
        array64 cT (hsT ++ cTailT) ⋆ array (t := i32) eT (mpolyEncodeExps Res.terms ++ eTailT) ⋆
        FlintArenaAt arena arF ⋆ MemDom ar.retired ⋆ MemDom dDead ⋆
        FmpzMpolyBinCapRest st' resPtr aPtr bPtr A B allocA allocB dA dB ⋆ R)) m := by
    have h : (WithDom (FmpzMpolySlotCapNv resPtr nvRes allocRes) dRes ⋆
        (cell64 tmpPtr cT ⋆ cell64 (tmpPtr + 8#64) eT ⋆
         cell64 (tmpPtr + 16#64) (BitVec.ofNat 64 Res.terms.length) ⋆
         cell64 (tmpPtr + 24#64) (BitVec.ofNat 64 allocT) ⋆
         cell64 (tmpPtr + 32#64) (BitVec.ofNat 64 Res.nvars) ⋆
         array64 cT (hsT ++ cTailT) ⋆ array (t := i32) eT (mpolyEncodeExps Res.terms ++ eTailT) ⋆
         FlintArenaAt arena arF ⋆ MemDom ar.retired ⋆ MemDom dDead ⋆
         FmpzMpolyBinCapRest st' resPtr aPtr bPtr A B allocA allocB dA dB ⋆ R)) m := by
      framecalc using hflatT
    rcases sep_iff.mp h with ⟨m1, m2, hu, hd, ⟨⟨nR, csR, esR, hlR, hbR⟩, hdR⟩, hr⟩
    exact ⟨nR, csR, esR, hlR, sep_iff.mpr ⟨m1, m2, hu, hd, ⟨hbR, hdR⟩, hr⟩⟩
  obtain ⟨nR, csR, esR, hcsRLen, hmBufR⟩ := hBufR
  obtain ⟨cR, eR, _, hcsRLt, _, hesRLen, hesRBytesLt, hDR, hflatAll⟩ :=
    fmpzMpolyBufAt_withDom_unpack hmBufR
  have hld0 : loadVal m i64 tmpPtr = some cT := loadVal_cell64 (by framecalc using hflatAll)
  obtain ⟨hs0, hm1⟩ := store_cell64 (m := m) cT
    (by framecalc using hflatAll : (cell64 resPtr cR ⋆ _) m)
  have hld1 : loadVal (storeMem m i64 resPtr cT) i64 (tmpPtr + 8#64) = some eT :=
    loadVal_cell64 (by framecalc using hm1)
  obtain ⟨hs1, hm2⟩ := store_cell64 (m := storeMem m i64 resPtr cT) eT
    (by framecalc using hm1 : (cell64 (resPtr + 8#64) eR ⋆ _) _)
  have hld2 : loadVal (storeMem (storeMem m i64 resPtr cT) i64 (resPtr + 8#64) eT)
      i64 (tmpPtr + 16#64) = some (BitVec.ofNat 64 Res.terms.length) :=
    loadVal_cell64 (by framecalc using hm2)
  obtain ⟨hs2, hm3⟩ :=
    store_cell64 (m := storeMem (storeMem m i64 resPtr cT) i64 (resPtr + 8#64) eT)
    (BitVec.ofNat 64 Res.terms.length)
    (by framecalc using hm2 : (cell64 (resPtr + 16#64) (BitVec.ofNat 64 nR) ⋆ _) _)
  have hld3 : loadVal (storeMem (storeMem (storeMem m i64 resPtr cT) i64 (resPtr + 8#64) eT)
      i64 (resPtr + 16#64) (BitVec.ofNat 64 Res.terms.length))
      i64 (tmpPtr + 24#64) = some (BitVec.ofNat 64 allocT) :=
    loadVal_cell64 (by framecalc using hm3)
  obtain ⟨hs3, hm4⟩ := store_cell64
    (m := storeMem (storeMem (storeMem m i64 resPtr cT) i64 (resPtr + 8#64) eT)
      i64 (resPtr + 16#64) (BitVec.ofNat 64 Res.terms.length))
    (BitVec.ofNat 64 allocT)
    (by framecalc using hm3 : (cell64 (resPtr + 24#64) (BitVec.ofNat 64 csR.length) ⋆ _) _)
  have hld4 :
    loadVal (storeMem (storeMem (storeMem (storeMem m i64 resPtr cT) i64 (resPtr + 8#64) eT)
      i64 (resPtr + 16#64) (BitVec.ofNat 64 Res.terms.length))
      i64 (resPtr + 24#64) (BitVec.ofNat 64 allocT))
      i64 (tmpPtr + 32#64) = some (BitVec.ofNat 64 Res.nvars) :=
    loadVal_cell64 (by framecalc using hm4)
  obtain ⟨hs4, hm5⟩ := store_cell64
    (m := storeMem (storeMem (storeMem (storeMem m i64 resPtr cT) i64 (resPtr + 8#64) eT)
      i64 (resPtr + 16#64) (BitVec.ofNat 64 Res.terms.length))
      i64 (resPtr + 24#64) (BitVec.ofNat 64 allocT))
    (BitVec.ofNat 64 Res.nvars)
    (by framecalc using hm4 : (cell64 (resPtr + 32#64) (BitVec.ofNat 64 nvRes) ⋆ _) _)
  let m5 := storeMem (storeMem (storeMem (storeMem (storeMem m i64 resPtr cT)
    i64 (resPtr + 8#64) eT) i64 (resPtr + 16#64) (BitVec.ofNat 64 Res.terms.length))
    i64 (resPtr + 24#64) (BitVec.ofNat 64 allocT)) i64 (resPtr + 32#64) (BitVec.ofNat 64 Res.nvars)
  have hm5' : (FlintArenaAt arena arF ⋆ MemDom ar.retired ⋆ MemDom dDead ⋆
      (cell64 tmpPtr cT ⋆ cell64 (tmpPtr + 8#64) eT ⋆
       cell64 (tmpPtr + 16#64) (BitVec.ofNat 64 Res.terms.length) ⋆
       cell64 (tmpPtr + 24#64) (BitVec.ofNat 64 allocT) ⋆
       cell64 (tmpPtr + 32#64) (BitVec.ofNat 64 Res.nvars)) ⋆
      array64 cR csR ⋆ array (t := i32) eR esR ⋆
      cell64 resPtr cT ⋆ cell64 (resPtr + 8#64) eT ⋆
      cell64 (resPtr + 16#64) (BitVec.ofNat 64 Res.terms.length) ⋆
      cell64 (resPtr + 24#64) (BitVec.ofNat 64 allocT) ⋆
      cell64 (resPtr + 32#64) (BitVec.ofNat 64 Res.nvars) ⋆
      array64 cT (hsT ++ cTailT) ⋆ array (t := i32) eT (mpolyEncodeExps Res.terms ++ eTailT) ⋆
      FmpzMpolyBinCapRest st' resPtr aPtr bPtr A B allocA allocB dA dB ⋆ R) m5 := by
    dsimp only [m5]; framecalc using hm5
  have hTmpReg : (region tmpPtr 40 ⋆
      (FlintArenaAt arena arF ⋆ MemDom ar.retired ⋆ MemDom dDead ⋆
       array64 cR csR ⋆ array (t := i32) eR esR ⋆
       cell64 resPtr cT ⋆ cell64 (resPtr + 8#64) eT ⋆
       cell64 (resPtr + 16#64) (BitVec.ofNat 64 Res.terms.length) ⋆
       cell64 (resPtr + 24#64) (BitVec.ofNat 64 allocT) ⋆
       cell64 (resPtr + 32#64) (BitVec.ofNat 64 Res.nvars) ⋆
       array64 cT (hsT ++ cTailT) ⋆ array (t := i32) eT (mpolyEncodeExps Res.terms ++ eTailT) ⋆
       FmpzMpolyBinCapRest st' resPtr aPtr bPtr A B allocA allocB dA dB ⋆ R)) m5 := by
    have hHdr0 : ((cell64 tmpPtr cT ⋆ cell64 (tmpPtr + 8#64) eT ⋆
        cell64 (tmpPtr + 16#64) (BitVec.ofNat 64 Res.terms.length) ⋆
        cell64 (tmpPtr + 24#64) (BitVec.ofNat 64 allocT) ⋆
        cell64 (tmpPtr + 32#64) (BitVec.ofNat 64 Res.nvars)) ⋆
        (FlintArenaAt arena arF ⋆ MemDom ar.retired ⋆ MemDom dDead ⋆
         array64 cR csR ⋆ array (t := i32) eR esR ⋆
         cell64 resPtr cT ⋆ cell64 (resPtr + 8#64) eT ⋆
         cell64 (resPtr + 16#64) (BitVec.ofNat 64 Res.terms.length) ⋆
         cell64 (resPtr + 24#64) (BitVec.ofNat 64 allocT) ⋆
         cell64 (resPtr + 32#64) (BitVec.ofNat 64 Res.nvars) ⋆
         array64 cT (hsT ++ cTailT) ⋆ array (t := i32) eT (mpolyEncodeExps Res.terms ++ eTailT) ⋆
         FmpzMpolyBinCapRest st' resPtr aPtr bPtr A B allocA allocB dA dB ⋆ R)) m5 := by
      framecalc using hm5'
    exact sep_mono (fun _ hh => fmpzMpolyHdr_to_region hh) hHdr0
  have hAbs0 := arena_absorb_memDom (by framecalc using hTmpReg :
    (FlintArenaAt arena arF ⋆ MemDom ar.retired ⋆ _) m5)
  have hAbs1 := arena_absorb_memDom (by framecalc using hAbs0 :
    (FlintArenaAt arena _ ⋆ MemDom dDead ⋆ _) m5)
  have hAbs2 := arena_absorb_region (by decide : 40 ≤ 2 ^ 64) (by framecalc using hAbs1 :
    (FlintArenaAt arena _ ⋆ region tmpPtr 40 ⋆ _) m5)
  have hAbs3 :=
    arena_absorb_array64 (by omega : 8 * csR.length ≤ 2 ^ 64) (by framecalc using hAbs2 :
    (FlintArenaAt arena _ ⋆ array64 cR csR ⋆ _) m5)
  have hAbs4 := arena_absorb_array32 (Nat.le_of_lt hesRBytesLt) (by framecalc using hAbs3 :
    (FlintArenaAt arena _ ⋆ array (t := i32) eR esR ⋆ _) m5)
  let ar' := ((((arF.retire ar.retired).retire dDead).retire (inRange tmpPtr 40)).retire
    (inRange cR (8 * csR.length))).retire (inRange eR (4 * esR.length))
  let dRes' : BitVec 64 → Prop :=
    fun k =>
      inRange resPtr 40 k ∨ inRange cT (8 * allocT) k ∨ inRange eT (4 * (allocT * Res.nvars)) k
  have hwf' : ar'.Wf :=
    ArenaState.Wf.retire (ArenaState.Wf.retire (ArenaState.Wf.retire
      (ArenaState.Wf.retire (ArenaState.Wf.retire hwfF))))
  have hExt' : ar.Extends ar' := by
    refine ⟨hExtF.1, hExtF.2.1, hExtF.2.2.1, fun k hk => ?_⟩
    dsimp only [ar', ArenaState.retire]; exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hk))))
  have hCons' : ar.Conserves ar' dRes dRes' := by
    intro k
    have hcF := hConsF k; have hdT := hDT k; have hdR := hDR k
    dsimp only [ar', dRes', ArenaState.clearRetired, ArenaState.retire, ArenaState.Delta] at hcF ⊢
    rw [hesRLen] at hdR ⊢
    grind
  have hpack : (WithDom (FmpzMpolyAtCap st' resPtr Res allocT) dRes' ⋆
      (FlintArenaAt arena ar' ⋆
       FmpzMpolyBinCapRest st' resPtr aPtr bPtr A B allocA allocB dA dB ⋆ R)) m5 :=
    fmpzMpolyAtCap_withDom_pack (p := resPtr) (cPtr := cT) (ePtr := eT)
      (hs := hsT) (cTail := cTailT) (eTail := eTailT) hcanT hu32T hnvTLt hlenT halT hltT hetT
      hdenT (fun _ => Iff.rfl) (by framecalc using hAbs4)
  refine ⟨cT, eT, ar', dRes', hld0, hld1, hld2, hld3, hld4, hs0, hs1, hs2, hs3, hs4,
    hwf', hExt', hCons', ?_⟩
  unfold FmpzMpolyBinCapPost; dsimp only [m5] at hpack; framecalc using hpack

/-! ## 2. `fmpz_mpoly_mul_term` (`27`) -/

private theorem mpolyMulTerm_zero_eq {A : FmpzMpoly} {c : Int} {e : MpolyExp}
    (hA : ∀ t ∈ A.terms, t.exp.length = A.nvars) (he : e.length = A.nvars)
    (h : A.terms = [] ∨ c = 0) :
    mpolyMulTermSpec A c e = mpolyZero A.nvars := by
  unfold mpolyMulTermSpec mpolyZero
  rcases h with hnil | hc0
  · rw [hnil]; rfl
  · symm; apply mpolyCombine_eq_canon
    · exact ⟨(fun _ hu => by cases hu), trivial⟩
    · intro u hu; simp only [List.mem_map] at hu; rcases hu with ⟨t, ht, rfl⟩
      dsimp only; rw [mpolyExpAdd_length _ _ (by rw [hA t ht, he]), hA t ht]
    · intro ex
      rw [mpolyTermsCoeffAt_nil]
      have h0 : ∀ ts : List MpolyTerm,
          mpolyTermsCoeffAt (ts.map fun t => ⟨t.coeff * 0, mpolyExpAdd t.exp e⟩) ex = 0 := by
        intro ts; induction ts with
        | nil => rfl
        | cons t rest ih =>
          rw [List.map_cons, mpolyTermsCoeffAt_cons]; dsimp only
          rw [Int.mul_zero, ih]; split <;> omega
      rw [hc0]; exact (h0 A.terms).symm

private theorem mpolyExpAdd_u32_of_map {a b : List (BitVec 32)}
    (hab : a.length = b.length)
    (hfit : ∀ k (hk : k < a.length), (a[k]'hk).toNat + (b[k]'(by omega)).toNat < 2 ^ 32) :
    ∀ x ∈ mpolyExpAdd (a.map BitVec.toNat) (b.map BitVec.toNat), x < 2 ^ 32 := by
  induction a generalizing b with
  | nil => intro x hx; cases b <;> simp [mpolyExpAdd] at hx
  | cons a0 ar ih =>
    cases b with
    | nil => simp at hab
    | cons b0 br =>
      simp only [List.map_cons, mpolyExpAdd, List.mem_cons]
      intro x hx
      rcases hx with rfl | hrest
      · exact hfit 0 (Nat.zero_lt_succ _)
      · exact ih (by simp at hab; exact hab) (fun k hk =>
            hfit (k + 1) (Nat.succ_lt_succ hk)) x hrest

private theorem mpolyExpAdd_map_ofNat32 : ∀ {a b : List (BitVec 32)},
    a.length = b.length →
    (mpolyExpAdd (a.map BitVec.toNat) (b.map BitVec.toNat)).map (BitVec.ofNat 32) =
      List.zipWith (· + ·) a b
  | [], [], _ => rfl
  | a0 :: ar, b0 :: br, hab => by
    rw [List.map_cons, List.map_cons, mpolyExpAdd, List.map_cons, List.zipWith_cons_cons,
      mpolyExpAdd_map_ofNat32 (by simp at hab; exact hab),
      show BitVec.ofNat 32 (a0.toNat + b0.toNat) = a0 + b0 from
        BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, BitVec.toNat_add])]

private theorem mul_term_reset_nv_zero {ctx pool arena resPtr aPtr expPtr cR eR : BitVec 64}
    {st : PoolState} {ar : ArenaState} {A : FmpzMpoly} {nvRes nR allocA : Nat}
    {csR : List (BitVec 64)} {esR : List (BitVec 32)} {expWs : List (BitVec 32)}
    {dRes dA : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hwfAr : ar.Wf) (hcsRLt : csR.length < 2 ^ 56) (hesRBytesLt : 4 * esR.length < 2 ^ 64)
    (hDR : ∀ k, dRes k ↔ inRange resPtr 40 k ∨ inRange cR (8 * csR.length) k ∨
      inRange eR (4 * esR.length) k)
    (hflatR : (cell64 resPtr cR ⋆ cell64 (resPtr + 8#64) eR ⋆
      cell64 (resPtr + 16#64) (BitVec.ofNat 64 nR) ⋆
      cell64 (resPtr + 24#64) (BitVec.ofNat 64 csR.length) ⋆
      cell64 (resPtr + 32#64) (BitVec.ofNat 64 nvRes) ⋆
      array64 cR csR ⋆ array (t := i32) eR esR ⋆
      (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆ FlintArenaAt arena ar ⋆
       WithDom (FmpzMpolyAtCap st aPtr A allocA) dA ⋆
       optExpArrayAt expPtr A.nvars expWs ⋆ R)) m) :
    let m1 := storeMem m i64 (resPtr + 32#64) (BitVec.ofNat 64 A.nvars)
    let mEnd := storeMem m1 i64 (resPtr + 24#64) 0#64
    storeOk m i64 (resPtr + 32#64) ∧ storeOk m1 i64 (resPtr + 24#64) ∧
    ∃ (ar1 : ArenaState) (dRes1 : BitVec 64 → Prop),
      ar1.Wf ∧ ar.Extends ar1 ∧ ar.Conserves ar1 dRes dRes1 ∧
      (∀ k, dRes1 k ↔ inRange resPtr 40 k ∨ inRange cR (8 * 0) k ∨ inRange eR (4 * 0) k) ∧
      (MpolyCtxPtrs ctx pool arena st ar1 ⋆
       cell64 resPtr cR ⋆ cell64 (resPtr + 8#64) eR ⋆
       cell64 (resPtr + 16#64) (BitVec.ofNat 64 nR) ⋆
       cell64 (resPtr + 24#64) 0#64 ⋆
       cell64 (resPtr + 32#64) (BitVec.ofNat 64 A.nvars) ⋆
       array64 cR [] ⋆ array (t := i32) eR [] ⋆
       WithDom (FmpzMpolyAtCap st aPtr A allocA) dA ⋆
       optExpArrayAt expPtr A.nvars expWs ⋆ R) mEnd := by
  obtain ⟨hs0, hmA⟩ := store_cell64 (m := m) (BitVec.ofNat 64 A.nvars)
    (by framecalc using hflatR : (cell64 (resPtr + 32#64) (BitVec.ofNat 64 nvRes) ⋆ _) m)
  let m1 := storeMem m i64 (resPtr + 32#64) (BitVec.ofNat 64 A.nvars)
  rw [show storeMem m i64 (resPtr + 32#64) (BitVec.ofNat 64 A.nvars) = m1 from rfl] at hmA
  obtain ⟨hs1, hmB⟩ := store_cell64 (m := m1) 0#64
    (by framecalc using hmA : (cell64 (resPtr + 24#64) (BitVec.ofNat 64 csR.length) ⋆ _) m1)
  let mEnd := storeMem m1 i64 (resPtr + 24#64) 0#64
  rw [show storeMem m1 i64 (resPtr + 24#64) 0#64 = mEnd from rfl] at hmB
  have hAbs1 := arena_absorb_array64 (by omega : 8 * csR.length ≤ 2 ^ 64)
    (by framecalc using hmB : (FlintArenaAt arena ar ⋆ array64 cR csR ⋆ _) mEnd)
  have hAbs2 := arena_absorb_array32 (Nat.le_of_lt hesRBytesLt)
    (by framecalc using hAbs1 : (FlintArenaAt arena _ ⋆ array (t := i32) eR esR ⋆ _) mEnd)
  let ar1 := (ar.retire (inRange cR (8 * csR.length))).retire (inRange eR (4 * esR.length))
  let dRes1 : BitVec 64 → Prop := inRange resPtr 40
  have hCtx1 := mpolyCtxPtrs_pack (by framecalc using hAbs2 :
    (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆
     FlintArenaAt arena ar1 ⋆ _) mEnd)
  have hcons1 : ar.Conserves ar1 dRes dRes1 := by
    intro k; have hd := hDR k
    dsimp only [ar1, dRes1, ArenaState.retire, ArenaState.Delta]
    simp only [Nat.sub_self, inRange_zero]; grind
  refine ⟨hs0, hs1, ar1, dRes1,
    ArenaState.Wf.retire (ArenaState.Wf.retire hwfAr),
    ArenaState.Extends.trans (ArenaState.Extends.retire _ _) (ArenaState.Extends.retire _ _),
    hcons1, fun k => by simp [dRes1, inRange_zero], ?_⟩
  rw [array64_nil, array_nil]; dsimp only [mEnd, m1] at hCtx1; framecalc using hCtx1

private theorem mul_term_reset_nv_nz {ctx pool arena resPtr aPtr expPtr cR eR : BitVec 64}
    {st : PoolState} {ar : ArenaState} {A : FmpzMpoly} {nvRes nR allocA : Nat}
    {csR : List (BitVec 64)} {esR : List (BitVec 32)} {expWs : List (BitVec 32)}
    {dRes dA : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hwfAr : ar.Wf) (hnvALt : A.nvars < 2 ^ 64) (hcsRLt : csR.length < 2 ^ 56)
    (hesRBytesLt : 4 * esR.length < 2 ^ 64)
    (hDR : ∀ k, dRes k ↔ inRange resPtr 40 k ∨ inRange cR (8 * csR.length) k ∨
      inRange eR (4 * esR.length) k)
    (hflatR : (cell64 resPtr cR ⋆ cell64 (resPtr + 8#64) eR ⋆
      cell64 (resPtr + 16#64) (BitVec.ofNat 64 nR) ⋆
      cell64 (resPtr + 24#64) (BitVec.ofNat 64 csR.length) ⋆
      cell64 (resPtr + 32#64) (BitVec.ofNat 64 nvRes) ⋆
      array64 cR csR ⋆ array (t := i32) eR esR ⋆
      (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆ FlintArenaAt arena ar ⋆
       WithDom (FmpzMpolyAtCap st aPtr A allocA) dA ⋆
       optExpArrayAt expPtr A.nvars expWs ⋆ R)) m) :
    let m1 := storeMem m i64 (resPtr + 32#64) (BitVec.ofNat 64 A.nvars)
    let m2 := storeMem m1 i64 (resPtr + 24#64) 0#64
    let mEnd := storeMem m2 i64 (resPtr + 16#64) 0#64
    storeOk m i64 (resPtr + 32#64) ∧ storeOk m1 i64 (resPtr + 24#64) ∧
    storeOk m2 i64 (resPtr + 16#64) ∧
    ∃ (ar1 : ArenaState) (dRes1 : BitVec 64 → Prop),
      ar1.Wf ∧ ar.Extends ar1 ∧ ar.Conserves ar1 dRes dRes1 ∧
      (MpolyCtxPtrs ctx pool arena st ar1 ⋆
       WithDom (FmpzMpolyBufAt resPtr A.nvars 0 [] []) dRes1 ⋆
       WithDom (FmpzMpolyAtCap st aPtr A allocA) dA ⋆
       optExpArrayAt expPtr A.nvars expWs ⋆ R) mEnd := by
  obtain ⟨hs0, hmA⟩ := store_cell64 (m := m) (BitVec.ofNat 64 A.nvars)
    (by framecalc using hflatR : (cell64 (resPtr + 32#64) (BitVec.ofNat 64 nvRes) ⋆ _) m)
  let m1 := storeMem m i64 (resPtr + 32#64) (BitVec.ofNat 64 A.nvars)
  rw [show storeMem m i64 (resPtr + 32#64) (BitVec.ofNat 64 A.nvars) = m1 from rfl] at hmA
  obtain ⟨hs1, hmB⟩ := store_cell64 (m := m1) 0#64
    (by framecalc using hmA : (cell64 (resPtr + 24#64) (BitVec.ofNat 64 csR.length) ⋆ _) m1)
  let m2 := storeMem m1 i64 (resPtr + 24#64) 0#64
  rw [show storeMem m1 i64 (resPtr + 24#64) 0#64 = m2 from rfl] at hmB
  obtain ⟨hs2, hmC⟩ := store_cell64 (m := m2) 0#64
    (by framecalc using hmB : (cell64 (resPtr + 16#64) (BitVec.ofNat 64 nR) ⋆ _) m2)
  let mEnd := storeMem m2 i64 (resPtr + 16#64) 0#64
  rw [show storeMem m2 i64 (resPtr + 16#64) 0#64 = mEnd from rfl] at hmC
  have hAbs1 := arena_absorb_array64 (by omega : 8 * csR.length ≤ 2 ^ 64)
    (by framecalc using hmC : (FlintArenaAt arena ar ⋆ array64 cR csR ⋆ _) mEnd)
  have hAbs2 := arena_absorb_array32 (Nat.le_of_lt hesRBytesLt)
    (by framecalc using hAbs1 : (FlintArenaAt arena _ ⋆ array (t := i32) eR esR ⋆ _) mEnd)
  let ar1 := (ar.retire (inRange cR (8 * csR.length))).retire (inRange eR (4 * esR.length))
  let dRes1 : BitVec 64 → Prop := inRange resPtr 40
  have hCtx1 := mpolyCtxPtrs_pack (by framecalc using hAbs2 :
    (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆
     FlintArenaAt arena ar1 ⋆ _) mEnd)
  have hpack1 : (WithDom (FmpzMpolyBufAt resPtr A.nvars 0 [] []) dRes1 ⋆
      (MpolyCtxPtrs ctx pool arena st ar1 ⋆ WithDom (FmpzMpolyAtCap st aPtr A allocA) dA ⋆
       optExpArrayAt expPtr A.nvars expWs ⋆ R)) mEnd := by
    refine fmpzMpolyBufAt_withDom_pack (p := resPtr) (cPtr := cR) (ePtr := eR)
      (nv := A.nvars) (n := 0) (cs := []) (es := []) (D := dRes1)
      (Nat.le_refl 0) (by decide) hnvALt (by simp) (fun k => by simp [dRes1, inRange_zero]) ?_
    rw [array64_nil, array_nil]; framecalc using hCtx1
  have hcons1 : ar.Conserves ar1 dRes dRes1 := by
    intro k; have hd := hDR k
    dsimp only [ar1, dRes1, ArenaState.retire, ArenaState.Delta]
    simp only [Nat.sub_self, inRange_zero]; grind
  dsimp only [mEnd, m2, m1] at hpack1
  exact ⟨hs0, hs1, hs2, ar1, dRes1,
    ArenaState.Wf.retire (ArenaState.Wf.retire hwfAr),
    ArenaState.Extends.trans (ArenaState.Extends.retire _ _) (ArenaState.Extends.retire _ _),
    hcons1, by framecalc using hpack1⟩

private theorem mul_term_pack_fail {ctx pool arena resPtr aPtr expPtr cR2 eR2 cA2 eA2 : BitVec 64}
    {st stl : PoolState} {ar2 : ArenaState} {A : FmpzMpoly}
    {n1 cap2 allocA : Nat} {hsA2 cTailA2 csL : List (BitVec 64)}
    {eTailA2 esL expWs : List (BitVec 32)} {dRes2 dA : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {ml : Mem 64}
    (hcanA : mpolyIsCanonical A) (hu32A : mpolyExpsU32 A.terms) (hnvALt : A.nvars < 2 ^ 64)
    (hlenA2 : hsA2.length = A.terms.length) (halA2 : hsA2.length + cTailA2.length = allocA)
    (hltA2 : allocA < 2 ^ 56) (hetA2 : eTailA2.length = cTailA2.length * A.nvars)
    (hdenA2 : BigIntListDenotes st hsA2 (A.terms.map (·.coeff)))
    (hDA2 : ∀ k, dA k ↔ inRange aPtr 40 k ∨ inRange cA2 (8 * allocA) k ∨
      inRange eA2 (4 * (allocA * A.nvars)) k)
    (hn1Le : n1 ≤ cap2) (hcs2Lt : cap2 < 2 ^ 56)
    (hDR2 : ∀ k, dRes2 k ↔ inRange resPtr 40 k ∨ inRange cR2 (8 * cap2) k ∨
      inRange eR2 (4 * (cap2 * A.nvars)) k)
    (hExtL : st.Extends stl) (hcsLL : csL.length = cap2) (hesLL : esL.length = cap2 * A.nvars)
    (hml : (MpolyCtxPtrs ctx pool arena stl ar2 ⋆
      cell64 resPtr cR2 ⋆ cell64 (resPtr + 8#64) eR2 ⋆
      cell64 (resPtr + 16#64) (BitVec.ofNat 64 n1) ⋆
      cell64 (resPtr + 24#64) (BitVec.ofNat 64 cap2) ⋆
      cell64 (resPtr + 32#64) (BitVec.ofNat 64 A.nvars) ⋆
      array64 cR2 csL ⋆ array (t := i32) eR2 esL ⋆
      cell64 aPtr cA2 ⋆ cell64 (aPtr + 8#64) eA2 ⋆
      cell64 (aPtr + 16#64) (BitVec.ofNat 64 A.terms.length) ⋆
      cell64 (aPtr + 24#64) (BitVec.ofNat 64 allocA) ⋆
      cell64 (aPtr + 32#64) (BitVec.ofNat 64 A.nvars) ⋆
      array64 cA2 (hsA2 ++ cTailA2) ⋆
      array (t := i32) eA2 (mpolyEncodeExps A.terms ++ eTailA2) ⋆
      optExpArrayAt expPtr A.nvars expWs ⋆ R) ml) :
    (MpolyCtxPtrs ctx pool arena stl ar2 ⋆
     WithDom (FmpzMpolySlotCap resPtr cap2) dRes2 ⋆
     WithDom (FmpzMpolyAtCap stl aPtr A allocA) dA ⋆
     optExpArrayAt expPtr A.nvars expWs ⋆ R) ml := by
  have hpackA : (WithDom (FmpzMpolyAtCap stl aPtr A allocA) dA ⋆
      (MpolyCtxPtrs ctx pool arena stl ar2 ⋆
       cell64 resPtr cR2 ⋆ cell64 (resPtr + 8#64) eR2 ⋆
       cell64 (resPtr + 16#64) (BitVec.ofNat 64 n1) ⋆
       cell64 (resPtr + 24#64) (BitVec.ofNat 64 cap2) ⋆
       cell64 (resPtr + 32#64) (BitVec.ofNat 64 A.nvars) ⋆
       array64 cR2 csL ⋆ array (t := i32) eR2 esL ⋆
       optExpArrayAt expPtr A.nvars expWs ⋆ R)) ml :=
    fmpzMpolyAtCap_withDom_pack (p := aPtr) (cPtr := cA2) (ePtr := eA2)
      (hs := hsA2) (cTail := cTailA2) (eTail := eTailA2)
      hcanA hu32A hnvALt hlenA2 halA2 hltA2 hetA2 (BigIntListDenotes.mono hExtL hdenA2)
      hDA2 (by framecalc using hml)
  have hbuf : (WithDom (FmpzMpolyBufAt resPtr A.nvars n1 csL esL) dRes2 ⋆
      (MpolyCtxPtrs ctx pool arena stl ar2 ⋆
       WithDom (FmpzMpolyAtCap stl aPtr A allocA) dA ⋆
       optExpArrayAt expPtr A.nvars expWs ⋆ R)) ml :=
    fmpzMpolyBufAt_withDom_pack (p := resPtr) (cPtr := cR2) (ePtr := eR2)
      (nv := A.nvars) (n := n1) (cs := csL) (es := esL) (D := dRes2)
      (by rw [hcsLL]; exact hn1Le) (by rw [hcsLL]; exact hcs2Lt)
      hnvALt (by rw [hcsLL, hesLL])
      (by intro k; rw [hDR2 k, hcsLL, hesLL])
      (by rw [hcsLL]; framecalc using hpackA)
  have hSl := withDom_mono_pred (P' := FmpzMpolySlotCap resPtr cap2)
    (fun m0 hb => fmpzMpolySlotCapNv_to_slotCap (m := m0)
      (show FmpzMpolySlotCapNv resPtr A.nvars cap2 m0 from ⟨n1, csL, esL, hcsLL, hb⟩)) hbuf
  framecalc using hSl

private theorem mul_term_coeff_step_denotes {stl stl1 : PoolState} {A : FmpzMpoly} {c : Int}
    {expWs : List (BitVec 32)} {csL : List (BitVec 64)} {i ch : BitVec 64} {cap2 : Nat}
    (hExtL1 : stl.Extends stl1) (hilt : i.toNat < A.terms.length) (hALe : A.terms.length ≤ cap2)
    (hcsLL : csL.length = cap2) (hi1 : (i + 1#64).toNat = i.toNat + 1)
    (hdch : BigInt.Denotes stl1 ch ((A.terms[i.toNat]'hilt).coeff * c))
    (hdenPref : BigIntListDenotes stl (csL.take i.toNat)
      (((A.terms.map fun t => (⟨t.coeff * c, mpolyExpAdd t.exp (expWs.map BitVec.toNat)⟩ :
          MpolyTerm)).take i.toNat).map (·.coeff))) :
    BigIntListDenotes stl1 ((csL.set i.toNat ch).take (i + 1#64).toNat)
      (((A.terms.map fun t => (⟨t.coeff * c, mpolyExpAdd t.exp (expWs.map BitVec.toNat)⟩ :
          MpolyTerm)).take (i + 1#64).toNat).map (·.coeff)) := by
  let targetTerms : List MpolyTerm := A.terms.map fun t =>
    ⟨t.coeff * c, mpolyExpAdd t.exp (expWs.map BitVec.toNat)⟩
  change BigIntListDenotes stl1 ((csL.set i.toNat ch).take (i + 1#64).toNat)
    ((targetTerms.take (i + 1#64).toNat).map (·.coeff))
  rw [hi1, List.take_succ_eq_append_getElem (by simp [hcsLL]; omega),
    List.take_succ_eq_append_getElem (by simp [targetTerms, hilt]),
    List.map_append, List.map_cons, List.map_nil, List.getElem_set_self]
  have htk : (csL.set i.toNat ch).take i.toNat = csL.take i.toNat := by
    apply List.ext_getElem (by simp [hcsLL])
    intro k hk1 hk2
    have hki : k < i.toNat := by
      simp [List.length_take_of_le (by omega : i.toNat ≤ csL.length)] at hk2; exact hk2
    simp [List.getElem_set_ne (by omega : i.toNat ≠ k)]
  rw [htk]
  have hgetT : (targetTerms[i.toNat]'(by simp [targetTerms, hilt])).coeff =
      (A.terms[i.toNat]'hilt).coeff * c := by simp [targetTerms]
  rw [hgetT]
  exact BigIntListDenotes.append (BigIntListDenotes.mono hExtL1 hdenPref) ⟨hdch, trivial⟩

private theorem mul_term_exp_step_math {A : FmpzMpoly} {c : Int}
    {expWs esL dst' : List (BitVec 32)} {i : BitVec 64} {cap2 : Nat}
    (hlenEA : ∀ t ∈ A.terms, t.exp.length = A.nvars) (hexpLen : expWs.length = A.nvars)
    (hilt : i.toNat < A.terms.length) (hALe : A.terms.length ≤ cap2)
    (hesLL : esL.length = cap2 * A.nvars) (hdst'Len : dst'.length = A.nvars)
    {rowA : List (BitVec 32)} (hrowALen : rowA.length = A.nvars)
    (hdecA : rowA.map BitVec.toNat = (A.terms[i.toNat]'hilt).exp)
    (hfit : ∀ k (ha : k < rowA.length) (hb : k < expWs.length),
      (rowA[k]'ha).toNat + (expWs[k]'hb).toNat < 2 ^ 32)
    (hmap : dst'.map BitVec.toNat = mpolyExpAdd (rowA.map BitVec.toNat) (expWs.map BitVec.toNat))
    (htkE : esL.take (i.toNat * A.nvars) =
      (mpolyEncodeExps (A.terms.map fun t =>
        (⟨t.coeff * c, mpolyExpAdd t.exp (expWs.map BitVec.toNat)⟩ : MpolyTerm))).take
          (i.toNat * A.nvars))
    (hu32Pref : mpolyExpsU32 ((A.terms.map fun t =>
      (⟨t.coeff * c, mpolyExpAdd t.exp (expWs.map BitVec.toNat)⟩ : MpolyTerm)).take i.toNat)) :
    let esL' := esL.take (i.toNat * A.nvars) ++ dst' ++ esL.drop (i.toNat * A.nvars + A.nvars)
    let targetTerms : List MpolyTerm := A.terms.map fun t =>
      ⟨t.coeff * c, mpolyExpAdd t.exp (expWs.map BitVec.toNat)⟩
    esL'.length = cap2 * A.nvars ∧
    esL'.take ((i.toNat + 1) * A.nvars) =
      (mpolyEncodeExps targetTerms).take ((i.toNat + 1) * A.nvars) ∧
    mpolyExpsU32 (targetTerms.take (i.toNat + 1)) := by
  let targetTerms : List MpolyTerm := A.terms.map fun t =>
    ⟨t.coeff * c, mpolyExpAdd t.exp (expWs.map BitVec.toNat)⟩
  let esL' := esL.take (i.toNat * A.nvars) ++ dst' ++ esL.drop (i.toNat * A.nvars + A.nvars)
  have hexpMapLen : (expWs.map BitVec.toNat).length = A.nvars := by simp [hexpLen]
  have hsumNv : i.toNat * A.nvars + A.nvars = (i.toNat + 1) * A.nvars := by
    rw [Nat.add_mul, Nat.one_mul]
  have hbR : (i.toNat + 1) * A.nvars ≤ cap2 * A.nvars := Nat.mul_le_mul_right A.nvars (by omega)
  have hesL'Len : esL'.length = cap2 * A.nvars := by
    dsimp only [esL']; rw [List.length_append, List.length_append,
      List.length_take_of_le (by omega), List.length_drop, hesLL, hdst'Len]; omega
  have hdstTarget : dst' = (targetTerms[i.toNat]'(by simp [targetTerms, hilt])).exp.map
      (BitVec.ofNat 32) := by
    have h1 := congrArg (List.map (BitVec.ofNat 32)) hmap
    rw [bv32_map_toNat_ofNat] at h1
    rw [h1]; simp only [targetTerms, List.getElem_map, ← hdecA]
  have htLenT : ∀ t ∈ targetTerms, t.exp.length = A.nvars := by
    intro t ht; simp only [targetTerms, List.mem_map] at ht
    rcases ht with ⟨u, hu, rfl⟩
    dsimp only; rw [mpolyExpAdd_length _ _ (by rw [hlenEA u hu, hexpMapLen]), hlenEA u hu]
  have htkE' : esL'.take ((i.toNat + 1) * A.nvars) =
      (mpolyEncodeExps targetTerms).take ((i.toNat + 1) * A.nvars) := by
    dsimp only [esL']
    rw [← hsumNv, List.take_left' (by
      rw [List.length_append, List.length_take_of_le (by omega), hdst'Len]),
      htkE, hdstTarget, List.take_add]
    congr 1
    have h := mpolyEncodeExps_row (eTail := []) htLenT i.toNat (by simp [targetTerms, hilt])
    simpa using h.symm
  have hu32' : mpolyExpsU32 (targetTerms.take (i.toNat + 1)) := by
    rw [List.take_succ_eq_append_getElem (by simp [targetTerms, hilt])]
    intro u hu
    rcases List.mem_append.mp hu with h1 | h2
    · exact hu32Pref u h1
    · simp only [List.mem_singleton] at h2; subst h2
      simp only [targetTerms, List.getElem_map, ← hdecA]
      exact mpolyExpAdd_u32_of_map (by rw [hrowALen, hexpLen])
        (fun k hk => hfit k hk (by rw [hexpLen, ← hrowALen]; exact hk))
  exact ⟨hesL'Len, htkE', hu32'⟩

private theorem mul_term_loop_exit_pack
    {ctx pool arena resPtr aPtr expPtr cR2 eR2 cA2 eA2 : BitVec 64}
    {st stl : PoolState} {ar2 : ArenaState} {A : FmpzMpoly} {c : Int}
    {n1 cap2 allocA : Nat} {hsA2 cTailA2 csL : List (BitVec 64)}
    {eTailA2 esL expWs : List (BitVec 32)} {dRes2 dA : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {ml : Mem 64}
    (hcanA : mpolyIsCanonical A) (hu32A : mpolyExpsU32 A.terms) (hnvALt : A.nvars < 2 ^ 64)
    (hlenEA : ∀ t ∈ A.terms, t.exp.length = A.nvars)
    (hexpLen : expWs.length = A.nvars) (hcIntNz : c ≠ 0)
    (hALe : A.terms.length ≤ cap2) (hcs2Lt : cap2 < 2 ^ 56)
    (hlenA2 : hsA2.length = A.terms.length) (halA2 : hsA2.length + cTailA2.length = allocA)
    (hltA2 : allocA < 2 ^ 56) (hetA2 : eTailA2.length = cTailA2.length * A.nvars)
    (hdenA2 : BigIntListDenotes st hsA2 (A.terms.map (·.coeff)))
    (hDA2 : ∀ k, dA k ↔ inRange aPtr 40 k ∨ inRange cA2 (8 * allocA) k ∨
      inRange eA2 (4 * (allocA * A.nvars)) k)
    (hDR2 : ∀ k, dRes2 k ↔ inRange resPtr 40 k ∨ inRange cR2 (8 * cap2) k ∨
      inRange eR2 (4 * (cap2 * A.nvars)) k)
    (hExtL : st.Extends stl) (hcsLL : csL.length = cap2) (hesLL : esL.length = cap2 * A.nvars)
    (hdenPref : BigIntListDenotes stl (csL.take A.terms.length)
      (((A.terms.map fun t => (⟨t.coeff * c, mpolyExpAdd t.exp (expWs.map BitVec.toNat)⟩ :
          MpolyTerm)).take A.terms.length).map (·.coeff)))
    (htkE : esL.take (A.terms.length * A.nvars) =
      (mpolyEncodeExps (A.terms.map fun t =>
        (⟨t.coeff * c, mpolyExpAdd t.exp (expWs.map BitVec.toNat)⟩ : MpolyTerm))).take
          (A.terms.length * A.nvars))
    (hu32Pref : mpolyExpsU32 ((A.terms.map fun t =>
      (⟨t.coeff * c, mpolyExpAdd t.exp (expWs.map BitVec.toNat)⟩ : MpolyTerm)).take A.terms.length))
    (hml : (MpolyCtxPtrs ctx pool arena stl ar2 ⋆
      cell64 resPtr cR2 ⋆ cell64 (resPtr + 8#64) eR2 ⋆
      cell64 (resPtr + 16#64) (BitVec.ofNat 64 n1) ⋆
      cell64 (resPtr + 24#64) (BitVec.ofNat 64 cap2) ⋆
      cell64 (resPtr + 32#64) (BitVec.ofNat 64 A.nvars) ⋆
      array64 cR2 csL ⋆ array (t := i32) eR2 esL ⋆
      cell64 aPtr cA2 ⋆ cell64 (aPtr + 8#64) eA2 ⋆
      cell64 (aPtr + 16#64) (BitVec.ofNat 64 A.terms.length) ⋆
      cell64 (aPtr + 24#64) (BitVec.ofNat 64 allocA) ⋆
      cell64 (aPtr + 32#64) (BitVec.ofNat 64 A.nvars) ⋆
      array64 cA2 (hsA2 ++ cTailA2) ⋆
      array (t := i32) eA2 (mpolyEncodeExps A.terms ++ eTailA2) ⋆
      optExpArrayAt expPtr A.nvars expWs ⋆ R) ml) :
    storeOk ml i64 (resPtr + 16#64) ∧
    (MpolyCtxPtrs ctx pool arena stl ar2 ⋆
     WithDom (FmpzMpolyAtCap stl resPtr
           (mpolyMulTermSpec A c (expWs.map BitVec.toNat)) cap2) dRes2 ⋆
     WithDom (FmpzMpolyAtCap stl aPtr A allocA) dA ⋆
     optExpArrayAt expPtr A.nvars expWs ⋆ R)
      (storeMem ml i64 (resPtr + 16#64) (BitVec.ofNat 64 A.terms.length)) := by
  let targetTerms : List MpolyTerm := A.terms.map fun t =>
    ⟨t.coeff * c, mpolyExpAdd t.exp (expWs.map BitVec.toNat)⟩
  have hexpMapLen : (expWs.map BitVec.toNat).length = A.nvars := by simp [hexpLen]
  have htargetLen : targetTerms.length = A.terms.length := by simp [targetTerms]
  have hdirect : mpolyMulTermSpec A c (expWs.map BitVec.toNat) = ⟨A.nvars, targetTerms⟩ := by
    change mpolyMulTerm A c (expWs.map BitVec.toNat) = ⟨A.nvars, targetTerms⟩
    exact mpolyMulTerm_direct hcanA hcIntNz hexpMapLen
  have htLenT : ∀ t ∈ targetTerms, t.exp.length = A.nvars := by
    intro t ht; simp only [targetTerms, List.mem_map] at ht
    rcases ht with ⟨u, hu, rfl⟩
    dsimp only; rw [mpolyExpAdd_length _ _ (by rw [hlenEA u hu, hexpMapLen]), hlenEA u hu]
  have hcanT : mpolyIsCanonical ⟨A.nvars, targetTerms⟩ := by
    rw [← hdirect]; unfold mpolyMulTermSpec; exact mpolyCanon_isCanonical htLenT
  change BigIntListDenotes stl (csL.take A.terms.length)
    ((targetTerms.take A.terms.length).map (·.coeff)) at hdenPref
  change esL.take (A.terms.length * A.nvars) =
    (mpolyEncodeExps targetTerms).take (A.terms.length * A.nvars) at htkE
  change mpolyExpsU32 (targetTerms.take A.terms.length) at hu32Pref
  rw [← htargetLen, List.take_length] at hdenPref hu32Pref
  rw [← htargetLen, ← mpolyEncodeExps_length htLenT, List.take_length,
    mpolyEncodeExps_length htLenT] at htkE
  obtain ⟨hstL, hmlEnd⟩ := store_cell64 (m := ml) (BitVec.ofNat 64 A.terms.length)
    (by framecalc using hml : (cell64 (resPtr + 16#64) (BitVec.ofNat 64 n1) ⋆ _) ml)
  have hcsSp : csL = csL.take A.terms.length ++ csL.drop A.terms.length :=
    (List.take_append_drop _ _).symm
  have hesSp : esL = mpolyEncodeExps targetTerms ++ esL.drop (A.terms.length * A.nvars) := by
    rw [← htargetLen, ← htkE, List.take_append_drop]
  have hpackA : (WithDom (FmpzMpolyAtCap stl aPtr A allocA) dA ⋆
      (MpolyCtxPtrs ctx pool arena stl ar2 ⋆
       cell64 resPtr cR2 ⋆ cell64 (resPtr + 8#64) eR2 ⋆
       cell64 (resPtr + 16#64) (BitVec.ofNat 64 A.terms.length) ⋆
       cell64 (resPtr + 24#64) (BitVec.ofNat 64 cap2) ⋆
       cell64 (resPtr + 32#64) (BitVec.ofNat 64 A.nvars) ⋆
       array64 cR2 csL ⋆ array (t := i32) eR2 esL ⋆
       optExpArrayAt expPtr A.nvars expWs ⋆ R))
      (storeMem ml i64 (resPtr + 16#64) (BitVec.ofNat 64 A.terms.length)) :=
    fmpzMpolyAtCap_withDom_pack (p := aPtr) (cPtr := cA2) (ePtr := eA2)
      (hs := hsA2) (cTail := cTailA2) (eTail := eTailA2)
      hcanA hu32A hnvALt hlenA2 halA2 hltA2 hetA2
      (BigIntListDenotes.mono hExtL hdenA2) hDA2 (by framecalc using hmlEnd)
  have hpackR : (WithDom (FmpzMpolyAtCap stl resPtr
      (mpolyMulTermSpec A c (expWs.map BitVec.toNat)) cap2) dRes2 ⋆
      (MpolyCtxPtrs ctx pool arena stl ar2 ⋆
       WithDom (FmpzMpolyAtCap stl aPtr A allocA) dA ⋆
       optExpArrayAt expPtr A.nvars expWs ⋆ R))
      (storeMem ml i64 (resPtr + 16#64) (BitVec.ofNat 64 A.terms.length)) := by
    rw [hdirect]
    refine fmpzMpolyAtCap_withDom_pack (p := resPtr) (cPtr := cR2) (ePtr := eR2)
      (hs := csL.take A.terms.length) (cTail := csL.drop A.terms.length)
      (eTail := esL.drop (A.terms.length * A.nvars))
      hcanT hu32Pref hnvALt
      (by rw [List.length_take_of_le (by omega), htargetLen])
      (by rw [List.length_take_of_le (by omega), List.length_drop, hcsLL]; omega)
      hcs2Lt
      (by rw [List.length_drop, List.length_drop, hesLL, hcsLL, Nat.sub_mul])
      (by rw [← htargetLen]; exact hdenPref) hDR2 ?_
    rw [htargetLen, ← hcsSp, ← hesSp]; framecalc using hpackA
  exact ⟨hstL, by framecalc using hpackR⟩

private theorem mul_term_repack_arrays {eR2 eA2 expPtr : BitVec 64} {nv off : Nat}
    {esL esA dst' expWs : List (BitVec 32)} {F : Mem 64 → Prop} {ml2 : Mem 64}
    (hnvPos : 0 < nv) (hR : off + nv ≤ esL.length) (hA : off + nv ≤ esA.length)
    (hdst : dst'.length = nv)
    (hml2 : (array (t := i32) (eR2 + BitVec.ofNat 64 (4 * off)) dst' ⋆
      array (t := i32) (eA2 + BitVec.ofNat 64 (4 * off)) ((esA.drop off).take nv) ⋆
      array (t := i32) expPtr expWs ⋆
      array (t := i32) eR2 (esL.take off) ⋆
      array (t := i32) (eR2 + BitVec.ofNat 64 (4 * (off + nv))) (esL.drop (off + nv)) ⋆
      array (t := i32) eA2 (esA.take off) ⋆
      array (t := i32) (eA2 + BitVec.ofNat 64 (4 * (off + nv))) (esA.drop (off + nv)) ⋆ F) ml2) :
    (array (t := i32) eR2 (esL.take off ++ dst' ++ esL.drop (off + nv)) ⋆
      array (t := i32) eA2 esA ⋆ optExpArrayAt expPtr nv expWs ⋆ F) ml2 := by
  have hRepR := array32_slice_repack (a := eR2) (xs := esL) (ys := dst')
    (off := off) (len := nv) hR hdst
  have hFocA := array32_slice_focus (a := eA2) (xs := esA) (off := off) (len := nv) hA
  have hOpt : optExpArrayAt expPtr nv expWs = array (t := i32) expPtr expWs := by
    unfold optExpArrayAt; simp [show nv ≠ 0 by omega]
  have hm2 : ((array (t := i32) (eR2 + BitVec.ofNat 64 (4 * off)) dst' ⋆
      (array (t := i32) eR2 (esL.take off) ⋆
       array (t := i32) (eR2 + BitVec.ofNat 64 (4 * (off + nv))) (esL.drop (off + nv)))) ⋆
      ((array (t := i32) (eA2 + BitVec.ofNat 64 (4 * off)) ((esA.drop off).take nv) ⋆
        (array (t := i32) eA2 (esA.take off) ⋆
         array (t := i32) (eA2 + BitVec.ofNat 64 (4 * (off + nv))) (esA.drop (off + nv)))) ⋆
       (array (t := i32) expPtr expWs ⋆ F))) ml2 := by framecalc using hml2
  rw [hRepR, ← hFocA, ← hOpt] at hm2; framecalc using hm2

/-- `fmpz_mpoly_mul_term(ctx, res, a, coeff, exp) -> {0, 1}`: multiplies `A` by `(c * x^exp)`. -/
theorem fmpz_mpoly_mul_term_wp (Γ : Env)
    (hFit : Γ.Has "fmpz_mpoly_fit_length" fmpzMpolyFitLengthSpec)
    (hMulOom : Γ.Has "bi_mul" biMulOomSpec)
    (hExpAdd : Γ.Has "mpoly_exp_add" mpolyExpAddDisjSpec) :
    ∀ xs m Q X, fmpzMpolyMulTermSpec xs m Q X →
      Func.wp Γ fmpz_mpoly_mul_term.body xs m Q X := by
  rintro ⟨ctx, resPtr, aPtr, coeffH, expPtr, ⟨⟩⟩ m Q X
    ⟨pool, arena, st, ar, A, c, allocRes, allocA, expWs, dRes, dA, R,
     hwfSt, hwfAr, hdc, hexpLen, hm, hQ⟩
  have hUnpCtx :=
    mpolyCtxPtrs_unpack (by framecalc using hm : (MpolyCtxPtrs ctx pool arena st ar ⋆ _) m)
  have hcanA : mpolyIsCanonical A := by
    have h : (WithDom (FmpzMpolyAtCap st aPtr A allocA) dA ⋆
        (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆ FlintArenaAt arena ar ⋆
         WithDom (FmpzMpolySlotCap resPtr allocRes) dRes ⋆
         optExpArrayAt expPtr A.nvars expWs ⋆ R)) m := by framecalc using hUnpCtx
    rcases sep_iff.mp h with ⟨_, _, _, _, ⟨ha, _⟩, _⟩; exact ha.1
  obtain ⟨cA, eA, hsA, cTailA, eTailA, hlenEA, hu32A, hnvALt, hlenA, halA, hltA, hetA,
      hesABytesLt, hdenA, hDA, hflatA⟩ := fmpzMpolyRawAtCap_withDom_unpack (by
        have h : (WithDom (FmpzMpolyAtCap st aPtr A allocA) dA ⋆
            (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆
              FlintArenaAt arena ar ⋆
             WithDom (FmpzMpolySlotCap resPtr allocRes) dRes ⋆
             optExpArrayAt expPtr A.nvars expWs ⋆ R)) m := by framecalc using hUnpCtx
        exact withDom_mono_pred (fun _ ha => ha.2) h)
  have hBufRes : ∃ nvRes nR csR esR, csR.length = allocRes ∧
      (WithDom (FmpzMpolyBufAt resPtr nvRes nR csR esR) dRes ⋆
       (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆ FlintArenaAt arena ar ⋆
        WithDom (FmpzMpolyAtCap st aPtr A allocA) dA ⋆
        optExpArrayAt expPtr A.nvars expWs ⋆ R)) m := by
    have h : (WithDom (FmpzMpolySlotCap resPtr allocRes) dRes ⋆
        (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆ FlintArenaAt arena ar ⋆
         WithDom (FmpzMpolyAtCap st aPtr A allocA) dA ⋆
         optExpArrayAt expPtr A.nvars expWs ⋆ R)) m := by framecalc using hUnpCtx
    rcases sep_iff.mp h with ⟨m1, m2, hu, hd, ⟨hSl, hdR⟩, hr⟩
    obtain ⟨nvRes, nR, csR, esR, hlenR, hbufR⟩ := fmpzMpolySlotCap_to_nv hSl
    exact ⟨nvRes, nR, csR, esR, hlenR, sep_iff.mpr ⟨m1, m2, hu, hd, ⟨hbufR, hdR⟩, hr⟩⟩
  obtain ⟨nvRes, nR, csR, esR, hcsRLen, hmBufR⟩ := hBufRes
  obtain ⟨cR, eR, hnRle, hcsRLt, hnvRLt, hesRLen, hesRBytesLt, hDR, hflatR⟩ :=
    fmpzMpolyBufAt_withDom_unpack hmBufR
  have hnvANat : (BitVec.ofNat 64 A.nvars).toNat = A.nvars := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnvALt]
  have hnvRNat : (BitVec.ofNat 64 nvRes).toNat = nvRes := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnvRLt]
  have hlenANat : (BitVec.ofNat 64 A.terms.length).toNat = A.terms.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hldNvA : loadVal m i64 (aPtr + 32#64) = some (BitVec.ofNat 64 A.nvars) :=
    loadVal_cell64 (by framecalc using hflatA)
  have hldLenA : loadVal m i64 (aPtr + 16#64) = some (BitVec.ofNat 64 A.terms.length) :=
    loadVal_cell64 (by framecalc using hflatA)
  have hldNvR : loadVal m i64 (resPtr + 32#64) = some (BitVec.ofNat 64 nvRes) :=
    loadVal_cell64 (by framecalc using hflatR)
  have hexpMapLen : (expWs.map BitVec.toNat).length = A.nvars := by simp [hexpLen]
  dsimp only [Func.wp, fmpz_mpoly_mul_term, fmpz_mpoly_mul_term_body]
  wp_unfold; refine ⟨BitVec.ofNat 64 A.nvars, hldNvA, ?_⟩
  refine wp_join0_same (A.terms = [] ∨ c = 0)
    (fun _ hZeroCond => ?_) (fun Jz hJz => ?_)
  · refine wp_join0 (fun m1 =>
      ∃ (ar1 : ArenaState) (cR1 eR1 : BitVec 64) (n1 : Nat)
        (cs1 : List (BitVec 64)) (es1 : List (BitVec 32)) (dRes1 : BitVec 64 → Prop),
        ar1.Wf ∧ ar.Extends ar1 ∧ ar.Conserves ar1 dRes dRes1 ∧
        cs1.length < 2 ^ 56 ∧ es1.length = cs1.length * A.nvars ∧
        (∀ k, dRes1 k ↔ inRange resPtr 40 k ∨ inRange cR1 (8 * cs1.length) k ∨
          inRange eR1 (4 * es1.length) k) ∧
        (MpolyCtxPtrs ctx pool arena st ar1 ⋆
         cell64 resPtr cR1 ⋆ cell64 (resPtr + 8#64) eR1 ⋆
         cell64 (resPtr + 16#64) (BitVec.ofNat 64 n1) ⋆
         cell64 (resPtr + 24#64) (BitVec.ofNat 64 cs1.length) ⋆
         cell64 (resPtr + 32#64) (BitVec.ofNat 64 A.nvars) ⋆
         array64 cR1 cs1 ⋆ array (t := i32) eR1 es1 ⋆
         WithDom (FmpzMpolyAtCap st aPtr A allocA) dA ⋆
         optExpArrayAt expPtr A.nvars expWs ⋆ R) m1)
      (fun _ m1 ⟨ar1, cR1, eR1, n1, cs1, es1, dRes1, hwf1, hExt1, hCons1, hcs1Lt, hes1Len,
          hDR1, hm1⟩ => by
        simp only [Blocks.get]; wp_unfold
        obtain ⟨hstL, hm2⟩ := store_cell64 (m := m1) 0#64
          (by framecalc using hm1 : (cell64 (resPtr + 16#64) (BitVec.ofNat 64 n1) ⋆ _) m1)
        have hresEq := mpolyMulTerm_zero_eq hlenEA hexpMapLen hZeroCond
        have hpack : (WithDom (FmpzMpolyAtCap st resPtr (mpolyZero A.nvars) cs1.length) dRes1 ⋆
            (MpolyCtxPtrs ctx pool arena st ar1 ⋆ WithDom (FmpzMpolyAtCap st aPtr A allocA) dA ⋆
             optExpArrayAt expPtr A.nvars expWs ⋆ R)) (storeMem m1 i64 (resPtr + 16#64) 0#64) :=
          fmpzMpolyAtCap_withDom_pack (p := resPtr) (cPtr := cR1) (ePtr := eR1)
            (hs := []) (cTail := cs1) (eTail := es1)
            ⟨(fun _ h => by cases h), trivial⟩ (fun _ h => by cases h) hnvALt rfl (by simp)
            hcs1Lt hes1Len trivial (by intro k; rw [hDR1 k, hes1Len]; rfl)
            (by simp only [mpolyZero, List.length_nil, List.nil_append, mpolyEncodeExps_nil];
                framecalc using hm2)
        rw [hresEq] at hQ
        exact ⟨hstL, (hQ 1#64 st ar1 cs1.length dRes1 _ (Or.inr rfl) hwfSt
          (PoolState.Extends.refl st) hwf1 hExt1 hCons1).1 rfl (by framecalc using hpack)⟩)
      (fun J1 hJ1 => ?_)
    wp_unfold; refine ⟨BitVec.ofNat 64 nvRes, hldNvR, ?_⟩
    fbranch hnvNe hnvEq
    · obtain ⟨hs0, hs1, ar1, dRes1, hwf1, hExt1, hcons1, hDR1, hCtx1⟩ :=
        mul_term_reset_nv_zero hwfAr hcsRLt hesRBytesLt hDR hflatR
      exact ⟨hs0, hs1, hJ1 _ ⟨ar1, cR, eR, nR, [], [], dRes1, hwf1, hExt1, hcons1,
        by decide, by simp, hDR1, hCtx1⟩⟩
    · have hnvEqNat : nvRes = A.nvars := by
        have := congrArg BitVec.toNat hnvEq; rw [hnvRNat, hnvANat] at this; exact this
      subst hnvEqNat
      have hCtx0 := mpolyCtxPtrs_pack (by framecalc using hflatR :
        (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆
         FlintArenaAt arena ar ⋆ _) m)
      exact hJ1 m ⟨ar, cR, eR, nR, csR, esR, dRes, hwfAr, ArenaState.Extends.refl ar,
        ArenaState.Conserves.refl ar dRes, hcsRLt, hesRLen, hDR, by framecalc using hCtx0⟩
  · refine ⟨BitVec.ofNat 64 A.terms.length, hldLenA, ?_⟩
    fbranch hlenZ hlenNz
    · have hnil : A.terms = [] := List.eq_nil_of_length_eq_zero (by
        have := congrArg BitVec.toNat hlenZ; rw [hlenANat] at this; exact this)
      exact hJz (Or.inl hnil)
    · fbranch hcZ hcNz
      · exact hJz (Or.inr ((BigInt.Denotes.eq_one_iff hdc).mp hcZ))
      · have hcIntNz : c ≠ 0 := fun h => hcNz ((BigInt.Denotes.eq_one_iff hdc).mpr h)
        refine wp_join0 (fun m1 =>
          ∃ (ar1 : ArenaState) (n1 : Nat) (cs1 : List (BitVec 64)) (es1 : List (BitVec 32))
            (dRes1 : BitVec 64 → Prop),
            ar1.Wf ∧ ar.Extends ar1 ∧ ar.Conserves ar1 dRes dRes1 ∧
            (MpolyCtxPtrs ctx pool arena st ar1 ⋆
             WithDom (FmpzMpolyBufAt resPtr A.nvars n1 cs1 es1) dRes1 ⋆
             WithDom (FmpzMpolyAtCap st aPtr A allocA) dA ⋆
             optExpArrayAt expPtr A.nvars expWs ⋆ R) m1)
          (fun _ m1 ⟨ar1, n1, cs1, es1, dRes1, hwf1, hExt1, hCons1, hm1⟩ => ?_)
          (fun J1 hJ1 => ?_)
        · simp only [Blocks.get]; wp_unfold
          have hUnp1 := mpolyCtxPtrs_unpack (by framecalc using hm1 :
            (MpolyCtxPtrs ctx pool arena st ar1 ⋆ _) m1)
          obtain ⟨cA1, eA1, hsA1, cTailA1, eTailA1, _, _, _, hlenA1, halA1, hltA1, hetA1, _,
            hdenA1, hDA1, hflatA1⟩ := fmpzMpolyRawAtCap_withDom_unpack (by
              have h : (WithDom (FmpzMpolyAtCap st aPtr A allocA) dA ⋆
                  (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆
                   FlintArenaAt arena ar1 ⋆
                   WithDom (FmpzMpolyBufAt resPtr A.nvars n1 cs1 es1) dRes1 ⋆
                   optExpArrayAt expPtr A.nvars expWs ⋆ R)) m1 := by framecalc using hUnp1
              exact withDom_mono_pred (fun _ ha => ha.2) h)
          have hldAr1 : loadVal m1 i64 (ctx + 8#64) = some arena :=
            loadVal_cell64 (by framecalc using hUnp1)
          have hldLenA1 : loadVal m1 i64 (aPtr + 16#64) = some (BitVec.ofNat 64 A.terms.length) :=
            loadVal_cell64 (by framecalc using hflatA1)
          refine ⟨arena, hldAr1, BitVec.ofNat 64 A.terms.length, hldLenA1, ?_⟩
          refine wp_call_spec hFit ?_; dsimp only [vals, Arg.val]
          refine ⟨ar1, A.nvars, n1, cs1, es1, dRes1,
            cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆
            WithDom (FmpzMpolyAtCap st aPtr A allocA) dA ⋆
            optExpArrayAt expPtr A.nvars expWs ⋆ R, hwf1, by framecalc using hUnp1, ?_⟩
          dsimp only; intro rc ar2 cs2 es2 dRes2 m2 hrc hwf2 hExt12 hCons12 _
          have hExt02 := ArenaState.Extends.trans hExt1 hExt12
          have hCons02 := ArenaState.Conserves.trans hExt1 hExt12 hwf2 hCons1 hCons12
          refine ⟨fun h1 hle1 hALe _ _ hm2 => ?_, fun h0 _ hm2 => ?_⟩
          · subst h1; rw [hlenANat] at hALe
            wp_unfold; refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
            obtain ⟨cR2, eR2, hn1Le, hcs2Lt, _, hes2Len, hes2BytesLt, hDR2, hflatR2⟩ :=
              fmpzMpolyBufAt_withDom_unpack (by framecalc using hm2 :
                (WithDom (FmpzMpolyBufAt resPtr A.nvars n1 cs2 es2) dRes2 ⋆ _) m2)
            obtain ⟨cA2, eA2, hsA2, cTailA2, eTailA2, _, _, _, hlenA2, halA2, hltA2, hetA2,
              hesA2BytesLt, hdenA2, hDA2, hflatAll⟩ := fmpzMpolyRawAtCap_withDom_unpack (by
                have h : (WithDom (FmpzMpolyAtCap st aPtr A allocA) dA ⋆
                    (FlintArenaAt arena ar2 ⋆ cell64 resPtr cR2 ⋆ cell64 (resPtr + 8#64) eR2 ⋆
                     cell64 (resPtr + 16#64) (BitVec.ofNat 64 n1) ⋆
                     cell64 (resPtr + 24#64) (BitVec.ofNat 64 cs2.length) ⋆
                     cell64 (resPtr + 32#64) (BitVec.ofNat 64 A.nvars) ⋆
                     array64 cR2 cs2 ⋆ array (t := i32) eR2 es2 ⋆
                     cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆
                     optExpArrayAt expPtr A.nvars expWs ⋆ R)) m2 := by framecalc using hflatR2
                exact withDom_mono_pred (fun _ ha => ha.2) h)
            have hldPool : loadVal m2 i64 ctx = some pool :=
              loadVal_cell64 (by framecalc using hflatAll)
            have hDR2' : ∀ k, dRes2 k ↔ inRange resPtr 40 k ∨ inRange cR2 (8 * cs2.length) k ∨
                inRange eR2 (4 * (cs2.length * A.nvars)) k := by
              intro k; rw [hDR2 k, hes2Len]
            have hPackFail := fun (stl : PoolState) (csL : List (BitVec 64))
                (esL : List (BitVec 32)) (ml : Mem 64)
                (hExtL : st.Extends stl) (hcsLL : csL.length = cs2.length)
                (hesLL : esL.length = cs2.length * A.nvars) =>
              mul_term_pack_fail (ctx := ctx) (pool := pool) (arena := arena) (resPtr := resPtr)
                (aPtr := aPtr) (expPtr := expPtr) (cR2 := cR2) (eR2 := eR2) (cA2 := cA2) (eA2 :=
                  eA2)
                (st := st) (stl := stl) (ar2 := ar2) (A := A) (n1 := n1) (cap2 := cs2.length)
                (allocA := allocA) (hsA2 := hsA2) (cTailA2 := cTailA2) (csL := csL)
                (eTailA2 := eTailA2) (esL := esL) (expWs := expWs) (dRes2 := dRes2) (dA := dA)
                (R := R) (ml := ml) hcanA hu32A hnvALt hlenA2 halA2 hltA2 hetA2 hdenA2 hDA2
                hn1Le hcs2Lt hDR2' hExtL hcsLL hesLL
            let targetTerms : List MpolyTerm := A.terms.map fun t =>
              ⟨t.coeff * c, mpolyExpAdd t.exp (expWs.map BitVec.toNat)⟩
            refine ⟨pool, hldPool, ?_⟩
            fwhile_vars (μ := fun i => A.terms.length - i.toNat)
              (inv := fun i ml =>
                ∃ (stl : PoolState) (csL : List (BitVec 64)) (esL : List (BitVec 32)),
                  stl.Wf ∧ st.Extends stl ∧ i.toNat ≤ A.terms.length ∧
                  csL.length = cs2.length ∧ esL.length = cs2.length * A.nvars ∧
                  BigIntListDenotes stl (csL.take i.toNat)
                    ((targetTerms.take i.toNat).map (·.coeff)) ∧
                  esL.take (i.toNat * A.nvars) =
                    (mpolyEncodeExps targetTerms).take (i.toNat * A.nvars) ∧
                  mpolyExpsU32 (targetTerms.take i.toNat) ∧
                  (MpolyCtxPtrs ctx pool arena stl ar2 ⋆
                   cell64 resPtr cR2 ⋆ cell64 (resPtr + 8#64) eR2 ⋆
                   cell64 (resPtr + 16#64) (BitVec.ofNat 64 n1) ⋆
                   cell64 (resPtr + 24#64) (BitVec.ofNat 64 cs2.length) ⋆
                   cell64 (resPtr + 32#64) (BitVec.ofNat 64 A.nvars) ⋆
                   array64 cR2 csL ⋆ array (t := i32) eR2 esL ⋆
                   cell64 aPtr cA2 ⋆ cell64 (aPtr + 8#64) eA2 ⋆
                   cell64 (aPtr + 16#64) (BitVec.ofNat 64 A.terms.length) ⋆
                   cell64 (aPtr + 24#64) (BitVec.ofNat 64 allocA) ⋆
                   cell64 (aPtr + 32#64) (BitVec.ofNat 64 A.nvars) ⋆
                   array64 cA2 (hsA2 ++ cTailA2) ⋆
                   array (t := i32) eA2 (mpolyEncodeExps A.terms ++ eTailA2) ⋆
                   optExpArrayAt expPtr A.nvars expWs ⋆ R) ml)
            · rintro ⟨stl, csL, esL, hwfL, hExtL, hile, hcsLL, hesLL, hdenPref, htkE, hu32Pref, hml⟩
              have hldLA : loadVal ml i64 (aPtr + 16#64) = some (BitVec.ofNat 64 A.terms.length) :=
                loadVal_cell64 (by framecalc using hml)
              wp_unfold; refine ⟨BitVec.ofNat 64 A.terms.length, hldLA, ?_⟩
              fbranch hilt hige
              · rw [hlenANat] at hilt
                have hi1 : (i + 1#64).toNat = i.toNat + 1 := by
                  rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                    Nat.mod_eq_of_lt (by omega)]
                have hldCA : loadVal ml i64 aPtr = some cA2 :=
                  loadVal_cell64 (by framecalc using hml)
                have hldAi : loadVal ml i64 (cA2 + i * 8#64) = some (hsA2[i.toNat]'(by omega)) := by
                  have h :=
                    array64_load_idx_mp (m := ml) (a := cA2) (xs := hsA2 ++ cTailA2) (i := i)
                    (by rw [List.length_append, hlenA2]; omega) (by framecalc using hml)
                  rwa [List.getElem_append_left (by omega)] at h
                have hdAi : BigInt.Denotes stl (hsA2[i.toNat]'(by omega))
                    (A.terms[i.toNat]'hilt).coeff := by
                  have h := BigIntListDenotes.getElem (BigIntListDenotes.mono hExtL hdenA2) i.toNat
                    (by omega) (by simp [hilt])
                  simpa [List.getElem_map] using h
                fjoin_vars (inv := fun ch ml1 =>
                  ∃ stl1 : PoolState,
                    stl1.Wf ∧ stl.Extends stl1 ∧
                    (ch = 0#64 ∨ BigInt.Denotes stl1 ch ((A.terms[i.toNat]'hilt).coeff * c)) ∧
                    (MpolyCtxPtrs ctx pool arena stl1 ar2 ⋆
                     cell64 resPtr cR2 ⋆ cell64 (resPtr + 8#64) eR2 ⋆
                     cell64 (resPtr + 16#64) (BitVec.ofNat 64 n1) ⋆
                     cell64 (resPtr + 24#64) (BitVec.ofNat 64 cs2.length) ⋆
                     cell64 (resPtr + 32#64) (BitVec.ofNat 64 A.nvars) ⋆
                     array64 cR2 csL ⋆ array (t := i32) eR2 esL ⋆
                     cell64 aPtr cA2 ⋆ cell64 (aPtr + 8#64) eA2 ⋆
                     cell64 (aPtr + 16#64) (BitVec.ofNat 64 A.terms.length) ⋆
                     cell64 (aPtr + 24#64) (BitVec.ofNat 64 allocA) ⋆
                     cell64 (aPtr + 32#64) (BitVec.ofNat 64 A.nvars) ⋆
                     array64 cA2 (hsA2 ++ cTailA2) ⋆
                     array (t := i32) eA2 (mpolyEncodeExps A.terms ++ eTailA2) ⋆
                     optExpArrayAt expPtr A.nvars expWs ⋆ R) ml1)
                · rintro ⟨stl1, hwf1, hExtL1, hchRes, hml1⟩
                  have hExt01 := PoolState.Extends.trans hExtL hExtL1
                  fbranch hch0 hchNz
                  · exact (hQ 0#64 stl1 ar2 cs2.length dRes2 ml1 (Or.inl rfl) hwf1 hExt01 hwf2
                      hExt02 hCons02).2 rfl (hPackFail stl1 csL esL ml1 hExt01 hcsLL hesLL hml1)
                  · have hdch : BigInt.Denotes stl1 ch ((A.terms[i.toNat]'hilt).coeff * c) :=
                      hchRes.elim (fun h => absurd h hchNz) id
                    have hldCR : loadVal ml1 i64 resPtr = some cR2 :=
                      loadVal_cell64 (by framecalc using hml1)
                    obtain ⟨hstC, hml1a⟩ := array64_store_idx_mp (i := i) (v := ch)
                      (by omega) (by framecalc using hml1 : (array64 cR2 csL ⋆ _) ml1)
                    have hdenPref' := mul_term_coeff_step_denotes hExtL1 hilt hALe hcsLL hi1
                      hdch hdenPref
                    refine ⟨cR2, hldCR, hstC, ?_⟩
                    refine wp_join0 (fun ml2 =>
                      ∃ esL' : List (BitVec 32),
                        esL'.length = cs2.length * A.nvars ∧
                        esL'.take ((i.toNat + 1) * A.nvars) =
                          (mpolyEncodeExps targetTerms).take ((i.toNat + 1) * A.nvars) ∧
                        mpolyExpsU32 (targetTerms.take (i.toNat + 1)) ∧
                        (MpolyCtxPtrs ctx pool arena stl1 ar2 ⋆
                         cell64 resPtr cR2 ⋆ cell64 (resPtr + 8#64) eR2 ⋆
                         cell64 (resPtr + 16#64) (BitVec.ofNat 64 n1) ⋆
                         cell64 (resPtr + 24#64) (BitVec.ofNat 64 cs2.length) ⋆
                         cell64 (resPtr + 32#64) (BitVec.ofNat 64 A.nvars) ⋆
                         array64 cR2 (csL.set i.toNat ch) ⋆ array (t := i32) eR2 esL' ⋆
                         cell64 aPtr cA2 ⋆ cell64 (aPtr + 8#64) eA2 ⋆
                         cell64 (aPtr + 16#64) (BitVec.ofNat 64 A.terms.length) ⋆
                         cell64 (aPtr + 24#64) (BitVec.ofNat 64 allocA) ⋆
                         cell64 (aPtr + 32#64) (BitVec.ofNat 64 A.nvars) ⋆
                         array64 cA2 (hsA2 ++ cTailA2) ⋆
                         array (t := i32) eA2 (mpolyEncodeExps A.terms ++ eTailA2) ⋆
                         optExpArrayAt expPtr A.nvars expWs ⋆ R) ml2)
                      (fun _ ml2 ⟨esL', hesL'L, htkE', hu32', hml2⟩ => by
                        simp only [Blocks.get]; wp_unfold
                        exact hBack (i + 1#64) ml2 (by omega)
                          ⟨stl1, csL.set i.toNat ch, esL', hwf1, hExt01, by omega, by simp [hcsLL],
                           hesL'L, hdenPref', by rw [hi1]; exact htkE', by rw [hi1]; exact hu32',
                             hml2⟩)
                      (fun J2 hJ2 => ?_)
                    fbranch hnvPos hnvZero
                    · have hnvGt0 : 0 < A.nvars := by rw [← hnvANat]; exact hnvPos
                      have hldER :
                        loadVal (storeMem ml1 i64 (cR2 + i * 8#64) ch) i64 (resPtr + 8#64) =
                          some eR2 := loadVal_cell64 (by framecalc using hml1a)
                      have hldEA :
                        loadVal (storeMem ml1 i64 (cR2 + i * 8#64) ch) i64 (aPtr + 8#64) =
                          some eA2 := loadVal_cell64 (by framecalc using hml1a)
                      have hsumNv : i.toNat * A.nvars + A.nvars = (i.toNat + 1) * A.nvars := by
                        rw [Nat.add_mul, Nat.one_mul]
                      have heA2Len : (mpolyEncodeExps A.terms ++ eTailA2).length =
                        allocA * A.nvars := by
                        rw [List.length_append, mpolyEncodeExps_length hlenEA, hetA2, ← hlenA2,
                          ← Nat.add_mul, halA2]
                      have hbR : (i.toNat + 1) * A.nvars ≤ cs2.length * A.nvars :=
                        Nat.mul_le_mul_right A.nvars (by omega)
                      have hbA : (i.toNat + 1) * A.nvars ≤ allocA * A.nvars :=
                        Nat.mul_le_mul_right A.nvars (by omega)
                      have hptrR : eR2 + i * BitVec.ofNat 64 A.nvars * (4 : BitVec 64) =
                          eR2 + BitVec.ofNat 64 (4 * (i.toNat * A.nvars)) := by
                        congr 1; apply BitVec.eq_of_toNat_eq
                        rw [BitVec.toNat_mul, BitVec.toNat_mul, hnvANat,
                          show (4 : BitVec 64).toNat = 4 from rfl, BitVec.toNat_ofNat,
                          Nat.mod_eq_of_lt (by omega : i.toNat * A.nvars < 2 ^ 64), Nat.mul_comm]
                      have hptrA : eA2 + i * BitVec.ofNat 64 A.nvars * (4 : BitVec 64) =
                          eA2 + BitVec.ofNat 64 (4 * (i.toNat * A.nvars)) := by
                        congr 1; apply BitVec.eq_of_toNat_eq
                        rw [BitVec.toNat_mul, BitVec.toNat_mul, hnvANat,
                          show (4 : BitVec 64).toNat = 4 from rfl, BitVec.toNat_ofNat,
                          Nat.mod_eq_of_lt (by omega : i.toNat * A.nvars < 2 ^ 64), Nat.mul_comm]
                      have hFocR := array32_slice_focus (a := eR2) (xs := esL)
                        (off := i.toNat * A.nvars) (len := A.nvars) (by rw [hesLL]; omega)
                      have hFocA := array32_slice_focus (a := eA2)
                        (xs := mpolyEncodeExps A.terms ++ eTailA2)
                        (off := i.toNat * A.nvars) (len := A.nvars) (by rw [heA2Len]; omega)
                      have hOptArr : optExpArrayAt expPtr A.nvars expWs =
                          array (t := i32) expPtr expWs := by
                        unfold optExpArrayAt; simp [show A.nvars ≠ 0 by omega]
                      have hmF := hml1a; rw [hFocR, hFocA, hOptArr] at hmF
                      have hrowA :
                        ((mpolyEncodeExps A.terms ++ eTailA2).drop (i.toNat * A.nvars)).take
                          A.nvars = (A.terms[i.toNat]'hilt).exp.map (BitVec.ofNat 32) :=
                        mpolyEncodeExps_row hlenEA i.toNat hilt
                      have hdecA :
                        (((mpolyEncodeExps A.terms ++ eTailA2).drop (i.toNat * A.nvars)).take
                          A.nvars).map BitVec.toNat = (A.terms[i.toNat]'hilt).exp := by
                        rw [hrowA]; exact bv32_map_ofNat_toNat (hu32A _ (List.getElem_mem hilt))
                      refine ⟨eR2, hldER, eA2, hldEA, ?_⟩
                      wp_unfold; refine wp_call_spec hExpAdd ?_; dsimp only [vals, Arg.val]
                      rw [hptrR, hptrA]
                      refine ⟨(esL.drop (i.toNat * A.nvars)).take A.nvars,
                        ((mpolyEncodeExps A.terms ++
                          eTailA2).drop (i.toNat * A.nvars)).take A.nvars,
                        expWs, _,
                        by rw [List.length_take_of_le (by rw [List.length_drop, hesLL]; omega),
                              hnvANat],
                        by rw [List.length_take_of_le (by rw [List.length_drop, heA2Len]; omega),
                              hnvANat],
                        by rw [hexpLen, hnvANat], by framecalc using hmF, ?_⟩
                      dsimp only; intro rcE dst' ml2 _ hdstLen
                      let rowA :=
                        ((mpolyEncodeExps A.terms ++ eTailA2).drop (i.toNat * A.nvars)).take A.nvars
                      have hrowALen : rowA.length = A.nvars :=
                        List.length_take_of_le (by rw [List.length_drop, heA2Len]; omega)
                      have hdst'Len : dst'.length = A.nvars := by rw [hdstLen, hnvANat]
                      let esL' := esL.take (i.toNat * A.nvars) ++ dst' ++
                        esL.drop (i.toNat * A.nvars + A.nvars)
                      have hesL'Len : esL'.length = cs2.length * A.nvars := by
                        dsimp only [esL']; rw [List.length_append, List.length_append,
                          List.length_take_of_le (by omega), List.length_drop, hesLL,
                          hdst'Len]; omega
                      refine ⟨fun h1 hfit hmap hml2 => ?_, fun h0 hml2 => ?_⟩
                      · subst h1; wp_unfold; refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
                        obtain ⟨hesL'Len', htkE', hu32'⟩ := mul_term_exp_step_math hlenEA hexpLen
                          hilt hALe hesLL hdst'Len hrowALen hdecA hfit hmap htkE hu32Pref
                        have hml2R := mul_term_repack_arrays (eR2 := eR2) (eA2 := eA2)
                          (expPtr := expPtr) (nv := A.nvars) (off := i.toNat * A.nvars)
                          (esL := esL) (esA := mpolyEncodeExps A.terms ++ eTailA2)
                          (dst' := dst') (expWs := expWs) (ml2 := ml2) hnvGt0
                          (by rw [hesLL]; omega) (by rw [heA2Len]; omega) hdst'Len
                          (by framecalc using hml2)
                        exact hJ2 ml2 ⟨esL', hesL'Len', htkE', hu32', by framecalc using hml2R⟩
                      · subst h0; wp_unfold; refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
                        have hml2R := mul_term_repack_arrays (eR2 := eR2) (eA2 := eA2)
                          (expPtr := expPtr) (nv := A.nvars) (off := i.toNat * A.nvars)
                          (esL := esL) (esA := mpolyEncodeExps A.terms ++ eTailA2)
                          (dst' := dst') (expWs := expWs) (ml2 := ml2) hnvGt0
                          (by rw [hesLL]; omega) (by rw [heA2Len]; omega) hdst'Len
                          (by framecalc using hml2)
                        exact (hQ 0#64 stl1 ar2 cs2.length dRes2 ml2 (Or.inl rfl) hwf1 hExt01 hwf2
                          hExt02 hCons02).2 rfl
                          (hPackFail stl1 (csL.set i.toNat ch) esL' ml2 hExt01 (by simp [hcsLL])
                            hesL'Len (by framecalc using hml2R))
                    · have hnv0 : A.nvars = 0 := by
                        have : (BitVec.ofNat 64 A.nvars).toNat = 0 := by simpa using hnvZero
                        rw [hnvANat] at this; exact this
                      have hu32' : mpolyExpsU32 (targetTerms.take (i.toNat + 1)) := by
                        intro u hu x hx
                        have hlenU : u.exp.length = 0 := by
                          have hmT := List.mem_of_mem_take hu
                          simp only [targetTerms, List.mem_map] at hmT
                          rcases hmT with ⟨v, hv, rfl⟩
                          dsimp only
                          rw [mpolyExpAdd_length _ _ (by rw [hlenEA v hv, hexpMapLen]), hlenEA v hv,
                              hnv0]
                        rw [List.eq_nil_of_length_eq_zero hlenU] at hx; cases hx
                      exact hJ2 (storeMem ml1 i64 (cR2 + i * 8#64) ch)
                        ⟨esL, hesLL, by simp [hnv0], hu32', by framecalc using hml1a⟩
                · fbranch hcEq1 hcNe1
                  · have hcVal1 : c = 1 := (BigInt.Denotes.eq_three_iff hdc).mp hcEq1
                    refine ⟨cA2, hldCA, hsA2[i.toNat]'(by omega), hldAi, ?_⟩
                    exact hJ (hsA2[i.toNat]'(by omega)) ml
                      ⟨stl, hwfL, PoolState.Extends.refl stl,
                       Or.inr (by rw [hcVal1, Int.mul_one]; exact hdAi), hml⟩
                  · have hUnpL := mpolyCtxPtrs_unpack (by framecalc using hml :
                      (MpolyCtxPtrs ctx pool arena stl ar2 ⋆ _) ml)
                    refine ⟨cA2, hldCA, hsA2[i.toNat]'(by omega), hldAi, ?_⟩
                    refine wp_call_spec hMulOom ?_; dsimp only [vals, Arg.val]
                    refine ⟨stl, (A.terms[i.toNat]'hilt).coeff, c, _, hwfL, hdAi,
                      BigInt.Denotes.mono hExtL hdc, by framecalc using hUnpL, ?_⟩
                    dsimp only; intro res stl1 ml1 hwf1 hExtL1 hres hml1
                    have hCtx1 := mpolyCtxPtrs_pack (by framecalc using hml1 :
                      (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stl1 ⋆
                       FlintArenaAt arena ar2 ⋆ _) ml1)
                    exact hJ res ml1 ⟨stl1, hwf1, hExtL1, hres, by framecalc using hCtx1⟩
              · rw [hlenANat] at hige
                have hiEq : i.toNat = A.terms.length := by omega
                rw [hiEq] at hdenPref htkE hu32Pref
                obtain ⟨hstL, hpackR⟩ := mul_term_loop_exit_pack hcanA hu32A hnvALt hlenEA hexpLen
                  hcIntNz hALe hcs2Lt hlenA2 halA2 hltA2 hetA2 hdenA2 hDA2 hDR2' hExtL hcsLL hesLL
                  hdenPref htkE hu32Pref hml
                exact ⟨BitVec.ofNat 64 A.terms.length, hldLA, hstL,
                  (hQ 1#64 stl ar2 cs2.length dRes2 _ (Or.inr rfl) hwfL hExtL hwf2
                    hExt02 hCons02).1 rfl hpackR⟩
            · wp_unfold
              have hCtx2 := mpolyCtxPtrs_pack (by framecalc using hflatAll :
                (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆
                 FlintArenaAt arena ar2 ⋆ _) m2)
              exact hJ 0#64 m2 ⟨st, cs2, es2, hwfSt, PoolState.Extends.refl st, Nat.zero_le _,
                rfl, hes2Len, by simp [BigIntListDenotes], by simp,
                fun _ h => by simp at h, by framecalc using hCtx2⟩
          · subst h0
            wp_unfold; refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
            have hCtx2 := mpolyCtxPtrs_pack (by framecalc using hm2 :
              (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆
               FlintArenaAt arena ar2 ⋆ _) m2)
            have hSl2 := withDom_mono_pred (P' := FmpzMpolySlotCap resPtr cs1.length)
              (fun _ hb => fmpzMpolySlotCapNv_to_slotCap ⟨n1, cs1, es1, rfl, hb⟩)
              (by framecalc using hCtx2 : (WithDom
                    (FmpzMpolyBufAt resPtr A.nvars n1 cs1 es1) dRes2 ⋆ _) m2)
            exact (hQ 0#64 st ar2 cs1.length dRes2 m2 (Or.inl rfl) hwfSt (PoolState.Extends.refl st)
              hwf2 hExt02 hCons02).2 rfl (by framecalc using hSl2)
        · wp_unfold; refine ⟨BitVec.ofNat 64 nvRes, hldNvR, ?_⟩
          fbranch hnvNe hnvEq
          · obtain ⟨hs0, hs1, hs2, ar1, dRes1, hwf1, hExt1, hcons1, hpack1⟩ :=
              mul_term_reset_nv_nz hwfAr hnvALt hcsRLt hesRBytesLt hDR hflatR
            exact ⟨hs0, hs1, hs2, hJ1 _ ⟨ar1, 0, [], [], dRes1, hwf1, hExt1, hcons1, hpack1⟩⟩
          · have hnvEqNat : nvRes = A.nvars := by
              have := congrArg BitVec.toNat hnvEq; rw [hnvRNat, hnvANat] at this; exact this
            subst hnvEqNat
            have hCtx0 := mpolyCtxPtrs_pack (by framecalc using hmBufR :
              (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆
               FlintArenaAt arena ar ⋆ _) m)
            exact hJ1 m ⟨ar, nR, csR, esR, dRes, hwfAr, ArenaState.Extends.refl ar,
              ArenaState.Conserves.refl ar dRes, by framecalc using hCtx0⟩

end

end LeanQbe.T.Examples.Flint.Proofs
