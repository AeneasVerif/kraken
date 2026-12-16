/-
Copyright (c) 2026 LeanQbe Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanQbe Contributors
-/
module

public import LeanQbe.T.Examples.Flint.Src.FmpzMpoly
public import LeanQbe.T.Examples.Flint.Spec.FmpzMpolyFull
import LeanQbe.T.Examples.Flint.Proofs.FrameCalcKit
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Examples.Flint.Proofs.PolyHeap
import LeanQbe.T.Examples.Flint.Proofs.FmpzMpolyMath
import LeanQbe.T.Examples.Flint.Proofs.FmpzMpolyHeap
import LeanQbe.T.Examples.Flint.Proofs.FmpzMpolyBin
import LeanQbe.T.Examples.Flint.Proofs.FmpzMpolyRing
import LeanQbe.T.Examples.Flint.Proofs.FmpzMpolyMul
import LeanQbe.T.Examples.Flint.Proofs.FmpzMpolyDiv
import LeanQbe.T.Examples.Flint.Proofs.FmpzMpolyIdealHelpers
import LeanQbe.T.Examples.Flint.Proofs.FmpzMpolyQCore
import LeanQbe.T.Examples.Flint.Proofs.FmpzMpolyQBin
import LeanQbe.T.Std.BigNum.Proofs.BigIntMath
import LeanQbe.T.Std.BigNum.Proofs.BigRatMath

/-!
# FLINT `fmpz_mpoly_q`: Multiplication, Inversion & Division WP Proofs (`41`, `42`, `43`)

Weakest-precondition proofs (`<= std3`, `0` `sorry`, `set_option framecalc.check true`) for:
* `41` `fmpz_mpoly_q_mul` — dual-mode (disjoint ∨ aliasing-safe `QBinPre`) exact fraction product.
* `42` `fmpz_mpoly_q_inv` — dual-mode (disjoint ∨ aliasing-safe `QUnaryPre`) exact reciprocal.
* `43` `fmpz_mpoly_q_div` — dual-mode (disjoint ∨ aliasing-safe `QBinPre`) exact fraction quotient.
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

/-! ## 1. Reusable `q_alloc_temp` Splitting & Temp-Retirement Helpers -/

theorem fmpzMpolyQEmptySlotNv_split {p : BitVec 64} {nv : Nat} {d : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (WithDom (FmpzMpolyQEmptySlotNv p nv) d ⋆ R) m) :
    ∃ dN dD : BitVec 64 → Prop,
      (∀ k, d k ↔ dN k ∨ dD k) ∧
      (WithDom (FmpzMpolySlotCap p 0) dN ⋆
       WithDom (FmpzMpolySlotCap (p + 40#64) 0) dD ⋆ R) m := by
  have h1 := withDom_mono_pred
    (P' := FmpzMpolyBufAt p nv 0 [] [] ⋆ FmpzMpolyBufAt (p + 40#64) nv 0 [] [])
    (fun _ h => h.2) hm
  obtain ⟨dN, dD, hdEq, hSp⟩ := withDom_sep_split h1
  have hN := withDom_mono_pred (P' := FmpzMpolySlotCap p 0)
    (fun _ hb => fmpzMpolySlotCapNv_to_slotCap ⟨0, [], [], rfl, hb⟩)
    (fperm% hSp : (WithDom (FmpzMpolyBufAt p nv 0 [] []) dN ⋆ _) m)
  have hD := withDom_mono_pred (P' := FmpzMpolySlotCap (p + 40#64) 0)
    (fun _ hb => fmpzMpolySlotCapNv_to_slotCap ⟨0, [], [], rfl, hb⟩)
    (fperm% hN : (WithDom (FmpzMpolyBufAt (p + 40#64) nv 0 [] []) dD ⋆ _) m)
  exact ⟨dN, dD, hdEq, fperm% hD⟩

theorem fmpzMpolyQ_retire_dom {ctx pool arena : BitVec 64} {st : PoolState} {ar0 ar : ArenaState}
    {P : Mem 64 → Prop} {dRes dRes' dOut : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hwf : ar.Wf) (hExt : ar0.Extends ar)
    (hCons : ar0.Conserves ar dRes (fun k => dRes' k ∨ dOut k))
    (hm : (MpolyCtxPtrs ctx pool arena st ar ⋆ WithDom P dOut ⋆ R) m) :
    ∃ ar' : ArenaState, ar'.Wf ∧ ar0.Extends ar' ∧ ar0.Conserves ar' dRes dRes' ∧
      (FlintPolyCtxAt ctx st ar' ⋆ R) m := by
  fsep_apply [mpolyCtxPtrs_unpack, withDom_sep_to_memDom (d := dOut),
    arena_absorb_memDom (D := dOut), mpolyCtxPtrs_pack (ctxPtr := ctx),
    mpolyCtxPtrs_to_at] at hm
  exact ⟨ar.retire dOut, ArenaState.Wf.retire hwf,
    ArenaState.Extends.trans hExt (ArenaState.Extends.retire _ _),
    arena_conserves_retire_tmp hCons, fperm% hm⟩

theorem fmpzMpolyQ_retire_arena_dom {ctx pool arena : BitVec 64} {st : PoolState}
    {ar0 ar : ArenaState} {P : Mem 64 → Prop} {dRes dRes' dOut : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hwf : ar.Wf) (hExt : ar0.Extends ar)
    (hCons : ar0.Conserves ar dRes (fun k => dRes' k ∨ dOut k))
    (hm : (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆
      FlintArenaAt arena ar ⋆ WithDom P dOut ⋆ R) m) :
    ∃ ar' : ArenaState, ar'.Wf ∧ ar0.Extends ar' ∧ ar0.Conserves ar' dRes dRes' ∧
      (FlintPolyCtxAt ctx st ar' ⋆ R) m :=
  fmpzMpolyQ_retire_dom hwf hExt hCons
    (by have h := mpolyCtxPtrs_pack (m := m) (fperm% hm); fperm h)

theorem fmpzMpolyQ_retire_two_dom {ctx pool arena : BitVec 64} {st : PoolState}
    {ar0 ar : ArenaState} {P1 P2 : Mem 64 → Prop} {dRes dRes' d1 d2 : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hwf : ar.Wf) (hExt : ar0.Extends ar)
    (hCons : ar0.Conserves ar dRes (fun k => dRes' k ∨ d1 k ∨ d2 k))
    (hm : (MpolyCtxPtrs ctx pool arena st ar ⋆ WithDom P1 d1 ⋆ WithDom P2 d2 ⋆ R) m) :
    ∃ ar' : ArenaState, ar'.Wf ∧ ar0.Extends ar' ∧ ar0.Conserves ar' dRes dRes' ∧
      (FlintPolyCtxAt ctx st ar' ⋆ R) m := by
  have hM := withDom_sep_merge (fperm% hm : (WithDom P1 d1 ⋆ WithDom P2 d2 ⋆ _) m)
  exact fmpzMpolyQ_retire_dom hwf hExt hCons (fperm% hM)

theorem fmpzMpolyQBinPre_pair_denA_numB {st : PoolState} {dstPtr resPtr aPtr bPtr : BitVec 64}
    {A B : FmpzMpolyQ} {alDst : Nat} {dDst dRes : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (WithDom (FmpzMpolySlotCap dstPtr alDst) dDst ⋆
      FmpzMpolyQBinPre st resPtr aPtr bPtr A B dRes ⋆ R) m) :
    ∃ (al1 al2 : Nat) (d1 d2 : BitVec 64 → Prop) (F : PoolState → Mem 64 → Prop),
      (FmpzMpolyBinCapPre st dstPtr (aPtr + 40#64) bPtr A.den B.num alDst al1 al2 dDst d1 d2 ⋆
       F st ⋆ R) m ∧
      (∀ st1 st2 m1, st1.Extends st2 → F st1 m1 → F st2 m1) ∧
      (∀ st' Res alDst' dDst' m' R', st.Extends st' →
        (FmpzMpolyBinCapPost st' dstPtr (aPtr + 40#64) bPtr A.den B.num Res alDst' al1 al2
          dDst' d1 d2 ⋆ F st' ⋆ R') m' →
        (WithDom (FmpzMpolyAtCap st' dstPtr Res alDst') dDst' ⋆
         FmpzMpolyQBinPre st' resPtr aPtr bPtr A B dRes ⋆ R') m') ∧
      (∀ st' alDst' dDst' m' R', st.Extends st' →
        (FmpzMpolyBinCapFail st' dstPtr (aPtr + 40#64) bPtr A.den B.num alDst' al1 al2
          dDst' d1 d2 ⋆ F st' ⋆ R') m' →
        (WithDom (FmpzMpolySlotCap dstPtr alDst') dDst' ⋆
         FmpzMpolyQBinPre st' resPtr aPtr bPtr A B dRes ⋆ R') m') := by
  have hSw := fmpzMpolyQBinPre_swap_ab (fperm% hm :
    (FmpzMpolyQBinPre st resPtr aPtr bPtr A B dRes ⋆ _) m)
  obtain ⟨al1, al2, d1, d2, F, hPre, hFm, hPost, hFail⟩ :=
    fmpzMpolyQBinPre_pair_numA_denB (fperm% hSw :
      (WithDom (FmpzMpolySlotCap dstPtr alDst) dDst ⋆
       FmpzMpolyQBinPre st resPtr bPtr aPtr B A dRes ⋆ R) m)
  have hDisj : dstPtr ≠ bPtr ∧ dstPtr ≠ aPtr + 40#64 ∧ bPtr ≠ aPtr + 40#64 := by
    by_cases h1' : dstPtr = bPtr
    · subst h1'
      exfalso; rcases fmpzMpolyQBinPre_view_ab (fperm% hm :
          (FmpzMpolyQBinPre st resPtr aPtr dstPtr A B dRes ⋆ _) m) with
          ⟨hab, _, dA', _, hQ, _, _⟩ | ⟨_, _, dB', _, hQ, _, _⟩
      · subst hab
        fsep_apply [
          fun (m0 : Mem 64) (hw : WithDom (FmpzMpolySlotCap aPtr alDst) dDst m0) =>
            fmpzMpolySlotCap_to_slot hw.1,
          fun (m0 : Mem 64) (hw : WithDom (FmpzMpolyQAt st aPtr A) dA' m0) => hw.1.2] at hQ
        exact fmpzMpolySlot_at_ne (m := m) (p := aPtr) (q := aPtr) (A := A.num) (fperm% hQ) rfl
      · fsep_apply [
          fun (m0 : Mem 64) (hw : WithDom (FmpzMpolySlotCap dstPtr alDst) dDst m0) =>
            fmpzMpolySlotCap_to_slot hw.1,
          fun (m0 : Mem 64) (hw : WithDom (FmpzMpolyQAt st dstPtr B) dB' m0) => hw.1.2] at hQ
        exact fmpzMpolySlot_at_ne (m := m) (p := dstPtr) (q := dstPtr) (A := B.num) (fperm% hQ) rfl
    · by_cases h2' : dstPtr = aPtr + 40#64
      · subst h2'; exfalso; rcases fmpzMpolyQBinPre_view_ab (fperm% hm :
            (FmpzMpolyQBinPre st resPtr aPtr bPtr A B dRes ⋆ _) m) with
            ⟨_, _, dA', _, hQ, _, _⟩ | ⟨_, dA', _, _, hQ, _, _⟩
        · fsep_apply [
            fun (m0 : Mem 64) (hw : WithDom (FmpzMpolySlotCap (aPtr + 40#64) alDst) dDst m0) =>
              fmpzMpolySlotCap_to_slot hw.1,
            fun (m0 : Mem 64) (hw : WithDom (FmpzMpolyQAt st aPtr A) dA' m0) => hw.1.2] at hQ
          exact fmpzMpolySlot_at_ne (m := m) (p := aPtr + 40#64) (q := aPtr + 40#64)
            (A := A.den) (fperm% hQ) rfl
        · fsep_apply [
            fun (m0 : Mem 64) (hw : WithDom (FmpzMpolySlotCap (aPtr + 40#64) alDst) dDst m0) =>
              fmpzMpolySlotCap_to_slot hw.1,
            fun (m0 : Mem 64) (hw : WithDom (FmpzMpolyQAt st aPtr A) dA' m0) => hw.1.2] at hQ
          exact fmpzMpolySlot_at_ne (m := m) (p := aPtr + 40#64) (q := aPtr + 40#64)
            (A := A.den) (fperm% hQ) rfl
      · by_cases h3' : bPtr = aPtr + 40#64
        · subst h3'; exfalso; rcases fmpzMpolyQBinPre_view_ab (fperm% hm :
              (FmpzMpolyQBinPre st resPtr aPtr (aPtr + 40#64) A B dRes ⋆ _) m) with
              ⟨hab, _, _, _, _, _, _⟩ | ⟨_, dA', dB', _, hQ, _, _⟩
          · exfalso; have h2 := congrArg BitVec.toNat hab
            rw [BitVec.toNat_add] at h2
            change aPtr.toNat = (aPtr.toNat + 40) % 2 ^ 64 at h2; omega
          · fsep_apply [
              fun (m0 : Mem 64) (hw : WithDom (FmpzMpolyQAt st aPtr A) dA' m0) => hw.1.2,
              fun (m0 : Mem 64) (hw : WithDom (FmpzMpolyQAt st (aPtr + 40#64) B) dB' m0) =>
                hw.1.2] at hQ
            exact fmpzMpolyAt_at_ne (m := m) (p := aPtr + 40#64) (q := aPtr + 40#64)
              (A := A.den) (B := B.num) (fperm% hQ) rfl
        · exact ⟨h1', h2', h3'⟩
  rcases hDisj with ⟨h1, h2, h3⟩
  have h3' : aPtr + 40#64 ≠ bPtr := Ne.symm h3
  refine ⟨al2, al1, d2, d1, F, ?_, hFm, ?_, ?_⟩
  · unfold FmpzMpolyBinCapPre at hPre ⊢; simp only [h1, h2, h3, h3', ↓reduceIte] at hPre ⊢
    fperm hPre
  · intro st' Res alDst' dDst' m' R' hExt hm'
    unfold FmpzMpolyBinCapPost FmpzMpolyBinCapRest at hm'
    simp only [h1, h2, h3', ↓reduceIte] at hm'
    have hP := hPost st' Res alDst' dDst' m' R' hExt (by
      unfold FmpzMpolyBinCapPost FmpzMpolyBinCapRest; simp only [h1, h2, h3, ↓reduceIte];
      fperm hm')
    have hSwBack := fmpzMpolyQBinPre_swap_ab (fperm% hP :
      (FmpzMpolyQBinPre st' resPtr bPtr aPtr B A dRes ⋆ _) m')
    fperm hSwBack
  · intro st' alDst' dDst' m' R' hExt hm'
    unfold FmpzMpolyBinCapFail FmpzMpolyBinCapRest at hm'
    simp only [h1, h2, h3', ↓reduceIte] at hm'
    have hF := hFail st' alDst' dDst' m' R' hExt (by
      unfold FmpzMpolyBinCapFail FmpzMpolyBinCapRest; simp only [h1, h2, h3, ↓reduceIte];
      fperm hm')
    have hSwBack := fmpzMpolyQBinPre_swap_ab (fperm% hF :
      (FmpzMpolyQBinPre st' resPtr bPtr aPtr B A dRes ⋆ _) m')
    fperm hSwBack

/-! ## 2. `fmpz_mpoly_q_mul` (`41`) WP Proofs -/

private theorem fmpz_mpoly_q_mul_alias_wp (Γ : Env)
    (hQZero : Γ.Has "fmpz_mpoly_q_zero" fmpzMpolyQZeroSpec)
    (hQAlloc : Γ.Has "fmpz_mpoly_q_alloc_temp" fmpzMpolyQAllocTempSpec)
    (hMulCap : Γ.Has "fmpz_mpoly_mul" fmpzMpolyMulCapSpec)
    (hQCanon : Γ.Has "fmpz_mpoly_q_canonicalise" fmpzMpolyQCanonicalisePtrsSpec)
    (hQSet : Γ.Has "fmpz_mpoly_q_set" fmpzMpolyQSetSpec) :
    ∀ xs m Q X, fmpzMpolyQMulAliasSpec xs m Q X →
      Func.wp Γ fmpz_mpoly_q_mul.body xs m Q X := by
  rintro ⟨ctx, resPtr, aPtr, bPtr, ⟨⟩⟩ m Q X ⟨st, ar, A, B, dRes, R, hwfSt, hwfAr, hnvEq, hm, hQ⟩
  obtain ⟨pool, arena,
        hCtx⟩ := mpolyCtxAt_to_ptrs (fperm% hm : (FlintPolyCtxAt ctx st ar ⋆ _) m)
  have hUnpCtx := mpolyCtxPtrs_unpack hCtx
  obtain ⟨hcanA, hnvALt, hANLt, hADLt, hldNvA, hldAN, hldAD⟩ :=
    fmpzMpolyQBinPre_read_a (m := m) (fperm% hUnpCtx)
  obtain ⟨hcanB, hnvBLt, hBNLt, hBDLt, hldNvB, hldBN, hldBD⟩ :=
    fmpzMpolyQBinPre_read_b (m := m) (fperm% hUnpCtx)
  have hldAr : loadVal m i64 (ctx + 8#64) = some arena :=
    loadVal_cell64 (fperm% hUnpCtx)
  have hnvANat : (BitVec.ofNat 64 A.num.nvars).toNat = A.num.nvars := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnvALt]
  have hANNat : (BitVec.ofNat 64 A.num.terms.length).toNat = A.num.terms.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hBNNat : (BitVec.ofNat 64 B.num.terms.length).toNat = B.num.terms.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hADNe0 : BitVec.ofNat 64 A.den.terms.length ≠ 0#64 := fun h => hcanA.2.2.2.1
    (List.eq_nil_of_length_eq_zero (by
      have := congrArg BitVec.toNat h;
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this; exact this))
  have hBDNe0 : BitVec.ofNat 64 B.den.terms.length ≠ 0#64 := fun h => hcanB.2.2.2.1
    (List.eq_nil_of_length_eq_zero (by
      have := congrArg BitVec.toNat h;
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this; exact this))
  have hpA56 : aPtr + 40#64 + 16#64 = aPtr + 56#64 := by rw [BitVec.add_assoc]; rfl
  have hpB56 : bPtr + 40#64 + 16#64 = bPtr + 56#64 := by rw [BitVec.add_assoc]; rfl
  rw [hpA56] at hldAD; rw [hpB56] at hldBD
  dsimp only [Func.wp, fmpz_mpoly_q_mul, fmpz_mpoly_q_mul_body]
  fsteps_straight; refine ⟨BitVec.ofNat 64 A.num.nvars, hldNvA, ?_⟩
  fsteps_straight; refine ⟨BitVec.ofNat 64 B.num.nvars, hldNvB, ?_⟩
  fguard_split h => exact absurd (by rw [hnvEq]) h
  fsteps_straight; refine ⟨BitVec.ofNat 64 A.den.terms.length, hldAD, ?_⟩; fguard
  fsteps_straight; refine ⟨BitVec.ofNat 64 B.den.terms.length, hldBD, ?_⟩; fguard
  fsteps_straight; refine ⟨arena, hldAr, ?_⟩
  fsteps_straight; refine ⟨BitVec.ofNat 64 A.num.nvars, hldNvA, ?_⟩; fsteps_straight
  refine wp_join0_same (A.num.terms = [] ∨ B.num.terms = []) (fun _ hZero => ?_) (fun Jz hJz => ?_)
  · fsteps_straight
    have hExtR := fmpzMpolyQBinPre_extract_res (fperm% hUnpCtx :
      (FmpzMpolyQBinPre st resPtr aPtr bPtr A B dRes ⋆ _) m)
    obtain ⟨dRN, dRD, hdREq, hSpR⟩ := withDom_sep_split (by
      unfold FmpzMpolyQSlot at hExtR; fperm hExtR :
      (WithDom (FmpzMpolySlot resPtr ⋆ FmpzMpolySlot (resPtr + 40#64)) dRes ⋆ _) m)
    obtain ⟨alRN, hRNC⟩ :=
      fmpzMpolySlot_withDom_to_cap (fperm% hSpR : (WithDom (FmpzMpolySlot resPtr) dRN ⋆
            _) m)
    obtain ⟨nvRN, hRNNv⟩ :=
      fmpzMpolySlotCap_withDom_to_nv
        (fperm% hRNC : (WithDom (FmpzMpolySlotCap resPtr alRN) dRN ⋆ _) m)
    obtain ⟨hnvRLt, hldNvR, hSameR, hDiffR⟩ := fmpzMpolySlotCapNv_align_nvars hwfAr hnvALt
      (fperm% hRNNv : (FlintArenaAt arena ar ⋆
            WithDom (FmpzMpolySlotCapNv resPtr nvRN alRN) dRN ⋆ _) m)
    have hnvRNat : (BitVec.ofNat 64 nvRN).toNat = nvRN := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnvRLt]
    refine wp_join0 (fun m1 =>
        ∃ (ar1 : ArenaState) (alRN1 : Nat) (dRN1 : BitVec 64 → Prop),
          ar1.Wf ∧ ar.Extends ar1 ∧ ar.Conserves ar1 dRN dRN1 ∧
          (FlintArenaAt arena ar1 ⋆ WithDom (FmpzMpolySlotCapNv resPtr A.num.nvars alRN1) dRN1 ⋆
           WithDom (FmpzMpolySlot (resPtr + 40#64)) dRD ⋆
           FmpzMpolyQBinRest st resPtr aPtr bPtr A B ⋆
           cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆ R) m1)
      (fun _ m1 ⟨ar1, alRN1, dRN1, hwf1, hExt01, hCons01, hm1⟩ => ?_) (fun J0 hJ0 => ?_)
    · fsteps_straight
      have hN0 := withDom_mono_pred (P' := FmpzMpolySlotNv resPtr A.num.nvars)
        (fun _ hs => ⟨alRN1,
              hs⟩) (fperm% hm1 : (WithDom
                    (FmpzMpolySlotCapNv resPtr A.num.nvars alRN1) dRN1 ⋆ _) m1)
      have hQSl := withDom_sep_merge (fperm% hN0 :
        (WithDom (FmpzMpolySlotNv resPtr A.num.nvars) dRN1 ⋆
          WithDom (FmpzMpolySlot (resPtr + 40#64)) dRD ⋆ _) m1)
      have hConsR1 : ar.Conserves ar1 dRes (fun k => dRN1 k ∨ dRD k) :=
        arena_conserves_dom_iff (fun k => (hdREq k).symm) (fun _ =>
              Iff.rfl) (arena_conserves_pair_left hCons01)
      refine wp_call_spec hQZero ?_; dsimp only [vals, Arg.val]
      refine ⟨st, ar1, A.num.nvars, fun k => dRN1 k ∨ dRD k, _, hwfSt, hwf1,
        by unfold FmpzMpolyQSlotNv; fperm hQSl, ?_⟩
      dsimp only; intro rc ar2 dRes2 m2 _ hwf2 hExt12 hCons12
      have hExt02 := ArenaState.Extends.trans hExt01 hExt12
      have hCons02 := arena_conserves_trans_dom hExt01 hExt12 hwf2 hConsR1 hCons12
      refine ⟨fun h1 hm2 => ?_, fun h0 hm2 => ?_⟩
      · subst h1; fsteps_straight
        have hCtx2 := mpolyCtxPtrs_to_at (mpolyCtxPtrs_pack (m := m2) (fperm% hm2))
        have hPost : (FlintPolyCtxAt ctx st ar2 ⋆
            FmpzMpolyQBinPost st resPtr aPtr bPtr A B ⟨mpolyZero A.num.nvars,
                  mpolyOne A.num.nvars⟩ dRes2 ⋆ R) m2 := by
          unfold FmpzMpolyQBinPost; fperm hCtx2
        exact (hQ 1#64 st ar2 dRes2 m2 (Or.inr rfl) hwfSt (PoolState.Extends.refl st)
          hwf2 hExt02 hCons02).1 rfl _ (mpolyQEquiv_mul_zero hcanA hcanB hnvEq hZero) hPost
      · subst h0; fsteps_straight
        have hCtx2 := mpolyCtxPtrs_to_at (mpolyCtxPtrs_pack (m := m2) (fperm% hm2))
        have hFail : (FlintPolyCtxAt ctx st ar2 ⋆ FmpzMpolyQBinFail st resPtr aPtr bPtr A B dRes2 ⋆
              R) m2 := by
          unfold FmpzMpolyQBinFail; fperm hCtx2
        exact (hQ 0#64 st ar2 dRes2 m2 (Or.inl rfl) hwfSt (PoolState.Extends.refl st)
          hwf2 hExt02 hCons02).2 rfl hFail
    · fsteps_straight; refine ⟨BitVec.ofNat 64 nvRN, hldNvR, ?_⟩
      fbranch hne heq
      · obtain ⟨hs0, hs1, hs2, ar1, dRN1, hwf1, hExt1, hCons1,
            hm1⟩ := hDiffR (fun h => hne (by rw [h]))
        fsteps_straight; refine ⟨hs0, ?_⟩; fsteps_straight; refine ⟨hs1, ?_⟩
        fsteps_straight; refine ⟨hs2, ?_⟩; fsteps_straight; dsimp only [Arg.val]
        exact hJ0 _ ⟨ar1, 0, dRN1, hwf1, hExt1, hCons1, fperm% hm1⟩
      · fsteps_straight
        have heqNat : nvRN = A.num.nvars := by
          have := congrArg BitVec.toNat heq; rw [hnvRNat, hnvANat] at this; exact this
        have hSR := hSameR heqNat
        exact hJ0 m ⟨ar, alRN, dRN, hwfAr, ArenaState.Extends.refl ar,
          ArenaState.Conserves.refl ar dRN, fperm% hSR⟩
  · fsteps_straight; refine ⟨BitVec.ofNat 64 A.num.terms.length, hldAN, ?_⟩
    fbranch hA0 hANz
    · fsteps_straight
      exact hJz (Or.inl (List.eq_nil_of_length_eq_zero (by
        have := congrArg BitVec.toNat hA0; rw [hANNat] at this; exact this)))
    · fsteps_straight; refine ⟨BitVec.ofNat 64 B.num.terms.length, hldBN, ?_⟩
      fbranch hB0 hBNz
      · fsteps_straight
        exact hJz (Or.inr (List.eq_nil_of_length_eq_zero (by
          have := congrArg BitVec.toNat hB0; rw [hBNNat] at this; exact this)))
      · fsteps_straight
        -- Nonzero case: out = q_alloc_temp(arena, nv)
        refine wp_call_spec hQAlloc ?_; dsimp only [vals, Arg.val]
        refine ⟨ar, _, hwfAr, fperm% hUnpCtx, ?_⟩
        dsimp only; intro out ar1 dOut m1 hwf1 hExt01
        refine ⟨fun h0 harEq hm1 => ?_, fun hnz hConsOut hm1 => ?_⟩
        · subst h0; rcases harEq.symm with rfl; fguard; fsteps_straight
          fsep_apply [mpolyCtxPtrs_pack (ctxPtr := ctx), mpolyCtxPtrs_to_at,
            fmpzMpolyQBinPre_to_fail] at hm1
          exact (hQ 0#64 st ar dRes m1 (Or.inl rfl) hwfSt (PoolState.Extends.refl st)
            hwfAr (ArenaState.Extends.refl ar) (ArenaState.Conserves.refl ar dRes)).2 rfl
            (fperm% hm1)
        · fguard; fsteps_straight
          rw [hnvANat] at hm1
          obtain ⟨dON, dOD, hdOEq, hOSp⟩ := fmpzMpolyQEmptySlotNv_split
            (fperm% hm1 : (WithDom (FmpzMpolyQEmptySlotNv out A.num.nvars) dOut ⋆ _) m1)
          have hCons1 := arena_conserves_q_init (dRes := dRes) hExt01 hConsOut hdOEq
          -- mul(&out->num, &a->num, &b->num)
          obtain ⟨al1, al2, d1, d2, F1, hPre1, hF1m, hPost1, hFail1⟩ :=
            fmpzMpolyQBinPre_pair_num (fperm% hOSp :
              (WithDom (FmpzMpolySlotCap out 0) dON ⋆
                FmpzMpolyQBinPre st resPtr aPtr bPtr A B dRes ⋆ _) m1)
          have hCtx1 := mpolyCtxPtrs_pack (m := m1) (fperm% hPre1)
          refine wp_call_spec hMulCap ?_; dsimp only [vals, Arg.val]
          refine ⟨pool, arena, st, ar1, A.num, B.num, 0, al1, al2, dON, d1, d2, _,
            hwfSt, hwf1, hnvEq, fperm% hCtx1, ?_⟩
          dsimp only; intro rc1 st2 ar2 alON2 dON2 m2 _ hwfSt2 hExtSt12 hwfAr2 hExtAr12 hCons12
          have hExtAr02 := ArenaState.Extends.trans hExt01 hExtAr12
          have hCons02 : ar.Conserves ar2 dRes (fun k => dRes k ∨ dON2 k ∨ dOD k) :=
            arena_conserves_trans_dom hExt01 hExtAr12 hwfAr2 hCons1
              (arena_conserves_pair_right (arena_conserves_pair_left hCons12))
          refine ⟨fun h1 hm2 => ?_, fun h0 hm2 => ?_⟩
          · subst h1; fguard; fsteps_straight
            have hF1 :=
              sep_mono (M := m2) (P := F1 st) (P' := F1 st2) (fun _ h => hF1m st st2 _ hExtSt12 h)
              (fperm% hm2)
            have hRest1 :=
              hPost1 st2 (mpolyMul A.num B.num) alON2 dON2 m2 _ hExtSt12 (fperm% hF1)
            -- mul(&out->den, &a->den, &b->den)
            obtain ⟨al3, al4, d3, d4, F2, hPre2, hF2m, hPost2, hFail2⟩ :=
              fmpzMpolyQBinPre_pair_den (fperm% hRest1 :
                (WithDom (FmpzMpolySlotCap (out + 40#64) 0) dOD ⋆
                 FmpzMpolyQBinPre st2 resPtr aPtr bPtr A B dRes ⋆ _) m2)
            refine wp_call_spec hMulCap ?_; dsimp only [vals, Arg.val, lift2]
            refine ⟨pool, arena, st2, ar2, A.den, B.den, 0, al3, al4, dOD, d3, d4, _,
              hwfSt2, hwfAr2, by rw [← hcanA.1, ← hcanB.1, hnvEq], fperm% hPre2, ?_⟩
            dsimp only; intro rc2 st3 ar3 alOD3 dOD3 m3 _ hwfSt3 hExtSt23 hwfAr3 hExtAr23 hCons23
            have hExtSt03 := PoolState.Extends.trans hExtSt12 hExtSt23
            have hExtAr03 := ArenaState.Extends.trans hExtAr02 hExtAr23
            have hCons03 : ar.Conserves ar3 dRes (fun k => dRes k ∨ dON2 k ∨ dOD3 k) :=
              arena_conserves_trans_dom hExtAr02 hExtAr23 hwfAr3 hCons02
                (arena_conserves_pair_right (arena_conserves_pair_right hCons23))
            refine ⟨fun h1 hm3 => ?_, fun h0 hm3 => ?_⟩
            · subst h1; fguard; fsteps_straight
              have hF2 :=
                sep_mono (M := m3) (P := F2 st2) (P' :=
                      F2 st3) (fun _ h => hF2m st2 st3 _ hExtSt23 h)
                (fperm% hm3)
              have hRest2 :=
                hPost2 st3 (mpolyMul A.den B.den) alOD3 dOD3 m3 _ hExtSt23 (fperm% hF2)
              have hON3 :=
                sep_mono (M := m3) (P :=
                      WithDom (FmpzMpolyAtCap st2 out (mpolyMul A.num B.num) alON2) dON2)
                (P' := WithDom (FmpzMpolyAt st3 out (mpolyMul A.num B.num)) dON2)
                (fun _ hw => ⟨fmpzMpolyAtCap_to_at (FmpzMpolyAtCap.mono hExtSt23 hw.1),
                      hw.2⟩) (fperm% hRest2)
              have hOD3 := withDom_mono_pred (fun _ ha => fmpzMpolyAtCap_to_at ha)
                (fperm% hON3 : (WithDom (FmpzMpolyAtCap st3 (out +
                  40#64) (mpolyMul A.den B.den) alOD3) dOD3 ⋆ _) m3)
              have hOM := withDom_sep_merge (fperm% hOD3 :
                (WithDom (FmpzMpolyAt st3 out (mpolyMul A.num B.num)) dON2 ⋆
                 WithDom (FmpzMpolyAt st3 (out + 40#64) (mpolyMul A.den B.den)) dOD3 ⋆ _) m3)
              have hDenNe : (mpolyMul A.den B.den).terms ≠ [] :=
                mpolyMul_ne_zero hcanA.2.2.1 hcanB.2.2.1
                  (by rw [← hcanA.1, ← hcanB.1, hnvEq]) hcanA.2.2.2.1 hcanB.2.2.2.1
              have hRawOut := withDom_mono_pred
                (P' := FmpzMpolyQRawAt st3 out ⟨mpolyMul A.num B.num, mpolyMul A.den B.den⟩)
                (fun _ h => ⟨by dsimp [mpolyMul, mpolyCanon]; exact hcanA.1, hDenNe, h⟩) hOM
              -- q_canonicalise(ctx, out)
              refine wp_call_spec hQCanon ?_; dsimp only [vals, Arg.val]
              refine ⟨pool, arena, st3, ar3, ⟨mpolyMul A.num B.num, mpolyMul A.den B.den⟩,
                fun k => dON2 k ∨ dOD3 k, _, hwfSt3, hwfAr3, fperm% hRawOut, ?_⟩
              dsimp only; intro rc3 st4 ar4 dOut4 m4 _ hwfSt4 hExtSt34 hwfAr4 hExtAr34 hCons34
              have hExtSt04 := PoolState.Extends.trans hExtSt03 hExtSt34
              have hExtAr04 := ArenaState.Extends.trans hExtAr03 hExtAr34
              have hCons04 : ar.Conserves ar4 dRes (fun k => dRes k ∨ dOut4 k) :=
                arena_conserves_trans_dom hExtAr03 hExtAr34 hwfAr4 hCons03
                  (arena_conserves_pair_right hCons34)
              refine ⟨fun h1 Out hEqOut hm4 => ?_, fun h0 hm4 => ?_⟩
              · subst h1; fguard; fsteps_straight
                fsep_apply [mpolyCtxPtrs_unpack, FmpzMpolyQBinPre.mono hExtSt34,
                  fmpzMpolyQBinPre_extract_res] at hm4
                have hNeRO : resPtr ≠ out := fmpzMpolyQSlot_at_ne (m := m4) (by
                  have h0 := hm4
                  fsep_apply [
                    fun (m0 : Mem 64) (hw : WithDom (FmpzMpolyQSlot resPtr) dRes m0) => hw.1,
                    fun (m0 : Mem 64) (hw : WithDom (FmpzMpolyQAt st4 out Out) dOut4 m0) =>
                      hw.1] at h0
                  fperm h0)
                have hSetPre : (FmpzMpolyQUnaryPre st4 resPtr out Out dRes dOut4 ⋆
                    (FlintArenaAt arena ar4 ⋆ FmpzMpolyQBinRest st4 resPtr aPtr bPtr A B ⋆
                     cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st4 ⋆ R)) m4 := by
                  unfold FmpzMpolyQUnaryPre; simp only [hNeRO, ↓reduceIte]; fperm hm4
                refine wp_call_spec hQSet ?_; dsimp only [vals, Arg.val]
                refine ⟨st4, ar4, Out, dRes, dOut4, _, hwfSt4, hwfAr4, fperm% hSetPre, ?_⟩
                dsimp only; intro rc4 ar5 dRes5 m5 _ hwfAr5 hExtAr45 hCons45
                have hExtAr05 := ArenaState.Extends.trans hExtAr04 hExtAr45
                have hCons05 : ar.Conserves ar5 dRes (fun k => dRes5 k ∨ dOut4 k) :=
                  arena_conserves_trans_dom hExtAr04 hExtAr45 hwfAr5 hCons04
                    (arena_conserves_pair_left hCons45)
                refine ⟨fun h1 hm5 => ?_, fun h0 hm5 => ?_⟩
                · subst h1; fsteps_straight
                  unfold FmpzMpolyQUnaryPost FmpzMpolyQUnaryRest at hm5;
                  simp only [hNeRO, ↓reduceIte] at hm5
                  obtain ⟨ar', hwf', hExt', hCons', hm'⟩ :=
                    fmpzMpolyQ_retire_arena_dom (m := m5) hwfAr5 hExtAr05 hCons05 (fperm% hm5)
                  have hPost : (FlintPolyCtxAt ctx st4 ar' ⋆
                      FmpzMpolyQBinPost st4 resPtr aPtr bPtr A B Out dRes5 ⋆ R) m5 := by
                    unfold FmpzMpolyQBinPost; fperm hm'
                  exact (hQ 1#64 st4 ar' dRes5 m5 (Or.inr rfl) hwfSt4 hExtSt04 hwf' hExt' hCons').1
                    rfl Out hEqOut hPost
                · subst h0; fsteps_straight
                  unfold FmpzMpolyQUnaryFail FmpzMpolyQUnaryRest at hm5;
                  simp only [hNeRO, ↓reduceIte] at hm5
                  obtain ⟨ar', hwf', hExt', hCons', hm'⟩ :=
                    fmpzMpolyQ_retire_arena_dom (m := m5) hwfAr5 hExtAr05 hCons05 (fperm% hm5)
                  have hFail : (FlintPolyCtxAt ctx st4 ar' ⋆
                      FmpzMpolyQBinFail st4 resPtr aPtr bPtr A B dRes5 ⋆ R) m5 := by
                    unfold FmpzMpolyQBinFail; fperm hm'
                  exact (hQ 0#64 st4 ar' dRes5 m5 (Or.inl rfl) hwfSt4 hExtSt04 hwf' hExt' hCons').2
                    rfl hFail
              · subst h0; fguard; fsteps_straight
                fsep_apply [FmpzMpolyQBinPre.mono hExtSt34] at hm4
                obtain ⟨ar', hwf', hExt', hCons', hm'⟩ :=
                  fmpzMpolyQ_retire_dom (m := m4) hwfAr4 hExtAr04 hCons04 (fperm% hm4)
                fsep_apply [fmpzMpolyQBinPre_to_fail] at hm'
                exact (hQ 0#64 st4 ar' dRes m4 (Or.inl rfl) hwfSt4 hExtSt04 hwf' hExt' hCons').2
                  rfl (fperm% hm')
            · subst h0; fguard; fsteps_straight
              have hF2 :=
                sep_mono (M := m3) (P := F2 st2) (P' :=
                      F2 st3) (fun _ h => hF2m st2 st3 _ hExtSt23 h)
                (fperm% hm3)
              have hRest2 := hFail2 st3 alOD3 dOD3 m3 _ hExtSt23 (fperm% hF2)
              obtain ⟨ar', hwf', hExt', hCons', hm'⟩ :=
                fmpzMpolyQ_retire_two_dom (m := m3) hwfAr3 hExtAr03 hCons03 (fperm% hRest2)
              fsep_apply [fmpzMpolyQBinPre_to_fail] at hm'
              exact (hQ 0#64 st3 ar' dRes m3 (Or.inl rfl) hwfSt3 hExtSt03 hwf' hExt' hCons').2
                rfl (fperm% hm')
          · subst h0; fguard; fsteps_straight
            have hF1 :=
              sep_mono (M := m2) (P := F1 st) (P' := F1 st2) (fun _ h => hF1m st st2 _ hExtSt12 h)
              (fperm% hm2)
            have hRest1 := hFail1 st2 alON2 dON2 m2 _ hExtSt12 (fperm% hF1)
            obtain ⟨ar', hwf', hExt', hCons', hm'⟩ :=
              fmpzMpolyQ_retire_two_dom (m := m2) hwfAr2 hExtAr02 hCons02 (fperm% hRest1)
            fsep_apply [fmpzMpolyQBinPre_to_fail] at hm'
            exact (hQ 0#64 st2 ar' dRes m2 (Or.inl rfl) hwfSt2 hExtSt12 hwf' hExt' hCons').2
              rfl (fperm% hm')

/-- `fmpz_mpoly_q_mul(ctx, res, a, b) -> {0, 1}`: dual-mode (disjoint ∨ aliasing-safe). -/
theorem fmpz_mpoly_q_mul_wp (Γ : Env)
    (hQZero : Γ.Has "fmpz_mpoly_q_zero" fmpzMpolyQZeroSpec)
    (hQAlloc : Γ.Has "fmpz_mpoly_q_alloc_temp" fmpzMpolyQAllocTempSpec)
    (hMulCap : Γ.Has "fmpz_mpoly_mul" fmpzMpolyMulCapSpec)
    (hQCanon : Γ.Has "fmpz_mpoly_q_canonicalise" fmpzMpolyQCanonicalisePtrsSpec)
    (hQSet : Γ.Has "fmpz_mpoly_q_set" fmpzMpolyQSetSpec) :
    ∀ xs m Q X, fmpzMpolyQMulFullSpec xs m Q X → Func.wp Γ fmpz_mpoly_q_mul.body xs m Q X := by
  intro xs m Q X h
  rcases h with hDisj | hAlias
  · rcases xs with ⟨ctx, res, a, b, ⟨⟩⟩
    rcases hDisj with ⟨st, ar, A, B, dRes, R, hwfSt, hwfAr, hnvEq, hm, hQ⟩
    obtain ⟨hNeRA, hNeRB, hNeAB, hPre⟩ := fmpzMpolyQBinPre_of_disj (fperm% hm :
      (WithDom (FmpzMpolyQSlot res) dRes ⋆ FmpzMpolyQAt st a A ⋆ FmpzMpolyQAt st b B ⋆ _) m)
    refine fmpz_mpoly_q_mul_alias_wp Γ hQZero hQAlloc hMulCap hQCanon hQSet _ m Q X
      ⟨st, ar, A, B, dRes, R, hwfSt, hwfAr, hnvEq, fperm% hPre, ?_⟩
    dsimp only; intro rc st' ar' dRes' m' hrc hwfSt' hExtSt' hwfAr' hExtAr' hCons'
    refine ⟨fun h1 Out hEq hm' => ?_, fun h0 hm' => ?_⟩
    · unfold FmpzMpolyQBinPost FmpzMpolyQBinRest at hm';
      simp only [hNeRA, hNeRB, hNeAB, ↓reduceIte] at hm'
      exact (hQ rc st' ar' dRes' m' hrc hwfSt' hExtSt' hwfAr' hExtAr' hCons').1 h1 Out hEq
        (fperm% hm')
    · unfold FmpzMpolyQBinFail FmpzMpolyQBinRest at hm';
      simp only [hNeRA, hNeRB, hNeAB, ↓reduceIte] at hm'
      exact (hQ rc st' ar' dRes' m' hrc hwfSt' hExtSt' hwfAr' hExtAr' hCons').2 h0
        (fperm% hm')
  · exact fmpz_mpoly_q_mul_alias_wp Γ hQZero hQAlloc hMulCap hQCanon hQSet xs m Q X hAlias

/-! ## 3. `fmpz_mpoly_q_inv` (`42`) WP Proofs -/

private theorem q_inv_read_lengths {ctx pool arena resPtr aPtr : BitVec 64}
    {st : PoolState} {ar : ArenaState} {A : FmpzMpolyQ} {dRes dA : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hUnpCtx : (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆
      FlintArenaAt arena ar ⋆ FmpzMpolyQUnaryPre st resPtr aPtr A dRes dA ⋆ R) m) :
    mpolyQIsCanonical A ∧ A.num.nvars < 2 ^ 64 ∧ A.num.terms.length < 2 ^ 56 ∧
    A.den.terms.length < 2 ^ 56 ∧
    loadVal m i64 (aPtr + 16#64) = some (BitVec.ofNat 64 A.num.terms.length) ∧
    loadVal m i64 (aPtr + 56#64) = some (BitVec.ofNat 64 A.den.terms.length) := by
  have hQA : ∃ F, (FmpzMpolyQAt st aPtr A ⋆ F) m := by
    unfold FmpzMpolyQUnaryPre at hUnpCtx
    by_cases hEq : resPtr = aPtr
    · subst hEq; simp only [↓reduceIte] at hUnpCtx
      exact ⟨_, sep_mono (M := m) (P := WithDom (FmpzMpolyQAt st resPtr A) dRes)
        (P' := FmpzMpolyQAt st resPtr A) (fun _ hw => hw.1) (fperm% hUnpCtx)⟩
    · simp only [hEq, ↓reduceIte] at hUnpCtx
      exact ⟨_, sep_mono (M := m) (P := WithDom (FmpzMpolyQAt st aPtr A) dA)
        (P' := FmpzMpolyQAt st aPtr A) (fun _ hw => hw.1) (fperm% hUnpCtx)⟩
  obtain ⟨F, hF⟩ := hQA
  have ⟨_, hnvA⟩ := fmpzMpolyQAt_nvars_lt hF
  rcases sep_iff.mp hF with ⟨m1, m2, hu, hd, ⟨hcan, hND⟩, h2⟩
  have hSp := sep_iff.mpr ⟨m1, m2, hu, hd, hND, h2⟩
  obtain ⟨_, _, hCapN⟩ := fmpzMpolyAt_to_cap_withDom hnvA
    (fperm% hSp : (FmpzMpolyAt st aPtr A.num ⋆ _) m)
  obtain ⟨_, _, hCapD⟩ := fmpzMpolyAt_to_cap_withDom (by rw [← hcan.1]; exact hnvA)
    (fperm% hSp : (FmpzMpolyAt st (aPtr + 40#64) A.den ⋆ _) m)
  obtain ⟨_, _, _, _, _, _, _, _, hlenN, halN, hltN, _, _, _, _, hflN⟩ :=
    fmpzMpolyRawAtCap_withDom_unpack (withDom_mono_pred (fun _ ha => ha.2) hCapN)
  obtain ⟨_, _, _, _, _, _, _, _, hlenD, halD, hltD, _, _, _, _, hflD⟩ :=
    fmpzMpolyRawAtCap_withDom_unpack (withDom_mono_pred (fun _ ha => ha.2) hCapD)
  have hldD : loadVal m i64 (aPtr + 40#64 + 16#64) =
      some (BitVec.ofNat 64 A.den.terms.length) := loadVal_cell64 (fperm% hflD)
  have hp56 : aPtr + 40#64 + 16#64 = aPtr + 56#64 := by rw [BitVec.add_assoc]; rfl
  rw [hp56] at hldD
  exact ⟨hcan, hnvA, by omega, by omega, loadVal_cell64 (fperm% hflN), hldD⟩

private theorem q_inv_pack_fail {ctx pool arena resPtr aPtr : BitVec 64}
    {st st' : PoolState} {ar' : ArenaState} {A : FmpzMpolyQ}
    {dN' dD' dA : BitVec 64 → Prop} {R : Mem 64 → Prop} {m' : Mem 64}
    (hExt : st.Extends st')
    (hm' : (MpolyCtxPtrs ctx pool arena st' ar' ⋆
      WithDom (FmpzMpolySlot resPtr) dN' ⋆ WithDom (FmpzMpolySlot (resPtr + 40#64)) dD' ⋆
      FmpzMpolyQUnaryRest st resPtr aPtr A dA ⋆ R) m') :
    (FlintPolyCtxAt ctx st' ar' ⋆
      FmpzMpolyQUnaryFail st' resPtr aPtr A (fun k => dN' k ∨ dD' k) dA ⋆ R) m' := by
  have hRest := sep_mono (M := m') (P := FmpzMpolyQUnaryRest st resPtr aPtr A dA)
    (P' := FmpzMpolyQUnaryRest st' resPtr aPtr A dA)
    (fun _ hr => by
      unfold FmpzMpolyQUnaryRest at hr ⊢
      by_cases h : resPtr = aPtr
      · simp only [h, ↓reduceIte] at hr ⊢; exact hr
      · simp only [h, ↓reduceIte] at hr ⊢; exact ⟨fmpzMpolyQAt_mono hExt hr.1, hr.2⟩)
    (fperm% hm')
  have hCtx := mpolyCtxPtrs_to_at
    (fperm% hRest : (MpolyCtxPtrs ctx pool arena st' ar' ⋆ _) m')
  have hM := withDom_sep_merge (fperm% hCtx :
    (WithDom (FmpzMpolySlot resPtr) dN' ⋆ WithDom (FmpzMpolySlot (resPtr + 40#64)) dD' ⋆ _) m')
  unfold FmpzMpolyQUnaryFail FmpzMpolyQSlot; fperm hM

private theorem q_inv_alias_swap_mem {ctx pool arena resPtr : BitVec 64}
    {st : PoolState} {ar : ArenaState} {A : FmpzMpolyQ}
    {dRes : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hcanA : mpolyQIsCanonical A) (hnvA : A.num.nvars < 2 ^ 64)
    (hCtx : (MpolyCtxPtrs ctx pool arena st ar ⋆
      WithDom (FmpzMpolyQAt st resPtr A) dRes ⋆ R) m) :
    ∃ (cN eN cD eD : BitVec 64) (alN alD : Nat) (dN' dD' : BitVec 64 → Prop),
      let m1 := storeMem m i64 resPtr cD
      let m2 := storeMem m1 i64 (resPtr + 8#64) eD
      let m3 := storeMem m2 i64 (resPtr + 16#64) (BitVec.ofNat 64 A.den.terms.length)
      let m4 := storeMem m3 i64 (resPtr + 24#64) (BitVec.ofNat 64 alD)
      let m5 := storeMem m4 i64 (resPtr + 32#64) (BitVec.ofNat 64 A.den.nvars)
      let m6 := storeMem m5 i64 (resPtr + 40#64) cN
      let m7 := storeMem m6 i64 (resPtr + 48#64) eN
      let m8 := storeMem m7 i64 (resPtr + 56#64) (BitVec.ofNat 64 A.num.terms.length)
      let m9 := storeMem m8 i64 (resPtr + 64#64) (BitVec.ofNat 64 alN)
      let m10 := storeMem m9 i64 (resPtr + 72#64) (BitVec.ofNat 64 A.num.nvars)
      loadVal m i64 resPtr = some cN ∧
      loadVal m i64 (resPtr + 8#64) = some eN ∧
      loadVal m i64 (resPtr + 16#64) = some (BitVec.ofNat 64 A.num.terms.length) ∧
      loadVal m i64 (resPtr + 24#64) = some (BitVec.ofNat 64 alN) ∧
      loadVal m i64 (resPtr + 32#64) = some (BitVec.ofNat 64 A.num.nvars) ∧
      loadVal m i64 (resPtr + 40#64) = some cD ∧ storeOk m i64 resPtr ∧
      loadVal m1 i64 (resPtr + 48#64) = some eD ∧ storeOk m1 i64 (resPtr + 8#64) ∧
      loadVal m2 i64 (resPtr + 56#64) = some (BitVec.ofNat 64 A.den.terms.length) ∧
      storeOk m2 i64 (resPtr + 16#64) ∧
      loadVal m3 i64 (resPtr + 64#64) = some (BitVec.ofNat 64 alD) ∧
      storeOk m3 i64 (resPtr + 24#64) ∧
      loadVal m4 i64 (resPtr + 72#64) = some (BitVec.ofNat 64 A.den.nvars) ∧
      storeOk m4 i64 (resPtr + 32#64) ∧
      storeOk m5 i64 (resPtr + 40#64) ∧ storeOk m6 i64 (resPtr + 48#64) ∧
      storeOk m7 i64 (resPtr + 56#64) ∧ storeOk m8 i64 (resPtr + 64#64) ∧
      storeOk m9 i64 (resPtr + 72#64) ∧
      ar.Conserves ar dRes (fun k => dN' k ∨ dD' k) ∧
      (MpolyCtxPtrs ctx pool arena st ar ⋆
       WithDom (FmpzMpolyAtCap st resPtr A.den alD) dN' ⋆
       WithDom (FmpzMpolyAtCap st (resPtr + 40#64) A.num alN) dD' ⋆ R) m10 := by
  obtain ⟨dN, dD, hdEq, hSp⟩ := withDom_sep_split (withDom_mono_pred
    (P' := FmpzMpolyAt st resPtr A.num ⋆ FmpzMpolyAt st (resPtr + 40#64) A.den) (fun _ h => h.2)
    (fperm% hCtx : (WithDom (FmpzMpolyQAt st resPtr A) dRes ⋆ _) m))
  obtain ⟨alN, hNC⟩ := fmpzMpolyAt_withDom_to_cap hnvA
    (fperm% hSp : (WithDom (FmpzMpolyAt st resPtr A.num) dN ⋆ _) m)
  obtain ⟨alD, hDC⟩ := fmpzMpolyAt_withDom_to_cap (by rw [← hcanA.1]; exact hnvA)
    (fperm% hNC : (WithDom (FmpzMpolyAt st (resPtr + 40#64) A.den) dD ⋆ _) m)
  obtain ⟨cN, eN, hsN, cTailN, eTailN, _, hu32N, hnvNLt, hlenN, halN, hltN, hetN, _,
      hdenN, hDN, hflN⟩ :=
    fmpzMpolyRawAtCap_withDom_unpack (withDom_mono_pred (fun _ ha => ha.2)
      (fperm% hDC : (WithDom (FmpzMpolyAtCap st resPtr A.num alN) dN ⋆ _) m))
  obtain ⟨cD, eD, hsD, cTailD, eTailD, _, hu32D, hnvDLt, hlenD, halD, hltD, hetD, _,
      hdenD, hDD, hflBoth⟩ :=
    fmpzMpolyRawAtCap_withDom_unpack (withDom_mono_pred (fun _ ha => ha.2)
      (fperm% hflN :
        (WithDom (FmpzMpolyAtCap st (resPtr + 40#64) A.den alD) dD ⋆ _) m))
  have lN0 : loadVal m i64 resPtr = some cN := loadVal_cell64 (fperm% hflBoth)
  have lN1 : loadVal m i64 (resPtr + 8#64) = some eN := loadVal_cell64 (fperm% hflBoth)
  have lN2 : loadVal m i64 (resPtr + 16#64) = some (BitVec.ofNat 64 A.num.terms.length) :=
    loadVal_cell64 (fperm% hflBoth)
  have lN3 : loadVal m i64 (resPtr + 24#64) = some (BitVec.ofNat 64 alN) :=
    loadVal_cell64 (fperm% hflBoth)
  have lN4 : loadVal m i64 (resPtr + 32#64) = some (BitVec.ofNat 64 A.num.nvars) :=
    loadVal_cell64 (fperm% hflBoth)
  have lD0 : loadVal m i64 (resPtr + 40#64) = some cD := loadVal_cell64 (fperm% hflBoth)
  obtain ⟨s0, hm1⟩ :=
    store_cell64 (m := m) cD (fperm% hflBoth : (cell64 resPtr cN ⋆ _) m)
  let m1 := storeMem m i64 resPtr cD
  rw [show storeMem m i64 resPtr cD = m1 from rfl] at hm1
  have lD1 : loadVal m1 i64 (resPtr + 48#64) = some eD := loadVal_cell64 (fperm!% hm1)
  obtain ⟨s1, hm2⟩ := store_cell64 (m := m1) eD
    (fperm% hm1 : (cell64 (resPtr + 8#64) eN ⋆ _) m1)
  let m2 := storeMem m1 i64 (resPtr + 8#64) eD
  rw [show storeMem m1 i64 (resPtr + 8#64) eD = m2 from rfl] at hm2
  have lD2 : loadVal m2 i64 (resPtr + 56#64) = some (BitVec.ofNat 64 A.den.terms.length) :=
    loadVal_cell64 (fperm!% hm2)
  obtain ⟨s2, hm3⟩ := store_cell64 (m := m2) (BitVec.ofNat 64 A.den.terms.length)
    (fperm% hm2 :
      (cell64 (resPtr + 16#64) (BitVec.ofNat 64 A.num.terms.length) ⋆ _) m2)
  let m3 := storeMem m2 i64 (resPtr + 16#64) (BitVec.ofNat 64 A.den.terms.length)
  rw [show storeMem m2 i64 (resPtr + 16#64) (BitVec.ofNat 64 A.den.terms.length) =
      m3 from rfl] at hm3
  have lD3 : loadVal m3 i64 (resPtr + 64#64) = some (BitVec.ofNat 64 alD) :=
    loadVal_cell64 (fperm!% hm3)
  obtain ⟨s3, hm4⟩ := store_cell64 (m := m3) (BitVec.ofNat 64 alD)
    (fperm% hm3 : (cell64 (resPtr + 24#64) (BitVec.ofNat 64 alN) ⋆ _) m3)
  let m4 := storeMem m3 i64 (resPtr + 24#64) (BitVec.ofNat 64 alD)
  rw [show storeMem m3 i64 (resPtr + 24#64) (BitVec.ofNat 64 alD) = m4 from rfl] at hm4
  have lD4 : loadVal m4 i64 (resPtr + 72#64) = some (BitVec.ofNat 64 A.den.nvars) :=
    loadVal_cell64 (fperm!% hm4)
  obtain ⟨s4, hm5⟩ := store_cell64 (m := m4) (BitVec.ofNat 64 A.den.nvars)
    (fperm% hm4 : (cell64 (resPtr + 32#64) (BitVec.ofNat 64 A.num.nvars) ⋆ _) m4)
  let m5 := storeMem m4 i64 (resPtr + 32#64) (BitVec.ofNat 64 A.den.nvars)
  rw [show storeMem m4 i64 (resPtr + 32#64) (BitVec.ofNat 64 A.den.nvars) = m5 from rfl] at hm5
  obtain ⟨s5, hm6⟩ := store_cell64 (m := m5) cN
    (fperm% hm5 : (cell64 (resPtr + 40#64) cD ⋆ _) m5)
  let m6 := storeMem m5 i64 (resPtr + 40#64) cN
  rw [show storeMem m5 i64 (resPtr + 40#64) cN = m6 from rfl] at hm6
  obtain ⟨s6, hm7⟩ := store_cell64 (m := m6) eN
    (fperm!% hm6 : (cell64 (resPtr + 48#64) eD ⋆ _) m6)
  let m7 := storeMem m6 i64 (resPtr + 48#64) eN
  rw [show storeMem m6 i64 (resPtr + 48#64) eN = m7 from rfl] at hm7
  obtain ⟨s7, hm8⟩ := store_cell64 (m := m7) (BitVec.ofNat 64 A.num.terms.length)
    (fperm!% hm7 :
      (cell64 (resPtr + 56#64) (BitVec.ofNat 64 A.den.terms.length) ⋆ _) m7)
  let m8 := storeMem m7 i64 (resPtr + 56#64) (BitVec.ofNat 64 A.num.terms.length)
  rw [show storeMem m7 i64 (resPtr + 56#64) (BitVec.ofNat 64 A.num.terms.length) =
      m8 from rfl] at hm8
  obtain ⟨s8, hm9⟩ := store_cell64 (m := m8) (BitVec.ofNat 64 alN)
    (fperm!% hm8 : (cell64 (resPtr + 64#64) (BitVec.ofNat 64 alD) ⋆ _) m8)
  let m9 := storeMem m8 i64 (resPtr + 64#64) (BitVec.ofNat 64 alN)
  rw [show storeMem m8 i64 (resPtr + 64#64) (BitVec.ofNat 64 alN) = m9 from rfl] at hm9
  obtain ⟨s9, hm10⟩ := store_cell64 (m := m9) (BitVec.ofNat 64 A.num.nvars)
    (fperm!% hm9 : (cell64 (resPtr + 72#64) (BitVec.ofNat 64 A.den.nvars) ⋆ _) m9)
  let m10 := storeMem m9 i64 (resPtr + 72#64) (BitVec.ofNat 64 A.num.nvars)
  rw [show storeMem m9 i64 (resPtr + 72#64) (BitVec.ofNat 64 A.num.nvars) = m10 from rfl] at hm10
  let dN' : BitVec 64 → Prop := fun k =>
    inRange resPtr 40 k ∨ inRange cD (8 * alD) k ∨ inRange eD (4 * (alD * A.den.nvars)) k
  let dD' : BitVec 64 → Prop := fun k =>
    inRange (resPtr + 40#64) 40 k ∨ inRange cN (8 * alN) k ∨ inRange eN (4 * (alN * A.num.nvars)) k
  have hPackN := fmpzMpolyAtCap_withDom_pack (p := resPtr) (cPtr := cD) (ePtr := eD)
    (hs := hsD) (cTail := cTailD) (eTail := eTailD) (D := dN') (m := m10)
    hcanA.2.2.1 hu32D hnvDLt hlenD halD hltD hetD hdenD (fun _ => Iff.rfl) (fperm% hm10)
  have hPackD := fmpzMpolyAtCap_withDom_pack (p := resPtr + 40#64) (cPtr := cN) (ePtr := eN)
    (hs := hsN) (cTail := cTailN) (eTail := eTailN) (D := dD') (m := m10)
    hcanA.2.1 hu32N hnvNLt hlenN halN hltN hetN hdenN (fun _ => Iff.rfl) (fperm!% hPackN)
  have hConsSw : ar.Conserves ar dRes (fun k => dN' k ∨ dD' k) :=
    arena_conserves_dom_iff (fun _ => Iff.rfl)
      (fun k => by
        have h1 := hdEq k; have h2 := hDN k; have h3 := hDD k
        dsimp only [dN', dD']; grind)
      (ArenaState.Conserves.refl ar dRes)
  dsimp only [m10, m9, m8, m7, m6, m5, m4, m3, m2, m1] at hPackD
  exact ⟨cN, eN, cD, eD, alN, alD, dN', dD', lN0, lN1, lN2, lN3, lN4, lD0, s0, lD1, s1,
    lD2, s2, lD3, s3, lD4, s4, s5, s6, s7, s8, s9, hConsSw, fperm% hPackD⟩

private theorem fmpz_mpoly_q_inv_alias_wp (Γ : Env)
    (hSet : Γ.Has "fmpz_mpoly_set" fmpzMpolySetSpec)
    (hIsNeg : Γ.Has "bi_is_neg" biIsNegSpec)
    (hNeg : Γ.Has "fmpz_mpoly_neg" fmpzMpolyNegSpec) :
    ∀ xs m Q X, fmpzMpolyQInvAliasSpec xs m Q X →
      Func.wp Γ fmpz_mpoly_q_inv.body xs m Q X := by
  rintro ⟨ctx, resPtr, aPtr, ⟨⟩⟩ m Q X ⟨st, ar, A, dRes, dA, R, hwfSt, hwfAr, hm, hQ⟩
  obtain ⟨pool, arena,
        hCtx⟩ := mpolyCtxAt_to_ptrs (fperm% hm : (FlintPolyCtxAt ctx st ar ⋆ _) m)
  have hUnpCtx := mpolyCtxPtrs_unpack hCtx
  obtain ⟨hcanA, hnvA, hANLt, hADLt, hldAN, hldAD⟩ :=
    q_inv_read_lengths (m := m) (fperm% hUnpCtx)
  have hANNat : (BitVec.ofNat 64 A.num.terms.length).toNat = A.num.terms.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hADNe0 : BitVec.ofNat 64 A.den.terms.length ≠ 0#64 := fun h => hcanA.2.2.2.1
    (List.eq_nil_of_length_eq_zero (by
      have := congrArg BitVec.toNat h;
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this; exact this))
  dsimp only [Func.wp, fmpz_mpoly_q_inv, fmpz_mpoly_q_inv_body]
  fsteps_straight; refine ⟨BitVec.ofNat 64 A.num.terms.length, hldAN, ?_⟩
  fbranch hA0 hANz
  · fsteps_straight
    have hFail : (FlintPolyCtxAt ctx st ar ⋆ FmpzMpolyQUnaryFail st resPtr aPtr A dRes dA ⋆ R) m :=
      by
      unfold FmpzMpolyQUnaryPre at hm; unfold FmpzMpolyQUnaryFail FmpzMpolyQUnaryRest
      by_cases hEq : resPtr = aPtr
      · subst hEq; simp only [↓reduceIte] at hm ⊢
        have h0 := sep_mono (M := m) (P := WithDom (FmpzMpolyQAt st resPtr A) dRes)
          (P' := WithDom (FmpzMpolyQSlot resPtr) dRes)
          (fun _ hw =>
            ⟨sep_mono2_mp (fun _ h => fmpzMpolyAt_to_slot h) (fun _ h =>
                  fmpzMpolyAt_to_slot h) hw.1.2, hw.2⟩)
          (fperm% hm)
        fperm h0
      · simp only [hEq, ↓reduceIte] at hm ⊢; fperm hm
    exact (hQ 0#64 st ar dRes m (Or.inl rfl) hwfSt (PoolState.Extends.refl st) hwfAr
      (ArenaState.Extends.refl ar) (ArenaState.Conserves.refl ar dRes)).2 rfl hFail
  · have hANe : A.num.terms ≠ [] := fun h => hANz (by rw [h]; rfl)
    fsteps_straight; refine ⟨BitVec.ofNat 64 A.den.terms.length, hldAD, ?_⟩; fguard; fsteps_straight
    -- Join after swapping/copying num <-> den into res!
    refine wp_join0 (fun m1 =>
        ∃ (ar1 : ArenaState) (alN1 alD1 : Nat) (dN1 dD1 : BitVec 64 → Prop),
          ar1.Wf ∧ ar.Extends ar1 ∧ ar.Conserves ar1 dRes (fun k => dN1 k ∨ dD1 k) ∧
          (MpolyCtxPtrs ctx pool arena st ar1 ⋆
           WithDom (FmpzMpolyAtCap st resPtr A.den alN1) dN1 ⋆
           WithDom (FmpzMpolyAtCap st (resPtr + 40#64) A.num alD1) dD1 ⋆
           FmpzMpolyQUnaryRest st resPtr aPtr A dA ⋆ R) m1)
      (fun _ m1 ⟨ar1, alN1, alD1, dN1, dD1, hwf1, hExt01, hCons01, hm1⟩ => ?_) (fun Jsw hJsw => ?_)
    · fsteps_straight
      have hUnp1 :=
        mpolyCtxPtrs_unpack (fperm% hm1 : (MpolyCtxPtrs ctx pool arena st ar1 ⋆ _) m1)
      have hldPool1 : loadVal m1 i64 ctx = some pool := loadVal_cell64 (fperm% hUnp1)
      obtain ⟨cD, eD, hsD, cTailD, eTailD, _, _, _, hlenD, halD, hltD, _, _, hdenD, _, hflD⟩ :=
        fmpzMpolyRawAtCap_withDom_unpack (withDom_mono_pred (fun _ ha => ha.2)
          (fperm% hUnp1 : (WithDom (FmpzMpolyAtCap st (resPtr + 40#64) A.num alD1) dD1 ⋆
                _) m1))
      rcases hANHead : A.num.terms with _ | ⟨t0, tRest⟩
      · exact absurd hANHead hANe
      have hldCD : loadVal m1 i64 (resPtr + 40#64) = some cD :=
        loadVal_cell64 (fperm% hflD)
      have hldD0 : loadVal m1 i64 (cD + 0#64 * 8#64) =
        some (hsD[0]'(by rw [hlenD, hANHead]; simp)) := by
        have h := array64_load_idx_mp (m := m1) (a := cD) (xs := hsD ++ cTailD) (i := 0#64)
          (by rw [List.length_append, hlenD, hANHead]; simp; omega) (fperm% hflD)
        simp only [BitVec.toNat_ofNat, Nat.zero_mod,
          List.getElem_append_left (by rw [hlenD, hANHead]; simp : 0 < hsD.length)] at h; exact h
      have hdT0 : BigInt.Denotes st (hsD[0]'(by rw [hlenD, hANHead]; simp)) t0.coeff := by
        have h :=
          BigIntListDenotes.getElem hdenD 0 (by rw [hlenD, hANHead]; simp) (by simp [hANHead])
        simpa [hANHead, List.getElem_map] using h
      refine wp_join0 (fun m2 =>
          ∃ (st2 : PoolState) (ar2 : ArenaState) (Out : FmpzMpolyQ) (dRes2 : BitVec 64 → Prop),
            st2.Wf ∧ st.Extends st2 ∧ ar2.Wf ∧ ar.Extends ar2 ∧ ar.Conserves ar2 dRes dRes2 ∧
            mpolyQEquiv Out ⟨A.den, A.num⟩ ∧
            (FlintPolyCtxAt ctx st2 ar2 ⋆
             FmpzMpolyQUnaryPost st2 resPtr aPtr A Out dRes2 dA ⋆ R) m2)
        (fun _ m2 ⟨st2, ar2, Out, dRes2, hwfSt2, hExtSt2, hwfAr2, hExtAr2, hCons2, hEqOut,
              hm2⟩ => by
          fsteps_straight
          exact (hQ 1#64 st2 ar2 dRes2 m2 (Or.inr rfl) hwfSt2 hExtSt2 hwfAr2 hExtAr2 hCons2).1
            rfl Out hANe hEqOut hm2)
        (fun Jdone hJdone => ?_)
      fsteps_straight; refine ⟨pool, hldPool1, ?_⟩
      fsteps_straight; refine ⟨cD, hldCD, ?_⟩
      fsteps_straight; refine ⟨hsD[0]'(by rw [hlenD, hANHead]; simp), hldD0, ?_⟩; fsteps_straight
      refine wp_call_spec hIsNeg ?_; dsimp only [vals, Arg.val]
      refine ⟨st, t0.coeff, _, hwfSt, hdT0, fperm% hUnp1, ?_⟩
      dsimp only
      fbranch hNegNz hNegZ
      · have ht0Lt : t0.coeff < 0 := by
          by_cases hlt : t0.coeff < 0
          · exact hlt
          · simp [hlt] at hNegNz
        -- Call fmpz_mpoly_neg in-place on res->num and res->den
        have hNegPreN := sep_mono (M := m1)
          (P' := FmpzMpolyUnaryCapPre st resPtr resPtr A.den A.den.nvars alN1 alN1 dN1 dN1)
          (fun _ h => by unfold FmpzMpolyUnaryCapPre; simp only [↓reduceIte]; exact ⟨trivial, h⟩)
          (fperm% hm1 : (WithDom (FmpzMpolyAtCap st resPtr A.den alN1) dN1 ⋆ _) m1)
        refine wp_call_spec hNeg ?_; dsimp only [vals, Arg.val]
        refine ⟨pool, arena, st, ar1, A.den, A.den.nvars, alN1, alN1, dN1, dN1, _,
          hwfSt, hwf1, fperm% hNegPreN, ?_⟩
        dsimp only; intro rc1 st2 ar2 alN2 dN2 m2 _ hwfSt2 hExtSt12 hwfAr2 hExtAr12 hCons12 _
        have hExtAr02 := ArenaState.Extends.trans hExt01 hExtAr12
        have hCons02 : ar.Conserves ar2 dRes (fun k => dN2 k ∨ dD1 k) :=
          arena_conserves_trans_dom hExt01 hExtAr12 hwfAr2 hCons01
            (arena_conserves_pair_left hCons12)
        refine ⟨fun h1 hm2 => ?_, fun h0 hm2 => ?_⟩
        · subst h1; fguard; fsteps_straight
          unfold FmpzMpolyUnaryCapPost FmpzMpolyUnaryCapRest at hm2; simp only [↓reduceIte] at hm2
          have hD2 :=
            sep_mono (M := m2) (P := WithDom (FmpzMpolyAtCap st (resPtr + 40#64) A.num alD1) dD1)
            (P' := WithDom (FmpzMpolyAtCap st2 (resPtr + 40#64) A.num alD1) dD1)
            (fun _ hw => ⟨FmpzMpolyAtCap.mono hExtSt12 hw.1, hw.2⟩) (fperm% hm2)
          have hNegPreD := sep_mono (M := m2)
            (P' := FmpzMpolyUnaryCapPre st2 (resPtr + 40#64) (resPtr +
                  40#64) A.num A.num.nvars alD1 alD1 dD1 dD1)
            (fun _ h => by unfold FmpzMpolyUnaryCapPre; simp only [↓reduceIte]; exact ⟨trivial, h⟩)
            (fperm% hD2 : (WithDom (FmpzMpolyAtCap st2 (resPtr +
              40#64) A.num alD1) dD1 ⋆ _) m2)
          refine wp_call_spec hNeg ?_; dsimp only [vals, Arg.val, lift2]
          refine ⟨pool, arena, st2, ar2, A.num, A.num.nvars, alD1, alD1, dD1, dD1, _,
            hwfSt2, hwfAr2, fperm% hNegPreD, ?_⟩
          dsimp only; intro rc2 st3 ar3 alD3 dD3 m3 _ hwfSt3 hExtSt23 hwfAr3 hExtAr23 hCons23 _
          have hExtSt03 := PoolState.Extends.trans hExtSt12 hExtSt23
          have hExtAr03 := ArenaState.Extends.trans hExtAr02 hExtAr23
          have hCons03 : ar.Conserves ar3 dRes (fun k => dN2 k ∨ dD3 k) :=
            arena_conserves_trans_dom hExtAr02 hExtAr23 hwfAr3 hCons02
              (arena_conserves_pair_right hCons23)
          refine ⟨fun h1 hm3 => ?_, fun h0 hm3 => ?_⟩
          · subst h1; fguard; fsteps_straight
            unfold FmpzMpolyUnaryCapPost FmpzMpolyUnaryCapRest at hm3; simp only [↓reduceIte] at hm3
            have hN3 :=
              sep_mono (M := m3) (P :=
                    WithDom (FmpzMpolyAtCap st2 resPtr (mpolyNeg A.den) alN2) dN2)
              (P' := WithDom (FmpzMpolyAt st3 resPtr (mpolyNeg A.den)) dN2)
              (fun _ hw => ⟨fmpzMpolyAtCap_to_at (FmpzMpolyAtCap.mono hExtSt23 hw.1),
                    hw.2⟩) (fperm% hm3)
            have hD3 := withDom_mono_pred (fun _ ha => fmpzMpolyAtCap_to_at ha)
              (fperm% hN3 : (WithDom (FmpzMpolyAtCap st3 (resPtr +
                40#64) (mpolyNeg A.num) alD3) dD3 ⋆ _) m3)
            have hRest3 := sep_mono (M := m3) (P := FmpzMpolyQUnaryRest st resPtr aPtr A dA)
              (P' := FmpzMpolyQUnaryRest st3 resPtr aPtr A dA)
              (fun _ hr => by
                unfold FmpzMpolyQUnaryRest at hr ⊢
                by_cases h : resPtr = aPtr
                · simp only [h, ↓reduceIte] at hr ⊢; exact hr
                · simp only [h, ↓reduceIte] at hr ⊢; exact ⟨fmpzMpolyQAt_mono hExtSt03 hr.1, hr.2⟩)
              (fperm% hD3)
            have hCtx3 :=
              mpolyCtxPtrs_to_at (fperm% hRest3 : (MpolyCtxPtrs ctx pool arena st3 ar3 ⋆
                    _) m3)
            have hM3 := withDom_sep_merge (fperm% hCtx3 :
              (WithDom (FmpzMpolyAt st3 resPtr (mpolyNeg A.den)) dN2 ⋆
               WithDom (FmpzMpolyAt st3 (resPtr + 40#64) (mpolyNeg A.num)) dD3 ⋆ _) m3)
            have hNegDirect := mpolyNeg_direct hcanA.2.1
            have hNegDDirect := mpolyNeg_direct hcanA.2.2.1
            have hOutCan : mpolyQIsCanonical ⟨mpolyNeg A.den, mpolyNeg A.num⟩ := by
              refine ⟨by dsimp [mpolyNeg, mpolyCanon]; exact hcanA.1.symm,
                mpolyNeg_isCanonical (fun t ht => (hcanA.2.2.1.1 t ht).2),
                mpolyNeg_isCanonical (fun t ht => (hcanA.2.1.1 t ht).2),
                by rw [hNegDirect, hANHead]; simp,
                fun h => by rw [hNegDDirect] at h; exact absurd (by simpa using h) hcanA.2.2.2.1,
                by rw [hNegDirect, hANHead]; simp; omega⟩
            have hQAt3 := withDom_mono_pred (P' := FmpzMpolyQAt st3 resPtr ⟨mpolyNeg A.den,
              mpolyNeg A.num⟩)
              (fun _ h => ⟨hOutCan, h⟩) hM3
            have hPost3 : (FlintPolyCtxAt ctx st3 ar3 ⋆
                FmpzMpolyQUnaryPost st3 resPtr aPtr A ⟨mpolyNeg A.den, mpolyNeg A.num⟩
                  (fun k => dN2 k ∨ dD3 k) dA ⋆ R) m3 := by
              unfold FmpzMpolyQUnaryPost; fperm hQAt3
            exact hJdone m3 ⟨st3, ar3, ⟨mpolyNeg A.den, mpolyNeg A.num⟩, fun k => dN2 k ∨ dD3 k,
              hwfSt3, hExtSt03, hwfAr3, hExtAr03, hCons03,
              mpolyQEquiv_neg_both (fun t ht => (hcanA.2.2.1.1 t ht).2) (fun t ht =>
                (hcanA.2.1.1 t ht).2)
                hcanA.1.symm, hPost3⟩
          · subst h0; fguard; fsteps_straight
            unfold FmpzMpolyUnaryCapFail FmpzMpolyUnaryCapRest at hm3; simp only [↓reduceIte] at hm3
            have hN3 := withDom_mono_pred
              (fun _ ha => fmpzMpolySlotCap_to_slot
                (fmpzMpolySlotCapNv_to_slotCap (fmpzMpolyAtCap_to_slotCapNv ha)))
              (fperm% hm3 :
                (WithDom (FmpzMpolyAtCap st2 resPtr (mpolyNeg A.den) alN2) dN2 ⋆ _) m3)
            have hD3 := withDom_mono_pred (fun _ hs => fmpzMpolySlotCap_to_slot hs)
              (fperm% hN3 : (WithDom (FmpzMpolySlotCap (resPtr + 40#64) alD3) dD3 ⋆
                    _) m3)
            have hFail3 := q_inv_pack_fail (m' := m3) hExtSt03 (fperm% hD3)
            exact (hQ 0#64 st3 ar3 (fun k => dN2 k ∨ dD3 k) m3 (Or.inl rfl) hwfSt3 hExtSt03
              hwfAr3 hExtAr03 hCons03).2 rfl hFail3
        · subst h0; fguard; fsteps_straight
          unfold FmpzMpolyUnaryCapFail FmpzMpolyUnaryCapRest at hm2; simp only [↓reduceIte] at hm2
          have hN2 := withDom_mono_pred (fun _ hs => fmpzMpolySlotCap_to_slot hs)
            (fperm% hm2 : (WithDom (FmpzMpolySlotCap resPtr alN2) dN2 ⋆ _) m2)
          have hD2 := withDom_mono_pred
            (fun _ ha => fmpzMpolySlotCap_to_slot
              (fmpzMpolySlotCapNv_to_slotCap (fmpzMpolyAtCap_to_slotCapNv ha)))
            (fperm% hN2 : (WithDom (FmpzMpolyAtCap st (resPtr + 40#64) A.num alD1) dD1 ⋆
                  _) m2)
          have hFail2 := q_inv_pack_fail (m' := m2) hExtSt12 (fperm% hD2)
          exact (hQ 0#64 st2 ar2 (fun k => dN2 k ∨ dD1 k) m2 (Or.inl rfl) hwfSt2 hExtSt12
            hwfAr2 hExtAr02 hCons02).2 rfl hFail2
      · -- Not neg -> t0.coeff > 0 directly!
        have ht0Pos : 0 < t0.coeff := by
          have hnz : t0.coeff ≠ 0 :=
            (hcanA.2.1.1 t0 (by rw [hANHead]; exact List.mem_cons_self ..)).1
          by_cases hlt : t0.coeff < 0
          · simp [hlt] at hNegZ
          · omega
        have hN1 := withDom_mono_pred (fun _ ha => fmpzMpolyAtCap_to_at ha)
          (fperm% hm1 : (WithDom (FmpzMpolyAtCap st resPtr A.den alN1) dN1 ⋆ _) m1)
        have hD1 := withDom_mono_pred (fun _ ha => fmpzMpolyAtCap_to_at ha)
          (fperm% hN1 : (WithDom (FmpzMpolyAtCap st (resPtr + 40#64) A.num alD1) dD1 ⋆
                _) m1)
        have hCtx1 :=
          mpolyCtxPtrs_to_at (fperm% hD1 : (MpolyCtxPtrs ctx pool arena st ar1 ⋆ _) m1)
        have hM1 := withDom_sep_merge (fperm% hCtx1 :
          (WithDom (FmpzMpolyAt st resPtr A.den) dN1 ⋆
            WithDom (FmpzMpolyAt st (resPtr + 40#64) A.num) dD1 ⋆ _) m1)
        have hOutCan : mpolyQIsCanonical ⟨A.den, A.num⟩ :=
          ⟨hcanA.1.symm, hcanA.2.2.1, hcanA.2.1, hANe, fun h => absurd h hcanA.2.2.2.1,
           by rw [hANHead]; exact ht0Pos⟩
        have hQAt1 := withDom_mono_pred (P' := FmpzMpolyQAt st resPtr ⟨A.den, A.num⟩)
          (fun _ h => ⟨hOutCan, h⟩) hM1
        have hPost1 : (FlintPolyCtxAt ctx st ar1 ⋆
            FmpzMpolyQUnaryPost st resPtr aPtr A ⟨A.den,
                  A.num⟩ (fun k => dN1 k ∨ dD1 k) dA ⋆ R) m1 := by
          unfold FmpzMpolyQUnaryPost; fperm hQAt1
        exact hJdone m1 ⟨st, ar1, ⟨A.den, A.num⟩, fun k => dN1 k ∨ dD1 k, hwfSt,
          PoolState.Extends.refl st, hwf1, hExt01, hCons01, mpolyQEquiv_refl _, hPost1⟩
    · -- Branch: `if (res == a)` swap 5+5 header fields vs `else` copy via `set`
      fbranch hEqRA hNeRA
      · subst hEqRA
        unfold FmpzMpolyQUnaryPre at hCtx; simp only [↓reduceIte] at hCtx
        obtain ⟨cN, eN, cD, eD, alN, alD, dN', dD', lN0, lN1, lN2, lN3, lN4, lD0, s0, lD1, s1,
          lD2, s2, lD3, s3, lD4, s4, s5, s6, s7, s8, s9, hConsSw, hPackD⟩ :=
          q_inv_alias_swap_mem (m := m) hcanA hnvA (fperm% hCtx)
        fsteps_straight; refine ⟨cN, lN0, ?_⟩; fsteps_straight; refine ⟨eN, lN1, ?_⟩
        fsteps_straight; refine ⟨BitVec.ofNat 64 A.num.terms.length, lN2, ?_⟩
        fsteps_straight; refine ⟨BitVec.ofNat 64 alN, lN3, ?_⟩
        fsteps_straight; refine ⟨BitVec.ofNat 64 A.num.nvars, lN4, ?_⟩
        fsteps_straight; refine ⟨cD, lD0, ?_⟩; fsteps_straight; refine ⟨s0, ?_⟩
        fsteps_straight; refine ⟨eD, lD1, ?_⟩; fsteps_straight; refine ⟨s1, ?_⟩
        fsteps_straight; refine ⟨BitVec.ofNat 64 A.den.terms.length, lD2, ?_⟩
        fsteps_straight; refine ⟨s2, ?_⟩
        fsteps_straight; refine ⟨BitVec.ofNat 64 alD, lD3, ?_⟩
        fsteps_straight; refine ⟨s3, ?_⟩
        fsteps_straight; refine ⟨BitVec.ofNat 64 A.den.nvars, lD4, ?_⟩
        fsteps_straight; refine ⟨s4, ?_⟩
        fsteps_straight; refine ⟨s5, ?_⟩; fsteps_straight; refine ⟨s6, ?_⟩
        fsteps_straight; refine ⟨s7, ?_⟩; fsteps_straight; refine ⟨s8, ?_⟩
        fsteps_straight; refine ⟨s9, ?_⟩; fsteps_straight; dsimp only [Arg.val, lift2]
        exact hJsw _ ⟨ar, alD, alN, dN', dD', hwfAr, ArenaState.Extends.refl ar, hConsSw,
          by unfold FmpzMpolyQUnaryRest; simp only [↓reduceIte]; fperm hPackD⟩
      · -- `res ≠ a`: copy `a->den` to `res->num`, `a->num` to `res->den`
        unfold FmpzMpolyQUnaryPre at hUnpCtx; simp only [hNeRA, ↓reduceIte] at hUnpCtx
        obtain ⟨dRN, dRD, hdREq, hSpR⟩ := withDom_sep_split (by
          unfold FmpzMpolyQSlot at hUnpCtx; fperm hUnpCtx :
          (WithDom (FmpzMpolySlot resPtr ⋆ FmpzMpolySlot (resPtr + 40#64)) dRes ⋆ _) m)
        obtain ⟨dAN, dAD, hdAEq, hSpA⟩ := withDom_sep_split (withDom_mono_pred
          (P' := FmpzMpolyAt st aPtr A.num ⋆ FmpzMpolyAt st (aPtr + 40#64) A.den) (fun _ h => h.2)
          (fperm% hSpR : (WithDom (FmpzMpolyQAt st aPtr A) dA ⋆ _) m))
        obtain ⟨alRN, hRN1⟩ :=
          fmpzMpolySlot_withDom_to_cap
            (fperm% hSpA : (WithDom (FmpzMpolySlot resPtr) dRN ⋆ _) m)
        obtain ⟨nvRN, hRN2⟩ :=
          fmpzMpolySlotCap_withDom_to_nv
            (fperm% hRN1 : (WithDom (FmpzMpolySlotCap resPtr alRN) dRN ⋆ _) m)
        obtain ⟨alRD, hRD1⟩ :=
          fmpzMpolySlot_withDom_to_cap (fperm% hRN2 : (WithDom (FmpzMpolySlot (resPtr +
            40#64)) dRD ⋆ _) m)
        obtain ⟨nvRD, hRD2⟩ :=
          fmpzMpolySlotCap_withDom_to_nv
            (fperm% hRD1 : (WithDom (FmpzMpolySlotCap (resPtr + 40#64) alRD) dRD ⋆ _) m)
        obtain ⟨alAN, hAN1⟩ :=
          fmpzMpolyAt_withDom_to_cap hnvA
            (fperm% hRD2 : (WithDom (FmpzMpolyAt st aPtr A.num) dAN ⋆ _) m)
        obtain ⟨alAD, hAD1⟩ := fmpzMpolyAt_withDom_to_cap (by rw [← hcanA.1]; exact hnvA)
          (fperm% hAN1 : (WithDom (FmpzMpolyAt st (aPtr + 40#64) A.den) dAD ⋆ _) m)
        have hldAr : loadVal m i64 (ctx + 8#64) = some arena :=
          loadVal_cell64 (fperm% hAD1)
        have hNe1 : resPtr ≠ aPtr + 40#64 :=
          fmpzMpolySlotCapNv_atCap_ne (m := m) (fperm% hAD1)
        have hSetPre1 := fmpzMpolyUnaryCapPre_disj_pub hNe1
          (fperm% hAD1 :
            (WithDom (FmpzMpolySlotCapNv resPtr nvRN alRN) dRN ⋆
             WithDom (FmpzMpolyAtCap st (aPtr + 40#64) A.den alAD) dAD ⋆ _) m)
        fsteps_straight; refine ⟨arena, hldAr, ?_⟩; fsteps_straight
        refine wp_call_spec hSet ?_; dsimp only [vals, Arg.val, lift2]
        refine ⟨st, ar, A.den, nvRN, alRN, alAD, dRN, dAD, _, hwfSt, hwfAr,
          fperm% hSetPre1, ?_⟩
        dsimp only; intro rc1 ar1 alRN1 dRN1 m1 _ hwf1 hExt01 hCons01 _
        have hConsR1 : ar.Conserves ar1 dRes (fun k => dRN1 k ∨ dRD k) :=
          arena_conserves_dom_iff (fun k => (hdREq k).symm) (fun _ =>
                Iff.rfl) (arena_conserves_pair_left hCons01)
        refine ⟨fun h1 hm1 => ?_, fun h0 hm1 => ?_⟩
        · subst h1; fguard; fsteps_straight
          have hNe1' : resPtr ≠ aPtr + 40 := hNe1
          unfold FmpzMpolyUnaryCapPost FmpzMpolyUnaryCapRest at hm1;
          simp only [hNe1', ↓reduceIte] at hm1
          have hldAr1 : loadVal m1 i64 (ctx + 8#64) = some arena :=
            loadVal_cell64 (fperm% hm1)
          have hNe2 : resPtr + 40#64 ≠ aPtr :=
            fmpzMpolySlotCapNv_atCap_ne (m := m1) (fperm% hm1)
          have hSetPre2 := fmpzMpolyUnaryCapPre_disj_pub hNe2
            (fperm% hm1 :
              (WithDom (FmpzMpolySlotCapNv (resPtr + 40#64) nvRD alRD) dRD ⋆
               WithDom (FmpzMpolyAtCap st aPtr A.num alAN) dAN ⋆ _) m1)
          fsteps_straight; refine ⟨arena, hldAr1, ?_⟩; fsteps_straight
          refine wp_call_spec hSet ?_; dsimp only [vals, Arg.val, lift2]
          refine ⟨st, ar1, A.num, nvRD, alRD, alAN, dRD, dAN, _, hwfSt, hwf1,
            fperm% hSetPre2, ?_⟩
          dsimp only; intro rc2 ar2 alRD2 dRD2 m2 _ hwf2 hExt12 hCons12 _
          have hExt02 := ArenaState.Extends.trans hExt01 hExt12
          have hConsR2 : ar.Conserves ar2 dRes (fun k => dRN1 k ∨ dRD2 k) :=
            arena_conserves_trans_dom hExt01 hExt12 hwf2 hConsR1
              (arena_conserves_pair_right hCons12)
          refine ⟨fun h1 hm2 => ?_, fun h0 hm2 => ?_⟩
          · subst h1; fguard; fsteps_straight
            have hNe2' : resPtr + 40 ≠ aPtr := hNe2
            unfold FmpzMpolyUnaryCapPost FmpzMpolyUnaryCapRest at hm2;
            simp only [hNe2', ↓reduceIte] at hm2
            have hAN2 := withDom_mono_pred (fun _ ha => fmpzMpolyAtCap_to_at ha)
              (fperm% hm2 : (WithDom (FmpzMpolyAtCap st aPtr A.num alAN) dAN ⋆ _) m2)
            have hAD2 := withDom_mono_pred (fun _ ha => fmpzMpolyAtCap_to_at ha)
              (fperm% hAN2 : (WithDom (FmpzMpolyAtCap st (aPtr +
                40#64) A.den alAD) dAD ⋆ _) m2)
            have hAM := withDom_sep_merge (fperm% hAD2 :
              (WithDom (FmpzMpolyAt st aPtr A.num) dAN ⋆
                WithDom (FmpzMpolyAt st (aPtr + 40#64) A.den) dAD ⋆ _) m2)
            have hAQ :=
              sep_mono (M := m2) (P :=
                    WithDom (FmpzMpolyAt st aPtr A.num ⋆
                          FmpzMpolyAt st (aPtr + 40#64) A.den) (fun k => dAN k ∨ dAD k))
              (P' := WithDom (FmpzMpolyQAt st aPtr A) dA)
              (fun _ hw => ⟨⟨hcanA, hw.1⟩, fun k => (hw.2 k).trans (hdAEq k).symm⟩) hAM
            have hCtx2 := mpolyCtxPtrs_pack (m := m2) (fperm% hAQ)
            exact hJsw m2 ⟨ar2, alRN1, alRD2, dRN1, dRD2, hwf2, hExt02, hConsR2,
              by unfold FmpzMpolyQUnaryRest; simp only [hNeRA, ↓reduceIte]; fperm hCtx2⟩
          · subst h0; fguard; fsteps_straight
            have hNe2' : resPtr + 40 ≠ aPtr := hNe2
            unfold FmpzMpolyUnaryCapFail FmpzMpolyUnaryCapRest at hm2;
            simp only [hNe2', ↓reduceIte] at hm2
            have hRN2 :=
              withDom_mono_pred (fun _ ha =>
                    fmpzMpolySlotCap_to_slot
                      (fmpzMpolySlotCapNv_to_slotCap (fmpzMpolyAtCap_to_slotCapNv ha)))
              (fperm% hm2 : (WithDom (FmpzMpolyAtCap st resPtr A.den alRN1) dRN1 ⋆
                    _) m2)
            have hRD2 := withDom_mono_pred (fun _ hs => fmpzMpolySlotCap_to_slot hs)
              (fperm% hRN2 : (WithDom (FmpzMpolySlotCap (resPtr + 40#64) alRD2) dRD2 ⋆
                    _) m2)
            have hAN2 := withDom_mono_pred (fun _ ha => fmpzMpolyAtCap_to_at ha)
              (fperm% hRD2 : (WithDom (FmpzMpolyAtCap st aPtr A.num alAN) dAN ⋆ _) m2)
            have hAD2 := withDom_mono_pred (fun _ ha => fmpzMpolyAtCap_to_at ha)
              (fperm% hAN2 : (WithDom (FmpzMpolyAtCap st (aPtr +
                40#64) A.den alAD) dAD ⋆ _) m2)
            have hRM := withDom_sep_merge (fperm% hAD2 :
              (WithDom (FmpzMpolySlot resPtr) dRN1 ⋆ WithDom (FmpzMpolySlot (resPtr + 40#64)) dRD2 ⋆
                _) m2)
            have hAM := withDom_sep_merge (fperm% hRM :
              (WithDom (FmpzMpolyAt st aPtr A.num) dAN ⋆
                WithDom (FmpzMpolyAt st (aPtr + 40#64) A.den) dAD ⋆ _) m2)
            have hAQ :=
              sep_mono (M := m2) (P :=
                    WithDom (FmpzMpolyAt st aPtr A.num ⋆
                          FmpzMpolyAt st (aPtr + 40#64) A.den) (fun k => dAN k ∨ dAD k))
              (P' := WithDom (FmpzMpolyQAt st aPtr A) dA)
              (fun _ hw => ⟨⟨hcanA, hw.1⟩, fun k => (hw.2 k).trans (hdAEq k).symm⟩) hAM
            have hCtx2 := mpolyCtxPtrs_to_at (mpolyCtxPtrs_pack (m := m2) (fperm% hAQ))
            have hFail : (FlintPolyCtxAt ctx st ar2 ⋆ FmpzMpolyQUnaryFail st resPtr aPtr A
                (fun k => dRN1 k ∨ dRD2 k) dA ⋆ R) m2 := by
              unfold FmpzMpolyQUnaryFail FmpzMpolyQUnaryRest FmpzMpolyQSlot;
              simp only [hNeRA, ↓reduceIte]
              fperm hCtx2
            exact (hQ 0#64 st ar2 (fun k => dRN1 k ∨ dRD2 k) m2 (Or.inl rfl) hwfSt
              (PoolState.Extends.refl st) hwf2 hExt02 hConsR2).2 rfl hFail
        · subst h0; fguard; fsteps_straight
          have hNe1' : resPtr ≠ aPtr + 40 := hNe1
          unfold FmpzMpolyUnaryCapFail FmpzMpolyUnaryCapRest at hm1;
          simp only [hNe1', ↓reduceIte] at hm1
          have hRN1 := withDom_mono_pred (fun _ hs => fmpzMpolySlotCap_to_slot hs)
            (fperm% hm1 : (WithDom (FmpzMpolySlotCap resPtr alRN1) dRN1 ⋆ _) m1)
          have hRD1 :=
            withDom_mono_pred (fun _ hs =>
                  fmpzMpolySlotCap_to_slot (fmpzMpolySlotCapNv_to_slotCap hs))
            (fperm% hRN1 : (WithDom (FmpzMpolySlotCapNv (resPtr +
              40#64) nvRD alRD) dRD ⋆ _) m1)
          have hAN1 := withDom_mono_pred (fun _ ha => fmpzMpolyAtCap_to_at ha)
            (fperm% hRD1 : (WithDom (FmpzMpolyAtCap st aPtr A.num alAN) dAN ⋆ _) m1)
          have hAD1 := withDom_mono_pred (fun _ ha => fmpzMpolyAtCap_to_at ha)
            (fperm% hAN1 : (WithDom (FmpzMpolyAtCap st (aPtr + 40#64) A.den alAD) dAD ⋆
                  _) m1)
          have hRM := withDom_sep_merge (fperm% hAD1 :
            (WithDom (FmpzMpolySlot resPtr) dRN1 ⋆ WithDom (FmpzMpolySlot (resPtr + 40#64)) dRD ⋆
              _) m1)
          have hAM := withDom_sep_merge (fperm% hRM :
            (WithDom (FmpzMpolyAt st aPtr A.num) dAN ⋆
              WithDom (FmpzMpolyAt st (aPtr + 40#64) A.den) dAD ⋆ _) m1)
          have hAQ :=
            sep_mono (M := m1) (P :=
                  WithDom (FmpzMpolyAt st aPtr A.num ⋆
                        FmpzMpolyAt st (aPtr + 40#64) A.den) (fun k => dAN k ∨ dAD k))
            (P' := WithDom (FmpzMpolyQAt st aPtr A) dA)
            (fun _ hw => ⟨⟨hcanA, hw.1⟩, fun k => (hw.2 k).trans (hdAEq k).symm⟩) hAM
          have hCtx1 := mpolyCtxPtrs_to_at (mpolyCtxPtrs_pack (m := m1) (fperm% hAQ))
          have hFail : (FlintPolyCtxAt ctx st ar1 ⋆ FmpzMpolyQUnaryFail st resPtr aPtr A
              (fun k => dRN1 k ∨ dRD k) dA ⋆ R) m1 := by
            unfold FmpzMpolyQUnaryFail FmpzMpolyQUnaryRest FmpzMpolyQSlot;
            simp only [hNeRA, ↓reduceIte]
            fperm hCtx1
          exact (hQ 0#64 st ar1 (fun k => dRN1 k ∨ dRD k) m1 (Or.inl rfl) hwfSt
            (PoolState.Extends.refl st) hwf1 hExt01 hConsR1).2 rfl hFail

/-- `fmpz_mpoly_q_inv(ctx, res, a) -> {0, 1}`: dual-mode (disjoint ∨ aliasing-safe). -/
theorem fmpz_mpoly_q_inv_wp (Γ : Env)
    (hSet : Γ.Has "fmpz_mpoly_set" fmpzMpolySetSpec)
    (hIsNeg : Γ.Has "bi_is_neg" biIsNegSpec)
    (hNeg : Γ.Has "fmpz_mpoly_neg" fmpzMpolyNegSpec) :
    ∀ xs m Q X, fmpzMpolyQInvFullSpec xs m Q X → Func.wp Γ fmpz_mpoly_q_inv.body xs m Q X := by
  intro xs m Q X h
  rcases h with hDisj | hAlias
  · rcases xs with ⟨ctx, res, a, ⟨⟩⟩
    rcases hDisj with ⟨st, ar, A, dRes, R, hwfSt, hwfAr, hm, hQ⟩
    have hNe : res ≠ a := fmpzMpolyQSlot_at_ne (m := m) (by
      have h0 :=
        sep_mono (M := m) (P := WithDom (FmpzMpolyQSlot res) dRes) (P' := FmpzMpolyQSlot res)
        (fun _ hw => hw.1) (fperm% hm)
      fperm h0)
    obtain ⟨dA, hADom⟩ := withDom_intro (fperm% hm : (FmpzMpolyQAt st a A ⋆ _) m)
    have hPre : (FlintPolyCtxAt ctx st ar ⋆ FmpzMpolyQUnaryPre st res a A dRes dA ⋆ R) m := by
      unfold FmpzMpolyQUnaryPre; simp only [hNe, ↓reduceIte]; fperm hADom
    refine fmpz_mpoly_q_inv_alias_wp Γ hSet hIsNeg hNeg _ m Q X
      ⟨st, ar, A, dRes, dA, R, hwfSt, hwfAr, hPre, ?_⟩
    dsimp only; intro rc st' ar' dRes' m' hrc hwfSt' hExtSt' hwfAr' hExtAr' hCons'
    refine ⟨fun h1 Out hANe hEq hm' => ?_, fun h0 hm' => ?_⟩
    · unfold FmpzMpolyQUnaryPost FmpzMpolyQUnaryRest at hm'; simp only [hNe, ↓reduceIte] at hm'
      have hA' :=
        sep_mono (M := m') (P := WithDom (FmpzMpolyQAt st' a A) dA) (P' := FmpzMpolyQAt st' a A)
        (fun _ hw => hw.1) (fperm% hm')
      exact (hQ rc st' ar' dRes' m' hrc hwfSt' hExtSt' hwfAr' hExtAr' hCons').1 h1 Out hANe hEq
        (fperm% hA')
    · unfold FmpzMpolyQUnaryFail FmpzMpolyQUnaryRest at hm'; simp only [hNe, ↓reduceIte] at hm'
      have hA' :=
        sep_mono (M := m') (P := WithDom (FmpzMpolyQAt st' a A) dA) (P' := FmpzMpolyQAt st' a A)
        (fun _ hw => hw.1) (fperm% hm')
      exact (hQ rc st' ar' dRes' m' hrc hwfSt' hExtSt' hwfAr' hExtAr' hCons').2 h0
        (fperm% hA')
  · exact fmpz_mpoly_q_inv_alias_wp Γ hSet hIsNeg hNeg xs m Q X hAlias

/-! ## 4. `fmpz_mpoly_q_div` (`43`) WP Proofs -/

private theorem fmpz_mpoly_q_div_alias_wp (Γ : Env)
    (hQZero : Γ.Has "fmpz_mpoly_q_zero" fmpzMpolyQZeroSpec)
    (hQAlloc : Γ.Has "fmpz_mpoly_q_alloc_temp" fmpzMpolyQAllocTempSpec)
    (hMulCap : Γ.Has "fmpz_mpoly_mul" fmpzMpolyMulCapSpec)
    (hQCanon : Γ.Has "fmpz_mpoly_q_canonicalise" fmpzMpolyQCanonicalisePtrsSpec)
    (hQSet : Γ.Has "fmpz_mpoly_q_set" fmpzMpolyQSetSpec) :
    ∀ xs m Q X, fmpzMpolyQDivAliasSpec xs m Q X →
      Func.wp Γ fmpz_mpoly_q_div.body xs m Q X := by
  rintro ⟨ctx, resPtr, aPtr, bPtr, ⟨⟩⟩ m Q X ⟨st, ar, A, B, dRes, R, hwfSt, hwfAr, hnvEq, hm, hQ⟩
  obtain ⟨pool, arena,
        hCtx⟩ := mpolyCtxAt_to_ptrs (fperm% hm : (FlintPolyCtxAt ctx st ar ⋆ _) m)
  have hUnpCtx := mpolyCtxPtrs_unpack hCtx
  obtain ⟨hcanA, hnvALt, hANLt, hADLt, hldNvA, hldAN, hldAD⟩ :=
    fmpzMpolyQBinPre_read_a (m := m) (fperm% hUnpCtx)
  obtain ⟨hcanB, hnvBLt, hBNLt, hBDLt, hldNvB, hldBN, hldBD⟩ :=
    fmpzMpolyQBinPre_read_b (m := m) (fperm% hUnpCtx)
  have hldAr : loadVal m i64 (ctx + 8#64) = some arena :=
    loadVal_cell64 (fperm% hUnpCtx)
  have hnvANat : (BitVec.ofNat 64 A.num.nvars).toNat = A.num.nvars := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnvALt]
  have hANNat : (BitVec.ofNat 64 A.num.terms.length).toNat = A.num.terms.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hADNe0 : BitVec.ofNat 64 A.den.terms.length ≠ 0#64 := fun h => hcanA.2.2.2.1
    (List.eq_nil_of_length_eq_zero (by
      have := congrArg BitVec.toNat h;
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this; exact this))
  have hBDNe0 : BitVec.ofNat 64 B.den.terms.length ≠ 0#64 := fun h => hcanB.2.2.2.1
    (List.eq_nil_of_length_eq_zero (by
      have := congrArg BitVec.toNat h;
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this; exact this))
  have hpA56 : aPtr + 40#64 + 16#64 = aPtr + 56#64 := by rw [BitVec.add_assoc]; rfl
  have hpB56 : bPtr + 40#64 + 16#64 = bPtr + 56#64 := by rw [BitVec.add_assoc]; rfl
  rw [hpA56] at hldAD; rw [hpB56] at hldBD
  dsimp only [Func.wp, fmpz_mpoly_q_div, fmpz_mpoly_q_div_body]
  fsteps_straight; refine ⟨BitVec.ofNat 64 A.num.nvars, hldNvA, ?_⟩
  fsteps_straight; refine ⟨BitVec.ofNat 64 B.num.nvars, hldNvB, ?_⟩
  fguard_split h => exact absurd (by rw [hnvEq]) h
  fsteps_straight; refine ⟨BitVec.ofNat 64 A.den.terms.length, hldAD, ?_⟩; fguard
  fsteps_straight; refine ⟨BitVec.ofNat 64 B.den.terms.length, hldBD, ?_⟩; fguard
  fsteps_straight; refine ⟨BitVec.ofNat 64 B.num.terms.length, hldBN, ?_⟩
  fbranch hB0 hBNz
  · fsteps_straight
    have hFail := fmpzMpolyQBinPre_to_fail (fperm% hm :
      (FmpzMpolyQBinPre st resPtr aPtr bPtr A B dRes ⋆ _) m)
    exact (hQ 0#64 st ar dRes m (Or.inl rfl) hwfSt (PoolState.Extends.refl st) hwfAr
      (ArenaState.Extends.refl ar) (ArenaState.Conserves.refl ar dRes)).2 rfl
      (fperm% hFail)
  · have hBNe : B.num.terms ≠ [] := fun h => hBNz (by rw [h]; rfl)
    fsteps_straight; refine ⟨arena, hldAr, ?_⟩
    fsteps_straight; refine ⟨BitVec.ofNat 64 A.num.nvars, hldNvA, ?_⟩
    fsteps_straight; refine ⟨BitVec.ofNat 64 A.num.terms.length, hldAN, ?_⟩
    fbranch hA0 hANz
    · fsteps_straight
      have hANil : A.num.terms = [] := List.eq_nil_of_length_eq_zero (by
        have := congrArg BitVec.toNat hA0; rw [hANNat] at this; exact this)
      have hExtR := fmpzMpolyQBinPre_extract_res (fperm% hUnpCtx :
        (FmpzMpolyQBinPre st resPtr aPtr bPtr A B dRes ⋆ _) m)
      obtain ⟨dRN, dRD, hdREq, hSpR⟩ := withDom_sep_split (by
        unfold FmpzMpolyQSlot at hExtR; fperm hExtR :
        (WithDom (FmpzMpolySlot resPtr ⋆ FmpzMpolySlot (resPtr + 40#64)) dRes ⋆ _) m)
      obtain ⟨alRN, hRNC⟩ :=
        fmpzMpolySlot_withDom_to_cap
          (fperm% hSpR : (WithDom (FmpzMpolySlot resPtr) dRN ⋆ _) m)
      obtain ⟨nvRN, hRNNv⟩ :=
        fmpzMpolySlotCap_withDom_to_nv
          (fperm% hRNC : (WithDom (FmpzMpolySlotCap resPtr alRN) dRN ⋆ _) m)
      obtain ⟨hnvRLt, hldNvR, hSameR, hDiffR⟩ := fmpzMpolySlotCapNv_align_nvars hwfAr hnvALt
        (fperm% hRNNv : (FlintArenaAt arena ar ⋆
              WithDom (FmpzMpolySlotCapNv resPtr nvRN alRN) dRN ⋆ _) m)
      have hnvRNat : (BitVec.ofNat 64 nvRN).toNat = nvRN := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnvRLt]
      refine wp_join0 (fun m1 =>
          ∃ (ar1 : ArenaState) (alRN1 : Nat) (dRN1 : BitVec 64 → Prop),
            ar1.Wf ∧ ar.Extends ar1 ∧ ar.Conserves ar1 dRN dRN1 ∧
            (FlintArenaAt arena ar1 ⋆ WithDom (FmpzMpolySlotCapNv resPtr A.num.nvars alRN1) dRN1 ⋆
             WithDom (FmpzMpolySlot (resPtr + 40#64)) dRD ⋆
             FmpzMpolyQBinRest st resPtr aPtr bPtr A B ⋆
             cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆ R) m1)
        (fun _ m1 ⟨ar1, alRN1, dRN1, hwf1, hExt01, hCons01, hm1⟩ => ?_) (fun J0 hJ0 => ?_)
      · fsteps_straight
        have hN0 := withDom_mono_pred (P' := FmpzMpolySlotNv resPtr A.num.nvars)
          (fun _ hs => ⟨alRN1,
                hs⟩) (fperm% hm1 : (WithDom
                      (FmpzMpolySlotCapNv resPtr A.num.nvars alRN1) dRN1 ⋆ _) m1)
        have hQSl := withDom_sep_merge (fperm% hN0 :
          (WithDom (FmpzMpolySlotNv resPtr A.num.nvars) dRN1 ⋆
            WithDom (FmpzMpolySlot (resPtr + 40#64)) dRD ⋆ _) m1)
        have hConsR1 : ar.Conserves ar1 dRes (fun k => dRN1 k ∨ dRD k) :=
          arena_conserves_dom_iff (fun k => (hdREq k).symm) (fun _ =>
                Iff.rfl) (arena_conserves_pair_left hCons01)
        refine wp_call_spec hQZero ?_; dsimp only [vals, Arg.val]
        refine ⟨st, ar1, A.num.nvars, fun k => dRN1 k ∨ dRD k, _, hwfSt, hwf1,
          by unfold FmpzMpolyQSlotNv; fperm hQSl, ?_⟩
        dsimp only; intro rc ar2 dRes2 m2 _ hwf2 hExt12 hCons12
        have hExt02 := ArenaState.Extends.trans hExt01 hExt12
        have hCons02 := arena_conserves_trans_dom hExt01 hExt12 hwf2 hConsR1 hCons12
        refine ⟨fun h1 hm2 => ?_, fun h0 hm2 => ?_⟩
        · subst h1; fsteps_straight
          have hCtx2 := mpolyCtxPtrs_to_at (mpolyCtxPtrs_pack (m := m2) (fperm% hm2))
          have hPost : (FlintPolyCtxAt ctx st ar2 ⋆
              FmpzMpolyQBinPost st resPtr aPtr bPtr A B ⟨mpolyZero A.num.nvars,
                    mpolyOne A.num.nvars⟩ dRes2 ⋆ R) m2 := by
            unfold FmpzMpolyQBinPost; fperm hCtx2
          exact (hQ 1#64 st ar2 dRes2 m2 (Or.inr rfl) hwfSt (PoolState.Extends.refl st)
            hwf2 hExt02 hCons02).1 rfl _ hBNe (mpolyQEquiv_div_zero hcanA hcanB hnvEq hANil) hPost
        · subst h0; fsteps_straight
          have hCtx2 := mpolyCtxPtrs_to_at (mpolyCtxPtrs_pack (m := m2) (fperm% hm2))
          have hFail : (FlintPolyCtxAt ctx st ar2 ⋆
                FmpzMpolyQBinFail st resPtr aPtr bPtr A B dRes2 ⋆ R) m2 := by
            unfold FmpzMpolyQBinFail; fperm hCtx2
          exact (hQ 0#64 st ar2 dRes2 m2 (Or.inl rfl) hwfSt (PoolState.Extends.refl st)
            hwf2 hExt02 hCons02).2 rfl hFail
      · fsteps_straight; refine ⟨BitVec.ofNat 64 nvRN, hldNvR, ?_⟩
        fbranch hne heq
        · obtain ⟨hs0, hs1, hs2, ar1, dRN1, hwf1, hExt1, hCons1,
              hm1⟩ := hDiffR (fun h => hne (by rw [h]))
          fsteps_straight; refine ⟨hs0, ?_⟩; fsteps_straight; refine ⟨hs1, ?_⟩
          fsteps_straight; refine ⟨hs2, ?_⟩; fsteps_straight; dsimp only [Arg.val]
          exact hJ0 _ ⟨ar1, 0, dRN1, hwf1, hExt1, hCons1, fperm% hm1⟩
        · fsteps_straight
          have heqNat : nvRN = A.num.nvars := by
            have := congrArg BitVec.toNat heq; rw [hnvRNat, hnvANat] at this; exact this
          have hSR := hSameR heqNat
          exact hJ0 m ⟨ar, alRN, dRN, hwfAr, ArenaState.Extends.refl ar,
            ArenaState.Conserves.refl ar dRN, fperm% hSR⟩
    · fsteps_straight
      -- Nonzero case: out = q_alloc_temp(arena, nv)
      refine wp_call_spec hQAlloc ?_; dsimp only [vals, Arg.val]
      refine ⟨ar, _, hwfAr, fperm% hUnpCtx, ?_⟩
      dsimp only; intro out ar1 dOut m1 hwf1 hExt01
      refine ⟨fun h0 harEq hm1 => ?_, fun hnz hConsOut hm1 => ?_⟩
      · subst h0; rcases harEq.symm with rfl; fguard; fsteps_straight
        fsep_apply [mpolyCtxPtrs_pack (ctxPtr := ctx), mpolyCtxPtrs_to_at,
          fmpzMpolyQBinPre_to_fail] at hm1
        exact (hQ 0#64 st ar dRes m1 (Or.inl rfl) hwfSt (PoolState.Extends.refl st)
          hwfAr (ArenaState.Extends.refl ar) (ArenaState.Conserves.refl ar dRes)).2 rfl
          (fperm% hm1)
      · fguard; fsteps_straight
        rw [hnvANat] at hm1
        obtain ⟨dON, dOD, hdOEq, hOSp⟩ := fmpzMpolyQEmptySlotNv_split
          (fperm% hm1 : (WithDom (FmpzMpolyQEmptySlotNv out A.num.nvars) dOut ⋆ _) m1)
        have hCons1 := arena_conserves_q_init (dRes := dRes) hExt01 hConsOut hdOEq
        -- mul(&out->num, &a->num, &b->den)
        obtain ⟨al1, al2, d1, d2, F1, hPre1, hF1m, hPost1, hFail1⟩ :=
          fmpzMpolyQBinPre_pair_numA_denB (fperm% hOSp :
            (WithDom (FmpzMpolySlotCap out 0) dON ⋆ FmpzMpolyQBinPre st resPtr aPtr bPtr A B dRes ⋆
              _) m1)
        have hCtx1 := mpolyCtxPtrs_pack (m := m1) (fperm% hPre1)
        refine wp_call_spec hMulCap ?_; dsimp only [vals, Arg.val]
        refine ⟨pool, arena, st, ar1, A.num, B.den, 0, al1, al2, dON, d1, d2, _,
          hwfSt, hwf1, by rw [← hcanB.1, hnvEq], fperm% hCtx1, ?_⟩
        dsimp only; intro rc1 st2 ar2 alON2 dON2 m2 _ hwfSt2 hExtSt12 hwfAr2 hExtAr12 hCons12
        have hExtAr02 := ArenaState.Extends.trans hExt01 hExtAr12
        have hCons02 : ar.Conserves ar2 dRes (fun k => dRes k ∨ dON2 k ∨ dOD k) :=
          arena_conserves_trans_dom hExt01 hExtAr12 hwfAr2 hCons1
            (arena_conserves_pair_right (arena_conserves_pair_left hCons12))
        refine ⟨fun h1 hm2 => ?_, fun h0 hm2 => ?_⟩
        · subst h1; fguard; fsteps_straight
          have hF1 :=
            sep_mono (M := m2) (P := F1 st) (P' := F1 st2) (fun _ h => hF1m st st2 _ hExtSt12 h)
            (fperm% hm2)
          have hRest1 :=
            hPost1 st2 (mpolyMul A.num B.den) alON2 dON2 m2 _ hExtSt12 (fperm% hF1)
          -- mul(&out->den, &a->den, &b->num)
          obtain ⟨al3, al4, d3, d4, F2, hPre2, hF2m, hPost2, hFail2⟩ :=
            fmpzMpolyQBinPre_pair_denA_numB (fperm% hRest1 :
              (WithDom (FmpzMpolySlotCap (out + 40#64) 0) dOD ⋆
               FmpzMpolyQBinPre st2 resPtr aPtr bPtr A B dRes ⋆ _) m2)
          refine wp_call_spec hMulCap ?_; dsimp only [vals, Arg.val, lift2]
          refine ⟨pool, arena, st2, ar2, A.den, B.num, 0, al3, al4, dOD, d3, d4, _,
            hwfSt2, hwfAr2, by rw [← hcanA.1, hnvEq], fperm% hPre2, ?_⟩
          dsimp only; intro rc2 st3 ar3 alOD3 dOD3 m3 _ hwfSt3 hExtSt23 hwfAr3 hExtAr23 hCons23
          have hExtSt03 := PoolState.Extends.trans hExtSt12 hExtSt23
          have hExtAr03 := ArenaState.Extends.trans hExtAr02 hExtAr23
          have hCons03 : ar.Conserves ar3 dRes (fun k => dRes k ∨ dON2 k ∨ dOD3 k) :=
            arena_conserves_trans_dom hExtAr02 hExtAr23 hwfAr3 hCons02
              (arena_conserves_pair_right (arena_conserves_pair_right hCons23))
          refine ⟨fun h1 hm3 => ?_, fun h0 hm3 => ?_⟩
          · subst h1; fguard; fsteps_straight
            have hF2 :=
              sep_mono (M := m3) (P := F2 st2) (P' := F2 st3) (fun _ h => hF2m st2 st3 _ hExtSt23 h)
              (fperm% hm3)
            have hRest2 :=
              hPost2 st3 (mpolyMul A.den B.num) alOD3 dOD3 m3 _ hExtSt23 (fperm% hF2)
            have hON3 :=
              sep_mono (M := m3) (P :=
                    WithDom (FmpzMpolyAtCap st2 out (mpolyMul A.num B.den) alON2) dON2)
              (P' := WithDom (FmpzMpolyAt st3 out (mpolyMul A.num B.den)) dON2)
              (fun _ hw => ⟨fmpzMpolyAtCap_to_at (FmpzMpolyAtCap.mono hExtSt23 hw.1),
                    hw.2⟩) (fperm% hRest2)
            have hOD3 := withDom_mono_pred (fun _ ha => fmpzMpolyAtCap_to_at ha)
              (fperm% hON3 : (WithDom (FmpzMpolyAtCap st3 (out +
                40#64) (mpolyMul A.den B.num) alOD3) dOD3 ⋆ _) m3)
            have hOM := withDom_sep_merge (fperm% hOD3 :
              (WithDom (FmpzMpolyAt st3 out (mpolyMul A.num B.den)) dON2 ⋆
               WithDom (FmpzMpolyAt st3 (out + 40#64) (mpolyMul A.den B.num)) dOD3 ⋆ _) m3)
            have hDenNe : (mpolyMul A.den B.num).terms ≠ [] :=
              mpolyMul_ne_zero hcanA.2.2.1 hcanB.2.1 (by rw [← hcanA.1, hnvEq]) hcanA.2.2.2.1 hBNe
            have hRawOut := withDom_mono_pred
              (P' := FmpzMpolyQRawAt st3 out ⟨mpolyMul A.num B.den, mpolyMul A.den B.num⟩)
              (fun _ h => ⟨by dsimp [mpolyMul, mpolyCanon]; exact hcanA.1, hDenNe, h⟩) hOM
            refine wp_call_spec hQCanon ?_; dsimp only [vals, Arg.val]
            refine ⟨pool, arena, st3, ar3, ⟨mpolyMul A.num B.den, mpolyMul A.den B.num⟩,
              fun k => dON2 k ∨ dOD3 k, _, hwfSt3, hwfAr3, fperm% hRawOut, ?_⟩
            dsimp only; intro rc3 st4 ar4 dOut4 m4 _ hwfSt4 hExtSt34 hwfAr4 hExtAr34 hCons34
            have hExtSt04 := PoolState.Extends.trans hExtSt03 hExtSt34
            have hExtAr04 := ArenaState.Extends.trans hExtAr03 hExtAr34
            have hCons04 : ar.Conserves ar4 dRes (fun k => dRes k ∨ dOut4 k) :=
              arena_conserves_trans_dom hExtAr03 hExtAr34 hwfAr4 hCons03
                (arena_conserves_pair_right hCons34)
            refine ⟨fun h1 Out hEqOut hm4 => ?_, fun h0 hm4 => ?_⟩
            · subst h1; fguard; fsteps_straight
              fsep_apply [mpolyCtxPtrs_unpack, FmpzMpolyQBinPre.mono hExtSt34,
                fmpzMpolyQBinPre_extract_res] at hm4
              have hNeRO : resPtr ≠ out := fmpzMpolyQSlot_at_ne (m := m4) (by
                have h0 := hm4
                fsep_apply [
                  fun (m0 : Mem 64) (hw : WithDom (FmpzMpolyQSlot resPtr) dRes m0) => hw.1,
                  fun (m0 : Mem 64) (hw : WithDom (FmpzMpolyQAt st4 out Out) dOut4 m0) =>
                    hw.1] at h0
                fperm h0)
              have hSetPre : (FmpzMpolyQUnaryPre st4 resPtr out Out dRes dOut4 ⋆
                  (FlintArenaAt arena ar4 ⋆ FmpzMpolyQBinRest st4 resPtr aPtr bPtr A B ⋆
                   cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st4 ⋆ R)) m4 := by
                unfold FmpzMpolyQUnaryPre; simp only [hNeRO, ↓reduceIte]; fperm hm4
              refine wp_call_spec hQSet ?_; dsimp only [vals, Arg.val]
              refine ⟨st4, ar4, Out, dRes, dOut4, _, hwfSt4, hwfAr4, fperm% hSetPre, ?_⟩
              dsimp only; intro rc4 ar5 dRes5 m5 _ hwfAr5 hExtAr45 hCons45
              have hExtAr05 := ArenaState.Extends.trans hExtAr04 hExtAr45
              have hCons05 : ar.Conserves ar5 dRes (fun k => dRes5 k ∨ dOut4 k) :=
                arena_conserves_trans_dom hExtAr04 hExtAr45 hwfAr5 hCons04
                  (arena_conserves_pair_left hCons45)
              refine ⟨fun h1 hm5 => ?_, fun h0 hm5 => ?_⟩
              · subst h1; fsteps_straight
                unfold FmpzMpolyQUnaryPost FmpzMpolyQUnaryRest at hm5;
                simp only [hNeRO, ↓reduceIte] at hm5
                obtain ⟨ar', hwf', hExt', hCons', hm'⟩ :=
                  fmpzMpolyQ_retire_arena_dom (m := m5) hwfAr5 hExtAr05 hCons05 (fperm% hm5)
                have hPost : (FlintPolyCtxAt ctx st4 ar' ⋆
                    FmpzMpolyQBinPost st4 resPtr aPtr bPtr A B Out dRes5 ⋆ R) m5 := by
                  unfold FmpzMpolyQBinPost; fperm hm'
                exact (hQ 1#64 st4 ar' dRes5 m5 (Or.inr rfl) hwfSt4 hExtSt04 hwf' hExt' hCons').1
                  rfl Out hBNe hEqOut hPost
              · subst h0; fsteps_straight
                unfold FmpzMpolyQUnaryFail FmpzMpolyQUnaryRest at hm5;
                simp only [hNeRO, ↓reduceIte] at hm5
                obtain ⟨ar', hwf', hExt', hCons', hm'⟩ :=
                  fmpzMpolyQ_retire_arena_dom (m := m5) hwfAr5 hExtAr05 hCons05 (fperm% hm5)
                have hFail : (FlintPolyCtxAt ctx st4 ar' ⋆
                    FmpzMpolyQBinFail st4 resPtr aPtr bPtr A B dRes5 ⋆ R) m5 := by
                  unfold FmpzMpolyQBinFail; fperm hm'
                exact (hQ 0#64 st4 ar' dRes5 m5 (Or.inl rfl) hwfSt4 hExtSt04 hwf' hExt' hCons').2
                  rfl hFail
            · subst h0; fguard; fsteps_straight
              fsep_apply [FmpzMpolyQBinPre.mono hExtSt34] at hm4
              obtain ⟨ar', hwf', hExt', hCons', hm'⟩ :=
                fmpzMpolyQ_retire_dom (m := m4) hwfAr4 hExtAr04 hCons04 (fperm% hm4)
              fsep_apply [fmpzMpolyQBinPre_to_fail] at hm'
              exact (hQ 0#64 st4 ar' dRes m4 (Or.inl rfl) hwfSt4 hExtSt04 hwf' hExt' hCons').2
                rfl (fperm% hm')
          · subst h0; fguard; fsteps_straight
            have hF2 :=
              sep_mono (M := m3) (P := F2 st2) (P' := F2 st3) (fun _ h => hF2m st2 st3 _ hExtSt23 h)
              (fperm% hm3)
            have hRest2 := hFail2 st3 alOD3 dOD3 m3 _ hExtSt23 (fperm% hF2)
            obtain ⟨ar', hwf', hExt', hCons', hm'⟩ :=
              fmpzMpolyQ_retire_two_dom (m := m3) hwfAr3 hExtAr03 hCons03 (fperm% hRest2)
            fsep_apply [fmpzMpolyQBinPre_to_fail] at hm'
            exact (hQ 0#64 st3 ar' dRes m3 (Or.inl rfl) hwfSt3 hExtSt03 hwf' hExt' hCons').2
              rfl (fperm% hm')
        · subst h0; fguard; fsteps_straight
          have hF1 :=
            sep_mono (M := m2) (P := F1 st) (P' := F1 st2) (fun _ h => hF1m st st2 _ hExtSt12 h)
            (fperm% hm2)
          have hRest1 := hFail1 st2 alON2 dON2 m2 _ hExtSt12 (fperm% hF1)
          obtain ⟨ar', hwf', hExt', hCons', hm'⟩ :=
            fmpzMpolyQ_retire_two_dom (m := m2) hwfAr2 hExtAr02 hCons02 (fperm% hRest1)
          fsep_apply [fmpzMpolyQBinPre_to_fail] at hm'
          exact (hQ 0#64 st2 ar' dRes m2 (Or.inl rfl) hwfSt2 hExtSt12 hwf' hExt' hCons').2
            rfl (fperm% hm')

/-- `fmpz_mpoly_q_div(ctx, res, a, b) -> {0, 1}`: dual-mode (disjoint ∨ aliasing-safe). -/
theorem fmpz_mpoly_q_div_wp (Γ : Env)
    (hQZero : Γ.Has "fmpz_mpoly_q_zero" fmpzMpolyQZeroSpec)
    (hQAlloc : Γ.Has "fmpz_mpoly_q_alloc_temp" fmpzMpolyQAllocTempSpec)
    (hMulCap : Γ.Has "fmpz_mpoly_mul" fmpzMpolyMulCapSpec)
    (hQCanon : Γ.Has "fmpz_mpoly_q_canonicalise" fmpzMpolyQCanonicalisePtrsSpec)
    (hQSet : Γ.Has "fmpz_mpoly_q_set" fmpzMpolyQSetSpec) :
    ∀ xs m Q X, fmpzMpolyQDivFullSpec xs m Q X → Func.wp Γ fmpz_mpoly_q_div.body xs m Q X := by
  intro xs m Q X h
  rcases h with hDisj | hAlias
  · rcases xs with ⟨ctx, res, a, b, ⟨⟩⟩
    rcases hDisj with ⟨st, ar, A, B, dRes, R, hwfSt, hwfAr, hnvEq, hm, hQ⟩
    obtain ⟨hNeRA, hNeRB, hNeAB, hPre⟩ := fmpzMpolyQBinPre_of_disj (fperm% hm :
      (WithDom (FmpzMpolyQSlot res) dRes ⋆ FmpzMpolyQAt st a A ⋆ FmpzMpolyQAt st b B ⋆ _) m)
    refine fmpz_mpoly_q_div_alias_wp Γ hQZero hQAlloc hMulCap hQCanon hQSet _ m Q X
      ⟨st, ar, A, B, dRes, R, hwfSt, hwfAr, hnvEq, fperm% hPre, ?_⟩
    dsimp only; intro rc st' ar' dRes' m' hrc hwfSt' hExtSt' hwfAr' hExtAr' hCons'
    refine ⟨fun h1 Out hBNe hEq hm' => ?_, fun h0 hm' => ?_⟩
    · unfold FmpzMpolyQBinPost FmpzMpolyQBinRest at hm';
      simp only [hNeRA, hNeRB, hNeAB, ↓reduceIte] at hm'
      exact (hQ rc st' ar' dRes' m' hrc hwfSt' hExtSt' hwfAr' hExtAr' hCons').1 h1 Out hBNe hEq
        (fperm% hm')
    · unfold FmpzMpolyQBinFail FmpzMpolyQBinRest at hm';
      simp only [hNeRA, hNeRB, hNeAB, ↓reduceIte] at hm'
      exact (hQ rc st' ar' dRes' m' hrc hwfSt' hExtSt' hwfAr' hExtAr' hCons').2 h0
        (fperm% hm')
  · exact fmpz_mpoly_q_div_alias_wp Γ hQZero hQAlloc hMulCap hQCanon hQSet xs m Q X hAlias

end

end LeanQbe.T.Examples.Flint.Proofs
