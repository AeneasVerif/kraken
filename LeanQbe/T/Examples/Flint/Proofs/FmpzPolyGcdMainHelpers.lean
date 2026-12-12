/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Src.FmpzPoly
public import LeanQbe.T.Examples.Flint.Spec.FmpzPolyFull
public import LeanQbe.T.Examples.Flint.Proofs.FmpzPolyMath
public import LeanQbe.T.Examples.Flint.Proofs.FmpzPolyAlgMath
public import LeanQbe.T.Examples.Flint.Proofs.FmpzPolyCore
public import LeanQbe.T.Examples.Flint.Proofs.FmpzPolyRing
public import LeanQbe.T.Examples.Flint.Proofs.FmpzPolyMulInf
public import LeanQbe.T.Examples.Flint.Proofs.FmpzPolyDiv
public import LeanQbe.T.Examples.Flint.Proofs.FmpzPolyGcd
public import LeanQbe.T.Examples.Flint.Proofs.BigNumOom
public import LeanQbe.T.Examples.Flint.Proofs.FrameCalcKit
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.WPLemmas
import Kraken.Separation
import Init.Omega

/-!
# Shared GCD & 7-Chunk Scratch Helpers (`Flint/Proofs/FmpzPolyGcdMainHelpers.lean`)

Pure GCD/PRS lemmas, `FmpzPolyBinCapPre` adapters, shared 7-chunk scratch allocator & 3-header
initializer (`alloc7_poly_scratch_wp`, `init3_poly_hdrs_m` — reused by both `fmpz_poly_gcd` and
`fmpz_poly_resultant`), and modular WP phase helpers for `fmpz_poly_gcd`.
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
open LeanQbe.T.Examples.Flint.Src.FmpzPoly
open LeanQbe.T.Examples.Flint.Spec
open scoped LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.C0Grind

public section

/-! ## 1. Pure GCD & PRS Algebraic Corollaries -/

theorem zPolyIsGcd_zero_zero : zPolyIsGcd [] [] [] :=
  ⟨rfl, Or.inl rfl, ⟨[], rfl⟩, ⟨[], rfl⟩, fun _ _ _ => ⟨[], rfl⟩⟩

theorem zPolyIsGcd_of_unit_right {U V : FmpzPoly} (hU : zPolyIsPrimitive U)
    (hV : zPolyIsPrimitive V) (hV1 : V.length = 1) : zPolyIsGcd [1] U V := by
  have hVeq : V = [1] := by
    cases h : V with
    | nil => rw [h] at hV1; simp at hV1
    | cons c tl =>
      cases tl with
      | cons _ _ => rw [h] at hV1; simp at hV1
      | nil =>
        have hc1 : c.natAbs = 1 := by
          have := hV.2.2.1; rw [h] at this; simpa [zPolyContent] using this
        have hpos : 0 < c := by
          have := hV.2.2.2; rw [h] at this; unfold zPolyLead at this
          rw [← h, ← hV.1, h] at this; simpa [polyLastD] using this
        have : c = 1 := by omega
        rw [this]
  rw [hVeq]; exact zPolyIsGcd_one_of_primitive hU

theorem zPolyIsGcd_zero_left_cases {B : FmpzPoly} (hnorm : zPolyIsNormal B) :
    (0 < zPolyLead B → zPolyIsGcd B [] B) ∧
    (zPolyLead B < 0 → zPolyIsGcd (zPolyNeg B) [] B) := by
  have h := zPolyIsGcd_zero_left B
  dsimp only at h
  constructor
  · intro hpos; have hnot : ¬ zPolyLead B < 0 := by omega
    simp only [hnot, ↓reduceIte] at h; rwa [← hnorm] at h
  · intro hneg; simp only [hneg, ↓reduceIte] at h; exact h

theorem zPolyPrimitivePart_length {p : FmpzPoly} (hne : zPolyNormalise p ≠ []) :
    (zPolyPrimitivePart p).length = (zPolyNormalise p).length := by
  have hsc := zPolyScale_content_primitivePart p
  dsimp only at hsc
  have hcp := zPolyContent_pos hne
  have hprim := (zPolyPrimitivePart_props hne).1
  let d : Int := if zPolyLead p < 0 then -(zPolyContent p : Int) else (zPolyContent p : Int)
  have hd : d ≠ 0 := by dsimp only [d]; split <;> omega
  have hml := zPolyMul_lead_length (zPolyIsNormal_of_last_ne_zero (p := [d]) (Or.inr (by simpa)))
    hprim.1 (by simp) hprim.2.1
  rw [← zPolyScale_eq_mul_const, show zPolyScale d (zPolyPrimitivePart p) = zPolyNormalise p from
    hsc] at hml
  simp at hml; omega

private theorem sep_move_mid {A B C : Mem 64 → Prop} {m : Mem 64}
    (h : (B ⋆ (A ⋆ C)) m) : ((A ⋆ B) ⋆ C) m := by framecalc using h

/-! ## 2. `FmpzPolyBinCapPre` Aliasing & Operand Adapters -/

theorem fmpzPolyBinCapPre_eq_of_alias {st : PoolState} {res a : BitVec 64} {A B : FmpzPoly}
    {alloc allocA allocB : Nat} {dRes dA dB : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (FmpzPolyBinCapPre st res a a A B alloc allocA allocB dRes dA dB ⋆ R) m) : A = B := by
  unfold FmpzPolyBinCapPre at hm
  by_cases hr : res = a
  · subst hr; simp only [↓reduceIte] at hm
    rcases sep_iff.mp hm with ⟨_, _, _, _, ⟨hEq, _⟩, _⟩; exact hEq
  · simp only [hr, ↓reduceIte] at hm
    rcases sep_iff.mp hm with ⟨_, _, _, _, ⟨hEq, _⟩, _⟩; exact hEq

theorem fmpzPolyBinCapPre_swap {st : PoolState} {res a b : BitVec 64} {A B : FmpzPoly}
    {alloc allocA allocB : Nat} {dRes dA dB : BitVec 64 → Prop} {m : Mem 64} (hab : a ≠ b)
    (hm : FmpzPolyBinCapPre st res a b A B alloc allocA allocB dRes dA dB m) :
    FmpzPolyBinCapPre st res b a B A alloc allocB allocA dRes dB dA m := by
  unfold FmpzPolyBinCapPre at hm ⊢
  by_cases h1 : res = a
  · subst h1; simp only [hab, ↓reduceIte] at hm ⊢; framecalc using hm
  · simp only [h1, ↓reduceIte] at hm ⊢
    by_cases h2 : res = b
    · subst h2; simp only [↓reduceIte] at hm ⊢; framecalc using hm
    · have hba : b ≠ a := Ne.symm hab
      simp only [h2, hab, hba, ↓reduceIte] at hm ⊢; framecalc using hm

theorem fmpzPolyBinCapRest_swap {st : PoolState} {res a b : BitVec 64} {A B : FmpzPoly}
    {allocA allocB : Nat} {dA dB : BitVec 64 → Prop} {m : Mem 64} (hab : a ≠ b)
    (hm : FmpzPolyBinCapRest st res a b A B allocA allocB dA dB m) :
    FmpzPolyBinCapRest st res b a B A allocB allocA dB dA m := by
  unfold FmpzPolyBinCapRest at hm ⊢
  by_cases h1 : res = a
  · subst h1; simp only [hab, ↓reduceIte] at hm ⊢; exact hm
  · simp only [h1, ↓reduceIte] at hm ⊢
    by_cases h2 : res = b
    · subst h2; simp only [↓reduceIte] at hm ⊢; exact hm
    · have hba : b ≠ a := Ne.symm hab
      simp only [h2, hab, hba, ↓reduceIte] at hm ⊢; framecalc using hm

theorem fmpzPolyBinCapPre_to_buf_and_rebuild {st : PoolState} {res a b : BitVec 64} {A B : FmpzPoly}
    {alloc allocA allocB : Nat} {dRes dA dB : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (FmpzPolyBinCapPre st res a b A B alloc allocA allocB dRes dA dB ⋆ R) m) :
    ∃ (n0 : Nat) (ws0 : List (BitVec 64)),
      ws0.length = alloc ∧
      (WithDom (FmpzPolyBufAt res n0 ws0) dRes ⋆
       FmpzPolyBinCapRest st res a b A B allocA allocB dA dB ⋆ R) m ∧
      ∀ (ws1 : List (BitVec 64)) (dRes1 : BitVec 64 → Prop) (R' : Mem 64 → Prop) (m' : Mem 64),
        ws1.take n0 = ws0.take n0 →
        (WithDom (FmpzPolyBufAt res n0 ws1) dRes1 ⋆
         FmpzPolyBinCapRest st res a b A B allocA allocB dA dB ⋆ R') m' →
        (FmpzPolyBinCapPre st res a b A B ws1.length allocA allocB dRes1 dA dB ⋆ R') m' := by
  have hpackAt : ∀ (P : FmpzPoly) (hs : List (BitVec 64)) (ws1 : List (BitVec 64))
      (d1 : BitVec 64 → Prop) (R1 : Mem 64 → Prop) (m1 : Mem 64),
      zPolyIsNormal P → hs.length = P.length → BigIntListDenotes st hs P →
      ws1.take P.length = hs →
      (WithDom (FmpzPolyBufAt res P.length ws1) d1 ⋆ R1) m1 →
      (WithDom (FmpzPolyAtCap st res P ws1.length) d1 ⋆ R1) m1 := by
    intro P hs ws1 d1 R1 m1 hnorm hlen hden htk hm1
    obtain ⟨c1, hle1, hlt1, hd1, hfl1⟩ := fmpzPolyBufAt_withDom_unpack hm1
    have hsp : ws1 = ws1.take P.length ++ ws1.drop P.length :=
      (List.take_append_drop P.length ws1).symm
    exact fmpzPolyAtCap_withDom_pack (hs := ws1.take P.length) (tail := ws1.drop P.length) (m := m1)
      hnorm (by rw [htk]; exact hlen) (by simp; omega) hlt1 (by rw [htk]; exact hden) hd1
      (by rw [← hsp]; exact hfl1)
  unfold FmpzPolyBinCapPre at hm
  by_cases h1 : res = a
  · subst h1; simp only [↓reduceIte] at hm
    by_cases h2 : res = b
    · subst h2; simp only [↓reduceIte] at hm
      rcases sep_iff.mp hm with ⟨m1, m2, hu, hd,
        ⟨hAB, ⟨hnorm, c0, hs0, tl0, hl0, hal0, hlt0, hden0, hm1⟩, hdom⟩, hm2⟩
      refine ⟨A.length, hs0 ++ tl0, by simp [hal0], ?_, ?_⟩
      · unfold FmpzPolyBinCapRest; simp only [↓reduceIte]
        have hbuf : FmpzPolyBufAt res A.length (hs0 ++ tl0) m1 :=
          ⟨c0, by simp [hl0], by simp [hal0, hlt0], by simpa [List.length_append, hal0] using hm1⟩
        have h12 : (WithDom (FmpzPolyBufAt res A.length (hs0 ++ tl0)) dRes ⋆ R) m :=
          sep_iff.mpr ⟨m1, m2, hu, hd, ⟨hbuf, hdom⟩, hm2⟩
        framecalc using h12
      · intro ws1 dRes1 R' m' htk hm'
        unfold FmpzPolyBinCapRest at hm'; simp only [↓reduceIte] at hm'
        unfold FmpzPolyBinCapPre; simp only [↓reduceIte]
        have hAt := hpackAt A hs0 ws1 dRes1 R' m' hnorm hl0 hden0
          (by rw [htk, ← hl0, List.take_left]) (by framecalc using hm')
        exact sep_mono (P' := fun m => A = B ∧ WithDom (FmpzPolyAtCap st res A ws1.length) dRes1 m)
          (fun _ hx => ⟨hAB, hx⟩) hAt
    · simp only [h2, ↓reduceIte] at hm
      have h0 : (WithDom (FmpzPolyAtCap st res A alloc) dRes ⋆
          (WithDom (FmpzPolyAtCap st b B allocB) dB ⋆ R)) m := by framecalc using hm
      rcases sep_iff.mp h0 with ⟨m1, m2, hu, hd,
        ⟨⟨hnorm, c0, hs0, tl0, hl0, hal0, hlt0, hden0, hm1⟩, hdom⟩, hm2⟩
      refine ⟨A.length, hs0 ++ tl0, by simp [hal0], ?_, ?_⟩
      · unfold FmpzPolyBinCapRest; simp only [h2, ↓reduceIte]
        have hbuf : FmpzPolyBufAt res A.length (hs0 ++ tl0) m1 :=
          ⟨c0, by simp [hl0], by simp [hal0, hlt0], by simpa [List.length_append, hal0] using hm1⟩
        have h12 : (WithDom (FmpzPolyBufAt res A.length (hs0 ++ tl0)) dRes ⋆
            (WithDom (FmpzPolyAtCap st b B allocB) dB ⋆ R)) m :=
          sep_iff.mpr ⟨m1, m2, hu, hd, ⟨hbuf, hdom⟩, hm2⟩
        framecalc using h12
      · intro ws1 dRes1 R' m' htk hm'
        unfold FmpzPolyBinCapRest at hm'; simp only [h2, ↓reduceIte] at hm'
        unfold FmpzPolyBinCapPre; simp only [h2, ↓reduceIte]
        have hAt := hpackAt A hs0 ws1 dRes1 _ m' hnorm hl0 hden0
          (by rw [htk, ← hl0, List.take_left]) (by framecalc using hm')
        framecalc using hAt
  · simp only [h1, ↓reduceIte] at hm
    by_cases h2 : res = b
    · subst h2; simp only [↓reduceIte] at hm
      have h0 : (WithDom (FmpzPolyAtCap st res B alloc) dRes ⋆
          (WithDom (FmpzPolyAtCap st a A allocA) dA ⋆ R)) m := by framecalc using hm
      rcases sep_iff.mp h0 with ⟨m1, m2, hu, hd,
        ⟨⟨hnorm, c0, hs0, tl0, hl0, hal0, hlt0, hden0, hm1⟩, hdom⟩, hm2⟩
      refine ⟨B.length, hs0 ++ tl0, by simp [hal0], ?_, ?_⟩
      · unfold FmpzPolyBinCapRest; simp only [h1, ↓reduceIte]
        have hbuf : FmpzPolyBufAt res B.length (hs0 ++ tl0) m1 :=
          ⟨c0, by simp [hl0], by simp [hal0, hlt0], by simpa [List.length_append, hal0] using hm1⟩
        have h12 : (WithDom (FmpzPolyBufAt res B.length (hs0 ++ tl0)) dRes ⋆
            (WithDom (FmpzPolyAtCap st a A allocA) dA ⋆ R)) m :=
          sep_iff.mpr ⟨m1, m2, hu, hd, ⟨hbuf, hdom⟩, hm2⟩
        framecalc using h12
      · intro ws1 dRes1 R' m' htk hm'
        unfold FmpzPolyBinCapRest at hm'; simp only [h1, ↓reduceIte] at hm'
        unfold FmpzPolyBinCapPre; simp only [h1, ↓reduceIte]
        have hAt := hpackAt B hs0 ws1 dRes1 _ m' hnorm hl0 hden0
          (by rw [htk, ← hl0, List.take_left]) (by framecalc using hm')
        framecalc using hAt
    · simp only [h2, ↓reduceIte] at hm
      by_cases h3 : a = b
      · subst h3; simp only [↓reduceIte] at hm
        rcases sep_iff.mp hm with ⟨m12, m3, hu12, hd12, ⟨hAB, h12⟩, hm3⟩
        have h0 : (WithDom (FmpzPolySlotCap res alloc) dRes ⋆
            (WithDom (FmpzPolyAtCap st a A allocA) dA ⋆ R)) m := by
          have := sep_iff.mpr ⟨m12, m3, hu12, hd12, h12, hm3⟩; framecalc using this
        rcases sep_iff.mp h0 with ⟨m1, m2, hu, hd, ⟨⟨n0, ws0, hl0, hbuf⟩, hdom⟩, hm2⟩
        refine ⟨n0, ws0, hl0, ?_, ?_⟩
        · unfold FmpzPolyBinCapRest; simp only [h1, ↓reduceIte]
          have h12' : (WithDom (FmpzPolyBufAt res n0 ws0) dRes ⋆
              (WithDom (FmpzPolyAtCap st a A allocA) dA ⋆ R)) m :=
            sep_iff.mpr ⟨m1, m2, hu, hd, ⟨hbuf, hdom⟩, hm2⟩
          framecalc using h12'
        · intro ws1 dRes1 R' m' _ hm'
          unfold FmpzPolyBinCapRest at hm'; simp only [h1, ↓reduceIte] at hm'
          unfold FmpzPolyBinCapPre; simp only [h1, ↓reduceIte]
          have hsp := withDom_mono_pred (P := FmpzPolyBufAt res n0 ws1)
            (P' := FmpzPolySlotCap res ws1.length) (fun _ hb => fmpzPolyBufAt_to_slotCap hb)
            (by framecalc using hm' : (WithDom (FmpzPolyBufAt res n0 ws1) dRes1 ⋆ _) m')
          have h0' : ((WithDom (FmpzPolySlotCap res ws1.length) dRes1 ⋆
              WithDom (FmpzPolyAtCap st a A allocA) dA) ⋆ R') m' := by framecalc using hsp
          exact sep_mono (P' := fun m => A = B ∧ (WithDom (FmpzPolySlotCap res ws1.length) dRes1 ⋆
              WithDom (FmpzPolyAtCap st a A allocA) dA) m) (fun _ hx => ⟨hAB, hx⟩) h0'
      · simp only [h3, ↓reduceIte] at hm
        have h0 : (WithDom (FmpzPolySlotCap res alloc) dRes ⋆
            ((WithDom (FmpzPolyAtCap st a A allocA) dA ⋆
              WithDom (FmpzPolyAtCap st b B allocB) dB) ⋆ R)) m := by framecalc using hm
        rcases sep_iff.mp h0 with ⟨m1, m2, hu, hd, ⟨⟨n0, ws0, hl0, hbuf⟩, hdom⟩, hm2⟩
        refine ⟨n0, ws0, hl0, ?_, ?_⟩
        · unfold FmpzPolyBinCapRest; simp only [h1, h2, h3, ↓reduceIte]
          have h12' : (WithDom (FmpzPolyBufAt res n0 ws0) dRes ⋆
              ((WithDom (FmpzPolyAtCap st a A allocA) dA ⋆
                WithDom (FmpzPolyAtCap st b B allocB) dB) ⋆ R)) m :=
            sep_iff.mpr ⟨m1, m2, hu, hd, ⟨hbuf, hdom⟩, hm2⟩
          framecalc using h12'
        · intro ws1 dRes1 R' m' _ hm'
          unfold FmpzPolyBinCapRest at hm'; simp only [h1, h2, h3, ↓reduceIte] at hm'
          unfold FmpzPolyBinCapPre; simp only [h1, h2, h3, ↓reduceIte]
          have hsp := withDom_mono_pred (P := FmpzPolyBufAt res n0 ws1)
            (P' := FmpzPolySlotCap res ws1.length) (fun _ hb => fmpzPolyBufAt_to_slotCap hb)
            (by framecalc using hm' : (WithDom (FmpzPolyBufAt res n0 ws1) dRes1 ⋆ _) m')
          framecalc using hsp

theorem binCapPre_content_a {st0 : PoolState} {pool res p1 p2 : BitVec 64} {P1 P2 : FmpzPoly}
    {alloc al1 al2 : Nat} {dRes d1 d2 : BitVec 64 → Prop} {R : Mem 64 → Prop} {m0 : Mem 64}
    {K : BitVec 64 → Mem 64 → Prop} {X : XPost} (hwf0 : st0.Wf)
    (hm0 : (BiPool.At pool st0 ⋆
      FmpzPolyBinCapPre st0 res p1 p2 P1 P2 alloc al1 al2 dRes d1 d2 ⋆ R) m0)
    (hK : ∀ c st1 m1, st1.Wf → st0.Extends st1 →
      (c = biOom ∨ BigInt.Denotes st1 c (zPolyContent P1 : Int)) →
      (BiPool.At pool st1 ⋆
       FmpzPolyBinCapPre st1 res p1 p2 P1 P2 alloc al1 al2 dRes d1 d2 ⋆ R) m1 → K c m1) :
    fmpzPolyContentCapSpec (pool, p1, ()) m0 (fun (c, ()) m1 => K c m1) X := by
  have hm0' : (FmpzPolyBinCapPre st0 res p1 p2 P1 P2 alloc al1 al2 dRes d1 d2 ⋆
      (BiPool.At pool st0 ⋆ R)) m0 := by framecalc using hm0
  unfold FmpzPolyBinCapPre at hm0'
  by_cases h1 : res = p1
  · subst h1; simp only [↓reduceIte] at hm0'
    by_cases h2 : res = p2
    · subst h2; simp only [↓reduceIte] at hm0'
      rcases sep_iff.mp hm0' with ⟨ma, mb, hua, hda, ⟨hEq, hP1⟩, hrest⟩
      refine ⟨st0, P1, alloc, dRes, _, hwf0,
        by have := sep_iff.mpr ⟨ma, mb, hua, hda, hP1, hrest⟩; framecalc using this, ?_⟩
      dsimp only; intro c st1 m1 hwf1 hExt1 hc hm1
      have h0 := sep_mono (P' := fun m => P1 = P2 ∧ WithDom (FmpzPolyAtCap st1 res P1 alloc) dRes m)
        (fun _ hx => ⟨hEq, hx⟩)
        (by framecalc using hm1 :
          (WithDom (FmpzPolyAtCap st1 res P1 alloc) dRes ⋆ (BiPool.At pool st1 ⋆ R)) m1)
      exact hK c st1 m1 hwf1 hExt1 hc
        (by unfold FmpzPolyBinCapPre; simp only [↓reduceIte]; exact sep_move_mid h0)
    · simp only [h2, ↓reduceIte] at hm0'
      refine ⟨st0, P1, alloc, dRes, _, hwf0, by framecalc using hm0', ?_⟩
      dsimp only; intro c st1 m1 hwf1 hExt1 hc hm1
      have hm1' := withDom_mono_pred (P' := FmpzPolyAtCap st1 p2 P2 al2)
        (fun _ h => FmpzPolyAtCap.mono hExt1 h)
        (by framecalc using hm1 : (WithDom (FmpzPolyAtCap st0 p2 P2 al2) d2 ⋆ _) m1)
      exact hK c st1 m1 hwf1 hExt1 hc
        (by unfold FmpzPolyBinCapPre; simp only [h2, ↓reduceIte]; framecalc using hm1')
  · simp only [h1, ↓reduceIte] at hm0'
    by_cases h2 : res = p2
    · subst h2; simp only [↓reduceIte] at hm0'
      refine ⟨st0, P1, al1, d1, _, hwf0, by framecalc using hm0', ?_⟩
      dsimp only; intro c st1 m1 hwf1 hExt1 hc hm1
      have hm1' := withDom_mono_pred (P' := FmpzPolyAtCap st1 res P2 alloc)
        (fun _ h => FmpzPolyAtCap.mono hExt1 h)
        (by framecalc using hm1 : (WithDom (FmpzPolyAtCap st0 res P2 alloc) dRes ⋆ _) m1)
      exact hK c st1 m1 hwf1 hExt1 hc
        (by unfold FmpzPolyBinCapPre; simp only [h1, ↓reduceIte]; framecalc using hm1')
    · simp only [h2, ↓reduceIte] at hm0'
      by_cases h3 : p1 = p2
      · subst h3; simp only [↓reduceIte] at hm0'
        rcases sep_iff.mp hm0' with ⟨ma, mb, hua, hda, ⟨hEq, h12⟩, hrest⟩
        refine ⟨st0, P1, al1, d1, _, hwf0,
          by have := sep_iff.mpr ⟨ma, mb, hua, hda, h12, hrest⟩; framecalc using this, ?_⟩
        dsimp only; intro c st1 m1 hwf1 hExt1 hc hm1
        have h0 := sep_mono (P' := fun m => P1 = P2 ∧ (WithDom (FmpzPolySlotCap res alloc) dRes ⋆
            WithDom (FmpzPolyAtCap st1 p1 P1 al1) d1) m)
          (fun _ hx => ⟨hEq, hx⟩)
          (by framecalc using hm1 :
            ((WithDom (FmpzPolySlotCap res alloc) dRes ⋆
              WithDom (FmpzPolyAtCap st1 p1 P1 al1) d1) ⋆ (BiPool.At pool st1 ⋆ R)) m1)
        exact hK c st1 m1 hwf1 hExt1 hc
          (by unfold FmpzPolyBinCapPre; simp only [h1, ↓reduceIte]; exact sep_move_mid h0)
      · simp only [h3, ↓reduceIte] at hm0'
        refine ⟨st0, P1, al1, d1, _, hwf0, by framecalc using hm0', ?_⟩
        dsimp only; intro c st1 m1 hwf1 hExt1 hc hm1
        have hm1' := withDom_mono_pred (P' := FmpzPolyAtCap st1 p2 P2 al2)
          (fun _ h => FmpzPolyAtCap.mono hExt1 h)
          (by framecalc using hm1 : (WithDom (FmpzPolyAtCap st0 p2 P2 al2) d2 ⋆ _) m1)
        exact hK c st1 m1 hwf1 hExt1 hc
          (by unfold FmpzPolyBinCapPre; simp only [h1, h2, h3, ↓reduceIte]; framecalc using hm1')

theorem binCapPre_content_b {st0 : PoolState} {pool res p1 p2 : BitVec 64} {P1 P2 : FmpzPoly}
    {alloc al1 al2 : Nat} {dRes d1 d2 : BitVec 64 → Prop} {R : Mem 64 → Prop} {m0 : Mem 64}
    {K : BitVec 64 → Mem 64 → Prop} {X : XPost} (hwf0 : st0.Wf)
    (hm0 : (BiPool.At pool st0 ⋆
      FmpzPolyBinCapPre st0 res p1 p2 P1 P2 alloc al1 al2 dRes d1 d2 ⋆ R) m0)
    (hK : ∀ c st1 m1, st1.Wf → st0.Extends st1 →
      (c = biOom ∨ BigInt.Denotes st1 c (zPolyContent P2 : Int)) →
      (BiPool.At pool st1 ⋆
       FmpzPolyBinCapPre st1 res p1 p2 P1 P2 alloc al1 al2 dRes d1 d2 ⋆ R) m1 → K c m1) :
    fmpzPolyContentCapSpec (pool, p2, ()) m0 (fun (c, ()) m1 => K c m1) X := by
  by_cases hab : p1 = p2
  · subst hab
    have hEq := fmpzPolyBinCapPre_eq_of_alias (by framecalc using hm0 :
      (FmpzPolyBinCapPre st0 res p1 p1 P1 P2 alloc al1 al2 dRes d1 d2 ⋆ _) m0)
    exact binCapPre_content_a hwf0 hm0 fun c st1 m1 hwf1 hExt1 hc hm1 =>
      hK c st1 m1 hwf1 hExt1 (hEq ▸ hc) hm1
  · have hmSw := sep_mono
      (P' := FmpzPolyBinCapPre st0 res p2 p1 P2 P1 alloc al2 al1 dRes d2 d1)
      (fun _ h => fmpzPolyBinCapPre_swap hab h)
      (by framecalc using hm0 :
        (FmpzPolyBinCapPre st0 res p1 p2 P1 P2 alloc al1 al2 dRes d1 d2 ⋆ _) m0)
    refine binCapPre_content_a hwf0 (by framecalc using hmSw) fun c st1 m1 hwf1 hExt1 hc hm1 => ?_
    have hsw := sep_mono
      (P' := FmpzPolyBinCapPre st1 res p1 p2 P1 P2 alloc al1 al2 dRes d1 d2)
      (fun _ h => fmpzPolyBinCapPre_swap (Ne.symm hab) h)
      (by framecalc using hm1 :
        (FmpzPolyBinCapPre st1 res p2 p1 P2 P1 alloc al2 al1 dRes d2 d1 ⋆ _) m1)
    exact hK c st1 m1 hwf1 hExt1 hc (by framecalc using hsw)

theorem binCapPre_primitive_part_a {st : PoolState} {ar : ArenaState}
    {ctx pool arena res a b dst : BitVec 64} {A B : FmpzPoly}
    {alloc allocA allocB capDst : Nat} {dRes dA dB dDst : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Tup Val [i64] → Mem 64 → Prop} {X : XPost}
    (hwf : st.Wf) (harWf : ar.Wf) (hcapGe : A.length ≤ capDst)
    (hm : (FlintPolyCtxPtrs ctx pool arena st ar ⋆ WithDom (FmpzPolySlotCap dst capDst) dDst ⋆
      FmpzPolyBinCapPre st res a b A B alloc allocA allocB dRes dA dB ⋆ R) m)
    (hK : ∀ rc st' m', (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
      (rc = 1#64 →
        (FlintPolyCtxPtrs ctx pool arena st' ar ⋆
         WithDom (FmpzPolyAtCap st' dst (zPolyPrimitivePart A) capDst) dDst ⋆
         FmpzPolyBinCapPre st' res a b A B alloc allocA allocB dRes dA dB ⋆ R) m' →
          Q (1#64, ()) m') ∧
      (rc = 0#64 →
        (FlintPolyCtxPtrs ctx pool arena st' ar ⋆ WithDom (FmpzPolySlotCap dst capDst) dDst ⋆
         FmpzPolyBinCapPre st' res a b A B alloc allocA allocB dRes dA dB ⋆ R) m' →
          Q (0#64, ()) m')) :
    fmpzPolyPrimitivePartCapSpec (ctx, dst, a, ()) m Q X := by
  have hneOf : ∀ {al : Nat} {d : BitVec 64 → Prop} {R1 : Mem 64 → Prop},
      (WithDom (FmpzPolySlotCap dst capDst) dDst ⋆ WithDom (FmpzPolyAtCap st a A al) d ⋆ R1) m →
      dst ≠ a := fun h => fmpzPolySlotCap_atCap_ne (m := m) h
  have hm0 : (FmpzPolyBinCapPre st res a b A B alloc allocA allocB dRes dA dB ⋆
      (FlintPolyCtxPtrs ctx pool arena st ar ⋆ WithDom (FmpzPolySlotCap dst capDst) dDst ⋆ R)) m :=
    by framecalc using hm
  unfold FmpzPolyBinCapPre at hm0
  by_cases h1 : res = a
  · subst h1; simp only [↓reduceIte] at hm0
    by_cases h2 : res = b
    · subst h2; simp only [↓reduceIte] at hm0
      rcases sep_iff.mp hm0 with ⟨m1, m2, hu, hd, ⟨hAB, hA⟩, hrest⟩
      have hm' : (FlintPolyCtxPtrs ctx pool arena st ar ⋆
          WithDom (FmpzPolySlotCap dst capDst) dDst ⋆
          WithDom (FmpzPolyAtCap st res A alloc) dRes ⋆ R) m := by
        have := sep_iff.mpr ⟨m1, m2, hu, hd, hA, hrest⟩; framecalc using this
      have hne := hneOf (by framecalc using hm')
      refine ⟨pool, arena, st, ar, A, capDst, alloc, dDst, dRes, R, hwf, harWf,
        by unfold FmpzPolyUnaryCapPre; simp only [hne, ↓reduceIte]; framecalc using hm', ?_⟩
      intro rc st' ar' al' d' m' hrc hwf' hExt _ _ _ hNoRe
      obtain ⟨hare, hde, hale⟩ := hNoRe hcapGe; subst ar' d' al'
      constructor
      · intro h1' hm1
        unfold FmpzPolyUnaryCapPost FmpzPolyUnaryCapRest at hm1; simp only [hne, ↓reduceIte] at hm1
        have h0' := sep_mono
          (P' := fun m => A = B ∧ WithDom (FmpzPolyAtCap st' res A alloc) dRes m)
          (fun _ hx => ⟨hAB, hx⟩)
          (by framecalc using hm1 : (WithDom (FmpzPolyAtCap st' res A alloc) dRes ⋆
            ((FlintPolyCtxPtrs ctx pool arena st' ar ⋆
              WithDom (FmpzPolyAtCap st' dst (zPolyPrimitivePart A) capDst) dDst) ⋆ R)) m')
        exact (hK rc st' m' hrc hwf' hExt).1 h1'
          (by unfold FmpzPolyBinCapPre; simp only [↓reduceIte]; exact sep_move_mid h0')
      · intro h0' hm1
        unfold FmpzPolyUnaryCapFail FmpzPolyUnaryCapRest at hm1; simp only [hne, ↓reduceIte] at hm1
        have h0'' := sep_mono
          (P' := fun m => A = B ∧ WithDom (FmpzPolyAtCap st' res A alloc) dRes m)
          (fun _ hx => ⟨hAB, hx⟩)
          (by framecalc using hm1 : (WithDom (FmpzPolyAtCap st' res A alloc) dRes ⋆
            ((FlintPolyCtxPtrs ctx pool arena st' ar ⋆
              WithDom (FmpzPolySlotCap dst capDst) dDst) ⋆ R)) m')
        exact (hK rc st' m' hrc hwf' hExt).2 h0'
          (by unfold FmpzPolyBinCapPre; simp only [↓reduceIte]; exact sep_move_mid h0'')
    · simp only [h2, ↓reduceIte] at hm0
      have hne := hneOf (by framecalc using hm0)
      refine ⟨pool, arena, st, ar, A, capDst, alloc, dDst, dRes,
        WithDom (FmpzPolyAtCap st b B allocB) dB ⋆ R, hwf, harWf,
        by unfold FmpzPolyUnaryCapPre; simp only [hne, ↓reduceIte]; framecalc using hm0, ?_⟩
      intro rc st' ar' al' d' m' hrc hwf' hExt _ _ _ hNoRe
      obtain ⟨hare, hde, hale⟩ := hNoRe hcapGe; subst ar' d' al'
      constructor
      · intro h1' hm1
        unfold FmpzPolyUnaryCapPost FmpzPolyUnaryCapRest at hm1; simp only [hne, ↓reduceIte] at hm1
        have hm1B := withDom_mono_pred (P' := FmpzPolyAtCap st' b B allocB)
          (fun _ h => FmpzPolyAtCap.mono hExt h)
          (by framecalc using hm1 : (WithDom (FmpzPolyAtCap st b B allocB) dB ⋆ _) m')
        exact (hK rc st' m' hrc hwf' hExt).1 h1'
          (by unfold FmpzPolyBinCapPre; simp only [h2, ↓reduceIte]; framecalc using hm1B)
      · intro h0' hm1
        unfold FmpzPolyUnaryCapFail FmpzPolyUnaryCapRest at hm1; simp only [hne, ↓reduceIte] at hm1
        have hm1B := withDom_mono_pred (P' := FmpzPolyAtCap st' b B allocB)
          (fun _ h => FmpzPolyAtCap.mono hExt h)
          (by framecalc using hm1 : (WithDom (FmpzPolyAtCap st b B allocB) dB ⋆ _) m')
        exact (hK rc st' m' hrc hwf' hExt).2 h0'
          (by unfold FmpzPolyBinCapPre; simp only [h2, ↓reduceIte]; framecalc using hm1B)
  · simp only [h1, ↓reduceIte] at hm0
    by_cases h2 : res = b
    · subst h2; simp only [↓reduceIte] at hm0
      have hne := hneOf (by framecalc using hm0)
      refine ⟨pool, arena, st, ar, A, capDst, allocA, dDst, dA,
        WithDom (FmpzPolyAtCap st res B alloc) dRes ⋆ R, hwf, harWf,
        by unfold FmpzPolyUnaryCapPre; simp only [hne, ↓reduceIte]; framecalc using hm0, ?_⟩
      intro rc st' ar' al' d' m' hrc hwf' hExt _ _ _ hNoRe
      obtain ⟨hare, hde, hale⟩ := hNoRe hcapGe; subst ar' d' al'
      constructor
      · intro h1' hm1
        unfold FmpzPolyUnaryCapPost FmpzPolyUnaryCapRest at hm1; simp only [hne, ↓reduceIte] at hm1
        have hm1B := withDom_mono_pred (P' := FmpzPolyAtCap st' res B alloc)
          (fun _ h => FmpzPolyAtCap.mono hExt h)
          (by framecalc using hm1 : (WithDom (FmpzPolyAtCap st res B alloc) dRes ⋆ _) m')
        exact (hK rc st' m' hrc hwf' hExt).1 h1'
          (by unfold FmpzPolyBinCapPre; simp only [h1, ↓reduceIte]; framecalc using hm1B)
      · intro h0' hm1
        unfold FmpzPolyUnaryCapFail FmpzPolyUnaryCapRest at hm1; simp only [hne, ↓reduceIte] at hm1
        have hm1B := withDom_mono_pred (P' := FmpzPolyAtCap st' res B alloc)
          (fun _ h => FmpzPolyAtCap.mono hExt h)
          (by framecalc using hm1 : (WithDom (FmpzPolyAtCap st res B alloc) dRes ⋆ _) m')
        exact (hK rc st' m' hrc hwf' hExt).2 h0'
          (by unfold FmpzPolyBinCapPre; simp only [h1, ↓reduceIte]; framecalc using hm1B)
    · simp only [h2, ↓reduceIte] at hm0
      by_cases h3 : a = b
      · subst h3; simp only [↓reduceIte] at hm0
        rcases sep_iff.mp hm0 with ⟨m1, m2, hu, hd, ⟨hAB, h12⟩, hrest⟩
        have hm' : (FlintPolyCtxPtrs ctx pool arena st ar ⋆
            WithDom (FmpzPolySlotCap dst capDst) dDst ⋆
            WithDom (FmpzPolyAtCap st a A allocA) dA ⋆
            WithDom (FmpzPolySlotCap res alloc) dRes ⋆ R) m := by
          have := sep_iff.mpr ⟨m1, m2, hu, hd, h12, hrest⟩; framecalc using this
        have hne := hneOf (by framecalc using hm')
        refine ⟨pool, arena, st, ar, A, capDst, allocA, dDst, dA,
          WithDom (FmpzPolySlotCap res alloc) dRes ⋆ R, hwf, harWf,
          by unfold FmpzPolyUnaryCapPre; simp only [hne, ↓reduceIte]; framecalc using hm', ?_⟩
        intro rc st' ar' al' d' m' hrc hwf' hExt _ _ _ hNoRe
        obtain ⟨hare, hde, hale⟩ := hNoRe hcapGe; subst ar' d' al'
        constructor
        · intro h1' hm1
          unfold FmpzPolyUnaryCapPost FmpzPolyUnaryCapRest at hm1
          simp only [hne, ↓reduceIte] at hm1
          have h0' := sep_mono (P' := fun m => A = B ∧ (WithDom (FmpzPolySlotCap res alloc) dRes ⋆
              WithDom (FmpzPolyAtCap st' a A allocA) dA) m) (fun _ hx => ⟨hAB, hx⟩)
            (by framecalc using hm1 : ((WithDom (FmpzPolySlotCap res alloc) dRes ⋆
              WithDom (FmpzPolyAtCap st' a A allocA) dA) ⋆
              ((FlintPolyCtxPtrs ctx pool arena st' ar ⋆
                WithDom (FmpzPolyAtCap st' dst (zPolyPrimitivePart A) capDst) dDst) ⋆ R)) m')
          exact (hK rc st' m' hrc hwf' hExt).1 h1'
            (by unfold FmpzPolyBinCapPre; simp only [h1, ↓reduceIte]; exact sep_move_mid h0')
        · intro h0' hm1
          unfold FmpzPolyUnaryCapFail FmpzPolyUnaryCapRest at hm1
          simp only [hne, ↓reduceIte] at hm1
          have h0'' := sep_mono (P' := fun m => A = B ∧ (WithDom (FmpzPolySlotCap res alloc) dRes ⋆
              WithDom (FmpzPolyAtCap st' a A allocA) dA) m) (fun _ hx => ⟨hAB, hx⟩)
            (by framecalc using hm1 : ((WithDom (FmpzPolySlotCap res alloc) dRes ⋆
              WithDom (FmpzPolyAtCap st' a A allocA) dA) ⋆
              ((FlintPolyCtxPtrs ctx pool arena st' ar ⋆
                WithDom (FmpzPolySlotCap dst capDst) dDst) ⋆ R)) m')
          exact (hK rc st' m' hrc hwf' hExt).2 h0'
            (by unfold FmpzPolyBinCapPre; simp only [h1, ↓reduceIte]; exact sep_move_mid h0'')
      · simp only [h3, ↓reduceIte] at hm0
        have hne := hneOf (by framecalc using hm0)
        refine ⟨pool, arena, st, ar, A, capDst, allocA, dDst, dA,
          WithDom (FmpzPolySlotCap res alloc) dRes ⋆ WithDom (FmpzPolyAtCap st b B allocB) dB ⋆ R,
          hwf, harWf,
          by unfold FmpzPolyUnaryCapPre; simp only [hne, ↓reduceIte]; framecalc using hm0, ?_⟩
        intro rc st' ar' al' d' m' hrc hwf' hExt _ _ _ hNoRe
        obtain ⟨hare, hde, hale⟩ := hNoRe hcapGe; subst ar' d' al'
        constructor
        · intro h1' hm1
          unfold FmpzPolyUnaryCapPost FmpzPolyUnaryCapRest at hm1
          simp only [hne, ↓reduceIte] at hm1
          have hm1B := withDom_mono_pred (P' := FmpzPolyAtCap st' b B allocB)
            (fun _ h => FmpzPolyAtCap.mono hExt h)
            (by framecalc using hm1 : (WithDom (FmpzPolyAtCap st b B allocB) dB ⋆ _) m')
          exact (hK rc st' m' hrc hwf' hExt).1 h1'
            (by unfold FmpzPolyBinCapPre; simp only [h1, h2, h3, ↓reduceIte]; framecalc using hm1B)
        · intro h0' hm1
          unfold FmpzPolyUnaryCapFail FmpzPolyUnaryCapRest at hm1
          simp only [hne, ↓reduceIte] at hm1
          have hm1B := withDom_mono_pred (P' := FmpzPolyAtCap st' b B allocB)
            (fun _ h => FmpzPolyAtCap.mono hExt h)
            (by framecalc using hm1 : (WithDom (FmpzPolyAtCap st b B allocB) dB ⋆ _) m')
          exact (hK rc st' m' hrc hwf' hExt).2 h0'
            (by unfold FmpzPolyBinCapPre; simp only [h1, h2, h3, ↓reduceIte]; framecalc using hm1B)

theorem binCapPre_primitive_part_b {st : PoolState} {ar : ArenaState}
    {ctx pool arena res a b dst : BitVec 64} {A B : FmpzPoly}
    {alloc allocA allocB capDst : Nat} {dRes dA dB dDst : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Tup Val [i64] → Mem 64 → Prop} {X : XPost}
    (hwf : st.Wf) (harWf : ar.Wf) (hcapGe : B.length ≤ capDst)
    (hm : (FlintPolyCtxPtrs ctx pool arena st ar ⋆ WithDom (FmpzPolySlotCap dst capDst) dDst ⋆
      FmpzPolyBinCapPre st res a b A B alloc allocA allocB dRes dA dB ⋆ R) m)
    (hK : ∀ rc st' m', (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
      (rc = 1#64 →
        (FlintPolyCtxPtrs ctx pool arena st' ar ⋆
         WithDom (FmpzPolyAtCap st' dst (zPolyPrimitivePart B) capDst) dDst ⋆
         FmpzPolyBinCapPre st' res a b A B alloc allocA allocB dRes dA dB ⋆ R) m' →
          Q (1#64, ()) m') ∧
      (rc = 0#64 →
        (FlintPolyCtxPtrs ctx pool arena st' ar ⋆ WithDom (FmpzPolySlotCap dst capDst) dDst ⋆
         FmpzPolyBinCapPre st' res a b A B alloc allocA allocB dRes dA dB ⋆ R) m' →
          Q (0#64, ()) m')) :
    fmpzPolyPrimitivePartCapSpec (ctx, dst, b, ()) m Q X := by
  by_cases hab : a = b
  · subst hab
    have hEq := fmpzPolyBinCapPre_eq_of_alias
      (by framecalc using hm :
        (FmpzPolyBinCapPre st res a a A B alloc allocA allocB dRes dA dB ⋆ _) m)
    exact binCapPre_primitive_part_a hwf harWf (hEq ▸ hcapGe) hm fun rc st' m' hrc hwf' hExt =>
      ⟨fun h1 hm1 => (hK rc st' m' hrc hwf' hExt).1 h1 (hEq ▸ hm1),
       fun h0 hm1 => (hK rc st' m' hrc hwf' hExt).2 h0 hm1⟩
  · have hmSw := sep_mono
      (P' := FmpzPolyBinCapPre st res b a B A alloc allocB allocA dRes dB dA)
      (fun _ h => fmpzPolyBinCapPre_swap hab h)
      (by framecalc using hm :
        (FmpzPolyBinCapPre st res a b A B alloc allocA allocB dRes dA dB ⋆ _) m)
    refine binCapPre_primitive_part_a hwf harWf hcapGe (by framecalc using hmSw) ?_
    intro rc st' m' hrc hwf' hExt
    constructor
    · intro h1 hm1
      have hsw := sep_mono
        (P' := FmpzPolyBinCapPre st' res a b A B alloc allocA allocB dRes dA dB)
        (fun _ h => fmpzPolyBinCapPre_swap (Ne.symm hab) h)
        (by framecalc using hm1 :
          (FmpzPolyBinCapPre st' res b a B A alloc allocB allocA dRes dB dA ⋆ _) m')
      exact (hK rc st' m' hrc hwf' hExt).1 h1 (by framecalc using hsw)
    · intro h0 hm1
      have hsw := sep_mono
        (P' := FmpzPolyBinCapPre st' res a b A B alloc allocA allocB dRes dA dB)
        (fun _ h => fmpzPolyBinCapPre_swap (Ne.symm hab) h)
        (by framecalc using hm1 :
          (FmpzPolyBinCapPre st' res b a B A alloc allocB allocA dRes dB dA ⋆ _) m')
      exact (hK rc st' m' hrc hwf' hExt).2 h0 (by framecalc using hsw)

end

/-! ## 3. Shared 7-Chunk Scratch Allocator & 3-Header Initializer (`gcd` & `resultant`) -/

public abbrev alloc7PolyScratchExpr (arena savedTop maxBv : BitVec 64)
    (onOk : Tup Val [i64] → Tup Val [i64] → Tup Val [i64] → Tup Val [i64] →
            Tup Val [i64] → Tup Val [i64] → Tup Val [i64] → Expr Val Cont [i64]) :
    Expr Val Cont [i64] :=
  .call (as := [i64, i64]) (bs := [i64]) "fmpz_poly_arena_alloc"
    (Arg.var arena, Arg.imm 24, ()) fun pu =>
  .call (as := [i64, i64]) (bs := [i64]) "fmpz_poly_arena_alloc"
    (Arg.var arena, Arg.imm 24, ()) fun pv =>
  .call (as := [i64, i64]) (bs := [i64]) "fmpz_poly_arena_alloc"
    (Arg.var arena, Arg.imm 24, ()) fun pr =>
  .let_ { sig := [i64, i64], code := OpCode.mul i64,
          args := (Arg.var maxBv, Arg.imm 8, ()) } fun sub =>
  .call (as := [i64, i64]) (bs := [i64]) "fmpz_poly_arena_alloc"
    (Arg.var arena, Arg.var sub.1, ()) fun pub =>
  .let_ { sig := [i64, i64], code := OpCode.mul i64,
          args := (Arg.var maxBv, Arg.imm 8, ()) } fun svb =>
  .call (as := [i64, i64]) (bs := [i64]) "fmpz_poly_arena_alloc"
    (Arg.var arena, Arg.var svb.1, ()) fun pvb =>
  .let_ { sig := [i64, i64], code := OpCode.mul i64,
          args := (Arg.var maxBv, Arg.imm 8, ()) } fun srb =>
  .call (as := [i64, i64]) (bs := [i64]) "fmpz_poly_arena_alloc"
    (Arg.var arena, Arg.var srb.1, ()) fun prb =>
  .call (as := [i64, i64]) (bs := [i64]) "fmpz_poly_arena_alloc"
    (Arg.var arena, Arg.imm 8, ()) fun prem =>
  .group (sig := [[]]) (fun _ => .cons (fun _ =>
    .let_ { sig := [i64, i64], code := OpCode.add i64,
            args := (Arg.var arena, Arg.imm 8, ()) } fun pa =>
    .store (Arg.var (t := i64) savedTop) (Arg.var pa.1) (.ret (Arg.imm 0, ()))) .nil) fun jFail =>
  .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
          args := (Arg.var pu.1, Arg.imm 0, ()) } fun b1 =>
  .jnz (Arg.var b1.1) (.jump jFail.1 ())
    (.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
             args := (Arg.var pv.1, Arg.imm 0, ()) } fun b2 =>
     .jnz (Arg.var b2.1) (.jump jFail.1 ())
       (.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                args := (Arg.var pr.1, Arg.imm 0, ()) } fun b3 =>
        .jnz (Arg.var b3.1) (.jump jFail.1 ())
          (.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                   args := (Arg.var pub.1, Arg.imm 0, ()) } fun b4 =>
           .jnz (Arg.var b4.1) (.jump jFail.1 ())
             (.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                      args := (Arg.var pvb.1, Arg.imm 0, ()) } fun b5 =>
              .jnz (Arg.var b5.1) (.jump jFail.1 ())
                (.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                         args := (Arg.var prb.1, Arg.imm 0, ()) } fun b6 =>
                 .jnz (Arg.var b6.1) (.jump jFail.1 ())
                   (.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                            args := (Arg.var prem.1, Arg.imm 0, ()) } fun b7 =>
                    .jnz (Arg.var b7.1) (.jump jFail.1 ())
                      (onOk pu pv pr pub pvb prb prem)))))))

public section

theorem alloc7_poly_scratch_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hAlloc : Γ.Has "fmpz_poly_arena_alloc" fmpzPolyArenaAllocSpec)
    {arena : BitVec 64} {ar1 : ArenaState} {maxN : Nat} {R : Mem 64 → Prop} {m0 : Mem 64}
    {onOk : Tup Val [i64] → Tup Val [i64] → Tup Val [i64] → Tup Val [i64] →
            Tup Val [i64] → Tup Val [i64] → Tup Val [i64] → Expr Val Cont [i64]}
    (har1 : ar1.Wf) (hmaxPos : 1 ≤ maxN) (hmaxLt : maxN < 2 ^ 58)
    (hm0 : (FlintArenaAt arena ar1 ⋆ R) m0)
    (hFail : ∀ mF, (FlintArenaAt arena ar1 ⋆ R) mF → Q (0#64, ()) mF)
    (hOk : ∀ (uP vP rP ubP vbP rbP remP : BitVec 64) (arF : ArenaState) (mF : Mem 64),
      let dU : BitVec 64 → Prop := fun k => inRange uP 24 k ∨ inRange ubP (8 * maxN) k
      let dV : BitVec 64 → Prop := fun k => inRange vP 24 k ∨ inRange vbP (8 * maxN) k
      let dR : BitVec 64 → Prop := fun k => inRange rP 24 k ∨ inRange rbP (8 * maxN) k
      remP ≠ 0#64 →
      ArenaFrameInv ar1 arF (fun k => dU k ∨ dV k ∨ dR k ∨ inRange remP 8 k) →
      (FlintArenaAt arena arF ⋆ region uP 24 ⋆ region vP 24 ⋆ region rP 24 ⋆
       region ubP (8 * maxN) ⋆ region vbP (8 * maxN) ⋆ region rbP (8 * maxN) ⋆
       region remP 8 ⋆ MemDom ar1.retired ⋆ R) mF →
      wp Γ Q X (onOk (uP, ()) (vP, ()) (rP, ()) (ubP, ()) (vbP, ()) (rbP, ()) (remP, ())) mF) :
    wp Γ Q X (alloc7PolyScratchExpr arena (BitVec.ofNat 64 ar1.top)
      (BitVec.ofNat 64 maxN) onOk) m0 := by
  have hmaxNat : (BitVec.ofNat 64 maxN).toNat = maxN := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hmul8 : (BitVec.ofNat 64 maxN * 8).toNat = 8 * maxN := by
    rw [BitVec.toNat_mul, hmaxNat, show (8 : BitVec 64).toNat = 8 from rfl,
      Nat.mod_eq_of_lt (by omega)]; omega
  have h24N : (24 : BitVec 64).toNat = 24 := rfl
  have h24al : (((if 24 = 0 then 8 else 24) + 7) / 8) * 8 = 24 := rfl
  have h8N : (8 : BitVec 64).toNat = 8 := rfl
  have h8al : (((if 8 = 0 then 8 else 8) + 7) / 8) * 8 = 8 := rfl
  have hsz8M : (((if 8 * maxN = 0 then 8 else 8 * maxN) + 7) / 8) * 8 = 8 * maxN := by
    split <;> omega
  have hstep := fun {arA : ArenaState} {D : BitVec 64 → Prop} {mA : Mem 64}
      {P1 : Mem 64 → Prop} {sz : BitVec 64} (hI : ArenaFrameInv ar1 arA D)
      (hmA : (FlintArenaAt arena arA ⋆ MemDom D ⋆ P1) mA)
      {K : BitVec 64 → Mem 64 → Prop}
      (hK : ∀ p mB arB,
        let al := (((if sz.toNat = 0 then 8 else sz.toNat) + 7) / 8) * 8
        arB = (if p = 0#64 then arA else arA.bump al) →
        ArenaFrameInv ar1 arB
          (fun k => D k ∨ (if p = 0#64 then fun _ => False else inRange p al) k) →
        (p = 0#64 ∨ p = arA.bufPtr + BitVec.ofNat 64 arA.top) →
        (FlintArenaAt arena arB ⋆
          MemDom (fun k => D k ∨ (if p = 0#64 then fun _ => False else inRange p al) k) ⋆
          P1) mB →
        K p mB) =>
    (⟨arA, MemDom D ⋆ P1, hI.1, by framecalc using hmA, fun p mB hR => by
      have hR' : (p = 0#64 ∧ (FlintArenaAt arena arA ⋆ MemDom D ⋆ P1) mB) ∨
          (p = arA.bufPtr + BitVec.ofNat 64 arA.top ∧ p ≠ 0#64 ∧
           (((if sz.toNat = 0 then 8 else sz.toNat) + 7) / 8) * 8 ≤ arA.cap - arA.top ∧
           (arA.bump ((((if sz.toNat = 0 then 8 else sz.toNat) + 7) / 8) * 8)).Wf ∧
           arA.Extends (arA.bump ((((if sz.toNat = 0 then 8 else sz.toNat) + 7) / 8) * 8)) ∧
           (FlintArenaAt arena (arA.bump ((((if sz.toNat = 0 then 8 else sz.toNat) + 7) / 8) * 8)) ⋆
            region p ((((if sz.toNat = 0 then 8 else sz.toNat) + 7) / 8) * 8) ⋆
            MemDom D ⋆ P1) mB) := by
        rcases hR with ⟨h0, h1⟩ | ⟨h1, h2, h3, h4, h5, h6⟩
        · exact Or.inl ⟨h0, by framecalc using h1⟩
        · exact Or.inr ⟨h1, h2, h3, h4, h5, by framecalc using h6⟩
      obtain ⟨hIn, hmB⟩ := arena_alloc_track hI hR'
      have hmM := memDom_merge (m := mB) (by framecalc using hmB)
      have hpOr : p = 0#64 ∨ p = arA.bufPtr + BitVec.ofNat 64 arA.top := by
        rcases hR' with ⟨h0, _⟩ | ⟨hpeq, _⟩; exact Or.inl h0; exact Or.inr hpeq
      exact hK p mB _ rfl hIn hpOr (by framecalc using hmM)⟩ :
      fmpzPolyArenaAllocSpec (arena, sz, ()) mA (fun (p, ()) mB => K p mB) X)
  have hmFrm := arena_enter_frame (arenaPtr := arena) (ar := ar1) hm0
  have h0Inv := arenaFrameInv_init har1
  have hmFrm0 : (FlintArenaAt arena ar1.clearRetired ⋆ MemDom (fun _ => False) ⋆
      (MemDom ar1.retired ⋆ R)) m0 := by rw [memDom_empty]; framecalc using hmFrm
  unfold alloc7PolyScratchExpr
  refine wp_call_spec hAlloc (hstep h0Inv hmFrm0 fun uP m1 ar_1 har_1 hI1 hp1 hm1 => ?_)
  refine wp_call_spec hAlloc (hstep hI1 hm1 fun vP m2 ar_2 har_2 hI2 hp2 hm2 => ?_)
  refine wp_call_spec hAlloc (hstep hI2 hm2 fun rP m3 ar_3 har_3 hI3 hp3 hm3 => ?_)
  wp_unfold
  refine wp_call_spec hAlloc (hstep hI3 hm3 fun ubP m4 ar_4 har_4 hI4 hp4 hm4 => ?_)
  wp_unfold
  refine wp_call_spec hAlloc (hstep hI4 hm4 fun vbP m5 ar_5 har_5 hI5 hp5 hm5 => ?_)
  wp_unfold
  refine wp_call_spec hAlloc (hstep hI5 hm5 fun rbP m6 ar_6 har_6 hI6 hp6 hm6 => ?_)
  refine wp_call_spec hAlloc (hstep hI6 hm6 fun remP m7 ar_7 har_7 hI7 hp7 hm7 => ?_)
  refine wp_join0 (fun mF => ∃ D, ArenaFrameInv ar1 ar_7 D ∧
      (FlintArenaAt arena ar_7 ⋆ MemDom D ⋆ MemDom ar1.retired ⋆ R) mF) ?_ ?_
  · rintro _ mF ⟨D, hID, hmF⟩; dsimp only [Blocks.get_here]; wp_unfold
    obtain ⟨hstTop, hmRel⟩ := arena_release_of_inv (m := mF) hID (by framecalc using hmF)
    exact ⟨hstTop, hFail _ hmRel⟩
  · intro jF hjF
    have hfailM : ∃ D, ArenaFrameInv ar1 ar_7 D ∧
        (FlintArenaAt arena ar_7 ⋆ MemDom D ⋆ MemDom ar1.retired ⋆ R) m7 :=
      ⟨_, hI7, by framecalc using hm7⟩
    fbranch hu0 huNz; · exact hjF m7 hfailM
    fbranch hv0 hvNz; · exact hjF m7 hfailM
    fbranch hr0 hrNz; · exact hjF m7 hfailM
    fbranch hub0 hubNz; · exact hjF m7 hfailM
    fbranch hvb0 hvbNz; · exact hjF m7 hfailM
    fbranch hrb0 hrbNz; · exact hjF m7 hfailM
    fbranch hrem0 hremNz; · exact hjF m7 hfailM
    have huNz : uP ≠ 0#64 := huNz; have hvNz : vP ≠ 0#64 := hvNz
    have hrNz : rP ≠ 0#64 := hrNz; have hubNz : ubP ≠ 0#64 := hubNz
    have hvbNz : vbP ≠ 0#64 := hvbNz; have hrbNz : rbP ≠ 0#64 := hrbNz
    have hremNz : remP ≠ 0#64 := hremNz
    dsimp only [Arg.val, lift2] at har_1 har_2 har_3 har_4 har_5 har_6 har_7 hI7 hm7
    have huEq := hp1.resolve_left huNz; have hvEq := hp2.resolve_left hvNz
    have hrEq := hp3.resolve_left hrNz; have hubEq := hp4.resolve_left hubNz
    have hvbEq := hp5.resolve_left hvbNz; have hrbEq := hp6.resolve_left hrbNz
    have hremEq := hp7.resolve_left hremNz
    let arF := ar1.clearRetired.bump 24 |>.bump 24 |>.bump 24
      |>.bump (8 * maxN) |>.bump (8 * maxN) |>.bump (8 * maxN) |>.bump 8
    have harEq : ar_7 = arF := by
      subst har_7 har_6 har_5 har_4 har_3 har_2 har_1
      simp only [huNz, hvNz, hrNz, hubNz, hvbNz, hrbNz, hremNz, ↓reduceIte, arF,
        h24N, h24al, h8N, h8al, hmul8, hsz8M]
    have hI7F : ArenaFrameInv ar1 arF (fun k =>
        (inRange uP 24 k ∨ inRange ubP (8 * maxN) k) ∨
        (inRange vP 24 k ∨ inRange vbP (8 * maxN) k) ∨
        (inRange rP 24 k ∨ inRange rbP (8 * maxN) k) ∨ inRange remP 8 k) := by
      obtain ⟨hwfF, hbufF, hcapF, htopF, hretF, hcovF⟩ := harEq ▸ hI7
      simp only [huNz, hvNz, hrNz, hubNz, hvbNz, hrbNz, hremNz, ↓reduceIte] at hcovF
      exact ⟨hwfF, hbufF, hcapF, htopF, hretF, fun k => by have := hcovF k; grind⟩
    have hm7Raw : (FlintArenaAt arena arF ⋆ region uP 24 ⋆ region vP 24 ⋆ region rP 24 ⋆
        region ubP (8 * maxN) ⋆ region vbP (8 * maxN) ⋆ region rbP (8 * maxN) ⋆
        region remP 8 ⋆ MemDom ar1.retired ⋆ R) m7 := by
      have hAll := harEq ▸ hm7
      have hcov := hI7.2.2.2.2.2
      rw [memDom_congr hcov, harEq,
        ← region_eq_memDom (by have := hI7F.1.2.1; have := hI7F.1.1; omega)] at hAll
      have hsum : arF.top - ar1.top =
          24 + (24 + (24 + (8 * maxN + (8 * maxN + (8 * maxN + 8))))) := by
        simp only [arF, ArenaState.bump, ArenaState.clearRetired]; omega
      rw [hsum] at hAll
      repeat rw [region_split (by omega)] at hAll
      have hpU : uP = ar1.bufPtr + BitVec.ofNat 64 ar1.top := huEq
      have hpV : vP = uP + BitVec.ofNat 64 24 := by
        rw [hvEq, hpU, har_1]; simp [huNz, ArenaState.bump, ArenaState.clearRetired,
          BitVec.add_assoc, BitVec.ofNat_add]
      have hpR : rP = vP + BitVec.ofNat 64 24 := by
        rw [hrEq, hpV, hpU, har_2, har_1]; simp [huNz, hvNz, ArenaState.bump,
          ArenaState.clearRetired, BitVec.add_assoc, BitVec.ofNat_add]
      have hpUb : ubP = rP + BitVec.ofNat 64 24 := by
        rw [hubEq, hpR, hpV, hpU, har_3, har_2, har_1]; simp [huNz, hvNz, hrNz,
          ArenaState.bump, ArenaState.clearRetired, BitVec.add_assoc, BitVec.ofNat_add]
      have hpVb : vbP = ubP + BitVec.ofNat 64 (8 * maxN) := by
        rw [hvbEq, hpUb, hpR, hpV, hpU, har_4, har_3, har_2, har_1]
        simp only [huNz, hvNz, hrNz, hubNz, ↓reduceIte, h24N, h24al, hmul8, hsz8M,
          ArenaState.bump, ArenaState.clearRetired, BitVec.ofNat_add, BitVec.add_assoc]
      have hpRb : rbP = vbP + BitVec.ofNat 64 (8 * maxN) := by
        rw [hrbEq, hpVb, hpUb, hpR, hpV, hpU, har_5, har_4, har_3, har_2, har_1]
        simp only [huNz, hvNz, hrNz, hubNz, hvbNz, ↓reduceIte, h24N, h24al, hmul8, hsz8M,
          ArenaState.bump, ArenaState.clearRetired, BitVec.ofNat_add, BitVec.add_assoc]
      have hpRem : remP = rbP + BitVec.ofNat 64 (8 * maxN) := by
        rw [hremEq, hpRb, hpVb, hpUb, hpR, hpV, hpU, har_6, har_5, har_4, har_3, har_2, har_1]
        simp only [huNz, hvNz, hrNz, hubNz, hvbNz, hrbNz, ↓reduceIte, h24N, h24al, hmul8, hsz8M,
          ArenaState.bump, ArenaState.clearRetired, BitVec.ofNat_add, BitVec.add_assoc]
      rw [← hpU, ← hpV, ← hpR, ← hpUb, ← hpVb, ← hpRb, ← hpRem] at hAll
      framecalc using hAll
    exact hOk uP vP rP ubP vbP rbP remP arF m7 hremNz hI7F hm7Raw

theorem init3_poly_hdrs_m {uP vP rP ubP vbP rbP : BitVec 64} {maxN : Nat}
    {R : Mem 64 → Prop} {m0 : Mem 64} (hmaxLt : maxN < 2 ^ 58)
    (hm0 : (region uP 24 ⋆ region vP 24 ⋆ region rP 24 ⋆
      region ubP (8 * maxN) ⋆ region vbP (8 * maxN) ⋆ region rbP (8 * maxN) ⋆ R) m0) :
    let m1 := storeMem m0 i64 uP ubP
    let m2 := storeMem m1 i64 (uP + 8) 0
    let m3 := storeMem m2 i64 (uP + 16) (BitVec.ofNat 64 maxN)
    let m4 := storeMem m3 i64 vP vbP
    let m5 := storeMem m4 i64 (vP + 8) 0
    let m6 := storeMem m5 i64 (vP + 16) (BitVec.ofNat 64 maxN)
    let m7 := storeMem m6 i64 rP rbP
    let m8 := storeMem m7 i64 (rP + 8) 0
    let m9 := storeMem m8 i64 (rP + 16) (BitVec.ofNat 64 maxN)
    ∃ mF : Mem 64, mF = m9 ∧
    storeOk m0 i64 uP ∧ storeOk m1 i64 (uP + 8) ∧ storeOk m2 i64 (uP + 16) ∧
    storeOk m3 i64 vP ∧ storeOk m4 i64 (vP + 8) ∧ storeOk m5 i64 (vP + 16) ∧
    storeOk m6 i64 rP ∧ storeOk m7 i64 (rP + 8) ∧ storeOk m8 i64 (rP + 16) ∧
    (WithDom (FmpzPolySlotCap uP maxN) (fun k => inRange uP 24 k ∨ inRange ubP (8 * maxN) k) ⋆
     WithDom (FmpzPolySlotCap vP maxN) (fun k => inRange vP 24 k ∨ inRange vbP (8 * maxN) k) ⋆
     WithDom (FmpzPolySlotCap rP maxN) (fun k => inRange rP 24 k ∨ inRange rbP (8 * maxN) k) ⋆
     R) mF := by
  obtain ⟨uw0, uw1, uw2, h1⟩ := region_to_fmpzPolyHdr_sep
    (by framecalc using hm0 : (region uP 24 ⋆ _) m0)
  obtain ⟨vw0, vw1, vw2, h2⟩ := region_to_fmpzPolyHdr_sep
    (by framecalc using h1 : (region vP 24 ⋆ _) m0)
  obtain ⟨rw0, rw1, rw2, h3⟩ := region_to_fmpzPolyHdr_sep
    (by framecalc using h2 : (region rP 24 ⋆ _) m0)
  obtain ⟨ubWs, hubL, h4⟩ := region_to_array64_sep (n := maxN) (by omega)
    (by framecalc using h3 : (region ubP (8 * maxN) ⋆ _) m0)
  obtain ⟨vbWs, hvbL, h5⟩ := region_to_array64_sep (n := maxN) (by omega)
    (by framecalc using h4 : (region vbP (8 * maxN) ⋆ _) m0)
  obtain ⟨rbWs, hrbL, h6⟩ := region_to_array64_sep (n := maxN) (by omega)
    (by framecalc using h5 : (region rbP (8 * maxN) ⋆ _) m0)
  have hst := fun {a old : BitVec 64} {P : Mem 64 → Prop} {m : Mem 64} (v : BitVec 64)
      (hm : (cell64 a old ⋆ P) m) =>
    (⟨storeMem m i64 a v, rfl, store_cell64 v hm⟩ :
      ∃ m', m' = storeMem m i64 a v ∧ storeOk m i64 a ∧ (cell64 a v ⋆ P) m')
  obtain ⟨m1, hm1e, hs1, hi1⟩ := hst ubP (by framecalc using h6 : (cell64 uP uw0 ⋆ _) m0)
  obtain ⟨m2, hm2e, hs2, hi2⟩ := hst 0#64 (by framecalc using hi1 : (cell64 (uP + 8#64) uw1 ⋆ _) m1)
  obtain ⟨m3, hm3e, hs3, hi3⟩ := hst (BitVec.ofNat 64 maxN)
    (by framecalc using hi2 : (cell64 (uP + 16#64) uw2 ⋆ _) m2)
  obtain ⟨m4, hm4e, hs4, hi4⟩ := hst vbP (by framecalc using hi3 : (cell64 vP vw0 ⋆ _) m3)
  obtain ⟨m5, hm5e, hs5, hi5⟩ := hst 0#64 (by framecalc using hi4 : (cell64 (vP + 8#64) vw1 ⋆ _) m4)
  obtain ⟨m6, hm6e, hs6, hi6⟩ := hst (BitVec.ofNat 64 maxN)
    (by framecalc using hi5 : (cell64 (vP + 16#64) vw2 ⋆ _) m5)
  obtain ⟨m7, hm7e, hs7, hi7⟩ := hst rbP (by framecalc using hi6 : (cell64 rP rw0 ⋆ _) m6)
  obtain ⟨m8, hm8e, hs8, hi8⟩ := hst 0#64 (by framecalc using hi7 : (cell64 (rP + 8#64) rw1 ⋆ _) m7)
  obtain ⟨m9, hm9e, hs9, hi9⟩ := hst (BitVec.ofNat 64 maxN)
    (by framecalc using hi8 : (cell64 (rP + 16#64) rw2 ⋆ _) m8)
  have hU0 := fmpzPolySlotCap_withDom_pack (p := uP) (cPtr := ubP) (n := 0) (alloc := maxN)
    (ws := ubWs) (D := fun k => inRange uP 24 k ∨ inRange ubP (8 * maxN) k) (m := m9)
    (Nat.zero_le _) hubL hmaxLt (fun _ => Iff.rfl) (by framecalc using hi9)
  have hV0 := fmpzPolySlotCap_withDom_pack (p := vP) (cPtr := vbP) (n := 0) (alloc := maxN)
    (ws := vbWs) (D := fun k => inRange vP 24 k ∨ inRange vbP (8 * maxN) k) (m := m9)
    (Nat.zero_le _) hvbL hmaxLt (fun _ => Iff.rfl) (by framecalc using hU0)
  have hR0 := fmpzPolySlotCap_withDom_pack (p := rP) (cPtr := rbP) (n := 0) (alloc := maxN)
    (ws := rbWs) (D := fun k => inRange rP 24 k ∨ inRange rbP (8 * maxN) k) (m := m9)
    (Nat.zero_le _) hrbL hmaxLt (fun _ => Iff.rfl) (by framecalc using hV0)
  subst hm9e hm8e hm7e hm6e hm5e hm4e hm3e hm2e hm1e
  exact ⟨_, rfl, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9, by framecalc using hR0⟩

end

/-! ## 4. `fmpz_poly_gcd` Modular AST & WP Phase Helpers -/

public abbrev gcdZeroBranchExpr (ctx pool arena res src : BitVec 64) :
    Expr Val Cont [i64] :=
  .load i64 (Arg.var src) fun ldC =>
  .let_ { sig := [i64, i64], code := OpCode.add i64,
          args := (Arg.var src, Arg.imm 8, ()) } fun p1 =>
  .load i64 (Arg.var p1.1) fun ldL =>
  .let_ { sig := [i64, i64], code := OpCode.sub i64,
          args := (Arg.var ldL, Arg.imm 1, ()) } fun p2 =>
  .let_ { sig := [i64, i64], code := OpCode.mul i64,
          args := (Arg.var p2.1, Arg.imm 8, ()) } fun p3 =>
  .let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var ldC, Arg.var p3.1, ()) }
    fun p4 =>
  .load i64 (Arg.var p4.1) fun ldLead =>
  .call (as := [i64, i64]) (bs := [i64]) "bi_is_neg" (Arg.var pool, Arg.var ldLead, ()) fun pNeg =>
  .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl,
          args := (Arg.var pNeg.1, Arg.imm 0, ()) } fun pB =>
  .jnz (Arg.var pB.1)
    (.call (as := [i64, i64, i64]) (bs := [i64]) "fmpz_poly_neg"
       (Arg.var ctx, Arg.var res, Arg.var src, ()) fun pr => .ret (Arg.var pr.1, ()))
    (.call (as := [i64, i64, i64]) (bs := [i64]) "fmpz_poly_set"
       (Arg.var arena, Arg.var res, Arg.var src, ()) fun pr => .ret (Arg.var pr.1, ()))

public abbrev gcdPrimPairExpr (ctx arena uP vP src1 src2 savedTop : BitVec 64)
    (jAfter : Cont []) : Expr Val Cont [i64] :=
  .group (sig := [[]]) (fun _ => .cons (fun _ =>
    .let_ { sig := [i64, i64], code := OpCode.add i64,
            args := (Arg.var arena, Arg.imm 8, ()) } fun pa =>
    .store (Arg.var (t := i64) savedTop) (Arg.var pa.1) (.ret (Arg.imm 0, ()))) .nil) fun jFail =>
  .call (as := [i64, i64, i64]) (bs := [i64]) "fmpz_poly_primitive_part"
    (Arg.var ctx, Arg.var uP, Arg.var src1, ()) fun r1 =>
  .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
          args := (Arg.var r1.1, Arg.imm 0, ()) } fun b1 =>
  .jnz (Arg.var b1.1) (.jump jFail.1 ())
    (.call (as := [i64, i64, i64]) (bs := [i64]) "fmpz_poly_primitive_part"
       (Arg.var ctx, Arg.var vP, Arg.var src2, ()) fun r2 =>
     .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
             args := (Arg.var r2.1, Arg.imm 0, ()) } fun b2 =>
     .jnz (Arg.var b2.1) (.jump jFail.1 ()) (.jump jAfter ()))

public abbrev gcdPrsLoopExpr (ctx arena res uP vP rP cg savedTop loopTop : BitVec 64) :
    Expr Val Cont [i64] :=
  .group (sig := [[]]) (fun _ => .cons (fun _ =>
    .call (as := [i64, i64, i64, i64]) (bs := [i64]) "fmpz_poly_scalar_mul_fmpz"
      (Arg.var ctx, Arg.var res, Arg.var uP, Arg.var cg, ()) fun pok =>
    .let_ { sig := [i64, i64], code := OpCode.add i64,
            args := (Arg.var arena, Arg.imm 8, ()) } fun pa =>
    .store (Arg.var (t := i64) savedTop) (Arg.var pa.1)
      (.ret (Arg.var pok.1, ()))) .nil) fun jExit =>
  .group (sig := [[]]) (fun jLoop => .cons (fun _ =>
    .let_ { sig := [i64, i64], code := OpCode.add i64,
            args := (Arg.var vP, Arg.imm 8, ()) } fun pv1 =>
    .load i64 (Arg.var pv1.1) fun ldV1 =>
    .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ugt i64 Ty.bool rfl,
            args := (Arg.var ldV1, Arg.imm 0, ()) } fun bGt0 =>
    .jnz (Arg.var bGt0.1)
      (.let_ { sig := [i64, i64], code := OpCode.add i64,
               args := (Arg.var vP, Arg.imm 8, ()) } fun pv2 =>
       .load i64 (Arg.var pv2.1) fun ldV2 =>
       .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
               args := (Arg.var ldV2, Arg.imm 1, ()) } fun bEq1 =>
       .jnz (Arg.var bEq1.1)
         (.load i64 (Arg.var uP) fun ldUc =>
          .let_ { sig := [i64, i64], code := OpCode.mul i64,
                  args := (Arg.imm 0, Arg.imm 8, ()) } fun q0 =>
          .let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var ldUc, Arg.var q0.1, ()) } fun q1 =>
          .store (Arg.imm (t := i64) 3) (Arg.var q1.1)
            (.let_ { sig := [i64, i64], code := OpCode.add i64,
                     args := (Arg.var uP, Arg.imm 8, ()) } fun q2 =>
             .store (Arg.imm (t := i64) 1) (Arg.var q2.1) (.jump jExit.1 ())))
         (.call (as := [i64, i64, i64, i64]) (bs := [i64]) "fmpz_poly_pseudo_rem"
            (Arg.var ctx, Arg.var rP, Arg.var uP, Arg.var vP, ()) fun rPrem =>
          .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                  args := (Arg.var rPrem.1, Arg.imm 0, ()) } fun bP0 =>
          .jnz (Arg.var bP0.1)
            (.let_ { sig := [i64, i64], code := OpCode.add i64,
                     args := (Arg.var arena, Arg.imm 8, ()) } fun pa =>
             .store (Arg.var (t := i64) savedTop) (Arg.var pa.1) (.ret (Arg.imm 0, ())))
            (.let_ { sig := [i64, i64], code := OpCode.add i64,
                     args := (Arg.var rP, Arg.imm 8, ()) } fun pr1 =>
             .load i64 (Arg.var pr1.1) fun ldR =>
             .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                     args := (Arg.var ldR, Arg.imm 0, ()) } fun bR0 =>
             .jnz (Arg.var bR0.1)
               (.call (as := [i64, i64, i64]) (bs := [i64]) "fmpz_poly_set"
                  (Arg.var arena, Arg.var uP, Arg.var vP, ()) fun rS0 =>
                .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                        args := (Arg.var rS0.1, Arg.imm 0, ()) } fun bS0 =>
                .jnz (Arg.var bS0.1)
                  (.let_ { sig := [i64, i64], code := OpCode.add i64,
                           args := (Arg.var arena, Arg.imm 8, ()) } fun pa =>
                   .store (Arg.var (t := i64) savedTop) (Arg.var pa.1) (.ret (Arg.imm 0, ())))
                  (.jump jExit.1 ()))
               (.call (as := [i64, i64, i64]) (bs := [i64]) "fmpz_poly_primitive_part"
                  (Arg.var ctx, Arg.var rP, Arg.var rP, ()) fun rPr =>
                .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                        args := (Arg.var rPr.1, Arg.imm 0, ()) } fun bPr =>
                .jnz (Arg.var bPr.1)
                  (.let_ { sig := [i64, i64], code := OpCode.add i64,
                           args := (Arg.var arena, Arg.imm 8, ()) } fun pa =>
                   .store (Arg.var (t := i64) savedTop) (Arg.var pa.1) (.ret (Arg.imm 0, ())))
                  (.group (sig := [[]]) (fun _ => .cons (fun _ =>
                     .let_ { sig := [i64, i64], code := OpCode.add i64,
                             args := (Arg.var arena, Arg.imm 8, ()) } fun pa =>
                     .store (Arg.var (t := i64) savedTop) (Arg.var pa.1)
                       (.ret (Arg.imm 0, ()))) .nil) fun jSetF =>
                   .call (as := [i64, i64, i64]) (bs := [i64]) "fmpz_poly_set"
                     (Arg.var arena, Arg.var uP, Arg.var vP, ()) fun rS1 =>
                   .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                           args := (Arg.var rS1.1, Arg.imm 0, ()) } fun bS1 =>
                   .jnz (Arg.var bS1.1) (.jump jSetF.1 ())
                     (.call (as := [i64, i64, i64]) (bs := [i64]) "fmpz_poly_set"
                        (Arg.var arena, Arg.var vP, Arg.var rP, ()) fun rS2 =>
                      .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                              args := (Arg.var rS2.1, Arg.imm 0, ()) } fun bS2 =>
                      .jnz (Arg.var bS2.1) (.jump jSetF.1 ())
                        (.let_ { sig := [i64, i64], code := OpCode.add i64,
                                 args := (Arg.var arena, Arg.imm 8, ()) } fun pa2 =>
                         .store (Arg.var (t := i64) loopTop) (Arg.var pa2.1)
                           (.jump jLoop.1 ()))))))))
      (.jump jExit.1 ())) .nil) fun jLoop => .jump jLoop.1 ()

public section

theorem gcd_zero_branch_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hIsNeg : Γ.Has "bi_is_neg" biIsNegSpec)
    (hNeg : Γ.Has "fmpz_poly_neg" fmpzPolyNegCapSpec)
    (hSet : Γ.Has "fmpz_poly_set" fmpzPolySetCapSpec)
    {ctx pool arena res a b : BitVec 64} {st : PoolState} {ar : ArenaState} {B : FmpzPoly}
    {alloc allocA allocB : Nat} {dRes dA dB : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hwf : st.Wf) (harWf : ar.Wf) (hBne : B ≠ [])
    (hm : (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆ FlintArenaAt arena ar ⋆
      FmpzPolyBinCapPre st res a b [] B alloc allocA allocB dRes dA dB ⋆ R) m)
    (hOk : ∀ rc st' ar' al' d' m' G, (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
      ar'.Wf → ar.Extends ar' → ar.Conserves ar' dRes d' →
      (B.length ≤ alloc → ar' = ar ∧ d' = dRes ∧ al' = alloc) →
      rc = 1#64 → zPolyIsGcd G [] B →
      (FlintPolyCtxAt ctx st' ar' ⋆
       FmpzPolyBinCapPost st' res a b [] B G al' allocA allocB d' dA dB ⋆ R) m' → Q (1#64, ()) m')
    (hFail : ∀ rc st' ar' al' d' m', (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
      ar'.Wf → ar.Extends ar' → ar.Conserves ar' dRes d' →
      (B.length ≤ alloc → ar' = ar ∧ d' = dRes ∧ al' = alloc) →
      rc = 0#64 →
      (FlintPolyCtxAt ctx st' ar' ⋆
       FmpzPolyBinCapFail st' res a b [] B al' allocA allocB d' dA dB ⋆ R) m' → Q (0#64, ()) m') :
    wp Γ Q X (gcdZeroBranchExpr ctx pool arena res b) m := by
  have ⟨_, hRdB⟩ := fmpzPolyBinCapPre_reads
    (by framecalc using hm :
      (FmpzPolyBinCapPre st res a b [] B alloc allocA allocB dRes dA dB ⋆ _) m)
  rcases hRdB with ⟨cB, hsB, _, hnormB, hlenB, hBle, hltB, hdenB, hldCB, hldLB, _, hallB⟩
  have hBpos : 1 ≤ B.length := by cases B with | nil => exact absurd rfl hBne | cons _ _ => simp
  have hBNat : (BitVec.ofNat 64 B.length).toNat = B.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hlastB : (BitVec.ofNat 64 B.length - 1#64).toNat = B.length - 1 := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hBNat]; change 1 ≤ B.length; omega),
      hBNat]; rfl
  have hldLeadB : loadVal m i64 (cB + (BitVec.ofNat 64 B.length - 1#64) * 8#64) =
      some (hsB[B.length - 1]'(by omega)) := by
    rw [Ext.bv64_ptr_add_mul8, hlastB]; exact hallB (B.length - 1) (by omega)
  have hdLeadB : BigInt.Denotes st (hsB[B.length - 1]'(by omega)) (zPolyLead B) := by
    rw [zPolyLead_eq_getD hnormB hBne, list_getD_lt (by omega)]
    exact BigIntListDenotes.getElem hdenB (B.length - 1) (by omega) (by omega)
  have hleadNz : zPolyLead B ≠ 0 := by
    rw [zPolyLead_eq_getD hnormB hBne]; exact zPolyIsNormal_last_ne_zero hnormB hBne
  have habNe : a ≠ b := fun h => by
    subst h
    exact hBne (fmpzPolyBinCapPre_eq_of_alias (by framecalc using hm :
      (FmpzPolyBinCapPre st res a a [] B alloc allocA allocB dRes dA dB ⋆ _) m)).symm
  unfold gcdZeroBranchExpr
  wp_unfold; refine ⟨cB, hldCB, BitVec.ofNat 64 B.length, hldLB,
    hsB[B.length - 1]'(by omega), hldLeadB, ?_⟩
  refine wp_call_spec hIsNeg ?_; dsimp only [vals, Arg.val]
  refine ⟨st, zPolyLead B, _, hwf, hdLeadB, by framecalc using hm, ?_⟩
  fbranch hnegB hposB
  · have hltB' : zPolyLead B < 0 := by
      by_cases h : zPolyLead B < 0; exact h; simp [h] at hnegB
    have hGneg := (zPolyIsGcd_zero_left_cases hnormB).2 hltB'
    by_cases hra : res = a
    · subst hra; have hrb : res ≠ b := habNe
      have hUpre : (FlintPolyCtxPtrs ctx pool arena st ar ⋆
          FmpzPolyUnaryCapPre st res b B alloc allocB dRes dB ⋆ R) m := by
        unfold FmpzPolyBinCapPre at hm; unfold FlintPolyCtxPtrs FmpzPolyUnaryCapPre
        simp only [hrb, ↓reduceIte] at hm ⊢
        have h1 := withDom_mono_pred (P' := FmpzPolySlotCap res alloc)
          (fun _ h => fmpzPolyAtCap_to_slotCap h)
          (by framecalc using hm : (WithDom (FmpzPolyAtCap st res [] alloc) dRes ⋆ _) m)
        framecalc using h1
      refine wp_call_spec hNeg ?_; dsimp only [vals, Arg.val]
      refine ⟨pool, arena, st, ar, B, alloc, allocB, dRes, dB, R, hwf, harWf, hUpre, ?_⟩
      dsimp only; intro rc st1 ar1 al1 d1 m1 hrc hwf1 hExt1 har1 hExtAr hCons hNoRe
      constructor
      · intro h1 hm1; wp_unfold
        have hm1A := flintPolyCtxPtrs_to_at (m := m1) (by framecalc using hm1)
        exact hOk rc st1 ar1 al1 d1 m1 (zPolyNeg B) hrc hwf1 hExt1 har1 hExtAr hCons hNoRe h1 hGneg
          (by unfold FmpzPolyUnaryCapPost FmpzPolyUnaryCapRest at hm1A
              unfold FmpzPolyBinCapPost FmpzPolyBinCapRest
              simp only [hrb, ↓reduceIte] at hm1A ⊢; framecalc using hm1A)
      · intro h0 hm1; wp_unfold
        have hm1A := flintPolyCtxPtrs_to_at (m := m1) (by framecalc using hm1)
        exact hFail rc st1 ar1 al1 d1 m1 hrc hwf1 hExt1 har1 hExtAr hCons hNoRe h0
          (by unfold FmpzPolyUnaryCapFail FmpzPolyUnaryCapRest at hm1A
              unfold FmpzPolyBinCapFail FmpzPolyBinCapRest
              simp only [hrb, ↓reduceIte] at hm1A ⊢; framecalc using hm1A)
    · have hba : b ≠ a := Ne.symm habNe
      have hUpre : (FlintPolyCtxPtrs ctx pool arena st ar ⋆
          FmpzPolyUnaryCapPre st res b B alloc allocB dRes dB ⋆
          (WithDom (FmpzPolyAtCap st a [] allocA) dA ⋆ R)) m := by
        unfold FmpzPolyBinCapPre at hm; unfold FlintPolyCtxPtrs FmpzPolyUnaryCapPre
        by_cases hrb : res = b
        · subst hrb; simp only [hba, ↓reduceIte] at hm ⊢; framecalc using hm
        · simp only [hra, hrb, habNe, ↓reduceIte] at hm ⊢; framecalc using hm
      refine wp_call_spec hNeg ?_; dsimp only [vals, Arg.val]
      refine ⟨pool, arena, st, ar, B, alloc, allocB, dRes, dB, _, hwf, harWf, hUpre, ?_⟩
      dsimp only; intro rc st1 ar1 al1 d1 m1 hrc hwf1 hExt1 har1 hExtAr hCons hNoRe
      constructor
      · intro h1 hm1; wp_unfold
        have hm1P := flintPolyCtxPtrs_to_at (m := m1) (by framecalc using hm1)
        have hm1A := withDom_mono_pred (P' := FmpzPolyAtCap st1 a [] allocA)
          (fun _ h => FmpzPolyAtCap.mono hExt1 h)
          (by framecalc using hm1P : (WithDom (FmpzPolyAtCap st a [] allocA) dA ⋆ _) m1)
        exact hOk rc st1 ar1 al1 d1 m1 (zPolyNeg B) hrc hwf1 hExt1 har1 hExtAr hCons hNoRe h1 hGneg
          (by unfold FmpzPolyUnaryCapPost FmpzPolyUnaryCapRest at hm1A
              unfold FmpzPolyBinCapPost FmpzPolyBinCapRest
              by_cases hrb : res = b
              · subst hrb; simp only [hba, ↓reduceIte] at hm1A ⊢; framecalc using hm1A
              · simp only [hra, hrb, habNe, ↓reduceIte] at hm1A ⊢; framecalc using hm1A)
      · intro h0 hm1; wp_unfold
        have hm1P := flintPolyCtxPtrs_to_at (m := m1) (by framecalc using hm1)
        have hm1A := withDom_mono_pred (P' := FmpzPolyAtCap st1 a [] allocA)
          (fun _ h => FmpzPolyAtCap.mono hExt1 h)
          (by framecalc using hm1P : (WithDom (FmpzPolyAtCap st a [] allocA) dA ⋆ _) m1)
        exact hFail rc st1 ar1 al1 d1 m1 hrc hwf1 hExt1 har1 hExtAr hCons hNoRe h0
          (by unfold FmpzPolyUnaryCapFail FmpzPolyUnaryCapRest at hm1A
              unfold FmpzPolyBinCapFail FmpzPolyBinCapRest
              by_cases hrb : res = b
              · subst hrb; simp only [hba, ↓reduceIte] at hm1A ⊢; framecalc using hm1A
              · simp only [hra, hrb, habNe, ↓reduceIte] at hm1A ⊢; framecalc using hm1A)
  · have hgtB : 0 < zPolyLead B := by
      by_cases h : zPolyLead B < 0; simp [h] at hposB; omega
    have hGpos := (zPolyIsGcd_zero_left_cases hnormB).1 hgtB
    by_cases hra : res = a
    · subst hra; have hrb : res ≠ b := habNe
      have hUpre : (FlintArenaAt arena ar ⋆
          FmpzPolyUnaryCapPre st res b B alloc allocB dRes dB ⋆
          (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆ R)) m := by
        unfold FmpzPolyBinCapPre at hm; unfold FmpzPolyUnaryCapPre
        simp only [hrb, ↓reduceIte] at hm ⊢
        have h1 := withDom_mono_pred (P' := FmpzPolySlotCap res alloc)
          (fun _ h => fmpzPolyAtCap_to_slotCap h)
          (by framecalc using hm : (WithDom (FmpzPolyAtCap st res [] alloc) dRes ⋆ _) m)
        framecalc using h1
      refine wp_call_spec hSet ?_; dsimp only [vals, Arg.val]
      refine ⟨st, ar, B, alloc, allocB, dRes, dB, _, hwf, harWf, hUpre, ?_⟩
      dsimp only; intro rc ar1 al1 d1 m1 hrc har1 hExtAr hCons hNoRe
      constructor
      · intro h1 hm1; wp_unfold
        have hctx1 := flintPolyCtx_repack (ctxPtr := ctx) (st := st) (ar := ar1) (m := m1)
          (by framecalc using hm1)
        exact hOk rc st ar1 al1 d1 m1 B hrc hwf (PoolState.Extends.refl st) har1 hExtAr hCons
          hNoRe h1 hGpos
          (by unfold FmpzPolyUnaryCapPost FmpzPolyUnaryCapRest at hctx1
              unfold FmpzPolyBinCapPost FmpzPolyBinCapRest
              simp only [hrb, ↓reduceIte] at hctx1 ⊢; framecalc using hctx1)
      · intro h0 hm1; wp_unfold
        have hctx1 := flintPolyCtx_repack (ctxPtr := ctx) (st := st) (ar := ar1) (m := m1)
          (by framecalc using hm1)
        exact hFail rc st ar1 al1 d1 m1 hrc hwf (PoolState.Extends.refl st) har1 hExtAr hCons
          hNoRe h0
          (by unfold FmpzPolyUnaryCapFail FmpzPolyUnaryCapRest at hctx1
              unfold FmpzPolyBinCapFail FmpzPolyBinCapRest
              simp only [hrb, ↓reduceIte] at hctx1 ⊢; framecalc using hctx1)
    · have hba : b ≠ a := Ne.symm habNe
      have hUpre : (FlintArenaAt arena ar ⋆
          FmpzPolyUnaryCapPre st res b B alloc allocB dRes dB ⋆
          (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆
           WithDom (FmpzPolyAtCap st a [] allocA) dA ⋆ R)) m := by
        unfold FmpzPolyBinCapPre at hm; unfold FmpzPolyUnaryCapPre
        by_cases hrb : res = b
        · subst hrb; simp only [hba, ↓reduceIte] at hm ⊢; framecalc using hm
        · simp only [hra, hrb, habNe, ↓reduceIte] at hm ⊢; framecalc using hm
      refine wp_call_spec hSet ?_; dsimp only [vals, Arg.val]
      refine ⟨st, ar, B, alloc, allocB, dRes, dB, _, hwf, harWf, hUpre, ?_⟩
      dsimp only; intro rc ar1 al1 d1 m1 hrc har1 hExtAr hCons hNoRe
      constructor
      · intro h1 hm1; wp_unfold
        have hctx1 := flintPolyCtx_repack (ctxPtr := ctx) (st := st) (ar := ar1) (m := m1)
          (by framecalc using hm1)
        exact hOk rc st ar1 al1 d1 m1 B hrc hwf (PoolState.Extends.refl st) har1 hExtAr hCons
          hNoRe h1 hGpos
          (by unfold FmpzPolyUnaryCapPost FmpzPolyUnaryCapRest at hctx1
              unfold FmpzPolyBinCapPost FmpzPolyBinCapRest
              by_cases hrb : res = b
              · subst hrb; simp only [hba, ↓reduceIte] at hctx1 ⊢; framecalc using hctx1
              · simp only [hra, hrb, habNe, ↓reduceIte] at hctx1 ⊢; framecalc using hctx1)
      · intro h0 hm1; wp_unfold
        have hctx1 := flintPolyCtx_repack (ctxPtr := ctx) (st := st) (ar := ar1) (m := m1)
          (by framecalc using hm1)
        exact hFail rc st ar1 al1 d1 m1 hrc hwf (PoolState.Extends.refl st) har1 hExtAr hCons
          hNoRe h0
          (by unfold FmpzPolyUnaryCapFail FmpzPolyUnaryCapRest at hctx1
              unfold FmpzPolyBinCapFail FmpzPolyBinCapRest
              by_cases hrb : res = b
              · subst hrb; simp only [hba, ↓reduceIte] at hctx1 ⊢; framecalc using hctx1
              · simp only [hra, hrb, habNe, ↓reduceIte] at hctx1 ⊢; framecalc using hctx1)

theorem gcd_prim_pair_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hPrim : Γ.Has "fmpz_poly_primitive_part" fmpzPolyPrimitivePartCapSpec)
    {ctx pool arena res a b uP vP rP remP : BitVec 64} {st0 : PoolState} {ar1 arF : ArenaState}
    {A B : FmpzPoly} {alloc allocA allocB maxN : Nat}
    {dRes dA dB dU dV dR : BitVec 64 → Prop} {R : Mem 64 → Prop} {m0 : Mem 64}
    {jAfter : Cont []}
    (hwf0 : st0.Wf) (hInvF : ArenaFrameInv ar1 arF (fun k => dU k ∨ dV k ∨ dR k ∨ inRange remP 8 k))
    (hAle : A.length ≤ maxN) (hBle : B.length ≤ maxN)
    (hm0 : (FlintPolyCtxPtrs ctx pool arena st0 arF ⋆
      WithDom (FmpzPolySlotCap uP maxN) dU ⋆ WithDom (FmpzPolySlotCap vP maxN) dV ⋆
      WithDom (FmpzPolySlotCap rP maxN) dR ⋆ region remP 8 ⋆ MemDom ar1.retired ⋆
      FmpzPolyBinCapPre st0 res a b A B alloc allocA allocB dRes dA dB ⋆ R) m0)
    (hFail : ∀ (stF : PoolState) (mF : Mem 64), stF.Wf → st0.Extends stF →
      (FlintPolyCtxPtrs ctx pool arena stF ar1 ⋆ WithDom (FmpzPolySlotCap res alloc) dRes ⋆
       FmpzPolyBinCapRest stF res a b A B allocA allocB dA dB ⋆ R) mF → Q (0#64, ()) mF)
    (hOk : ∀ (stF : PoolState) (mF : Mem 64), stF.Wf → st0.Extends stF →
      (FlintPolyCtxPtrs ctx pool arena stF arF ⋆
       WithDom (FmpzPolyAtCap stF uP (zPolyPrimitivePart A) maxN) dU ⋆
       WithDom (FmpzPolyAtCap stF vP (zPolyPrimitivePart B) maxN) dV ⋆
       WithDom (FmpzPolySlotCap rP maxN) dR ⋆ region remP 8 ⋆ MemDom ar1.retired ⋆
       WithDom (FmpzPolySlotCap res alloc) dRes ⋆
       FmpzPolyBinCapRest stF res a b A B allocA allocB dA dB ⋆ R) mF → jAfter () mF) :
    wp Γ Q X (gcdPrimPairExpr ctx arena uP vP a b (BitVec.ofNat 64 ar1.top) jAfter) m0 := by
  unfold gcdPrimPairExpr
  refine wp_join0 (fun mF => ∃ stF : PoolState, stF.Wf ∧ st0.Extends stF ∧
    (FlintPolyCtxPtrs ctx pool arena stF arF ⋆
     WithDom (FmpzPolySlotCap uP maxN) dU ⋆ WithDom (FmpzPolySlotCap vP maxN) dV ⋆
     WithDom (FmpzPolySlotCap rP maxN) dR ⋆ region remP 8 ⋆ MemDom ar1.retired ⋆
     WithDom (FmpzPolySlotCap res alloc) dRes ⋆
     FmpzPolyBinCapRest stF res a b A B allocA allocB dA dB ⋆ R) mF) ?_ ?_
  · rintro _ mF ⟨stF, hwfF, hExtF, hmF⟩; dsimp only [Blocks.get_here]; wp_unfold
    obtain ⟨hstTop, hmRel⟩ := arena_release_3polys_rem (m := mF) hInvF (by framecalc using hmF)
    exact ⟨hstTop, hFail stF _ hwfF hExtF (by framecalc using hmRel)⟩
  · intro jFail hjFail
    refine wp_call_spec hPrim ?_; dsimp only [vals, Arg.val]
    refine binCapPre_primitive_part_a (m := m0) hwf0 hInvF.1 hAle
      (by framecalc using hm0) fun rc1 st1 m1 _ hwf1 hExt01 => ?_
    constructor
    · intro h1 hm1; fbranch h10 h1Nz; · exact absurd h10 (by decide)
      refine wp_call_spec hPrim ?_; dsimp only [vals, Arg.val]
      refine binCapPre_primitive_part_b (m := m1) hwf1 hInvF.1 hBle
        (by framecalc using hm1) fun rc2 st2 m2 _ hwf2 hExt12 => ?_
      have hExt02 := PoolState.Extends.trans hExt01 hExt12
      constructor
      · intro h2 hm2; fbranch h20 h2Nz; · exact absurd h20 (by decide)
        have hm2U := withDom_mono_pred (P' := FmpzPolyAtCap st2 uP (zPolyPrimitivePart A) maxN)
          (fun _ h => FmpzPolyAtCap.mono hExt12 h)
          (by framecalc using hm2 :
            (WithDom (FmpzPolyAtCap st1 uP (zPolyPrimitivePart A) maxN) dU ⋆ _) m2)
        have hm2Res := sep_mono (P' := WithDom (FmpzPolySlotCap res alloc) dRes ⋆
            FmpzPolyBinCapRest st2 res a b A B allocA allocB dA dB)
          (fun _ h => fmpzPolyBinCapPre_to_res h)
          (by framecalc using hm2U :
            (FmpzPolyBinCapPre st2 res a b A B alloc allocA allocB dRes dA dB ⋆ _) m2)
        exact hOk st2 m2 hwf2 hExt02 (by framecalc using hm2Res)
      · intro h20 hm2; fbranch h20' h2Nz; rotate_left 1; · exact absurd rfl h2Nz
        have hm2Res := sep_mono (P' := WithDom (FmpzPolySlotCap res alloc) dRes ⋆
            FmpzPolyBinCapRest st2 res a b A B allocA allocB dA dB)
          (fun _ h => fmpzPolyBinCapPre_to_res h)
          (by framecalc using hm2 :
            (FmpzPolyBinCapPre st2 res a b A B alloc allocA allocB dRes dA dB ⋆ _) m2)
        have hm2U := withDom_mono_pred (P' := FmpzPolySlotCap uP maxN)
          (fun _ h => fmpzPolyAtCap_to_slotCap h)
          (by framecalc using hm2Res :
            (WithDom (FmpzPolyAtCap st1 uP (zPolyPrimitivePart A) maxN) dU ⋆ _) m2)
        exact hjFail m2 ⟨st2, hwf2, hExt02, by framecalc using hm2U⟩
    · intro h10 hm1; fbranch h10' h1Nz; rotate_left 1; · exact absurd rfl h1Nz
      have hm1Res := sep_mono (P' := WithDom (FmpzPolySlotCap res alloc) dRes ⋆
          FmpzPolyBinCapRest st1 res a b A B allocA allocB dA dB)
        (fun _ h => fmpzPolyBinCapPre_to_res h)
        (by framecalc using hm1 :
          (FmpzPolyBinCapPre st1 res a b A B alloc allocA allocB dRes dA dB ⋆ _) m1)
      exact hjFail m1 ⟨st1, hwf1, hExt01, by framecalc using hm1Res⟩

theorem gcd_prs_loop_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hSet : Γ.Has "fmpz_poly_set" fmpzPolySetCapSpec)
    (hPrim : Γ.Has "fmpz_poly_primitive_part" fmpzPolyPrimitivePartCapSpec)
    (hSmul : Γ.Has "fmpz_poly_scalar_mul_fmpz" fmpzPolyScalarMulFmpzCapSpec)
    (hPrem : Γ.Has "fmpz_poly_pseudo_rem" fmpzPolyPseudoRemCapSpec)
    {ctx pool arena res a b uP vP rP remP cg : BitVec 64}
    {st0 : PoolState} {ar1 arF : ArenaState} {A B U0 V0 : FmpzPoly}
    {ws1Len allocA allocB maxN minN : Nat}
    {dRes1 dA dB dU dV dR : BitVec 64 → Prop} {R : Mem 64 → Prop} {m0 : Mem 64}
    (hwf0 : st0.Wf) (hInvF : ArenaFrameInv ar1 arF (fun k => dU k ∨ dV k ∨ dR k ∨ inRange remP 8 k))
    (hnormA : zPolyIsNormal A) (hnormB : zPolyIsNormal B) (hAne : A ≠ []) (hBne : B ≠ [])
    (hU0p : zPolyIsPrimitive U0) (hV0p : zPolyIsPrimitive V0)
    (hU0le : U0.length ≤ maxN) (hV0le : V0.length ≤ minN) (hminMax : minN ≤ maxN)
    (hgeMin : minN ≤ ws1Len) (hmaxLt : maxN < 2 ^ 58)
    (hEqv0 : ∀ G, zPolyIsGcd G U0 V0 → zPolyIsGcd G (zPolyPrimitivePart A) (zPolyPrimitivePart B))
    (hcgDen : BigInt.Denotes st0 cg ((Nat.gcd (zPolyContent A) (zPolyContent B) : Nat) : Int))
    (hm0 : (FlintPolyCtxPtrs ctx pool arena st0 arF ⋆
      WithDom (FmpzPolyAtCap st0 uP U0 maxN) dU ⋆ WithDom (FmpzPolyAtCap st0 vP V0 maxN) dV ⋆
      WithDom (FmpzPolySlotCap rP maxN) dR ⋆ region remP 8 ⋆ MemDom ar1.retired ⋆
      WithDom (FmpzPolySlotCap res ws1Len) dRes1 ⋆
      FmpzPolyBinCapRest st0 res a b A B allocA allocB dA dB ⋆ R) m0)
    (hOk : ∀ (stF : PoolState) (G : FmpzPoly) (mF : Mem 64), stF.Wf → st0.Extends stF →
      zPolyIsGcd G A B →
      (FlintPolyCtxAt ctx stF ar1 ⋆
       FmpzPolyBinCapPost stF res a b A B G ws1Len allocA allocB dRes1 dA dB ⋆ R) mF →
      Q (1#64, ()) mF)
    (hFail : ∀ (stF : PoolState) (mF : Mem 64), stF.Wf → st0.Extends stF →
      (FlintPolyCtxAt ctx stF ar1 ⋆
       FmpzPolyBinCapFail stF res a b A B ws1Len allocA allocB dRes1 dA dB ⋆ R) mF →
      Q (0#64, ()) mF) :
    wp Γ Q X (gcdPrsLoopExpr ctx arena res uP vP rP cg (BitVec.ofNat 64 ar1.top)
      (BitVec.ofNat 64 arF.top)) m0 := by
  let cgZ : Int := ((Nat.gcd (zPolyContent A) (zPolyContent B) : Nat) : Int)
  have hRelFail : ∀ (stF : PoolState) (mF : Mem 64), stF.Wf → st0.Extends stF →
      (FlintPolyCtxPtrs ctx pool arena stF arF ⋆
       WithDom (FmpzPolySlotCap uP maxN) dU ⋆ WithDom (FmpzPolySlotCap vP maxN) dV ⋆
       WithDom (FmpzPolySlotCap rP maxN) dR ⋆ region remP 8 ⋆ MemDom ar1.retired ⋆
       WithDom (FmpzPolySlotCap res ws1Len) dRes1 ⋆
       FmpzPolyBinCapRest stF res a b A B allocA allocB dA dB ⋆ R) mF →
      storeOk mF i64 (arena + 8#64) ∧
      Q (0#64, ()) (storeMem mF i64 (arena + 8#64) (BitVec.ofNat 64 ar1.top)) := by
    intro stF mF hwfF hExtF hmF
    obtain ⟨hstTop, hmRel⟩ := arena_release_3polys_rem (m := mF) hInvF (by framecalc using hmF)
    exact ⟨hstTop, hFail stF _ hwfF hExtF (by
      unfold FmpzPolyBinCapFail
      have hAt := flintPolyCtxPtrs_to_at hmRel; framecalc using hAt)⟩
  unfold gcdPrsLoopExpr
  refine wp_join0 (fun mB => ∃ (stB : PoolState) (UB : FmpzPoly),
    stB.Wf ∧ st0.Extends stB ∧
    zPolyIsGcd UB (zPolyPrimitivePart A) (zPolyPrimitivePart B) ∧ UB.length ≤ minN ∧
    (FlintPolyCtxPtrs ctx pool arena stB arF ⋆ WithDom (FmpzPolyAtCap stB uP UB maxN) dU ⋆
     WithDom (FmpzPolySlotCap vP maxN) dV ⋆ WithDom (FmpzPolySlotCap rP maxN) dR ⋆
     region remP 8 ⋆ MemDom ar1.retired ⋆ WithDom (FmpzPolySlotCap res ws1Len) dRes1 ⋆
     FmpzPolyBinCapRest stB res a b A B allocA allocB dA dB ⋆ R) mB) ?_ ?_
  · rintro _ mB ⟨stB, UB, hwfB, hExt0B, hGUB, hUBmin, hmB⟩; dsimp only [Blocks.get_here]
    have hneResU : res ≠ uP := fmpzPolySlotCap_atCap_ne (m := mB) (by framecalc using hmB)
    refine wp_call_spec hSmul ?_; dsimp only [vals, Arg.val]
    refine ⟨pool, arena, stB, arF, UB, cgZ, ws1Len, maxN, dRes1, dU, _,
      hwfB, hInvF.1, BigInt.Denotes.mono hExt0B hcgDen,
      by unfold FmpzPolyUnaryCapPre; simp only [hneResU, ↓reduceIte]; framecalc using hmB, ?_⟩
    dsimp only; intro ok stS arS alS dS mS _ hwfS hExtBS _ _ _ hNoReS
    obtain ⟨hare, hde, hale⟩ := hNoReS (by omega); subst arS dS alS
    have hExt0S := PoolState.Extends.trans hExt0B hExtBS
    constructor
    · intro _ hmS
      unfold FmpzPolyUnaryCapPost FmpzPolyUnaryCapRest at hmS
      simp only [hneResU, ↓reduceIte] at hmS
      have hmS' := sep_mono (P' := FmpzPolyBinCapRest stS res a b A B allocA allocB dA dB)
        (fun _ h => FmpzPolyBinCapRest.mono hExtBS h)
        (by framecalc using hmS : (FmpzPolyBinCapRest stB res a b A B allocA allocB dA dB ⋆ _) mS)
      have hmSU := withDom_mono_pred (P' := FmpzPolySlotCap uP maxN)
        (fun _ h => fmpzPolyAtCap_to_slotCap h)
        (by framecalc using hmS' : (WithDom (FmpzPolyAtCap stS uP UB maxN) dU ⋆ _) mS)
      obtain ⟨hstTop, hmRel⟩ := arena_release_3polys_rem (m := mS) hInvF (by framecalc using hmSU)
      wp_unfold; exact ⟨hstTop, hOk stS (zPolyScale cgZ UB) _ hwfS hExt0S
        (zPolyIsGcd_scale (by rwa [← hnormA]) (by rwa [← hnormB]) hGUB)
        (by unfold FmpzPolyBinCapPost
            have hAt := flintPolyCtxPtrs_to_at hmRel; framecalc using hAt)⟩
    · intro _ hmS
      unfold FmpzPolyUnaryCapFail FmpzPolyUnaryCapRest at hmS
      simp only [hneResU, ↓reduceIte] at hmS
      have hmS' := sep_mono (P' := FmpzPolyBinCapRest stS res a b A B allocA allocB dA dB)
        (fun _ h => FmpzPolyBinCapRest.mono hExtBS h)
        (by framecalc using hmS : (FmpzPolyBinCapRest stB res a b A B allocA allocB dA dB ⋆ _) mS)
      have hmSU := withDom_mono_pred (P' := FmpzPolySlotCap uP maxN)
        (fun _ h => fmpzPolyAtCap_to_slotCap h)
        (by framecalc using hmS' : (WithDom (FmpzPolyAtCap stS uP UB maxN) dU ⋆ _) mS)
      wp_unfold; exact hRelFail stS mS hwfS hExt0S (by framecalc using hmSU)
  · intro jExit hjExit
    refine wp_loop_group (fun k _ mL =>
      ∃ (stL : PoolState) (UL VL : FmpzPoly),
        VL.length = k ∧ stL.Wf ∧ st0.Extends stL ∧
        zPolyIsPrimitive UL ∧ (VL = [] ∨ zPolyIsPrimitive VL) ∧
        UL.length ≤ maxN ∧ VL.length ≤ minN ∧
        (VL ≠ [] → ∀ G, zPolyIsGcd G UL VL →
          zPolyIsGcd G (zPolyPrimitivePart A) (zPolyPrimitivePart B)) ∧
        (VL = [] → zPolyIsGcd UL (zPolyPrimitivePart A) (zPolyPrimitivePart B) ∧
          UL.length ≤ minN) ∧
        (FlintPolyCtxPtrs ctx pool arena stL arF ⋆
         WithDom (FmpzPolyAtCap stL uP UL maxN) dU ⋆ WithDom (FmpzPolyAtCap stL vP VL maxN) dV ⋆
         WithDom (FmpzPolySlotCap rP maxN) dR ⋆ region remP 8 ⋆ MemDom ar1.retired ⋆
         WithDom (FmpzPolySlotCap res ws1Len) dRes1 ⋆
         FmpzPolyBinCapRest stL res a b A B allocA allocB dA dB ⋆ R) mL) ?_ ?_
    · rintro _ k ⟨⟩ mL hBack ⟨stL, UL, VL, hkV, hwfL, hExt0L, hULp, hVLp, hULle, hVLle,
        hEqvL, hDoneL, hmL⟩
      dsimp only [Blocks.get_here]
      obtain ⟨_, _, _, _, _, _, _, _, _, hldLVL, _, _⟩ := fmpzPolyAtCap_reads (withDom_elim
        (by framecalc using hmL : (WithDom (FmpzPolyAtCap stL vP VL maxN) dV ⋆ _) mL))
      have hVLNat : (BitVec.ofNat 64 VL.length).toNat = VL.length := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      wp_unfold; refine ⟨BitVec.ofNat 64 VL.length, hldLVL, ?_⟩
      fbranch hVpos hV0
      · have hVLne : VL ≠ [] := fun h => by
          rw [h, List.length_nil, show (BitVec.ofNat 64 0).toNat = 0 from rfl,
            show (0 : BitVec 64).toNat = 0 from rfl] at hVpos; omega
        have hVLprim : zPolyIsPrimitive VL := hVLp.resolve_left hVLne
        refine ⟨BitVec.ofNat 64 VL.length, hldLVL, ?_⟩
        fbranch hV1 hVge2
        · have hVL1 : VL.length = 1 := by
            have := congrArg BitVec.toNat hV1; rwa [hVLNat] at this
          have hG1 : zPolyIsGcd [1] (zPolyPrimitivePart A) (zPolyPrimitivePart B) :=
            hEqvL hVLne [1] (zPolyIsGcd_of_unit_right hULp hVLprim hVL1)
          obtain ⟨cU, nU, wsU, _, hwsULen, hltU, hdU, hflatU⟩ := fmpzPolySlotCap_withDom_unpack
            (withDom_mono_pred (P' := FmpzPolySlotCap uP maxN)
              (fun _ h => fmpzPolyAtCap_to_slotCap h)
              (by framecalc using hmL : (WithDom (FmpzPolyAtCap stL uP UL maxN) dU ⋆ _) mL))
          have hldCU : loadVal mL i64 uP = some cU := loadVal_cell64 (by framecalc using hflatU)
          have hminPos : 1 ≤ minN := by omega
          obtain ⟨hsU1, hmU1⟩ := array64_store_idx (i := 0#64) (v := 3#64)
            (by rw [show (0#64 : BitVec 64).toNat = 0 from rfl]; omega)
            (by framecalc using hflatU : (array64 cU wsU ⋆ _) mL)
          obtain ⟨hsU2, hmU2⟩ := store_cell64 1#64 (by framecalc using hmU1 :
            (cell64 (uP + 8#64) (BitVec.ofNat 64 nU) ⋆ _) (storeMem mL i64 (cU + 0#64 * 8#64) 3#64))
          have hset1 : wsU.set 0 3#64 = [3#64] ++ wsU.drop 1 := by
            cases wsU with | nil => simp at hwsULen; omega | cons _ tl => simp
          have hpackU := fmpzPolyAtCap_withDom_pack (st := stL) (p := uP) (cPtr := cU) (P := [1])
            (hs := [3#64]) (tail := wsU.drop 1) (alloc := maxN) (D := dU)
            (m := storeMem (storeMem mL i64 (cU + 0#64 * 8#64) 3#64) i64 (uP + 8#64) 1#64)
            rfl rfl (by simp [hwsULen]; omega) hltU ⟨BigInt.Denotes.one stL, trivial⟩ hdU
            (by rw [← hset1]; framecalc using hmU2)
          have hpackUV := withDom_mono_pred (P' := FmpzPolySlotCap vP maxN)
            (fun _ h => fmpzPolyAtCap_to_slotCap h)
            (by framecalc using hpackU : (WithDom (FmpzPolyAtCap stL vP VL maxN) dV ⋆ _)
              (storeMem (storeMem mL i64 (cU + 0#64 * 8#64) 3#64) i64 (uP + 8#64) 1#64))
          refine ⟨cU, hldCU, hsU1, hsU2, ?_⟩
          exact hjExit _ ⟨stL, [1], hwfL, hExt0L, hG1, by simp; omega, by framecalc using hpackUV⟩
        · have hneRU : rP ≠ uP := fmpzPolySlotCap_atCap_ne (m := mL) (by framecalc using hmL)
          have hneRV : rP ≠ vP := fmpzPolySlotCap_atCap_ne (m := mL) (by framecalc using hmL)
          have hneUV : uP ≠ vP := fmpzPolyAtCap_atCap_ne (m := mL) (by framecalc using hmL)
          refine wp_call_spec hPrem ?_; dsimp only [vals, Arg.val]
          refine ⟨pool, arena, stL, arF, UL, VL, maxN, maxN, maxN, dR, dU, dV, _, hwfL, hInvF.1,
            by unfold FmpzPolyBinCapPre; simp only [hneRU, hneRV, hneUV, ↓reduceIte]
               framecalc using hmL, ?_⟩
          dsimp only; intro rcR stR arR alR dRR mR _ hwfR hExtLR _ _ _ hNoReR
          obtain ⟨hare, hde, hale⟩ := hNoReR (by omega); subst arR dRR alR
          have hExt0R := PoolState.Extends.trans hExt0L hExtLR
          have hRestRUV : FmpzPolyBinCapRest stR rP uP vP UL VL maxN maxN dU dV =
              (WithDom (FmpzPolyAtCap stR uP UL maxN) dU ⋆
               WithDom (FmpzPolyAtCap stR vP VL maxN) dV) := by
            funext m'; unfold FmpzPolyBinCapRest; simp only [hneRU, hneRV, hneUV, ↓reduceIte]
          constructor; rotate_left 1
          · intro _ hmF; fbranch hR0 hRNz; rotate_left 1; · exact absurd rfl hRNz
            unfold FmpzPolyBinCapFail at hmF; rw [hRestRUV] at hmF
            have hmF' := sep_mono (P' := FmpzPolyBinCapRest stR res a b A B allocA allocB dA dB)
              (fun _ h => FmpzPolyBinCapRest.mono hExtLR h)
              (by framecalc using hmF :
                (FmpzPolyBinCapRest stL res a b A B allocA allocB dA dB ⋆ _) mR)
            have hmFU := withDom_mono_pred (P' := FmpzPolySlotCap uP maxN)
              (fun _ h => fmpzPolyAtCap_to_slotCap h)
              (by framecalc using hmF' : (WithDom (FmpzPolyAtCap stR uP UL maxN) dU ⋆ _) mR)
            have hmFV := withDom_mono_pred (P' := FmpzPolySlotCap vP maxN)
              (fun _ h => fmpzPolyAtCap_to_slotCap h)
              (by framecalc using hmFU : (WithDom (FmpzPolyAtCap stR vP VL maxN) dV ⋆ _) mR)
            wp_unfold; exact hRelFail stR mR hwfR hExt0R (by framecalc using hmFV)
          · intro _ RL hPremSpec hmR; fbranch hR0 hRNz; · exact absurd hR0 (by decide)
            unfold FmpzPolyBinCapPost at hmR; rw [hRestRUV] at hmR
            have hmR' := sep_mono (P' := FmpzPolyBinCapRest stR res a b A B allocA allocB dA dB)
              (fun _ h => FmpzPolyBinCapRest.mono hExtLR h)
              (by framecalc using hmR :
                (FmpzPolyBinCapRest stL res a b A B allocA allocB dA dB ⋆ _) mR)
            obtain ⟨_, _, _, _, _, _, _, _, _, hldLRL, _, _⟩ := fmpzPolyAtCap_reads (withDom_elim
              (by framecalc using hmR' : (WithDom (FmpzPolyAtCap stR rP RL maxN) dR ⋆ _) mR))
            have hRLle : RL.length ≤ maxN := by
              rcases hPremSpec.2.2.1 with h0 | hlt
              · simp [h0]
              · rw [← hVLprim.1] at hlt; omega
            wp_unfold; refine ⟨BitVec.ofNat 64 RL.length, hldLRL, ?_⟩
            fbranch hRL0 hRLnz
            · have hRLeq : RL = [] := List.eq_nil_of_length_eq_zero (by
                have := congrArg BitVec.toNat hRL0
                rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this)
              rw [hRLeq] at hPremSpec
              have hGV : zPolyIsGcd VL (zPolyPrimitivePart A) (zPolyPrimitivePart B) :=
                hEqvL hVLne VL ((zPolyIsGcd_of_pseudoRem hULp hVLprim hPremSpec).1 rfl)
              have hctxR := flintPolyCtxPtrs_unpack (m := mR) (by framecalc using hmR')
              have hmUS := withDom_mono_pred (P' := FmpzPolySlotCap uP maxN)
                (fun _ h => fmpzPolyAtCap_to_slotCap h)
                (by framecalc using hctxR : (WithDom (FmpzPolyAtCap stR uP UL maxN) dU ⋆ _) mR)
              refine wp_call_spec hSet ?_; dsimp only [vals, Arg.val]
              refine ⟨stR, arF, VL, maxN, maxN, dU, dV, _, hwfR, hInvF.1,
                by unfold FmpzPolyUnaryCapPre; simp only [hneUV, ↓reduceIte]; framecalc using hmUS,
                ?_⟩
              dsimp only; intro rcS arS alS dS mS _ _ _ _ hNoReS
              obtain ⟨hare, hde, hale⟩ := hNoReS (by omega); subst arS dS alS
              constructor; rotate_left 1
              · intro _ hmF; fbranch hS0 hSNz; rotate_left 1; · exact absurd rfl hSNz
                unfold FmpzPolyUnaryCapFail FmpzPolyUnaryCapRest at hmF
                simp only [hneUV, ↓reduceIte] at hmF
                have hctxF := flintPolyCtxPtrs_pack (ctxPtr := ctx) (poolPtr := pool)
                  (arenaPtr := arena) (st := stR) (ar := arF) (m := mS) (by framecalc using hmF)
                have hmFV := withDom_mono_pred (P' := FmpzPolySlotCap vP maxN)
                  (fun _ h => fmpzPolyAtCap_to_slotCap h)
                  (by framecalc using hctxF : (WithDom (FmpzPolyAtCap stR vP VL maxN) dV ⋆ _) mS)
                have hmFR := withDom_mono_pred (P' := FmpzPolySlotCap rP maxN)
                  (fun _ h => fmpzPolyAtCap_to_slotCap h)
                  (by framecalc using hmFV : (WithDom (FmpzPolyAtCap stR rP RL maxN) dR ⋆ _) mS)
                wp_unfold; exact hRelFail stR mS hwfR hExt0R (by framecalc using hmFR)
              · intro _ hmS; fbranch hS0 hSNz; · exact absurd hS0 (by decide)
                unfold FmpzPolyUnaryCapPost FmpzPolyUnaryCapRest at hmS
                simp only [hneUV, ↓reduceIte] at hmS
                have hctxS := flintPolyCtxPtrs_pack (ctxPtr := ctx) (poolPtr := pool)
                  (arenaPtr := arena) (st := stR) (ar := arF) (m := mS) (by framecalc using hmS)
                have hmSV := withDom_mono_pred (P' := FmpzPolySlotCap vP maxN)
                  (fun _ h => fmpzPolyAtCap_to_slotCap h)
                  (by framecalc using hctxS : (WithDom (FmpzPolyAtCap stR vP VL maxN) dV ⋆ _) mS)
                have hmSR := withDom_mono_pred (P' := FmpzPolySlotCap rP maxN)
                  (fun _ h => fmpzPolyAtCap_to_slotCap h)
                  (by framecalc using hmSV : (WithDom (FmpzPolyAtCap stR rP RL maxN) dR ⋆ _) mS)
                exact hjExit mS ⟨stR, VL, hwfR, hExt0R, hGV, hVLle, by framecalc using hmSR⟩
            · have hRLne : RL ≠ [] := fun h => hRLnz (by rw [h]; rfl)
              have hRLlt : RL.length < VL.length := by
                have := hPremSpec.2.2.1.resolve_left hRLne; rwa [← hVLprim.1] at this
              refine wp_call_spec hPrim ?_; dsimp only [vals, Arg.val]
              refine ⟨pool, arena, stR, arF, RL, maxN, maxN, dR, dR, _, hwfR, hInvF.1,
                by unfold FmpzPolyUnaryCapPre; simp only [↓reduceIte]; framecalc using hmR', ?_⟩
              dsimp only; intro rcP stP2 arP2 alP2 dP2 mP2 _ hwfP2 hExtRP _ _ _ hNoReP
              obtain ⟨hare, hde, hale⟩ := hNoReP (by omega); subst arP2 dP2 alP2
              have hExt0P2 := PoolState.Extends.trans hExt0R hExtRP
              constructor; rotate_left 1
              · intro _ hmF; fbranch hP0 hPNz; rotate_left 1; · exact absurd rfl hPNz
                unfold FmpzPolyUnaryCapFail FmpzPolyUnaryCapRest at hmF
                simp only [↓reduceIte, sep_emp] at hmF
                have hmF' := sep_mono
                  (P' := FmpzPolyBinCapRest stP2 res a b A B allocA allocB dA dB)
                  (fun _ h => FmpzPolyBinCapRest.mono hExtRP h)
                  (by framecalc using hmF :
                    (FmpzPolyBinCapRest stR res a b A B allocA allocB dA dB ⋆ _) mP2)
                have hmFU := withDom_mono_pred (P' := FmpzPolySlotCap uP maxN)
                  (fun _ h => fmpzPolyAtCap_to_slotCap h)
                  (by framecalc using hmF' : (WithDom (FmpzPolyAtCap stR uP UL maxN) dU ⋆ _) mP2)
                have hmFV := withDom_mono_pred (P' := FmpzPolySlotCap vP maxN)
                  (fun _ h => fmpzPolyAtCap_to_slotCap h)
                  (by framecalc using hmFU : (WithDom (FmpzPolyAtCap stR vP VL maxN) dV ⋆ _) mP2)
                wp_unfold; exact hRelFail stP2 mP2 hwfP2 hExt0P2 (by framecalc using hmFV)
              · intro _ hmP2; fbranch hP0 hPNz; · exact absurd hP0 (by decide)
                unfold FmpzPolyUnaryCapPost FmpzPolyUnaryCapRest at hmP2
                simp only [↓reduceIte, sep_emp] at hmP2
                have hmP2' := sep_mono
                  (P' := FmpzPolyBinCapRest stP2 res a b A B allocA allocB dA dB)
                  (fun _ h => FmpzPolyBinCapRest.mono hExtRP h)
                  (by framecalc using hmP2 :
                    (FmpzPolyBinCapRest stR res a b A B allocA allocB dA dB ⋆ _) mP2)
                have hmP2V := withDom_mono_pred (P' := FmpzPolyAtCap stP2 vP VL maxN)
                  (fun _ h => FmpzPolyAtCap.mono hExtRP h)
                  (by framecalc using hmP2' : (WithDom (FmpzPolyAtCap stR vP VL maxN) dV ⋆ _) mP2)
                have hmP2U := withDom_mono_pred (P' := FmpzPolySlotCap uP maxN)
                  (fun _ h => fmpzPolyAtCap_to_slotCap h)
                  (by framecalc using hmP2V : (WithDom (FmpzPolyAtCap stR uP UL maxN) dU ⋆ _) mP2)
                let Rprim := zPolyPrimitivePart RL
                have hRprim : zPolyIsPrimitive Rprim :=
                  (zPolyPrimitivePart_props (by rw [← hPremSpec.2.1]; exact hRLne)).1
                have hRprimLen : Rprim.length = RL.length := by
                  have := zPolyPrimitivePart_length (by rw [← hPremSpec.2.1]; exact hRLne)
                  rwa [← hPremSpec.2.1] at this
                refine wp_join0 (fun mF =>
                  (FlintPolyCtxPtrs ctx pool arena stP2 arF ⋆
                   WithDom (FmpzPolySlotCap uP maxN) dU ⋆ WithDom (FmpzPolySlotCap vP maxN) dV ⋆
                   WithDom (FmpzPolySlotCap rP maxN) dR ⋆ region remP 8 ⋆ MemDom ar1.retired ⋆
                   WithDom (FmpzPolySlotCap res ws1Len) dRes1 ⋆
                   FmpzPolyBinCapRest stP2 res a b A B allocA allocB dA dB ⋆ R) mF) ?_ ?_
                · rintro _ mF hmF; dsimp only [Blocks.get_here]; wp_unfold
                  exact hRelFail stP2 mF hwfP2 hExt0P2 hmF
                · intro jSetF hjSetF
                  have hctx2 := flintPolyCtxPtrs_unpack (m := mP2) (by framecalc using hmP2U)
                  refine wp_call_spec hSet ?_; dsimp only [vals, Arg.val]
                  refine ⟨stP2, arF, VL, maxN, maxN, dU, dV, _, hwfP2, hInvF.1,
                    by unfold FmpzPolyUnaryCapPre; simp only [hneUV, ↓reduceIte]
                       framecalc using hctx2, ?_⟩
                  dsimp only; intro rcS1 arS1 alS1 dS1 mS1 _ _ _ _ hNoReS1
                  obtain ⟨hare, hde, hale⟩ := hNoReS1 (by omega); subst arS1 dS1 alS1
                  constructor; rotate_left 1
                  · intro _ hmF; fbranch hS10 hS1Nz; rotate_left 1; · exact absurd rfl hS1Nz
                    unfold FmpzPolyUnaryCapFail FmpzPolyUnaryCapRest at hmF
                    simp only [hneUV, ↓reduceIte] at hmF
                    have hctxF := flintPolyCtxPtrs_pack (ctxPtr := ctx) (poolPtr := pool)
                      (arenaPtr := arena) (st := stP2) (ar := arF) (m := mS1)
                      (by framecalc using hmF)
                    have hmFV := withDom_mono_pred (P' := FmpzPolySlotCap vP maxN)
                      (fun _ h => fmpzPolyAtCap_to_slotCap h)
                      (by framecalc using hctxF :
                        (WithDom (FmpzPolyAtCap stP2 vP VL maxN) dV ⋆ _) mS1)
                    have hmFR := withDom_mono_pred (P' := FmpzPolySlotCap rP maxN)
                      (fun _ h => fmpzPolyAtCap_to_slotCap h)
                      (by framecalc using hmFV :
                        (WithDom (FmpzPolyAtCap stP2 rP Rprim maxN) dR ⋆ _) mS1)
                    exact hjSetF mS1 (by framecalc using hmFR)
                  · intro _ hmS1; fbranch hS10 hS1Nz; · exact absurd hS10 (by decide)
                    unfold FmpzPolyUnaryCapPost FmpzPolyUnaryCapRest at hmS1
                    simp only [hneUV, ↓reduceIte] at hmS1
                    have hmS1V := withDom_mono_pred (P' := FmpzPolySlotCap vP maxN)
                      (fun _ h => fmpzPolyAtCap_to_slotCap h)
                      (by framecalc using hmS1 :
                        (WithDom (FmpzPolyAtCap stP2 vP VL maxN) dV ⋆ _) mS1)
                    refine wp_call_spec hSet ?_; dsimp only [vals, Arg.val]
                    refine ⟨stP2, arF, Rprim, maxN, maxN, dV, dR, _, hwfP2, hInvF.1,
                      by unfold FmpzPolyUnaryCapPre; simp only [hneRV.symm, ↓reduceIte]
                         framecalc using hmS1V, ?_⟩
                    dsimp only; intro rcS2 arS2 alS2 dS2 mS2 _ _ _ _ hNoReS2
                    obtain ⟨hare, hde, hale⟩ := hNoReS2 (by omega); subst arS2 dS2 alS2
                    constructor; rotate_left 1
                    · intro _ hmF; fbranch hS20 hS2Nz; rotate_left 1; · exact absurd rfl hS2Nz
                      unfold FmpzPolyUnaryCapFail FmpzPolyUnaryCapRest at hmF
                      simp only [hneRV.symm, ↓reduceIte] at hmF
                      have hctxF := flintPolyCtxPtrs_pack (ctxPtr := ctx) (poolPtr := pool)
                        (arenaPtr := arena) (st := stP2) (ar := arF) (m := mS2)
                        (by framecalc using hmF)
                      have hmFU := withDom_mono_pred (P' := FmpzPolySlotCap uP maxN)
                        (fun _ h => fmpzPolyAtCap_to_slotCap h)
                        (by framecalc using hctxF :
                          (WithDom (FmpzPolyAtCap stP2 uP VL maxN) dU ⋆ _) mS2)
                      have hmFR := withDom_mono_pred (P' := FmpzPolySlotCap rP maxN)
                        (fun _ h => fmpzPolyAtCap_to_slotCap h)
                        (by framecalc using hmFU :
                          (WithDom (FmpzPolyAtCap stP2 rP Rprim maxN) dR ⋆ _) mS2)
                      exact hjSetF mS2 (by framecalc using hmFR)
                    · intro _ hmS2; fbranch hS20 hS2Nz; · exact absurd hS20 (by decide)
                      unfold FmpzPolyUnaryCapPost FmpzPolyUnaryCapRest at hmS2
                      simp only [hneRV.symm, ↓reduceIte] at hmS2
                      obtain ⟨hstLoop, hmS3⟩ := store_cell64 (BitVec.ofNat 64 arF.top)
                        (by unfold FlintArenaAt at hmS2; framecalc using hmS2 :
                          (cell64 (arena + 8#64) (BitVec.ofNat 64 arF.top) ⋆ _) mS2)
                      have hctxS3 := flintPolyCtxPtrs_pack (ctxPtr := ctx) (poolPtr := pool)
                        (arenaPtr := arena) (st := stP2) (ar := arF)
                        (m := storeMem mS2 i64 (arena + 8#64) (BitVec.ofNat 64 arF.top))
                        (by unfold FlintArenaAt; framecalc using hmS3)
                      have hmRS3 := withDom_mono_pred (P' := FmpzPolySlotCap rP maxN)
                        (fun _ h => fmpzPolyAtCap_to_slotCap h)
                        (by framecalc using hctxS3 :
                          (WithDom (FmpzPolyAtCap stP2 rP Rprim maxN) dR ⋆ _)
                            (storeMem mS2 i64 (arena + 8#64) (BitVec.ofNat 64 arF.top)))
                      wp_unfold; refine ⟨hstLoop, ?_⟩
                      exact hBack Rprim.length () _ (by omega)
                        ⟨stP2, VL, Rprim, rfl, hwfP2, hExt0P2, hVLprim, Or.inr hRprim,
                         by omega, by omega,
                         fun _ G hG => hEqvL hVLne G
                           ((zPolyIsGcd_of_pseudoRem hULp hVLprim hPremSpec).2 hRLne G hG),
                         fun h0 => absurd h0 hRprim.2.1, by framecalc using hmRS3⟩
      · have hVL0 : VL = [] := List.eq_nil_of_length_eq_zero (by
          rw [hVLNat, show (0 : BitVec 64).toNat = 0 from rfl] at hV0; omega)
        obtain ⟨hGU, hULmin⟩ := hDoneL hVL0
        have hmLV := withDom_mono_pred (P' := FmpzPolySlotCap vP maxN)
          (fun _ h => fmpzPolyAtCap_to_slotCap h)
          (by framecalc using hmL : (WithDom (FmpzPolyAtCap stL vP VL maxN) dV ⋆ _) mL)
        exact hjExit mL ⟨stL, UL, hwfL, hExt0L, hGU, hULmin, by framecalc using hmLV⟩
    · intro jL hjL; wp_unfold
      exact hjL V0.length () m0 ⟨st0, U0, V0, rfl, hwf0, PoolState.Extends.refl st0,
        hU0p, Or.inr hV0p, hU0le, hV0le, fun _ => hEqv0, fun h => absurd h hV0p.2.1, hm0⟩

end

end LeanQbe.T.Examples.Flint.Proofs
