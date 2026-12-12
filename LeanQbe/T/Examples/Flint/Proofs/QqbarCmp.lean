/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Src.Qqbar
public import LeanQbe.T.Examples.Flint.Spec.QqbarFull
public import LeanQbe.T.Examples.Flint.Proofs.QqbarAuxMath
public import LeanQbe.T.Examples.Flint.Proofs.QqbarHeap
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.WPLemmas
import Kraken.Separation
import Init.Omega
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# FrameCalc WP Proofs for FLINT `qqbar` Layer 7 Exact Comparison (`72`–`75`)

`Γ`-parametric FrameCalc WP soundness (`set_option framecalc.check true`, `<= std3`, `0` `sorry`)
for functions `72`–`75` of `Flint/Src/Qqbar.lean`:
* `qqbar_part_equal_exact`: exact algebraic equality of real (`is_im = 0`) or imaginary
  (`is_im ≠ 0`) parts via `x ± conj(x)` in a mark/release arena frame.
* `qqbar_cmp_part`: sound strict real/imaginary part comparison (`-1, 0, +1`) with
  precision-doubling refinement loop and exact equality short-circuit.
* `qqbar_cmp_re`, `qqbar_cmp_im`: direct wrappers delegating to `qqbar_cmp_part`.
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
open LeanQbe.T.Examples.Flint.Src.Qqbar
open LeanQbe.T.Examples.Flint.Spec
open scoped LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.C0Grind

public section

/-! ## 0. Private Helpers for `QqbarCmpPairDom`, Arena Temporaries, & Part Extraction -/

private theorem q_cmpPair_unpack_x {st : PoolState} {xPtr yPtr : BitVec 64} {Px Py : FmpzPoly}
    {zx zy : CComplex} {dX dY : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (QqbarCmpPairDom st xPtr yPtr Px Py zx zy dX dY ⋆ R) m) :
    (xPtr = yPtr → Px = Py ∧ zx = zy) ∧
    (WithDom (QqbarIsoAt st xPtr Px zx) dX ⋆
      QqbarUnaryDomRest st xPtr yPtr Py zy dY ⋆ R) m := by
  unfold QqbarCmpPairDom at hm; unfold QqbarUnaryDomRest
  by_cases hxy : xPtr = yPtr
  · simp only [hxy, ↓reduceIte] at hm ⊢
    obtain ⟨m1, m2, hu, hd, ⟨hP, hz, hX⟩, hR⟩ := sep_iff.mp hm
    refine ⟨fun _ => ⟨hP, hz⟩, ?_⟩
    have h0 : (WithDom (QqbarIsoAt st yPtr Px zx) dX ⋆ R) m :=
      sep_iff.mpr ⟨m1, m2, hu, hd, hX, hR⟩
    framecalc using h0
  · simp only [hxy, ↓reduceIte] at hm
    refine ⟨fun h => absurd h hxy, ?_⟩
    simp only [hxy, ↓reduceIte]; framecalc using hm

private theorem q_cmpPair_pack_x {st : PoolState} {xPtr yPtr : BitVec 64} {Px Py : FmpzPoly}
    {zx zy : CComplex} {dX dY : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (heq : xPtr = yPtr → Px = Py ∧ zx = zy)
    (hm : (WithDom (QqbarIsoAt st xPtr Px zx) dX ⋆
      QqbarUnaryDomRest st xPtr yPtr Py zy dY ⋆ R) m) :
    (QqbarCmpPairDom st xPtr yPtr Px Py zx zy dX dY ⋆ R) m := by
  unfold QqbarCmpPairDom; unfold QqbarUnaryDomRest at hm
  by_cases hxy : xPtr = yPtr
  · simp only [hxy, ↓reduceIte] at hm ⊢
    obtain ⟨hP, hz⟩ := heq hxy
    have h0 : (WithDom (QqbarIsoAt st yPtr Px zx) dX ⋆ R) m := by framecalc using hm
    obtain ⟨m1, m2, hu, hd, hX, hR⟩ := sep_iff.mp h0
    exact sep_iff.mpr ⟨m1, m2, hu, hd, ⟨hP, hz, hX⟩, hR⟩
  · simp only [hxy, ↓reduceIte] at hm ⊢; framecalc using hm

private theorem q_cmpPair_unpack_y {st : PoolState} {xPtr yPtr : BitVec 64} {Px Py : FmpzPoly}
    {zx zy : CComplex} {dX dY : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (QqbarCmpPairDom st xPtr yPtr Px Py zx zy dX dY ⋆ R) m) :
    (xPtr = yPtr → Px = Py ∧ zx = zy) ∧
    (WithDom (QqbarIsoAt st yPtr Py zy) (if xPtr = yPtr then dX else dY) ⋆
      QqbarUnaryDomRest st yPtr xPtr Px zx dX ⋆ R) m := by
  unfold QqbarCmpPairDom at hm; unfold QqbarUnaryDomRest
  by_cases hxy : xPtr = yPtr
  · subst hxy; simp only [↓reduceIte] at hm ⊢
    obtain ⟨m1, m2, hu, hd, ⟨hP, hz, hX⟩, hR⟩ := sep_iff.mp hm
    refine ⟨fun _ => ⟨hP, hz⟩, ?_⟩
    rw [hP, hz] at hX
    have h0 : (WithDom (QqbarIsoAt st xPtr Py zy) dX ⋆ R) m :=
      sep_iff.mpr ⟨m1, m2, hu, hd, hX, hR⟩
    framecalc using h0
  · have hyx : yPtr ≠ xPtr := Ne.symm hxy
    simp only [hxy, ↓reduceIte] at hm
    refine ⟨fun h => absurd h hxy, ?_⟩
    simp only [hxy, hyx, ↓reduceIte]; framecalc using hm

private theorem q_cmpPair_pack_y {st : PoolState} {xPtr yPtr : BitVec 64} {Px Py : FmpzPoly}
    {zx zy : CComplex} {dX dY : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (heq : xPtr = yPtr → Px = Py ∧ zx = zy)
    (hm : (WithDom (QqbarIsoAt st yPtr Py zy) (if xPtr = yPtr then dX else dY) ⋆
      QqbarUnaryDomRest st yPtr xPtr Px zx dX ⋆ R) m) :
    (QqbarCmpPairDom st xPtr yPtr Px Py zx zy dX dY ⋆ R) m := by
  unfold QqbarCmpPairDom; unfold QqbarUnaryDomRest at hm
  by_cases hxy : xPtr = yPtr
  · subst hxy; simp only [↓reduceIte] at hm ⊢
    obtain ⟨hP, hz⟩ := heq rfl
    have h0 : (WithDom (QqbarIsoAt st xPtr Py zy) dX ⋆ R) m := by framecalc using hm
    obtain ⟨m1, m2, hu, hd, hX, hR⟩ := sep_iff.mp h0
    rw [← hP, ← hz] at hX
    exact sep_iff.mpr ⟨m1, m2, hu, hd, ⟨hP, hz, hX⟩, hR⟩
  · have hyx : yPtr ≠ xPtr := Ne.symm hxy
    simp only [hxy, hyx, ↓reduceIte] at hm ⊢; framecalc using hm

private theorem q_cmpPair_repack_x {st st' : PoolState} {xPtr yPtr : BitVec 64}
    {Px Py : FmpzPoly} {zx zy : CComplex} {dX dY : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hExt : st.Extends st') (heq : xPtr = yPtr → Px = Py ∧ zx = zy)
    (hm : (WithDom (QqbarIsoAt st' xPtr Px zx) dX ⋆
      QqbarUnaryDomRest st xPtr yPtr Py zy dY ⋆ R) m) :
    (QqbarCmpPairDom st' xPtr yPtr Px Py zx zy dX dY ⋆ R) m := by
  have hr := sep_mono (P' := QqbarUnaryDomRest st' xPtr yPtr Py zy dY)
    (fun _ h => QqbarUnaryDomRest.mono hExt h)
    (by framecalc using hm : (QqbarUnaryDomRest st xPtr yPtr Py zy dY ⋆ _) m)
  exact q_cmpPair_pack_x heq (by framecalc using hr :
    (WithDom (QqbarIsoAt st' xPtr Px zx) dX ⋆
      QqbarUnaryDomRest st' xPtr yPtr Py zy dY ⋆ R) m)

private theorem q_cmpPair_repack_y {st st' : PoolState} {xPtr yPtr : BitVec 64}
    {Px Py : FmpzPoly} {zx zy : CComplex} {dX dY : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hExt : st.Extends st') (heq : xPtr = yPtr → Px = Py ∧ zx = zy)
    (hm : (WithDom (QqbarIsoAt st' yPtr Py zy) (if xPtr = yPtr then dX else dY) ⋆
      QqbarUnaryDomRest st yPtr xPtr Px zx dX ⋆ R) m) :
    (QqbarCmpPairDom st' xPtr yPtr Px Py zx zy dX dY ⋆ R) m := by
  have hr := sep_mono (P' := QqbarUnaryDomRest st' yPtr xPtr Px zx dX)
    (fun _ h => QqbarUnaryDomRest.mono hExt h)
    (by framecalc using hm : (QqbarUnaryDomRest st yPtr xPtr Px zx dX ⋆ _) m)
  exact q_cmpPair_pack_y heq (by framecalc using hr :
    (WithDom (QqbarIsoAt st' yPtr Py zy) (if xPtr = yPtr then dX else dY) ⋆
      QqbarUnaryDomRest st' yPtr xPtr Px zx dX ⋆ R) m)

private theorem q_part_ptr_eq_iff {x y off : BitVec 64} :
    (x + off = y + off) ↔ x = y := by
  constructor
  · intro h
    have h1 := congrArg (fun a => a - off) h
    simpa [BitVec.add_sub_cancel] using h1
  · intro h; rw [h]

private theorem q_acbAt_dom_transfer {st st' : PoolState} {p : BitVec 64} {v : AcbVal}
    {dE : BitVec 64 → Prop} {R1 R2 : Mem 64 → Prop} {m1 m2 : Mem 64}
    (h1 : (WithDom (AcbAt st p v) dE ⋆ R1) m1)
    (h2 : (AcbAt st' p v ⋆ R2) m2) :
    (WithDom (AcbAt st' p v) dE ⋆ R2) m2 := by
  obtain ⟨mA, _, _, _, ⟨hA, hdA⟩, _⟩ := sep_iff.mp h1
  have hdom : ∀ k, dE k ↔ inRange p 80 k := fun k =>
    (hdA k).symm.trans (region_to_memDom (by decide) (q_acbSlot_to_region80 (q_acbAt_to_slot hA)) k)
  obtain ⟨mA', mB', hu', hd', hA', hB'⟩ := sep_iff.mp h2
  have hdom' : MemDom dE mA' := fun k =>
    (region_to_memDom (by decide) (q_acbSlot_to_region80 (q_acbAt_to_slot hA')) k).trans
      (hdom k).symm
  exact sep_iff.mpr ⟨mA', mB', hu', hd', ⟨hA', hdom'⟩, hB'⟩

private theorem q_cmpPair_part_arbCmpPair_eq {st : PoolState} {xPtr : BitVec 64}
    {Px Py : FmpzPoly} {zx zy : CComplex} {dX dY : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {m : Mem 64} (isIm : BitVec 64)
    (hm : (QqbarCmpPairDom st xPtr xPtr Px Py zx zy dX dY ⋆ R) m) :
    let off : BitVec 64 := if isIm = 0#64 then 24#64 else 64#64
    let px : CReal := if isIm = 0#64 then zx.1 else zx.2
    let py : CReal := if isIm = 0#64 then zy.1 else zy.2
    ∃ (vx vy : ArbVal) (Rest : Mem 64 → Prop),
      vx.contains px ∧ vy.contains py ∧
      (ArbCmpPair st (xPtr + off) (xPtr + off) vx vy ⋆ Rest ⋆ R) m ∧
      (∀ (st' : PoolState) (R' : Mem 64 → Prop) (m' : Mem 64), st.Extends st' →
        (ArbCmpPair st' (xPtr + off) (xPtr + off) vx vy ⋆ Rest ⋆ R') m' →
        (QqbarCmpPairDom st' xPtr xPtr Px Py zx zy dX dY ⋆ R') m') := by
  dsimp only
  unfold QqbarCmpPairDom at hm; simp only [↓reduceIte] at hm
  obtain ⟨ma, mb, hua, hda, ⟨hP, hz, hX⟩, hR⟩ := sep_iff.mp hm
  have hmX : (WithDom (QqbarIsoAt st xPtr Px zx) dX ⋆ R) m :=
    sep_iff.mpr ⟨ma, mb, hua, hda, hX, hR⟩
  obtain ⟨enc, alloc, dP, dE, hne, hroot, hcon, huniq, hdEq, hu⟩ :=
    qqbarIsoAt_withDom_unpack hmX
  have hEorig : (WithDom (AcbAt st (xPtr + 24#64) enc) dE ⋆
      (WithDom (FmpzPolyAtCap st xPtr Px alloc) dP ⋆ R)) m := by framecalc using hu
  have hEa := q_acbAt_unpack (withDom_elim hEorig)
  rw [show (xPtr + 24#64) + 40#64 = xPtr + 64#64 by bv_omega] at hEa
  by_cases him : isIm = 0#64
  · subst him; simp only [↓reduceIte]
    refine ⟨enc.1, enc.1, ArbAt st (xPtr + 64#64) enc.2 ⋆
      WithDom (FmpzPolyAtCap st xPtr Px alloc) dP,
      hcon.1, hz ▸ hcon.1, ?_, fun st' R' m' hExt hm' => ?_⟩
    · unfold ArbCmpPair; simp only [↓reduceIte]
      have hEa' : (ArbAt st (xPtr + 24#64) enc.1 ⋆
          ((ArbAt st (xPtr + 64#64) enc.2 ⋆
            WithDom (FmpzPolyAtCap st xPtr Px alloc) dP) ⋆ R)) m := by framecalc using hEa
      obtain ⟨m1, m2, h1u, h1d, h1a, h1b⟩ := sep_iff.mp hEa'
      let P : Mem 64 → Prop := fun m0 => True ∧ ArbAt st (xPtr + 24#64) enc.1 m0
      have ht : (P ⋆ ((ArbAt st (xPtr + 64#64) enc.2 ⋆
            WithDom (FmpzPolyAtCap st xPtr Px alloc) dP) ⋆ R)) m :=
        sep_iff.mpr ⟨m1, m2, h1u, h1d, ⟨trivial, h1a⟩, h1b⟩
      change ((P ⋆ (ArbAt st (xPtr + 64#64) enc.2 ⋆
        WithDom (FmpzPolyAtCap st xPtr Px alloc) dP)) ⋆ R) m
      framecalc using ht
    · unfold ArbCmpPair at hm'; simp only [↓reduceIte] at hm'
      have hm'0 : ((fun m0 => True ∧ ArbAt st' (xPtr + 24#64) enc.1 m0) ⋆
          ((ArbAt st (xPtr + 64#64) enc.2 ⋆
            WithDom (FmpzPolyAtCap st xPtr Px alloc) dP) ⋆ R')) m' := by framecalc using hm'
      obtain ⟨m1, m2, h1u, h1d, ⟨_, h1a⟩, h1b⟩ := sep_iff.mp hm'0
      have h0 : (ArbAt st' (xPtr + 24#64) enc.1 ⋆ ArbAt st (xPtr + 64#64) enc.2 ⋆
          WithDom (FmpzPolyAtCap st xPtr Px alloc) dP ⋆ R') m' := by
        have ht := sep_iff.mpr ⟨m1, m2, h1u, h1d, h1a, h1b⟩; framecalc using ht
      have hmono := sep_mono (P' := ArbAt st' (xPtr + 64#64) enc.2)
        (fun _ ha => q_arbAt_mono hExt ha)
        (by framecalc using h0 : (ArbAt st (xPtr + 64#64) enc.2 ⋆ _) m')
      have hmono2 := sep_mono (P' := WithDom (FmpzPolyAtCap st' xPtr Px alloc) dP)
        (fun _ ha => q_fmpzPolyAtCap_withDom_mono hExt ha)
        (by framecalc using hmono : (WithDom (FmpzPolyAtCap st xPtr Px alloc) dP ⋆ _) m')
      have hAcb := q_acbAt_pack (p := xPtr + 24#64)
        (by rw [show (xPtr + 24#64) + 40#64 = xPtr + 64#64 by bv_omega]; framecalc using hmono2 :
          (ArbAt st' (xPtr + 24#64) enc.1 ⋆ ArbAt st' ((xPtr + 24#64) + 40#64) enc.2 ⋆ _) m')
      have hWD := q_acbAt_dom_transfer hEorig hAcb
      have hIso := qqbarIsoAt_withDom_pack hne hroot hcon huniq
        (by framecalc using hWD :
          (WithDom (FmpzPolyAtCap st' xPtr Px alloc) dP ⋆
            WithDom (AcbAt st' (xPtr + 24#64) enc) dE ⋆ R') m')
      rw [withDom_congr (fun k => (hdEq k).symm)] at hIso
      unfold QqbarCmpPairDom; simp only [↓reduceIte]
      obtain ⟨m1', m2', hu1', hd1', hx', hr'⟩ := sep_iff.mp hIso
      exact sep_iff.mpr ⟨m1', m2', hu1', hd1', ⟨hP, hz, hx'⟩, hr'⟩
  · simp only [him, ↓reduceIte]
    refine ⟨enc.2, enc.2, ArbAt st (xPtr + 24#64) enc.1 ⋆
      WithDom (FmpzPolyAtCap st xPtr Px alloc) dP,
      hcon.2, hz ▸ hcon.2, ?_, fun st' R' m' hExt hm' => ?_⟩
    · unfold ArbCmpPair; simp only [↓reduceIte]
      have hEa' : (ArbAt st (xPtr + 64#64) enc.2 ⋆
          ((ArbAt st (xPtr + 24#64) enc.1 ⋆
            WithDom (FmpzPolyAtCap st xPtr Px alloc) dP) ⋆ R)) m := by framecalc using hEa
      obtain ⟨m1, m2, h1u, h1d, h1a, h1b⟩ := sep_iff.mp hEa'
      let P : Mem 64 → Prop := fun m0 => True ∧ ArbAt st (xPtr + 64#64) enc.2 m0
      have ht : (P ⋆ ((ArbAt st (xPtr + 24#64) enc.1 ⋆
            WithDom (FmpzPolyAtCap st xPtr Px alloc) dP) ⋆ R)) m :=
        sep_iff.mpr ⟨m1, m2, h1u, h1d, ⟨trivial, h1a⟩, h1b⟩
      change ((P ⋆ (ArbAt st (xPtr + 24#64) enc.1 ⋆
        WithDom (FmpzPolyAtCap st xPtr Px alloc) dP)) ⋆ R) m
      framecalc using ht
    · unfold ArbCmpPair at hm'; simp only [↓reduceIte] at hm'
      have hm'0 : ((fun m0 => True ∧ ArbAt st' (xPtr + 64#64) enc.2 m0) ⋆
          ((ArbAt st (xPtr + 24#64) enc.1 ⋆
            WithDom (FmpzPolyAtCap st xPtr Px alloc) dP) ⋆ R')) m' := by framecalc using hm'
      obtain ⟨m1, m2, h1u, h1d, ⟨_, h1a⟩, h1b⟩ := sep_iff.mp hm'0
      have h0 : (ArbAt st' (xPtr + 64#64) enc.2 ⋆ ArbAt st (xPtr + 24#64) enc.1 ⋆
          WithDom (FmpzPolyAtCap st xPtr Px alloc) dP ⋆ R') m' := by
        have ht := sep_iff.mpr ⟨m1, m2, h1u, h1d, h1a, h1b⟩; framecalc using ht
      have hmono := sep_mono (P' := ArbAt st' (xPtr + 24#64) enc.1)
        (fun _ ha => q_arbAt_mono hExt ha)
        (by framecalc using h0 : (ArbAt st (xPtr + 24#64) enc.1 ⋆ _) m')
      have hmono2 := sep_mono (P' := WithDom (FmpzPolyAtCap st' xPtr Px alloc) dP)
        (fun _ ha => q_fmpzPolyAtCap_withDom_mono hExt ha)
        (by framecalc using hmono : (WithDom (FmpzPolyAtCap st xPtr Px alloc) dP ⋆ _) m')
      have hAcb := q_acbAt_pack (p := xPtr + 24#64)
        (by rw [show (xPtr + 24#64) + 40#64 = xPtr + 64#64 by bv_omega]; framecalc using hmono2 :
          (ArbAt st' (xPtr + 24#64) enc.1 ⋆ ArbAt st' ((xPtr + 24#64) + 40#64) enc.2 ⋆ _) m')
      have hWD := q_acbAt_dom_transfer hEorig hAcb
      have hIso := qqbarIsoAt_withDom_pack hne hroot hcon huniq
        (by framecalc using hWD :
          (WithDom (FmpzPolyAtCap st' xPtr Px alloc) dP ⋆
            WithDom (AcbAt st' (xPtr + 24#64) enc) dE ⋆ R') m')
      rw [withDom_congr (fun k => (hdEq k).symm)] at hIso
      unfold QqbarCmpPairDom; simp only [↓reduceIte]
      obtain ⟨m1', m2', hu1', hd1', hx', hr'⟩ := sep_iff.mp hIso
      exact sep_iff.mpr ⟨m1', m2', hu1', hd1', ⟨hP, hz, hx'⟩, hr'⟩

private theorem q_cmpPair_part_arbCmpPair {st : PoolState} {xPtr yPtr : BitVec 64}
    {Px Py : FmpzPoly} {zx zy : CComplex} {dX dY : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {m : Mem 64} (isIm : BitVec 64)
    (hm : (QqbarCmpPairDom st xPtr yPtr Px Py zx zy dX dY ⋆ R) m) :
    let off : BitVec 64 := if isIm = 0#64 then 24#64 else 64#64
    let px : CReal := if isIm = 0#64 then zx.1 else zx.2
    let py : CReal := if isIm = 0#64 then zy.1 else zy.2
    ∃ (vx vy : ArbVal) (Rest : Mem 64 → Prop),
      vx.contains px ∧ vy.contains py ∧
      (ArbCmpPair st (xPtr + off) (yPtr + off) vx vy ⋆ Rest ⋆ R) m ∧
      (∀ (st' : PoolState) (R' : Mem 64 → Prop) (m' : Mem 64), st.Extends st' →
        (ArbCmpPair st' (xPtr + off) (yPtr + off) vx vy ⋆ Rest ⋆ R') m' →
        (QqbarCmpPairDom st' xPtr yPtr Px Py zx zy dX dY ⋆ R') m') := by
  by_cases hxy : xPtr = yPtr
  · subst hxy; exact q_cmpPair_part_arbCmpPair_eq isIm hm
  · dsimp only
    unfold QqbarCmpPairDom at hm; simp only [hxy, ↓reduceIte] at hm
    obtain ⟨encX, allocX, dPX, dEX, hneX, hrootX, hconX, huniqX, hdXEq, hu1⟩ :=
      qqbarIsoAt_withDom_unpack
        (by framecalc using hm : (WithDom (QqbarIsoAt st xPtr Px zx) dX ⋆ _) m)
    obtain ⟨encY, allocY, dPY, dEY, hneY, hrootY, hconY, huniqY, hdYEq, hu2⟩ :=
      qqbarIsoAt_withDom_unpack
        (by framecalc using hu1 : (WithDom (QqbarIsoAt st yPtr Py zy) dY ⋆ _) m)
    have hEXorig : (WithDom (AcbAt st (xPtr + 24#64) encX) dEX ⋆
        (WithDom (FmpzPolyAtCap st xPtr Px allocX) dPX ⋆
          WithDom (FmpzPolyAtCap st yPtr Py allocY) dPY ⋆
          WithDom (AcbAt st (yPtr + 24#64) encY) dEY ⋆ R)) m := by framecalc using hu2
    have hEYorig : (WithDom (AcbAt st (yPtr + 24#64) encY) dEY ⋆
        (WithDom (FmpzPolyAtCap st xPtr Px allocX) dPX ⋆
          WithDom (AcbAt st (xPtr + 24#64) encX) dEX ⋆
          WithDom (FmpzPolyAtCap st yPtr Py allocY) dPY ⋆ R)) m := by framecalc using hu2
    have hXEa := q_acbAt_unpack (withDom_elim hEXorig)
    have hYEa := q_acbAt_unpack (withDom_elim (by framecalc using hXEa :
      (WithDom (AcbAt st (yPtr + 24#64) encY) dEY ⋆ _) m))
    rw [show (xPtr + 24#64) + 40#64 = xPtr + 64#64 by bv_omega,
      show (yPtr + 24#64) + 40#64 = yPtr + 64#64 by bv_omega] at hYEa
    by_cases him : isIm = 0#64
    · subst him; simp only [↓reduceIte]
      have hne24 : xPtr + 24#64 ≠ yPtr + 24#64 := fun h => hxy (q_part_ptr_eq_iff.mp h)
      refine ⟨encX.1, encY.1,
        ArbAt st (xPtr + 64#64) encX.2 ⋆ ArbAt st (yPtr + 64#64) encY.2 ⋆
        WithDom (FmpzPolyAtCap st xPtr Px allocX) dPX ⋆
        WithDom (FmpzPolyAtCap st yPtr Py allocY) dPY,
        hconX.1, hconY.1, ?_, fun st' R' m' hExt hm' => ?_⟩
      · have h0 := q_arbCmpPair_of_disj (by framecalc using hYEa :
          (ArbAt st (xPtr + 24#64) encX.1 ⋆ ArbAt st (yPtr + 24#64) encY.1 ⋆ _) m)
        framecalc using h0
      · have hd := q_arbCmpPair_to_disj hne24 (by framecalc using hm' :
          (ArbCmpPair st' (xPtr + 24#64) (yPtr + 24#64) encX.1 encY.1 ⋆ _) m')
        have hm1 := sep_mono (P' := ArbAt st' (xPtr + 64#64) encX.2)
          (fun _ h => q_arbAt_mono hExt h)
          (by framecalc using hd : (ArbAt st (xPtr + 64#64) encX.2 ⋆ _) m')
        have hm2 := sep_mono (P' := ArbAt st' (yPtr + 64#64) encY.2)
          (fun _ h => q_arbAt_mono hExt h)
          (by framecalc using hm1 : (ArbAt st (yPtr + 64#64) encY.2 ⋆ _) m')
        have hm3 := sep_mono (P' := WithDom (FmpzPolyAtCap st' xPtr Px allocX) dPX)
          (fun _ h => q_fmpzPolyAtCap_withDom_mono hExt h)
          (by framecalc using hm2 : (WithDom (FmpzPolyAtCap st xPtr Px allocX) dPX ⋆ _) m')
        have hm4 := sep_mono (P' := WithDom (FmpzPolyAtCap st' yPtr Py allocY) dPY)
          (fun _ h => q_fmpzPolyAtCap_withDom_mono hExt h)
          (by framecalc using hm3 : (WithDom (FmpzPolyAtCap st yPtr Py allocY) dPY ⋆ _) m')
        have hAcbX := q_acbAt_pack (p := xPtr + 24#64)
          (by rw [show (xPtr + 24#64) + 40#64 = xPtr + 64#64 by bv_omega]; framecalc using hm4 :
            (ArbAt st' (xPtr + 24#64) encX.1 ⋆ ArbAt st' ((xPtr + 24#64) + 40#64) encX.2 ⋆ _) m')
        have hWDX := q_acbAt_dom_transfer hEXorig hAcbX
        have hAcbY := q_acbAt_pack (p := yPtr + 24#64)
          (by rw [show (yPtr + 24#64) + 40#64 = yPtr + 64#64 by bv_omega]; framecalc using hWDX :
            (ArbAt st' (yPtr + 24#64) encY.1 ⋆ ArbAt st' ((yPtr + 24#64) + 40#64) encY.2 ⋆ _) m')
        have hWDY := q_acbAt_dom_transfer hEYorig hAcbY
        have hIsoX := qqbarIsoAt_withDom_pack hneX hrootX hconX huniqX
          (by framecalc using hWDY :
            (WithDom (FmpzPolyAtCap st' xPtr Px allocX) dPX ⋆
              WithDom (AcbAt st' (xPtr + 24#64) encX) dEX ⋆
              (WithDom (FmpzPolyAtCap st' yPtr Py allocY) dPY ⋆
                WithDom (AcbAt st' (yPtr + 24#64) encY) dEY ⋆ R')) m')
        rw [withDom_congr (fun k => (hdXEq k).symm)] at hIsoX
        have hIsoY := qqbarIsoAt_withDom_pack hneY hrootY hconY huniqY
          (by framecalc using hIsoX :
            (WithDom (FmpzPolyAtCap st' yPtr Py allocY) dPY ⋆
              WithDom (AcbAt st' (yPtr + 24#64) encY) dEY ⋆
              (WithDom (QqbarIsoAt st' xPtr Px zx) dX ⋆ R')) m')
        rw [withDom_congr (fun k => (hdYEq k).symm)] at hIsoY
        unfold QqbarCmpPairDom; simp only [hxy, ↓reduceIte]; framecalc using hIsoY
    · simp only [him, ↓reduceIte]
      have hne64 : xPtr + 64#64 ≠ yPtr + 64#64 := fun h => hxy (q_part_ptr_eq_iff.mp h)
      refine ⟨encX.2, encY.2,
        ArbAt st (xPtr + 24#64) encX.1 ⋆ ArbAt st (yPtr + 24#64) encY.1 ⋆
        WithDom (FmpzPolyAtCap st xPtr Px allocX) dPX ⋆
        WithDom (FmpzPolyAtCap st yPtr Py allocY) dPY,
        hconX.2, hconY.2, ?_, fun st' R' m' hExt hm' => ?_⟩
      · have h0 := q_arbCmpPair_of_disj (by framecalc using hYEa :
          (ArbAt st (xPtr + 64#64) encX.2 ⋆ ArbAt st (yPtr + 64#64) encY.2 ⋆ _) m)
        framecalc using h0
      · have hd := q_arbCmpPair_to_disj hne64 (by framecalc using hm' :
          (ArbCmpPair st' (xPtr + 64#64) (yPtr + 64#64) encX.2 encY.2 ⋆ _) m')
        have hm1 := sep_mono (P' := ArbAt st' (xPtr + 24#64) encX.1)
          (fun _ h => q_arbAt_mono hExt h)
          (by framecalc using hd : (ArbAt st (xPtr + 24#64) encX.1 ⋆ _) m')
        have hm2 := sep_mono (P' := ArbAt st' (yPtr + 24#64) encY.1)
          (fun _ h => q_arbAt_mono hExt h)
          (by framecalc using hm1 : (ArbAt st (yPtr + 24#64) encY.1 ⋆ _) m')
        have hm3 := sep_mono (P' := WithDom (FmpzPolyAtCap st' xPtr Px allocX) dPX)
          (fun _ h => q_fmpzPolyAtCap_withDom_mono hExt h)
          (by framecalc using hm2 : (WithDom (FmpzPolyAtCap st xPtr Px allocX) dPX ⋆ _) m')
        have hm4 := sep_mono (P' := WithDom (FmpzPolyAtCap st' yPtr Py allocY) dPY)
          (fun _ h => q_fmpzPolyAtCap_withDom_mono hExt h)
          (by framecalc using hm3 : (WithDom (FmpzPolyAtCap st yPtr Py allocY) dPY ⋆ _) m')
        have hAcbX := q_acbAt_pack (p := xPtr + 24#64)
          (by rw [show (xPtr + 24#64) + 40#64 = xPtr + 64#64 by bv_omega]; framecalc using hm4 :
            (ArbAt st' (xPtr + 24#64) encX.1 ⋆ ArbAt st' ((xPtr + 24#64) + 40#64) encX.2 ⋆ _) m')
        have hWDX := q_acbAt_dom_transfer hEXorig hAcbX
        have hAcbY := q_acbAt_pack (p := yPtr + 24#64)
          (by rw [show (yPtr + 24#64) + 40#64 = yPtr + 64#64 by bv_omega]; framecalc using hWDX :
            (ArbAt st' (yPtr + 24#64) encY.1 ⋆ ArbAt st' ((yPtr + 24#64) + 40#64) encY.2 ⋆ _) m')
        have hWDY := q_acbAt_dom_transfer hEYorig hAcbY
        have hIsoX := qqbarIsoAt_withDom_pack hneX hrootX hconX huniqX
          (by framecalc using hWDY :
            (WithDom (FmpzPolyAtCap st' xPtr Px allocX) dPX ⋆
              WithDom (AcbAt st' (xPtr + 24#64) encX) dEX ⋆
              (WithDom (FmpzPolyAtCap st' yPtr Py allocY) dPY ⋆
                WithDom (AcbAt st' (yPtr + 24#64) encY) dEY ⋆ R')) m')
        rw [withDom_congr (fun k => (hdXEq k).symm)] at hIsoX
        have hIsoY := qqbarIsoAt_withDom_pack hneY hrootY hconY huniqY
          (by framecalc using hIsoX :
            (WithDom (FmpzPolyAtCap st' yPtr Py allocY) dPY ⋆
              WithDom (AcbAt st' (yPtr + 24#64) encY) dEY ⋆
              (WithDom (QqbarIsoAt st' xPtr Px zx) dX ⋆ R')) m')
        rw [withDom_congr (fun k => (hdYEq k).symm)] at hIsoY
        unfold QqbarCmpPairDom; simp only [hxy, ↓reduceIte]; framecalc using hIsoY

private theorem q_region160_to_acbSlots2 {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region p 160 ⋆ R) m) : (AcbSlot p ⋆ AcbSlot (p + 80#64) ⋆ R) m := by
  obtain ⟨m1, m2, hu, hd, h1, h2⟩ := sep_iff.mp hm
  rw [show (160 : Nat) = 80 + 80 by decide, region_split (by decide)] at h1
  obtain ⟨ma, mb, hua, hda, ha, hb⟩ := sep_iff.mp h1
  have h12 : ((AcbSlot p ⋆ AcbSlot (p + 80#64)) ⋆ R) m :=
    sep_iff.mpr ⟨m1, m2, hu, hd,
      sep_iff.mpr ⟨ma, mb, hua, hda, q_region80_to_acbSlot ha, q_region80_to_acbSlot hb⟩, h2⟩
  framecalc using h12

private theorem q_acbSlots2_to_region160 {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (AcbSlot p ⋆ AcbSlot (p + 80#64) ⋆ R) m) : (region p 160 ⋆ R) m := by
  have h0 : ((AcbSlot p ⋆ AcbSlot (p + 80#64)) ⋆ R) m := by framecalc using hm
  obtain ⟨m1, m2, hu, hd, h1, h2⟩ := sep_iff.mp h0
  obtain ⟨ma, mb, hua, hda, ha, hb⟩ := sep_iff.mp h1
  have hr : region p 160 m1 := by
    rw [show (160 : Nat) = 80 + 80 by decide, region_split (by decide)]
    exact sep_iff.mpr ⟨ma, mb, hua, hda, q_acbSlot_to_region80 ha, q_acbSlot_to_region80 hb⟩
  exact sep_iff.mpr ⟨m1, m2, hu, hd, hr, h2⟩

private theorem q_region416_split_qqbarHdrs {t : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region t 416 ⋆ R) m) :
    (WithDom (QqbarHdrSlot t) (inRange t 104) ⋆
     WithDom (QqbarHdrSlot (t + 104#64)) (inRange (t + 104#64) 104) ⋆
     WithDom (QqbarHdrSlot (t + 208#64)) (inRange (t + 208#64) 104) ⋆
     WithDom (QqbarHdrSlot (t + 312#64)) (inRange (t + 312#64) 104) ⋆ R) m := by
  have hr : ∀ (p : BitVec 64) {P : Mem 64 → Prop} {m0 : Mem 64},
      (region p 104 ⋆ P) m0 → (WithDom (QqbarHdrSlot p) (inRange p 104) ⋆ P) m0 := by
    intro p P m0 h
    obtain ⟨m1, m2, hu, hd, h1, h2⟩ := sep_iff.mp h
    exact sep_iff.mpr ⟨m1, m2, hu, hd, ⟨q_region104_to_qqbarHdrSlot h1,
      region_to_memDom (by decide) h1⟩, h2⟩
  rw [show (416 : Nat) = 104 + 312 by decide, region_split (by decide)] at hm
  have h1 := hr t (by framecalc using hm : (region t 104 ⋆ _) m)
  rw [show (312 : Nat) = 104 + 208 by decide, region_split (by decide),
    show (t + 104#64) + 104#64 = t + 208#64 by bv_omega] at h1
  have h2 := hr (t + 104#64) (by framecalc using h1 : (region (t + 104#64) 104 ⋆ _) m)
  rw [show (208 : Nat) = 104 + 104 by decide, region_split (by decide),
    show (t + 208#64) + 104#64 = t + 312#64 by bv_omega] at h2
  have h3 := hr (t + 208#64) (by framecalc using h2 : (region (t + 208#64) 104 ⋆ _) m)
  have h4 := hr (t + 312#64) (by framecalc using h3 : (region (t + 312#64) 104 ⋆ _) m)
  framecalc using h4

private theorem q_inRange416_iff (t k : BitVec 64) :
    inRange t 416 k ↔
      inRange t 104 k ∨ inRange (t + 104#64) 104 k ∨
      inRange (t + 208#64) 104 k ∨ inRange (t + 312#64) 104 k := by
  have h1 := inRange_add_iff (a := t) (k := k) (n1 := 104) (n2 := 312) (by decide)
  have h2 := inRange_add_iff (a := t + 104#64) (k := k) (n1 := 104) (n2 := 208) (by decide)
  have h3 := inRange_add_iff (a := t + 208#64) (k := k) (n1 := 104) (n2 := 104) (by decide)
  rw [show (104 : Nat) + 312 = 416 by decide] at h1
  rw [show (104 : Nat) + 208 = 312 by decide,
    show (t + 104#64) + 104#64 = t + 208#64 by bv_omega] at h2
  rw [show (104 : Nat) + 104 = 208 by decide,
    show (t + 208#64) + 104#64 = t + 312#64 by bv_omega] at h3
  grind

private theorem q_emptySlot_to_withDom_slot {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (QqbarEmptySlot p ⋆ R) m) :
    (WithDom (QqbarSlot p) (inRange p 104) ⋆ R) m := by
  obtain ⟨ma, mb, hu, hd, he, hr⟩ := sep_iff.mp hm
  have hreg : region p 104 ma := by
    unfold QqbarEmptySlot FmpzPolyEmptySlot at he
    obtain ⟨mP, mE, hup, hdp, ⟨c0, hP⟩, hE⟩ := sep_iff.mp he
    rw [show (104 : Nat) = 24 + 80 by decide, region_split (by decide)]
    have h24 : region p 24 mP := by
      have h3 : array64 p [c0, 0#64, 0#64] mP := by unfold array64; framecalc using hP
      simpa using array64_to_region (by simp) h3
    exact sep_iff.mpr ⟨mP, mE, hup, hdp, h24, q_acbSlot_to_region80 hE⟩
  exact sep_iff.mpr ⟨ma, mb, hu, hd,
    ⟨qqbarEmptySlot_to_slot he, region_to_memDom (by decide) hreg⟩, hr⟩

private theorem q_conserves_bump {ar0 : ArenaState} {al : Nat} {d : BitVec 64 → Prop}
    (hret0 : ∀ k, ar0.retired k ↔ False)
    (hd : ∀ k, d k ↔ inRange (ar0.bufPtr + BitVec.ofNat 64 ar0.top) al k) :
    ar0.Conserves (ar0.bump al) (fun _ => False) d := by
  intro k
  have hr1 : (ar0.bump al).retired k ↔ False := by
    simp only [ArenaState.bump]; exact hret0 k
  have hdel : ar0.Delta (ar0.bump al) k ↔ inRange (ar0.bufPtr + BitVec.ofNat 64 ar0.top) al k := by
    simp only [ArenaState.Delta, ArenaState.bump]
    rw [show ar0.top + al - ar0.top = al by omega]
  have hdk := hd k; have hr0 := hret0 k
  grind

private theorem q_memDom_of_4 {P0 P1 P2 P3 R : Mem 64 → Prop} {d0 d1 d2 d3 : BitVec 64 → Prop}
    {m : Mem 64}
    (hm : (WithDom P0 d0 ⋆ WithDom P1 d1 ⋆ WithDom P2 d2 ⋆ WithDom P3 d3 ⋆ R) m) :
    (MemDom (fun k => d0 k ∨ d1 k ∨ d2 k ∨ d3 k) ⋆ R) m := by
  have h0 := withDom_toMemDom (by framecalc using hm : (WithDom P0 d0 ⋆ _) m)
  have h1 := withDom_toMemDom (by framecalc using h0 : (WithDom P1 d1 ⋆ _) m)
  have h2 := withDom_toMemDom (by framecalc using h1 : (WithDom P2 d2 ⋆ _) m)
  have h3 := withDom_toMemDom (by framecalc using h2 : (WithDom P3 d3 ⋆ _) m)
  have hm1 := memDom_merge (by framecalc using h3 : (MemDom d2 ⋆ MemDom d3 ⋆ _) m)
  have hm2 := memDom_merge (by framecalc using hm1 :
    (MemDom d1 ⋆ MemDom (fun k => d2 k ∨ d3 k) ⋆ _) m)
  have hm3 := memDom_merge (by framecalc using hm2 :
    (MemDom d0 ⋆ MemDom (fun k => d1 k ∨ d2 k ∨ d3 k) ⋆ _) m)
  framecalc using hm3

private theorem q_part_equal_from_sum_diff {zx zy : CComplex} (isIm : BitVec 64)
    (heq : (if isIm = 0#64 then CComplex.cAdd zx (zx.1, -zx.2)
            else CComplex.cSub zx (zx.1, -zx.2)) =
           (if isIm = 0#64 then CComplex.cAdd zy (zy.1, -zy.2)
            else CComplex.cSub zy (zy.1, -zy.2))) :
    if isIm = 0#64 then zx.1 = zy.1 else zx.2 = zy.2 := by
  by_cases him : isIm = 0#64
  · simp only [him, ↓reduceIte, CComplex.cAdd] at heq ⊢
    have h1 := congrArg Prod.fst heq; dsimp only at h1; grind
  · simp only [him, ↓reduceIte, CComplex.cSub] at heq ⊢
    have h2 := congrArg Prod.snd heq; dsimp only at h2; grind

private theorem q_unaryPost_disj {st : PoolState} {resPtr xPtr : BitVec 64} {Px Pr : FmpzPoly}
    {zx zr : CComplex} {dRes dX : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hne : resPtr ≠ xPtr)
    (hm : (QqbarUnaryDomPost st resPtr xPtr Px Pr zx zr dRes dX ⋆ R) m) :
    (WithDom (QqbarIsoAt st resPtr Pr zr) dRes ⋆ WithDom (QqbarIsoAt st xPtr Px zx) dX ⋆ R) m := by
  unfold QqbarUnaryDomPost QqbarUnaryDomRest at hm; simp only [hne, ↓reduceIte] at hm
  framecalc using hm

private theorem q_unaryFail_disj {st : PoolState} {resPtr xPtr : BitVec 64} {Px : FmpzPoly}
    {zx : CComplex} {dRes dX : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hne : resPtr ≠ xPtr)
    (hm : (QqbarUnaryDomFail st resPtr xPtr Px zx dRes dX ⋆ R) m) :
    (WithDom (QqbarSlot resPtr) dRes ⋆ WithDom (QqbarIsoAt st xPtr Px zx) dX ⋆ R) m := by
  unfold QqbarUnaryDomFail QqbarUnaryDomRest at hm; simp only [hne, ↓reduceIte] at hm
  framecalc using hm

private theorem q_binPost_disj {st : PoolState} {resPtr xPtr yPtr : BitVec 64}
    {Px Py Pr : FmpzPoly} {zx zy zr : CComplex} {dRes dX dY : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hrx : resPtr ≠ xPtr) (hry : resPtr ≠ yPtr) (hxy : xPtr ≠ yPtr)
    (hm : (QqbarBinDomPost st resPtr xPtr yPtr Px Py Pr zx zy zr dRes dX dY ⋆ R) m) :
    (WithDom (QqbarIsoAt st resPtr Pr zr) dRes ⋆
     WithDom (QqbarIsoAt st xPtr Px zx) dX ⋆
     WithDom (QqbarIsoAt st yPtr Py zy) dY ⋆ R) m := by
  unfold QqbarBinDomPost QqbarBinDomRest at hm; simp only [hrx, hry, hxy, ↓reduceIte] at hm
  framecalc using hm

private theorem q_binFail_disj {st : PoolState} {resPtr xPtr yPtr : BitVec 64}
    {Px Py : FmpzPoly} {zx zy : CComplex} {dRes dX dY : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hrx : resPtr ≠ xPtr) (hry : resPtr ≠ yPtr) (hxy : xPtr ≠ yPtr)
    (hm : (QqbarBinDomFail st resPtr xPtr yPtr Px Py zx zy dRes dX dY ⋆ R) m) :
    (WithDom (QqbarSlot resPtr) dRes ⋆
     WithDom (QqbarIsoAt st xPtr Px zx) dX ⋆
     WithDom (QqbarIsoAt st yPtr Py zy) dY ⋆ R) m := by
  unfold QqbarBinDomFail QqbarBinDomRest at hm; simp only [hrx, hry, hxy, ↓reduceIte] at hm
  framecalc using hm

private theorem q_cmpPairDom_to_disj {st : PoolState} {xPtr yPtr : BitVec 64}
    {Px Py : FmpzPoly} {zx zy : CComplex} {dX dY : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {m : Mem 64} (hne : xPtr ≠ yPtr)
    (hm : (QqbarCmpPairDom st xPtr yPtr Px Py zx zy dX dY ⋆ R) m) :
    (WithDom (QqbarIsoAt st xPtr Px zx) dX ⋆ WithDom (QqbarIsoAt st yPtr Py zy) dY ⋆ R) m := by
  unfold QqbarCmpPairDom at hm; simp only [hne, ↓reduceIte] at hm; framecalc using hm

private theorem q_refine_cmpPair_x {rs : List Ty} {Γ : Env}
    (hRefine : Γ.Has "qqbar_refine_enclosure" qqbarRefineEnclosureFullSpec)
    {arbPtr poolPtr scrPtr xPtr yPtr zw prec : BitVec 64} {scrCap : Nat}
    {st : PoolState} {Px Py : FmpzPoly} {zx zy : CComplex} {vw : AcbVal}
    {dX dY : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post rs} {X : XPost} {k : Tup Val [i64] → Expr Val Cont rs}
    (hwf : st.Wf) (hcon : vw.contains zx)
    (huniq : ∀ u : CComplex, vw.contains u → evalZPolyC Px u = (0, 0) → u = zx)
    (hm : (ArbCtxPtrs arbPtr poolPtr st scrPtr scrCap ⋆ AcbAt st zw vw ⋆
      QqbarCmpPairDom st xPtr yPtr Px Py zx zy dX dY ⋆ R) m)
    (hK : ∀ (rc : BitVec 64) (st' : PoolState) (vw' : AcbVal) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
      (rc = 1#64 → vw'.contains zx →
        (∀ u : CComplex, vw'.contains u → evalZPolyC Px u = (0, 0) → u = zx) →
        (ArbCtxPtrs arbPtr poolPtr st' scrPtr scrCap ⋆ AcbAt st' zw vw' ⋆
          QqbarCmpPairDom st' xPtr yPtr Px Py zx zy dX dY ⋆ R) m' →
        wp Γ Q X (k (1#64, ())) m') ∧
      (rc = 0#64 →
        (ArbCtxPtrs arbPtr poolPtr st' scrPtr scrCap ⋆ AcbSlot zw ⋆
          QqbarCmpPairDom st' xPtr yPtr Px Py zx zy dX dY ⋆ R) m' →
        wp Γ Q X (k (0#64, ())) m')) :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "qqbar_refine_enclosure"
      (Arg.var arbPtr, Arg.var zw, Arg.var xPtr, Arg.var prec, ()) k) m := by
  obtain ⟨hxyEq, hmX⟩ := q_cmpPair_unpack_x (by framecalc using hm :
    (QqbarCmpPairDom st xPtr yPtr Px Py zx zy dX dY ⋆ _) m)
  obtain ⟨encX, allocX, dPX, dEX, hneX, hrootX, hconX, huniqX, hdXEq, huX⟩ :=
    qqbarIsoAt_withDom_unpack
      (by framecalc using hmX : (WithDom (QqbarIsoAt st xPtr Px zx) dX ⋆ _) m)
  refine wp_call_spec hRefine ?_; dsimp only [vals, Arg.val]
  refine ⟨poolPtr, scrPtr, scrCap, st, Px, allocX, dPX, vw, zx, _, hwf, hneX, hrootX, hcon, huniq,
    by framecalc using huX, fun rc st' vw' m' h01 hwf' hExt' => ⟨fun h1 hc' hu' hm' => ?_,
      fun h0 hm' => ?_⟩⟩
  · subst h1
    have hE' := sep_mono (P' := WithDom (AcbAt st' (xPtr + 24#64) encX) dEX)
      (fun _ h => ⟨q_acbAt_mono hExt' h.1, h.2⟩)
      (by framecalc using hm' : (WithDom (AcbAt st (xPtr + 24#64) encX) dEX ⋆ _) m')
    have hRest' := sep_mono (P' := QqbarUnaryDomRest st' xPtr yPtr Py zy dY)
      (fun _ h => QqbarUnaryDomRest.mono hExt' h)
      (by framecalc using hE' : (QqbarUnaryDomRest st xPtr yPtr Py zy dY ⋆ _) m')
    have hIsoX := qqbarIsoAt_withDom_pack hneX hrootX hconX huniqX (by framecalc using hRest' :
      (WithDom (FmpzPolyAtCap st' xPtr Px allocX) dPX ⋆
        WithDom (AcbAt st' (xPtr + 24#64) encX) dEX ⋆ _) m')
    rw [withDom_congr (fun k => (hdXEq k).symm)] at hIsoX
    have hPair := q_cmpPair_pack_x hxyEq (by framecalc using hIsoX :
      (WithDom (QqbarIsoAt st' xPtr Px zx) dX ⋆ QqbarUnaryDomRest st' xPtr yPtr Py zy dY ⋆ _) m')
    exact (hK 1#64 st' vw' m' h01 hwf' hExt').1 rfl hc' hu' (by framecalc using hPair)
  · subst h0
    have hE' := sep_mono (P' := WithDom (AcbAt st' (xPtr + 24#64) encX) dEX)
      (fun _ h => ⟨q_acbAt_mono hExt' h.1, h.2⟩)
      (by framecalc using hm' : (WithDom (AcbAt st (xPtr + 24#64) encX) dEX ⋆ _) m')
    have hRest' := sep_mono (P' := QqbarUnaryDomRest st' xPtr yPtr Py zy dY)
      (fun _ h => QqbarUnaryDomRest.mono hExt' h)
      (by framecalc using hE' : (QqbarUnaryDomRest st xPtr yPtr Py zy dY ⋆ _) m')
    have hIsoX := qqbarIsoAt_withDom_pack hneX hrootX hconX huniqX (by framecalc using hRest' :
      (WithDom (FmpzPolyAtCap st' xPtr Px allocX) dPX ⋆
        WithDom (AcbAt st' (xPtr + 24#64) encX) dEX ⋆ _) m')
    rw [withDom_congr (fun k => (hdXEq k).symm)] at hIsoX
    have hPair := q_cmpPair_pack_x hxyEq (by framecalc using hIsoX :
      (WithDom (QqbarIsoAt st' xPtr Px zx) dX ⋆ QqbarUnaryDomRest st' xPtr yPtr Py zy dY ⋆ _) m')
    exact (hK 0#64 st' vw' m' h01 hwf' hExt').2 rfl (by framecalc using hPair)

private theorem q_refine_cmpPair_y {rs : List Ty} {Γ : Env}
    (hRefine : Γ.Has "qqbar_refine_enclosure" qqbarRefineEnclosureFullSpec)
    {arbPtr poolPtr scrPtr xPtr yPtr zw prec : BitVec 64} {scrCap : Nat}
    {st : PoolState} {Px Py : FmpzPoly} {zx zy : CComplex} {vw : AcbVal}
    {dX dY : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post rs} {X : XPost} {k : Tup Val [i64] → Expr Val Cont rs}
    (hwf : st.Wf) (hcon : vw.contains zy)
    (huniq : ∀ u : CComplex, vw.contains u → evalZPolyC Py u = (0, 0) → u = zy)
    (hm : (ArbCtxPtrs arbPtr poolPtr st scrPtr scrCap ⋆ AcbAt st zw vw ⋆
      QqbarCmpPairDom st xPtr yPtr Px Py zx zy dX dY ⋆ R) m)
    (hK : ∀ (rc : BitVec 64) (st' : PoolState) (vw' : AcbVal) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
      (rc = 1#64 → vw'.contains zy →
        (∀ u : CComplex, vw'.contains u → evalZPolyC Py u = (0, 0) → u = zy) →
        (ArbCtxPtrs arbPtr poolPtr st' scrPtr scrCap ⋆ AcbAt st' zw vw' ⋆
          QqbarCmpPairDom st' xPtr yPtr Px Py zx zy dX dY ⋆ R) m' →
        wp Γ Q X (k (1#64, ())) m') ∧
      (rc = 0#64 →
        (ArbCtxPtrs arbPtr poolPtr st' scrPtr scrCap ⋆ AcbSlot zw ⋆
          QqbarCmpPairDom st' xPtr yPtr Px Py zx zy dX dY ⋆ R) m' →
        wp Γ Q X (k (0#64, ())) m')) :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "qqbar_refine_enclosure"
      (Arg.var arbPtr, Arg.var zw, Arg.var yPtr, Arg.var prec, ()) k) m := by
  obtain ⟨hxyEq, hmY⟩ := q_cmpPair_unpack_y (by framecalc using hm :
    (QqbarCmpPairDom st xPtr yPtr Px Py zx zy dX dY ⋆ _) m)
  obtain ⟨encY, allocY, dPY, dEY, hneY, hrootY, hconY, huniqY, hdYEq, huY⟩ :=
    qqbarIsoAt_withDom_unpack (by framecalc using hmY :
      (WithDom (QqbarIsoAt st yPtr Py zy) (if xPtr = yPtr then dX else dY) ⋆ _) m)
  refine wp_call_spec hRefine ?_; dsimp only [vals, Arg.val]
  refine ⟨poolPtr, scrPtr, scrCap, st, Py, allocY, dPY, vw, zy, _, hwf, hneY, hrootY, hcon, huniq,
    by framecalc using huY, fun rc st' vw' m' h01 hwf' hExt' => ⟨fun h1 hc' hu' hm' => ?_,
      fun h0 hm' => ?_⟩⟩
  · subst h1
    have hE' := sep_mono (P' := WithDom (AcbAt st' (yPtr + 24#64) encY) dEY)
      (fun _ h => ⟨q_acbAt_mono hExt' h.1, h.2⟩)
      (by framecalc using hm' : (WithDom (AcbAt st (yPtr + 24#64) encY) dEY ⋆ _) m')
    have hRest' := sep_mono (P' := QqbarUnaryDomRest st' yPtr xPtr Px zx dX)
      (fun _ h => QqbarUnaryDomRest.mono hExt' h)
      (by framecalc using hE' : (QqbarUnaryDomRest st yPtr xPtr Px zx dX ⋆ _) m')
    have hIsoY := qqbarIsoAt_withDom_pack hneY hrootY hconY huniqY (by framecalc using hRest' :
      (WithDom (FmpzPolyAtCap st' yPtr Py allocY) dPY ⋆
        WithDom (AcbAt st' (yPtr + 24#64) encY) dEY ⋆ _) m')
    rw [withDom_congr (fun k => (hdYEq k).symm)] at hIsoY
    have hPair := q_cmpPair_pack_y hxyEq (by framecalc using hIsoY :
      (WithDom (QqbarIsoAt st' yPtr Py zy) (if xPtr = yPtr then dX else dY) ⋆
        QqbarUnaryDomRest st' yPtr xPtr Px zx dX ⋆ _) m')
    exact (hK 1#64 st' vw' m' h01 hwf' hExt').1 rfl hc' hu' (by framecalc using hPair)
  · subst h0
    have hE' := sep_mono (P' := WithDom (AcbAt st' (yPtr + 24#64) encY) dEY)
      (fun _ h => ⟨q_acbAt_mono hExt' h.1, h.2⟩)
      (by framecalc using hm' : (WithDom (AcbAt st (yPtr + 24#64) encY) dEY ⋆ _) m')
    have hRest' := sep_mono (P' := QqbarUnaryDomRest st' yPtr xPtr Px zx dX)
      (fun _ h => QqbarUnaryDomRest.mono hExt' h)
      (by framecalc using hE' : (QqbarUnaryDomRest st yPtr xPtr Px zx dX ⋆ _) m')
    have hIsoY := qqbarIsoAt_withDom_pack hneY hrootY hconY huniqY (by framecalc using hRest' :
      (WithDom (FmpzPolyAtCap st' yPtr Py allocY) dPY ⋆
        WithDom (AcbAt st' (yPtr + 24#64) encY) dEY ⋆ _) m')
    rw [withDom_congr (fun k => (hdYEq k).symm)] at hIsoY
    have hPair := q_cmpPair_pack_y hxyEq (by framecalc using hIsoY :
      (WithDom (QqbarIsoAt st' yPtr Py zy) (if xPtr = yPtr then dX else dY) ⋆
        QqbarUnaryDomRest st' yPtr xPtr Px zx dX ⋆ _) m')
    exact (hK 0#64 st' vw' m' h01 hwf' hExt').2 rfl (by framecalc using hPair)

private theorem q_zw_part_arbCmpPair {st : PoolState} {zw : BitVec 64} {vw0 vw1 : AcbVal}
    {zx zy : CComplex} {R : Mem 64 → Prop} {m : Mem 64} (isIm : BitVec 64)
    (hc0 : vw0.contains zx) (hc1 : vw1.contains zy)
    (hm : (AcbAt st zw vw0 ⋆ AcbAt st (zw + 80#64) vw1 ⋆ R) m) :
    let poff : BitVec 64 := if isIm = 0#64 then 0#64 else 40#64
    let px : CReal := if isIm = 0#64 then zx.1 else zx.2
    let py : CReal := if isIm = 0#64 then zy.1 else zy.2
    ∃ (vp0 vp1 : ArbVal) (Rest : Mem 64 → Prop),
      vp0.contains px ∧ vp1.contains py ∧
      (ArbCmpPair st (zw + poff) ((zw + 80#64) + poff) vp0 vp1 ⋆ Rest ⋆ R) m ∧
      (∀ (st' : PoolState) (R' : Mem 64 → Prop) (m' : Mem 64), st.Extends st' →
        (ArbCmpPair st' (zw + poff) ((zw + 80#64) + poff) vp0 vp1 ⋆ Rest ⋆ R') m' →
        (AcbAt st' zw vw0 ⋆ AcbAt st' (zw + 80#64) vw1 ⋆ R') m') := by
  dsimp only
  have hwu0 := q_acbAt_unpack (by framecalc using hm : (AcbAt st zw vw0 ⋆ _) m)
  have hwu1 := q_acbAt_unpack (by framecalc using hwu0 : (AcbAt st (zw + 80#64) vw1 ⋆ _) m)
  by_cases him : isIm = 0#64
  · subst him; simp only [↓reduceIte, BitVec.add_zero]
    have hneZ : zw ≠ zw + 80#64 := by
      intro heq
      have h1 : (ArbAt st zw vw0.1 ⋆ (ArbAt st (zw + 80#64) vw1.1 ⋆
          (ArbAt st (zw + 40#64) vw0.2 ⋆ ArbAt st ((zw + 80#64) + 40#64) vw1.2 ⋆ R))) m := by
        framecalc using hwu1
      rw [← heq] at h1
      obtain ⟨_, _, _, ha1⟩ := q_arbAt_unpack h1
      obtain ⟨_, _, _, ha2⟩ := q_arbAt_unpack (by framecalc using ha1 : (ArbAt st zw vw1.1 ⋆ _) m)
      obtain ⟨_, _, _, _, hf1⟩ := arfAt_unpack (by framecalc using ha2 : (ArfAt st zw _ ⋆ _) m)
      obtain ⟨_, _, _, _, hf2⟩ := arfAt_unpack
        (by framecalc using hf1 : (ArfAt st zw _ ⋆ (cell64 zw _ ⋆ _)) m)
      exact cell64_sep_ne (by framecalc using hf2 : (cell64 zw _ ⋆ cell64 zw _ ⋆ _) m) rfl
    refine ⟨vw0.1, vw1.1, ArbAt st (zw + 40#64) vw0.2 ⋆ ArbAt st ((zw + 80#64) + 40#64) vw1.2,
      hc0.1, hc1.1, ?_, fun st' R' m' hExt hm' => ?_⟩
    · have h0 := q_arbCmpPair_of_disj (by framecalc using hwu1 :
        (ArbAt st zw vw0.1 ⋆ ArbAt st (zw + 80#64) vw1.1 ⋆ _) m)
      framecalc using h0
    · have hd := q_arbCmpPair_to_disj hneZ (by framecalc using hm' :
        (ArbCmpPair st' zw (zw + 80#64) vw0.1 vw1.1 ⋆ _) m')
      have hm1 := sep_mono (P' := ArbAt st' (zw + 40#64) vw0.2)
        (fun _ h => q_arbAt_mono hExt h)
        (by framecalc using hd : (ArbAt st (zw + 40#64) vw0.2 ⋆ _) m')
      have hm2 := sep_mono (P' := ArbAt st' ((zw + 80#64) + 40#64) vw1.2)
        (fun _ h => q_arbAt_mono hExt h)
        (by framecalc using hm1 : (ArbAt st ((zw + 80#64) + 40#64) vw1.2 ⋆ _) m')
      have hp0 := q_acbAt_pack (p := zw) (by framecalc using hm2 :
        (ArbAt st' zw vw0.1 ⋆ ArbAt st' (zw + 40#64) vw0.2 ⋆ _) m')
      have hp1 := q_acbAt_pack (p := zw + 80#64) (by framecalc using hp0 :
        (ArbAt st' (zw + 80#64) vw1.1 ⋆ ArbAt st' ((zw + 80#64) + 40#64) vw1.2 ⋆ _) m')
      framecalc using hp1
  · simp only [him, ↓reduceIte]
    have hneZ : zw + 40#64 ≠ (zw + 80#64) + 40#64 := by
      intro heq
      have h1 : (ArbAt st (zw + 40#64) vw0.2 ⋆ (ArbAt st ((zw + 80#64) + 40#64) vw1.2 ⋆
          (ArbAt st zw vw0.1 ⋆ ArbAt st (zw + 80#64) vw1.1 ⋆ R))) m := by
        framecalc using hwu1
      rw [← heq] at h1
      obtain ⟨_, _, _, ha1⟩ := q_arbAt_unpack h1
      obtain ⟨_, _, _, ha2⟩ := q_arbAt_unpack
        (by framecalc using ha1 : (ArbAt st (zw + 40#64) vw1.2 ⋆ _) m)
      obtain ⟨_, _, _, _, hf1⟩ := arfAt_unpack
        (by framecalc using ha2 : (ArfAt st (zw + 40#64) _ ⋆ _) m)
      obtain ⟨_, _, _, _, hf2⟩ := arfAt_unpack
        (by framecalc using hf1 : (ArfAt st (zw + 40#64) _ ⋆ (cell64 (zw + 40#64) _ ⋆ _)) m)
      exact cell64_sep_ne
        (by framecalc using hf2 : (cell64 (zw + 40#64) _ ⋆ cell64 (zw + 40#64) _ ⋆ _) m) rfl
    refine ⟨vw0.2, vw1.2, ArbAt st zw vw0.1 ⋆ ArbAt st (zw + 80#64) vw1.1,
      hc0.2, hc1.2, ?_, fun st' R' m' hExt hm' => ?_⟩
    · have h0 := q_arbCmpPair_of_disj (by framecalc using hwu1 :
        (ArbAt st (zw + 40#64) vw0.2 ⋆ ArbAt st ((zw + 80#64) + 40#64) vw1.2 ⋆ _) m)
      framecalc using h0
    · have hd := q_arbCmpPair_to_disj hneZ (by framecalc using hm' :
        (ArbCmpPair st' (zw + 40#64) ((zw + 80#64) + 40#64) vw0.2 vw1.2 ⋆ _) m')
      have hm1 := sep_mono (P' := ArbAt st' zw vw0.1)
        (fun _ h => q_arbAt_mono hExt h) (by framecalc using hd : (ArbAt st zw vw0.1 ⋆ _) m')
      have hm2 := sep_mono (P' := ArbAt st' (zw + 80#64) vw1.1)
        (fun _ h => q_arbAt_mono hExt h)
        (by framecalc using hm1 : (ArbAt st (zw + 80#64) vw1.1 ⋆ _) m')
      have hp0 := q_acbAt_pack (p := zw) (by framecalc using hm2 :
        (ArbAt st' zw vw0.1 ⋆ ArbAt st' (zw + 40#64) vw0.2 ⋆ _) m')
      have hp1 := q_acbAt_pack (p := zw + 80#64) (by framecalc using hp0 :
        (ArbAt st' (zw + 80#64) vw1.1 ⋆ ArbAt st' ((zw + 80#64) + 40#64) vw1.2 ⋆ _) m')
      framecalc using hp1

private theorem q_flintArenaAt_load_top {arenaPtr : BitVec 64} {ar : ArenaState}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (FlintArenaAt arenaPtr ar ⋆ R) m) :
    loadVal m i64 (arenaPtr + 8#64) = some (BitVec.ofNat 64 ar.top) := by
  unfold FlintArenaAt at hm; exact loadVal_cell64 (by framecalc using hm)

private theorem q_part_binop_x {rs : List Ty} {Γ : Env} {fn : Sym}
    {f : CComplex → CComplex → CComplex}
    (hOp : Γ.Has fn (qqbarBinaryFullSpec (fun _ _ => True) f))
    {ctx polyPtr arbPtr poolPtr arenaPtr scrPtr t xPtr yPtr : BitVec 64} {scrCap : Nat}
    {st0 st3 : PoolState} {ar0 ar3 : ArenaState} {Px Py Pt0 Pt1 : FmpzPoly}
    {zx zy : CComplex} {dX dY d0' d1' : BitVec 64 → Prop} {R : Mem 64 → Prop} {m7 : Mem 64}
    {Q : Post rs} {X : XPost} {k : Tup Val [i64] → Expr Val Cont rs}
    (hwf3 : st3.Wf) (hExt03S : st0.Extends st3) (hwfAr3 : ar3.Wf) (hExt03A : ar0.Extends ar3)
    (hCons03 : ar0.Conserves ar3 (fun _ => False)
      (fun a => d0' a ∨ d1' a ∨ inRange (t + 208#64) 104 a ∨ inRange (t + 312#64) 104 a))
    (hm7 : (QqbarCtxPtrs ctx polyPtr arbPtr poolPtr arenaPtr st3 ar3 scrPtr scrCap ⋆
      QqbarCmpPairDom st3 xPtr yPtr Px Py zx zy dX dY ⋆
      WithDom (QqbarIsoAt st3 t Pt0 (zx.1, -zx.2)) d0' ⋆
      WithDom (QqbarIsoAt st3 (t + 104#64) Pt1 (zy.1, -zy.2)) d1' ⋆
      WithDom (QqbarSlot (t + 208#64)) (inRange (t + 208#64) 104) ⋆
      WithDom (QqbarSlot (t + 312#64)) (inRange (t + 312#64) 104) ⋆ R) m7)
    (hK : ∀ (ok1 : BitVec 64) (st4 : PoolState) (ar4 : ArenaState) (d2' : BitVec 64 → Prop)
      (m8 : Mem 64),
      (ok1 = 0#64 ∨ ok1 = 1#64) → st4.Wf → st0.Extends st4 → ar4.Wf → ar0.Extends ar4 →
      ar0.Conserves ar4 (fun _ => False)
        (fun a => d0' a ∨ d1' a ∨ d2' a ∨ inRange (t + 312#64) 104 a) →
      (ok1 = 1#64 → ∃ Pt2 : FmpzPoly,
        (QqbarCtxPtrs ctx polyPtr arbPtr poolPtr arenaPtr st4 ar4 scrPtr scrCap ⋆
         QqbarCmpPairDom st4 xPtr yPtr Px Py zx zy dX dY ⋆
         WithDom (QqbarIsoAt st4 t Pt0 (zx.1, -zx.2)) d0' ⋆
         WithDom (QqbarIsoAt st4 (t + 104#64) Pt1 (zy.1, -zy.2)) d1' ⋆
         WithDom (QqbarIsoAt st4 (t + 208#64) Pt2 (f zx (zx.1, -zx.2))) d2' ⋆
         WithDom (QqbarSlot (t + 312#64)) (inRange (t + 312#64) 104) ⋆ R) m8) →
      (ok1 = 0#64 →
        (QqbarCtxPtrs ctx polyPtr arbPtr poolPtr arenaPtr st4 ar4 scrPtr scrCap ⋆
         QqbarCmpPairDom st4 xPtr yPtr Px Py zx zy dX dY ⋆
         WithDom (QqbarIsoAt st4 t Pt0 (zx.1, -zx.2)) d0' ⋆
         WithDom (QqbarIsoAt st4 (t + 104#64) Pt1 (zy.1, -zy.2)) d1' ⋆
         WithDom (QqbarSlot (t + 208#64)) d2' ⋆
         WithDom (QqbarSlot (t + 312#64)) (inRange (t + 312#64) 104) ⋆ R) m8) →
      wp Γ Q X (k (ok1, ())) m8) :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) fn
      (Arg.var ctx, Arg.var (t + 208#64), Arg.var xPtr, Arg.var t, ()) k) m7 := by
  obtain ⟨hxyEq, hUnX3⟩ := q_cmpPair_unpack_x (by framecalc using hm7 :
    (QqbarCmpPairDom st3 xPtr yPtr Px Py zx zy dX dY ⋆ _) m7)
  obtain ⟨ht2x, ht2t0, hxt0, hBinPre1⟩ := qqbarBinDomPre_disj (by framecalc using hUnX3 :
    (WithDom (QqbarSlot (t + 208#64)) (inRange (t + 208#64) 104) ⋆
     WithDom (QqbarIsoAt st3 xPtr Px zx) dX ⋆
     WithDom (QqbarIsoAt st3 t Pt0 (zx.1, -zx.2)) d0' ⋆ _) m7)
  refine wp_call_spec hOp ?_; dsimp only [vals, Arg.val]
  refine ⟨polyPtr, arbPtr, poolPtr, arenaPtr, scrPtr, scrCap, st3, ar3,
    Px, Pt0, zx, (zx.1, -zx.2), inRange (t + 208#64) 104, dX, d0', _,
    hwf3, hwfAr3, trivial, by framecalc using hBinPre1,
    fun rc4 st4 ar4 d2' m8 _ hwf4 hExt34 hwfAr4 hExt34A hCons34 =>
      ⟨fun h1 Pt2 hm8 => ?_, fun h0 hm8 => ?_⟩⟩
  · subst h1
    have hExt04S := PoolState.Extends.trans hExt03S hExt34
    have hExt04A := ArenaState.Extends.trans hExt03A hExt34A
    have hCons04 := ArenaState.Conserves.trans hExt03A hExt34A hwfAr4 hCons03
      (ArenaState.Conserves.or_left (ArenaState.Conserves.or_left
        (ArenaState.Conserves.or_right hCons34)))
    have hm8' := q_binPost_disj ht2x ht2t0 hxt0 (by framecalc using hm8 :
      (QqbarBinDomPost st4 (t + 208#64) xPtr t Px Pt0 Pt2 zx (zx.1, -zx.2)
        (f zx (zx.1, -zx.2)) d2' dX d0' ⋆ _) m8)
    have hPair4 := q_cmpPair_repack_x hExt34 hxyEq (by framecalc using hm8' :
      (WithDom (QqbarIsoAt st4 xPtr Px zx) dX ⋆
        QqbarUnaryDomRest st3 xPtr yPtr Py zy dY ⋆ _) m8)
    have ht1m := sep_mono (P' := WithDom (QqbarIsoAt st4 (t + 104#64) Pt1 (zy.1, -zy.2)) d1')
      (fun _ h => q_qqbarIsoAt_withDom_mono hExt34 h)
      (by framecalc using hPair4 :
        (WithDom (QqbarIsoAt st3 (t + 104#64) Pt1 (zy.1, -zy.2)) d1' ⋆ _) m8)
    exact hK 1#64 st4 ar4 d2' m8 (Or.inr rfl) hwf4 hExt04S hwfAr4 hExt04A hCons04
      (fun _ => ⟨Pt2, by framecalc using ht1m⟩) (fun h => absurd h (by decide))
  · subst h0
    have hExt04S := PoolState.Extends.trans hExt03S hExt34
    have hExt04A := ArenaState.Extends.trans hExt03A hExt34A
    have hCons04 := ArenaState.Conserves.trans hExt03A hExt34A hwfAr4 hCons03
      (ArenaState.Conserves.or_left (ArenaState.Conserves.or_left
        (ArenaState.Conserves.or_right hCons34)))
    have hm8' := q_binFail_disj ht2x ht2t0 hxt0 (by framecalc using hm8 :
      (QqbarBinDomFail st4 (t + 208#64) xPtr t Px Pt0 zx (zx.1, -zx.2) d2' dX d0' ⋆ _) m8)
    have hPair4 := q_cmpPair_repack_x hExt34 hxyEq (by framecalc using hm8' :
      (WithDom (QqbarIsoAt st4 xPtr Px zx) dX ⋆
        QqbarUnaryDomRest st3 xPtr yPtr Py zy dY ⋆ _) m8)
    have ht1m := sep_mono (P' := WithDom (QqbarIsoAt st4 (t + 104#64) Pt1 (zy.1, -zy.2)) d1')
      (fun _ h => q_qqbarIsoAt_withDom_mono hExt34 h)
      (by framecalc using hPair4 :
        (WithDom (QqbarIsoAt st3 (t + 104#64) Pt1 (zy.1, -zy.2)) d1' ⋆ _) m8)
    exact hK 0#64 st4 ar4 d2' m8 (Or.inl rfl) hwf4 hExt04S hwfAr4 hExt04A hCons04
      (fun h => absurd h (by decide)) (fun _ => by framecalc using ht1m)

private theorem q_part_binop_y {rs : List Ty} {Γ : Env} {fn : Sym}
    {f : CComplex → CComplex → CComplex}
    (hOp : Γ.Has fn (qqbarBinaryFullSpec (fun _ _ => True) f))
    {ctx polyPtr arbPtr poolPtr arenaPtr scrPtr t xPtr yPtr ok1 : BitVec 64} {scrCap : Nat}
    {st0 st4 : PoolState} {ar0 ar4 : ArenaState} {Px Py Pt0 Pt1 : FmpzPoly}
    {zx zy : CComplex} {dX dY d0' d1' d2' : BitVec 64 → Prop} {P2 R : Mem 64 → Prop}
    {m8 : Mem 64} {Q : Post rs} {X : XPost} {k : Tup Val [i64] → Expr Val Cont rs}
    (hwf4 : st4.Wf) (hExt04S : st0.Extends st4) (hwfAr4 : ar4.Wf) (hExt04A : ar0.Extends ar4)
    (hCons04 : ar0.Conserves ar4 (fun _ => False)
      (fun a => d0' a ∨ d1' a ∨ d2' a ∨ inRange (t + 312#64) 104 a))
    (hP2Eq : ok1 = 1#64 → ∃ Pt2 : FmpzPoly,
      P2 = QqbarIsoAt st4 (t + 208#64) Pt2 (f zx (zx.1, -zx.2)))
    (hm8 : (QqbarCtxPtrs ctx polyPtr arbPtr poolPtr arenaPtr st4 ar4 scrPtr scrCap ⋆
      QqbarCmpPairDom st4 xPtr yPtr Px Py zx zy dX dY ⋆
      WithDom (QqbarIsoAt st4 t Pt0 (zx.1, -zx.2)) d0' ⋆
      WithDom (QqbarIsoAt st4 (t + 104#64) Pt1 (zy.1, -zy.2)) d1' ⋆
      WithDom P2 d2' ⋆
      WithDom (QqbarSlot (t + 312#64)) (inRange (t + 312#64) 104) ⋆ R) m8)
    (hK : ∀ (ok2 : BitVec 64) (st5 : PoolState) (ar5 : ArenaState) (d3' : BitVec 64 → Prop)
      (m9 : Mem 64),
      (ok2 = 0#64 ∨ ok2 = 1#64) → st5.Wf → st0.Extends st5 → ar5.Wf → ar0.Extends ar5 →
      ar0.Conserves ar5 (fun _ => False) (fun a => d0' a ∨ d1' a ∨ d2' a ∨ d3' a) →
      (ok1 = 1#64 → ok2 = 1#64 → ∃ Pt2 Pt3 : FmpzPoly,
        (QqbarCtxPtrs ctx polyPtr arbPtr poolPtr arenaPtr st5 ar5 scrPtr scrCap ⋆
         QqbarCmpPairDom st5 xPtr yPtr Px Py zx zy dX dY ⋆
         WithDom (QqbarIsoAt st5 t Pt0 (zx.1, -zx.2)) d0' ⋆
         WithDom (QqbarIsoAt st5 (t + 104#64) Pt1 (zy.1, -zy.2)) d1' ⋆
         WithDom (QqbarIsoAt st5 (t + 208#64) Pt2 (f zx (zx.1, -zx.2))) d2' ⋆
         WithDom (QqbarIsoAt st5 (t + 312#64) Pt3 (f zy (zy.1, -zy.2))) d3' ⋆ R) m9) →
      ((ok1 = 0#64 ∨ ok2 = 0#64) →
        (QqbarCtxPtrs ctx polyPtr arbPtr poolPtr arenaPtr st5 ar5 scrPtr scrCap ⋆
         QqbarCmpPairDom st5 xPtr yPtr Px Py zx zy dX dY ⋆
         MemDom (fun a => d0' a ∨ d1' a ∨ d2' a ∨ d3' a) ⋆ R) m9) →
      wp Γ Q X (k (ok2, ())) m9) :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) fn
      (Arg.var ctx, Arg.var (t + 312#64), Arg.var yPtr, Arg.var (t + 104#64), ()) k) m8 := by
  obtain ⟨hxyEq, hUnY4⟩ := q_cmpPair_unpack_y (by framecalc using hm8 :
    (QqbarCmpPairDom st4 xPtr yPtr Px Py zx zy dX dY ⋆ _) m8)
  obtain ⟨ht3y, ht3t1, hyt1, hBinPre2⟩ := qqbarBinDomPre_disj (by framecalc using hUnY4 :
    (WithDom (QqbarSlot (t + 312#64)) (inRange (t + 312#64) 104) ⋆
     WithDom (QqbarIsoAt st4 yPtr Py zy) (if xPtr = yPtr then dX else dY) ⋆
     WithDom (QqbarIsoAt st4 (t + 104#64) Pt1 (zy.1, -zy.2)) d1' ⋆ _) m8)
  refine wp_call_spec hOp ?_; dsimp only [vals, Arg.val]
  refine ⟨polyPtr, arbPtr, poolPtr, arenaPtr, scrPtr, scrCap, st4, ar4,
    Py, Pt1, zy, (zy.1, -zy.2), inRange (t + 312#64) 104,
    (if xPtr = yPtr then dX else dY), d1', _, hwf4, hwfAr4, trivial,
    by framecalc using hBinPre2,
    fun rc5 st5 ar5 d3' m9 _ hwf5 hExt45 hwfAr5 hExt45A hCons45 =>
      ⟨fun h1 Pt3 hm9 => ?_, fun h0 hm9 => ?_⟩⟩
  · subst h1
    have hExt05S := PoolState.Extends.trans hExt04S hExt45
    have hExt05A := ArenaState.Extends.trans hExt04A hExt45A
    have hCons05 := ArenaState.Conserves.trans hExt04A hExt45A hwfAr5 hCons04
      (ArenaState.Conserves.or_left (ArenaState.Conserves.or_left
        (ArenaState.Conserves.or_left hCons45)))
    have hm9' := q_binPost_disj ht3y ht3t1 hyt1 (by framecalc using hm9 :
      (QqbarBinDomPost st5 (t + 312#64) yPtr (t + 104#64) Py Pt1 Pt3 zy (zy.1, -zy.2)
        (f zy (zy.1, -zy.2)) d3' (if xPtr = yPtr then dX else dY) d1' ⋆ _) m9)
    have hPair5 := q_cmpPair_repack_y hExt45 hxyEq (by framecalc using hm9' :
      (WithDom (QqbarIsoAt st5 yPtr Py zy) (if xPtr = yPtr then dX else dY) ⋆
        QqbarUnaryDomRest st4 yPtr xPtr Px zx dX ⋆ _) m9)
    refine hK 1#64 st5 ar5 d3' m9 (Or.inr rfl) hwf5 hExt05S hwfAr5 hExt05A hCons05
      (fun hok11 _ => ?_) (fun _ => ?_)
    · obtain ⟨Pt2, rfl⟩ := hP2Eq hok11
      refine ⟨Pt2, Pt3, ?_⟩
      have hmA := sep_mono (P' := WithDom (QqbarIsoAt st5 t Pt0 (zx.1, -zx.2)) d0')
        (fun _ h => q_qqbarIsoAt_withDom_mono hExt45 h)
        (by framecalc using hPair5 : (WithDom (QqbarIsoAt st4 t Pt0 (zx.1, -zx.2)) d0' ⋆ _) m9)
      have hmB := sep_mono
        (P' := WithDom (QqbarIsoAt st5 (t + 208#64) Pt2 (f zx (zx.1, -zx.2))) d2')
        (fun _ h => q_qqbarIsoAt_withDom_mono hExt45 h)
        (by framecalc using hmA :
          (WithDom (QqbarIsoAt st4 (t + 208#64) Pt2 (f zx (zx.1, -zx.2))) d2' ⋆ _) m9)
      framecalc using hmB
    · have hmd := q_memDom_of_4 (by framecalc using hPair5 :
        (WithDom (QqbarIsoAt st4 t Pt0 _) d0' ⋆
         WithDom (QqbarIsoAt st5 (t + 104#64) Pt1 _) d1' ⋆
         WithDom P2 d2' ⋆ WithDom (QqbarIsoAt st5 (t + 312#64) Pt3 _) d3' ⋆ _) m9)
      framecalc using hmd
  · subst h0
    have hExt05S := PoolState.Extends.trans hExt04S hExt45
    have hExt05A := ArenaState.Extends.trans hExt04A hExt45A
    have hCons05 := ArenaState.Conserves.trans hExt04A hExt45A hwfAr5 hCons04
      (ArenaState.Conserves.or_left (ArenaState.Conserves.or_left
        (ArenaState.Conserves.or_left hCons45)))
    have hm9' := q_binFail_disj ht3y ht3t1 hyt1 (by framecalc using hm9 :
      (QqbarBinDomFail st5 (t + 312#64) yPtr (t + 104#64) Py Pt1 zy (zy.1, -zy.2)
        d3' (if xPtr = yPtr then dX else dY) d1' ⋆ _) m9)
    have hPair5 := q_cmpPair_repack_y hExt45 hxyEq (by framecalc using hm9' :
      (WithDom (QqbarIsoAt st5 yPtr Py zy) (if xPtr = yPtr then dX else dY) ⋆
        QqbarUnaryDomRest st4 yPtr xPtr Px zx dX ⋆ _) m9)
    have hmd := q_memDom_of_4 (by framecalc using hPair5 :
      (WithDom (QqbarIsoAt st4 t Pt0 _) d0' ⋆
       WithDom (QqbarIsoAt st5 (t + 104#64) Pt1 _) d1' ⋆
       WithDom P2 d2' ⋆ WithDom (QqbarSlot (t + 312#64)) d3' ⋆ _) m9)
    exact hK 0#64 st5 ar5 d3' m9 (Or.inl rfl) hwf5 hExt05S hwfAr5 hExt05A hCons05
      (fun _ h => absurd h (by decide)) (fun _ => by framecalc using hmd)

private theorem q_cmp_isReal_x {rs : List Ty} {Γ : Env}
    (hIsReal : Γ.Has "qqbar_is_real" qqbarIsRealFullSpec)
    {ctx polyPtr arbPtr poolPtr arenaPtr scrPtr xPtr yPtr : BitVec 64} {scrCap : Nat}
    {st : PoolState} {ar : ArenaState} {Px Py : FmpzPoly} {zx zy : CComplex}
    {dX dY : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post rs} {X : XPost} {k : Tup Val [i64] → Expr Val Cont rs}
    (hwf : st.Wf) (hwfAr : ar.Wf)
    (hm : (QqbarCtxPtrs ctx polyPtr arbPtr poolPtr arenaPtr st ar scrPtr scrCap ⋆
      QqbarCmpPairDom st xPtr yPtr Px Py zx zy dX dY ⋆ R) m)
    (hK : ∀ (rc : BitVec 64) (st' : PoolState) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
      (QqbarCtxPtrs ctx polyPtr arbPtr poolPtr arenaPtr st' ar scrPtr scrCap ⋆
       QqbarCmpPairDom st' xPtr yPtr Px Py zx zy dX dY ⋆ R) m' →
      wp Γ Q X (k (rc, ())) m') :
    wp Γ Q X (Expr.call (as := [i64, i64]) (bs := [i64]) "qqbar_is_real"
      (Arg.var ctx, Arg.var xPtr, ()) k) m := by
  obtain ⟨hxyEq, hUnX⟩ := q_cmpPair_unpack_x (by framecalc using hm :
    (QqbarCmpPairDom st xPtr yPtr Px Py zx zy dX dY ⋆ _) m)
  refine wp_call_spec hIsReal ?_; dsimp only [vals, Arg.val]
  refine ⟨polyPtr, arbPtr, poolPtr, arenaPtr, scrPtr, scrCap, st, ar, Px, zx, dX, _,
    hwf, hwfAr, by framecalc using hUnX, fun rc st' m' hrc hwf' hExt' _ hm' => ?_⟩
  have hPair := q_cmpPair_repack_x hExt' hxyEq (by framecalc using hm' :
    (WithDom (QqbarIsoAt st' xPtr Px zx) dX ⋆ QqbarUnaryDomRest st xPtr yPtr Py zy dY ⋆ _) m')
  exact hK rc st' m' hrc hwf' hExt' (by framecalc using hPair)

private theorem q_cmp_isReal_y {rs : List Ty} {Γ : Env}
    (hIsReal : Γ.Has "qqbar_is_real" qqbarIsRealFullSpec)
    {ctx polyPtr arbPtr poolPtr arenaPtr scrPtr xPtr yPtr : BitVec 64} {scrCap : Nat}
    {st : PoolState} {ar : ArenaState} {Px Py : FmpzPoly} {zx zy : CComplex}
    {dX dY : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post rs} {X : XPost} {k : Tup Val [i64] → Expr Val Cont rs}
    (hwf : st.Wf) (hwfAr : ar.Wf)
    (hm : (QqbarCtxPtrs ctx polyPtr arbPtr poolPtr arenaPtr st ar scrPtr scrCap ⋆
      QqbarCmpPairDom st xPtr yPtr Px Py zx zy dX dY ⋆ R) m)
    (hK : ∀ (rc : BitVec 64) (st' : PoolState) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
      (QqbarCtxPtrs ctx polyPtr arbPtr poolPtr arenaPtr st' ar scrPtr scrCap ⋆
       QqbarCmpPairDom st' xPtr yPtr Px Py zx zy dX dY ⋆ R) m' →
      wp Γ Q X (k (rc, ())) m') :
    wp Γ Q X (Expr.call (as := [i64, i64]) (bs := [i64]) "qqbar_is_real"
      (Arg.var ctx, Arg.var yPtr, ()) k) m := by
  obtain ⟨hxyEq, hUnY⟩ := q_cmpPair_unpack_y (by framecalc using hm :
    (QqbarCmpPairDom st xPtr yPtr Px Py zx zy dX dY ⋆ _) m)
  refine wp_call_spec hIsReal ?_; dsimp only [vals, Arg.val]
  refine ⟨polyPtr, arbPtr, poolPtr, arenaPtr, scrPtr, scrCap, st, ar, Py, zy,
    (if xPtr = yPtr then dX else dY), _, hwf, hwfAr, by framecalc using hUnY,
    fun rc st' m' hrc hwf' hExt' _ hm' => ?_⟩
  have hPair := q_cmpPair_repack_y hExt' hxyEq (by framecalc using hm' :
    (WithDom (QqbarIsoAt st' yPtr Py zy) (if xPtr = yPtr then dX else dY) ⋆
      QqbarUnaryDomRest st yPtr xPtr Px zx dX ⋆ _) m')
  exact hK rc st' m' hrc hwf' hExt' (by framecalc using hPair)

private theorem q_acbSet_cmpPair_x {rs : List Ty} {Γ : Env}
    (hAcbSet : Γ.Has "acb_set" acbSetFullSpec)
    {dst xPtr yPtr : BitVec 64} {st : PoolState} {Px Py : FmpzPoly} {zx zy : CComplex}
    {dX dY : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post rs} {X : XPost} {k : Tup Val [] → Expr Val Cont rs}
    (hwf : st.Wf)
    (hm : (AcbSlot dst ⋆ QqbarCmpPairDom st xPtr yPtr Px Py zx zy dX dY ⋆ R) m)
    (hK : ∀ (encX : AcbVal) (m' : Mem 64),
      encX.contains zx → (∀ u : CComplex, encX.contains u → evalZPolyC Px u = (0, 0) → u = zx) →
      (AcbAt st dst encX ⋆ QqbarCmpPairDom st xPtr yPtr Px Py zx zy dX dY ⋆ R) m' →
      wp Γ Q X (k ()) m') :
    wp Γ Q X (Expr.call (as := [i64, i64]) (bs := []) "acb_set"
      (Arg.var dst, Arg.var (xPtr + 24#64), ()) k) m := by
  obtain ⟨hxyEq, hUnX⟩ := q_cmpPair_unpack_x (by framecalc using hm :
    (QqbarCmpPairDom st xPtr yPtr Px Py zx zy dX dY ⋆ _) m)
  obtain ⟨encX, allocX, dPX, dEX, hneX, hrootX, hconX, huniqX, hdXEq, huX⟩ :=
    qqbarIsoAt_withDom_unpack
      (by framecalc using hUnX : (WithDom (QqbarIsoAt st xPtr Px zx) dX ⋆ _) m)
  refine wp_call_spec (hAcbSet.of_le Spec.le_or_left) ?_; dsimp only [vals, Arg.val]
  refine ⟨st, encX, _, hwf, by
    have h1 := withDom_elim
      (by framecalc using huX : (WithDom (AcbAt st (xPtr + 24#64) encX) dEX ⋆ _) m)
    framecalc using h1, fun m' hm' => ?_⟩
  have hXBack := q_acbAt_dom_transfer
    (by framecalc using huX : (WithDom (AcbAt st (xPtr + 24#64) encX) dEX ⋆ _) m)
    (by framecalc using hm' : (AcbAt st (xPtr + 24#64) encX ⋆ _) m')
  have hXIso := qqbarIsoAt_withDom_pack hneX hrootX hconX huniqX (by framecalc using hXBack :
    (WithDom (FmpzPolyAtCap st xPtr Px allocX) dPX ⋆
      WithDom (AcbAt st (xPtr + 24#64) encX) dEX ⋆ _) m')
  rw [withDom_congr (fun a => (hdXEq a).symm)] at hXIso
  have hPair := q_cmpPair_pack_x hxyEq (by framecalc using hXIso :
    (WithDom (QqbarIsoAt st xPtr Px zx) dX ⋆ QqbarUnaryDomRest st xPtr yPtr Py zy dY ⋆ _) m')
  exact hK encX m' hconX huniqX (by framecalc using hPair)

private theorem q_acbSet_cmpPair_y {rs : List Ty} {Γ : Env}
    (hAcbSet : Γ.Has "acb_set" acbSetFullSpec)
    {dst xPtr yPtr : BitVec 64} {st : PoolState} {Px Py : FmpzPoly} {zx zy : CComplex}
    {dX dY : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post rs} {X : XPost} {k : Tup Val [] → Expr Val Cont rs}
    (hwf : st.Wf)
    (hm : (AcbSlot dst ⋆ QqbarCmpPairDom st xPtr yPtr Px Py zx zy dX dY ⋆ R) m)
    (hK : ∀ (encY : AcbVal) (m' : Mem 64),
      encY.contains zy → (∀ u : CComplex, encY.contains u → evalZPolyC Py u = (0, 0) → u = zy) →
      (AcbAt st dst encY ⋆ QqbarCmpPairDom st xPtr yPtr Px Py zx zy dX dY ⋆ R) m' →
      wp Γ Q X (k ()) m') :
    wp Γ Q X (Expr.call (as := [i64, i64]) (bs := []) "acb_set"
      (Arg.var dst, Arg.var (yPtr + 24#64), ()) k) m := by
  obtain ⟨hxyEq, hUnY⟩ := q_cmpPair_unpack_y (by framecalc using hm :
    (QqbarCmpPairDom st xPtr yPtr Px Py zx zy dX dY ⋆ _) m)
  obtain ⟨encY, allocY, dPY, dEY, hneY, hrootY, hconY, huniqY, hdYEq, huY⟩ :=
    qqbarIsoAt_withDom_unpack (by framecalc using hUnY :
      (WithDom (QqbarIsoAt st yPtr Py zy) (if xPtr = yPtr then dX else dY) ⋆ _) m)
  refine wp_call_spec (hAcbSet.of_le Spec.le_or_left) ?_; dsimp only [vals, Arg.val]
  refine ⟨st, encY, _, hwf, by
    have h1 := withDom_elim
      (by framecalc using huY : (WithDom (AcbAt st (yPtr + 24#64) encY) dEY ⋆ _) m)
    framecalc using h1, fun m' hm' => ?_⟩
  have hYBack := q_acbAt_dom_transfer
    (by framecalc using huY : (WithDom (AcbAt st (yPtr + 24#64) encY) dEY ⋆ _) m)
    (by framecalc using hm' : (AcbAt st (yPtr + 24#64) encY ⋆ _) m')
  have hYIso := qqbarIsoAt_withDom_pack hneY hrootY hconY huniqY (by framecalc using hYBack :
    (WithDom (FmpzPolyAtCap st yPtr Py allocY) dPY ⋆
      WithDom (AcbAt st (yPtr + 24#64) encY) dEY ⋆ _) m')
  rw [withDom_congr (fun a => (hdYEq a).symm)] at hYIso
  have hPair := q_cmpPair_pack_y hxyEq (by framecalc using hYIso :
    (WithDom (QqbarIsoAt st yPtr Py zy) (if xPtr = yPtr then dX else dY) ⋆
      QqbarUnaryDomRest st yPtr xPtr Px zx dX ⋆ _) m')
  exact hK encY m' hconY huniqY (by framecalc using hPair)

private theorem q_acbAt2_mono {st st' : PoolState} {zw : BitVec 64} {v0 v1 : AcbVal}
    {R : Mem 64 → Prop} {m : Mem 64} (hExt : st.Extends st')
    (hm : (AcbAt st zw v0 ⋆ AcbAt st (zw + 80#64) v1 ⋆ R) m) :
    (AcbAt st' zw v0 ⋆ AcbAt st' (zw + 80#64) v1 ⋆ R) m := by
  have h0 := sep_mono (P' := AcbAt st' zw v0) (fun _ h => q_acbAt_mono hExt h)
    (by framecalc using hm : (AcbAt st zw v0 ⋆ _) m)
  have h1 := sep_mono (P' := AcbAt st' (zw + 80#64) v1) (fun _ h => q_acbAt_mono hExt h)
    (by framecalc using h0 : (AcbAt st (zw + 80#64) v1 ⋆ _) m)
  framecalc using h1

private theorem q_acbAt2_to_slots {st : PoolState} {zw : BitVec 64} {v0 v1 : AcbVal}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (AcbAt st zw v0 ⋆ AcbAt st (zw + 80#64) v1 ⋆ R) m) :
    (AcbSlot zw ⋆ AcbSlot (zw + 80#64) ⋆ R) m := by
  have h0 := q_acbAt_to_slot_sep (by framecalc using hm : (AcbAt st zw v0 ⋆ _) m)
  have h1 := q_acbAt_to_slot_sep (by framecalc using h0 : (AcbAt st (zw + 80#64) v1 ⋆ _) m)
  framecalc using h1

private theorem q_cmp_partEq_zw {rs : List Ty} {Γ : Env}
    (hPartEq : Γ.Has "qqbar_part_equal_exact" qqbarPartEqualExactSpec)
    {ctx polyPtr arbPtr poolPtr arenaPtr scrPtr xPtr yPtr isIm zw : BitVec 64} {scrCap : Nat}
    {st : PoolState} {ar : ArenaState} {Px Py : FmpzPoly} {zx zy : CComplex}
    {vw0 vw1 : AcbVal} {dX dY : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post rs} {X : XPost} {k : Tup Val [i64] → Expr Val Cont rs}
    (hwf : st.Wf) (hwfAr : ar.Wf)
    (hm : (QqbarCtxPtrs ctx polyPtr arbPtr poolPtr arenaPtr st ar scrPtr scrCap ⋆
      QqbarCmpPairDom st xPtr yPtr Px Py zx zy dX dY ⋆
      AcbAt st zw vw0 ⋆ AcbAt st (zw + 80#64) vw1 ⋆ R) m)
    (hK : ∀ (rc : BitVec 64) (st' : PoolState) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
      (QqbarCtxPtrs ctx polyPtr arbPtr poolPtr arenaPtr st' ar scrPtr scrCap ⋆
       QqbarCmpPairDom st' xPtr yPtr Px Py zx zy dX dY ⋆
       AcbAt st' zw vw0 ⋆ AcbAt st' (zw + 80#64) vw1 ⋆ R) m' →
      wp Γ Q X (k (rc, ())) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "qqbar_part_equal_exact"
      (Arg.var ctx, Arg.var xPtr, Arg.var yPtr, Arg.var isIm, ()) k) m := by
  refine wp_call_spec hPartEq ?_; dsimp only [vals, Arg.val]
  refine ⟨polyPtr, arbPtr, poolPtr, arenaPtr, scrPtr, scrCap, st, ar, Px, Py, zx, zy, dX, dY, _,
    hwf, hwfAr, by framecalc using hm, fun rc st' m' hrc hwf' hExt' _ hm' => ?_⟩
  have hzw := q_acbAt2_mono hExt' (by framecalc using hm' :
    (AcbAt st zw vw0 ⋆ AcbAt st (zw + 80#64) vw1 ⋆ _) m')
  exact hK rc st' m' hrc hwf' hExt' (by framecalc using hzw)

private theorem q_cmp_isReal_x_zw {rs : List Ty} {Γ : Env}
    (hIsReal : Γ.Has "qqbar_is_real" qqbarIsRealFullSpec)
    {ctx polyPtr arbPtr poolPtr arenaPtr scrPtr xPtr yPtr zw : BitVec 64} {scrCap : Nat}
    {st : PoolState} {ar : ArenaState} {Px Py : FmpzPoly} {zx zy : CComplex}
    {vw0 vw1 : AcbVal} {dX dY : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post rs} {X : XPost} {k : Tup Val [i64] → Expr Val Cont rs}
    (hwf : st.Wf) (hwfAr : ar.Wf)
    (hm : (QqbarCtxPtrs ctx polyPtr arbPtr poolPtr arenaPtr st ar scrPtr scrCap ⋆
      QqbarCmpPairDom st xPtr yPtr Px Py zx zy dX dY ⋆
      AcbAt st zw vw0 ⋆ AcbAt st (zw + 80#64) vw1 ⋆ R) m)
    (hK : ∀ (rc : BitVec 64) (st' : PoolState) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
      (QqbarCtxPtrs ctx polyPtr arbPtr poolPtr arenaPtr st' ar scrPtr scrCap ⋆
       QqbarCmpPairDom st' xPtr yPtr Px Py zx zy dX dY ⋆
       AcbAt st' zw vw0 ⋆ AcbAt st' (zw + 80#64) vw1 ⋆ R) m' →
      wp Γ Q X (k (rc, ())) m') :
    wp Γ Q X (Expr.call (as := [i64, i64]) (bs := [i64]) "qqbar_is_real"
      (Arg.var ctx, Arg.var xPtr, ()) k) m :=
  q_cmp_isReal_x hIsReal hwf hwfAr (by framecalc using hm) fun rc st' m' hrc hwf' hExt' hm' => by
    have hzw := q_acbAt2_mono hExt' (by framecalc using hm' :
      (AcbAt st zw vw0 ⋆ AcbAt st (zw + 80#64) vw1 ⋆ _) m')
    exact hK rc st' m' hrc hwf' hExt' (by framecalc using hzw)

private theorem q_cmp_isReal_y_zw {rs : List Ty} {Γ : Env}
    (hIsReal : Γ.Has "qqbar_is_real" qqbarIsRealFullSpec)
    {ctx polyPtr arbPtr poolPtr arenaPtr scrPtr xPtr yPtr zw : BitVec 64} {scrCap : Nat}
    {st : PoolState} {ar : ArenaState} {Px Py : FmpzPoly} {zx zy : CComplex}
    {vw0 vw1 : AcbVal} {dX dY : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post rs} {X : XPost} {k : Tup Val [i64] → Expr Val Cont rs}
    (hwf : st.Wf) (hwfAr : ar.Wf)
    (hm : (QqbarCtxPtrs ctx polyPtr arbPtr poolPtr arenaPtr st ar scrPtr scrCap ⋆
      QqbarCmpPairDom st xPtr yPtr Px Py zx zy dX dY ⋆
      AcbAt st zw vw0 ⋆ AcbAt st (zw + 80#64) vw1 ⋆ R) m)
    (hK : ∀ (rc : BitVec 64) (st' : PoolState) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
      (QqbarCtxPtrs ctx polyPtr arbPtr poolPtr arenaPtr st' ar scrPtr scrCap ⋆
       QqbarCmpPairDom st' xPtr yPtr Px Py zx zy dX dY ⋆
       AcbAt st' zw vw0 ⋆ AcbAt st' (zw + 80#64) vw1 ⋆ R) m' →
      wp Γ Q X (k (rc, ())) m') :
    wp Γ Q X (Expr.call (as := [i64, i64]) (bs := [i64]) "qqbar_is_real"
      (Arg.var ctx, Arg.var yPtr, ()) k) m :=
  q_cmp_isReal_y hIsReal hwf hwfAr (by framecalc using hm) fun rc st' m' hrc hwf' hExt' hm' => by
    have hzw := q_acbAt2_mono hExt' (by framecalc using hm' :
      (AcbAt st zw vw0 ⋆ AcbAt st (zw + 80#64) vw1 ⋆ _) m')
    exact hK rc st' m' hrc hwf' hExt' (by framecalc using hzw)

/-! ## 72. `qqbar_part_equal_exact_wp` -/

theorem qqbar_part_equal_exact_wp (Γ : Env)
    (hAlloc : Γ.Has "fmpz_poly_arena_alloc" fmpzPolyArenaAllocSpec)
    (hInit : Γ.Has "qqbar_init" qqbarInitSpec)
    (hConj : Γ.Has "qqbar_conj" qqbarConjFullSpec)
    (hAdd : Γ.Has "qqbar_add" qqbarAddFullSpec)
    (hSub : Γ.Has "qqbar_sub" qqbarSubFullSpec)
    (hEq : Γ.Has "qqbar_equal" qqbarEqualFullSpec) :
    ∀ xs m Q X, qqbarPartEqualExactSpec xs m Q X →
      Func.wp Γ qqbar_part_equal_exact.body xs m Q X := by
  rintro ⟨ctx, xPtr, yPtr, isIm, ⟨⟩⟩ m Q X
    ⟨polyPtr, arbPtr, poolPtr, arenaPtr, scrPtr, scrCap, st, ar, Px, Py, zx, zy, dX, dY, R,
     hwfSt, hwfAr, hm, hQ⟩
  dsimp only [Func.wp, qqbar_part_equal_exact, qqbar_part_equal_exact_body]
  have hmEnt := qqbarCtxPtrs_enter_frame (by framecalc using hm :
    (QqbarCtxPtrs ctx polyPtr arbPtr poolPtr arenaPtr st ar scrPtr scrCap ⋆ _) m)
  let ar0 : ArenaState := ar.clearRetired
  have hwf0 : ar0.Wf := hwfAr
  have hret0 : ∀ k, ar0.retired k ↔ False := fun _ => Iff.rfl
  obtain ⟨hcap58, hscrPos, hscrFit, hu0⟩ := qqbarCtxPtrs_unpack (by framecalc using hmEnt :
    (QqbarCtxPtrs ctx polyPtr arbPtr poolPtr arenaPtr st ar0 scrPtr scrCap ⋆ _) m)
  have hldPoly : loadVal m i64 ctx = some polyPtr := loadVal_cell64 (by framecalc using hu0)
  have hldArena : loadVal m i64 (polyPtr + 8#64) = some arenaPtr :=
    loadVal_cell64 (by framecalc using hu0)
  have hldTop : loadVal m i64 (arenaPtr + 8#64) = some (BitVec.ofNat 64 ar.top) := by
    simpa [ar0, ArenaState.clearRetired] using
      q_flintArenaAt_load_top (by framecalc using hu0 : (FlintArenaAt arenaPtr ar0 ⋆ _) m)
  wp_unfold; refine ⟨polyPtr, hldPoly, arenaPtr, hldArena, BitVec.ofNat 64 ar.top, hldTop, ?_⟩
  refine wp_call_spec hAlloc ?_; dsimp only [vals, Arg.val]
  refine ⟨ar0, _, hwf0, by framecalc using hu0, fun t m1 htRes => ?_⟩
  dsimp only
  fjoin_vars (inv := fun eq mJ =>
    ∃ (stJ : PoolState) (arJ : ArenaState) (dDead : BitVec 64 → Prop),
      (eq = 0#64 ∨ eq = 1#64) ∧ stJ.Wf ∧ st.Extends stJ ∧ arJ.Wf ∧ ar0.Extends arJ ∧
      ar0.Conserves arJ (fun _ => False) dDead ∧
      (eq = 1#64 → (if isIm = 0#64 then zx.1 = zy.1 else zx.2 = zy.2)) ∧
      (QqbarCtxPtrs ctx polyPtr arbPtr poolPtr arenaPtr stJ arJ scrPtr scrCap ⋆
       QqbarCmpPairDom stJ xPtr yPtr Px Py zx zy dX dY ⋆
       MemDom dDead ⋆ MemDom ar.retired ⋆ R) mJ)
  · rintro ⟨stJ, arJ, dDead, heq01, hwfJ, hExtJ, hwfArJ, hExtArJ, hConsJ, hSoundJ, hmJ⟩
    have hcov : ∀ k, (dDead k ∨ arJ.retired k) ↔
        inRange (ar.bufPtr + BitVec.ofNat 64 ar.top) (arJ.top - ar.top) k := by
      intro k
      have hk := hConsJ k
      simp only [ArenaState.Delta, ar0, ArenaState.clearRetired, false_or] at hk
      exact hk
    obtain ⟨hokRel, hmRel⟩ := qqbarCtxPtrs_release_frame (ar0 := ar) hwfArJ
      (by simpa [ar0, ArenaState.clearRetired] using hExtArJ.1)
      (by simpa [ar0, ArenaState.clearRetired] using hExtArJ.2.1)
      (by simpa [ar0, ArenaState.clearRetired] using hExtArJ.2.2)
      hcov (by framecalc using hmJ :
        (QqbarCtxPtrs ctx polyPtr arbPtr poolPtr arenaPtr stJ arJ scrPtr scrCap ⋆
          MemDom dDead ⋆ MemDom ar.retired ⋆
          (QqbarCmpPairDom stJ xPtr yPtr Px Py zx zy dX dY ⋆ R)) mJ)
    wp_unfold; refine ⟨hokRel, ?_⟩
    exact hQ eq stJ _ heq01 hwfJ hExtJ hSoundJ (by framecalc using hmRel)
  · fbranch htNz ht0
    · rcases htRes with ⟨h0, _⟩ | ⟨htEq, _, h416Le, hwf1, hExt01, hm1⟩
      · exact absurd h0 htNz
      have hal416 :
          (((if (4#64 * 104#64 : BitVec 64).toNat = 0 then 8
             else (4#64 * 104#64 : BitVec 64).toNat) + 7) / 8) * 8 = 416 := by decide
      rw [show (4 : BitVec 64) * 104 = 4#64 * 104#64 from rfl, hal416] at h416Le hwf1 hExt01 hm1
      let ar1 : ArenaState := ar0.bump 416
      have hCons01 : ar0.Conserves ar1 (fun _ => False)
          (fun k => inRange t 104 k ∨ inRange (t + 104#64) 104 k ∨
            inRange (t + 208#64) 104 k ∨ inRange (t + 312#64) 104 k) :=
        q_conserves_bump hret0 (fun k => by rw [← q_inRange416_iff, htEq])
      have hhdrs := q_region416_split_qqbarHdrs (by framecalc using hm1 : (region t 416 ⋆ _) m1)
      -- 4× `qqbar_init`
      refine wp_call_spec hInit ?_; dsimp only [vals, Arg.val]
      refine ⟨_, withDom_elim (by framecalc using hhdrs :
        (WithDom (QqbarHdrSlot t) (inRange t 104) ⋆ _) m1), fun m2 hm2 => ?_⟩
      dsimp only
      have hS0 := q_emptySlot_to_withDom_slot hm2
      wp_unfold; refine wp_call_spec hInit ?_; dsimp only [vals, Arg.val]
      refine ⟨_, withDom_elim (by framecalc using hS0 :
        (WithDom (QqbarHdrSlot (t + 104#64)) (inRange (t + 104#64) 104) ⋆ _) m2), fun m3 hm3 => ?_⟩
      dsimp only
      have hS1 := q_emptySlot_to_withDom_slot hm3
      wp_unfold; refine wp_call_spec hInit ?_; dsimp only [vals, Arg.val]
      refine ⟨_, withDom_elim (by framecalc using hS1 :
        (WithDom (QqbarHdrSlot (t + 208#64)) (inRange (t + 208#64) 104) ⋆ _) m3), fun m4 hm4 => ?_⟩
      dsimp only
      have hS2 := q_emptySlot_to_withDom_slot hm4
      wp_unfold; refine wp_call_spec hInit ?_; dsimp only [vals, Arg.val]
      refine ⟨_, withDom_elim (by framecalc using hS2 :
        (WithDom (QqbarHdrSlot (t + 312#64)) (inRange (t + 312#64) 104) ⋆ _) m4), fun m5 hm5 => ?_⟩
      dsimp only
      have hS3 := q_emptySlot_to_withDom_slot hm5
      have hctx1 := qqbarCtxPtrs_pack hcap58 hscrPos hscrFit (by framecalc using hS3 :
        (cell64 ctx polyPtr ⋆ cell64 (ctx + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
          cell64 (polyPtr + 8#64) arenaPtr ⋆ cell64 arbPtr poolPtr ⋆
          cell64 (arbPtr + 8#64) scrPtr ⋆ cell64 (arbPtr + 16#64) (BitVec.ofNat 64 scrCap) ⋆
          BiPool.At poolPtr st ⋆ FlintArenaAt arenaPtr ar1 ⋆ region scrPtr scrCap ⋆ _) m5)
      -- Inner join block emitted by C0 for `if (conj(t,x) && conj(t+1,y))`
      fjoin_vars (inv := fun eq mJ =>
        ∃ (stJ : PoolState) (arJ : ArenaState) (dDead : BitVec 64 → Prop),
          (eq = 0#64 ∨ eq = 1#64) ∧ stJ.Wf ∧ st.Extends stJ ∧ arJ.Wf ∧ ar0.Extends arJ ∧
          ar0.Conserves arJ (fun _ => False) dDead ∧
          (eq = 1#64 → (if isIm = 0#64 then zx.1 = zy.1 else zx.2 = zy.2)) ∧
          (QqbarCtxPtrs ctx polyPtr arbPtr poolPtr arenaPtr stJ arJ scrPtr scrCap ⋆
           QqbarCmpPairDom stJ xPtr yPtr Px Py zx zy dX dY ⋆
           MemDom dDead ⋆ MemDom ar.retired ⋆ R) mJ)
      · rintro hInv; wp_unfold; exact hJ _ _ hInv
      · -- Call 1: `qqbar_conj(ctx, t, x)`
        obtain ⟨hxyEq, hUnX⟩ := q_cmpPair_unpack_x (by framecalc using hctx1 :
          (QqbarCmpPairDom st xPtr yPtr Px Py zx zy dX dY ⋆ _) m5)
        obtain ⟨htNeX, hPreC1⟩ := qqbarUnaryDomPre_disj (by framecalc using hUnX :
          (WithDom (QqbarSlot t) (inRange t 104) ⋆ WithDom (QqbarIsoAt st xPtr Px zx) dX ⋆ _) m5)
        refine wp_call_spec hConj ?_; dsimp only [vals, Arg.val]
        refine ⟨polyPtr, arbPtr, poolPtr, arenaPtr, scrPtr, scrCap, st, ar1, Px, zx,
          inRange t 104, dX, _, hwfSt, hwf1, trivial, by framecalc using hPreC1,
          fun rc1 st2 ar2 d0' m6 _ hwf2 hExt2 hwfAr2 hExt12 hCons12 =>
            ⟨fun h1 Pt0 hm6 => ?_, fun h0 hm6 => ?_⟩⟩
        · subst h1; dsimp only
          have hExt02 := ArenaState.Extends.trans hExt01 hExt12
          have hCons02 := ArenaState.Conserves.trans hExt01 hExt12 hwfAr2 hCons01
            (ArenaState.Conserves.or_right hCons12)
          have hm6' := q_unaryPost_disj htNeX (by framecalc using hm6 :
            (QqbarUnaryDomPost st2 t xPtr Px Pt0 zx (zx.1, -zx.2) d0' dX ⋆ _) m6)
          have hr6 := sep_mono (P' := QqbarUnaryDomRest st2 xPtr yPtr Py zy dY)
            (fun _ h => QqbarUnaryDomRest.mono hExt2 h)
            (by framecalc using hm6' : (QqbarUnaryDomRest st xPtr yPtr Py zy dY ⋆ _) m6)
          have hPair2 := q_cmpPair_pack_x hxyEq (by framecalc using hr6 :
            (WithDom (QqbarIsoAt st2 xPtr Px zx) dX ⋆
              QqbarUnaryDomRest st2 xPtr yPtr Py zy dY ⋆ _) m6)
          fbranch hc1Ok hc1Fail
          · -- Call 2: `qqbar_conj(ctx, t + 1, y)`
            obtain ⟨_, hUnY⟩ := q_cmpPair_unpack_y (by framecalc using hPair2 :
              (QqbarCmpPairDom st2 xPtr yPtr Px Py zx zy dX dY ⋆ _) m6)
            obtain ⟨ht1NeY, hPreC2⟩ := qqbarUnaryDomPre_disj (by framecalc using hUnY :
              (WithDom (QqbarSlot (t + 104#64)) (inRange (t + 104#64) 104) ⋆
                WithDom (QqbarIsoAt st2 yPtr Py zy) (if xPtr = yPtr then dX else dY) ⋆ _) m6)
            wp_unfold; refine wp_call_spec hConj ?_; dsimp only [vals, Arg.val]
            refine ⟨polyPtr, arbPtr, poolPtr, arenaPtr, scrPtr, scrCap, st2, ar2, Py, zy,
              inRange (t + 104#64) 104, (if xPtr = yPtr then dX else dY), _, hwf2, hwfAr2, trivial,
              by framecalc using hPreC2,
              fun rc2 st3 ar3 d1' m7 _ hwf3 hExt23 hwfAr3 hExt23A hCons23 =>
                ⟨fun h1 Pt1 hm7 => ?_, fun h0 hm7 => ?_⟩⟩
            · subst h1; dsimp only
              have hExt03S := PoolState.Extends.trans hExt2 hExt23
              have hExt03A := ArenaState.Extends.trans hExt02 hExt23A
              have hCons03 := ArenaState.Conserves.trans hExt02 hExt23A hwfAr3 hCons02
                (ArenaState.Conserves.or_left (ArenaState.Conserves.or_right hCons23))
              have hm7' := q_unaryPost_disj ht1NeY (by framecalc using hm7 :
                (QqbarUnaryDomPost st3 (t + 104#64) yPtr Py Pt1 zy (zy.1, -zy.2) d1'
                  (if xPtr = yPtr then dX else dY) ⋆ _) m7)
              have hPair3 := q_cmpPair_repack_y hExt23 hxyEq (by framecalc using hm7' :
                (WithDom (QqbarIsoAt st3 yPtr Py zy) (if xPtr = yPtr then dX else dY) ⋆
                  QqbarUnaryDomRest st2 yPtr xPtr Px zx dX ⋆ _) m7)
              have ht0m := sep_mono (P' := WithDom (QqbarIsoAt st3 t Pt0 (zx.1, -zx.2)) d0')
                (fun _ h => q_qqbarIsoAt_withDom_mono hExt23 h)
                (by framecalc using hPair3 :
                  (WithDom (QqbarIsoAt st2 t Pt0 (zx.1, -zx.2)) d0' ⋆ _) m7)
              fbranch hc2Ok hc2Fail
              · -- `ok1` join
                fjoin_vars (inv := fun ok1 m8 =>
                  ∃ (st4 : PoolState) (ar4 : ArenaState) (d2' : BitVec 64 → Prop),
                    (ok1 = 0#64 ∨ ok1 = 1#64) ∧ st4.Wf ∧ st.Extends st4 ∧ ar4.Wf ∧
                    ar0.Extends ar4 ∧
                    ar0.Conserves ar4 (fun _ => False)
                      (fun k => d0' k ∨ d1' k ∨ d2' k ∨ inRange (t + 312#64) 104 k) ∧
                    (ok1 = 1#64 → ∃ Pt2 : FmpzPoly,
                      (QqbarCtxPtrs ctx polyPtr arbPtr poolPtr arenaPtr st4 ar4 scrPtr scrCap ⋆
                       QqbarCmpPairDom st4 xPtr yPtr Px Py zx zy dX dY ⋆
                       WithDom (QqbarIsoAt st4 t Pt0 (zx.1, -zx.2)) d0' ⋆
                       WithDom (QqbarIsoAt st4 (t + 104#64) Pt1 (zy.1, -zy.2)) d1' ⋆
                       WithDom (QqbarIsoAt st4 (t + 208#64) Pt2
                         (if isIm = 0#64 then CComplex.cAdd zx (zx.1, -zx.2)
                          else CComplex.cSub zx (zx.1, -zx.2))) d2' ⋆
                       WithDom (QqbarSlot (t + 312#64)) (inRange (t + 312#64) 104) ⋆
                       MemDom ar.retired ⋆ R) m8) ∧
                    (ok1 = 0#64 →
                      (QqbarCtxPtrs ctx polyPtr arbPtr poolPtr arenaPtr st4 ar4 scrPtr scrCap ⋆
                       QqbarCmpPairDom st4 xPtr yPtr Px Py zx zy dX dY ⋆
                       WithDom (QqbarIsoAt st4 t Pt0 (zx.1, -zx.2)) d0' ⋆
                       WithDom (QqbarIsoAt st4 (t + 104#64) Pt1 (zy.1, -zy.2)) d1' ⋆
                       WithDom (QqbarSlot (t + 208#64)) d2' ⋆
                       WithDom (QqbarSlot (t + 312#64)) (inRange (t + 312#64) 104) ⋆
                       MemDom ar.retired ⋆ R) m8))
                · rintro ⟨st4, ar4, d2', hok101, hwf4, hExt04S, hwfAr4, hExt04A, hCons04, h1K, h0K⟩
                  -- `ok2` join
                  fjoin_vars (inv := fun ok2 m9 =>
                    ∃ (st5 : PoolState) (ar5 : ArenaState) (d3' : BitVec 64 → Prop),
                      (ok2 = 0#64 ∨ ok2 = 1#64) ∧ st5.Wf ∧ st.Extends st5 ∧ ar5.Wf ∧
                      ar0.Extends ar5 ∧
                      ar0.Conserves ar5 (fun _ => False) (fun k => d0' k ∨ d1' k ∨ d2' k ∨ d3' k) ∧
                      (ok1 = 1#64 → ok2 = 1#64 → ∃ Pt2 Pt3 : FmpzPoly,
                        (QqbarCtxPtrs ctx polyPtr arbPtr poolPtr arenaPtr st5 ar5 scrPtr scrCap ⋆
                         QqbarCmpPairDom st5 xPtr yPtr Px Py zx zy dX dY ⋆
                         WithDom (QqbarIsoAt st5 t Pt0 (zx.1, -zx.2)) d0' ⋆
                         WithDom (QqbarIsoAt st5 (t + 104#64) Pt1 (zy.1, -zy.2)) d1' ⋆
                         WithDom (QqbarIsoAt st5 (t + 208#64) Pt2
                           (if isIm = 0#64 then CComplex.cAdd zx (zx.1, -zx.2)
                            else CComplex.cSub zx (zx.1, -zx.2))) d2' ⋆
                         WithDom (QqbarIsoAt st5 (t + 312#64) Pt3
                           (if isIm = 0#64 then CComplex.cAdd zy (zy.1, -zy.2)
                            else CComplex.cSub zy (zy.1, -zy.2))) d3' ⋆
                         MemDom ar.retired ⋆ R) m9) ∧
                      ((ok1 = 0#64 ∨ ok2 = 0#64) →
                        (QqbarCtxPtrs ctx polyPtr arbPtr poolPtr arenaPtr st5 ar5 scrPtr scrCap ⋆
                         QqbarCmpPairDom st5 xPtr yPtr Px Py zx zy dX dY ⋆
                         MemDom (fun k => d0' k ∨ d1' k ∨ d2' k ∨ d3' k) ⋆
                         MemDom ar.retired ⋆ R) m9))
                  · rintro ⟨st5, ar5, d3', hok201, hwf5, hExt05S, hwfAr5, hExt05A, hCons05,
                      hBoth, hFail⟩
                    fjoin_vars (inv := fun eq mJ =>
                      ∃ (stJ : PoolState) (arJ : ArenaState) (dDead : BitVec 64 → Prop),
                        (eq = 0#64 ∨ eq = 1#64) ∧ stJ.Wf ∧ st.Extends stJ ∧ arJ.Wf ∧
                        ar0.Extends arJ ∧ ar0.Conserves arJ (fun _ => False) dDead ∧
                        (eq = 1#64 → (if isIm = 0#64 then zx.1 = zy.1 else zx.2 = zy.2)) ∧
                        (QqbarCtxPtrs ctx polyPtr arbPtr poolPtr arenaPtr stJ arJ scrPtr scrCap ⋆
                         QqbarCmpPairDom stJ xPtr yPtr Px Py zx zy dX dY ⋆
                         MemDom dDead ⋆ MemDom ar.retired ⋆ R) mJ)
                    · rintro hInv; wp_unfold; exact hJ _ _ hInv
                    · fbranch hok1Nz hok1Z
                      · have hok1Eq : ok1 = 1#64 := hok101.resolve_left hok1Nz
                        fbranch hok2Nz hok2Z
                        · have hok2Eq : ok2 = 1#64 := hok201.resolve_left hok2Nz
                          obtain ⟨Pt2, Pt3, hm9⟩ := hBoth hok1Eq hok2Eq
                          obtain ⟨hne23, hCmp23⟩ := qqbarCmpPairDom_disj (by framecalc using hm9 :
                            (WithDom (QqbarIsoAt st5 (t + 208#64) Pt2 _) d2' ⋆
                              WithDom (QqbarIsoAt st5 (t + 312#64) Pt3 _) d3' ⋆ _) m9)
                          wp_unfold; refine wp_call_spec hEq ?_; dsimp only [vals, Arg.val]
                          refine ⟨polyPtr, arbPtr, poolPtr, arenaPtr, scrPtr, scrCap, st5, ar5,
                            Pt2, Pt3, _, _, d2', d3', _, hwf5, hwfAr5, by framecalc using hCmp23,
                            fun eqr st6 m10 heq01 hwf6 hExt56 hEqSound hm10 => ?_⟩
                          dsimp only; wp_unfold
                          have hm10' := q_cmpPairDom_to_disj hne23 (by framecalc using hm10 :
                            (QqbarCmpPairDom st6 (t + 208#64) (t + 312#64)
                              Pt2 Pt3 _ _ d2' d3' ⋆ _) m10)
                          have hmd := q_memDom_of_4 (by framecalc using hm10' :
                            (WithDom (QqbarIsoAt st5 t Pt0 _) d0' ⋆
                             WithDom (QqbarIsoAt st5 (t + 104#64) Pt1 _) d1' ⋆
                             WithDom (QqbarIsoAt st6 (t + 208#64) Pt2 _) d2' ⋆
                             WithDom (QqbarIsoAt st6 (t + 312#64) Pt3 _) d3' ⋆ _) m10)
                          have hPair6 := sep_mono
                            (P' := QqbarCmpPairDom st6 xPtr yPtr Px Py zx zy dX dY)
                            (fun _ h => QqbarCmpPairDom.mono hExt56 h)
                            (by framecalc using hmd :
                              (QqbarCmpPairDom st5 xPtr yPtr Px Py zx zy dX dY ⋆ _) m10)
                          exact hJ eqr m10 ⟨st6, ar5, fun k => d0' k ∨ d1' k ∨ d2' k ∨ d3' k,
                            heq01, hwf6, PoolState.Extends.trans hExt05S hExt56,
                            hwfAr5, hExt05A, hCons05,
                            fun h1 => q_part_equal_from_sum_diff isIm (hEqSound h1),
                            by framecalc using hPair6⟩
                        · wp_unfold
                          exact hJ 0#64 m9 ⟨st5, ar5, fun k => d0' k ∨ d1' k ∨ d2' k ∨ d3' k,
                            Or.inl rfl, hwf5, hExt05S, hwfAr5, hExt05A, hCons05,
                            fun h => absurd h (by decide), hFail (Or.inr hok2Z)⟩
                      · wp_unfold
                        exact hJ 0#64 m9 ⟨st5, ar5, fun k => d0' k ∨ d1' k ∨ d2' k ∨ d3' k,
                          Or.inl rfl, hwf5, hExt05S, hwfAr5, hExt05A, hCons05,
                          fun h => absurd h (by decide), hFail (Or.inl hok1Z)⟩
                  · have hBothCase : ∃ (P2 : Mem 64 → Prop),
                        (ok1 = 1#64 → ∃ Pt2 : FmpzPoly,
                          P2 = QqbarIsoAt st4 (t + 208#64) Pt2
                            (if isIm = 0#64 then CComplex.cAdd zx (zx.1, -zx.2)
                             else CComplex.cSub zx (zx.1, -zx.2))) ∧
                        (QqbarCtxPtrs ctx polyPtr arbPtr poolPtr arenaPtr st4 ar4 scrPtr scrCap ⋆
                         QqbarCmpPairDom st4 xPtr yPtr Px Py zx zy dX dY ⋆
                         WithDom (QqbarIsoAt st4 t Pt0 (zx.1, -zx.2)) d0' ⋆
                         WithDom (QqbarIsoAt st4 (t + 104#64) Pt1 (zy.1, -zy.2)) d1' ⋆
                         WithDom P2 d2' ⋆
                         WithDom (QqbarSlot (t + 312#64)) (inRange (t + 312#64) 104) ⋆
                         MemDom ar.retired ⋆ R) m8 := by
                      rcases hok101 with rfl | rfl
                      · exact ⟨QqbarSlot (t + 208#64), fun h => absurd h (by decide), h0K rfl⟩
                      · obtain ⟨Pt2, hm8⟩ := h1K rfl
                        exact ⟨QqbarIsoAt st4 (t + 208#64) Pt2 _, fun _ => ⟨Pt2, rfl⟩, hm8⟩
                    obtain ⟨P2, hP2Eq, hm8⟩ := hBothCase
                    fbranch hisImZ hisImNz
                    · subst hisImZ; wp_unfold
                      refine q_part_binop_y hAdd hwf4 hExt04S hwfAr4 hExt04A hCons04
                        (by simpa using hP2Eq) (by framecalc using hm8)
                        (fun ok2 st5 ar5 d3' m9 h01 hwf5 hExt05S hwfAr5 hExt05A hCons05 hB hF => ?_)
                      wp_unfold
                      exact hJ ok2 m9 ⟨st5, ar5, d3', h01, hwf5, hExt05S, hwfAr5, hExt05A, hCons05,
                        fun h1 h2 => by
                          obtain ⟨p2, p3, hm9⟩ := hB h1 h2; exact ⟨p2, p3, by framecalc using hm9⟩,
                        fun h0 => by have hm9 := hF h0; framecalc using hm9⟩
                    · wp_unfold
                      have hneIm : isIm ≠ 0#64 := hisImNz
                      refine q_part_binop_y hSub hwf4 hExt04S hwfAr4 hExt04A hCons04
                        (by simpa [hneIm] using hP2Eq) (by framecalc using hm8)
                        (fun ok2 st5 ar5 d3' m9 h01 hwf5 hExt05S hwfAr5 hExt05A hCons05 hB hF => ?_)
                      wp_unfold
                      exact hJ ok2 m9 ⟨st5, ar5, d3', h01, hwf5, hExt05S, hwfAr5, hExt05A, hCons05,
                        fun h1 h2 => by
                          obtain ⟨p2, p3, hm9⟩ := hB h1 h2
                          exact ⟨p2, p3, by simp only [hneIm, ↓reduceIte]; framecalc using hm9⟩,
                        fun h0 => by have hm9 := hF h0; framecalc using hm9⟩
                · fbranch hisImZ hisImNz
                  · subst hisImZ; wp_unfold
                    refine q_part_binop_x hAdd hwf3 hExt03S hwfAr3 hExt03A hCons03
                      (by framecalc using ht0m)
                      (fun ok1 st4 ar4 d2' m8 h01 hwf4 hExt04S hwfAr4 hExt04A hCons04 h1K h0K => ?_)
                    wp_unfold
                    exact hJ ok1 m8 ⟨st4, ar4, d2', h01, hwf4, hExt04S, hwfAr4, hExt04A, hCons04,
                      fun h1 => by obtain ⟨p2, hm8⟩ := h1K h1; exact ⟨p2, by framecalc using hm8⟩,
                      fun h0 => by have hm8 := h0K h0; framecalc using hm8⟩
                  · wp_unfold
                    have hneIm : isIm ≠ 0#64 := hisImNz
                    refine q_part_binop_x hSub hwf3 hExt03S hwfAr3 hExt03A hCons03
                      (by framecalc using ht0m)
                      (fun ok1 st4 ar4 d2' m8 h01 hwf4 hExt04S hwfAr4 hExt04A hCons04 h1K h0K => ?_)
                    wp_unfold
                    exact hJ ok1 m8 ⟨st4, ar4, d2', h01, hwf4, hExt04S, hwfAr4, hExt04A, hCons04,
                      fun h1 => by
                        obtain ⟨p2, hm8⟩ := h1K h1
                        exact ⟨p2, by simp only [hneIm, ↓reduceIte]; framecalc using hm8⟩,
                      fun h0 => by have hm8 := h0K h0; framecalc using hm8⟩
              · exact absurd hc2Fail (by decide)
            · subst h0; dsimp only
              have hExt03S := PoolState.Extends.trans hExt2 hExt23
              have hExt03A := ArenaState.Extends.trans hExt02 hExt23A
              have hCons03 := ArenaState.Conserves.trans hExt02 hExt23A hwfAr3 hCons02
                (ArenaState.Conserves.or_left (ArenaState.Conserves.or_right hCons23))
              have hm7' := q_unaryFail_disj ht1NeY (by framecalc using hm7 :
                (QqbarUnaryDomFail st3 (t + 104#64) yPtr Py zy d1'
                  (if xPtr = yPtr then dX else dY) ⋆ _) m7)
              have hPair3 := q_cmpPair_repack_y hExt23 hxyEq (by framecalc using hm7' :
                (WithDom (QqbarIsoAt st3 yPtr Py zy) (if xPtr = yPtr then dX else dY) ⋆
                  QqbarUnaryDomRest st2 yPtr xPtr Px zx dX ⋆ _) m7)
              fbranch hc2Ok hc2Fail
              · exact absurd hc2Ok (by decide)
              · wp_unfold
                have hmd := q_memDom_of_4 (by framecalc using hPair3 :
                  (WithDom (QqbarIsoAt st2 t Pt0 _) d0' ⋆
                   WithDom (QqbarSlot (t + 104#64)) d1' ⋆
                   WithDom (QqbarSlot (t + 208#64)) (inRange (t + 208#64) 104) ⋆
                   WithDom (QqbarSlot (t + 312#64)) (inRange (t + 312#64) 104) ⋆ _) m7)
                exact hJ 0#64 m7 ⟨st3, ar3, _, Or.inl rfl, hwf3, hExt03S, hwfAr3, hExt03A, hCons03,
                  fun h => absurd h (by decide), by framecalc using hmd⟩
          · exact absurd hc1Fail (by decide)
        · subst h0; dsimp only
          have hExt02 := ArenaState.Extends.trans hExt01 hExt12
          have hCons02 := ArenaState.Conserves.trans hExt01 hExt12 hwfAr2 hCons01
            (ArenaState.Conserves.or_right hCons12)
          have hm6' := q_unaryFail_disj htNeX (by framecalc using hm6 :
            (QqbarUnaryDomFail st2 t xPtr Px zx d0' dX ⋆ _) m6)
          have hr6 := sep_mono (P' := QqbarUnaryDomRest st2 xPtr yPtr Py zy dY)
            (fun _ h => QqbarUnaryDomRest.mono hExt2 h)
            (by framecalc using hm6' : (QqbarUnaryDomRest st xPtr yPtr Py zy dY ⋆ _) m6)
          have hPair2 := q_cmpPair_pack_x hxyEq (by framecalc using hr6 :
            (WithDom (QqbarIsoAt st2 xPtr Px zx) dX ⋆
              QqbarUnaryDomRest st2 xPtr yPtr Py zy dY ⋆ _) m6)
          fbranch hc1Ok hc1Fail
          · exact absurd hc1Ok (by decide)
          · wp_unfold
            have hmd := q_memDom_of_4 (by framecalc using hPair2 :
              (WithDom (QqbarSlot t) d0' ⋆
               WithDom (QqbarSlot (t + 104#64)) (inRange (t + 104#64) 104) ⋆
               WithDom (QqbarSlot (t + 208#64)) (inRange (t + 208#64) 104) ⋆
               WithDom (QqbarSlot (t + 312#64)) (inRange (t + 312#64) 104) ⋆ _) m6)
            exact hJ 0#64 m6 ⟨st2, ar2, _, Or.inl rfl, hwf2, hExt2, hwfAr2, hExt02, hCons02,
              fun h => absurd h (by decide), by framecalc using hmd⟩
    · rcases htRes with ⟨_, hm1⟩ | ⟨_, hne, _⟩
      · wp_unfold
        have hctx0 := qqbarCtxPtrs_pack hcap58 hscrPos hscrFit (by framecalc using hm1 :
          (cell64 ctx polyPtr ⋆ cell64 (ctx + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
            cell64 (polyPtr + 8#64) arenaPtr ⋆ cell64 arbPtr poolPtr ⋆
            cell64 (arbPtr + 8#64) scrPtr ⋆ cell64 (arbPtr + 16#64) (BitVec.ofNat 64 scrCap) ⋆
            BiPool.At poolPtr st ⋆ FlintArenaAt arenaPtr ar0 ⋆ region scrPtr scrCap ⋆ _) m1)
        have hmd0 : (MemDom (fun _ => False) ⋆
            (QqbarCtxPtrs ctx polyPtr arbPtr poolPtr arenaPtr st ar0 scrPtr scrCap ⋆
             QqbarCmpPairDom st xPtr yPtr Px Py zx zy dX dY ⋆ MemDom ar.retired ⋆ R)) m1 := by
          rw [memDom_empty]; framecalc using hctx0
        exact hJ 0#64 m1 ⟨st, ar0, fun _ => False, Or.inl rfl, hwfSt, PoolState.Extends.refl st,
          hwf0, ArenaState.Extends.refl ar0, ArenaState.Conserves.refl ar0 (fun _ => False),
          fun h => absurd h (by decide), by framecalc using hmd0⟩
      · exact absurd ht0 hne

/-! ## 73–75. `qqbar_cmp_part_wp`, `qqbar_cmp_re_wp`, & `qqbar_cmp_im_wp` -/

theorem qqbar_cmp_part_wp (Γ : Env)
    (hArbLt : Γ.Has "arb_lt" arbLtFullSpec)
    (hArbGt : Γ.Has "arb_gt" arbGtFullSpec)
    (hIsReal : Γ.Has "qqbar_is_real" qqbarIsRealFullSpec)
    (hEqual : Γ.Has "qqbar_equal" qqbarEqualFullSpec)
    (hScrAlloc : Γ.Has "arb_ctx_alloc" arbCtxAllocSpec)
    (hAcbSet : Γ.Has "acb_set" acbSetFullSpec)
    (hRefine : Γ.Has "qqbar_refine_enclosure" qqbarRefineEnclosureFullSpec)
    (hPartEq : Γ.Has "qqbar_part_equal_exact" qqbarPartEqualExactSpec) :
    ∀ xs m Q X, qqbarCmpPartSpec xs m Q X →
      Func.wp Γ qqbar_cmp_part.body xs m Q X := by
  rintro ⟨ctx, xPtr, yPtr, isIm, ⟨⟩⟩ m Q X
    ⟨polyPtr, arbPtr, poolPtr, arenaPtr, scrPtr, scrCap, st, ar, Px, Py, zx, zy, dX, dY, R,
     hwfSt, hwfAr, hm, hQ⟩
  dsimp only [Func.wp, qqbar_cmp_part, qqbar_cmp_part_body]
  let off : BitVec 64 := if isIm = 0#64 then 24#64 else 64#64
  let px : CReal := if isIm = 0#64 then zx.1 else zx.2
  let py : CReal := if isIm = 0#64 then zy.1 else zy.2
  obtain ⟨hcap58, hscrPos, hscrFit, hu0⟩ := qqbarCtxPtrs_unpack (by framecalc using hm :
    (QqbarCtxPtrs ctx polyPtr arbPtr poolPtr arenaPtr st ar scrPtr scrCap ⋆ _) m)
  have hldArb : loadVal m i64 (ctx + 8#64) = some arbPtr := loadVal_cell64 (by framecalc using hu0)
  wp_unfold; refine ⟨arbPtr, hldArb, ?_⟩
  fjoin_vars (inv := fun ax mA => ax = xPtr + off ∧ m = mA)
  · rintro ⟨rfl, rfl⟩
    fjoin_vars (inv := fun ay mB => ay = yPtr + off ∧ m = mB)
    · rintro ⟨rfl, rfl⟩
      -- Fast path 1: `arb_lt(ac, ax, ay)`
      obtain ⟨vx, vy, Rest, hvx, hvy, hPairArb, hRepackArb⟩ :=
        q_cmpPair_part_arbCmpPair isIm (by framecalc using hm :
          (QqbarCmpPairDom st xPtr yPtr Px Py zx zy dX dY ⋆
            (QqbarCtxPtrs ctx polyPtr arbPtr poolPtr arenaPtr st ar scrPtr scrCap ⋆ R)) m)
      have hArbCtx := qqbarCtxPtrs_to_arbCtx (by framecalc using hPairArb :
        (QqbarCtxPtrs ctx polyPtr arbPtr poolPtr arenaPtr st ar scrPtr scrCap ⋆ _) m)
      refine wp_call_spec hArbLt ?_; dsimp only [vals, Arg.val]
      refine ⟨poolPtr, scrPtr, st, scrCap, vx, vy, _, hwfSt, by framecalc using hArbCtx,
        fun rcLt st1 m1 hrcLt hwf1 hExt1 hLtSound hm1 => ?_⟩
      dsimp only
      have hBack1 := hRepackArb st1 _ m1 hExt1 (by
        have hc := qqbarCtxPtrs_of_arbCtx (by framecalc using hm1 :
          (ArbCtxPtrs arbPtr poolPtr st1 scrPtr scrCap ⋆ _) m1)
        framecalc using hc)
      fbranch hltNz hltZ
      · wp_unfold
        have h1eq : rcLt = 1#64 := hrcLt.resolve_left hltNz
        exact hQ (BitVec.ofInt 64 (-1)) st1 m1 (Or.inl rfl) hwf1 hExt1
          (fun _ => hLtSound h1eq px py hvx hvy) (fun h => absurd h (by decide))
          (by framecalc using hBack1)
      · -- Fast path 2: `arb_gt(ac, ax, ay)`
        obtain ⟨vx2, vy2, Rest2, hvx2, hvy2, hPairArb2, hRepackArb2⟩ :=
          q_cmpPair_part_arbCmpPair isIm (by framecalc using hBack1 :
            (QqbarCmpPairDom st1 xPtr yPtr Px Py zx zy dX dY ⋆
              (QqbarCtxPtrs ctx polyPtr arbPtr poolPtr arenaPtr st1 ar scrPtr scrCap ⋆ R)) m1)
        have hArbCtx2 := qqbarCtxPtrs_to_arbCtx (by framecalc using hPairArb2 :
          (QqbarCtxPtrs ctx polyPtr arbPtr poolPtr arenaPtr st1 ar scrPtr scrCap ⋆ _) m1)
        refine wp_call_spec hArbGt ?_; dsimp only [vals, Arg.val]
        refine ⟨poolPtr, scrPtr, st1, scrCap, vx2, vy2, _, hwf1, by framecalc using hArbCtx2,
          fun rcGt st2 m2 hrcGt hwf2 hExt12 hGtSound hm2 => ?_⟩
        dsimp only
        have hExt02 := PoolState.Extends.trans hExt1 hExt12
        have hBack2 := hRepackArb2 st2 _ m2 hExt12 (by
          have hc := qqbarCtxPtrs_of_arbCtx (by framecalc using hm2 :
            (ArbCtxPtrs arbPtr poolPtr st2 scrPtr scrCap ⋆ _) m2)
          framecalc using hc)
        fbranch hgtNz hgtZ
        · wp_unfold
          have h1eq : rcGt = 1#64 := hrcGt.resolve_left hgtNz
          exact hQ 1#64 st2 m2 (Or.inr (Or.inr rfl)) hwf2 hExt02
            (fun h => absurd h (by decide)) (fun _ => hGtSound h1eq px py hvx2 hvy2)
            (by framecalc using hBack2)
        · -- Fast path 3: both real when comparing imaginary parts
          refine wp_join0 (fun m3 =>
            ∃ st3 : PoolState, st3.Wf ∧ st.Extends st3 ∧
              (QqbarCtxPtrs ctx polyPtr arbPtr poolPtr arenaPtr st3 ar scrPtr scrCap ⋆
               QqbarCmpPairDom st3 xPtr yPtr Px Py zx zy dX dY ⋆ R) m3)
            (fun _ m3 ⟨st3, hwf3, hExt03, hm3⟩ => ?_) (fun _ hJ => ?_)
          · -- Fast path 4: `if (qqbar_equal(ctx, x, y) != 0) return 0`
            wp_unfold; refine wp_call_spec hEqual ?_; dsimp only [vals, Arg.val]
            refine ⟨polyPtr, arbPtr, poolPtr, arenaPtr, scrPtr, scrCap, st3, ar,
              Px, Py, zx, zy, dX, dY, R, hwf3, hwfAr, hm3,
              fun rcEq st4 m4 _ hwf4 hExt34 _ hm4 => ?_⟩
            dsimp only
            have hExt04 := PoolState.Extends.trans hExt03 hExt34
            fbranch heqNz heqZ
            · wp_unfold
              exact hQ 0#64 st4 m4 (Or.inr (Or.inl rfl)) hwf4 hExt04
                (fun h => absurd h (by decide)) (fun h => absurd h (by decide)) hm4
            · -- Refinement loop on scratch `zw[2]` (160 B)
              obtain ⟨_, _, _, hu4⟩ := qqbarCtxPtrs_unpack (by framecalc using hm4 :
                (QqbarCtxPtrs ctx polyPtr arbPtr poolPtr arenaPtr st4 ar scrPtr scrCap ⋆ _) m4)
              have hldS0 : loadVal m4 i64 (arbPtr + 8#64) = some scrPtr :=
                loadVal_cell64 (by framecalc using hu4)
              have hldC0 : loadVal m4 i64 (arbPtr + 16#64) = some (BitVec.ofNat 64 scrCap) :=
                loadVal_cell64 (by framecalc using hu4)
              wp_unfold; refine ⟨scrPtr, hldS0, BitVec.ofNat 64 scrCap, hldC0, ?_⟩
              refine wp_call_spec hScrAlloc ?_; dsimp only [vals, Arg.val]
              refine ⟨poolPtr, scrPtr, scrCap, _, hcap58, hscrPos, hscrFit,
                by framecalc using hu4, fun zw m5 hzwRes => ?_⟩
              dsimp only
              wp_unfold
              fjoin_vars (inv := fun cmp mF =>
                ∃ (stF : PoolState) (used : Nat),
                  (cmp = BitVec.ofInt 64 (-1) ∨ cmp = 0#64 ∨ cmp = 1#64) ∧
                  used ≤ scrCap ∧ stF.Wf ∧ st.Extends stF ∧
                  (cmp = BitVec.ofInt 64 (-1) → px < py) ∧
                  (cmp = 1#64 → py < px) ∧
                  (QqbarCtxPtrs ctx polyPtr arbPtr poolPtr arenaPtr stF ar
                    (scrPtr + BitVec.ofNat 64 used) (scrCap - used) ⋆
                   region scrPtr used ⋆
                   QqbarCmpPairDom stF xPtr yPtr Px Py zx zy dX dY ⋆ R) mF)
              · rintro ⟨stF, used, hcmp, husedLe, hwfF, hExtF, hltS, hgtS, hmF⟩
                have hArbF := qqbarCtxPtrs_to_arbCtx (by framecalc using hmF :
                  (QqbarCtxPtrs ctx polyPtr arbPtr poolPtr arenaPtr stF ar
                    (scrPtr + BitVec.ofNat 64 used) (scrCap - used) ⋆ _) mF)
                obtain ⟨hok1, hok2, hmRest⟩ :=
                  arbCtxPtrs_restore_region hcap58 hscrPos hscrFit husedLe
                  (by framecalc using hArbF :
                    (ArbCtxPtrs arbPtr poolPtr stF (scrPtr + BitVec.ofNat 64 used) (scrCap - used) ⋆
                      region scrPtr used ⋆ _) mF)
                wp_unfold; refine ⟨hok1, hok2, ?_⟩
                have hctxF := qqbarCtxPtrs_of_arbCtx (by framecalc using hmRest :
                  (ArbCtxPtrs arbPtr poolPtr stF scrPtr scrCap ⋆
                    (cell64 ctx polyPtr ⋆ cell64 (ctx + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
                     cell64 (polyPtr + 8#64) arenaPtr ⋆ FlintArenaAt arenaPtr ar ⋆
                     (QqbarCmpPairDom stF xPtr yPtr Px Py zx zy dX dY ⋆ R)))
                    (storeMem (storeMem mF i64 (arbPtr + 8#64) scrPtr) i64 (arbPtr + 16#64)
                      (BitVec.ofNat 64 scrCap)))
                exact hQ cmp stF _ hcmp hwfF hExtF hltS hgtS (by framecalc using hctxF)
              · fbranch hzwNz hzwZ
                · rcases hzwRes with ⟨h0, _⟩ | ⟨hzwEq, _, h160Le, hm5⟩
                  · exact absurd h0 hzwNz
                  have hal160 :
                      (((if (2#64 * 80#64 : BitVec 64).toNat = 0 then 8
                         else (2#64 * 80#64 : BitVec 64).toNat) + 7) / 8) * 8 = 160 := by decide
                  rw [show (2 : BitVec 64) * 80 = 2#64 * 80#64 from rfl, hal160] at h160Le hm5
                  have hsub := arbCtxPtrs_sub_bounds hcap58 hscrPos hscrFit h160Le
                  have hsl1 := q_region160_to_acbSlots2
                    (by rw [hzwEq]; framecalc using hm5 : (region zw 160 ⋆ _) m5)
                  -- `acb_set(zw, &x->enclosure)` & `acb_set(zw + 1, &y->enclosure)`
                  wp_unfold
                  refine q_acbSet_cmpPair_x hAcbSet hwf4 (by framecalc using hsl1)
                    (fun encX m6 hconX huniqX hm6 => ?_)
                  wp_unfold
                  refine q_acbSet_cmpPair_y hAcbSet hwf4 (by framecalc using hm6)
                    (fun encY m7 hconY huniqY hm7 => ?_)
                  have hctx7 := qqbarCtxPtrs_pack hsub.1 hsub.2.1 hsub.2.2 (by framecalc using hm7 :
                    (cell64 ctx polyPtr ⋆ cell64 (ctx + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
                      cell64 (polyPtr + 8#64) arenaPtr ⋆ cell64 arbPtr poolPtr ⋆
                      cell64 (arbPtr + 8#64) (scrPtr + 160#64) ⋆
                      cell64 (arbPtr + 16#64) (BitVec.ofNat 64 (scrCap - 160)) ⋆
                      BiPool.At poolPtr st4 ⋆ FlintArenaAt arenaPtr ar ⋆
                      region (scrPtr + 160#64) (scrCap - 160) ⋆ _) m7)
                  have hMergeSlots : ∀ (stF : PoolState) (mF : Mem 64),
                      (QqbarCtxPtrs ctx polyPtr arbPtr poolPtr arenaPtr stF ar
                        (scrPtr + 160#64) (scrCap - 160) ⋆
                       QqbarCmpPairDom stF xPtr yPtr Px Py zx zy dX dY ⋆
                       AcbSlot zw ⋆ AcbSlot (zw + 80#64) ⋆ R) mF →
                      (QqbarCtxPtrs ctx polyPtr arbPtr poolPtr arenaPtr stF ar
                        (scrPtr + BitVec.ofNat 64 160) (scrCap - 160) ⋆
                       region scrPtr 160 ⋆
                       QqbarCmpPairDom stF xPtr yPtr Px Py zx zy dX dY ⋆ R) mF := by
                    intro stF mF hmF
                    have hr160 := q_acbSlots2_to_region160 (by framecalc using hmF :
                      (AcbSlot zw ⋆ AcbSlot (zw + 80#64) ⋆ _) mF)
                    rw [hzwEq] at hr160; framecalc using hr160
                  -- Inner loop-break join (3 vars: cmp, checked_eq, prec)
                  fjoin_vars (inv := fun cmp _ _ mBrk =>
                    ∃ stF : PoolState,
                      (cmp = BitVec.ofInt 64 (-1) ∨ cmp = 0#64 ∨ cmp = 1#64) ∧
                      stF.Wf ∧ st.Extends stF ∧
                      (cmp = BitVec.ofInt 64 (-1) → px < py) ∧
                      (cmp = 1#64 → py < px) ∧
                      (QqbarCtxPtrs ctx polyPtr arbPtr poolPtr arenaPtr stF ar
                        (scrPtr + 160#64) (scrCap - 160) ⋆
                       QqbarCmpPairDom stF xPtr yPtr Px Py zx zy dX dY ⋆
                       AcbSlot zw ⋆ AcbSlot (zw + 80#64) ⋆ R) mBrk)
                  · rintro ⟨stF, hcmp, hwfF, hExtF, hltS, hgtS, hmBrk⟩
                    wp_unfold
                    exact hJ _ _ ⟨stF, 160, hcmp, h160Le, hwfF, hExtF, hltS, hgtS,
                      hMergeSlots stF _ hmBrk⟩
                  · -- While loop: `while (prec <= 4096)` (2 vars: checked_eq, prec)
                    have hBrk := hJ
                    fwhile_vars (μ := fun _ prec => 4097 - prec.toNat)
                      (inv := fun checkedEq prec mL =>
                        ∃ (stL : PoolState) (vw0 vw1 : AcbVal),
                          1 ≤ prec.toNat ∧ stL.Wf ∧ st.Extends stL ∧
                          vw0.contains zx ∧
                          (∀ u : CComplex, vw0.contains u → evalZPolyC Px u = (0, 0) → u = zx) ∧
                          vw1.contains zy ∧
                          (∀ u : CComplex, vw1.contains u → evalZPolyC Py u = (0, 0) → u = zy) ∧
                          (QqbarCtxPtrs ctx polyPtr arbPtr poolPtr arenaPtr stL ar
                            (scrPtr + 160#64) (scrCap - 160) ⋆
                           QqbarCmpPairDom stL xPtr yPtr Px Py zx zy dX dY ⋆
                           AcbAt stL zw vw0 ⋆ AcbAt stL (zw + 80#64) vw1 ⋆ R) mL)
                    · rintro ⟨stL, vw0, vw1, hprecPos, hwfL, hExtL,
                        hcon0, huniq0, hcon1, huniq1, hmL⟩
                      fbranch hprecLe hprecGt
                      · have hprecNat : prec.toNat ≤ 4096 := hprecLe
                        have hAC0 := qqbarCtxPtrs_to_arbCtx (by framecalc using hmL :
                          (QqbarCtxPtrs ctx polyPtr arbPtr poolPtr arenaPtr stL ar
                            (scrPtr + 160#64) (scrCap - 160) ⋆ _) mL)
                        refine q_refine_cmpPair_x hRefine hwfL hcon0 huniq0
                          (by framecalc using hAC0) (fun rc1 stA vw0' mA _ hwfA hExtLA =>
                            ⟨fun h1 hc0' hu0' hmA => ?_, fun h0 hmA => ?_⟩)
                        · subst h1; dsimp only
                          have hExt0A := PoolState.Extends.trans hExtL hExtLA
                          have hw1A := sep_mono (P' := AcbAt stA (zw + 80#64) vw1)
                            (fun _ h => q_acbAt_mono hExtLA h)
                            (by framecalc using hmA : (AcbAt stL (zw + 80#64) vw1 ⋆ _) mA)
                          fbranch hr1Fail hr1Ok
                          · exact absurd hr1Fail (by decide)
                          · wp_unfold
                            refine q_refine_cmpPair_y hRefine hwfA hcon1 huniq1
                              (by framecalc using hw1A) (fun rc2 stB vw1' mB _ hwfB hExtAB =>
                                ⟨fun h1 hc1' hu1' hmB => ?_, fun h0 hmB => ?_⟩)
                            · subst h1; dsimp only
                              have hExt0B := PoolState.Extends.trans hExt0A hExtAB
                              have hw0B := sep_mono (P' := AcbAt stB zw vw0')
                                (fun _ h => q_acbAt_mono hExtAB h)
                                (by framecalc using hmB : (AcbAt stA zw vw0' ⋆ _) mB)
                              fbranch hr2Fail hr2Ok
                              · exact absurd hr2Fail (by decide)
                              · let poff : BitVec 64 := if isIm = 0#64 then 0#64 else 40#64
                                fjoin_vars (inv := fun pxPtr mP1 => pxPtr = zw + poff ∧ mB = mP1)
                                · rintro ⟨rfl, rfl⟩
                                  fjoin_vars (inv := fun pyPtr mP2 =>
                                      pyPtr = (zw + 80#64) + poff ∧ mB = mP2)
                                  · rintro ⟨rfl, rfl⟩
                                    let sP := scrPtr + 160#64
                                    let sC := scrCap - 160
                                    obtain ⟨vp0, vp1, Rzw, hvp0, hvp1, hCmpZ, hRepZ⟩ :=
                                      q_zw_part_arbCmpPair isIm hc0' hc1' (by framecalc using hw0B :
                                        (AcbAt stB zw vw0' ⋆ AcbAt stB (zw + 80#64) vw1' ⋆
                                          (ArbCtxPtrs arbPtr poolPtr stB sP sC ⋆
                                           QqbarCmpPairDom stB xPtr yPtr Px Py zx zy dX dY ⋆
                                           cell64 ctx polyPtr ⋆ cell64 (ctx + 8#64) arbPtr ⋆
                                           cell64 polyPtr poolPtr ⋆
                                           cell64 (polyPtr + 8#64) arenaPtr ⋆
                                           FlintArenaAt arenaPtr ar ⋆ R)) mB)
                                    refine wp_call_spec hArbLt ?_; dsimp only [vals, Arg.val]
                                    refine ⟨poolPtr, sP, stB, sC, vp0, vp1, _, hwfB,
                                      by framecalc using hCmpZ,
                                      fun rcLtL stC mC hrcLtL hwfC hExtBC hLtSL hmC => ?_⟩
                                    dsimp only
                                    have hExt0C := PoolState.Extends.trans hExt0B hExtBC
                                    fbranch hltLNz hltLZ
                                    · wp_unfold
                                      have h1eq : rcLtL = 1#64 := hrcLtL.resolve_left hltLNz
                                      have hBackC := hRepZ stC _ mC hExtBC (by framecalc using hmC)
                                      have hPairC := sep_mono
                                        (P' := QqbarCmpPairDom stC xPtr yPtr Px Py zx zy dX dY)
                                        (fun _ h => QqbarCmpPairDom.mono hExtBC h)
                                        (by framecalc using hBackC :
                                          (QqbarCmpPairDom stB xPtr yPtr Px Py zx zy dX dY ⋆ _) mC)
                                      have hctxC := qqbarCtxPtrs_of_arbCtx
                                        (by framecalc using hPairC :
                                          (ArbCtxPtrs arbPtr poolPtr stC sP sC ⋆ _) mC)
                                      have hslC := q_acbAt2_to_slots
                                        (by framecalc using hctxC :
                                          (AcbAt stC zw vw0' ⋆ AcbAt stC (zw + 80#64) vw1' ⋆ _) mC)
                                      exact hJ (BitVec.ofInt 64 (-1)) checkedEq prec mC
                                        ⟨stC, Or.inl rfl, hwfC, hExt0C,
                                         fun _ => hLtSL h1eq px py hvp0 hvp1,
                                         fun h => absurd h (by decide), by framecalc using hslC⟩
                                    · refine wp_call_spec hArbGt ?_; dsimp only [vals, Arg.val]
                                      refine ⟨poolPtr, sP, stC, sC, vp0, vp1, _, hwfC,
                                        by framecalc using hmC,
                                        fun rcGtL stD mD hrcGtL hwfD hExtCD hGtSL hmD => ?_⟩
                                      dsimp only
                                      have hExtBD := PoolState.Extends.trans hExtBC hExtCD
                                      have hExt0D := PoolState.Extends.trans hExt0C hExtCD
                                      have hBackD := hRepZ stD _ mD hExtBD (by framecalc using hmD)
                                      have hPairD := sep_mono
                                        (P' := QqbarCmpPairDom stD xPtr yPtr Px Py zx zy dX dY)
                                        (fun _ h => QqbarCmpPairDom.mono hExtBD h)
                                        (by framecalc using hBackD :
                                          (QqbarCmpPairDom stB xPtr yPtr Px Py zx zy dX dY ⋆ _) mD)
                                      have hctxD := qqbarCtxPtrs_of_arbCtx
                                        (by framecalc using hPairD :
                                          (ArbCtxPtrs arbPtr poolPtr stD sP sC ⋆ _) mD)
                                      fbranch hgtLNz hgtLZ
                                      · wp_unfold
                                        have h1eq : rcGtL = 1#64 := hrcGtL.resolve_left hgtLNz
                                        have hslD := q_acbAt2_to_slots
                                          (by framecalc using hctxD :
                                            (AcbAt stD zw vw0' ⋆
                                              AcbAt stD (zw + 80#64) vw1' ⋆ _) mD)
                                        exact hJ 1#64 checkedEq prec mD
                                          ⟨stD, Or.inr (Or.inr rfl), hwfD, hExt0D,
                                           fun h => absurd h (by decide),
                                           fun _ => hGtSL h1eq px py hvp0 hvp1,
                                           by framecalc using hslD⟩
                                      · let LoopState (stS : PoolState) (mS : Mem 64) : Prop :=
                                          stS.Wf ∧ st.Extends stS ∧
                                          (QqbarCtxPtrs ctx polyPtr arbPtr poolPtr arenaPtr
                                            stS ar sP sC ⋆
                                           QqbarCmpPairDom stS xPtr yPtr Px Py zx zy dX dY ⋆
                                           AcbAt stS zw vw0' ⋆ AcbAt stS (zw + 80#64) vw1' ⋆ R) mS
                                        fjoin_vars (inv := fun _ _ mE => ∃ stE, LoopState stE mE)
                                        · rintro ⟨stE, hwfE, hExt0E, hmE⟩
                                          wp_unfold
                                          have h2p : (prec * 2#64).toNat = 2 * prec.toNat := by
                                            rw [BitVec.toNat_mul,
                                              show (2#64 : BitVec 64).toNat = 2 from rfl,
                                              Nat.mod_eq_of_lt (by omega)]; omega
                                          exact hBack _ (prec * 2#64) _ (by omega)
                                            ⟨stE, vw0', vw1', by omega, hwfE, hExt0E,
                                              hc0', hu0', hc1', hu1', hmE⟩
                                        · have hNext := hJ
                                          fbranch hchkZ hchkNz
                                          · fbranch hge256 hlt256
                                            · fjoin_vars (inv := fun _ mA => ∃ sA, LoopState sA mA)
                                              · rintro ⟨sA, hsA⟩
                                                wp_unfold; exact hNext _ 1#64 _ ⟨sA, hsA⟩
                                              · have hAfter := hJ
                                                refine wp_join0 (fun mC => ∃ sC, LoopState sC mC)
                                                  (fun _ mC ⟨stC, hwfC, hExt0C, hmC⟩ => ?_)
                                                  (fun _ hDoChk => ?_)
                                                · refine q_cmp_partEq_zw hPartEq hwfC hwfAr hmC
                                                    (fun rcPE stPE mPE _ hwfPE hExtCPE hmPE => ?_)
                                                  have hExt0PE :=
                                                    PoolState.Extends.trans hExt0C hExtCPE
                                                  fbranch hpeNz hpeZ
                                                  · wp_unfold
                                                    have hslP := q_acbAt2_to_slots
                                                      (by framecalc using hmPE :
                                                        (AcbAt stPE zw vw0' ⋆
                                                          AcbAt stPE (zw + 80#64) vw1' ⋆ _) mPE)
                                                    exact hBrk 0#64 1#64 prec mPE
                                                      ⟨stPE, Or.inr (Or.inl rfl), hwfPE, hExt0PE,
                                                       fun h => absurd h (by decide),
                                                       fun h => absurd h (by decide),
                                                       by framecalc using hslP⟩
                                                  · wp_unfold
                                                    exact hAfter _ mPE ⟨stPE, hwfPE, hExt0PE, hmPE⟩
                                                · fbranch himNz himZ
                                                  · wp_unfold; exact hDoChk mD
                                                      ⟨stD, hwfD, hExt0D, by framecalc using hctxD⟩
                                                  · refine q_cmp_isReal_x_zw hIsReal hwfD hwfAr
                                                      (by framecalc using hctxD)
                                                      (fun _ stRx mRx _ hwfRx hEx hmRx => ?_)
                                                    have hE := PoolState.Extends.trans hExt0D hEx
                                                    fbranch hrxZ hrxNz
                                                    · wp_unfold
                                                      exact hDoChk mRx ⟨stRx, hwfRx, hE, hmRx⟩
                                                    · refine q_cmp_isReal_y_zw hIsReal hwfRx hwfAr
                                                        hmRx (fun _ stRy mRy _ hwfRy hE2 hmRy => ?_)
                                                      have hEy := PoolState.Extends.trans hE hE2
                                                      fbranch hryZ hryNz
                                                      · wp_unfold
                                                        exact hDoChk mRy ⟨stRy, hwfRy, hEy, hmRy⟩
                                                      · wp_unfold
                                                        exact hAfter _ mRy ⟨stRy, hwfRy, hEy, hmRy⟩
                                            · wp_unfold; exact hNext _ checkedEq mD
                                                ⟨stD, hwfD, hExt0D, by framecalc using hctxD⟩
                                          · wp_unfold; exact hNext _ checkedEq mD
                                              ⟨stD, hwfD, hExt0D, by framecalc using hctxD⟩
                                  · fbranch himZ himNz
                                    · subst himZ; wp_unfold
                                      exact hJ (zw + 80#64) mB ⟨by simp [poff], rfl⟩
                                    · wp_unfold
                                      exact hJ ((zw + 80#64) + 40#64) mB
                                        ⟨by simp [poff, show isIm ≠ 0#64 from himNz], rfl⟩
                                · fbranch himZ himNz
                                  · subst himZ; wp_unfold
                                    exact hJ (zw + 0#64 * 80#64) mB ⟨by simp [poff], rfl⟩
                                  · wp_unfold
                                    exact hJ ((zw + 0#64 * 80#64) + 40#64) mB
                                      ⟨by simp [poff, show isIm ≠ 0#64 from himNz], rfl⟩
                            · subst h0; dsimp only
                              have hExt0B := PoolState.Extends.trans hExt0A hExtAB
                              fbranch hr2Fail hr2Ok
                              · wp_unfold
                                have hctxB := qqbarCtxPtrs_of_arbCtx (by framecalc using hmB :
                                  (ArbCtxPtrs arbPtr poolPtr stB
                                    (scrPtr + 160#64) (scrCap - 160) ⋆ _) mB)
                                have hsl0B := q_acbAt_to_slot_sep
                                  (by framecalc using hctxB : (AcbAt stA zw vw0' ⋆ _) mB)
                                exact hJ 0#64 checkedEq prec mB ⟨stB, Or.inr (Or.inl rfl), hwfB,
                                  hExt0B, fun h => absurd h (by decide),
                                  fun h => absurd h (by decide), by framecalc using hsl0B⟩
                              · exact absurd rfl hr2Ok
                        · subst h0; dsimp only
                          have hExt0A := PoolState.Extends.trans hExtL hExtLA
                          fbranch hr1Fail hr1Ok
                          · wp_unfold
                            have hctxA := qqbarCtxPtrs_of_arbCtx (by framecalc using hmA :
                              (ArbCtxPtrs arbPtr poolPtr stA
                                (scrPtr + 160#64) (scrCap - 160) ⋆ _) mA)
                            have hsl1A := q_acbAt_to_slot_sep
                              (by framecalc using hctxA : (AcbAt stL (zw + 80#64) vw1 ⋆ _) mA)
                            exact hJ 0#64 checkedEq prec mA ⟨stA, Or.inr (Or.inl rfl), hwfA,
                              hExt0A, fun h => absurd h (by decide), fun h => absurd h (by decide),
                              by framecalc using hsl1A⟩
                          · exact absurd rfl hr1Ok
                      · wp_unfold
                        have hslL := q_acbAt2_to_slots
                          (by framecalc using hmL :
                            (AcbAt stL zw vw0 ⋆ AcbAt stL (zw + 80#64) vw1 ⋆ _) mL)
                        exact hJ 0#64 checkedEq prec mL ⟨stL, Or.inr (Or.inl rfl), hwfL, hExtL,
                          fun h => absurd h (by decide), fun h => absurd h (by decide),
                          by framecalc using hslL⟩
                    · exact hJ 0#64 128#64 m7 ⟨st4, encX, encY, by decide, hwf4, hExt04,
                        hconX, huniqX, hconY, huniqY, by framecalc using hctx7⟩
                · rcases hzwRes with ⟨_, hm5⟩ | ⟨_, hne, _⟩
                  · wp_unfold
                    have hctx5 := qqbarCtxPtrs_pack hcap58 hscrPos hscrFit (by framecalc using hm5 :
                      (cell64 ctx polyPtr ⋆ cell64 (ctx + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
                        cell64 (polyPtr + 8#64) arenaPtr ⋆ cell64 arbPtr poolPtr ⋆
                        cell64 (arbPtr + 8#64) scrPtr ⋆
                        cell64 (arbPtr + 16#64) (BitVec.ofNat 64 scrCap) ⋆
                        BiPool.At poolPtr st4 ⋆ FlintArenaAt arenaPtr ar ⋆
                        region scrPtr scrCap ⋆ _) m5)
                    have hreg0 : (region scrPtr 0 ⋆
                        (QqbarCtxPtrs ctx polyPtr arbPtr poolPtr arenaPtr st4 ar
                          (scrPtr + BitVec.ofNat 64 0) (scrCap - 0) ⋆
                         QqbarCmpPairDom st4 xPtr yPtr Px Py zx zy dX dY ⋆ R)) m5 := by
                      rw [region_zero]; simp only [BitVec.add_zero, Nat.sub_zero]
                      framecalc using hctx5
                    exact hJ 0#64 m5 ⟨st4, 0, Or.inr (Or.inl rfl), Nat.zero_le _, hwf4, hExt04,
                      fun h => absurd h (by decide), fun h => absurd h (by decide),
                      by framecalc using hreg0⟩
                  · exact absurd hzwZ hne
          · -- Fast path 3 body
            fbranch himNz himZ
            · refine q_cmp_isReal_x hIsReal hwf2 hwfAr (by framecalc using hBack2)
                (fun _ stRx mRx _ hwfRx hExt2Rx hmRx => ?_)
              have hExt0Rx := PoolState.Extends.trans hExt02 hExt2Rx
              fbranch hrxNz hrxZ
              · refine q_cmp_isReal_y hIsReal hwfRx hwfAr (by framecalc using hmRx)
                  (fun _ stRy mRy _ hwfRy hExtRxRy hmRy => ?_)
                have hExt0Ry := PoolState.Extends.trans hExt0Rx hExtRxRy
                fbranch hryNz hryZ
                · wp_unfold
                  exact hQ 0#64 stRy mRy (Or.inr (Or.inl rfl)) hwfRy hExt0Ry
                    (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
                    (by framecalc using hmRy)
                · wp_unfold; exact hJ mRy ⟨stRy, hwfRy, hExt0Ry, by framecalc using hmRy⟩
              · wp_unfold; exact hJ mRx ⟨stRx, hwfRx, hExt0Rx, by framecalc using hmRx⟩
            · wp_unfold; exact hJ m2 ⟨st2, hwf2, hExt02, by framecalc using hBack2⟩
    · fbranch himZ himNz
      · subst himZ; wp_unfold; exact hJ (yPtr + 24#64) m ⟨by simp [off], rfl⟩
      · wp_unfold; exact hJ (yPtr + 64#64) m ⟨by simp [off, show isIm ≠ 0#64 from himNz], rfl⟩
  · fbranch himZ himNz
    · subst himZ; wp_unfold; exact hJ (xPtr + 24#64) m ⟨by simp [off], rfl⟩
    · wp_unfold; exact hJ (xPtr + 64#64) m ⟨by simp [off, show isIm ≠ 0#64 from himNz], rfl⟩

theorem qqbar_cmp_re_wp (Γ : Env)
    (hCmpPart : Γ.Has "qqbar_cmp_part" qqbarCmpPartSpec) :
    ∀ xs m Q X, qqbarCmpReFullSpec xs m Q X → Func.wp Γ qqbar_cmp_re.body xs m Q X := by
  rintro ⟨ctx, xPtr, yPtr, ⟨⟩⟩ m Q X
    ⟨polyPtr, arbPtr, poolPtr, arenaPtr, scrPtr, scrCap, st, ar, Px, Py, zx, zy, dX, dY, R,
     hwfSt, hwfAr, hm, hQ⟩
  dsimp only [Func.wp, qqbar_cmp_re, qqbar_cmp_re_body]
  refine wp_call_spec hCmpPart ?_; dsimp only [vals, Arg.val]
  refine ⟨polyPtr, arbPtr, poolPtr, arenaPtr, scrPtr, scrCap, st, ar, Px, Py, zx, zy, dX, dY, R,
    hwfSt, hwfAr, hm, fun rc st' m' hrc hwf' hExt' hlt hgt hm' => ?_⟩
  dsimp only; wp_unfold
  exact hQ rc st' m' hrc hwf' hExt' (by simpa using hlt) (by simpa using hgt) hm'

theorem qqbar_cmp_im_wp (Γ : Env)
    (hCmpPart : Γ.Has "qqbar_cmp_part" qqbarCmpPartSpec) :
    ∀ xs m Q X, qqbarCmpImFullSpec xs m Q X → Func.wp Γ qqbar_cmp_im.body xs m Q X := by
  rintro ⟨ctx, xPtr, yPtr, ⟨⟩⟩ m Q X
    ⟨polyPtr, arbPtr, poolPtr, arenaPtr, scrPtr, scrCap, st, ar, Px, Py, zx, zy, dX, dY, R,
     hwfSt, hwfAr, hm, hQ⟩
  dsimp only [Func.wp, qqbar_cmp_im, qqbar_cmp_im_body]
  refine wp_call_spec hCmpPart ?_; dsimp only [vals, Arg.val]
  refine ⟨polyPtr, arbPtr, poolPtr, arenaPtr, scrPtr, scrCap, st, ar, Px, Py, zx, zy, dX, dY, R,
    hwfSt, hwfAr, hm, fun rc st' m' hrc hwf' hExt' hlt hgt hm' => ?_⟩
  dsimp only; wp_unfold
  exact hQ rc st' m' hrc hwf' hExt'
    (by simpa [show (1#64 : BitVec 64) ≠ 0#64 by decide] using hlt)
    (by simpa [show (1#64 : BitVec 64) ≠ 0#64 by decide] using hgt) hm'

end

#assert_std3 qqbar_part_equal_exact_wp
#assert_std3 qqbar_cmp_part_wp
#assert_std3 qqbar_cmp_re_wp
#assert_std3 qqbar_cmp_im_wp

end LeanQbe.T.Examples.Flint.Proofs
