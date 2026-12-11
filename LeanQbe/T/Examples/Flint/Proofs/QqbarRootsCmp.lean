/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Src.QqbarRoots
public import LeanQbe.T.Examples.Flint.Spec.QqbarRootsFull
public import LeanQbe.T.Examples.Flint.Proofs.QqbarRootsMath
public import LeanQbe.T.Examples.Flint.Proofs.QqbarRootsHeap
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
meta import Lean
meta import LeanQbe.T.Logic.FrameCalc.Repack
meta import LeanQbe.T.Logic.C0Grind
meta import LeanQbe.T.Logic.FrameCalcExt.MonoPool

/-!
# Root Ordering FrameCalc WP Proof (`Proofs/QqbarRootsCmp.lean`)

Verified FrameCalc WP proof (`set_option framecalc.check true`, `<= std3`, `0` `sorry`) for:
- Fn 1: `qqbar_cmp_root_order` (canonical real-first / re-desc / |im|-asc / im-desc ordering)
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
open LeanQbe.T.Examples.Flint.Src.QqbarRoots
open LeanQbe.T.Examples.Flint.Spec
open scoped LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.C0Grind

public section

/-! ## Private CmpPair, Region, & Single-Call Wrappers -/

private theorem qc_cmpPair_unpack_x {st : PoolState} {xPtr yPtr : BitVec 64}
    {Px Py : FmpzPoly} {zx zy : CComplex} {dX dY : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (QqbarCmpPairDom st xPtr yPtr Px Py zx zy dX dY ⋆ R) m) :
    (xPtr = yPtr → Px = Py ∧ zx = zy) ∧
    (WithDom (QqbarIsoAt st xPtr Px zx) dX ⋆ QqbarUnaryDomRest st xPtr yPtr Py zy dY ⋆ R) m := by
  unfold QqbarCmpPairDom at hm; unfold QqbarUnaryDomRest
  by_cases hxy : xPtr = yPtr
  · subst hxy; simp only [↓reduceIte] at hm ⊢
    obtain ⟨m1, m2, hu, hd, ⟨hP, hz, hX⟩, hR⟩ := sep_iff.mp hm
    exact ⟨fun _ => ⟨hP, hz⟩, by
      have h0 : (WithDom (QqbarIsoAt st xPtr Px zx) dX ⋆
        R) m := sep_iff.mpr ⟨m1, m2, hu, hd, hX, hR⟩
      framecalc using h0⟩
  · simp only [hxy, ↓reduceIte] at hm ⊢
    exact ⟨False.elim, by framecalc using hm⟩

private theorem qc_cmpPair_pack_x {st : PoolState} {xPtr yPtr : BitVec 64}
    {Px Py : FmpzPoly} {zx zy : CComplex} {dX dY : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {m : Mem 64}
    (heq : xPtr = yPtr → Px = Py ∧ zx = zy)
    (hm : (WithDom (QqbarIsoAt st xPtr Px zx) dX ⋆ QqbarUnaryDomRest st xPtr yPtr Py zy dY ⋆ R) m) :
    (QqbarCmpPairDom st xPtr yPtr Px Py zx zy dX dY ⋆ R) m := by
  unfold QqbarCmpPairDom; unfold QqbarUnaryDomRest at hm
  by_cases hxy : xPtr = yPtr
  · subst hxy; simp only [↓reduceIte] at hm ⊢
    obtain ⟨hP, hz⟩ := heq rfl
    have h0 : (WithDom (QqbarIsoAt st xPtr Px zx) dX ⋆ R) m := by framecalc using hm
    obtain ⟨m1, m2, hu, hd, hX, hR⟩ := sep_iff.mp h0
    exact sep_iff.mpr ⟨m1, m2, hu, hd, ⟨hP, hz, hX⟩, hR⟩
  · simp only [hxy, ↓reduceIte] at hm ⊢; framecalc using hm

private theorem qc_cmpPair_unpack_y {st : PoolState} {xPtr yPtr : BitVec 64}
    {Px Py : FmpzPoly} {zx zy : CComplex} {dX dY : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {m : Mem 64}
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
    have h0 : (WithDom (QqbarIsoAt st xPtr Py zy) dX ⋆ R) m := sep_iff.mpr ⟨m1, m2, hu, hd, hX, hR⟩
    framecalc using h0
  · have hyx : yPtr ≠ xPtr := Ne.symm hxy
    simp only [hxy, hyx, ↓reduceIte] at hm ⊢
    exact ⟨False.elim, by framecalc using hm⟩

private theorem qc_cmpPair_pack_y {st : PoolState} {xPtr yPtr : BitVec 64}
    {Px Py : FmpzPoly} {zx zy : CComplex} {dX dY : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {m : Mem 64}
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

private theorem qc_region160_to_acbSlots2 {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region p 160 ⋆ R) m) : (AcbSlot p ⋆ AcbSlot (p + 80#64) ⋆ R) m := by
  obtain ⟨m1, m2, hu, hd, h1, h2⟩ := sep_iff.mp hm
  rw [show (160 : Nat) = 80 + 80 by decide, region_split (by decide)] at h1
  obtain ⟨ma, mb, hua, hda, ha, hb⟩ := sep_iff.mp h1
  have h12 : ((AcbSlot p ⋆ AcbSlot (p + 80#64)) ⋆ R) m :=
    sep_iff.mpr ⟨m1, m2, hu, hd,
      sep_iff.mpr ⟨ma, mb, hua, hda, q_region80_to_acbSlot ha, q_region80_to_acbSlot hb⟩, h2⟩
  framecalc using h12

private theorem qc_acbSlots2_to_region160 {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (AcbSlot p ⋆ AcbSlot (p + 80#64) ⋆ R) m) : (region p 160 ⋆ R) m := by
  have h0 : ((AcbSlot p ⋆ AcbSlot (p + 80#64)) ⋆ R) m := by framecalc using hm
  obtain ⟨m1, m2, hu, hd, h1, h2⟩ := sep_iff.mp h0
  obtain ⟨ma, mb, hua, hda, ha, hb⟩ := sep_iff.mp h1
  have hr : region p 160 m1 := by
    rw [show (160 : Nat) = 80 + 80 by decide, region_split (by decide)]
    exact sep_iff.mpr ⟨ma, mb, hua, hda, q_acbSlot_to_region80 ha, q_acbSlot_to_region80 hb⟩
  exact sep_iff.mpr ⟨m1, m2, hu, hd, hr, h2⟩

private theorem qc_region80_to_arbSlots2 {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region p 80 ⋆ R) m) : (ArbSlot p ⋆ ArbSlot (p + 40#64) ⋆ R) m := by
  obtain ⟨m1, m2, hu, hd, h1, h2⟩ := sep_iff.mp hm
  rw [show (80 : Nat) = 40 + 40 by decide, region_split (by decide)] at h1
  obtain ⟨ma, mb, hua, hda, ha, hb⟩ := sep_iff.mp h1
  have h12 : ((ArbSlot p ⋆ ArbSlot (p + 40#64)) ⋆ R) m :=
    sep_iff.mpr ⟨m1, m2, hu, hd,
      sep_iff.mpr ⟨ma, mb, hua, hda, q_region40_to_arbSlot ha, q_region40_to_arbSlot hb⟩, h2⟩
  framecalc using h12

private theorem qc_arbSlots2_to_region80 {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (ArbSlot p ⋆ ArbSlot (p + 40#64) ⋆ R) m) : (region p 80 ⋆ R) m := by
  have h0 : ((ArbSlot p ⋆ ArbSlot (p + 40#64)) ⋆ R) m := by framecalc using hm
  obtain ⟨m1, m2, hu, hd, h1, h2⟩ := sep_iff.mp h0
  obtain ⟨ma, mb, hua, hda, ha, hb⟩ := sep_iff.mp h1
  have hr : region p 80 m1 := by
    rw [show (80 : Nat) = 40 + 40 by decide, region_split (by decide)]
    exact sep_iff.mpr ⟨ma, mb, hua, hda, q_arbSlot_to_region40 ha, q_arbSlot_to_region40 hb⟩
  exact sep_iff.mpr ⟨m1, m2, hu, hd, hr, h2⟩

private theorem qc_acbSet_cmpPair_x {rs : List Ty} {Γ : Env}
    (hAcbSet : Γ.Has "acb_set" acbSetFullSpec)
    {xPtr yPtr dst : BitVec 64} {st : PoolState} {Px Py : FmpzPoly} {zx zy : CComplex}
    {dX dY : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post rs} {X : XPost} {k : Tup Val [] → Expr Val Cont rs}
    (hwf : st.Wf)
    (hm : (AcbSlot dst ⋆ QqbarCmpPairDom st xPtr yPtr Px Py zx zy dX dY ⋆ R) m)
    (hK : ∀ (enc : AcbVal) (m' : Mem 64), enc.contains zx →
      (∀ u : CComplex, enc.contains u → evalZPolyC Px u = (0, 0) → u = zx) →
      (AcbAt st dst enc ⋆ QqbarCmpPairDom st xPtr yPtr Px Py zx zy dX dY ⋆ R) m' →
      wp Γ Q X (k ()) m') :
    wp Γ Q X (Expr.call (as := [i64, i64]) (bs := []) "acb_set"
      (Arg.var dst, Arg.var (xPtr + 24#64), ()) k) m := by
  obtain ⟨hxyEq, hmX⟩ := qc_cmpPair_unpack_x (by framecalc using hm :
    (QqbarCmpPairDom st xPtr yPtr Px Py zx zy dX dY ⋆ _) m)
  obtain ⟨encX, allocX, dPX, dEX, hneX, hrootX, hconX, huniqX, hdXEq, huX⟩ :=
    qqbarIsoAt_withDom_unpack (by
      framecalc using hmX : (WithDom (QqbarIsoAt st xPtr Px zx) dX ⋆ _) m)
  have hEorig : (WithDom (AcbAt st (xPtr + 24#64) encX) dEX ⋆
      (WithDom (FmpzPolyAtCap st xPtr Px allocX) dPX ⋆
        QqbarUnaryDomRest st xPtr yPtr Py zy dY ⋆ AcbSlot dst ⋆ R)) m := by framecalc using huX
  have hEun := withDom_elim hEorig
  refine wp_call_spec hAcbSet (Or.inl ?_); dsimp only [vals, Arg.val]
  refine ⟨st, encX, WithDom (FmpzPolyAtCap st xPtr Px allocX) dPX ⋆
    QqbarUnaryDomRest st xPtr yPtr Py zy dY ⋆ R, hwf, by framecalc using hEun, fun m' hm' => ?_⟩
  obtain ⟨mA, _, _, _, ⟨hA, hdA⟩, _⟩ := sep_iff.mp hEorig
  have hdom : ∀ a, dEX a ↔ inRange (xPtr + 24#64) 80 a := fun a =>
    (hdA a).symm.trans (region_to_memDom (by decide) (q_acbSlot_to_region80 (q_acbAt_to_slot hA)) a)
  have hEback : (AcbAt st (xPtr + 24#64) encX ⋆
      (AcbAt st dst encX ⋆ WithDom (FmpzPolyAtCap st xPtr Px allocX) dPX ⋆
        QqbarUnaryDomRest st xPtr yPtr Py zy dY ⋆ R)) m' := by framecalc using hm'
  obtain ⟨mA', mB', hu', hd', hA', hB'⟩ := sep_iff.mp hEback
  have hdom' : MemDom dEX mA' := fun a =>
    (region_to_memDom (by decide) (q_acbSlot_to_region80 (q_acbAt_to_slot hA')) a).trans
      (hdom a).symm
  have hWD : (WithDom (AcbAt st (xPtr + 24#64) encX) dEX ⋆
      (AcbAt st dst encX ⋆ WithDom (FmpzPolyAtCap st xPtr Px allocX) dPX ⋆
        QqbarUnaryDomRest st xPtr yPtr Py zy dY ⋆ R)) m' :=
    sep_iff.mpr ⟨mA', mB', hu', hd', ⟨hA', hdom'⟩, hB'⟩
  have hIso := qqbarIsoAt_withDom_pack hneX hrootX hconX huniqX
    (by framecalc using hWD : (WithDom (FmpzPolyAtCap st xPtr Px allocX) dPX ⋆
      WithDom (AcbAt st (xPtr + 24#64) encX) dEX ⋆ _) m')
  rw [withDom_congr (fun a => (hdXEq a).symm)] at hIso
  have hPair := qc_cmpPair_pack_x hxyEq (by framecalc using hIso :
    (WithDom (QqbarIsoAt st xPtr Px zx) dX ⋆ QqbarUnaryDomRest st xPtr yPtr Py zy dY ⋆ _) m')
  exact hK encX m' hconX huniqX (by framecalc using hPair)

private theorem qc_acbSet_cmpPair_y {rs : List Ty} {Γ : Env}
    (hAcbSet : Γ.Has "acb_set" acbSetFullSpec)
    {xPtr yPtr dst : BitVec 64} {st : PoolState} {Px Py : FmpzPoly} {zx zy : CComplex}
    {dX dY : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post rs} {X : XPost} {k : Tup Val [] → Expr Val Cont rs}
    (hwf : st.Wf)
    (hm : (AcbSlot dst ⋆ QqbarCmpPairDom st xPtr yPtr Px Py zx zy dX dY ⋆ R) m)
    (hK : ∀ (enc : AcbVal) (m' : Mem 64), enc.contains zy →
      (∀ u : CComplex, enc.contains u → evalZPolyC Py u = (0, 0) → u = zy) →
      (AcbAt st dst enc ⋆ QqbarCmpPairDom st xPtr yPtr Px Py zx zy dX dY ⋆ R) m' →
      wp Γ Q X (k ()) m') :
    wp Γ Q X (Expr.call (as := [i64, i64]) (bs := []) "acb_set"
      (Arg.var dst, Arg.var (yPtr + 24#64), ()) k) m := by
  obtain ⟨hxyEq, hmY⟩ := qc_cmpPair_unpack_y (by framecalc using hm :
    (QqbarCmpPairDom st xPtr yPtr Px Py zx zy dX dY ⋆ _) m)
  obtain ⟨encY, allocY, dPY, dEY, hneY, hrootY, hconY, huniqY, hdYEq, huY⟩ :=
    qqbarIsoAt_withDom_unpack (by framecalc using hmY :
      (WithDom (QqbarIsoAt st yPtr Py zy) (if xPtr = yPtr then dX else dY) ⋆ _) m)
  have hEorig : (WithDom (AcbAt st (yPtr + 24#64) encY) dEY ⋆
      (WithDom (FmpzPolyAtCap st yPtr Py allocY) dPY ⋆
        QqbarUnaryDomRest st yPtr xPtr Px zx dX ⋆ AcbSlot dst ⋆ R)) m := by framecalc using huY
  have hEun := withDom_elim hEorig
  refine wp_call_spec hAcbSet (Or.inl ?_); dsimp only [vals, Arg.val]
  refine ⟨st, encY, WithDom (FmpzPolyAtCap st yPtr Py allocY) dPY ⋆
    QqbarUnaryDomRest st yPtr xPtr Px zx dX ⋆ R, hwf, by framecalc using hEun, fun m' hm' => ?_⟩
  obtain ⟨mA, _, _, _, ⟨hA, hdA⟩, _⟩ := sep_iff.mp hEorig
  have hdom : ∀ a, dEY a ↔ inRange (yPtr + 24#64) 80 a := fun a =>
    (hdA a).symm.trans (region_to_memDom (by decide) (q_acbSlot_to_region80 (q_acbAt_to_slot hA)) a)
  have hEback : (AcbAt st (yPtr + 24#64) encY ⋆
      (AcbAt st dst encY ⋆ WithDom (FmpzPolyAtCap st yPtr Py allocY) dPY ⋆
        QqbarUnaryDomRest st yPtr xPtr Px zx dX ⋆ R)) m' := by framecalc using hm'
  obtain ⟨mA', mB', hu', hd', hA', hB'⟩ := sep_iff.mp hEback
  have hdom' : MemDom dEY mA' := fun a =>
    (region_to_memDom (by decide) (q_acbSlot_to_region80 (q_acbAt_to_slot hA')) a).trans
      (hdom a).symm
  have hWD : (WithDom (AcbAt st (yPtr + 24#64) encY) dEY ⋆
      (AcbAt st dst encY ⋆ WithDom (FmpzPolyAtCap st yPtr Py allocY) dPY ⋆
        QqbarUnaryDomRest st yPtr xPtr Px zx dX ⋆ R)) m' :=
    sep_iff.mpr ⟨mA', mB', hu', hd', ⟨hA', hdom'⟩, hB'⟩
  have hIso := qqbarIsoAt_withDom_pack hneY hrootY hconY huniqY
    (by framecalc using hWD : (WithDom (FmpzPolyAtCap st yPtr Py allocY) dPY ⋆
      WithDom (AcbAt st (yPtr + 24#64) encY) dEY ⋆ _) m')
  rw [withDom_congr (fun a => (hdYEq a).symm)] at hIso
  have hPair := qc_cmpPair_pack_y hxyEq (by framecalc using hIso :
    (WithDom (QqbarIsoAt st yPtr Py zy) (if xPtr = yPtr then dX else dY) ⋆
      QqbarUnaryDomRest st yPtr xPtr Px zx dX ⋆ _) m')
  exact hK encY m' hconY huniqY (by framecalc using hPair)

private theorem qc_refine_cmpPair_x {rs : List Ty} {Γ : Env}
    (hRefine : Γ.Has "qqbar_refine_enclosure" qqbarRefineEnclosureFullSpec)
    {ctxPtr polyPtr arbPtr poolPtr arenaPtr scrPtr xPtr yPtr zw prec : BitVec 64} {scrCap : Nat}
    {st : PoolState} {ar : ArenaState} {Px Py : FmpzPoly} {zx zy : CComplex} {vw : AcbVal}
    {dX dY : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post rs} {X : XPost} {k : Tup Val [i64] → Expr Val Cont rs}
    (hwf : st.Wf) (hcon : vw.contains zx)
    (huniq : ∀ u : CComplex, vw.contains u → evalZPolyC Px u = (0, 0) → u = zx)
    (hm : (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar scrPtr scrCap ⋆
      AcbAt st zw vw ⋆ QqbarCmpPairDom st xPtr yPtr Px Py zx zy dX dY ⋆ R) m)
    (hK : ∀ (rc : BitVec 64) (st' : PoolState) (vw' : AcbVal) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
      (rc = 1#64 → vw'.contains zx →
        (∀ u : CComplex, vw'.contains u → evalZPolyC Px u = (0, 0) → u = zx) →
        (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar scrPtr scrCap ⋆
          AcbAt st' zw vw' ⋆ QqbarCmpPairDom st' xPtr yPtr Px Py zx zy dX dY ⋆ R) m' →
        wp Γ Q X (k (1#64, ())) m') ∧
      (rc = 0#64 →
        (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar scrPtr scrCap ⋆
          AcbSlot zw ⋆ QqbarCmpPairDom st' xPtr yPtr Px Py zx zy dX dY ⋆ R) m' →
        wp Γ Q X (k (0#64, ())) m')) :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "qqbar_refine_enclosure"
      (Arg.var arbPtr, Arg.var zw, Arg.var xPtr, Arg.var prec, ()) k) m := by
  have hAC := qqbarCtxPtrs_to_arbCtx (by framecalc using hm :
    (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar scrPtr scrCap ⋆ _) m)
  obtain ⟨hxyEq, hmX⟩ := qc_cmpPair_unpack_x (by framecalc using hAC :
    (QqbarCmpPairDom st xPtr yPtr Px Py zx zy dX dY ⋆ _) m)
  obtain ⟨encX, allocX, dPX, dEX, hneX, hrootX, hconX, huniqX, hdXEq, huX⟩ :=
    qqbarIsoAt_withDom_unpack (by
      framecalc using hmX : (WithDom (QqbarIsoAt st xPtr Px zx) dX ⋆ _) m)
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
    rw [withDom_congr (fun a => (hdXEq a).symm)] at hIsoX
    have hPair := qc_cmpPair_pack_x hxyEq (by framecalc using hIsoX :
      (WithDom (QqbarIsoAt st' xPtr Px zx) dX ⋆ QqbarUnaryDomRest st' xPtr yPtr Py zy dY ⋆ _) m')
    have hctx := qqbarCtxPtrs_of_arbCtx (by framecalc using hPair :
      (ArbCtxPtrs arbPtr poolPtr st' scrPtr scrCap ⋆ _) m')
    exact (hK 1#64 st' vw' m' h01 hwf' hExt').1 rfl hc' hu' (by framecalc using hctx)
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
    rw [withDom_congr (fun a => (hdXEq a).symm)] at hIsoX
    have hPair := qc_cmpPair_pack_x hxyEq (by framecalc using hIsoX :
      (WithDom (QqbarIsoAt st' xPtr Px zx) dX ⋆ QqbarUnaryDomRest st' xPtr yPtr Py zy dY ⋆ _) m')
    have hctx := qqbarCtxPtrs_of_arbCtx (by framecalc using hPair :
      (ArbCtxPtrs arbPtr poolPtr st' scrPtr scrCap ⋆ _) m')
    exact (hK 0#64 st' vw' m' h01 hwf' hExt').2 rfl (by framecalc using hctx)

private theorem qc_refine_cmpPair_y {rs : List Ty} {Γ : Env}
    (hRefine : Γ.Has "qqbar_refine_enclosure" qqbarRefineEnclosureFullSpec)
    {ctxPtr polyPtr arbPtr poolPtr arenaPtr scrPtr xPtr yPtr zw prec : BitVec 64} {scrCap : Nat}
    {st : PoolState} {ar : ArenaState} {Px Py : FmpzPoly} {zx zy : CComplex} {vw : AcbVal}
    {dX dY : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post rs} {X : XPost} {k : Tup Val [i64] → Expr Val Cont rs}
    (hwf : st.Wf) (hcon : vw.contains zy)
    (huniq : ∀ u : CComplex, vw.contains u → evalZPolyC Py u = (0, 0) → u = zy)
    (hm : (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar scrPtr scrCap ⋆
      AcbAt st zw vw ⋆ QqbarCmpPairDom st xPtr yPtr Px Py zx zy dX dY ⋆ R) m)
    (hK : ∀ (rc : BitVec 64) (st' : PoolState) (vw' : AcbVal) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
      (rc = 1#64 → vw'.contains zy →
        (∀ u : CComplex, vw'.contains u → evalZPolyC Py u = (0, 0) → u = zy) →
        (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar scrPtr scrCap ⋆
          AcbAt st' zw vw' ⋆ QqbarCmpPairDom st' xPtr yPtr Px Py zx zy dX dY ⋆ R) m' →
        wp Γ Q X (k (1#64, ())) m') ∧
      (rc = 0#64 →
        (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar scrPtr scrCap ⋆
          AcbSlot zw ⋆ QqbarCmpPairDom st' xPtr yPtr Px Py zx zy dX dY ⋆ R) m' →
        wp Γ Q X (k (0#64, ())) m')) :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "qqbar_refine_enclosure"
      (Arg.var arbPtr, Arg.var zw, Arg.var yPtr, Arg.var prec, ()) k) m := by
  have hAC := qqbarCtxPtrs_to_arbCtx (by framecalc using hm :
    (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar scrPtr scrCap ⋆ _) m)
  obtain ⟨hxyEq, hmY⟩ := qc_cmpPair_unpack_y (by framecalc using hAC :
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
    rw [withDom_congr (fun a => (hdYEq a).symm)] at hIsoY
    have hPair := qc_cmpPair_pack_y hxyEq (by framecalc using hIsoY :
      (WithDom (QqbarIsoAt st' yPtr Py zy) (if xPtr = yPtr then dX else dY) ⋆
        QqbarUnaryDomRest st' yPtr xPtr Px zx dX ⋆ _) m')
    have hctx := qqbarCtxPtrs_of_arbCtx (by framecalc using hPair :
      (ArbCtxPtrs arbPtr poolPtr st' scrPtr scrCap ⋆ _) m')
    exact (hK 1#64 st' vw' m' h01 hwf' hExt').1 rfl hc' hu' (by framecalc using hctx)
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
    rw [withDom_congr (fun a => (hdYEq a).symm)] at hIsoY
    have hPair := qc_cmpPair_pack_y hxyEq (by framecalc using hIsoY :
      (WithDom (QqbarIsoAt st' yPtr Py zy) (if xPtr = yPtr then dX else dY) ⋆
        QqbarUnaryDomRest st' yPtr xPtr Px zx dX ⋆ _) m')
    have hctx := qqbarCtxPtrs_of_arbCtx (by framecalc using hPair :
      (ArbCtxPtrs arbPtr poolPtr st' scrPtr scrCap ⋆ _) m')
    exact (hK 0#64 st' vw' m' h01 hwf' hExt').2 rfl (by framecalc using hctx)

private theorem qc_arb_abs_imag_call {rs : List Ty} {Γ : Env}
    (hArbAbs : Γ.Has "arb_abs" arbAbsFullSpec)
    {ctxPtr polyPtr arbPtr poolPtr arenaPtr scrPtr xPtr yPtr dst src : BitVec 64}
    {scrCap : Nat} {st : PoolState} {ar : ArenaState}
    {Px Py : FmpzPoly} {zx zy : CComplex} {dX dY : BitVec 64 → Prop}
    {vw : AcbVal} {z : CComplex} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post rs} {X : XPost} {k : Tup Val [i64] → Expr Val Cont rs}
    (hwf : st.Wf) (hcon : vw.contains z)
    (hm : (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar scrPtr scrCap ⋆
      QqbarCmpPairDom st xPtr yPtr Px Py zx zy dX dY ⋆
      AcbAt st src vw ⋆ ArbSlot dst ⋆ R) m)
    (hK : ∀ (rc : BitVec 64) (st' : PoolState) (va : ArbVal) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
      (rc = 1#64 → va.contains (cRealAbs z.2) →
        (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar scrPtr scrCap ⋆
          QqbarCmpPairDom st' xPtr yPtr Px Py zx zy dX dY ⋆
          AcbAt st' src vw ⋆ ArbAt st' dst va ⋆ R) m' → wp Γ Q X (k (1#64, ())) m') ∧
      (rc = 0#64 →
        (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar scrPtr scrCap ⋆
          QqbarCmpPairDom st' xPtr yPtr Px Py zx zy dX dY ⋆
          AcbAt st' src vw ⋆ ArbSlot dst ⋆ R) m' → wp Γ Q X (k (0#64, ())) m')) :
    wp Γ Q X (Expr.call (as := [i64, i64, i64]) (bs := [i64]) "arb_abs"
      (Arg.var poolPtr, Arg.var dst, Arg.var (src + 40#64), ()) k) m := by
  obtain ⟨h1, h2, h3, hPool⟩ := qqbarCtxPtrs_unpack (by framecalc using hm :
    (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar scrPtr scrCap ⋆ _) m)
  have hsrcU := q_acbAt_unpack (by framecalc using hPool : (AcbAt st src vw ⋆ _) m)
  obtain ⟨hnePre, hPre⟩ := q_arbUnaryPre_of_disj
    (by framecalc using hsrcU : (ArbSlot dst ⋆ ArbAt st (src + 40#64) vw.2 ⋆ _) m)
  refine wp_call_spec hArbAbs ?_; dsimp only [vals, Arg.val]
  refine ⟨st, vw.2, _, hwf, by framecalc using hPre,
    fun rc st' va m' h01 hwf' hExt' => ⟨?_, ?_⟩⟩
  · rintro rfl hva hm'
    have hUn := q_arbUnaryRest_of_disj hnePre
      (by framecalc using hm' : (ArbUnaryRest st' dst (src + 40#64) vw.2 ⋆ _) m')
    have hr := sep_mono (P' := ArbAt st' src vw.1) (fun _ h => q_arbAt_mono hExt' h)
      (by framecalc using hUn : (ArbAt st src vw.1 ⋆ _) m')
    have hp := q_acbAt_pack (p := src)
      (by framecalc using hr : (ArbAt st' src vw.1 ⋆ ArbAt st' (src + 40#64) vw.2 ⋆ _) m')
    have hP := sep_mono (P' := QqbarCmpPairDom st' xPtr yPtr Px Py zx zy dX dY)
      (fun _ h => QqbarCmpPairDom.mono hExt' h)
      (by framecalc using hp : (QqbarCmpPairDom st xPtr yPtr Px Py zx zy dX dY ⋆ _) m')
    have hctx := qqbarCtxPtrs_pack h1 h2 h3 (by framecalc using hP :
      (cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
       cell64 (polyPtr + 8#64) arenaPtr ⋆ cell64 arbPtr poolPtr ⋆ cell64 (arbPtr + 8#64) scrPtr ⋆
       cell64 (arbPtr + 16#64) (BitVec.ofNat 64 scrCap) ⋆ BiPool.At poolPtr st' ⋆
       FlintArenaAt arenaPtr ar ⋆ region scrPtr scrCap ⋆ _) m')
    exact (hK 1#64 st' va m' h01 hwf' hExt').1 rfl (arb_abs_contains_cRealAbs (hva z.2 hcon.2))
      (by framecalc using hctx)
  · rintro rfl hm'
    have hUn := q_arbUnaryRest_of_disj hnePre
      (by framecalc using hm' : (ArbUnaryRest st' dst (src + 40#64) vw.2 ⋆ _) m')
    have hr := sep_mono (P' := ArbAt st' src vw.1) (fun _ h => q_arbAt_mono hExt' h)
      (by framecalc using hUn : (ArbAt st src vw.1 ⋆ _) m')
    have hp := q_acbAt_pack (p := src)
      (by framecalc using hr : (ArbAt st' src vw.1 ⋆ ArbAt st' (src + 40#64) vw.2 ⋆ _) m')
    have hP := sep_mono (P' := QqbarCmpPairDom st' xPtr yPtr Px Py zx zy dX dY)
      (fun _ h => QqbarCmpPairDom.mono hExt' h)
      (by framecalc using hp : (QqbarCmpPairDom st xPtr yPtr Px Py zx zy dX dY ⋆ _) m')
    have hctx := qqbarCtxPtrs_pack h1 h2 h3 (by framecalc using hP :
      (cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
       cell64 (polyPtr + 8#64) arenaPtr ⋆ cell64 arbPtr poolPtr ⋆ cell64 (arbPtr + 8#64) scrPtr ⋆
       cell64 (arbPtr + 16#64) (BitVec.ofNat 64 scrCap) ⋆ BiPool.At poolPtr st' ⋆
       FlintArenaAt arenaPtr ar ⋆ region scrPtr scrCap ⋆ _) m')
    exact (hK 0#64 st' va m' h01 hwf' hExt').2 rfl (by framecalc using hctx)

private theorem qc_arb_lt_disj_call {rs : List Ty} {Γ : Env}
    (hArbLt : Γ.Has "arb_lt" arbLtFullSpec)
    {ctxPtr polyPtr arbPtr poolPtr arenaPtr scrPtr xPtr yPtr aPtr bPtr : BitVec 64}
    {scrCap : Nat} {st : PoolState} {ar : ArenaState}
    {Px Py : FmpzPoly} {zx zy : CComplex} {dX dY : BitVec 64 → Prop}
    {va vb : ArbVal} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post rs} {X : XPost} {k : Tup Val [i64] → Expr Val Cont rs}
    (hwf : st.Wf)
    (hm : (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar scrPtr scrCap ⋆
      QqbarCmpPairDom st xPtr yPtr Px Py zx zy dX dY ⋆
      ArbAt st aPtr va ⋆ ArbAt st bPtr vb ⋆ R) m)
    (hK : ∀ (rc : BitVec 64) (st' : PoolState) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
      (rc = 1#64 → ∀ ra rb : CReal, va.contains ra → vb.contains rb → ra < rb) →
      (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar scrPtr scrCap ⋆
        QqbarCmpPairDom st' xPtr yPtr Px Py zx zy dX dY ⋆
        ArbAt st' aPtr va ⋆ ArbAt st' bPtr vb ⋆ R) m' → wp Γ Q X (k (rc, ())) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64]) (bs := [i64]) "arb_lt"
      (Arg.var arbPtr, Arg.var aPtr, Arg.var bPtr, ()) k) m := by
  have hne : aPtr ≠ bPtr := by
    intro heq; subst heq
    obtain ⟨_, _, _, ha1⟩ := q_arbAt_unpack (by framecalc using hm : (ArbAt st aPtr va ⋆ _) m)
    obtain ⟨_, _, _, ha2⟩ := q_arbAt_unpack (by framecalc using ha1 : (ArbAt st aPtr vb ⋆ _) m)
    obtain ⟨_, _, _, _, hf1⟩ := arfAt_unpack (by framecalc using ha2 : (ArfAt st aPtr _ ⋆ _) m)
    obtain ⟨_, _, _, _, hf2⟩ := arfAt_unpack
      (by framecalc using hf1 : (ArfAt st aPtr _ ⋆ (cell64 aPtr _ ⋆ _)) m)
    exact cell64_sep_ne (by framecalc using hf2 : (cell64 aPtr _ ⋆ cell64 aPtr _ ⋆ _) m) rfl
  have hAC := qqbarCtxPtrs_to_arbCtx (by framecalc using hm :
    (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar scrPtr scrCap ⋆ _) m)
  have hPair := q_arbCmpPair_of_disj (by framecalc using hAC :
    (ArbAt st aPtr va ⋆ ArbAt st bPtr vb ⋆ _) m)
  refine wp_call_spec hArbLt ?_; dsimp only [vals, Arg.val]
  refine ⟨poolPtr, scrPtr, st, scrCap, va, vb, _, hwf, by framecalc using hPair,
    fun rc st' m' h01 hwf' hExt' hsound hm' => ?_⟩
  have hD :=
    q_arbCmpPair_to_disj hne (by framecalc using hm' : (ArbCmpPair st' aPtr bPtr va vb ⋆ _) m')
  have hP := sep_mono (P' := QqbarCmpPairDom st' xPtr yPtr Px Py zx zy dX dY)
    (fun _ h => QqbarCmpPairDom.mono hExt' h)
    (by framecalc using hD : (QqbarCmpPairDom st xPtr yPtr Px Py zx zy dX dY ⋆ _) m')
  have hctx := qqbarCtxPtrs_of_arbCtx (by framecalc using hP :
    (ArbCtxPtrs arbPtr poolPtr st' scrPtr scrCap ⋆ _) m')
  exact hK rc st' m' h01 hwf' hExt' hsound (by framecalc using hctx)

private theorem qc_arb_gt_disj_call {rs : List Ty} {Γ : Env}
    (hArbGt : Γ.Has "arb_gt" arbGtFullSpec)
    {ctxPtr polyPtr arbPtr poolPtr arenaPtr scrPtr xPtr yPtr aPtr bPtr : BitVec 64}
    {scrCap : Nat} {st : PoolState} {ar : ArenaState}
    {Px Py : FmpzPoly} {zx zy : CComplex} {dX dY : BitVec 64 → Prop}
    {va vb : ArbVal} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post rs} {X : XPost} {k : Tup Val [i64] → Expr Val Cont rs}
    (hwf : st.Wf)
    (hm : (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar scrPtr scrCap ⋆
      QqbarCmpPairDom st xPtr yPtr Px Py zx zy dX dY ⋆
      ArbAt st aPtr va ⋆ ArbAt st bPtr vb ⋆ R) m)
    (hK : ∀ (rc : BitVec 64) (st' : PoolState) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
      (rc = 1#64 → ∀ ra rb : CReal, va.contains ra → vb.contains rb → rb < ra) →
      (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar scrPtr scrCap ⋆
        QqbarCmpPairDom st' xPtr yPtr Px Py zx zy dX dY ⋆
        ArbSlot aPtr ⋆ ArbSlot bPtr ⋆ R) m' → wp Γ Q X (k (rc, ())) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64]) (bs := [i64]) "arb_gt"
      (Arg.var arbPtr, Arg.var aPtr, Arg.var bPtr, ()) k) m := by
  have hne : aPtr ≠ bPtr := by
    intro heq; subst heq
    obtain ⟨_, _, _, ha1⟩ := q_arbAt_unpack (by framecalc using hm : (ArbAt st aPtr va ⋆ _) m)
    obtain ⟨_, _, _, ha2⟩ := q_arbAt_unpack (by framecalc using ha1 : (ArbAt st aPtr vb ⋆ _) m)
    obtain ⟨_, _, _, _, hf1⟩ := arfAt_unpack (by framecalc using ha2 : (ArfAt st aPtr _ ⋆ _) m)
    obtain ⟨_, _, _, _, hf2⟩ := arfAt_unpack
      (by framecalc using hf1 : (ArfAt st aPtr _ ⋆ (cell64 aPtr _ ⋆ _)) m)
    exact cell64_sep_ne (by framecalc using hf2 : (cell64 aPtr _ ⋆ cell64 aPtr _ ⋆ _) m) rfl
  have hAC := qqbarCtxPtrs_to_arbCtx (by framecalc using hm :
    (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar scrPtr scrCap ⋆ _) m)
  have hPair := q_arbCmpPair_of_disj (by framecalc using hAC :
    (ArbAt st aPtr va ⋆ ArbAt st bPtr vb ⋆ _) m)
  refine wp_call_spec hArbGt ?_; dsimp only [vals, Arg.val]
  refine ⟨poolPtr, scrPtr, st, scrCap, va, vb, _, hwf, by framecalc using hPair,
    fun rc st' m' h01 hwf' hExt' hsound hm' => ?_⟩
  have hD :=
    q_arbCmpPair_to_disj hne (by framecalc using hm' : (ArbCmpPair st' aPtr bPtr va vb ⋆ _) m')
  have hs0 := q_arbAt_to_slot_sep (by framecalc using hD : (ArbAt st' aPtr va ⋆ _) m')
  have hs1 := q_arbAt_to_slot_sep (by framecalc using hs0 : (ArbAt st' bPtr vb ⋆ _) m')
  have hP := sep_mono (P' := QqbarCmpPairDom st' xPtr yPtr Px Py zx zy dX dY)
    (fun _ h => QqbarCmpPairDom.mono hExt' h)
    (by framecalc using hs1 : (QqbarCmpPairDom st xPtr yPtr Px Py zx zy dX dY ⋆ _) m')
  have hctx := qqbarCtxPtrs_of_arbCtx (by framecalc using hP :
    (ArbCtxPtrs arbPtr poolPtr st' scrPtr scrCap ⋆ _) m')
  exact hK rc st' m' h01 hwf' hExt' hsound (by framecalc using hctx)

private theorem qc_conj_cmpPair_call {rs : List Ty} {Γ : Env}
    (hConj : Γ.Has "qqbar_conj" qqbarConjFullSpec)
    {ctxPtr polyPtr arbPtr poolPtr arenaPtr scrPtr xPtr yPtr cy : BitVec 64}
    {scrCap : Nat} {st : PoolState} {ar : ArenaState}
    {Px Py : FmpzPoly} {zx zy : CComplex} {dX dY dCy : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post rs} {X : XPost} {k : Tup Val [i64] → Expr Val Cont rs}
    (hwf : st.Wf) (har : ar.Wf)
    (hm : (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar scrPtr scrCap ⋆
      WithDom (QqbarSlot cy) dCy ⋆
      QqbarCmpPairDom st xPtr yPtr Px Py zx zy dX dY ⋆ R) m)
    (hK : ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (dCy' : BitVec 64 → Prop)
        (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' →
      ar.Conserves ar' dCy dCy' →
      (rc = 1#64 → ∀ PrC : FmpzPoly,
        (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar' scrPtr scrCap ⋆
          WithDom (QqbarIsoAt st' cy PrC (zy.1, -zy.2)) dCy' ⋆
          QqbarCmpPairDom st' xPtr yPtr Px Py zx zy dX dY ⋆ R) m' →
        wp Γ Q X (k (1#64, ())) m') ∧
      (rc = 0#64 →
        (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar' scrPtr scrCap ⋆
          MemDom dCy' ⋆ QqbarCmpPairDom st' xPtr yPtr Px Py zx zy dX dY ⋆ R) m' →
        wp Γ Q X (k (0#64, ())) m')) :
    wp Γ Q X (Expr.call (as := [i64, i64, i64]) (bs := [i64]) "qqbar_conj"
      (Arg.var ctxPtr, Arg.var cy, Arg.var yPtr, ()) k) m := by
  obtain ⟨hxyEq, hmY⟩ := qc_cmpPair_unpack_y (by framecalc using hm :
    (QqbarCmpPairDom st xPtr yPtr Px Py zx zy dX dY ⋆ _) m)
  obtain ⟨hnePre, hPre⟩ := qqbarUnaryDomPre_disj (by framecalc using hmY :
    (WithDom (QqbarSlot cy) dCy ⋆
     WithDom (QqbarIsoAt st yPtr Py zy) (if xPtr = yPtr then dX else dY) ⋆ _) m)
  refine wp_call_spec hConj ?_; dsimp only [vals, Arg.val]
  refine ⟨polyPtr, arbPtr, poolPtr, arenaPtr, scrPtr, scrCap, st, ar, Py, zy,
    dCy, if xPtr = yPtr then dX else dY, _, hwf, har, trivial, by framecalc using hPre,
    fun rc st' ar' dCy' m' h01 hwf' hExt' har' hExtAr' hCons' => ⟨?_, ?_⟩⟩
  · rintro rfl PrC hm'
    unfold QqbarUnaryDomPost at hm'
    rw [show QqbarUnaryDomRest st' cy yPtr Py zy (if xPtr = yPtr then dX else dY) =
      WithDom (QqbarIsoAt st' yPtr Py zy) (if xPtr = yPtr then dX else dY) from by
        unfold QqbarUnaryDomRest; simp [hnePre]] at hm'
    have hRest := sep_mono (P' := QqbarUnaryDomRest st' yPtr xPtr Px zx dX)
      (fun _ h => QqbarUnaryDomRest.mono hExt' h)
      (by framecalc using hm' : (QqbarUnaryDomRest st yPtr xPtr Px zx dX ⋆ _) m')
    have hPair := qc_cmpPair_pack_y hxyEq (by framecalc using hRest :
      (WithDom (QqbarIsoAt st' yPtr Py zy) (if xPtr = yPtr then dX else dY) ⋆
       QqbarUnaryDomRest st' yPtr xPtr Px zx dX ⋆ _) m')
    exact (hK 1#64 st' ar' dCy' m' h01 hwf' hExt' har' hExtAr' hCons').1 rfl PrC
      (by framecalc using hPair)
  · rintro rfl hm'
    unfold QqbarUnaryDomFail at hm'
    rw [show QqbarUnaryDomRest st' cy yPtr Py zy (if xPtr = yPtr then dX else dY) =
      WithDom (QqbarIsoAt st' yPtr Py zy) (if xPtr = yPtr then dX else dY) from by
        unfold QqbarUnaryDomRest; simp [hnePre]] at hm'
    have hRest := sep_mono (P' := QqbarUnaryDomRest st' yPtr xPtr Px zx dX)
      (fun _ h => QqbarUnaryDomRest.mono hExt' h)
      (by framecalc using hm' : (QqbarUnaryDomRest st yPtr xPtr Px zx dX ⋆ _) m')
    have hPair := qc_cmpPair_pack_y hxyEq (by framecalc using hRest :
      (WithDom (QqbarIsoAt st' yPtr Py zy) (if xPtr = yPtr then dX else dY) ⋆
       QqbarUnaryDomRest st' yPtr xPtr Px zx dX ⋆ _) m')
    have hDead := withDom_toMemDom (by framecalc using hPair : (WithDom (QqbarSlot cy) dCy' ⋆ _) m')
    exact (hK 0#64 st' ar' dCy' m' h01 hwf' hExt' har' hExtAr' hCons').2 rfl
      (by framecalc using hDead)

private theorem qc_equal_cmpPair_call {rs : List Ty} {Γ : Env}
    (hEqual : Γ.Has "qqbar_equal" qqbarEqualFullSpec)
    {ctxPtr polyPtr arbPtr poolPtr arenaPtr scrPtr xPtr yPtr cy : BitVec 64}
    {scrCap : Nat} {st : PoolState} {ar : ArenaState}
    {Px Py PrC : FmpzPoly} {zx zy zc : CComplex} {dX dY dCy : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post rs} {X : XPost} {k : Tup Val [i64] → Expr Val Cont rs}
    (hwf : st.Wf) (har : ar.Wf)
    (hm : (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar scrPtr scrCap ⋆
      WithDom (QqbarIsoAt st cy PrC zc) dCy ⋆
      QqbarCmpPairDom st xPtr yPtr Px Py zx zy dX dY ⋆ R) m)
    (hK : ∀ (rc : BitVec 64) (st' : PoolState) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
      (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar scrPtr scrCap ⋆
        MemDom dCy ⋆ QqbarCmpPairDom st' xPtr yPtr Px Py zx zy dX dY ⋆ R) m' →
      wp Γ Q X (k (rc, ())) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64]) (bs := [i64]) "qqbar_equal"
      (Arg.var ctxPtr, Arg.var xPtr, Arg.var cy, ()) k) m := by
  obtain ⟨hxyEq, hmX⟩ := qc_cmpPair_unpack_x (by framecalc using hm :
    (QqbarCmpPairDom st xPtr yPtr Px Py zx zy dX dY ⋆ _) m)
  obtain ⟨hnePairX, hPairX⟩ := qqbarCmpPairDom_disj (by framecalc using hmX :
    (WithDom (QqbarIsoAt st xPtr Px zx) dX ⋆ WithDom (QqbarIsoAt st cy PrC zc) dCy ⋆ _) m)
  refine wp_call_spec hEqual ?_; dsimp only [vals, Arg.val]
  refine ⟨polyPtr, arbPtr, poolPtr, arenaPtr, scrPtr, scrCap, st, ar, Px, PrC, zx, zc, dX, dCy, _,
    hwf, har, by framecalc using hPairX, fun rc st' m' h01 hwf' hExt' _ hm' => ?_⟩
  unfold QqbarCmpPairDom at hm'; simp only [hnePairX, ↓reduceIte] at hm'
  have hRest := sep_mono (P' := QqbarUnaryDomRest st' xPtr yPtr Py zy dY)
    (fun _ h => QqbarUnaryDomRest.mono hExt' h)
    (by framecalc using hm' : (QqbarUnaryDomRest st xPtr yPtr Py zy dY ⋆ _) m')
  have hPair := qc_cmpPair_pack_x hxyEq (by framecalc using hRest :
    (WithDom (QqbarIsoAt st' xPtr Px zx) dX ⋆ QqbarUnaryDomRest st' xPtr yPtr Py zy dY ⋆ _) m')
  have hDead := withDom_toMemDom (by framecalc using hPair :
    (WithDom (QqbarIsoAt st' cy PrC zc) dCy ⋆ _) m')
  exact hK rc st' m' h01 hwf' hExt' (by framecalc using hDead)

private theorem qc_emptySlot_to_withDom_slot {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (QqbarEmptySlot p ⋆ R) m) : (WithDom (QqbarSlot p) (inRange p 104) ⋆ R) m := by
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

private theorem qc_conserves_bump {ar0 : ArenaState} {al : Nat} {d : BitVec 64 → Prop}
    (hd : ∀ k, d k ↔ inRange (ar0.bufPtr + BitVec.ofNat 64 ar0.top) al k) :
    ar0.Conserves (ar0.bump al) (fun _ => False) d := by
  intro k
  have hr1 : (ar0.bump al).retired k ↔ ar0.retired k := Iff.rfl
  have hdel : ar0.Delta (ar0.bump al) k ↔ inRange (ar0.bufPtr + BitVec.ofNat 64 ar0.top) al k := by
    simp only [ArenaState.Delta, ArenaState.bump]; rw [show ar0.top + al - ar0.top = al by omega]
  have hdk := hd k; grind

/-! ## Fn 1: `qqbar_cmp_root_order` -/

private def qcCmpConjRefExpr {rs : List Ty} (ctxPtr arbPtr xPtr yPtr zw prec : BitVec 64)
    (JBrk : Cont [i64, i64]) (JBack : Cont [i64]) : Expr Val Cont rs :=
  Expr.group (sig := [[]]) (fun _Js => Blocks.cons (fun _p =>
    Expr.call (as := [i64, i64, i64,
    i64]) (bs := [i64]) "qqbar_refine_enclosure" (Arg.var arbPtr, Arg.var zw, Arg.var xPtr,
    Arg.var prec, ()) fun p => Expr.let_
    { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl, args := (Arg.var p.fst,
      Arg.imm 0, ()) } fun p =>
    Expr.jnz (Arg.var p.fst)
    (Expr.jump JBrk (Arg.var (BitVec.signExtend 64 0#32), Arg.var prec, ())) (Expr.let_
    { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 1, ()) } fun p => Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p.fst, Arg.imm 80,
      ()) } fun p => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var zw, Arg.var p.fst,
      ()) } fun p =>
    Expr.call (as := [i64, i64, i64,
    i64]) (bs := [i64]) "qqbar_refine_enclosure" (Arg.var arbPtr, Arg.var p.fst, Arg.var yPtr,
    Arg.var prec, ()) fun p => Expr.let_
    { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl, args := (Arg.var p.fst,
      Arg.imm 0, ()) } fun p =>
    Expr.jnz (Arg.var p.fst)
    (Expr.jump JBrk (Arg.var (BitVec.signExtend 64 0#32), Arg.var prec, ())) (Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var prec, Arg.imm 2,
      ()) } fun p => Expr.jump JBack (Arg.var p.fst, ())))) Blocks.nil) fun Js => Expr.let_
    { sig := [i64, i64], code := OpCode.cmp CmpOp.uge i64 Ty.bool rfl, args := (Arg.var prec,
      Arg.imm 256, ()) } fun p =>
    Expr.jnz (Arg.var p.fst) (Expr.load i64 (Arg.var ctxPtr) fun ld => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var ld, Arg.imm 8, ()) } fun p =>
    Expr.load i64 (Arg.var p.fst) fun ld => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var ld, Arg.imm 8, ()) } fun p =>
    Expr.load i64 (Arg.var p.fst) fun ld_1 =>
    Expr.call (as := [i64, i64]) (bs := [i64]) "fmpz_poly_arena_alloc" (Arg.var ld,
    Arg.imm 104, ()) fun p => Expr.group (sig := [[i64]]) (fun _Js_1 => Blocks.cons (fun p =>
    Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var ld, Arg.imm 8,
                ()) } fun p_1 => Expr.store (Arg.var ld_1) (Arg.var p_1.fst) (Expr.let_
    { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl, args := (Arg.var p.fst,
      Arg.imm 0, ()) } fun p =>
    Expr.jnz (Arg.var p.fst)
    (Expr.jump JBrk (Arg.var (BitVec.signExtend 64 0#32), Arg.var prec, ()))
    (Expr.jump Js.fst ()))) Blocks.nil) fun Js => Expr.let_
    { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl, args := (Arg.var p.fst,
      Arg.imm 0, ()) } fun p_1 =>
    Expr.jnz (Arg.var p_1.fst)
    (Expr.call (as := [i64]) (bs := []) "qqbar_init" (Arg.var p.fst, ()) fun _p_2 =>
    Expr.group (sig := [[i64]]) (fun _Js_1 => Blocks.cons (fun p =>
    Expr.jump Js.fst (Arg.var p.fst, ())) Blocks.nil) fun Js =>
    Expr.call (as := [i64, i64, i64]) (bs := [i64]) "qqbar_conj" (Arg.var ctxPtr,
    Arg.var p.fst, Arg.var yPtr, ()) fun p_3 => Expr.let_
    { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl, args := (Arg.var p_3.fst,
      Arg.imm 0, ()) } fun p_4 =>
    Expr.jnz (Arg.var p_4.fst)
    (Expr.call (as := [i64, i64, i64]) (bs := [i64]) "qqbar_equal" (Arg.var ctxPtr,
    Arg.var xPtr, Arg.var p.fst, ()) fun p => Expr.let_
    { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl, args := (Arg.var p.fst,
      Arg.imm 0, ()) } fun p =>
    Expr.jnz (Arg.var p.fst) (Expr.jump Js.fst (Arg.imm 1, ()))
    (Expr.jump Js.fst (Arg.imm 0, ()))) (Expr.jump Js.fst (Arg.imm 0, ())))
    (Expr.jump Js.fst (Arg.imm 0, ()))) (Expr.jump Js.fst ())

private theorem qc_cmp_conj_and_refine_wp {rs : List Ty} {Γ : Env}
    (hArenaAlloc : Γ.Has "fmpz_poly_arena_alloc" fmpzPolyArenaAllocSpec)
    (hInit : Γ.Has "qqbar_init" qqbarInitSpec)
    (hConj : Γ.Has "qqbar_conj" qqbarConjFullSpec)
    (hEqual : Γ.Has "qqbar_equal" qqbarEqualFullSpec)
    (hRefine : Γ.Has "qqbar_refine_enclosure" qqbarRefineEnclosureFullSpec)
    {ctxPtr polyPtr arbPtr poolPtr arenaPtr scrPtr xPtr yPtr zw aw prec : BitVec 64}
    {scrCap : Nat} {st stD : PoolState} {ar : ArenaState}
    {Px Py : FmpzPoly} {zx zy : CComplex} {vw0 vw1 : AcbVal}
    {dX dY : BitVec 64 → Prop} {R : Mem 64 → Prop} {mD : Mem 64}
    {Q : Post rs} {X : XPost}
    {JBrk : Cont [i64, i64]} {JBack : Cont [i64]}
    (har : ar.Wf) (hwfD : stD.Wf) (hExt0D : st.Extends stD)
    (hprec1 : 1 ≤ prec.toNat) (hprecLe : prec.toNat ≤ 4096)
    (h80_1 : BitVec.signExtend 64 (1 : BitVec 32) * 80 = 80#64)
    (hcon0 : vw0.contains zx)
    (huniq0 : ∀ u : CComplex, vw0.contains u → evalZPolyC Px u = (0, 0) → u = zx)
    (hcon1 : vw1.contains zy)
    (huniq1 : ∀ u : CComplex, vw1.contains u → evalZPolyC Py u = (0, 0) → u = zy)
    (hzw1D : (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stD ar
      (scrPtr + BitVec.ofNat 64 (160 + 80)) (scrCap - (160 + 80)) ⋆
      QqbarCmpPairDom stD xPtr yPtr Px Py zx zy dX dY ⋆
      AcbAt stD zw vw0 ⋆ AcbAt stD (zw + 80#64) vw1 ⋆
      ArbSlot aw ⋆ ArbSlot (aw + 40#64) ⋆ R) mD)
    (hBrk : ∀ cmpAbs p' mB,
      (∃ stF : PoolState,
        (cmpAbs = BitVec.ofInt 64 (-1) ∨ cmpAbs = 0#64 ∨ cmpAbs = 1#64) ∧
        stF.Wf ∧ st.Extends stF ∧
        (cmpAbs = BitVec.ofInt 64 (-1) → cRealAbs zx.2 < cRealAbs zy.2) ∧
        (cmpAbs = 1#64 → cRealAbs zy.2 < cRealAbs zx.2) ∧
        (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stF ar
          (scrPtr + BitVec.ofNat 64 (160 + 80)) (scrCap - (160 + 80)) ⋆
         QqbarCmpPairDom stF xPtr yPtr Px Py zx zy dX dY ⋆
         AcbSlot zw ⋆ AcbSlot (zw + 80#64) ⋆
         ArbSlot aw ⋆ ArbSlot (aw + 40#64) ⋆ R) mB) → JBrk (cmpAbs, p', ()) mB)
    (hBack : ∀ prec' mN, 4097 - prec'.toNat < 4097 - prec.toNat →
      (∃ (stL : PoolState) (vw0' vw1' : AcbVal),
        1 ≤ prec'.toNat ∧ stL.Wf ∧ st.Extends stL ∧
        vw0'.contains zx ∧
        (∀ u : CComplex, vw0'.contains u → evalZPolyC Px u = (0, 0) → u = zx) ∧
        vw1'.contains zy ∧
        (∀ u : CComplex, vw1'.contains u → evalZPolyC Py u = (0, 0) → u = zy) ∧
        (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stL ar
          (scrPtr + BitVec.ofNat 64 (160 + 80)) (scrCap - (160 + 80)) ⋆
         QqbarCmpPairDom stL xPtr yPtr Px Py zx zy dX dY ⋆
         AcbAt stL zw vw0' ⋆ AcbAt stL (zw + 80#64) vw1' ⋆
         ArbSlot aw ⋆ ArbSlot (aw + 40#64) ⋆ R) mN) → JBack (prec', ()) mN) :
    wp Γ Q X (qcCmpConjRefExpr ctxPtr arbPtr xPtr yPtr zw prec JBrk JBack) mD := by
  unfold qcCmpConjRefExpr
  refine wp_join0 (fun mAfterConj =>
    ∃ stE : PoolState, stE.Wf ∧ st.Extends stE ∧
      (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stE ar
        (scrPtr + BitVec.ofNat 64 (160 + 80)) (scrCap - (160 + 80)) ⋆
       QqbarCmpPairDom stE xPtr yPtr Px Py zx zy dX dY ⋆
       AcbAt stE zw vw0 ⋆ AcbAt stE (zw + 80#64) vw1 ⋆
       ArbSlot aw ⋆ ArbSlot (aw + 40#64) ⋆ R) mAfterConj) ?_ ?_
  · rintro _ mE ⟨stE, hwfE, hExt0E, hmE⟩
    refine qc_refine_cmpPair_x hRefine hwfE hcon0 huniq0
      (by framecalc using hmE) (fun rfx stF vw0' mF _ hwfF hExtEF =>
        ⟨fun h1 hc0' hu0' hmF => ?_, fun h0 hmF => ?_⟩)
    · subst h1
      have hExt0F := PoolState.Extends.trans hExt0E hExtEF
      have hzw1F := sep_mono (P' := AcbAt stF (zw + 80#64) vw1)
        (fun _ h => q_acbAt_mono hExtEF h)
        (by framecalc using hmF : (AcbAt stE (zw + 80#64) vw1 ⋆ _) mF)
      fbranch hrf1Fail hrf1Ok
      · exact absurd hrf1Fail (by decide)
      · wp_unfold; rw [h80_1]
        refine qc_refine_cmpPair_y hRefine hwfF hcon1 huniq1
          (by framecalc using hzw1F)
          (fun rfy stG vw1' mG _ hwfG hExtFG =>
            ⟨fun h1 hc1' hu1' hmG => ?_, fun h0 hmG => ?_⟩)
        · subst h1
          have hExt0G := PoolState.Extends.trans hExt0F hExtFG
          have hzw0G := sep_mono (P' := AcbAt stG zw vw0')
            (fun _ h => q_acbAt_mono hExtFG h)
            (by framecalc using hmG : (AcbAt stF zw vw0' ⋆ _) mG)
          fbranch hrf2Fail hrf2Ok
          · exact absurd hrf2Fail (by decide)
          · wp_unfold
            have hmul2 : (prec * 2).toNat = prec.toNat * 2 := by
              rw [BitVec.toNat_mul, show (2 : BitVec 64).toNat = 2 from rfl,
                Nat.mod_eq_of_lt (by omega)]
            exact hBack (prec * 2) mG (by omega)
              ⟨stG, vw0', vw1', by omega, hwfG, hExt0G,
                hc0', hu0', hc1', hu1', by framecalc using hzw0G⟩
        · subst h0
          have hExt0G := PoolState.Extends.trans hExt0F hExtFG
          have hz0 := q_acbAt_to_slot_sep
            (by framecalc using hmG : (AcbAt stF zw vw0' ⋆ _) mG)
          fbranch hrf2Fail hrf2Ok
          · wp_unfold
            exact hBrk 0#64 prec mG ⟨stG, Or.inr (Or.inl rfl), hwfG, hExt0G,
              fun h => absurd h (by decide), fun h => absurd h (by decide),
              by framecalc using hz0⟩
          · exact absurd rfl hrf2Ok
    · subst h0
      have hExt0F := PoolState.Extends.trans hExt0E hExtEF
      have hz1 := q_acbAt_to_slot_sep
        (by framecalc using hmF : (AcbAt stE (zw + 80#64) vw1 ⋆ _) mF)
      fbranch hrf1Fail hrf1Ok
      · wp_unfold
        exact hBrk 0#64 prec mF ⟨stF, Or.inr (Or.inl rfl), hwfF, hExt0F,
          fun h => absurd h (by decide), fun h => absurd h (by decide),
          by framecalc using hz1⟩
      · exact absurd rfl hrf1Ok
  · intro _ hJafter
    fbranch hge256 hlt256
    · have hldPoly : loadVal mD i64 ctxPtr = some polyPtr :=
        qqbarCtxPtrs_load_poly (by framecalc using hzw1D :
          (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stD ar
            (scrPtr + BitVec.ofNat 64 (160 + 80)) (scrCap - (160 + 80)) ⋆ _) mD)
      have hldAr : loadVal mD i64 (polyPtr + 8#64) = some arenaPtr :=
        qqbarCtxPtrs_load_arena (by framecalc using hzw1D :
          (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stD ar
            (scrPtr + BitVec.ofNat 64 (160 + 80)) (scrCap - (160 + 80)) ⋆ _) mD)
      have hldTop : loadVal mD i64 (arenaPtr + 8#64) =
          some (BitVec.ofNat 64 ar.top) :=
        qqbarCtxPtrs_load_arena_top (by framecalc using hzw1D :
          (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stD ar
            (scrPtr + BitVec.ofNat 64 (160 + 80)) (scrCap - (160 + 80)) ⋆ _) mD)
      have hEnt := qqbarCtxPtrs_enter_frame (by framecalc using hzw1D :
        (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stD ar
          (scrPtr + BitVec.ofNat 64 (160 + 80)) (scrCap - (160 + 80)) ⋆ _) mD)
      obtain ⟨h240c, h240p, h240f, hAr0⟩ := qqbarCtxPtrs_unpack
        (by framecalc using hEnt :
          (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stD
            ar.clearRetired (scrPtr + BitVec.ofNat 64 (160 + 80))
            (scrCap - (160 + 80)) ⋆ _) mD)
      wp_unfold; refine ⟨polyPtr, hldPoly, arenaPtr, hldAr,
        BitVec.ofNat 64 ar.top, hldTop, ?_⟩
      refine wp_call_spec hArenaAlloc ?_; dsimp only [vals, Arg.val]
      refine ⟨ar.clearRetired, _, har,
        by framecalc using hAr0, fun cy mA1 hcyRes => ?_⟩
      dsimp only
      have hal104 :
          (((if (104#64 : BitVec 64).toNat = 0 then 8
             else (104#64 : BitVec 64).toNat) + 7) / 8) * 8 = 104 := by decide
      rw [show (104 : BitVec 64) = 104#64 from rfl, hal104] at hcyRes
      refine wp_join_vars1 (fun isConj mF1 =>
        ∃ (stF1 : PoolState) (arF1 : ArenaState) (dDead : BitVec 64 → Prop),
          stF1.Wf ∧ st.Extends stF1 ∧ arF1.Wf ∧
          ar.clearRetired.Extends arF1 ∧
          ar.clearRetired.Conserves arF1 (fun _ => False) dDead ∧
          (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stF1 arF1
            (scrPtr + BitVec.ofNat 64 (160 + 80)) (scrCap - (160 + 80)) ⋆
           MemDom dDead ⋆ MemDom ar.retired ⋆
           QqbarCmpPairDom stF1 xPtr yPtr Px Py zx zy dX dY ⋆
           AcbAt stF1 zw vw0 ⋆ AcbAt stF1 (zw + 80#64) vw1 ⋆
           ArbSlot aw ⋆ ArbSlot (aw + 40#64) ⋆ R) mF1) ?_ ?_
      · rintro _ isConj mF1 ⟨stF1, arF1, dDead, hwfF1, hExt0F1, harF1, hExtArF1,
          hConsF1, hmF1⟩
        have hcov : ∀ a, (dDead a ∨ arF1.retired a) ↔
            inRange (ar.bufPtr + BitVec.ofNat 64 ar.top)
              (arF1.top - ar.top) a := fun a => by
          simpa [ArenaState.clearRetired, ArenaState.Delta] using hConsF1 a
        obtain ⟨hokRel, hmRel⟩ := qqbarCtxPtrs_release_frame (ar0 := ar) harF1
          hExtArF1.1 hExtArF1.2.1 hExtArF1.2.2.1 hcov
          (by framecalc using hmF1 :
            (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stF1 arF1
              (scrPtr + BitVec.ofNat 64 (160 + 80)) (scrCap - (160 + 80)) ⋆
             MemDom dDead ⋆ MemDom ar.retired ⋆ _) mF1)
        wp_unfold; refine ⟨hokRel, ?_⟩
        generalize storeMem mF1 i64 (arenaPtr + 8#64)
          (BitVec.ofNat 64 ar.top) = mRel at hmRel ⊢
        fbranch hconjYes hconjNo
        · have hz0 := q_acbAt_to_slot_sep
            (by framecalc using hmRel : (AcbAt stF1 zw vw0 ⋆ _) mRel)
          have hz1 := q_acbAt_to_slot_sep
            (by framecalc using hz0 : (AcbAt stF1 (zw + 80#64) vw1 ⋆ _) mRel)
          exact hBrk 0#64 prec mRel ⟨stF1, Or.inr (Or.inl rfl), hwfF1, hExt0F1,
            fun h => absurd h (by decide), fun h => absurd h (by decide),
            by framecalc using hz1⟩
        · exact hJafter mRel ⟨stF1, hwfF1, hExt0F1, by framecalc using hmRel⟩
      · intro _ hJ
        wp_unfold
        fbranch hcyNz hcyZ
        · rcases hcyRes with ⟨h0, _⟩ | ⟨hcyEq, _, _, har1, hExtB1, hmA1⟩
          · exact absurd h0 hcyNz
          have hhdr := sep_mono (P' := QqbarHdrSlot cy)
            (fun _ h => q_region104_to_qqbarHdrSlot h)
            (by framecalc using hmA1 : (region cy 104 ⋆ _) mA1)
          refine wp_call_spec hInit ?_; dsimp only [vals, Arg.val]
          refine ⟨_, by framecalc using hhdr, fun mA2 hmA2 => ?_⟩
          have hSlotCy := qc_emptySlot_to_withDom_slot
            (by framecalc using hmA2 : (QqbarEmptySlot cy ⋆ _) mA2)
          have hctxA2 := qqbarCtxPtrs_pack h240c h240p h240f
            (by framecalc using hSlotCy :
              (cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆
               cell64 polyPtr poolPtr ⋆ cell64 (polyPtr + 8#64) arenaPtr ⋆
               cell64 arbPtr poolPtr ⋆
               cell64 (arbPtr + 8#64) (scrPtr + BitVec.ofNat 64 (160 + 80)) ⋆
               cell64 (arbPtr + 16#64) (BitVec.ofNat 64 (scrCap - (160 + 80))) ⋆
               BiPool.At poolPtr stD ⋆
               FlintArenaAt arenaPtr (ar.clearRetired.bump 104) ⋆
               region (scrPtr + BitVec.ofNat 64 (160 + 80)) (scrCap - (160 + 80)) ⋆ _) mA2)
          have hCons1 := qc_conserves_bump (ar0 := ar.clearRetired)
            (al := 104) (d := inRange cy 104) (fun a => by rw [hcyEq])
          have hJout := hJ
          dsimp only
          refine wp_join_vars1 (fun isConj mF1 =>
            ∃ (stF1 : PoolState) (arF1 : ArenaState) (dDead : BitVec 64 → Prop),
              stF1.Wf ∧ st.Extends stF1 ∧ arF1.Wf ∧
              ar.clearRetired.Extends arF1 ∧
              ar.clearRetired.Conserves arF1 (fun _ => False) dDead ∧
              (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stF1 arF1
                (scrPtr + BitVec.ofNat 64 (160 + 80)) (scrCap - (160 + 80)) ⋆
               MemDom dDead ⋆ MemDom ar.retired ⋆
               QqbarCmpPairDom stF1 xPtr yPtr Px Py zx zy dX dY ⋆
               AcbAt stF1 zw vw0 ⋆ AcbAt stF1 (zw + 80#64) vw1 ⋆
               ArbSlot aw ⋆ ArbSlot (aw + 40#64) ⋆ R) mF1) ?_ ?_
          · intro _ isConj mF1 hM; wp_unfold; exact hJout isConj mF1 hM
          · intro _ hJ
            refine qc_conj_cmpPair_call hConj hwfD har1
              (by framecalc using hctxA2 :
                (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stD
                  (ar.clearRetired.bump 104) (scrPtr + BitVec.ofNat 64 (160 + 80))
                  (scrCap - (160 + 80)) ⋆
                 WithDom (QqbarSlot cy) (inRange cy 104) ⋆
                 QqbarCmpPairDom stD xPtr yPtr Px Py zx zy dX dY ⋆ _) mA2)
              (fun rcC stC1 arC1 dCy1 mC1 _ hwfC1 hExtDC1 harC1 hExtArC1
                hConsC1 => ⟨?_, ?_⟩)
            · rintro rfl PrC hmC1
              have hExt0C1 := PoolState.Extends.trans hExt0D hExtDC1
              have hExtAr0C1 := ArenaState.Extends.trans hExtB1 hExtArC1
              have hCons0C1 :=
                ArenaState.Conserves.trans hExtB1 hExtArC1 harC1
                  hCons1 hConsC1
              have hzw0C1 := sep_mono (P' := AcbAt stC1 zw vw0)
                (fun _ h => q_acbAt_mono hExtDC1 h)
                (by framecalc using hmC1 : (AcbAt stD zw vw0 ⋆ _) mC1)
              have hzw1C1 := sep_mono (P' := AcbAt stC1 (zw + 80#64) vw1)
                (fun _ h => q_acbAt_mono hExtDC1 h)
                (by framecalc using hzw0C1 : (AcbAt stD (zw + 80#64) vw1 ⋆ _) mC1)
              fbranch hconjOk hconjFail
              · refine qc_equal_cmpPair_call hEqual hwfC1 harC1
                  (by framecalc using hzw1C1)
                  (fun rcEq stE1 mE1 _ hwfE1 hExtCE1 hmE1 => ?_)
                have hExt0E1 := PoolState.Extends.trans hExt0C1 hExtCE1
                have hzw0E1 := sep_mono (P' := AcbAt stE1 zw vw0)
                  (fun _ h => q_acbAt_mono hExtCE1 h)
                  (by framecalc using hmE1 : (AcbAt stC1 zw vw0 ⋆ _) mE1)
                have hzw1E1 := sep_mono (P' := AcbAt stE1 (zw + 80#64) vw1)
                  (fun _ h => q_acbAt_mono hExtCE1 h)
                  (by framecalc using hzw0E1 : (AcbAt stC1 (zw + 80#64) vw1 ⋆ _) mE1)
                fbranch heqYes heqNo
                · exact hJ 1#64 mE1 ⟨stE1, arC1, dCy1, hwfE1, hExt0E1,
                    harC1, hExtAr0C1, hCons0C1, by framecalc using hzw1E1⟩
                · exact hJ 0#64 mE1 ⟨stE1, arC1, dCy1, hwfE1, hExt0E1,
                    harC1, hExtAr0C1, hCons0C1, by framecalc using hzw1E1⟩
              · exact absurd hconjFail (by decide)
            · rintro rfl hmC1
              have hExt0C1 := PoolState.Extends.trans hExt0D hExtDC1
              have hExtAr0C1 := ArenaState.Extends.trans hExtB1 hExtArC1
              have hCons0C1 :=
                ArenaState.Conserves.trans hExtB1 hExtArC1 harC1
                  hCons1 hConsC1
              have hzw0C1 := sep_mono (P' := AcbAt stC1 zw vw0)
                (fun _ h => q_acbAt_mono hExtDC1 h)
                (by framecalc using hmC1 : (AcbAt stD zw vw0 ⋆ _) mC1)
              have hzw1C1 := sep_mono (P' := AcbAt stC1 (zw + 80#64) vw1)
                (fun _ h => q_acbAt_mono hExtDC1 h)
                (by framecalc using hzw0C1 : (AcbAt stD (zw + 80#64) vw1 ⋆ _) mC1)
              fbranch hconjOk hconjFail
              · exact absurd rfl hconjOk
              · exact hJ 0#64 mC1 ⟨stC1, arC1, dCy1, hwfC1, hExt0C1,
                  harC1, hExtAr0C1, hCons0C1, by framecalc using hzw1C1⟩
        · rcases hcyRes with ⟨_, hmA1⟩ | ⟨_, hne, _⟩
          · have hctxA1 := qqbarCtxPtrs_pack h240c h240p h240f
              (by framecalc using hmA1 :
                (cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆
                 cell64 polyPtr poolPtr ⋆ cell64 (polyPtr + 8#64) arenaPtr ⋆
                 cell64 arbPtr poolPtr ⋆
                 cell64 (arbPtr + 8#64) (scrPtr + BitVec.ofNat 64 (160 + 80)) ⋆
                 cell64 (arbPtr + 16#64) (BitVec.ofNat 64 (scrCap - (160 + 80))) ⋆
                 BiPool.At poolPtr stD ⋆ FlintArenaAt arenaPtr ar.clearRetired ⋆
                 region (scrPtr + BitVec.ofNat 64 (160 + 80)) (scrCap - (160 + 80)) ⋆ _) mA1)
            exact hJ 0#64 mA1 ⟨stD, ar.clearRetired, fun _ => False,
              hwfD, hExt0D, har,
              ArenaState.Extends.refl _, ArenaState.Conserves.refl _ _,
              by rw [memDom_empty]; framecalc using hctxA1⟩
          · exact absurd hcyZ hne
    · wp_unfold
      exact hJafter mD ⟨stD, hwfD, hExt0D, by framecalc using hzw1D⟩

private def qcCmpAbsImLoopExpr {rs : List Ty} (ctxPtr arbPtr xPtr yPtr zw aw : BitVec 64)
    (JBrk : Cont [i64, i64]) : Expr Val Cont rs :=
  Expr.group (sig := [[i64]]) (fun Js => Blocks.cons (fun p => Expr.let_
    { sig := [i64, i64], code := OpCode.cmp CmpOp.ule i64 Ty.bool rfl, args := (Arg.var p.fst,
      Arg.imm 4096, ()) } fun p_1 =>
    Expr.jnz (Arg.var p_1.fst) (Expr.load i64 (Arg.var arbPtr) fun ld => Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.imm 0, Arg.imm 80,
      ()) } fun p_2 => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var zw, Arg.var p_2.fst,
      ()) } fun p_3 => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p_3.fst, Arg.imm 40,
      ()) } fun p_4 =>
    Expr.call (as := [i64, i64, i64]) (bs := [i64]) "arb_abs" (Arg.var ld, Arg.var aw,
    Arg.var p_4.fst, ()) fun p_5 => Expr.let_
    { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl, args := (Arg.var p_5.fst,
      Arg.imm 0, ()) } fun p_6 =>
    Expr.jnz (Arg.var p_6.fst)
    (Expr.jump JBrk (Arg.var (BitVec.signExtend 64 0#32), Arg.var p.fst, ()))
    (Expr.load i64 (Arg.var arbPtr) fun ld => Expr.let_
    { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 1, ()) } fun p_7 => Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p_7.fst, Arg.imm 40,
      ()) } fun p_8 => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var aw, Arg.var p_8.fst,
      ()) } fun p_9 => Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.imm 1, Arg.imm 80,
      ()) } fun p_10 => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var zw, Arg.var p_10.fst,
      ()) } fun p_11 => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p_11.fst, Arg.imm 40,
      ()) } fun p_12 =>
    Expr.call (as := [i64, i64, i64]) (bs := [i64]) "arb_abs" (Arg.var ld, Arg.var p_9.fst,
    Arg.var p_12.fst, ()) fun p_13 => Expr.let_
    { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
      args := (Arg.var p_13.fst, Arg.imm 0, ()) } fun p_14 =>
    Expr.jnz (Arg.var p_14.fst)
    (Expr.jump JBrk (Arg.var (BitVec.signExtend 64 0#32), Arg.var p.fst, ())) (Expr.let_
    { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 1, ()) } fun p_15 => Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p_15.fst, Arg.imm 40,
      ()) } fun p_16 => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var aw, Arg.var p_16.fst,
      ()) } fun p_17 =>
    Expr.call (as := [i64, i64, i64]) (bs := [i64]) "arb_lt" (Arg.var arbPtr, Arg.var aw,
    Arg.var p_17.fst, ()) fun p_18 => Expr.let_
    { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl,
      args := (Arg.var p_18.fst, Arg.imm 0, ()) } fun p_19 =>
    Expr.jnz (Arg.var p_19.fst) (Expr.let_
    { sig := [i32], code := OpCode.neg i32, args := (Arg.imm 1, ()) } fun p_20 => Expr.let_
    { sig := [i32], code := OpCode.sext 32 64, args := (Arg.var p_20.fst, ()) } fun p_21 =>
    Expr.jump JBrk (Arg.var p_21.fst, Arg.var p.fst, ())) (Expr.let_
    { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 1, ()) } fun p_20 => Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p_20.fst, Arg.imm 40,
      ()) } fun p_21 => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var aw, Arg.var p_21.fst,
      ()) } fun p_22 =>
    Expr.call (as := [i64, i64, i64]) (bs := [i64]) "arb_gt" (Arg.var arbPtr, Arg.var aw,
    Arg.var p_22.fst, ()) fun p_23 => Expr.let_
    { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl,
      args := (Arg.var p_23.fst, Arg.imm 0, ()) } fun p_24 =>
    Expr.jnz (Arg.var p_24.fst) (Expr.let_
    { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 1, ()) } fun p_25 =>
    Expr.jump JBrk (Arg.var p_25.fst, Arg.var p.fst,
    ())) (qcCmpConjRefExpr ctxPtr arbPtr xPtr yPtr zw p.fst JBrk Js.fst)))))
    (Expr.jump JBrk (Arg.var (BitVec.signExtend 64 0#32), Arg.var p.fst,
    ()))) Blocks.nil) fun Js => Expr.jump Js.fst (Arg.imm 128, ())

private theorem qc_cmp_abs_im_loop_wp {rs : List Ty} {Γ : Env}
    (hArbAbs : Γ.Has "arb_abs" arbAbsFullSpec)
    (hArbLt : Γ.Has "arb_lt" arbLtFullSpec)
    (hArbGt : Γ.Has "arb_gt" arbGtFullSpec)
    (hArenaAlloc : Γ.Has "fmpz_poly_arena_alloc" fmpzPolyArenaAllocSpec)
    (hInit : Γ.Has "qqbar_init" qqbarInitSpec)
    (hConj : Γ.Has "qqbar_conj" qqbarConjFullSpec)
    (hEqual : Γ.Has "qqbar_equal" qqbarEqualFullSpec)
    (hRefine : Γ.Has "qqbar_refine_enclosure" qqbarRefineEnclosureFullSpec)
    {ctxPtr polyPtr arbPtr poolPtr arenaPtr scrPtr xPtr yPtr zw aw : BitVec 64}
    {scrCap : Nat} {st st3 : PoolState} {ar : ArenaState}
    {Px Py : FmpzPoly} {zx zy : CComplex} {encX encY : AcbVal}
    {dX dY : BitVec 64 → Prop} {R : Mem 64 → Prop} {m7 : Mem 64}
    {Q : Post rs} {X : XPost} {JBrk : Cont [i64, i64]}
    (har : ar.Wf) (hwf3 : st3.Wf) (hExt03 : st.Extends st3)
    (h80_1 : BitVec.signExtend 64 (1 : BitVec 32) * 80 = 80#64)
    (h40_1 : BitVec.signExtend 64 (1 : BitVec 32) * 40 = 40#64)
    (hconX : encX.contains zx)
    (huniqX : ∀ u : CComplex, encX.contains u → evalZPolyC Px u = (0, 0) → u = zx)
    (hconY : encY.contains zy)
    (huniqY : ∀ u : CComplex, encY.contains u → evalZPolyC Py u = (0, 0) → u = zy)
    (hm7 : (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st3 ar
      (scrPtr + BitVec.ofNat 64 (160 + 80)) (scrCap - (160 + 80)) ⋆
      QqbarCmpPairDom st3 xPtr yPtr Px Py zx zy dX dY ⋆
      AcbAt st3 zw encX ⋆ AcbAt st3 (zw + 80#64) encY ⋆
      ArbSlot aw ⋆ ArbSlot (aw + 40#64) ⋆ R) m7)
    (hBrk : ∀ cmpAbs p' mB,
      (∃ stF : PoolState,
        (cmpAbs = BitVec.ofInt 64 (-1) ∨ cmpAbs = 0#64 ∨ cmpAbs = 1#64) ∧
        stF.Wf ∧ st.Extends stF ∧
        (cmpAbs = BitVec.ofInt 64 (-1) → cRealAbs zx.2 < cRealAbs zy.2) ∧
        (cmpAbs = 1#64 → cRealAbs zy.2 < cRealAbs zx.2) ∧
        (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stF ar
          (scrPtr + BitVec.ofNat 64 (160 + 80)) (scrCap - (160 + 80)) ⋆
         QqbarCmpPairDom stF xPtr yPtr Px Py zx zy dX dY ⋆
         AcbSlot zw ⋆ AcbSlot (zw + 80#64) ⋆
         ArbSlot aw ⋆ ArbSlot (aw + 40#64) ⋆ R) mB) → JBrk (cmpAbs, p', ()) mB) :
    wp Γ Q X (qcCmpAbsImLoopExpr ctxPtr arbPtr xPtr yPtr zw aw JBrk) m7 := by
  unfold qcCmpAbsImLoopExpr
  refine wp_loop_vars1 (fun prec => 4097 - prec.toNat)
    (fun prec mL =>
      ∃ (stL : PoolState) (vw0 vw1 : AcbVal),
        1 ≤ prec.toNat ∧ stL.Wf ∧ st.Extends stL ∧
        vw0.contains zx ∧
        (∀ u : CComplex, vw0.contains u → evalZPolyC Px u = (0, 0) → u = zx) ∧
        vw1.contains zy ∧
        (∀ u : CComplex, vw1.contains u → evalZPolyC Py u = (0, 0) → u = zy) ∧
        (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stL ar
          (scrPtr + BitVec.ofNat 64 (160 + 80)) (scrCap - (160 + 80)) ⋆
         QqbarCmpPairDom stL xPtr yPtr Px Py zx zy dX dY ⋆
         AcbAt stL zw vw0 ⋆ AcbAt stL (zw + 80#64) vw1 ⋆
         ArbSlot aw ⋆ ArbSlot (aw + 40#64) ⋆ R) mL) ?_ ?_
  · rintro _ prec mL hBack ⟨stL, vw0, vw1, hprecPos, hwfL, hExtL, hcon0, huniq0, hcon1, huniq1, hmL⟩
    dsimp only [Blocks.get]
    fbranch hprecLe hprecGt
    · have hprecNat : prec.toNat ≤ 4096 := hprecLe
      have hldPool1 : loadVal mL i64 arbPtr = some poolPtr :=
        arbCtxPtrs_load_pool (qqbarCtxPtrs_to_arbCtx (by framecalc using hmL :
          (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stL ar
            (scrPtr + BitVec.ofNat 64 (160 + 80)) (scrCap - (160 + 80)) ⋆ _) mL))
      wp_unfold; refine ⟨poolPtr, hldPool1, ?_⟩
      refine qc_arb_abs_imag_call hArbAbs hwfL hcon0 (by framecalc using hmL)
        (fun r1 stA va0 mA _ hwfA hExtLA => ⟨?_, ?_⟩)
      · rintro rfl hAbs0 hmA
        have hExt0A := PoolState.Extends.trans hExtL hExtLA
        have hzw1A := sep_mono (P' := AcbAt stA (zw + 80#64) vw1)
          (fun _ h => q_acbAt_mono hExtLA h)
          (by framecalc using hmA : (AcbAt stL (zw + 80#64) vw1 ⋆ _) mA)
        fbranch hr1Fail hr1Ok
        · exact absurd hr1Fail (by decide)
        · have hldPool2 : loadVal mA i64 arbPtr = some poolPtr :=
            arbCtxPtrs_load_pool (qqbarCtxPtrs_to_arbCtx (by framecalc using hzw1A :
              (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stA ar
                (scrPtr + BitVec.ofNat 64 (160 + 80)) (scrCap - (160 + 80)) ⋆ _) mA))
          wp_unfold; rw [h40_1]
          refine ⟨poolPtr, hldPool2, ?_⟩
          refine qc_arb_abs_imag_call hArbAbs hwfA hcon1 (by framecalc using hzw1A)
            (fun r2 stB va1 mB _ hwfB hExtAB => ⟨?_, ?_⟩)
          · rintro rfl hAbs1 hmB
            have hExt0B := PoolState.Extends.trans hExt0A hExtAB
            have hzw0B := sep_mono (P' := AcbAt stB zw vw0)
              (fun _ h => q_acbAt_mono hExtAB h)
              (by framecalc using hmB : (AcbAt stA zw vw0 ⋆ _) mB)
            have hva0B := sep_mono (P' := ArbAt stB aw va0)
              (fun _ h => q_arbAt_mono hExtAB h)
              (by framecalc using hzw0B : (ArbAt stA aw va0 ⋆ _) mB)
            fbranch hr2Fail hr2Ok
            · exact absurd hr2Fail (by decide)
            · wp_unfold; rw [h40_1]
              refine qc_arb_lt_disj_call hArbLt hwfB (by framecalc using hva0B)
                (fun ltRc stC mC hlt01 hwfC hExtBC hltSound hmC => ?_)
              have hExt0C := PoolState.Extends.trans hExt0B hExtBC
              fbranch hltTrue hltFalse
              · wp_unfold
                have hlt1 : ltRc = 1#64 := by
                  rcases hlt01 with h0 | h1; exact absurd h0 hltTrue; exact h1
                have ha0 := q_arbAt_to_slot_sep (by framecalc using hmC : (ArbAt stC aw va0 ⋆ _) mC)
                have ha1 :=
                  q_arbAt_to_slot_sep (by framecalc using ha0 : (ArbAt stC (aw + 40#64) va1 ⋆ _) mC)
                have hz0 := q_acbAt_to_slot_sep (by framecalc using ha1 : (AcbAt stB zw vw0 ⋆ _) mC)
                have hz1 :=
                  q_acbAt_to_slot_sep (by framecalc using hz0 : (AcbAt stB (zw + 80#64) vw1 ⋆ _) mC)
                exact hBrk (BitVec.ofInt 64 (-1)) prec mC ⟨stC, Or.inl rfl, hwfC, hExt0C,
                  fun _ => hltSound hlt1 (cRealAbs zx.2) (cRealAbs zy.2) hAbs0 hAbs1,
                  fun h => absurd h (by decide), by framecalc using hz1⟩
              · wp_unfold; rw [h40_1]
                refine qc_arb_gt_disj_call hArbGt hwfC (by framecalc using hmC)
                  (fun gtRc stD mD hgt01 hwfD hExtCD hgtSound hmD => ?_)
                have hExt0D := PoolState.Extends.trans hExt0C hExtCD
                have hExtBD := PoolState.Extends.trans hExtBC hExtCD
                have hzw0D := sep_mono (P' := AcbAt stD zw vw0)
                  (fun _ h => q_acbAt_mono hExtBD h)
                  (by framecalc using hmD : (AcbAt stB zw vw0 ⋆ _) mD)
                have hzw1D := sep_mono (P' := AcbAt stD (zw + 80#64) vw1)
                  (fun _ h => q_acbAt_mono hExtBD h)
                  (by framecalc using hzw0D : (AcbAt stB (zw + 80#64) vw1 ⋆ _) mD)
                fbranch hgtTrue hgtFalse
                · wp_unfold
                  have hgt1 : gtRc = 1#64 := by
                    rcases hgt01 with h0 | h1; exact absurd h0 hgtTrue; exact h1
                  have hz0 :=
                    q_acbAt_to_slot_sep (by framecalc using hzw1D : (AcbAt stD zw vw0 ⋆ _) mD)
                  have hz1 :=
                    q_acbAt_to_slot_sep (by
                    framecalc using hz0 : (AcbAt stD (zw + 80#64) vw1 ⋆ _) mD)
                  exact hBrk 1#64 prec mD ⟨stD, Or.inr (Or.inr rfl), hwfD, hExt0D,
                    fun h => absurd h (by decide),
                    fun _ => hgtSound hgt1 (cRealAbs zx.2) (cRealAbs zy.2) hAbs0 hAbs1,
                    by framecalc using hz1⟩
                · exact qc_cmp_conj_and_refine_wp hArenaAlloc hInit hConj hEqual hRefine
                    har hwfD hExt0D hprecPos hprecNat h80_1 hcon0 huniq0 hcon1 huniq1
                    (by framecalc using hzw1D) hBrk hBack
          · rintro rfl hmB
            have hExt0B := PoolState.Extends.trans hExt0A hExtAB
            have hz0 := q_acbAt_to_slot_sep (by framecalc using hmB : (AcbAt stA zw vw0 ⋆ _) mB)
            have hz1 :=
              q_acbAt_to_slot_sep (by framecalc using hz0 : (AcbAt stB (zw + 80#64) vw1 ⋆ _) mB)
            have ha0 := q_arbAt_to_slot_sep (by framecalc using hz1 : (ArbAt stA aw va0 ⋆ _) mB)
            fbranch hr2Fail hr2Ok
            · wp_unfold
              exact hBrk 0#64 prec mB ⟨stB, Or.inr (Or.inl rfl), hwfB, hExt0B,
                fun h => absurd h (by decide), fun h => absurd h (by decide),
                by framecalc using ha0⟩
            · exact absurd rfl hr2Ok
      · rintro rfl hmA
        have hExt0A := PoolState.Extends.trans hExtL hExtLA
        have hz0 := q_acbAt_to_slot_sep (by framecalc using hmA : (AcbAt stA zw vw0 ⋆ _) mA)
        have hz1 :=
          q_acbAt_to_slot_sep (by framecalc using hz0 : (AcbAt stL (zw + 80#64) vw1 ⋆ _) mA)
        fbranch hr1Fail hr1Ok
        · wp_unfold
          exact hBrk 0#64 prec mA ⟨stA, Or.inr (Or.inl rfl), hwfA, hExt0A,
            fun h => absurd h (by decide), fun h => absurd h (by decide),
            by framecalc using hz1⟩
        · exact absurd rfl hr1Ok
    · wp_unfold
      have hz0 := q_acbAt_to_slot_sep (by framecalc using hmL : (AcbAt stL zw vw0 ⋆ _) mL)
      have hz1 := q_acbAt_to_slot_sep (by framecalc using hz0 : (AcbAt stL (zw + 80#64) vw1 ⋆ _) mL)
      exact hBrk 0#64 prec mL ⟨stL, Or.inr (Or.inl rfl), hwfL, hExtL,
        fun h => absurd h (by decide), fun h => absurd h (by decide),
        by framecalc using hz1⟩
  · intro _ hJ; wp_unfold
    exact hJ 128#64 m7 ⟨st3, encX, encY, by decide, hwf3, hExt03,
      hconX, huniqX, hconY, huniqY, by framecalc using hm7⟩

theorem qqbar_cmp_root_order_wp (Γ : Env)
    (hIsReal : Γ.Has "qqbar_is_real" qqbarIsRealFullSpec)
    (hCmpRe : Γ.Has "qqbar_cmp_re" qqbarCmpReFullSpec)
    (hCmpIm : Γ.Has "qqbar_cmp_im" qqbarCmpImFullSpec)
    (hScrAlloc : Γ.Has "arb_ctx_alloc" arbCtxAllocSpec)
    (hAcbSet : Γ.Has "acb_set" acbSetFullSpec)
    (hArbAbs : Γ.Has "arb_abs" arbAbsFullSpec)
    (hArbLt : Γ.Has "arb_lt" arbLtFullSpec)
    (hArbGt : Γ.Has "arb_gt" arbGtFullSpec)
    (hArenaAlloc : Γ.Has "fmpz_poly_arena_alloc" fmpzPolyArenaAllocSpec)
    (hInit : Γ.Has "qqbar_init" qqbarInitSpec)
    (hConj : Γ.Has "qqbar_conj" qqbarConjFullSpec)
    (hEqual : Γ.Has "qqbar_equal" qqbarEqualFullSpec)
    (hRefine : Γ.Has "qqbar_refine_enclosure" qqbarRefineEnclosureFullSpec) :
    ∀ xs m Q X, qqbarCmpRootOrderSpec xs m Q X →
      Func.wp Γ qqbar_cmp_root_order.body xs m Q X := by
  rintro ⟨ctxPtr, xPtr, yPtr, ⟨⟩⟩ m Q X
    ⟨polyPtr, arbPtr, poolPtr, arenaPtr, scrPtr, scrCap, st, ar, Px, Py, zx, zy, dX, dY, R,
      hwf, har, hm, hQ⟩
  dsimp only [Func.wp, qqbar_cmp_root_order, qqbar_cmp_root_order_body]
  -- 1. `rx = qqbar_is_real(ctx, x)`, `ry = qqbar_is_real(ctx, y)`
  obtain ⟨hxyEq, hmX⟩ := qc_cmpPair_unpack_x (by framecalc using hm :
    (QqbarCmpPairDom st xPtr yPtr Px Py zx zy dX dY ⋆ _) m)
  refine wp_call_spec hIsReal ?_; dsimp only [vals, Arg.val]
  refine ⟨polyPtr, arbPtr, poolPtr, arenaPtr, scrPtr, scrCap, st, ar, Px, zx, dX,
    QqbarUnaryDomRest st xPtr yPtr Py zy dY ⋆ R, hwf, har, by framecalc using hmX,
    fun rx st1 m1 hrx01 hwf1 hExt1 hrxReal hm1 => ?_⟩
  dsimp only
  have hm1Pair : (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st1 ar scrPtr scrCap ⋆
      QqbarCmpPairDom st1 xPtr yPtr Px Py zx zy dX dY ⋆ R) m1 := by
    have hRest1 := sep_mono (P' := QqbarUnaryDomRest st1 xPtr yPtr Py zy dY)
      (fun _ h => QqbarUnaryDomRest.mono hExt1 h)
      (by framecalc using hm1 : (QqbarUnaryDomRest st xPtr yPtr Py zy dY ⋆ _) m1)
    have hP := qc_cmpPair_pack_x hxyEq (by framecalc using hRest1 :
      (WithDom (QqbarIsoAt st1 xPtr Px zx) dX ⋆ QqbarUnaryDomRest st1 xPtr yPtr Py zy dY ⋆ _) m1)
    framecalc using hP
  obtain ⟨_, hmY⟩ := qc_cmpPair_unpack_y (by framecalc using hm1Pair :
    (QqbarCmpPairDom st1 xPtr yPtr Px Py zx zy dX dY ⋆ _) m1)
  refine wp_call_spec hIsReal ?_; dsimp only [vals, Arg.val]
  refine ⟨polyPtr, arbPtr, poolPtr, arenaPtr, scrPtr, scrCap, st1, ar, Py, zy,
    if xPtr = yPtr then dX else dY, QqbarUnaryDomRest st1 yPtr xPtr Px zx dX ⋆ R,
    hwf1, har, by framecalc using hmY, fun ry st2 m2 hry01 hwf2 hExt12 hryReal hm2 => ?_⟩
  dsimp only
  have hExt02 := PoolState.Extends.trans hExt1 hExt12
  have hm2Pair : (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st2 ar scrPtr scrCap ⋆
      QqbarCmpPairDom st2 xPtr yPtr Px Py zx zy dX dY ⋆ R) m2 := by
    have hRest2 := sep_mono (P' := QqbarUnaryDomRest st2 yPtr xPtr Px zx dX)
      (fun _ h => QqbarUnaryDomRest.mono hExt12 h)
      (by framecalc using hm2 : (QqbarUnaryDomRest st1 yPtr xPtr Px zx dX ⋆ _) m2)
    have hP := qc_cmpPair_pack_y hxyEq (by framecalc using hRest2 :
      (WithDom (QqbarIsoAt st2 yPtr Py zy) (if xPtr = yPtr then dX else dY) ⋆
        QqbarUnaryDomRest st2 yPtr xPtr Px zx dX ⋆ _) m2)
    framecalc using hP
  fbranch hneReal heqReal
  · fjoin_vars (inv := fun (rv : BitVec 32) mJ =>
        mJ = m2 ∧ ((rv = BitVec.ofInt 32 (-1) ∧ zx.2 = 0) ∨ (rv = 1#32 ∧ zy.2 = 0)))
    · rintro ⟨rfl, ⟨rfl, hzx0⟩ | ⟨rfl, hzy0⟩⟩
      · wp_unfold
        exact hQ (BitVec.signExtend 64 (BitVec.ofInt 32 (-1))) st2 _ hwf2 hExt02
          ⟨Or.inl (by decide), fun _ => Or.inl hzx0, fun h => absurd h (by decide)⟩ hm2Pair
      · wp_unfold
        exact hQ (BitVec.signExtend 64 1#32) st2 _ hwf2 hExt02
          ⟨Or.inr (Or.inr (by decide)), fun h => absurd h (by decide), fun _ => Or.inl hzy0⟩ hm2Pair
    · fbranch hrxNz hrxZ
      · wp_unfold
        have hrx1 : rx = 1#64 := by rcases hrx01 with h0 | h1; exact absurd h0 hrxNz; exact h1
        exact hJ (-1#32) m2 ⟨rfl, Or.inl ⟨by decide, hrxReal hrx1⟩⟩
      · wp_unfold
        have hry1 : ry = 1#64 := by
          rcases hry01 with h0 | h1; exact absurd (hrxZ.trans h0.symm) hneReal; exact h1
        exact hJ 1#32 m2 ⟨rfl, Or.inr ⟨rfl, hryReal hry1⟩⟩
  · -- 2. `cr = qqbar_cmp_re(ctx, x, y)`
    refine wp_call_spec hCmpRe ?_; dsimp only [vals, Arg.val]
    refine ⟨polyPtr, arbPtr, poolPtr, arenaPtr, scrPtr, scrCap, st2, ar, Px, Py, zx, zy, dX, dY, R,
      hwf2, har, hm2Pair, fun cr st3 m3 hcr hwf3 hExt23 hcrLt hcrGt hm3 => ?_⟩
    dsimp only
    have hExt03 := PoolState.Extends.trans hExt02 hExt23
    fbranch hcrNz hcrZ
    · wp_unfold
      rcases hcr with rfl | rfl | rfl
      · have h0m : (0#64 : BitVec 64) - BitVec.ofInt 64 (-1) = 1#64 := by decide
        exact hQ (0#64 - BitVec.ofInt 64 (-1)) st3 m3 hwf3 hExt03
          ⟨Or.inr (Or.inr h0m), fun h => absurd (h0m.symm.trans h) (by decide),
            fun _ => Or.inr (Or.inl (hcrLt rfl))⟩ hm3
      · exact absurd rfl hcrNz
      · have h0m : (0#64 : BitVec 64) - 1#64 = BitVec.ofInt 64 (-1) := by decide
        exact hQ (0#64 - 1#64) st3 m3 hwf3 hExt03
          ⟨Or.inl h0m, fun _ => Or.inr (Or.inl (hcrGt rfl)),
            fun h => absurd (h0m.symm.trans h) (by decide)⟩ hm3
    · fbranch hrxReal2 hbothNonreal
      · wp_unfold
        exact hQ 0#64 st3 m3 hwf3 hExt03
          ⟨Or.inr (Or.inl rfl), fun h => absurd h (by decide), fun h => absurd h (by decide)⟩ hm3
      · -- 3. Unified scratch allocs for `zw[2]` (160 B) and `aw[2]` (80 B)
        obtain ⟨hcap58, hscrPos, hscrFit, hu3⟩ := qqbarCtxPtrs_unpack (by framecalc using hm3 :
          (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st3 ar scrPtr scrCap ⋆ _) m3)
        have hldArb : loadVal m3 i64 (ctxPtr + 8#64) = some arbPtr :=
          loadVal_cell64 (by framecalc using hu3)
        have hldS0 : loadVal m3 i64 (arbPtr + 8#64) = some scrPtr :=
          loadVal_cell64 (by framecalc using hu3)
        have hldC0 : loadVal m3 i64 (arbPtr + 16#64) = some (BitVec.ofNat 64 scrCap) :=
          loadVal_cell64 (by framecalc using hu3)
        wp_unfold; refine ⟨arbPtr, hldArb, scrPtr, hldS0, BitVec.ofNat 64 scrCap, hldC0, ?_⟩
        refine wp_call_spec hScrAlloc ?_; dsimp only [vals, Arg.val]
        refine ⟨poolPtr, scrPtr, scrCap, _, hcap58, hscrPos, hscrFit,
          by framecalc using hu3, fun zw m4 hzwRes => ?_⟩
        dsimp only
        have hal160 :
            (((if (2#64 * 80#64 : BitVec 64).toNat = 0 then 8
               else (2#64 * 80#64 : BitVec 64).toNat) + 7) / 8) * 8 = 160 := by decide
        have hal80 :
            (((if (2#64 * 40#64 : BitVec 64).toNat = 0 then 8
               else (2#64 * 40#64 : BitVec 64).toNat) + 7) / 8) * 8 = 80 := by decide
        rw [show (2 : BitVec 64) * 80 = 2#64 * 80#64 from rfl, hal160] at hzwRes
        have hZwU : ∃ used1 : Nat, used1 ≤ scrCap ∧
            (zw ≠ 0#64 → used1 = 160 ∧ zw = scrPtr) ∧
            (zw = 0#64 → used1 = 0) ∧
            (ArbCtxPtrs arbPtr poolPtr st3 (scrPtr + BitVec.ofNat 64 used1) (scrCap - used1) ⋆
             region scrPtr used1 ⋆ cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆
             cell64 polyPtr poolPtr ⋆ cell64 (polyPtr + 8#64) arenaPtr ⋆
             FlintArenaAt arenaPtr ar ⋆
             QqbarCmpPairDom st3 xPtr yPtr Px Py zx zy dX dY ⋆ R) m4 := by
          rcases hzwRes with ⟨h0, hm4⟩ | ⟨hEq, hNe, h160Le, hm4⟩
          · refine ⟨0, Nat.zero_le _, fun h => absurd h0 h, fun _ => rfl, ?_⟩
            rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, Nat.sub_zero, region_zero]
            have hA := acbCtxPtrs_to_arbCtx hcap58 hscrPos hscrFit
              (by unfold AcbCtxPtrs; framecalc using hm4 :
                (AcbCtxPtrs arbPtr poolPtr st3 scrPtr scrCap ⋆ _) m4)
            framecalc using hA
          · refine ⟨160, h160Le, fun _ => ⟨rfl, hEq⟩, fun h => absurd h hNe, ?_⟩
            have hsub := arbCtxPtrs_sub_bounds hcap58 hscrPos hscrFit h160Le
            have hA := acbCtxPtrs_to_arbCtx hsub.1 hsub.2.1 hsub.2.2
              (by unfold AcbCtxPtrs; framecalc using hm4 :
                (AcbCtxPtrs arbPtr poolPtr st3 (scrPtr + 160#64) (scrCap - 160) ⋆ _) m4)
            framecalc using hA
        obtain ⟨used1, hu1Le, hZwT, hZwF, hm4⟩ := hZwU
        have hsub1 := arbCtxPtrs_sub_bounds hcap58 hscrPos hscrFit hu1Le
        obtain ⟨_, _, _, ha4⟩ := arbCtxPtrs_to_acbCtx (by framecalc using hm4 :
          (ArbCtxPtrs arbPtr poolPtr st3 (scrPtr + BitVec.ofNat 64 used1) (scrCap - used1) ⋆ _) m4)
        unfold AcbCtxPtrs at ha4
        wp_unfold
        refine wp_call_spec hScrAlloc ?_; dsimp only [vals, Arg.val]
        refine ⟨poolPtr, scrPtr + BitVec.ofNat 64 used1, scrCap - used1, _,
          hsub1.1, hsub1.2.1, hsub1.2.2, by framecalc using ha4, fun aw m5 hawRes => ?_⟩
        dsimp only; rw [show (2 : BitVec 64) * 40 = 2#64 * 40#64 from rfl, hal80] at hawRes
        have hAwU : ∃ used2 : Nat, used1 + used2 ≤ scrCap ∧
            (aw ≠ 0#64 → used2 = 80 ∧ aw = scrPtr + BitVec.ofNat 64 used1) ∧
            (aw = 0#64 → used2 = 0) ∧
            (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st3 ar
              (scrPtr + BitVec.ofNat 64 (used1 + used2)) (scrCap - (used1 + used2)) ⋆
             region scrPtr used1 ⋆ region (scrPtr + BitVec.ofNat 64 used1) used2 ⋆
             QqbarCmpPairDom st3 xPtr yPtr Px Py zx zy dX dY ⋆ R) m5 := by
          rcases hawRes with ⟨h0, hm5⟩ | ⟨hEq, hNe, h80Le, hm5⟩
          · refine ⟨0, by omega, fun h => absurd h0 h, fun _ => rfl, ?_⟩
            simp only [Nat.add_zero, region_zero]
            have hctx := qqbarCtxPtrs_pack hsub1.1 hsub1.2.1 hsub1.2.2
              (by framecalc using hm5 : (cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆
                cell64 polyPtr poolPtr ⋆ cell64 (polyPtr + 8#64) arenaPtr ⋆
                cell64 arbPtr poolPtr ⋆ cell64 (arbPtr + 8#64) (scrPtr + BitVec.ofNat 64 used1) ⋆
                cell64 (arbPtr + 16#64) (BitVec.ofNat 64 (scrCap - used1)) ⋆
                BiPool.At poolPtr st3 ⋆ FlintArenaAt arenaPtr ar ⋆
                region (scrPtr + BitVec.ofNat 64 used1) (scrCap - used1) ⋆ _) m5)
            framecalc using hctx
          · refine ⟨80, by omega, fun _ => ⟨rfl, hEq⟩, fun h => absurd h hNe, ?_⟩
            have hsub2 :=
              arbCtxPtrs_sub_bounds hcap58 hscrPos hscrFit (by omega : used1 + 80 ≤ scrCap)
            have hadd : scrPtr + BitVec.ofNat 64 used1 + 80#64 =
                scrPtr + BitVec.ofNat 64 (used1 + 80) := by
              rw [BitVec.add_assoc, ← BitVec.ofNat_add]
            rw [hadd, show scrCap - used1 - 80 = scrCap - (used1 + 80) by omega] at hm5
            have hctx := qqbarCtxPtrs_pack hsub2.1 hsub2.2.1 hsub2.2.2
              (by framecalc using hm5 : (cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆
                cell64 polyPtr poolPtr ⋆ cell64 (polyPtr + 8#64) arenaPtr ⋆
                cell64 arbPtr poolPtr ⋆
                  cell64 (arbPtr + 8#64) (scrPtr + BitVec.ofNat 64 (used1 + 80)) ⋆
                cell64 (arbPtr + 16#64) (BitVec.ofNat 64 (scrCap - (used1 + 80))) ⋆
                BiPool.At poolPtr st3 ⋆ FlintArenaAt arenaPtr ar ⋆
                region (scrPtr + BitVec.ofNat 64 (used1 + 80)) (scrCap - (used1 + 80)) ⋆ _) m5)
            framecalc using hctx
        obtain ⟨used2, hu12Le, hAwT, hAwF, hm5⟩ := hAwU
        wp_unfold
        -- 4. Unified post-`if (zw != 0 && aw != 0)` join: restore scratch + return final order
        fjoin_vars (inv := fun cmpAbs mF =>
          ∃ stF : PoolState,
            (cmpAbs = BitVec.ofInt 64 (-1) ∨ cmpAbs = 0#64 ∨ cmpAbs = 1#64) ∧
            stF.Wf ∧ st.Extends stF ∧
            (cmpAbs = BitVec.ofInt 64 (-1) → cRealAbs zx.2 < cRealAbs zy.2) ∧
            (cmpAbs = 1#64 → cRealAbs zy.2 < cRealAbs zx.2) ∧
            (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stF ar
              (scrPtr + BitVec.ofNat 64 (used1 + used2)) (scrCap - (used1 + used2)) ⋆
             region scrPtr (used1 + used2) ⋆
             QqbarCmpPairDom stF xPtr yPtr Px Py zx zy dX dY ⋆ R) mF)
        · rintro ⟨stF, hcmp, hwfF, hExtF, hltA, hgtA, hmF⟩
          have hArbF := qqbarCtxPtrs_to_arbCtx (by framecalc using hmF :
            (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stF ar
              (scrPtr + BitVec.ofNat 64 (used1 + used2)) (scrCap - (used1 + used2)) ⋆ _) mF)
          obtain ⟨hok1, hok2, hmRest⟩ := arbCtxPtrs_restore_region hcap58 hscrPos hscrFit hu12Le
            (by framecalc using hArbF :
              (ArbCtxPtrs arbPtr poolPtr stF (scrPtr + BitVec.ofNat 64 (used1 + used2))
                (scrCap - (used1 + used2)) ⋆ region scrPtr (used1 + used2) ⋆ _) mF)
          wp_unfold; refine ⟨hok1, hok2, ?_⟩
          have hctxF := qqbarCtxPtrs_of_arbCtx (by framecalc using hmRest :
            (ArbCtxPtrs arbPtr poolPtr stF scrPtr scrCap ⋆
              (cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
               cell64 (polyPtr + 8#64) arenaPtr ⋆ FlintArenaAt arenaPtr ar ⋆
               (QqbarCmpPairDom stF xPtr yPtr Px Py zx zy dX dY ⋆ R)))
              (storeMem (storeMem mF i64 (arbPtr + 8#64) scrPtr) i64 (arbPtr + 16#64)
                (BitVec.ofNat 64 scrCap)))
          generalize storeMem (storeMem mF i64 (arbPtr + 8#64) scrPtr) i64 (arbPtr + 16#64)
            (BitVec.ofNat 64 scrCap) = mR at hctxF ⊢
          fjoin_vars (inv := fun rv mRet =>
            ∃ stRet : PoolState, stRet.Wf ∧ st.Extends stRet ∧ RootOrderSound rv zx zy ∧
              (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stRet ar scrPtr scrCap ⋆
               QqbarCmpPairDom stRet xPtr yPtr Px Py zx zy dX dY ⋆ R) mRet)
          · rintro ⟨stRet, hwfRet, hExtRet, hord, hmRet⟩
            wp_unfold; exact hQ _ stRet _ hwfRet hExtRet hord hmRet
          · fbranch hnz hz
            · wp_unfold
              exact hJ cmpAbs mR ⟨stF, hwfF, hExtF,
                ⟨hcmp, fun h => Or.inr (Or.inr (Or.inl (hltA h))),
                  fun h => Or.inr (Or.inr (Or.inl (hgtA h)))⟩, by framecalc using hctxF⟩
            · refine wp_call_spec hCmpIm ?_; dsimp only [vals, Arg.val]
              refine ⟨polyPtr, arbPtr, poolPtr, arenaPtr, scrPtr, scrCap, stF, ar,
                Px, Py, zx, zy, dX, dY, R, hwfF, har, by framecalc using hctxF,
                fun ci stI mI hci hwfI hExtFI hciLt hciGt hmI => ?_⟩
              dsimp only; wp_unfold
              have hExt0I := PoolState.Extends.trans hExtF hExtFI
              rcases hci with rfl | rfl | rfl
              · have h0m : (0#64 : BitVec 64) - BitVec.ofInt 64 (-1) = 1#64 := by decide
                exact hJ (0#64 - BitVec.ofInt 64 (-1)) mI ⟨stI, hwfI, hExt0I,
                  ⟨Or.inr (Or.inr h0m), fun h => absurd (h0m.symm.trans h) (by decide),
                    fun _ => Or.inr (Or.inr (Or.inr (hciLt rfl)))⟩, hmI⟩
              · have h0m : (0#64 : BitVec 64) - 0#64 = 0#64 := by decide
                exact hJ (0#64 - 0#64) mI ⟨stI, hwfI, hExt0I,
                  ⟨Or.inr (Or.inl h0m), fun h => absurd (h0m.symm.trans h) (by decide),
                    fun h => absurd (h0m.symm.trans h) (by decide)⟩, hmI⟩
              · have h0m : (0#64 : BitVec 64) - 1#64 = BitVec.ofInt 64 (-1) := by decide
                exact hJ (0#64 - 1#64) mI ⟨stI, hwfI, hExt0I,
                  ⟨Or.inl h0m, fun _ => Or.inr (Or.inr (Or.inr (hciGt rfl))),
                    fun h => absurd (h0m.symm.trans h) (by decide)⟩, hmI⟩
        · have hMergeScr : (region scrPtr (used1 + used2) ⋆ _) m5 :=
            region_merge_step (a := used1) (b := used2) (by omega)
              (by
                framecalc using hm5 : (region scrPtr used1 ⋆
                region (scrPtr + BitVec.ofNat 64 used1) used2 ⋆ _) m5)
          fbranch hzwNz hzwZ
          · fbranch hawNz hawZ
            · obtain ⟨hu1Eq, hzwEq⟩ := hZwT hzwNz
              obtain ⟨hu2Eq, hawEq⟩ := hAwT hawNz
              subst hu1Eq; subst hu2Eq
              have hslZw := qc_region160_to_acbSlots2
                (by rw [hzwEq]; framecalc using hm5 : (region zw 160 ⋆ _) m5)
              have hslAw := qc_region80_to_arbSlots2
                (by rw [hawEq]; framecalc using hslZw : (region aw 80 ⋆ _) m5)
              wp_unfold
              refine qc_acbSet_cmpPair_x hAcbSet hwf3 (by framecalc using hslAw)
                (fun encX m6 hconX huniqX hm6 => ?_)
              have h80_1 : BitVec.signExtend 64 (1 : BitVec 32) * 80 = 80#64 := by decide
              have h40_1 : BitVec.signExtend 64 (1 : BitVec 32) * 40 = 40#64 := by decide
              wp_unfold; rw [h80_1]
              refine qc_acbSet_cmpPair_y hAcbSet hwf3 (by framecalc using hm6)
                (fun encY m7 hconY huniqY hm7 => ?_)
              have hJouter := hJ
              refine wp_join_vars2 (fun cmpAbs _ mBrk =>
                ∃ stF : PoolState,
                  (cmpAbs = BitVec.ofInt 64 (-1) ∨ cmpAbs = 0#64 ∨ cmpAbs = 1#64) ∧
                  stF.Wf ∧ st.Extends stF ∧
                  (cmpAbs = BitVec.ofInt 64 (-1) → cRealAbs zx.2 < cRealAbs zy.2) ∧
                  (cmpAbs = 1#64 → cRealAbs zy.2 < cRealAbs zx.2) ∧
                  (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stF ar
                    (scrPtr + BitVec.ofNat 64 (160 + 80)) (scrCap - (160 + 80)) ⋆
                   QqbarCmpPairDom stF xPtr yPtr Px Py zx zy dX dY ⋆
                   AcbSlot zw ⋆ AcbSlot (zw + 80#64) ⋆
                   ArbSlot aw ⋆ ArbSlot (aw + 40#64) ⋆ R) mBrk) ?_ ?_
              · rintro _ cmpAbs _ mBrk ⟨stF, hcmp, hwfF, hExtF, hltA, hgtA, hmBrk⟩
                wp_unfold
                have hr1 := qc_acbSlots2_to_region160
                  (by framecalc using hmBrk : (AcbSlot zw ⋆ AcbSlot (zw + 80#64) ⋆ _) mBrk)
                have hr2 := qc_arbSlots2_to_region80
                  (by framecalc using hr1 : (ArbSlot aw ⋆ ArbSlot (aw + 40#64) ⋆ _) mBrk)
                rw [hzwEq, hawEq] at hr2
                have hm240 := region_merge_step (a := 160) (b := 80) (by omega)
                  (by framecalc using hr2 :
                    (region scrPtr 160 ⋆ region (scrPtr + BitVec.ofNat 64 160) 80 ⋆ _) mBrk)
                exact hJouter cmpAbs mBrk ⟨stF, hcmp, hwfF, hExtF, hltA, hgtA, by
                  framecalc using hm240⟩
              · intro _ hBrk
                exact qc_cmp_abs_im_loop_wp hArbAbs hArbLt hArbGt hArenaAlloc hInit
                  hConj hEqual hRefine har hwf3 hExt03 h80_1 h40_1 hconX huniqX
                  hconY huniqY (by framecalc using hm7) hBrk
            · wp_unfold
              exact hJ 0#64 m5 ⟨st3, Or.inr (Or.inl rfl), hwf3, hExt03,
                fun h => absurd h (by decide), fun h => absurd h (by decide),
                by framecalc using hMergeScr⟩
          · wp_unfold
            exact hJ 0#64 m5 ⟨st3, Or.inr (Or.inl rfl), hwf3, hExt03,
              fun h => absurd h (by decide), fun h => absurd h (by decide),
              by framecalc using hMergeScr⟩

end

end LeanQbe.T.Examples.Flint.Proofs
