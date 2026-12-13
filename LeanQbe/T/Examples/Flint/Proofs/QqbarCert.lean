/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Src.QqbarCert
public import LeanQbe.T.Examples.Flint.Spec.QqbarCert
public import LeanQbe.T.Examples.Flint.Spec.QqbarRootsFull
import LeanQbe.T.Examples.Flint.Proofs.QqbarHeap
import LeanQbe.T.Examples.Flint.Proofs.QqbarRootsHeap
import LeanQbe.T.Examples.Flint.Proofs.QqbarRootsMath
import LeanQbe.T.Examples.Flint.Proofs.QqbarRootsSturmBody
import LeanQbe.T.Examples.Flint.Proofs.FmpqPolyMath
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
# FrameCalc WP Proofs for Error-Distinguished `QqbarCert` (`Fns 1–5`)
(`Flint/Proofs/QqbarCert.lean`)

`Γ`-parametric FrameCalc WP soundness (`set_option framecalc.check true`, `<= std3`, `0` `sorry`)
for functions `1`–`5` of `Flint/Src/QqbarCert.lean` (functions `6`–`7` live in
`Flint/Proofs/QqbarCertOrder.lean` to keep every file `< 2500` LOC):
1. `qqbar_is_real_cert_wp`
2. `qqbar_equal_cert_wp`
3. `qqbar_cmp_part_cert_wp`
4. `qqbar_cmp_re_cert_wp`
5. `qqbar_cmp_im_cert_wp`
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
open LeanQbe.T.Examples.Flint.Src.QqbarCert
open LeanQbe.T.Examples.Flint.Spec
open scoped LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.C0Grind

@[expose] public section

/-- Exact-domain-preserving lift of a `Spec`: callers may additionally assume the final memory
preserves the exact mapped byte domain `∀ k, k ∈ m' ↔ k ∈ m` of the initial memory. -/
def qqbarCertDomEq {as bs : List Ty} (S : Spec as bs) : Spec as bs :=
  fun xs m Q X =>
    ∃ Q0 : Post bs, S xs m Q0 X ∧ ∀ r m', Q0 r m' → (∀ k, k ∈ m' ↔ k ∈ m) → Q r m'

end

/-! ## 0. Shared Private Separation-Logic & Pure Helpers -/

private theorem cert_point0_contains_zero :
    (ArbVal.ball (RatBall.point 0)).contains (0 : CReal) := by
  simp only [ArbVal.contains, CReal.inBall, RatBall.point]
  rw [show (0 : Rat) - 0 = 0 by grind, show (0 : Rat) + 0 = 0 by grind, CReal.ofRat_zero]
  exact ⟨CReal.le_refl 0, CReal.le_refl 0⟩

public theorem cert_cRealAbs_neg (x : CReal) : cRealAbs (-x) = cRealAbs x := by
  unfold cRealAbs
  split <;> split <;> grind

public theorem cert_cmpPair_unpack_x {st : PoolState} {xPtr yPtr : BitVec 64}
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
      have h0 : (WithDom (QqbarIsoAt st xPtr Px zx) dX ⋆ R) m :=
        sep_iff.mpr ⟨m1, m2, hu, hd, hX, hR⟩
      framecalc using h0⟩
  · simp only [hxy, ↓reduceIte] at hm ⊢
    exact ⟨False.elim, by framecalc using hm⟩

public theorem cert_cmpPair_pack_x {st : PoolState} {xPtr yPtr : BitVec 64}
    {Px Py : FmpzPoly} {zx zy : CComplex} {dX dY : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {m : Mem 64}
    (heq : xPtr = yPtr → Px = Py ∧ zx = zy)
    (hm : (WithDom (QqbarIsoAt st xPtr Px zx) dX ⋆
      QqbarUnaryDomRest st xPtr yPtr Py zy dY ⋆ R) m) :
    (QqbarCmpPairDom st xPtr yPtr Px Py zx zy dX dY ⋆ R) m := by
  unfold QqbarCmpPairDom; unfold QqbarUnaryDomRest at hm
  by_cases hxy : xPtr = yPtr
  · subst hxy; simp only [↓reduceIte] at hm ⊢
    obtain ⟨hP, hz⟩ := heq rfl
    have h0 : (WithDom (QqbarIsoAt st xPtr Px zx) dX ⋆ R) m := by framecalc using hm
    obtain ⟨m1, m2, hu, hd, hX, hR⟩ := sep_iff.mp h0
    exact sep_iff.mpr ⟨m1, m2, hu, hd, ⟨hP, hz, hX⟩, hR⟩
  · simp only [hxy, ↓reduceIte] at hm ⊢; framecalc using hm

public theorem cert_cmpPair_unpack_y {st : PoolState} {xPtr yPtr : BitVec 64}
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
    have h0 : (WithDom (QqbarIsoAt st xPtr Py zy) dX ⋆ R) m :=
      sep_iff.mpr ⟨m1, m2, hu, hd, hX, hR⟩
    framecalc using h0
  · have hyx : yPtr ≠ xPtr := Ne.symm hxy
    simp only [hxy, hyx, ↓reduceIte] at hm ⊢
    exact ⟨False.elim, by framecalc using hm⟩

public theorem cert_cmpPair_pack_y {st : PoolState} {xPtr yPtr : BitVec 64}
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

public theorem cert_cmpPair_repack_x {st st' : PoolState} {xPtr yPtr : BitVec 64}
    {Px Py : FmpzPoly} {zx zy : CComplex} {dX dY : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hExt : st.Extends st') (heq : xPtr = yPtr → Px = Py ∧ zx = zy)
    (hm : (WithDom (QqbarIsoAt st' xPtr Px zx) dX ⋆
      QqbarUnaryDomRest st xPtr yPtr Py zy dY ⋆ R) m) :
    (QqbarCmpPairDom st' xPtr yPtr Px Py zx zy dX dY ⋆ R) m := by
  have hr := sep_mono (P' := QqbarUnaryDomRest st' xPtr yPtr Py zy dY)
    (fun _ h => QqbarUnaryDomRest.mono hExt h)
    (by framecalc using hm : (QqbarUnaryDomRest st xPtr yPtr Py zy dY ⋆ _) m)
  exact cert_cmpPair_pack_x heq (by framecalc using hr :
    (WithDom (QqbarIsoAt st' xPtr Px zx) dX ⋆
      QqbarUnaryDomRest st' xPtr yPtr Py zy dY ⋆ R) m)

public theorem cert_cmpPair_repack_y {st st' : PoolState} {xPtr yPtr : BitVec 64}
    {Px Py : FmpzPoly} {zx zy : CComplex} {dX dY : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hExt : st.Extends st') (heq : xPtr = yPtr → Px = Py ∧ zx = zy)
    (hm : (WithDom (QqbarIsoAt st' yPtr Py zy) (if xPtr = yPtr then dX else dY) ⋆
      QqbarUnaryDomRest st yPtr xPtr Px zx dX ⋆ R) m) :
    (QqbarCmpPairDom st' xPtr yPtr Px Py zx zy dX dY ⋆ R) m := by
  have hr := sep_mono (P' := QqbarUnaryDomRest st' yPtr xPtr Px zx dX)
    (fun _ h => QqbarUnaryDomRest.mono hExt h)
    (by framecalc using hm : (QqbarUnaryDomRest st yPtr xPtr Px zx dX ⋆ _) m)
  exact cert_cmpPair_pack_y heq (by framecalc using hr :
    (WithDom (QqbarIsoAt st' yPtr Py zy) (if xPtr = yPtr then dX else dY) ⋆
      QqbarUnaryDomRest st' yPtr xPtr Px zx dX ⋆ R) m)

private theorem cert_ptr_add_eq_iff {x y off : BitVec 64} :
    (x + off = y + off) ↔ x = y := by
  constructor
  · intro h
    have h1 := congrArg (fun a => a - off) h
    simpa [BitVec.add_sub_cancel] using h1
  · intro h; rw [h]

private theorem cert_acbAt_dom_transfer {st st' : PoolState} {p : BitVec 64} {v : AcbVal}
    {dE : BitVec 64 → Prop} {R1 R2 : Mem 64 → Prop} {m1 m2 : Mem 64}
    (h1 : (WithDom (AcbAt st p v) dE ⋆ R1) m1)
    (h2 : (AcbAt st' p v ⋆ R2) m2) :
    (WithDom (AcbAt st' p v) dE ⋆ R2) m2 := by
  obtain ⟨mA, _, _, _, ⟨hA, hdA⟩, _⟩ := sep_iff.mp h1
  have hdom : ∀ k, dE k ↔ inRange p 80 k := fun k =>
    (hdA k).symm.trans
      (region_to_memDom (by decide) (q_acbSlot_to_region80 (q_acbAt_to_slot hA)) k)
  obtain ⟨mA', mB', hu', hd', hA', hB'⟩ := sep_iff.mp h2
  have hdom' : MemDom dE mA' := fun k =>
    (region_to_memDom (by decide) (q_acbSlot_to_region80 (q_acbAt_to_slot hA')) k).trans
      (hdom k).symm
  exact sep_iff.mpr ⟨mA', mB', hu', hd', ⟨hA', hdom'⟩, hB'⟩

public theorem cert_region160_to_acbSlots2 {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region p 160 ⋆ R) m) : (AcbSlot p ⋆ AcbSlot (p + 80#64) ⋆ R) m := by
  obtain ⟨m1, m2, hu, hd, h1, h2⟩ := sep_iff.mp hm
  rw [show (160 : Nat) = 80 + 80 by decide, region_split (by decide)] at h1
  obtain ⟨ma, mb, hua, hda, ha, hb⟩ := sep_iff.mp h1
  have h12 : ((AcbSlot p ⋆ AcbSlot (p + 80#64)) ⋆ R) m :=
    sep_iff.mpr ⟨m1, m2, hu, hd,
      sep_iff.mpr ⟨ma, mb, hua, hda, q_region80_to_acbSlot ha, q_region80_to_acbSlot hb⟩, h2⟩
  framecalc using h12

public theorem cert_acbSlots2_to_region160 {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (AcbSlot p ⋆ AcbSlot (p + 80#64) ⋆ R) m) : (region p 160 ⋆ R) m := by
  have h0 : ((AcbSlot p ⋆ AcbSlot (p + 80#64)) ⋆ R) m := by framecalc using hm
  obtain ⟨m1, m2, hu, hd, h1, h2⟩ := sep_iff.mp h0
  obtain ⟨ma, mb, hua, hda, ha, hb⟩ := sep_iff.mp h1
  have hr : region p 160 m1 := by
    rw [show (160 : Nat) = 80 + 80 by decide, region_split (by decide)]
    exact sep_iff.mpr ⟨ma, mb, hua, hda, q_acbSlot_to_region80 ha, q_acbSlot_to_region80 hb⟩
  exact sep_iff.mpr ⟨m1, m2, hu, hd, hr, h2⟩

private theorem cert_acbAt2_mono {st st' : PoolState} {zw : BitVec 64} {v0 v1 : AcbVal}
    {R : Mem 64 → Prop} {m : Mem 64} (hExt : st.Extends st')
    (hm : (AcbAt st zw v0 ⋆ AcbAt st (zw + 80#64) v1 ⋆ R) m) :
    (AcbAt st' zw v0 ⋆ AcbAt st' (zw + 80#64) v1 ⋆ R) m := by
  have h0 := sep_mono (P' := AcbAt st' zw v0) (fun _ h => q_acbAt_mono hExt h)
    (by framecalc using hm : (AcbAt st zw v0 ⋆ _) m)
  have h1 := sep_mono (P' := AcbAt st' (zw + 80#64) v1) (fun _ h => q_acbAt_mono hExt h)
    (by framecalc using h0 : (AcbAt st (zw + 80#64) v1 ⋆ _) m)
  framecalc using h1

private theorem cert_acbAt2_to_slots {st : PoolState} {zw : BitVec 64} {v0 v1 : AcbVal}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (AcbAt st zw v0 ⋆ AcbAt st (zw + 80#64) v1 ⋆ R) m) :
    (AcbSlot zw ⋆ AcbSlot (zw + 80#64) ⋆ R) m := by
  have h0 := q_acbAt_to_slot_sep (by framecalc using hm : (AcbAt st zw v0 ⋆ _) m)
  have h1 := q_acbAt_to_slot_sep (by framecalc using h0 : (AcbAt st (zw + 80#64) v1 ⋆ _) m)
  framecalc using h1

public theorem cert_arbAt_disj_ne {st : PoolState} {a b : BitVec 64} {va vb : ArbVal}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (ArbAt st a va ⋆ ArbAt st b vb ⋆ R) m) :
    a ≠ b := by
  intro heq; subst heq
  obtain ⟨_, _, _, ha1⟩ := q_arbAt_unpack (by framecalc using hm : (ArbAt st a va ⋆ _) m)
  obtain ⟨_, _, _, ha2⟩ := q_arbAt_unpack (by framecalc using ha1 : (ArbAt st a vb ⋆ _) m)
  obtain ⟨_, _, _, _, hf1⟩ := arfAt_unpack (by framecalc using ha2 : (ArfAt st a _ ⋆ _) m)
  obtain ⟨_, _, _, _, hf2⟩ := arfAt_unpack
    (by framecalc using hf1 : (ArfAt st a _ ⋆ (cell64 a _ ⋆ _)) m)
  exact cell64_sep_ne (by framecalc using hf2 : (cell64 a _ ⋆ cell64 a _ ⋆ _) m) rfl

private theorem cert_acbSet_unary {rs : List Ty} {Γ : Env}
    (hAcbSet : Γ.Has "acb_set" acbSetFullSpec)
    {dst xPtr : BitVec 64} {st : PoolState} {Px : FmpzPoly} {zx : CComplex}
    {dX : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post rs} {X : XPost} {k : Tup Val [] → Expr Val Cont rs}
    (hwf : st.Wf)
    (hm : (AcbSlot dst ⋆ WithDom (QqbarIsoAt st xPtr Px zx) dX ⋆ R) m)
    (hK : ∀ (encX : AcbVal) (m' : Mem 64),
      encX.contains zx → (∀ u : CComplex, encX.contains u → evalZPolyC Px u = (0, 0) → u = zx) →
      (AcbAt st dst encX ⋆ WithDom (QqbarIsoAt st xPtr Px zx) dX ⋆ R) m' →
      wp Γ Q X (k ()) m') :
    wp Γ Q X (Expr.call (as := [i64, i64]) (bs := []) "acb_set"
      (Arg.var dst, Arg.var (xPtr + 24#64), ()) k) m := by
  obtain ⟨encX, allocX, dPX, dEX, hneX, hrootX, hconX, huniqX, hdXEq, huX⟩ :=
    qqbarIsoAt_withDom_unpack
      (by framecalc using hm : (WithDom (QqbarIsoAt st xPtr Px zx) dX ⋆ _) m)
  refine wp_call_spec (hAcbSet.of_le Spec.le_or_left) ?_; dsimp only [vals, Arg.val]
  refine ⟨st, encX, _, hwf, by
    have h1 := withDom_elim
      (by framecalc using huX : (WithDom (AcbAt st (xPtr + 24#64) encX) dEX ⋆ _) m)
    framecalc using h1, fun m' hm' => ?_⟩
  have hXBack := cert_acbAt_dom_transfer
    (by framecalc using huX : (WithDom (AcbAt st (xPtr + 24#64) encX) dEX ⋆ _) m)
    (by framecalc using hm' : (AcbAt st (xPtr + 24#64) encX ⋆ _) m')
  have hXIso := qqbarIsoAt_withDom_pack hneX hrootX hconX huniqX (by framecalc using hXBack :
    (WithDom (FmpzPolyAtCap st xPtr Px allocX) dPX ⋆
      WithDom (AcbAt st (xPtr + 24#64) encX) dEX ⋆ _) m')
  rw [withDom_congr (fun a => (hdXEq a).symm)] at hXIso
  exact hK encX m' hconX huniqX (by framecalc using hXIso)

public theorem cert_acbSet_cmpPair_x {rs : List Ty} {Γ : Env}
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
  obtain ⟨hxyEq, hUnX⟩ := cert_cmpPair_unpack_x (by framecalc using hm :
    (QqbarCmpPairDom st xPtr yPtr Px Py zx zy dX dY ⋆ _) m)
  refine cert_acbSet_unary hAcbSet hwf (by framecalc using hUnX) fun encX m' hc hu hm' => ?_
  have hPair := cert_cmpPair_pack_x hxyEq (by framecalc using hm' :
    (WithDom (QqbarIsoAt st xPtr Px zx) dX ⋆ QqbarUnaryDomRest st xPtr yPtr Py zy dY ⋆ _) m')
  exact hK encX m' hc hu (by framecalc using hPair)

public theorem cert_acbSet_cmpPair_y {rs : List Ty} {Γ : Env}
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
  obtain ⟨hxyEq, hUnY⟩ := cert_cmpPair_unpack_y (by framecalc using hm :
    (QqbarCmpPairDom st xPtr yPtr Px Py zx zy dX dY ⋆ _) m)
  refine cert_acbSet_unary hAcbSet hwf (by framecalc using hUnY) fun encY m' hc hu hm' => ?_
  have hPair := cert_cmpPair_pack_y hxyEq (by framecalc using hm' :
    (WithDom (QqbarIsoAt st yPtr Py zy) (if xPtr = yPtr then dX else dY) ⋆
      QqbarUnaryDomRest st yPtr xPtr Px zx dX ⋆ _) m')
  exact hK encY m' hc hu (by framecalc using hPair)

private theorem cert_refine_unary {rs : List Ty} {Γ : Env}
    (hRefine : Γ.Has "qqbar_refine_enclosure" qqbarRefineEnclosureFullSpec)
    {arbPtr poolPtr scrPtr xPtr zw prec : BitVec 64} {scrCap : Nat}
    {st : PoolState} {Px : FmpzPoly} {zx : CComplex} {vw : AcbVal}
    {dX : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post rs} {X : XPost} {k : Tup Val [i64] → Expr Val Cont rs}
    (hwf : st.Wf) (hcon : vw.contains zx)
    (huniq : ∀ u : CComplex, vw.contains u → evalZPolyC Px u = (0, 0) → u = zx)
    (hm : (ArbCtxPtrs arbPtr poolPtr st scrPtr scrCap ⋆ AcbAt st zw vw ⋆
      WithDom (QqbarIsoAt st xPtr Px zx) dX ⋆ R) m)
    (hK : ∀ (rc : BitVec 64) (st' : PoolState) (vw' : AcbVal) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
      (rc = 1#64 → vw'.contains zx →
        (∀ u : CComplex, vw'.contains u → evalZPolyC Px u = (0, 0) → u = zx) →
        (ArbCtxPtrs arbPtr poolPtr st' scrPtr scrCap ⋆ AcbAt st' zw vw' ⋆
          WithDom (QqbarIsoAt st' xPtr Px zx) dX ⋆ R) m' →
        wp Γ Q X (k (1#64, ())) m') ∧
      (rc = 0#64 →
        (ArbCtxPtrs arbPtr poolPtr st' scrPtr scrCap ⋆ AcbSlot zw ⋆
          WithDom (QqbarIsoAt st' xPtr Px zx) dX ⋆ R) m' →
        wp Γ Q X (k (0#64, ())) m')) :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "qqbar_refine_enclosure"
      (Arg.var arbPtr, Arg.var zw, Arg.var xPtr, Arg.var prec, ()) k) m := by
  obtain ⟨encX, allocX, dPX, dEX, hneX, hrootX, hconX, huniqX, hdXEq, huX⟩ :=
    qqbarIsoAt_withDom_unpack
      (by framecalc using hm : (WithDom (QqbarIsoAt st xPtr Px zx) dX ⋆ _) m)
  refine wp_call_spec hRefine ?_; dsimp only [vals, Arg.val]
  refine ⟨poolPtr, scrPtr, scrCap, st, Px, allocX, dPX, vw, zx, _, hwf, hneX, hrootX, hcon, huniq,
    by framecalc using huX, fun rc st' vw' m' h01 hwf' hExt' => ⟨fun h1 hc' hu' hm' => ?_,
      fun h0 hm' => ?_⟩⟩
  · subst h1
    have hE' := sep_mono (P' := WithDom (AcbAt st' (xPtr + 24#64) encX) dEX)
      (fun _ h => ⟨q_acbAt_mono hExt' h.1, h.2⟩)
      (by framecalc using hm' : (WithDom (AcbAt st (xPtr + 24#64) encX) dEX ⋆ _) m')
    have hIsoX := qqbarIsoAt_withDom_pack hneX hrootX hconX huniqX (by framecalc using hE' :
      (WithDom (FmpzPolyAtCap st' xPtr Px allocX) dPX ⋆
        WithDom (AcbAt st' (xPtr + 24#64) encX) dEX ⋆ _) m')
    rw [withDom_congr (fun a => (hdXEq a).symm)] at hIsoX
    exact (hK 1#64 st' vw' m' h01 hwf' hExt').1 rfl hc' hu' (by framecalc using hIsoX)
  · subst h0
    have hE' := sep_mono (P' := WithDom (AcbAt st' (xPtr + 24#64) encX) dEX)
      (fun _ h => ⟨q_acbAt_mono hExt' h.1, h.2⟩)
      (by framecalc using hm' : (WithDom (AcbAt st (xPtr + 24#64) encX) dEX ⋆ _) m')
    have hIsoX := qqbarIsoAt_withDom_pack hneX hrootX hconX huniqX (by framecalc using hE' :
      (WithDom (FmpzPolyAtCap st' xPtr Px allocX) dPX ⋆
        WithDom (AcbAt st' (xPtr + 24#64) encX) dEX ⋆ _) m')
    rw [withDom_congr (fun a => (hdXEq a).symm)] at hIsoX
    exact (hK 0#64 st' vw' m' h01 hwf' hExt').2 rfl (by framecalc using hIsoX)

public theorem cert_refine_cmpPair_x {rs : List Ty} {Γ : Env}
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
  obtain ⟨hxyEq, hmX⟩ := cert_cmpPair_unpack_x (by framecalc using hm :
    (QqbarCmpPairDom st xPtr yPtr Px Py zx zy dX dY ⋆ _) m)
  refine cert_refine_unary hRefine hwf hcon huniq (by framecalc using hmX)
    fun rc st' vw' m' h01 hwf' hExt' => ⟨fun h1 hc' hu' hm' => ?_, fun h0 hm' => ?_⟩
  · have hPair := cert_cmpPair_repack_x hExt' hxyEq (by framecalc using hm' :
      (WithDom (QqbarIsoAt st' xPtr Px zx) dX ⋆ QqbarUnaryDomRest st xPtr yPtr Py zy dY ⋆ _) m')
    exact (hK rc st' vw' m' h01 hwf' hExt').1 h1 hc' hu' (by framecalc using hPair)
  · have hPair := cert_cmpPair_repack_x hExt' hxyEq (by framecalc using hm' :
      (WithDom (QqbarIsoAt st' xPtr Px zx) dX ⋆ QqbarUnaryDomRest st xPtr yPtr Py zy dY ⋆ _) m')
    exact (hK rc st' vw' m' h01 hwf' hExt').2 h0 (by framecalc using hPair)

public theorem cert_refine_cmpPair_y {rs : List Ty} {Γ : Env}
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
  obtain ⟨hxyEq, hmY⟩ := cert_cmpPair_unpack_y (by framecalc using hm :
    (QqbarCmpPairDom st xPtr yPtr Px Py zx zy dX dY ⋆ _) m)
  refine cert_refine_unary hRefine hwf hcon huniq (by framecalc using hmY)
    fun rc st' vw' m' h01 hwf' hExt' => ⟨fun h1 hc' hu' hm' => ?_, fun h0 hm' => ?_⟩
  · have hPair := cert_cmpPair_repack_y hExt' hxyEq (by framecalc using hm' :
      (WithDom (QqbarIsoAt st' yPtr Py zy) (if xPtr = yPtr then dX else dY) ⋆
        QqbarUnaryDomRest st yPtr xPtr Px zx dX ⋆ _) m')
    exact (hK rc st' vw' m' h01 hwf' hExt').1 h1 hc' hu' (by framecalc using hPair)
  · have hPair := cert_cmpPair_repack_y hExt' hxyEq (by framecalc using hm' :
      (WithDom (QqbarIsoAt st' yPtr Py zy) (if xPtr = yPtr then dX else dY) ⋆
        QqbarUnaryDomRest st yPtr xPtr Px zx dX ⋆ _) m')
    exact (hK rc st' vw' m' h01 hwf' hExt').2 h0 (by framecalc using hPair)

private theorem cert_cmpPair_part_arbCmpPair_eq {st : PoolState} {xPtr : BitVec 64}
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
      have hWD := cert_acbAt_dom_transfer hEorig hAcb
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
      have hWD := cert_acbAt_dom_transfer hEorig hAcb
      have hIso := qqbarIsoAt_withDom_pack hne hroot hcon huniq
        (by framecalc using hWD :
          (WithDom (FmpzPolyAtCap st' xPtr Px alloc) dP ⋆
            WithDom (AcbAt st' (xPtr + 24#64) enc) dE ⋆ R') m')
      rw [withDom_congr (fun k => (hdEq k).symm)] at hIso
      unfold QqbarCmpPairDom; simp only [↓reduceIte]
      obtain ⟨m1', m2', hu1', hd1', hx', hr'⟩ := sep_iff.mp hIso
      exact sep_iff.mpr ⟨m1', m2', hu1', hd1', ⟨hP, hz, hx'⟩, hr'⟩

private theorem cert_cmpPair_part_arbCmpPair {st : PoolState} {xPtr yPtr : BitVec 64}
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
  · subst hxy; exact cert_cmpPair_part_arbCmpPair_eq isIm hm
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
      have hne24 : xPtr + 24#64 ≠ yPtr + 24#64 := fun h => hxy (cert_ptr_add_eq_iff.mp h)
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
        have hWDX := cert_acbAt_dom_transfer hEXorig hAcbX
        have hAcbY := q_acbAt_pack (p := yPtr + 24#64)
          (by rw [show (yPtr + 24#64) + 40#64 = yPtr + 64#64 by bv_omega]; framecalc using hWDX :
            (ArbAt st' (yPtr + 24#64) encY.1 ⋆ ArbAt st' ((yPtr + 24#64) + 40#64) encY.2 ⋆ _) m')
        have hWDY := cert_acbAt_dom_transfer hEYorig hAcbY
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
      have hne64 : xPtr + 64#64 ≠ yPtr + 64#64 := fun h => hxy (cert_ptr_add_eq_iff.mp h)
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
        have hWDX := cert_acbAt_dom_transfer hEXorig hAcbX
        have hAcbY := q_acbAt_pack (p := yPtr + 24#64)
          (by rw [show (yPtr + 24#64) + 40#64 = yPtr + 64#64 by bv_omega]; framecalc using hWDX :
            (ArbAt st' (yPtr + 24#64) encY.1 ⋆ ArbAt st' ((yPtr + 24#64) + 40#64) encY.2 ⋆ _) m')
        have hWDY := cert_acbAt_dom_transfer hEYorig hAcbY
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

private theorem cert_zw_part_arbCmpPair {st : PoolState} {zw : BitVec 64} {vw0 vw1 : AcbVal}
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
    have hneZ : zw ≠ zw + 80#64 :=
      cert_arbAt_disj_ne (by framecalc using hwu1 :
        (ArbAt st zw vw0.1 ⋆ ArbAt st (zw + 80#64) vw1.1 ⋆ _) m)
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
    have hneZ : zw + 40#64 ≠ (zw + 80#64) + 40#64 :=
      cert_arbAt_disj_ne (by framecalc using hwu1 :
        (ArbAt st (zw + 40#64) vw0.2 ⋆ ArbAt st ((zw + 80#64) + 40#64) vw1.2 ⋆ _) m)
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

private theorem cert_cmp_isReal_x {rs : List Ty} {Γ : Env}
    (hIsReal : Γ.Has "qqbar_is_real" qqbarIsRealFullSpec)
    {ctx polyPtr arbPtr poolPtr arenaPtr scrPtr xPtr yPtr : BitVec 64} {scrCap : Nat}
    {st : PoolState} {ar : ArenaState} {Px Py : FmpzPoly} {zx zy : CComplex}
    {dX dY : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post rs} {X : XPost} {k : Tup Val [i64] → Expr Val Cont rs}
    (hwf : st.Wf) (hwfAr : ar.Wf)
    (hm : (QqbarCtxPtrs ctx polyPtr arbPtr poolPtr arenaPtr st ar scrPtr scrCap ⋆
      QqbarCmpPairDom st xPtr yPtr Px Py zx zy dX dY ⋆ R) m)
    (hK : ∀ (rc : BitVec 64) (st' : PoolState) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' → (rc = 1#64 → zx.2 = 0) →
      (QqbarCtxPtrs ctx polyPtr arbPtr poolPtr arenaPtr st' ar scrPtr scrCap ⋆
       QqbarCmpPairDom st' xPtr yPtr Px Py zx zy dX dY ⋆ R) m' →
      wp Γ Q X (k (rc, ())) m') :
    wp Γ Q X (Expr.call (as := [i64, i64]) (bs := [i64]) "qqbar_is_real"
      (Arg.var ctx, Arg.var xPtr, ()) k) m := by
  obtain ⟨hxyEq, hUnX⟩ := cert_cmpPair_unpack_x (by framecalc using hm :
    (QqbarCmpPairDom st xPtr yPtr Px Py zx zy dX dY ⋆ _) m)
  refine wp_call_spec hIsReal ?_; dsimp only [vals, Arg.val]
  refine ⟨polyPtr, arbPtr, poolPtr, arenaPtr, scrPtr, scrCap, st, ar, Px, zx, dX, _,
    hwf, hwfAr, by framecalc using hUnX, fun rc st' m' hrc hwf' hExt' hReal hm' => ?_⟩
  have hPair := cert_cmpPair_repack_x hExt' hxyEq (by framecalc using hm' :
    (WithDom (QqbarIsoAt st' xPtr Px zx) dX ⋆ QqbarUnaryDomRest st xPtr yPtr Py zy dY ⋆ _) m')
  exact hK rc st' m' hrc hwf' hExt' hReal (by framecalc using hPair)

private theorem cert_cmp_isReal_y {rs : List Ty} {Γ : Env}
    (hIsReal : Γ.Has "qqbar_is_real" qqbarIsRealFullSpec)
    {ctx polyPtr arbPtr poolPtr arenaPtr scrPtr xPtr yPtr : BitVec 64} {scrCap : Nat}
    {st : PoolState} {ar : ArenaState} {Px Py : FmpzPoly} {zx zy : CComplex}
    {dX dY : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post rs} {X : XPost} {k : Tup Val [i64] → Expr Val Cont rs}
    (hwf : st.Wf) (hwfAr : ar.Wf)
    (hm : (QqbarCtxPtrs ctx polyPtr arbPtr poolPtr arenaPtr st ar scrPtr scrCap ⋆
      QqbarCmpPairDom st xPtr yPtr Px Py zx zy dX dY ⋆ R) m)
    (hK : ∀ (rc : BitVec 64) (st' : PoolState) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' → (rc = 1#64 → zy.2 = 0) →
      (QqbarCtxPtrs ctx polyPtr arbPtr poolPtr arenaPtr st' ar scrPtr scrCap ⋆
       QqbarCmpPairDom st' xPtr yPtr Px Py zx zy dX dY ⋆ R) m' →
      wp Γ Q X (k (rc, ())) m') :
    wp Γ Q X (Expr.call (as := [i64, i64]) (bs := [i64]) "qqbar_is_real"
      (Arg.var ctx, Arg.var yPtr, ()) k) m := by
  obtain ⟨hxyEq, hUnY⟩ := cert_cmpPair_unpack_y (by framecalc using hm :
    (QqbarCmpPairDom st xPtr yPtr Px Py zx zy dX dY ⋆ _) m)
  refine wp_call_spec hIsReal ?_; dsimp only [vals, Arg.val]
  refine ⟨polyPtr, arbPtr, poolPtr, arenaPtr, scrPtr, scrCap, st, ar, Py, zy,
    (if xPtr = yPtr then dX else dY), _, hwf, hwfAr, by framecalc using hUnY,
    fun rc st' m' hrc hwf' hExt' hReal hm' => ?_⟩
  have hPair := cert_cmpPair_repack_y hExt' hxyEq (by framecalc using hm' :
    (WithDom (QqbarIsoAt st' yPtr Py zy) (if xPtr = yPtr then dX else dY) ⋆
      QqbarUnaryDomRest st yPtr xPtr Px zx dX ⋆ _) m')
  exact hK rc st' m' hrc hwf' hExt' hReal (by framecalc using hPair)

private theorem cert_cmp_partEq_zw {rs : List Ty} {Γ : Env}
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
      (rc = 1#64 → (if isIm = 0#64 then zx.1 = zy.1 else zx.2 = zy.2)) →
      (QqbarCtxPtrs ctx polyPtr arbPtr poolPtr arenaPtr st' ar scrPtr scrCap ⋆
       QqbarCmpPairDom st' xPtr yPtr Px Py zx zy dX dY ⋆
       AcbAt st' zw vw0 ⋆ AcbAt st' (zw + 80#64) vw1 ⋆ R) m' →
      wp Γ Q X (k (rc, ())) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "qqbar_part_equal_exact"
      (Arg.var ctx, Arg.var xPtr, Arg.var yPtr, Arg.var isIm, ()) k) m := by
  refine wp_call_spec hPartEq ?_; dsimp only [vals, Arg.val]
  refine ⟨polyPtr, arbPtr, poolPtr, arenaPtr, scrPtr, scrCap, st, ar, Px, Py, zx, zy, dX, dY, _,
    hwf, hwfAr, by framecalc using hm, fun rc st' m' hrc hwf' hExt' hEq hm' => ?_⟩
  have hzw := cert_acbAt2_mono hExt' (by framecalc using hm' :
    (AcbAt st zw vw0 ⋆ AcbAt st (zw + 80#64) vw1 ⋆ _) m')
  exact hK rc st' m' hrc hwf' hExt' hEq (by framecalc using hzw)

public section

/-! ## 1. `qqbar_is_real_cert_wp` -/

theorem qqbar_is_real_cert_wp (Γ : Env)
    (hIsReal : Γ.Has "qqbar_is_real" qqbarIsRealFullSpec)
    (hScrAlloc : Γ.Has "arb_ctx_alloc" arbCtxAllocSpec)
    (hAcbSet : Γ.Has "acb_set" acbSetFullSpec)
    (hArbZero : Γ.Has "arb_zero" arbZeroSpec)
    (hArbGt : Γ.Has "arb_gt" arbGtFullSpec)
    (hArbLt : Γ.Has "arb_lt" arbLtFullSpec)
    (hRefine : Γ.Has "qqbar_refine_enclosure" qqbarRefineEnclosureFullSpec) :
    ∀ xs m Q X, qqbarIsRealCertSpec xs m Q X →
      Func.wp Γ qqbar_is_real_cert.body xs m Q X := by
  rintro ⟨ctx, xPtr, ⟨⟩⟩ m Q X
    ⟨polyPtr, arbPtr, poolPtr, arenaPtr, scrPtr, scrCap, st, ar, Px, zx, dX, R,
      hwfSt, hwfAr, hm, hQ⟩
  dsimp only [Func.wp, qqbar_is_real_cert, qqbar_is_real_cert_body]
  refine wp_call_spec hIsReal ?_; dsimp only [vals, Arg.val]
  refine ⟨polyPtr, arbPtr, poolPtr, arenaPtr, scrPtr, scrCap, st, ar, Px, zx, dX, R,
    hwfSt, hwfAr, hm, fun rc1 st1 m1 hrc1 hwf1 hExt1 hReal1 hm1 => ?_⟩
  dsimp only
  fbranch h1Nz h1Z
  · wp_unfold
    have hr1 : rc1 = 1#64 := hrc1.resolve_left h1Nz
    exact hQ 1#64 st1 m1 (Or.inr (Or.inr rfl)) hwf1 hExt1
      (fun _ => hReal1 hr1) (fun h => absurd h (by decide)) hm1
  · obtain ⟨hcap58, hscrPos, hscrFit, hu1⟩ := qqbarCtxPtrs_unpack (by framecalc using hm1 :
      (QqbarCtxPtrs ctx polyPtr arbPtr poolPtr arenaPtr st1 ar scrPtr scrCap ⋆ _) m1)
    have hldArb : loadVal m1 i64 (ctx + 8#64) = some arbPtr :=
      loadVal_cell64 (by framecalc using hu1)
    have hldS0 : loadVal m1 i64 (arbPtr + 8#64) = some scrPtr :=
      loadVal_cell64 (by framecalc using hu1)
    have hldC0 : loadVal m1 i64 (arbPtr + 16#64) = some (BitVec.ofNat 64 scrCap) :=
      loadVal_cell64 (by framecalc using hu1)
    wp_unfold; refine ⟨arbPtr, hldArb, scrPtr, hldS0, BitVec.ofNat 64 scrCap, hldC0, ?_⟩
    refine wp_call_spec hScrAlloc ?_; dsimp only [vals, Arg.val]
    refine ⟨poolPtr, scrPtr, scrCap, _, hcap58, hscrPos, hscrFit,
      by framecalc using hu1, fun zw m2 hzwRes => ?_⟩
    dsimp only
    have hal80 :
        (((if (80#64 : BitVec 64).toNat = 0 then 8 else (80#64 : BitVec 64).toNat) + 7) / 8) * 8 =
          80 := by decide
    have hal40 :
        (((if (40#64 : BitVec 64).toNat = 0 then 8 else (40#64 : BitVec 64).toNat) + 7) / 8) * 8 =
          40 := by decide
    rw [show (80 : BitVec 64) = 80#64 from rfl, hal80] at hzwRes
    have hZwU : ∃ used1 : Nat, used1 ≤ scrCap ∧
        (zw ≠ 0#64 → used1 = 80 ∧ zw = scrPtr) ∧
        (zw = 0#64 → used1 = 0) ∧
        (ArbCtxPtrs arbPtr poolPtr st1 (scrPtr + BitVec.ofNat 64 used1) (scrCap - used1) ⋆
         region scrPtr used1 ⋆ cell64 ctx polyPtr ⋆ cell64 (ctx + 8#64) arbPtr ⋆
         cell64 polyPtr poolPtr ⋆ cell64 (polyPtr + 8#64) arenaPtr ⋆
         FlintArenaAt arenaPtr ar ⋆ WithDom (QqbarIsoAt st1 xPtr Px zx) dX ⋆ R) m2 := by
      rcases hzwRes with ⟨h0, hm2⟩ | ⟨hEq, hNe, h80Le, hm2⟩
      · refine ⟨0, Nat.zero_le _, fun h => absurd h0 h, fun _ => rfl, ?_⟩
        rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, Nat.sub_zero, region_zero]
        have hA := acbCtxPtrs_to_arbCtx hcap58 hscrPos hscrFit
          (by unfold AcbCtxPtrs; framecalc using hm2 :
            (AcbCtxPtrs arbPtr poolPtr st1 scrPtr scrCap ⋆ _) m2)
        framecalc using hA
      · refine ⟨80, h80Le, fun _ => ⟨rfl, hEq⟩, fun h => absurd h hNe, ?_⟩
        have hsub := arbCtxPtrs_sub_bounds hcap58 hscrPos hscrFit h80Le
        have hA := acbCtxPtrs_to_arbCtx hsub.1 hsub.2.1 hsub.2.2
          (by unfold AcbCtxPtrs; framecalc using hm2 :
            (AcbCtxPtrs arbPtr poolPtr st1 (scrPtr + 80#64) (scrCap - 80) ⋆ _) m2)
        framecalc using hA
    obtain ⟨used1, hu1Le, hZwT, _, hm2⟩ := hZwU
    have hsub1 := arbCtxPtrs_sub_bounds hcap58 hscrPos hscrFit hu1Le
    obtain ⟨_, _, _, ha2⟩ := arbCtxPtrs_to_acbCtx (by framecalc using hm2 :
      (ArbCtxPtrs arbPtr poolPtr st1 (scrPtr + BitVec.ofNat 64 used1) (scrCap - used1) ⋆ _) m2)
    unfold AcbCtxPtrs at ha2
    refine wp_call_spec hScrAlloc ?_; dsimp only [vals, Arg.val]
    refine ⟨poolPtr, scrPtr + BitVec.ofNat 64 used1, scrCap - used1, _,
      hsub1.1, hsub1.2.1, hsub1.2.2, by framecalc using ha2, fun z0 m3 hz0Res => ?_⟩
    dsimp only; rw [show (40 : BitVec 64) = 40#64 from rfl, hal40] at hz0Res
    have hZ0U : ∃ used2 : Nat, used1 + used2 ≤ scrCap ∧
        (z0 ≠ 0#64 → used2 = 40 ∧ z0 = scrPtr + BitVec.ofNat 64 used1) ∧
        (z0 = 0#64 → used2 = 0) ∧
        (QqbarCtxPtrs ctx polyPtr arbPtr poolPtr arenaPtr st1 ar
          (scrPtr + BitVec.ofNat 64 (used1 + used2)) (scrCap - (used1 + used2)) ⋆
         region scrPtr used1 ⋆ region (scrPtr + BitVec.ofNat 64 used1) used2 ⋆
         WithDom (QqbarIsoAt st1 xPtr Px zx) dX ⋆ R) m3 := by
      rcases hz0Res with ⟨h0, hm3⟩ | ⟨hEq, hNe, h40Le, hm3⟩
      · refine ⟨0, by omega, fun h => absurd h0 h, fun _ => rfl, ?_⟩
        simp only [Nat.add_zero, region_zero]
        have hctx := qqbarCtxPtrs_pack hsub1.1 hsub1.2.1 hsub1.2.2
          (by framecalc using hm3 : (cell64 ctx polyPtr ⋆ cell64 (ctx + 8#64) arbPtr ⋆
            cell64 polyPtr poolPtr ⋆ cell64 (polyPtr + 8#64) arenaPtr ⋆
            cell64 arbPtr poolPtr ⋆ cell64 (arbPtr + 8#64) (scrPtr + BitVec.ofNat 64 used1) ⋆
            cell64 (arbPtr + 16#64) (BitVec.ofNat 64 (scrCap - used1)) ⋆
            BiPool.At poolPtr st1 ⋆ FlintArenaAt arenaPtr ar ⋆
            region (scrPtr + BitVec.ofNat 64 used1) (scrCap - used1) ⋆ _) m3)
        framecalc using hctx
      · refine ⟨40, by omega, fun _ => ⟨rfl, hEq⟩, fun h => absurd h hNe, ?_⟩
        have hsub2 :=
          arbCtxPtrs_sub_bounds hcap58 hscrPos hscrFit (by omega : used1 + 40 ≤ scrCap)
        have hadd : scrPtr + BitVec.ofNat 64 used1 + 40#64 =
            scrPtr + BitVec.ofNat 64 (used1 + 40) := by
          rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        rw [hadd, show scrCap - used1 - 40 = scrCap - (used1 + 40) by omega] at hm3
        have hctx := qqbarCtxPtrs_pack hsub2.1 hsub2.2.1 hsub2.2.2
          (by framecalc using hm3 : (cell64 ctx polyPtr ⋆ cell64 (ctx + 8#64) arbPtr ⋆
            cell64 polyPtr poolPtr ⋆ cell64 (polyPtr + 8#64) arenaPtr ⋆
            cell64 arbPtr poolPtr ⋆
              cell64 (arbPtr + 8#64) (scrPtr + BitVec.ofNat 64 (used1 + 40)) ⋆
            cell64 (arbPtr + 16#64) (BitVec.ofNat 64 (scrCap - (used1 + 40))) ⋆
            BiPool.At poolPtr st1 ⋆ FlintArenaAt arenaPtr ar ⋆
            region (scrPtr + BitVec.ofNat 64 (used1 + 40)) (scrCap - (used1 + 40)) ⋆ _) m3)
        framecalc using hctx
    obtain ⟨used2, hu12Le, hZ0T, _, hm3⟩ := hZ0U
    wp_unfold
    fjoin_vars (inv := fun res mF =>
      ∃ stF : PoolState,
        (res = BitVec.ofInt 64 (-2) ∨ res = 0#64) ∧
        stF.Wf ∧ st.Extends stF ∧ (res = 0#64 → zx.2 ≠ 0) ∧
        (QqbarCtxPtrs ctx polyPtr arbPtr poolPtr arenaPtr stF ar
          (scrPtr + BitVec.ofNat 64 (used1 + used2)) (scrCap - (used1 + used2)) ⋆
         region scrPtr (used1 + used2) ⋆
         WithDom (QqbarIsoAt stF xPtr Px zx) dX ⋆ R) mF)
    · rintro ⟨stF, hres, hwfF, hExtF, hne0, hmF⟩
      have hArbF := qqbarCtxPtrs_to_arbCtx (by framecalc using hmF :
        (QqbarCtxPtrs ctx polyPtr arbPtr poolPtr arenaPtr stF ar
          (scrPtr + BitVec.ofNat 64 (used1 + used2)) (scrCap - (used1 + used2)) ⋆ _) mF)
      obtain ⟨hok1, hok2, hmRest⟩ := arbCtxPtrs_restore_region hcap58 hscrPos hscrFit hu12Le
        (by framecalc using hArbF :
          (ArbCtxPtrs arbPtr poolPtr stF (scrPtr + BitVec.ofNat 64 (used1 + used2))
            (scrCap - (used1 + used2)) ⋆ region scrPtr (used1 + used2) ⋆ _) mF)
      wp_unfold; refine ⟨hok1, hok2, ?_⟩
      have hctxF := qqbarCtxPtrs_of_arbCtx (by framecalc using hmRest :
        (ArbCtxPtrs arbPtr poolPtr stF scrPtr scrCap ⋆
          (cell64 ctx polyPtr ⋆ cell64 (ctx + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
           cell64 (polyPtr + 8#64) arenaPtr ⋆ FlintArenaAt arenaPtr ar ⋆
           (WithDom (QqbarIsoAt stF xPtr Px zx) dX ⋆ R)))
          (storeMem (storeMem mF i64 (arbPtr + 8#64) scrPtr) i64 (arbPtr + 16#64)
            (BitVec.ofNat 64 scrCap)))
      have hres3 : res = BitVec.ofInt 64 (-2) ∨ res = 0#64 ∨ res = 1#64 := by
        rcases hres with rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inl rfl)
      have hne1 : res = 1#64 → zx.2 = 0 := by
        intro h1; rcases hres with rfl | rfl <;> exact absurd h1 (by decide)
      exact hQ res stF _ hres3 hwfF hExtF hne1 hne0 (by framecalc using hctxF)
    · have hMergeScr : (region scrPtr (used1 + used2) ⋆ _) m3 :=
        region_merge_step (a := used1) (b := used2) (by omega)
          (by framecalc using hm3 :
            (region scrPtr used1 ⋆ region (scrPtr + BitVec.ofNat 64 used1) used2 ⋆ _) m3)
      fbranch hzwNz hzwZ
      · fbranch hz0Nz hz0Z
        · obtain ⟨rfl, hzwEq⟩ := hZwT hzwNz
          obtain ⟨rfl, hz0Eq⟩ := hZ0T hz0Nz
          have hslZw := sep_mono (P' := AcbSlot zw) (fun _ h => q_region80_to_acbSlot h)
            (by rw [hzwEq]; framecalc using hm3 : (region zw 80 ⋆ _) m3)
          have hslZ0 := sep_mono (P' := ArbSlot z0) (fun _ h => q_region40_to_arbSlot h)
            (by rw [hz0Eq]; framecalc using hslZw : (region z0 40 ⋆ _) m3)
          wp_unfold
          refine cert_acbSet_unary hAcbSet hwf1 (by framecalc using hslZ0)
            fun encX m4 hconX huniqX hm4 => ?_
          refine wp_call_spec hArbZero ?_; dsimp only [vals, Arg.val]
          refine ⟨st1, _, hwf1, by framecalc using hm4, fun m5 hm5 => ?_⟩
          dsimp only
          have hMerge120 : ∀ (stF : PoolState) (mF : Mem 64),
              (QqbarCtxPtrs ctx polyPtr arbPtr poolPtr arenaPtr stF ar
                (scrPtr + BitVec.ofNat 64 (80 + 40)) (scrCap - (80 + 40)) ⋆
               WithDom (QqbarIsoAt stF xPtr Px zx) dX ⋆
               AcbSlot zw ⋆ ArbSlot z0 ⋆ R) mF →
              (QqbarCtxPtrs ctx polyPtr arbPtr poolPtr arenaPtr stF ar
                (scrPtr + BitVec.ofNat 64 (80 + 40)) (scrCap - (80 + 40)) ⋆
               region scrPtr (80 + 40) ⋆
               WithDom (QqbarIsoAt stF xPtr Px zx) dX ⋆ R) mF := by
            intro stF mF hmF
            have hr1 := sep_mono (P' := region zw 80) (fun _ h => q_acbSlot_to_region80 h)
              (by framecalc using hmF : (AcbSlot zw ⋆ _) mF)
            have hr2 := sep_mono (P' := region z0 40) (fun _ h => q_arbSlot_to_region40 h)
              (by framecalc using hr1 : (ArbSlot z0 ⋆ _) mF)
            rw [hzwEq, hz0Eq] at hr2
            have hm120 := region_merge_step (a := 80) (b := 40) (by omega)
              (by framecalc using hr2 :
                (region scrPtr 80 ⋆ region (scrPtr + BitVec.ofNat 64 80) 40 ⋆ _) mF)
            framecalc using hm120
          have hJout := hJ
          fjoin_vars (inv := fun res precB mBrk =>
            ∃ stF : PoolState,
              (res = BitVec.ofInt 64 (-2) ∨ res = 0#64) ∧
              stF.Wf ∧ st.Extends stF ∧ (res = 0#64 → zx.2 ≠ 0) ∧
              (QqbarCtxPtrs ctx polyPtr arbPtr poolPtr arenaPtr stF ar
                (scrPtr + BitVec.ofNat 64 (80 + 40)) (scrCap - (80 + 40)) ⋆
               WithDom (QqbarIsoAt stF xPtr Px zx) dX ⋆
               AcbSlot zw ⋆ ArbSlot z0 ⋆ R) mBrk)
          · rintro ⟨stF, hres, hwfF, hExtF, hne0, hmBrk⟩
            wp_unfold
            exact hJout _ _ ⟨stF, hres, hwfF, hExtF, hne0, hMerge120 stF _ hmBrk⟩
          · have hBrk := hJ
            fwhile_vars (μ := fun prec => 4097 - prec.toNat)
              (inv := fun prec mL =>
                ∃ (stL : PoolState) (vw : AcbVal),
                  1 ≤ prec.toNat ∧ stL.Wf ∧ st.Extends stL ∧
                  vw.contains zx ∧
                  (∀ u : CComplex, vw.contains u → evalZPolyC Px u = (0, 0) → u = zx) ∧
                  (QqbarCtxPtrs ctx polyPtr arbPtr poolPtr arenaPtr stL ar
                    (scrPtr + BitVec.ofNat 64 (80 + 40)) (scrCap - (80 + 40)) ⋆
                   WithDom (QqbarIsoAt stL xPtr Px zx) dX ⋆
                   AcbAt stL zw vw ⋆ ArbAt stL z0 (.ball (RatBall.point 0)) ⋆ R) mL)
            · rintro ⟨stL, vw, hprecPos, hwfL, hExtL, hcon, huniq, hmL⟩
              fbranch hprecLe hprecGt
              · have hprecNat : prec.toNat ≤ 4096 := hprecLe
                refine wp_join0 (fun mNZ =>
                  ∃ stF : PoolState, stF.Wf ∧ st.Extends stF ∧ zx.2 ≠ 0 ∧
                    (QqbarCtxPtrs ctx polyPtr arbPtr poolPtr arenaPtr stF ar
                      (scrPtr + BitVec.ofNat 64 (80 + 40)) (scrCap - (80 + 40)) ⋆
                     WithDom (QqbarIsoAt stF xPtr Px zx) dX ⋆
                     AcbSlot zw ⋆ ArbSlot z0 ⋆ R) mNZ) ?_ ?_
                · rintro _ mNZ ⟨stF, hwfF, hExtF, hnz, hmNZ⟩
                  wp_unfold
                  exact hBrk 0#64 prec mNZ
                    ⟨stF, Or.inr rfl, hwfF, hExtF, fun _ => hnz, hmNZ⟩
                · intro _ hJnz
                  let sP := scrPtr + BitVec.ofNat 64 (80 + 40)
                  let sC := scrCap - (80 + 40)
                  have hAC := qqbarCtxPtrs_to_arbCtx (by framecalc using hmL :
                    (QqbarCtxPtrs ctx polyPtr arbPtr poolPtr arenaPtr stL ar sP sC ⋆ _) mL)
                  have hwu := q_acbAt_unpack (by framecalc using hAC : (AcbAt stL zw vw ⋆ _) mL)
                  have hneImZ0 : zw + 40#64 ≠ z0 := cert_arbAt_disj_ne (by framecalc using hwu :
                    (ArbAt stL (zw + 40#64) vw.2 ⋆ ArbAt stL z0 (.ball (RatBall.point 0)) ⋆ _) mL)
                  have hPair0 := q_arbCmpPair_of_disj (by framecalc using hwu :
                    (ArbAt stL (zw + 40#64) vw.2 ⋆ ArbAt stL z0 (.ball (RatBall.point 0)) ⋆ _) mL)
                  wp_unfold
                  refine wp_call_spec hArbGt ?_; dsimp only [vals, Arg.val]
                  refine ⟨poolPtr, sP, stL, sC, vw.2, .ball (RatBall.point 0), _, hwfL,
                    by framecalc using hPair0, fun rcGt stA mA hrcGt hwfA hExtLA hGtS hmA => ?_⟩
                  dsimp only
                  have hExt0A := PoolState.Extends.trans hExtL hExtLA
                  fbranch hgtNz hgtZ
                  · have h1 : rcGt = 1#64 := hrcGt.resolve_left hgtNz
                    have hlt0 : (0 : CReal) < zx.2 :=
                      hGtS h1 zx.2 0 hcon.2 cert_point0_contains_zero
                    have hD := q_arbCmpPair_to_disj hneImZ0 (by framecalc using hmA :
                      (ArbCmpPair stA (zw + 40#64) z0 vw.2 (.ball (RatBall.point 0)) ⋆ _) mA)
                    have hreA := sep_mono (P' := ArbAt stA zw vw.1)
                      (fun _ h => q_arbAt_mono hExtLA h)
                      (by framecalc using hD : (ArbAt stL zw vw.1 ⋆ _) mA)
                    have hzwA := q_acbAt_pack (p := zw) (by framecalc using hreA :
                      (ArbAt stA zw vw.1 ⋆ ArbAt stA (zw + 40#64) vw.2 ⋆ _) mA)
                    have hIsoA := sep_mono (P' := WithDom (QqbarIsoAt stA xPtr Px zx) dX)
                      (fun _ h => q_qqbarIsoAt_withDom_mono hExtLA h)
                      (by framecalc using hzwA : (WithDom (QqbarIsoAt stL xPtr Px zx) dX ⋆ _) mA)
                    have hctxA := qqbarCtxPtrs_of_arbCtx (by framecalc using hIsoA :
                      (ArbCtxPtrs arbPtr poolPtr stA sP sC ⋆ _) mA)
                    have hs1 := q_acbAt_to_slot_sep (by framecalc using hctxA :
                      (AcbAt stA zw vw ⋆ _) mA)
                    have hs2 := q_arbAt_to_slot_sep (by framecalc using hs1 :
                      (ArbAt stA z0 (.ball (RatBall.point 0)) ⋆ _) mA)
                    exact hJnz mA ⟨stA, hwfA, hExt0A, by grind, by framecalc using hs2⟩
                  · wp_unfold
                    refine wp_call_spec hArbLt ?_; dsimp only [vals, Arg.val]
                    refine ⟨poolPtr, sP, stA, sC, vw.2, .ball (RatBall.point 0), _, hwfA,
                      by framecalc using hmA, fun rcLt stB mB hrcLt hwfB hExtAB hLtS hmB => ?_⟩
                    dsimp only
                    have hExtLB := PoolState.Extends.trans hExtLA hExtAB
                    have hExt0B := PoolState.Extends.trans hExt0A hExtAB
                    have hD := q_arbCmpPair_to_disj hneImZ0 (by framecalc using hmB :
                      (ArbCmpPair stB (zw + 40#64) z0 vw.2 (.ball (RatBall.point 0)) ⋆ _) mB)
                    have hreB := sep_mono (P' := ArbAt stB zw vw.1)
                      (fun _ h => q_arbAt_mono hExtLB h)
                      (by framecalc using hD : (ArbAt stL zw vw.1 ⋆ _) mB)
                    have hzwB := q_acbAt_pack (p := zw) (by framecalc using hreB :
                      (ArbAt stB zw vw.1 ⋆ ArbAt stB (zw + 40#64) vw.2 ⋆ _) mB)
                    have hIsoB := sep_mono (P' := WithDom (QqbarIsoAt stB xPtr Px zx) dX)
                      (fun _ h => q_qqbarIsoAt_withDom_mono hExtLB h)
                      (by framecalc using hzwB : (WithDom (QqbarIsoAt stL xPtr Px zx) dX ⋆ _) mB)
                    fbranch hltNz hltZ
                    · have h1 : rcLt = 1#64 := hrcLt.resolve_left hltNz
                      have hlt0 : zx.2 < (0 : CReal) :=
                        hLtS h1 zx.2 0 hcon.2 cert_point0_contains_zero
                      have hctxB := qqbarCtxPtrs_of_arbCtx (by framecalc using hIsoB :
                        (ArbCtxPtrs arbPtr poolPtr stB sP sC ⋆ _) mB)
                      have hs1 := q_acbAt_to_slot_sep (by framecalc using hctxB :
                        (AcbAt stB zw vw ⋆ _) mB)
                      have hs2 := q_arbAt_to_slot_sep (by framecalc using hs1 :
                        (ArbAt stB z0 (.ball (RatBall.point 0)) ⋆ _) mB)
                      exact hJnz mB ⟨stB, hwfB, hExt0B, by grind, by framecalc using hs2⟩
                    · refine cert_refine_unary hRefine hwfB hcon huniq (by framecalc using hIsoB)
                        fun rcR stC vw' mC _ hwfC hExtBC => ⟨fun h1 hc' hu' hmC => ?_,
                          fun h0 hmC => ?_⟩
                      · subst h1; dsimp only
                        have hExt0C := PoolState.Extends.trans hExt0B hExtBC
                        have hz0C := sep_mono (P' := ArbAt stC z0 (.ball (RatBall.point 0)))
                          (fun _ h => q_arbAt_mono hExtBC h)
                          (by framecalc using hmC :
                            (ArbAt stB z0 (.ball (RatBall.point 0)) ⋆ _) mC)
                        have hctxC := qqbarCtxPtrs_of_arbCtx (by framecalc using hz0C :
                          (ArbCtxPtrs arbPtr poolPtr stC sP sC ⋆ _) mC)
                        fbranch hrFail hrOk
                        · exact absurd hrFail (by decide)
                        · wp_unfold
                          have h2p : (prec * 2#64).toNat = 2 * prec.toNat := by
                            rw [BitVec.toNat_mul, show (2#64 : BitVec 64).toNat = 2 from rfl,
                              Nat.mod_eq_of_lt (by omega)]; omega
                          exact hBack (prec * 2#64) mC (by omega)
                            ⟨stC, vw', by omega, hwfC, hExt0C, hc', hu', by framecalc using hctxC⟩
                      · subst h0; dsimp only
                        have hExt0C := PoolState.Extends.trans hExt0B hExtBC
                        have hz0C := q_arbAt_to_slot_sep (by framecalc using hmC :
                          (ArbAt stB z0 (.ball (RatBall.point 0)) ⋆ _) mC)
                        have hctxC := qqbarCtxPtrs_of_arbCtx (by framecalc using hz0C :
                          (ArbCtxPtrs arbPtr poolPtr stC sP sC ⋆ _) mC)
                        fbranch hrFail hrOk
                        · wp_unfold
                          exact hBrk (BitVec.ofInt 64 (-2)) prec mC
                            ⟨stC, Or.inl rfl, hwfC, hExt0C, fun h => absurd h (by decide),
                              by framecalc using hctxC⟩
                        · exact absurd rfl hrOk
              · wp_unfold
                have hs1 := q_acbAt_to_slot_sep (by framecalc using hmL : (AcbAt stL zw vw ⋆ _) mL)
                have hs2 := q_arbAt_to_slot_sep (by framecalc using hs1 :
                  (ArbAt stL z0 (.ball (RatBall.point 0)) ⋆ _) mL)
                exact hBrk (BitVec.ofInt 64 (-2)) prec mL
                  ⟨stL, Or.inl rfl, hwfL, hExtL, fun h => absurd h (by decide),
                    by framecalc using hs2⟩
            · exact hJ 128#64 m5 ⟨st1, encX, by decide, hwf1, hExt1, hconX, huniqX,
                by framecalc using hm5⟩
        · wp_unfold
          exact hJ (BitVec.ofInt 64 (-2)) m3 ⟨st1, Or.inl rfl, hwf1, hExt1,
            fun h => absurd h (by decide), by framecalc using hMergeScr⟩
      · wp_unfold
        exact hJ (BitVec.ofInt 64 (-2)) m3 ⟨st1, Or.inl rfl, hwf1, hExt1,
          fun h => absurd h (by decide), by framecalc using hMergeScr⟩

/-! ## 2. `qqbar_equal_cert_wp` -/

theorem qqbar_equal_cert_wp (Γ : Env)
    (hEqual : Γ.Has "qqbar_equal" qqbarEqualFullSpec)
    (hOverlaps : Γ.Has "acb_overlaps" acbOverlapsFullSpec)
    (hScrAlloc : Γ.Has "arb_ctx_alloc" arbCtxAllocSpec)
    (hAcbSet : Γ.Has "acb_set" acbSetFullSpec)
    (hRefine : Γ.Has "qqbar_refine_enclosure" qqbarRefineEnclosureFullSpec) :
    ∀ xs m Q X, qqbarEqualCertSpec xs m Q X →
      Func.wp Γ qqbar_equal_cert.body xs m Q X := by
  rintro ⟨ctx, xPtr, yPtr, ⟨⟩⟩ m Q X
    ⟨polyPtr, arbPtr, poolPtr, arenaPtr, scrPtr, scrCap, st, ar, Px, Py, zx, zy, dX, dY, R,
      hwfSt, hwfAr, hm, hQ⟩
  dsimp only [Func.wp, qqbar_equal_cert, qqbar_equal_cert_body]
  fbranch hxyEq hxyNe
  · wp_unfold
    have hzEq : zx = zy := (cert_cmpPair_unpack_x (by framecalc using hm :
      (QqbarCmpPairDom st xPtr yPtr Px Py zx zy dX dY ⋆ _) m)).1 hxyEq |>.2
    exact hQ 1#64 st m (Or.inr (Or.inr rfl)) hwfSt (PoolState.Extends.refl st)
      (fun _ => hzEq) (fun h => absurd h (by decide)) hm
  · refine wp_call_spec hEqual ?_; dsimp only [vals, Arg.val]
    refine ⟨polyPtr, arbPtr, poolPtr, arenaPtr, scrPtr, scrCap, st, ar, Px, Py, zx, zy, dX, dY, R,
      hwfSt, hwfAr, hm, fun rcEq st1 m1 hrcEq hwf1 hExt1 hEq1 hm1 => ?_⟩
    dsimp only
    fbranch heqNz heqZ
    · wp_unfold
      have h1 : rcEq = 1#64 := hrcEq.resolve_left heqNz
      exact hQ 1#64 st1 m1 (Or.inr (Or.inr rfl)) hwf1 hExt1
        (fun _ => hEq1 h1) (fun h => absurd h (by decide)) hm1
    · -- Fast path: `acb_overlaps(ac, &x->enclosure, &y->enclosure) == 0`
      obtain ⟨hcap58, hscrPos, hscrFit, hu1⟩ := qqbarCtxPtrs_unpack (by framecalc using hm1 :
        (QqbarCtxPtrs ctx polyPtr arbPtr poolPtr arenaPtr st1 ar scrPtr scrCap ⋆ _) m1)
      have hldArb : loadVal m1 i64 (ctx + 8#64) = some arbPtr :=
        loadVal_cell64 (by framecalc using hu1)
      unfold QqbarCmpPairDom at hm1; simp only [show xPtr ≠ yPtr from hxyNe, ↓reduceIte] at hm1
      obtain ⟨encX, allocX, dPX, dEX, hneX, hrootX, hconX, huniqX, hdXEq, huX⟩ :=
        qqbarIsoAt_withDom_unpack
          (by framecalc using hm1 : (WithDom (QqbarIsoAt st1 xPtr Px zx) dX ⋆ _) m1)
      obtain ⟨encY, allocY, dPY, dEY, hneY, hrootY, hconY, huniqY, hdYEq, huY⟩ :=
        qqbarIsoAt_withDom_unpack
          (by framecalc using huX : (WithDom (QqbarIsoAt st1 yPtr Py zy) dY ⋆ _) m1)
      have hEXorig : (WithDom (AcbAt st1 (xPtr + 24#64) encX) dEX ⋆
          (WithDom (FmpzPolyAtCap st1 xPtr Px allocX) dPX ⋆
            WithDom (FmpzPolyAtCap st1 yPtr Py allocY) dPY ⋆
            WithDom (AcbAt st1 (yPtr + 24#64) encY) dEY ⋆
            QqbarCtxPtrs ctx polyPtr arbPtr poolPtr arenaPtr st1 ar scrPtr scrCap ⋆ R)) m1 := by
        framecalc using huY
      have hEYorig : (WithDom (AcbAt st1 (yPtr + 24#64) encY) dEY ⋆
          (WithDom (FmpzPolyAtCap st1 xPtr Px allocX) dPX ⋆
            WithDom (AcbAt st1 (xPtr + 24#64) encX) dEX ⋆
            WithDom (FmpzPolyAtCap st1 yPtr Py allocY) dPY ⋆
            QqbarCtxPtrs ctx polyPtr arbPtr poolPtr arenaPtr st1 ar scrPtr scrCap ⋆ R)) m1 := by
        framecalc using huY
      have hAC1 := qqbarCtxPtrs_to_arbCtx (by framecalc using huY :
        (QqbarCtxPtrs ctx polyPtr arbPtr poolPtr arenaPtr st1 ar scrPtr scrCap ⋆ _) m1)
      obtain ⟨_, _, _, hAcb1⟩ := arbCtxPtrs_to_acbCtx hAC1
      have hE1 := withDom_elim (by framecalc using hAcb1 :
        (WithDom (AcbAt st1 (xPtr + 24#64) encX) dEX ⋆ _) m1)
      have hE2 := withDom_elim (by framecalc using hE1 :
        (WithDom (AcbAt st1 (yPtr + 24#64) encY) dEY ⋆ _) m1)
      wp_unfold; refine ⟨arbPtr, hldArb, ?_⟩
      refine wp_call_spec (hOverlaps.of_le Spec.le_or_left) ?_; dsimp only [vals, Arg.val]
      refine ⟨poolPtr, scrPtr, scrCap, st1, encX, encY, _, hwf1, hcap58, hscrPos, hscrFit,
        by framecalc using hE2, fun rcOv st2 m2 hrcOv hwf2 hExt12 hOvSound hm2 => ?_⟩
      dsimp only
      have hExt02 := PoolState.Extends.trans hExt1 hExt12
      have hWDX := cert_acbAt_dom_transfer hEXorig (by framecalc using hm2 :
        (AcbAt st2 (xPtr + 24#64) encX ⋆ _) m2)
      have hWDY := cert_acbAt_dom_transfer hEYorig (by framecalc using hWDX :
        (AcbAt st2 (yPtr + 24#64) encY ⋆ _) m2)
      have hPX2 := sep_mono (P' := WithDom (FmpzPolyAtCap st2 xPtr Px allocX) dPX)
        (fun _ h => q_fmpzPolyAtCap_withDom_mono hExt12 h)
        (by framecalc using hWDY : (WithDom (FmpzPolyAtCap st1 xPtr Px allocX) dPX ⋆ _) m2)
      have hPY2 := sep_mono (P' := WithDom (FmpzPolyAtCap st2 yPtr Py allocY) dPY)
        (fun _ h => q_fmpzPolyAtCap_withDom_mono hExt12 h)
        (by framecalc using hPX2 : (WithDom (FmpzPolyAtCap st1 yPtr Py allocY) dPY ⋆ _) m2)
      have hIsoX := qqbarIsoAt_withDom_pack hneX hrootX hconX huniqX (by framecalc using hPY2 :
        (WithDom (FmpzPolyAtCap st2 xPtr Px allocX) dPX ⋆
          WithDom (AcbAt st2 (xPtr + 24#64) encX) dEX ⋆ _) m2)
      rw [withDom_congr (fun a => (hdXEq a).symm)] at hIsoX
      have hIsoY := qqbarIsoAt_withDom_pack hneY hrootY hconY huniqY (by framecalc using hIsoX :
        (WithDom (FmpzPolyAtCap st2 yPtr Py allocY) dPY ⋆
          WithDom (AcbAt st2 (yPtr + 24#64) encY) dEY ⋆ _) m2)
      rw [withDom_congr (fun a => (hdYEq a).symm)] at hIsoY
      have hArb2 := acbCtxPtrs_to_arbCtx hcap58 hscrPos hscrFit (by framecalc using hIsoY :
        (AcbCtxPtrs arbPtr poolPtr st2 scrPtr scrCap ⋆ _) m2)
      have hctx2 := qqbarCtxPtrs_of_arbCtx (by framecalc using hArb2 :
        (ArbCtxPtrs arbPtr poolPtr st2 scrPtr scrCap ⋆ _) m2)
      have hPair2 : (QqbarCtxPtrs ctx polyPtr arbPtr poolPtr arenaPtr st2 ar scrPtr scrCap ⋆
          QqbarCmpPairDom st2 xPtr yPtr Px Py zx zy dX dY ⋆ R) m2 := by
        unfold QqbarCmpPairDom; simp only [show xPtr ≠ yPtr from hxyNe, ↓reduceIte]
        framecalc using hctx2
      fbranch hovZ hovNz
      · wp_unfold
        have hneZ : zx ≠ zy := fun hz =>
          hOvSound hovZ zx ⟨hconX, hz ▸ hconY⟩
        exact hQ 0#64 st2 m2 (Or.inr (Or.inl rfl)) hwf2 hExt02
          (fun h => absurd h (by decide)) (fun _ => hneZ) hPair2
      · -- Refinement loop on scratch `zw[2]` (160 B)
        obtain ⟨_, _, _, hu2⟩ := qqbarCtxPtrs_unpack (by framecalc using hPair2 :
          (QqbarCtxPtrs ctx polyPtr arbPtr poolPtr arenaPtr st2 ar scrPtr scrCap ⋆ _) m2)
        have hldS0 : loadVal m2 i64 (arbPtr + 8#64) = some scrPtr :=
          loadVal_cell64 (by framecalc using hu2)
        have hldC0 : loadVal m2 i64 (arbPtr + 16#64) = some (BitVec.ofNat 64 scrCap) :=
          loadVal_cell64 (by framecalc using hu2)
        wp_unfold; refine ⟨scrPtr, hldS0, BitVec.ofNat 64 scrCap, hldC0, ?_⟩
        refine wp_call_spec hScrAlloc ?_; dsimp only [vals, Arg.val]
        refine ⟨poolPtr, scrPtr, scrCap, _, hcap58, hscrPos, hscrFit,
          by framecalc using hu2, fun zw m3 hzwRes => ?_⟩
        dsimp only; wp_unfold
        fjoin_vars (inv := fun res mF =>
          ∃ (stF : PoolState) (used : Nat),
            (res = BitVec.ofInt 64 (-2) ∨ res = 0#64) ∧ used ≤ scrCap ∧
            stF.Wf ∧ st.Extends stF ∧ (res = 0#64 → zx ≠ zy) ∧
            (QqbarCtxPtrs ctx polyPtr arbPtr poolPtr arenaPtr stF ar
              (scrPtr + BitVec.ofNat 64 used) (scrCap - used) ⋆
             region scrPtr used ⋆
             QqbarCmpPairDom stF xPtr yPtr Px Py zx zy dX dY ⋆ R) mF)
        · rintro ⟨stF, used, hres, husedLe, hwfF, hExtF, hneZ, hmF⟩
          have hArbF := qqbarCtxPtrs_to_arbCtx (by framecalc using hmF :
            (QqbarCtxPtrs ctx polyPtr arbPtr poolPtr arenaPtr stF ar
              (scrPtr + BitVec.ofNat 64 used) (scrCap - used) ⋆ _) mF)
          obtain ⟨hok1, hok2, hmRest⟩ := arbCtxPtrs_restore_region hcap58 hscrPos hscrFit husedLe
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
          have hres3 : res = BitVec.ofInt 64 (-2) ∨ res = 0#64 ∨ res = 1#64 := by
            rcases hres with rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inl rfl)
          have hne1 : res = 1#64 → zx = zy := by
            intro h1; rcases hres with rfl | rfl <;> exact absurd h1 (by decide)
          exact hQ res stF _ hres3 hwfF hExtF hne1 hneZ (by framecalc using hctxF)
        · fbranch hzwNz hzwZ
          · rcases hzwRes with ⟨h0, _⟩ | ⟨hzwEq, _, h160Le, hm3⟩
            · exact absurd h0 hzwNz
            have hal160 :
                (((if (2#64 * 80#64 : BitVec 64).toNat = 0 then 8
                   else (2#64 * 80#64 : BitVec 64).toNat) + 7) / 8) * 8 = 160 := by decide
            rw [show (2 : BitVec 64) * 80 = 2#64 * 80#64 from rfl, hal160] at h160Le hm3
            have hsub := arbCtxPtrs_sub_bounds hcap58 hscrPos hscrFit h160Le
            have hsl1 := cert_region160_to_acbSlots2
              (by rw [hzwEq]; framecalc using hm3 : (region zw 160 ⋆ _) m3)
            wp_unfold
            refine cert_acbSet_cmpPair_x hAcbSet hwf2 (by framecalc using hsl1)
              fun encX2 m4 hcX2 huX2 hm4 => ?_
            wp_unfold
            refine cert_acbSet_cmpPair_y hAcbSet hwf2 (by framecalc using hm4)
              fun encY2 m5 hcY2 huY2 hm5 => ?_
            have hctx5 := qqbarCtxPtrs_pack hsub.1 hsub.2.1 hsub.2.2 (by framecalc using hm5 :
              (cell64 ctx polyPtr ⋆ cell64 (ctx + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
                cell64 (polyPtr + 8#64) arenaPtr ⋆ cell64 arbPtr poolPtr ⋆
                cell64 (arbPtr + 8#64) (scrPtr + 160#64) ⋆
                cell64 (arbPtr + 16#64) (BitVec.ofNat 64 (scrCap - 160)) ⋆
                BiPool.At poolPtr st2 ⋆ FlintArenaAt arenaPtr ar ⋆
                region (scrPtr + 160#64) (scrCap - 160) ⋆ _) m5)
            have hMerge160 : ∀ (stF : PoolState) (mF : Mem 64),
                (QqbarCtxPtrs ctx polyPtr arbPtr poolPtr arenaPtr stF ar
                  (scrPtr + 160#64) (scrCap - 160) ⋆
                 QqbarCmpPairDom stF xPtr yPtr Px Py zx zy dX dY ⋆
                 AcbSlot zw ⋆ AcbSlot (zw + 80#64) ⋆ R) mF →
                (QqbarCtxPtrs ctx polyPtr arbPtr poolPtr arenaPtr stF ar
                  (scrPtr + BitVec.ofNat 64 160) (scrCap - 160) ⋆
                 region scrPtr 160 ⋆
                 QqbarCmpPairDom stF xPtr yPtr Px Py zx zy dX dY ⋆ R) mF := by
              intro stF mF hmF
              have hr160 := cert_acbSlots2_to_region160 (by framecalc using hmF :
                (AcbSlot zw ⋆ AcbSlot (zw + 80#64) ⋆ _) mF)
              rw [hzwEq] at hr160; framecalc using hr160
            have hJout := hJ
            fjoin_vars (inv := fun res precB mBrk =>
              ∃ stF : PoolState,
                (res = BitVec.ofInt 64 (-2) ∨ res = 0#64) ∧
                stF.Wf ∧ st.Extends stF ∧ (res = 0#64 → zx ≠ zy) ∧
                (QqbarCtxPtrs ctx polyPtr arbPtr poolPtr arenaPtr stF ar
                  (scrPtr + 160#64) (scrCap - 160) ⋆
                 QqbarCmpPairDom stF xPtr yPtr Px Py zx zy dX dY ⋆
                 AcbSlot zw ⋆ AcbSlot (zw + 80#64) ⋆ R) mBrk)
            · rintro ⟨stF, hres, hwfF, hExtF, hneZ, hmBrk⟩
              wp_unfold
              exact hJout _ _ ⟨stF, 160, hres, h160Le, hwfF, hExtF, hneZ, hMerge160 stF _ hmBrk⟩
            · have hBrk := hJ
              fwhile_vars (μ := fun prec => 4097 - prec.toNat)
                (inv := fun prec mL =>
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
              · rintro ⟨stL, vw0, vw1, hprecPos, hwfL, hExtL, hcon0, huniq0, hcon1, huniq1, hmL⟩
                fbranch hprecLe hprecGt
                · have hprecNat : prec.toNat ≤ 4096 := hprecLe
                  have hAC0 := qqbarCtxPtrs_to_arbCtx (by framecalc using hmL :
                    (QqbarCtxPtrs ctx polyPtr arbPtr poolPtr arenaPtr stL ar
                      (scrPtr + 160#64) (scrCap - 160) ⋆ _) mL)
                  refine cert_refine_cmpPair_x hRefine hwfL hcon0 huniq0
                    (by framecalc using hAC0) fun _ stA vw0' mA _ hwfA hExtLA =>
                      ⟨fun h1 hc0' hu0' hmA => ?_, fun h0 hmA => ?_⟩
                  · subst h1; dsimp only
                    have hExt0A := PoolState.Extends.trans hExtL hExtLA
                    have hw1A := sep_mono (P' := AcbAt stA (zw + 80#64) vw1)
                      (fun _ h => q_acbAt_mono hExtLA h)
                      (by framecalc using hmA : (AcbAt stL (zw + 80#64) vw1 ⋆ _) mA)
                    fbranch hr1Fail hr1Ok
                    · exact absurd hr1Fail (by decide)
                    · wp_unfold
                      refine cert_refine_cmpPair_y hRefine hwfA hcon1 huniq1
                        (by framecalc using hw1A) fun _ stB vw1' mB _ hwfB hExtAB =>
                          ⟨fun h1 hc1' hu1' hmB => ?_, fun h0 hmB => ?_⟩
                      · subst h1; dsimp only
                        have hExt0B := PoolState.Extends.trans hExt0A hExtAB
                        have hw0B := sep_mono (P' := AcbAt stB zw vw0')
                          (fun _ h => q_acbAt_mono hExtAB h)
                          (by framecalc using hmB : (AcbAt stA zw vw0' ⋆ _) mB)
                        fbranch hr2Fail hr2Ok
                        · exact absurd hr2Fail (by decide)
                        · obtain ⟨_, _, _, hAcbB⟩ := arbCtxPtrs_to_acbCtx (by framecalc using hw0B :
                            (ArbCtxPtrs arbPtr poolPtr stB
                              (scrPtr + 160#64) (scrCap - 160) ⋆ _) mB)
                          wp_unfold
                          refine wp_call_spec (hOverlaps.of_le Spec.le_or_left) ?_
                          dsimp only [vals, Arg.val]
                          refine ⟨poolPtr, scrPtr + 160#64, scrCap - 160, stB, vw0', vw1', _,
                            hwfB, hsub.1, hsub.2.1, hsub.2.2, by framecalc using hAcbB,
                            fun rcOvL stC mC _ hwfC hExtBC hOvSL hmC => ?_⟩
                          dsimp only
                          have hExt0C := PoolState.Extends.trans hExt0B hExtBC
                          have hPairC := sep_mono
                            (P' := QqbarCmpPairDom stC xPtr yPtr Px Py zx zy dX dY)
                            (fun _ h => QqbarCmpPairDom.mono hExtBC h)
                            (by framecalc using hmC :
                              (QqbarCmpPairDom stB xPtr yPtr Px Py zx zy dX dY ⋆ _) mC)
                          have hArbC := acbCtxPtrs_to_arbCtx hsub.1 hsub.2.1 hsub.2.2
                            (by framecalc using hPairC :
                              (AcbCtxPtrs arbPtr poolPtr stC
                                (scrPtr + 160#64) (scrCap - 160) ⋆ _) mC)
                          have hctxC := qqbarCtxPtrs_of_arbCtx (by framecalc using hArbC :
                            (ArbCtxPtrs arbPtr poolPtr stC
                              (scrPtr + 160#64) (scrCap - 160) ⋆ _) mC)
                          fbranch hovLZ hovLNz
                          · wp_unfold
                            have hneZ : zx ≠ zy := fun hz =>
                              hOvSL hovLZ zx ⟨hc0', hz ▸ hc1'⟩
                            have hslC := cert_acbAt2_to_slots (by framecalc using hctxC :
                              (AcbAt stC zw vw0' ⋆ AcbAt stC (zw + 80#64) vw1' ⋆ _) mC)
                            exact hBrk 0#64 prec mC ⟨stC, Or.inr rfl, hwfC, hExt0C,
                              fun _ => hneZ, by framecalc using hslC⟩
                          · wp_unfold
                            have h2p : (prec * 2#64).toNat = 2 * prec.toNat := by
                              rw [BitVec.toNat_mul, show (2#64 : BitVec 64).toNat = 2 from rfl,
                                Nat.mod_eq_of_lt (by omega)]; omega
                            exact hBack (prec * 2#64) mC (by omega)
                              ⟨stC, vw0', vw1', by omega, hwfC, hExt0C, hc0', hu0', hc1', hu1',
                                by framecalc using hctxC⟩
                      · subst h0; dsimp only
                        have hExt0B := PoolState.Extends.trans hExt0A hExtAB
                        fbranch hr2Fail hr2Ok
                        · wp_unfold
                          have hctxB := qqbarCtxPtrs_of_arbCtx (by framecalc using hmB :
                            (ArbCtxPtrs arbPtr poolPtr stB
                              (scrPtr + 160#64) (scrCap - 160) ⋆ _) mB)
                          have hsl0B := q_acbAt_to_slot_sep
                            (by framecalc using hctxB : (AcbAt stA zw vw0' ⋆ _) mB)
                          exact hBrk (BitVec.ofInt 64 (-2)) prec mB
                            ⟨stB, Or.inl rfl, hwfB, hExt0B, fun h => absurd h (by decide),
                              by framecalc using hsl0B⟩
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
                      exact hBrk (BitVec.ofInt 64 (-2)) prec mA
                        ⟨stA, Or.inl rfl, hwfA, hExt0A, fun h => absurd h (by decide),
                          by framecalc using hsl1A⟩
                    · exact absurd rfl hr1Ok
                · wp_unfold
                  have hslL := cert_acbAt2_to_slots (by framecalc using hmL :
                    (AcbAt stL zw vw0 ⋆ AcbAt stL (zw + 80#64) vw1 ⋆ _) mL)
                  exact hBrk (BitVec.ofInt 64 (-2)) prec mL
                    ⟨stL, Or.inl rfl, hwfL, hExtL, fun h => absurd h (by decide),
                      by framecalc using hslL⟩
              · exact hJ 128#64 m5 ⟨st2, encX2, encY2, by decide, hwf2, hExt02,
                  hcX2, huX2, hcY2, huY2, by framecalc using hctx5⟩
          · rcases hzwRes with ⟨_, hm3⟩ | ⟨_, hne, _⟩
            · wp_unfold
              have hctx3 := qqbarCtxPtrs_pack hcap58 hscrPos hscrFit (by framecalc using hm3 :
                (cell64 ctx polyPtr ⋆ cell64 (ctx + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
                  cell64 (polyPtr + 8#64) arenaPtr ⋆ cell64 arbPtr poolPtr ⋆
                  cell64 (arbPtr + 8#64) scrPtr ⋆
                  cell64 (arbPtr + 16#64) (BitVec.ofNat 64 scrCap) ⋆
                  BiPool.At poolPtr st2 ⋆ FlintArenaAt arenaPtr ar ⋆
                  region scrPtr scrCap ⋆ _) m3)
              have hreg0 : (region scrPtr 0 ⋆
                  (QqbarCtxPtrs ctx polyPtr arbPtr poolPtr arenaPtr st2 ar
                    (scrPtr + BitVec.ofNat 64 0) (scrCap - 0) ⋆
                   QqbarCmpPairDom st2 xPtr yPtr Px Py zx zy dX dY ⋆ R)) m3 := by
                rw [region_zero]; simp only [BitVec.add_zero, Nat.sub_zero]; framecalc using hctx3
              exact hJ (BitVec.ofInt 64 (-2)) m3 ⟨st2, 0, Or.inl rfl, Nat.zero_le _, hwf2, hExt02,
                fun h => absurd h (by decide), by framecalc using hreg0⟩
            · exact absurd hzwZ hne

/-! ## 3–5. `qqbar_cmp_part_cert_wp`, `qqbar_cmp_re_cert_wp`, & `qqbar_cmp_im_cert_wp` -/

theorem qqbar_cmp_part_cert_wp (Γ : Env)
    (hArbLt : Γ.Has "arb_lt" arbLtFullSpec)
    (hArbGt : Γ.Has "arb_gt" arbGtFullSpec)
    (hIsReal : Γ.Has "qqbar_is_real" qqbarIsRealFullSpec)
    (hEqual : Γ.Has "qqbar_equal" qqbarEqualFullSpec)
    (hScrAlloc : Γ.Has "arb_ctx_alloc" arbCtxAllocSpec)
    (hAcbSet : Γ.Has "acb_set" acbSetFullSpec)
    (hRefine : Γ.Has "qqbar_refine_enclosure" qqbarRefineEnclosureFullSpec)
    (hPartEq : Γ.Has "qqbar_part_equal_exact" qqbarPartEqualExactSpec) :
    ∀ xs m Q X, qqbarCmpPartCertSpec xs m Q X →
      Func.wp Γ qqbar_cmp_part_cert.body xs m Q X := by
  rintro ⟨ctx, xPtr, yPtr, isIm, ⟨⟩⟩ m Q X
    ⟨polyPtr, arbPtr, poolPtr, arenaPtr, scrPtr, scrCap, st, ar, Px, Py, zx, zy, dX, dY, R,
      hwfSt, hwfAr, hm, hQ⟩
  dsimp only [Func.wp, qqbar_cmp_part_cert, qqbar_cmp_part_cert_body]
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
        cert_cmpPair_part_arbCmpPair isIm (by framecalc using hm :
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
        exact hQ (BitVec.ofInt 64 (-1)) st1 m1 (Or.inr (Or.inl rfl)) hwf1 hExt1
          (fun _ => hLtSound h1eq px py hvx hvy) (fun h => absurd h (by decide))
          (fun h => absurd h (by decide)) (by framecalc using hBack1)
      · -- Fast path 2: `arb_gt(ac, ax, ay)`
        obtain ⟨vx2, vy2, Rest2, hvx2, hvy2, hPairArb2, hRepackArb2⟩ :=
          cert_cmpPair_part_arbCmpPair isIm (by framecalc using hBack1 :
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
          exact hQ 1#64 st2 m2 (Or.inr (Or.inr (Or.inr rfl))) hwf2 hExt02
            (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
            (fun _ => hGtSound h1eq px py hvx2 hvy2) (by framecalc using hBack2)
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
              fun rcEq st4 m4 hrcEq hwf4 hExt34 hEq4 hm4 => ?_⟩
            dsimp only
            have hExt04 := PoolState.Extends.trans hExt03 hExt34
            fbranch heqNz heqZ
            · wp_unfold
              have h1eq : rcEq = 1#64 := hrcEq.resolve_left heqNz
              have hzEq : zx = zy := hEq4 h1eq
              exact hQ 0#64 st4 m4 (Or.inr (Or.inr (Or.inl rfl))) hwf4 hExt04
                (fun h => absurd h (by decide))
                (fun _ => by rw [hzEq])
                (fun h => absurd h (by decide)) hm4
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
              dsimp only; wp_unfold
              fjoin_vars (inv := fun cmp mF =>
                ∃ (stF : PoolState) (used : Nat),
                  (cmp = BitVec.ofInt 64 (-2) ∨ cmp = BitVec.ofInt 64 (-1) ∨
                    cmp = 0#64 ∨ cmp = 1#64) ∧
                  used ≤ scrCap ∧ stF.Wf ∧ st.Extends stF ∧
                  (cmp = BitVec.ofInt 64 (-1) → px < py) ∧
                  (cmp = 0#64 → px = py) ∧
                  (cmp = 1#64 → py < px) ∧
                  (QqbarCtxPtrs ctx polyPtr arbPtr poolPtr arenaPtr stF ar
                    (scrPtr + BitVec.ofNat 64 used) (scrCap - used) ⋆
                   region scrPtr used ⋆
                   QqbarCmpPairDom stF xPtr yPtr Px Py zx zy dX dY ⋆ R) mF)
              · rintro ⟨stF, used, hcmp, husedLe, hwfF, hExtF, hltS, heqS, hgtS, hmF⟩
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
                exact hQ cmp stF _ hcmp hwfF hExtF hltS heqS hgtS (by framecalc using hctxF)
              · fbranch hzwNz hzwZ
                · rcases hzwRes with ⟨h0, _⟩ | ⟨hzwEq, _, h160Le, hm5⟩
                  · exact absurd h0 hzwNz
                  have hal160 :
                      (((if (2#64 * 80#64 : BitVec 64).toNat = 0 then 8
                         else (2#64 * 80#64 : BitVec 64).toNat) + 7) / 8) * 8 = 160 := by decide
                  rw [show (2 : BitVec 64) * 80 = 2#64 * 80#64 from rfl, hal160] at h160Le hm5
                  have hsub := arbCtxPtrs_sub_bounds hcap58 hscrPos hscrFit h160Le
                  have hsl1 := cert_region160_to_acbSlots2
                    (by rw [hzwEq]; framecalc using hm5 : (region zw 160 ⋆ _) m5)
                  wp_unfold
                  refine cert_acbSet_cmpPair_x hAcbSet hwf4 (by framecalc using hsl1)
                    fun encX m6 hconX huniqX hm6 => ?_
                  wp_unfold
                  refine cert_acbSet_cmpPair_y hAcbSet hwf4 (by framecalc using hm6)
                    fun encY m7 hconY huniqY hm7 => ?_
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
                        (scrPtr + BitVec.ofNat 64 160) (scrCap - 160) ⋆ region scrPtr 160 ⋆
                       QqbarCmpPairDom stF xPtr yPtr Px Py zx zy dX dY ⋆ R) mF := fun stF mF h => by
                    have hr := cert_acbSlots2_to_region160 (by framecalc using h :
                      (AcbSlot zw ⋆ AcbSlot (zw + 80#64) ⋆ _) mF)
                    rw [hzwEq] at hr; framecalc using hr
                  have hJout := hJ
                  fjoin_vars (inv := fun cmp chkB precB mBrk =>
                    ∃ stF : PoolState,
                      (cmp = BitVec.ofInt 64 (-2) ∨ cmp = BitVec.ofInt 64 (-1) ∨
                        cmp = 0#64 ∨ cmp = 1#64) ∧
                      stF.Wf ∧ st.Extends stF ∧
                      (cmp = BitVec.ofInt 64 (-1) → px < py) ∧
                      (cmp = 0#64 → px = py) ∧
                      (cmp = 1#64 → py < px) ∧
                      (QqbarCtxPtrs ctx polyPtr arbPtr poolPtr arenaPtr stF ar
                        (scrPtr + 160#64) (scrCap - 160) ⋆
                       QqbarCmpPairDom stF xPtr yPtr Px Py zx zy dX dY ⋆
                       AcbSlot zw ⋆ AcbSlot (zw + 80#64) ⋆ R) mBrk)
                  · rintro ⟨stF, hcmp, hwfF, hExtF, hltS, heqS, hgtS, hmBrk⟩
                    wp_unfold
                    exact hJout _ _ ⟨stF, 160, hcmp, h160Le, hwfF, hExtF, hltS, heqS, hgtS,
                      hMergeSlots stF _ hmBrk⟩
                  · have hBrk := hJ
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
                        refine cert_refine_cmpPair_x hRefine hwfL hcon0 huniq0
                          (by framecalc using hAC0) fun _ stA vw0' mA _ hwfA hExtLA =>
                            ⟨fun h1 hc0' hu0' hmA => ?_, fun h0 hmA => ?_⟩
                        · subst h1; dsimp only
                          have hExt0A := PoolState.Extends.trans hExtL hExtLA
                          have hw1A := sep_mono (P' := AcbAt stA (zw + 80#64) vw1)
                            (fun _ h => q_acbAt_mono hExtLA h)
                            (by framecalc using hmA : (AcbAt stL (zw + 80#64) vw1 ⋆ _) mA)
                          fbranch hr1Fail hr1Ok
                          · exact absurd hr1Fail (by decide)
                          · wp_unfold
                            refine cert_refine_cmpPair_y hRefine hwfA hcon1 huniq1
                              (by framecalc using hw1A) fun _ stB vw1' mB _ hwfB hExtAB =>
                                ⟨fun h1 hc1' hu1' hmB => ?_, fun h0 hmB => ?_⟩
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
                                      cert_zw_part_arbCmpPair isIm hc0' hc1'
                                        (by framecalc using hw0B :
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
                                      have hctxC := qqbarCtxPtrs_of_arbCtx (by
                                        framecalc using hPairC :
                                          (ArbCtxPtrs arbPtr poolPtr stC sP sC ⋆ _) mC)
                                      have hslC := cert_acbAt2_to_slots (by framecalc using hctxC :
                                        (AcbAt stC zw vw0' ⋆ AcbAt stC (zw + 80#64) vw1' ⋆ _) mC)
                                      exact hBrk (BitVec.ofInt 64 (-1)) checkedEq prec mC
                                        ⟨stC, Or.inr (Or.inl rfl), hwfC, hExt0C,
                                         fun _ => hLtSL h1eq px py hvp0 hvp1,
                                         fun h => absurd h (by decide),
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
                                      have hctxD := qqbarCtxPtrs_of_arbCtx (by
                                        framecalc using hPairD :
                                          (ArbCtxPtrs arbPtr poolPtr stD sP sC ⋆ _) mD)
                                      fbranch hgtLNz hgtLZ
                                      · wp_unfold
                                        have h1eq : rcGtL = 1#64 := hrcGtL.resolve_left hgtLNz
                                        have hslD := cert_acbAt2_to_slots (by
                                          framecalc using hctxD :
                                            (AcbAt stD zw vw0' ⋆
                                              AcbAt stD (zw + 80#64) vw1' ⋆ _) mD)
                                        exact hBrk 1#64 checkedEq prec mD
                                          ⟨stD, Or.inr (Or.inr (Or.inr rfl)), hwfD, hExt0D,
                                           fun h => absurd h (by decide),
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
                                            · refine cert_cmp_partEq_zw hPartEq hwfD hwfAr
                                                (by framecalc using hctxD)
                                                fun rcPE stPE mPE hrcPE hwfPE hExtPE hEqPE hmPE =>
                                                  ?_
                                              have hExt0PE :=
                                                PoolState.Extends.trans hExt0D hExtPE
                                              fbranch hpeNz hpeZ
                                              · wp_unfold
                                                have h1eq : rcPE = 1#64 := hrcPE.resolve_left hpeNz
                                                have hslP := cert_acbAt2_to_slots
                                                  (by framecalc using hmPE : (AcbAt stPE zw vw0' ⋆
                                                    AcbAt stPE (zw + 80#64) vw1' ⋆ _) mPE)
                                                exact hBrk 0#64 1#64 prec mPE
                                                  ⟨stPE, Or.inr (Or.inr (Or.inl rfl)), hwfPE,
                                                   hExt0PE, fun h => absurd h (by decide),
                                                   fun _ => by
                                                     have hEq := hEqPE h1eq; dsimp only [px, py]
                                                     by_cases him : isIm = 0#64
                                                     · simpa [him] using hEq
                                                     · simpa [him] using hEq,
                                                   fun h => absurd h (by decide),
                                                   by framecalc using hslP⟩
                                              · wp_unfold
                                                exact hNext _ 1#64 _ ⟨stPE, hwfPE, hExt0PE, hmPE⟩
                                            · wp_unfold
                                              exact hNext _ checkedEq mD
                                                ⟨stD, hwfD, hExt0D, by framecalc using hctxD⟩
                                          · wp_unfold
                                            exact hNext _ checkedEq mD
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
                                exact hBrk (BitVec.ofInt 64 (-2)) checkedEq prec mB
                                  ⟨stB, Or.inl rfl, hwfB, hExt0B,
                                   fun h => absurd h (by decide), fun h => absurd h (by decide),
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
                            exact hBrk (BitVec.ofInt 64 (-2)) checkedEq prec mA
                              ⟨stA, Or.inl rfl, hwfA, hExt0A,
                               fun h => absurd h (by decide), fun h => absurd h (by decide),
                               fun h => absurd h (by decide), by framecalc using hsl1A⟩
                          · exact absurd rfl hr1Ok
                      · wp_unfold
                        have hslL := cert_acbAt2_to_slots (by framecalc using hmL :
                          (AcbAt stL zw vw0 ⋆ AcbAt stL (zw + 80#64) vw1 ⋆ _) mL)
                        exact hBrk (BitVec.ofInt 64 (-2)) checkedEq prec mL
                          ⟨stL, Or.inl rfl, hwfL, hExtL,
                           fun h => absurd h (by decide), fun h => absurd h (by decide),
                           fun h => absurd h (by decide), by framecalc using hslL⟩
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
                    exact hJ (BitVec.ofInt 64 (-2)) m5 ⟨st4, 0, Or.inl rfl, Nat.zero_le _, hwf4,
                      hExt04, fun h => absurd h (by decide), fun h => absurd h (by decide),
                      fun h => absurd h (by decide), by framecalc using hreg0⟩
                  · exact absurd hzwZ hne
          · -- Fast path 3 body
            fbranch himNz himZ
            · refine cert_cmp_isReal_x hIsReal hwf2 hwfAr (by framecalc using hBack2)
                fun rcRx stRx mRx hrcRx hwfRx hExt2Rx hRxReal hmRx => ?_
              have hExt0Rx := PoolState.Extends.trans hExt02 hExt2Rx
              fbranch hrxNz hrxZ
              · have hrx1 : rcRx = 1#64 := hrcRx.resolve_left hrxNz
                refine cert_cmp_isReal_y hIsReal hwfRx hwfAr (by framecalc using hmRx)
                  fun rcRy stRy mRy hrcRy hwfRy hExtRxRy hRyReal hmRy => ?_
                have hExt0Ry := PoolState.Extends.trans hExt0Rx hExtRxRy
                fbranch hryNz hryZ
                · wp_unfold
                  have hry1 : rcRy = 1#64 := hrcRy.resolve_left hryNz
                  have hzx0 : zx.2 = 0 := hRxReal hrx1
                  have hzy0 : zy.2 = 0 := hRyReal hry1
                  exact hQ 0#64 stRy mRy (Or.inr (Or.inr (Or.inl rfl))) hwfRy hExt0Ry
                    (fun h => absurd h (by decide))
                    (fun _ => by
                      simp only [show isIm ≠ 0#64 from himNz, ↓reduceIte]
                      exact hzx0.trans hzy0.symm)
                    (fun h => absurd h (by decide)) (by framecalc using hmRy)
                · wp_unfold; exact hJ mRy ⟨stRy, hwfRy, hExt0Ry, by framecalc using hmRy⟩
              · wp_unfold; exact hJ mRx ⟨stRx, hwfRx, hExt0Rx, by framecalc using hmRx⟩
            · wp_unfold; exact hJ m2 ⟨st2, hwf2, hExt02, by framecalc using hBack2⟩
    · fbranch himZ himNz
      · subst himZ; wp_unfold; exact hJ (yPtr + 24#64) m ⟨by simp [off], rfl⟩
      · wp_unfold; exact hJ (yPtr + 64#64) m ⟨by simp [off, show isIm ≠ 0#64 from himNz], rfl⟩
  · fbranch himZ himNz
    · subst himZ; wp_unfold; exact hJ (xPtr + 24#64) m ⟨by simp [off], rfl⟩
    · wp_unfold; exact hJ (xPtr + 64#64) m ⟨by simp [off, show isIm ≠ 0#64 from himNz], rfl⟩

theorem qqbar_cmp_re_cert_wp (Γ : Env)
    (hCmpPart : Γ.Has "qqbar_cmp_part_cert" qqbarCmpPartCertSpec) :
    ∀ xs m Q X, qqbarCmpReCertSpec xs m Q X → Func.wp Γ qqbar_cmp_re_cert.body xs m Q X := by
  rintro ⟨ctx, xPtr, yPtr, ⟨⟩⟩ m Q X
    ⟨polyPtr, arbPtr, poolPtr, arenaPtr, scrPtr, scrCap, st, ar, Px, Py, zx, zy, dX, dY, R,
      hwfSt, hwfAr, hm, hQ⟩
  dsimp only [Func.wp, qqbar_cmp_re_cert, qqbar_cmp_re_cert_body]
  refine wp_call_spec hCmpPart ?_; dsimp only [vals, Arg.val]
  refine ⟨polyPtr, arbPtr, poolPtr, arenaPtr, scrPtr, scrCap, st, ar, Px, Py, zx, zy, dX, dY, R,
    hwfSt, hwfAr, hm, fun rc st' m' hrc hwf' hExt' hlt heq hgt hm' => ?_⟩
  dsimp only; wp_unfold
  exact hQ rc st' m' hrc hwf' hExt'
    (by simpa using hlt) (by simpa using heq) (by simpa using hgt) hm'

theorem qqbar_cmp_im_cert_wp (Γ : Env)
    (hCmpPart : Γ.Has "qqbar_cmp_part_cert" qqbarCmpPartCertSpec) :
    ∀ xs m Q X, qqbarCmpImCertSpec xs m Q X → Func.wp Γ qqbar_cmp_im_cert.body xs m Q X := by
  rintro ⟨ctx, xPtr, yPtr, ⟨⟩⟩ m Q X
    ⟨polyPtr, arbPtr, poolPtr, arenaPtr, scrPtr, scrCap, st, ar, Px, Py, zx, zy, dX, dY, R,
      hwfSt, hwfAr, hm, hQ⟩
  dsimp only [Func.wp, qqbar_cmp_im_cert, qqbar_cmp_im_cert_body]
  refine wp_call_spec hCmpPart ?_; dsimp only [vals, Arg.val]
  refine ⟨polyPtr, arbPtr, poolPtr, arenaPtr, scrPtr, scrCap, st, ar, Px, Py, zx, zy, dX, dY, R,
    hwfSt, hwfAr, hm, fun rc st' m' hrc hwf' hExt' hlt heq hgt hm' => ?_⟩
  dsimp only; wp_unfold
  exact hQ rc st' m' hrc hwf' hExt'
    (by simpa [show (1#64 : BitVec 64) ≠ 0#64 by decide] using hlt)
    (by simpa [show (1#64 : BitVec 64) ≠ 0#64 by decide] using heq)
    (by simpa [show (1#64 : BitVec 64) ≠ 0#64 by decide] using hgt) hm'

end

end LeanQbe.T.Examples.Flint.Proofs
