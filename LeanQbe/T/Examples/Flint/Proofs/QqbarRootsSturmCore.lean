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
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# FrameCalc WP Proofs for FLINT `qqbar_roots` Core & Sturm Helpers (`1`–`8`)

`Γ`-parametric FrameCalc WP soundness (`set_option framecalc.check true`, `<= std3`, `0` `sorry`)
for functions `1`–`8` of `Flint/Src/QqbarRoots.lean`:
* Fn 1: `qqbar_cmp_root_order`
* Fn 2: `qqbar_fmpq_poly_to_sqfree_z`
* Fn 3: `qqbar_cauchy_bound_pow2`
* Fn 4: `qqbar_eval_zpoly_sgn`
* Fn 5: `qqbar_sturm_build`
* Fn 6: `qqbar_sturm_var`
* Fn 7: `qqbar_br_mid`
* Fn 8: `qqbar_pull_endpoint`.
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
open LeanQbe.T.Examples.Flint.Spec.QqbarDeps
open LeanQbe.T.Examples.Flint.Spec.QqbarRootsDeps
open scoped LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.C0Grind

public section

/-! ## 0. Shared Private Helpers for `QqbarRootsSturmCore` -/

private theorem qr_cmpPair_unpack_x {st : PoolState} {xPtr yPtr : BitVec 64} {Px Py : FmpzPoly}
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

private theorem qr_cmpPair_repack_x {st st' : PoolState} {xPtr yPtr : BitVec 64}
    {Px Py : FmpzPoly} {zx zy : CComplex} {dX dY : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hExt : st.Extends st') (heq : xPtr = yPtr → Px = Py ∧ zx = zy)
    (hm : (WithDom (QqbarIsoAt st' xPtr Px zx) dX ⋆
      QqbarUnaryDomRest st xPtr yPtr Py zy dY ⋆ R) m) :
    (QqbarCmpPairDom st' xPtr yPtr Px Py zx zy dX dY ⋆ R) m := by
  have hr := sep_mono (P' := QqbarUnaryDomRest st' xPtr yPtr Py zy dY)
    (fun _ h => QqbarUnaryDomRest.mono hExt h)
    (by framecalc using hm : (QqbarUnaryDomRest st xPtr yPtr Py zy dY ⋆ _) m)
  unfold QqbarCmpPairDom; unfold QqbarUnaryDomRest at hr
  by_cases hxy : xPtr = yPtr
  · simp only [hxy, ↓reduceIte] at hr ⊢
    obtain ⟨hP, hz⟩ := heq hxy
    have h0 : (WithDom (QqbarIsoAt st' yPtr Px zx) dX ⋆ R) m := by framecalc using hr
    obtain ⟨m1, m2, hu, hd, hX, hR⟩ := sep_iff.mp h0
    exact sep_iff.mpr ⟨m1, m2, hu, hd, ⟨hP, hz, hX⟩, hR⟩
  · simp only [hxy, ↓reduceIte] at hr ⊢; framecalc using hr

private theorem qr_cmpPair_unpack_y {st : PoolState} {xPtr yPtr : BitVec 64} {Px Py : FmpzPoly}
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

private theorem qr_cmpPair_repack_y {st st' : PoolState} {xPtr yPtr : BitVec 64}
    {Px Py : FmpzPoly} {zx zy : CComplex} {dX dY : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hExt : st.Extends st') (heq : xPtr = yPtr → Px = Py ∧ zx = zy)
    (hm : (WithDom (QqbarIsoAt st' yPtr Py zy) (if xPtr = yPtr then dX else dY) ⋆
      QqbarUnaryDomRest st yPtr xPtr Px zx dX ⋆ R) m) :
    (QqbarCmpPairDom st' xPtr yPtr Px Py zx zy dX dY ⋆ R) m := by
  have hr := sep_mono (P' := QqbarUnaryDomRest st' yPtr xPtr Px zx dX)
    (fun _ h => QqbarUnaryDomRest.mono hExt h)
    (by framecalc using hm : (QqbarUnaryDomRest st yPtr xPtr Px zx dX ⋆ _) m)
  unfold QqbarCmpPairDom; unfold QqbarUnaryDomRest at hr
  by_cases hxy : xPtr = yPtr
  · subst hxy; simp only [↓reduceIte] at hr ⊢
    obtain ⟨hP, hz⟩ := heq rfl
    have h0 : (WithDom (QqbarIsoAt st' xPtr Py zy) dX ⋆ R) m := by framecalc using hr
    obtain ⟨m1, m2, hu, hd, hX, hR⟩ := sep_iff.mp h0
    rw [← hP, ← hz] at hX
    exact sep_iff.mpr ⟨m1, m2, hu, hd, ⟨hP, hz, hX⟩, hR⟩
  · have hyx : yPtr ≠ xPtr := Ne.symm hxy
    simp only [hxy, hyx, ↓reduceIte] at hr ⊢; framecalc using hr

private theorem qr_denotes_one_eq_zero {st : PoolState} {z : Int}
    (h : BigInt.Denotes st 1#64 z) : z = 0 := by
  rcases h with ⟨hinl, henc⟩ | ⟨_, _, hbit, _⟩
  · unfold encodeInline at henc
    have h1 : BitVec.ofInt 64 (2 * z + 1) = 1#64 := henc.symm
    unfold isInlineInt at hinl
    have htoInt : (BitVec.ofInt 64 (2 * z + 1)).toInt = 2 * z + 1 := by
      rw [BitVec.toInt_ofInt]; exact Int.bmod_eq_of_le (by omega) (by omega)
    rw [h1] at htoInt
    have h1Int : (1#64 : BitVec 64).toInt = 1 := by decide
    omega
  · exact absurd hbit (by decide)

private theorem qr_natBitLen_le_of_lt_two_pow : ∀ (k n : Nat), n < 2 ^ k → natBitLen n ≤ k
  | 0, n, h => by
    have : n = 0 := by simp at h; omega
    subst this; unfold natBitLen; simp
  | k + 1, n, h => by
    unfold natBitLen
    by_cases h0 : n = 0
    · simp [h0]
    · simp only [h0, ↓reduceIte]
      have hdiv : n / 2 < 2 ^ k := by rw [Nat.pow_succ] at h; omega
      have ih := qr_natBitLen_le_of_lt_two_pow k (n / 2) hdiv; omega

private theorem qr_limbsVal_lt_two_pow : ∀ (l : List (BitVec 64)), limbsVal l < 2 ^ (64 * l.length)
  | [] => by simp [limbsVal]
  | w :: ws => by
    simp only [limbsVal, List.length_cons]
    have hw : w.toNat < 2 ^ 64 := BitVec.isLt w
    have ih := qr_limbsVal_lt_two_pow ws
    have hmul : 2 ^ (64 * (ws.length + 1)) = 2 ^ 64 * 2 ^ (64 * ws.length) := by
      rw [← Nat.pow_add]; congr 1; omega
    rw [hmul]
    have h1 : limbsVal ws + 1 ≤ 2 ^ (64 * ws.length) := ih
    have h2 : 2 ^ 64 * (limbsVal ws + 1) ≤ 2 ^ 64 * 2 ^ (64 * ws.length) :=
      Nat.mul_le_mul_left _ h1
    rw [Nat.mul_add, Nat.mul_one] at h2; omega

private theorem qr_denotes_bitlen_lt {st : PoolState} {h : BitVec 64} {z : Int}
    (hden : BigInt.Denotes st h z) : natBitLen z.natAbs < 2 ^ 64 := by
  have hbm : biMaxLimbs < 2 ^ 50 := by unfold biMaxLimbs; decide
  rcases hden with ⟨hinl, _⟩ | ⟨_, _, _, _, _, hlt, _, _, hval, _⟩
  · have hlt2 : z.natAbs < 2 ^ 64 := by unfold isInlineInt at hinl; omega
    have hle := qr_natBitLen_le_of_lt_two_pow 64 z.natAbs hlt2; omega
  · have hlenLe : ((st.limbs.drop ((h >>> 1).toNat - 1 + 1)).take (biLimbs z)).length ≤ biLimbs z :=
      List.length_take_le _ _
    have hlt1 := qr_limbsVal_lt_two_pow ((st.limbs.drop ((h >>> 1).toNat - 1 + 1)).take (biLimbs z))
    rw [hval] at hlt1
    have hlt2 : z.natAbs < 2 ^ (64 * biMaxLimbs) :=
      Nat.lt_of_lt_of_le hlt1 (Nat.pow_le_pow_right (by decide) (by omega))
    have hle := qr_natBitLen_le_of_lt_two_pow (64 * biMaxLimbs) z.natAbs hlt2; omega

private theorem qr_region_to_array64_sep (n : Nat) (p : BitVec 64) {R : Mem 64 → Prop}
    {m : Mem 64} (hfit : 8 * n ≤ 2 ^ 64) (hm : (region p (8 * n) ⋆ R) m) :
    ∃ ws : List (BitVec 64), ws.length = n ∧ (array64 p ws ⋆ R) m := by
  obtain ⟨m1, m2, hu, hd, h1, h2⟩ := sep_iff.mp hm
  obtain ⟨ws, hlen, hws⟩ := q_region_to_array64 n p hfit h1
  exact ⟨ws, hlen, sep_iff.mpr ⟨m1, m2, hu, hd, hws, h2⟩⟩

/-! ## Fn 4: `qqbar_eval_zpoly_sgn` -/

theorem qqbar_eval_zpoly_sgn_wp (Γ : Env)
    (hEval : Γ.Has "fmpz_poly_evaluate_fmpq" fmpzPolyEvaluateFmpqCapSpec)
    (hIsNeg : Γ.Has "bi_is_neg" biIsNegSpec) :
    ∀ xs m Q X, qqbarEvalZpolySgnSpec xs m Q X →
      Func.wp Γ qqbar_eval_zpoly_sgn.body xs m Q X := by
  rintro ⟨poolPtr, tmpPtr, pPtr, xPtr, ⟨⟩⟩ m Q X
    ⟨st, P, allocP, dP, x, R, hwf, hm, hQ⟩
  dsimp only [Func.wp, qqbar_eval_zpoly_sgn, qqbar_eval_zpoly_sgn_body]
  refine wp_call_spec hEval ?_; dsimp only [vals, Arg.val]
  refine ⟨st, P, allocP, dP, x, R, hwf, hm, fun rc st1 m1 hrc hwf1 hExt1 => ⟨?_, ?_⟩⟩
  · rintro rfl hm1; dsimp only
    fbranch hfail hok
    · exact absurd hfail (by decide)
    · obtain ⟨hn, hd, hdn, hdd, hflat⟩ := bigRatAtRat_unpack
        (by framecalc using hm1 : (BigRat.AtRat st1 tmpPtr (evalZPoly P x) ⋆ _) m1)
      have hldNum : loadVal m1 i64 tmpPtr = some hn := loadVal_cell64 (by framecalc using hflat)
      have hSlot1 : (BiPool.At poolPtr st1 ⋆ BigRat.Slot tmpPtr ⋆
          WithDom (FmpzPolyAtCap st1 pPtr P allocP) dP ⋆ BigRat.AtRat st1 xPtr x ⋆ R) m1 := by
        have hs := sep_mono (P' := BigRat.Slot tmpPtr) (fun _ h => q_bigRatAtRat_to_slot h)
          (by framecalc using hm1 : (BigRat.AtRat st1 tmpPtr (evalZPoly P x) ⋆ _) m1)
        framecalc using hs
      wp_unfold; refine ⟨hn, hldNum, ?_⟩
      fbranch hzero hnz
      · have hnum0 : (evalZPoly P x).num = 0 := qr_denotes_one_eq_zero (hzero ▸ hdn)
        have hev0 : evalZPoly P x = 0 := by
          have hself :
              ((evalZPoly P x).num : Rat) / ((evalZPoly P x).den : Rat) = evalZPoly P x := by
            rw [← Rat.mkRat_eq_div, Rat.mkRat_self]
          rw [← hself, hnum0]; rw [Rat.div_def]; simp
        have hsgn0 : zPolySgnRat P x = 0 := (zPolySgnRat_zero_iff P x).mpr hev0
        exact hQ 0#64 st1 m1 hwf1 hExt1 (Or.inr (by rw [hsgn0]; decide)) hSlot1
      · fjoin_vars (inv := fun (rv : BitVec 32) mJ =>
            mJ = m1 ∧ ((rv = BitVec.ofInt 32 (-1) ∧ zPolySgnRat P x = -1) ∨
              (rv = 1#32 ∧ zPolySgnRat P x = 1)))
        · rintro ⟨rfl, ⟨rfl, hsgnN⟩ | ⟨rfl, hsgnP⟩⟩
          · wp_unfold
            exact hQ (BitVec.signExtend 64 (BitVec.ofInt 32 (-1))) st1 _ hwf1 hExt1
              (Or.inr (by rw [hsgnN]; decide)) hSlot1
          · wp_unfold
            exact hQ (BitVec.signExtend 64 1#32) st1 _ hwf1 hExt1
              (Or.inr (by rw [hsgnP]; decide)) hSlot1
        · wp_unfold; refine ⟨hn, hldNum, ?_⟩
          refine wp_call_spec hIsNeg ?_; dsimp only [vals, Arg.val]
          refine ⟨st1, (evalZPoly P x).num, BigRat.Slot tmpPtr ⋆
            WithDom (FmpzPolyAtCap st1 pPtr P allocP) dP ⋆ BigRat.AtRat st1 xPtr x ⋆ R,
            hwf1, hdn, by framecalc using hSlot1, ?_⟩
          dsimp only
          have hnumNe : (evalZPoly P x).num ≠ 0 := by
            intro h0; rw [h0] at hdn
            rcases hdn with ⟨_, hEq⟩ | ⟨hni, _⟩
            · exact hnz (hEq.trans (by unfold encodeInline; decide))
            · exact hni (by unfold isInlineInt; omega)
          have hself :
              ((evalZPoly P x).num : Rat) / ((evalZPoly P x).den : Rat) = evalZPoly P x := by
            rw [← Rat.mkRat_eq_div, Rat.mkRat_self]
          have hdenPos : (0 : Rat) < ((evalZPoly P x).den : Rat) :=
            Rat.natCast_pos.mpr (evalZPoly P x).den_pos
          fbranch hneg hpos
          · wp_unfold
            have hlt0 : (evalZPoly P x).num < 0 := by
              by_cases h : (evalZPoly P x).num < 0
              · exact h
              · simp only [h, ↓reduceIte] at hneg; exact absurd rfl hneg
            have hevNeg : evalZPoly P x < 0 := by
              rw [← hself, Rat.div_def]
              have h1 : (0 : Rat) < -((evalZPoly P x).num : Rat) := by
                have := Rat.intCast_lt_intCast.mpr hlt0; grind
              have h2 := Rat.mul_pos h1 (Rat.inv_pos.mpr hdenPos); grind
            have hsgnN : zPolySgnRat P x = -1 := (zPolySgnRat_neg_iff P x).mpr hevNeg
            exact hJ (-1#32) m1 ⟨rfl, Or.inl ⟨by decide, hsgnN⟩⟩
          · wp_unfold
            have hgt0 : 0 < (evalZPoly P x).num := by
              by_cases h : (evalZPoly P x).num < 0
              · simp only [h, ↓reduceIte] at hpos; exact absurd hpos (by decide)
              · omega
            have hevPos : 0 < evalZPoly P x := by
              rw [← hself, Rat.div_def]
              exact Rat.mul_pos (Rat.intCast_pos.mpr hgt0) (Rat.inv_pos.mpr hdenPos)
            have hsgnP : zPolySgnRat P x = 1 := (zPolySgnRat_pos_iff P x).mpr hevPos
            exact hJ 1#32 m1 ⟨rfl, Or.inr ⟨rfl, hsgnP⟩⟩
  · rintro rfl hm1; dsimp only
    fbranch hfail hok
    · wp_unfold
      exact hQ (BitVec.ofInt 64 (-2)) st1 m1 hwf1 hExt1 (Or.inl rfl) hm1
    · exact absurd rfl hok

/-! ## Fn 7: `qqbar_br_mid` -/

theorem qqbar_br_mid_wp (Γ : Env)
    (hBrAdd : Γ.Has "br_add" brAddOomAliasSpec)
    (hFromI64 : Γ.Has "bi_from_i64" biFromI64InlineOomSpec)
    (hBiMul : Γ.Has "bi_mul" biMulOomSpec)
    (hBrNorm : Γ.Has "br_normalize" brNormalizeOomSpec) :
    ∀ xs m Q X, qqbarBrMidSpec xs m Q X → Func.wp Γ qqbar_br_mid.body xs m Q X := by
  rintro ⟨poolPtr, outPtr, aPtr, bPtr, ⟨⟩⟩ m Q X ⟨st, qa, qb, R, hwf, hm, hQ⟩
  dsimp only [Func.wp, qqbar_br_mid, qqbar_br_mid_body]
  refine wp_call_spec hBrAdd ?_; dsimp only [vals, Arg.val]
  refine ⟨st, qa, qb, R, hwf, hm, fun rc1 st1 m1 hrc1 hwf1 hExt1 => ⟨?_, ?_⟩⟩
  · rintro rfl hm1; dsimp only
    fbranch hfail1 hok1
    · exact absurd hfail1 (by decide)
    · unfold RootsBigRatBinPost at hm1
      obtain ⟨hn, hd, hdn, hdd, hflat⟩ := bigRatAtRat_unpack
        (by framecalc using hm1 : (BigRat.AtRat st1 outPtr (qa + qb) ⋆ _) m1)
      have hldDen : loadVal m1 i64 (outPtr + 8#64) = some hd :=
        loadVal_cell64 (by framecalc using hflat)
      wp_unfold; refine ⟨hd, hldDen, ?_⟩
      refine wp_call_spec hFromI64 ?_; dsimp only [vals, Arg.val]
      refine ⟨st1, cell64 outPtr hn ⋆ cell64 (outPtr + 8#64) hd ⋆
        RootsBigRatBinRest st1 outPtr aPtr bPtr qa qb ⋆ R, hwf1,
        by framecalc using hflat, fun h2 st2 m2 hwf2 hExt12 hInl _ hm2 => ?_⟩
      dsimp only
      have hExt02 := PoolState.Extends.trans hExt1 hExt12
      have h2Den : BigInt.Denotes st2 h2 (2 : Int) :=
        (hInl (by unfold isInlineInt; decide)).2
      have hdd2 : BigInt.Denotes st2 hd ((qa + qb).den : Int) := BigInt.Denotes.mono hExt12 hdd
      have hdn2 : BigInt.Denotes st2 hn (qa + qb).num := BigInt.Denotes.mono hExt12 hdn
      refine wp_call_spec hBiMul ?_; dsimp only [vals, Arg.val]
      refine ⟨st2, ((qa + qb).den : Int), 2, cell64 outPtr hn ⋆ cell64 (outPtr + 8#64) hd ⋆
        RootsBigRatBinRest st1 outPtr aPtr bPtr qa qb ⋆ R, hwf2, hdd2, h2Den, hm2,
        fun d2 st3 m3 hwf3 hExt23 hd2 hm3 => ?_⟩
      dsimp only
      have hExt03 := PoolState.Extends.trans hExt02 hExt23
      have hExt13 := PoolState.Extends.trans hExt12 hExt23
      have hRest3 := sep_mono (P' := RootsBigRatBinRest st3 outPtr aPtr bPtr qa qb)
        (fun _ h => RootsBigRatBinRest.mono hExt13 h)
        (by framecalc using hm3 : (RootsBigRatBinRest st1 outPtr aPtr bPtr qa qb ⋆ _) m3)
      have hSlot3 : (BiPool.At poolPtr st3 ⋆ BigRat.Slot outPtr ⋆
          RootsBigRatBinRest st3 outPtr aPtr bPtr qa qb ⋆ R) m3 := by
        have h0 : ((cell64 outPtr hn ⋆ cell64 (outPtr + 8#64) hd) ⋆
            (BiPool.At poolPtr st3 ⋆ RootsBigRatBinRest st3 outPtr aPtr bPtr qa qb ⋆ R)) m3 := by
          framecalc using hRest3
        obtain ⟨ma, mb, hu, hdj, ha, hb⟩ := sep_iff.mp h0
        have hs : (BigRat.Slot outPtr ⋆
            (BiPool.At poolPtr st3 ⋆ RootsBigRatBinRest st3 outPtr aPtr bPtr qa qb ⋆ R)) m3 :=
          sep_iff.mpr ⟨ma, mb, hu, hdj, ⟨hn, hd, ha⟩, hb⟩
        framecalc using hs
      fjoin_vars (inv := fun rc mJ =>
          ∃ stJ : PoolState, (rc = 0#64 ∨ rc = 1#64) ∧ stJ.Wf ∧ st.Extends stJ ∧
            ((rc = 1#64 → (BiPool.At poolPtr stJ ⋆
              RootsBigRatBinPost stJ outPtr aPtr bPtr qa qb ((qa + qb) / 2) ⋆ R) mJ) ∧
             (rc = 0#64 → (BiPool.At poolPtr stJ ⋆
              RootsBigRatBinFail stJ outPtr aPtr bPtr qa qb ⋆ R) mJ)))
      · rintro ⟨stJ, hrcJ, hwfJ, hExtJ, hOkJ, hFlJ⟩
        wp_unfold
        rcases hrcJ with rfl | rfl
        · exact (hQ 0#64 stJ _ (Or.inl rfl) hwfJ hExtJ).2 rfl (hFlJ rfl)
        · exact (hQ 1#64 stJ _ (Or.inr rfl) hwfJ hExtJ).1 rfl (hOkJ rfl)
      · fbranch hoom hok2
        · wp_unfold
          exact hJ 0#64 m3 ⟨st3, Or.inl rfl, hwf3, hExt03,
            fun h => absurd h (by decide),
            fun _ => by unfold RootsBigRatBinFail; framecalc using hSlot3⟩
        · rcases hd2 with h0 | hd2Den
          · exact absurd h0 hok2
          · have hldNum : loadVal m3 i64 outPtr = some hn :=
              loadVal_cell64 (by framecalc using hRest3)
            wp_unfold; refine ⟨hn, hldNum, ?_⟩
            refine wp_call_spec hBrNorm ?_; dsimp only [vals, Arg.val]
            refine ⟨st3, (qa + qb).num, ((qa + qb).den : Int) * 2,
              RootsBigRatBinRest st3 outPtr aPtr bPtr qa qb ⋆ R, hwf3,
              BigInt.Denotes.mono hExt23 hdn2, hd2Den, by framecalc using hSlot3,
              fun rc4 st4 m4 hrc4 hwf4 hExt34 => ⟨?_, ?_⟩⟩
            · rintro rfl hzd hm4; dsimp only
              have hExt04 := PoolState.Extends.trans hExt03 hExt34
              have hRest4 := sep_mono (P' := RootsBigRatBinRest st4 outPtr aPtr bPtr qa qb)
                (fun _ h => RootsBigRatBinRest.mono hExt34 h)
                (by framecalc using hm4 : (RootsBigRatBinRest st3 outPtr aPtr bPtr qa qb ⋆ _) m4)
              have hRatEq : BigRat.mkNorm (qa + qb).num (((qa + qb).den : Int) * 2) hzd =
                  BigRat.ofRat ((qa + qb) / 2) := by
                have h1 : (BigRat.mkNorm (qa + qb).num (((qa + qb).den : Int) * 2) hzd).toRat =
                    (qa + qb) / 2 := by
                  rw [BigRat.toRat_mkNorm, Rat.divInt_eq_div]
                  have hself : ((qa + qb).num : Rat) / ((qa + qb).den : Rat) = qa + qb := by
                    rw [← Rat.mkRat_eq_div, Rat.mkRat_self]
                  rw [Rat.intCast_mul, rat_intCast_natCast, Rat.div_def, Rat.div_def,
                    Rat.inv_mul_rev]
                  rw [Rat.div_def] at hself; grind
                rw [← h1, BigRat.ofRat_toRat]
              rw [hRatEq] at hRest4
              exact hJ 1#64 m4 ⟨st4, Or.inr rfl, hwf4, hExt04,
                fun _ => by unfold RootsBigRatBinPost BigRat.AtRat; framecalc using hRest4,
                fun h => absurd h (by decide)⟩
            · rintro rfl hm4; dsimp only
              have hExt04 := PoolState.Extends.trans hExt03 hExt34
              have hRest4 := sep_mono (P' := RootsBigRatBinRest st4 outPtr aPtr bPtr qa qb)
                (fun _ h => RootsBigRatBinRest.mono hExt34 h)
                (by framecalc using hm4 : (RootsBigRatBinRest st3 outPtr aPtr bPtr qa qb ⋆ _) m4)
              exact hJ 0#64 m4 ⟨st4, Or.inl rfl, hwf4, hExt04,
                fun h => absurd h (by decide),
                fun _ => by unfold RootsBigRatBinFail; framecalc using hRest4⟩
  · rintro rfl hm1; dsimp only
    fbranch hfail1 hok1
    · wp_unfold; exact (hQ 0#64 st1 m1 (Or.inl rfl) hwf1 hExt1).2 rfl hm1
    · exact absurd rfl hok1

/-! ## Fn 3: `qqbar_cauchy_bound_pow2` -/

theorem qqbar_cauchy_bound_pow2_wp (Γ : Env)
    (hIsNeg : Γ.Has "bi_is_neg" biIsNegSpec)
    (hBiNeg : Γ.Has "bi_neg" biNegOomSpec)
    (hBiCmp : Γ.Has "bi_cmp" biCmpSpec)
    (hDivMod : Γ.Has "bi_divmod" biDivModOomSpec)
    (hFromI64 : Γ.Has "bi_from_i64" biFromI64InlineOomSpec)
    (hBiAdd : Γ.Has "bi_add" biAddOomSpec)
    (hBitlen : Γ.Has "arf_bi_bitlen" arfBiBitlenSpec)
    (hShl : Γ.Has "arf_bi_shl" arfBiShlOomSpec) :
    ∀ xs m Q X, qqbarCauchyBoundPow2Spec xs m Q X →
      Func.wp Γ qqbar_cauchy_bound_pow2.body xs m Q X := by
  rintro ⟨poolPtr, pPtr, ⟨⟩⟩ m Q X ⟨st, P, allocP, dP, R, hwf, hPne, hm, hQ⟩
  dsimp only [Func.wp, qqbar_cauchy_bound_pow2, qqbar_cauchy_bound_pow2_body]
  have hPpos : 0 < P.length := List.length_pos_iff.mpr hPne
  obtain ⟨mP, mRest, _, _, ⟨hPcap, hdP⟩, _⟩ := sep_iff.mp
    (by framecalc using hm : (WithDom (FmpzPolyAtCap st pPtr P allocP) dP ⋆ _) m)
  obtain ⟨cPtr, hs, tail, hPnorm, hhsLen, hal, halt, hden, hflat⟩ := fmpzPolyAtCap_unpack
    (withDom_elim (by framecalc using hm : (WithDom (FmpzPolyAtCap st pPtr P allocP) dP ⋆ _) m))
  have hldLen : loadVal m i64 (pPtr + 8#64) = some (BitVec.ofNat 64 P.length) :=
    loadVal_cell64 (by framecalc using hflat)
  have hldC : loadVal m i64 pPtr = some cPtr := loadVal_cell64 (by framecalc using hflat)
  have hdegBv : BitVec.ofNat 64 P.length - 1 = BitVec.ofNat 64 (P.length - 1) := by
    apply BitVec.eq_of_toNat_eq
    have h1le : (1 : BitVec 64) ≤ BitVec.ofNat 64 P.length := by
      rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      show 1 ≤ P.length; omega
    rw [BitVec.toNat_sub_of_le h1le, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    rfl
  have hdeg8 : BitVec.ofNat 64 (P.length - 1) * 8 = BitVec.ofNat 64 (8 * (P.length - 1)) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      show (8 : BitVec 64).toNat = 8 from rfl,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]; omega
  have hdegLt : P.length - 1 < (hs ++ tail).length := by simp [hhsLen]; omega
  have hlcH : (hs ++ tail)[P.length - 1]'hdegLt = hs[P.length - 1]'(by omega) :=
    List.getElem_append_left (by omega)
  have hldLc : loadVal m i64 (cPtr + (BitVec.ofNat 64 P.length - 1) * 8) =
      some (hs[P.length - 1]'(by omega)) := by
    rw [hdegBv, hdeg8, ← hlcH]
    exact loadVal_array64 hdegLt (by framecalc using hflat)
  have hlcDen : BigInt.Denotes st (hs[P.length - 1]'(by omega)) (zPolyLead P) := by
    have h1 := BigIntListDenotes.getElem hden (P.length - 1) (by omega) (by omega)
    have h2 := zPolyLead_eq_getD hPnorm hPne
    rw [list_getD_lt (by omega)] at h2; rwa [← h2] at h1
  wp_unfold; refine ⟨BitVec.ofNat 64 P.length, hldLen, cPtr, hldC,
    hs[P.length - 1]'(by omega), hldLc, ?_⟩
  fwhile_vars (μ := fun _ i => (P.length - 1) - i.toNat)
    (inv := fun mx i mL =>
      ∃ (stL : PoolState) (zmx : Int),
        i.toNat ≤ P.length - 1 ∧ stL.Wf ∧ st.Extends stL ∧
        0 ≤ zmx ∧ BigInt.Denotes stL mx zmx ∧
        (∀ k, k < i.toNat → (P.getD k 0).natAbs ≤ zmx.natAbs) ∧
        (BiPool.At poolPtr stL ⋆ WithDom (FmpzPolyAtCap stL pPtr P allocP) dP ⋆ R) mL)
  · rintro ⟨stL, zmx, hiLe, hwfL, hExtL, hzmx0, hmxDen, hmxBound, hmL⟩
    fbranch hilt hige
    · have hiNat : i.toNat < P.length - 1 := by
        rw [hdegBv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hilt; exact hilt
      obtain ⟨cPtrL, hsL, tailL, _, hhsLenL, halL, _, hdenL, hflatL⟩ := fmpzPolyAtCap_unpack
        (withDom_elim
          (by framecalc using hmL : (WithDom (FmpzPolyAtCap stL pPtr P allocP) dP ⋆ _) mL))
      have hldCL : loadVal mL i64 pPtr = some cPtrL := loadVal_cell64 (by framecalc using hflatL)
      have hi8 : i * 8 = BitVec.ofNat 64 (8 * i.toNat) := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_mul, BitVec.toNat_ofNat, show (8 : BitVec 64).toNat = 8 from rfl,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
      have hiLtArr : i.toNat < (hsL ++ tailL).length := by simp [hhsLenL]; omega
      have hciEq : (hsL ++ tailL)[i.toNat]'hiLtArr = hsL[i.toNat]'(by omega) :=
        List.getElem_append_left (by omega)
      have hldCi : loadVal mL i64 (cPtrL + i * 8) = some (hsL[i.toNat]'(by omega)) := by
        rw [hi8, ← hciEq]; exact loadVal_array64 hiLtArr (by framecalc using hflatL)
      have hciDen : BigInt.Denotes stL (hsL[i.toNat]'(by omega)) (P.getD i.toNat 0) := by
        rw [list_getD_lt (by omega)]
        exact BigIntListDenotes.getElem hdenL i.toNat (by omega) (by omega)
      wp_unfold; refine ⟨cPtrL, hldCL, hsL[i.toNat]'(by omega), hldCi, ?_⟩
      fjoin_vars (inv := fun mx' mJ =>
        ∃ (stJ : PoolState) (zmx' : Int),
          stJ.Wf ∧ st.Extends stJ ∧ 0 ≤ zmx' ∧ BigInt.Denotes stJ mx' zmx' ∧
          (∀ k, k < i.toNat + 1 → (P.getD k 0).natAbs ≤ zmx'.natAbs) ∧
          (BiPool.At poolPtr stJ ⋆ WithDom (FmpzPolyAtCap stJ pPtr P allocP) dP ⋆ R) mJ)
      · rintro ⟨stJ, zmx', hwfJ, hExtJ, hzmx'0, hmx'Den, hmx'B, hmJ⟩
        wp_unfold
        exact hBack mx' (i + 1#64) _ (by rw [q_bv64_add1_toNat (by omega)]; omega)
          ⟨stJ, zmx', by rw [q_bv64_add1_toNat (by omega)]; omega, hwfJ, hExtJ, hzmx'0,
            hmx'Den, by rw [q_bv64_add1_toNat (by omega)]; exact hmx'B, hmJ⟩
      · fbranch hcnz hcz
        · have hJouter := hJ
          fjoin_vars (inv := fun ac mA =>
            ∃ stA : PoolState, stA.Wf ∧ st.Extends stA ∧
              BigInt.Denotes stA mx zmx ∧
              (ac = 0#64 ∨ BigInt.Denotes stA ac ((P.getD i.toNat 0).natAbs : Int)) ∧
              (BiPool.At poolPtr stA ⋆ WithDom (FmpzPolyAtCap stA pPtr P allocP) dP ⋆ R) mA)
          · rintro ⟨stA, hwfA, hExtA, hmxA, hacA, hmA⟩
            fbranch hacOom hacOk
            · wp_unfold; exact hQ 0#64 stA mA hwfA hExtA (Or.inl rfl) hmA
            · rcases hacA with h0 | hacDen
              · exact absurd h0 hacOk
              · fjoin_vars (inv := fun mx' mJ =>
                  ∃ (stJ : PoolState) (zmx' : Int),
                    stJ.Wf ∧ st.Extends stJ ∧ 0 ≤ zmx' ∧ BigInt.Denotes stJ mx' zmx' ∧
                    (∀ k, k < i.toNat + 1 → (P.getD k 0).natAbs ≤ zmx'.natAbs) ∧
                    (BiPool.At poolPtr stJ ⋆ WithDom (FmpzPolyAtCap stJ pPtr P allocP) dP ⋆ R) mJ)
                · intro hM; wp_unfold; exact hJouter _ _ hM
                · refine wp_call_spec hBiCmp ?_; dsimp only [vals, Arg.val]
                  refine ⟨stA, ((P.getD i.toNat 0).natAbs : Int), zmx,
                    WithDom (FmpzPolyAtCap stA pPtr P allocP) dP ⋆ R,
                    hwfA, hacDen, hmxA, by framecalc using hmA, ?_⟩
                  dsimp only
                  fbranch hgt hle
                  · wp_unfold
                    have hltZ : zmx < ((P.getD i.toNat 0).natAbs : Int) := by
                      unfold cmpInt64 at hgt
                      by_cases h1 : ((P.getD i.toNat 0).natAbs : Int) < zmx
                      · simp only [h1, ↓reduceIte] at hgt
                        have hneg : (-1#64 : BitVec 64).toInt = -1 := by decide
                        omega
                      · by_cases h2 : zmx < ((P.getD i.toNat 0).natAbs : Int)
                        · exact h2
                        · simp only [h1, h2, ↓reduceIte] at hgt
                          have h0 : (0#64 : BitVec 64).toInt = 0 := by decide
                          omega
                    exact hJ ac mA ⟨stA, ((P.getD i.toNat 0).natAbs : Int), hwfA, hExtA, by omega,
                      hacDen, fun k hk => by
                        by_cases hki : k = i.toNat
                        · subst hki; simp
                        · have := hmxBound k (by omega); omega, hmA⟩
                  · wp_unfold
                    have hleZ : ((P.getD i.toNat 0).natAbs : Int) ≤ zmx := by
                      unfold cmpInt64 at hle
                      by_cases h1 : ((P.getD i.toNat 0).natAbs : Int) < zmx
                      · omega
                      · by_cases h2 : zmx < ((P.getD i.toNat 0).natAbs : Int)
                        · simp only [h1, h2, ↓reduceIte] at hle
                          have hpos : (1#64 : BitVec 64).toInt = 1 := by decide
                          omega
                        · omega
                    exact hJ mx mA ⟨stA, zmx, hwfA, hExtA, hzmx0, hmxA, fun k hk => by
                      by_cases hki : k = i.toNat
                      · subst hki; omega
                      · exact hmxBound k (by omega), hmA⟩
          · refine wp_call_spec hIsNeg ?_; dsimp only [vals, Arg.val]
            refine ⟨stL, P.getD i.toNat 0, WithDom (FmpzPolyAtCap stL pPtr P allocP) dP ⋆ R,
              hwfL, hciDen, by framecalc using hmL, ?_⟩
            dsimp only
            fbranch hneg hnonneg
            · have hlt0 : P.getD i.toNat 0 < 0 := by
                by_cases h : P.getD i.toNat 0 < 0
                · exact h
                · simp only [h, ↓reduceIte] at hneg; exact absurd rfl hneg
              refine wp_call_spec hBiNeg ?_; dsimp only [vals, Arg.val]
              refine ⟨stL, P.getD i.toNat 0, WithDom (FmpzPolyAtCap stL pPtr P allocP) dP ⋆ R,
                hwfL, hciDen, by framecalc using hmL, fun ac stA mA hwfA hExtLA hac hmA => ?_⟩
              dsimp only
              have hExt0A := PoolState.Extends.trans hExtL hExtLA
              have hPmono := sep_mono (P' := WithDom (FmpzPolyAtCap stA pPtr P allocP) dP)
                (fun _ h => q_fmpzPolyAtCap_withDom_mono hExtLA h)
                (by framecalc using hmA : (WithDom (FmpzPolyAtCap stL pPtr P allocP) dP ⋆ _) mA)
              have hAbsEq : -(P.getD i.toNat 0) = ((P.getD i.toNat 0).natAbs : Int) := by omega
              rw [hAbsEq] at hac
              exact hJ ac mA ⟨stA, hwfA, hExt0A, BigInt.Denotes.mono hExtLA hmxDen, hac,
                by framecalc using hPmono⟩
            · have hge0 : 0 ≤ P.getD i.toNat 0 := by
                by_cases h : P.getD i.toNat 0 < 0
                · simp only [h, ↓reduceIte] at hnonneg; exact absurd hnonneg (by decide)
                · omega
              wp_unfold
              have hAbsEq : P.getD i.toNat 0 = ((P.getD i.toNat 0).natAbs : Int) := by omega
              exact hJ (hsL[i.toNat]'(by omega)) mL ⟨stL, hwfL, hExtL, hmxDen,
                Or.inr (hAbsEq ▸ hciDen), hmL⟩
        · wp_unfold
          have hPi0 : P.getD i.toNat 0 = 0 := qr_denotes_one_eq_zero (hcz ▸ hciDen)
          exact hJ mx mL ⟨stL, zmx, hwfL, hExtL, hzmx0, hmxDen, fun k hk => by
            by_cases hki : k = i.toNat
            · subst hki; rw [hPi0]; simp
            · exact hmxBound k (by omega), hmL⟩
    · have hiEq : i.toNat = P.length - 1 := by
        rw [hdegBv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hige; omega
      rw [hiEq] at hmxBound
      refine wp_call_spec hDivMod ?_; dsimp only [vals, Arg.val]
      refine ⟨stL, zmx, zPolyLead P, 0#64, WithDom (FmpzPolyAtCap stL pPtr P allocP) dP ⋆ R,
        hwfL, hmxDen, BigInt.Denotes.mono hExtL hlcDen,
        by rw [show optCell64 (0 : BitVec 64) 0#64 = emp from by unfold optCell64; simp]
           framecalc using hmL,
        fun qh wrem st1 m1 hwf1 hExtL1 hqRes hm1 => ?_⟩
      dsimp only
      have hExt01 := PoolState.Extends.trans hExtL hExtL1
      rw [show optCell64 (0 : BitVec 64) wrem = emp from by unfold optCell64; simp] at hm1
      have hm1' := sep_mono (P' := WithDom (FmpzPolyAtCap st1 pPtr P allocP) dP)
        (fun _ h => q_fmpzPolyAtCap_withDom_mono hExtL1 h)
        (by framecalc using hm1 : (WithDom (FmpzPolyAtCap stL pPtr P allocP) dP ⋆ _) m1)
      fjoin_vars (inv := fun bnd mB =>
        ∃ stB : PoolState, stB.Wf ∧ st.Extends stB ∧
          (bnd = 0#64 ∨ BigInt.Denotes stB bnd (zmx.ediv (zPolyLead P) + 2)) ∧
          (BiPool.At poolPtr stB ⋆ WithDom (FmpzPolyAtCap stB pPtr P allocP) dP ⋆ R) mB)
      · rintro ⟨stB, hwfB, hExt0B, hbnd, hmB⟩
        fjoin_vars (inv := fun res mR =>
          ∃ stR : PoolState, stR.Wf ∧ st.Extends stR ∧
            (res = biOom ∨ ∃ b : Int, 0 < b ∧ BigInt.Denotes stR res b ∧
              (2 ≤ P.length → 0 < zPolyLead P → IsCauchyBound P b)) ∧
            (BiPool.At poolPtr stR ⋆ WithDom (FmpzPolyAtCap stR pPtr P allocP) dP ⋆ R) mR)
        · rintro ⟨stR, hwfR, hExt0R, hresR, hmR⟩
          wp_unfold; exact hQ _ stR _ hwfR hExt0R hresR hmR
        · fbranch hbOom hbOk
          · wp_unfold; exact hJ 0#64 mB ⟨stB, hwfB, hExt0B, Or.inl rfl, hmB⟩
          · rcases hbnd with h0 | hbndDen
            · exact absurd h0 hbOk
            · refine wp_call_spec hBitlen ?_; dsimp only [vals, Arg.val]
              refine ⟨stB, zmx.ediv (zPolyLead P) + 2,
                WithDom (FmpzPolyAtCap stB pPtr P allocP) dP ⋆ R,
                hwfB, hbndDen, by framecalc using hmB, ?_⟩
              dsimp only
              refine wp_call_spec hShl ?_; dsimp only [vals, Arg.val]
              have h1Den : BigInt.Denotes stB 3#64 (1 : Int) :=
                Or.inl ⟨by unfold isInlineInt; omega, by unfold encodeInline; decide⟩
              refine ⟨stB, 1, WithDom (FmpzPolyAtCap stB pPtr P allocP) dP ⋆ R,
                hwfB, h1Den, by framecalc using hmB,
                fun res stC mC hwfC hExtBC _ hres hmC => ?_⟩
              dsimp only
              have hExt0C := PoolState.Extends.trans hExt0B hExtBC
              have hmC' := sep_mono (P' := WithDom (FmpzPolyAtCap stC pPtr P allocP) dP)
                (fun _ h => q_fmpzPolyAtCap_withDom_mono hExtBC h)
                (by framecalc using hmC : (WithDom (FmpzPolyAtCap stB pPtr P allocP) dP ⋆ _) mC)
              rcases hres with rfl | hresDen
              · exact hJ 0#64 mC ⟨stC, hwfC, hExt0C, Or.inl rfl, by framecalc using hmC'⟩
              · by_cases hres0 : res = 0#64
                · subst hres0
                  exact hJ 0#64 mC ⟨stC, hwfC, hExt0C, Or.inl rfl, by framecalc using hmC'⟩
                · have hblLt : natBitLen (zmx.ediv (zPolyLead P) + 2).natAbs < 2 ^ 64 :=
                    qr_denotes_bitlen_lt hbndDen
                  have hshEq :
                      (BitVec.ofNat 64 (natBitLen (zmx.ediv (zPolyLead P) + 2).natAbs)).toNat =
                      natBitLen (zmx.ediv (zPolyLead P) + 2).natAbs := by
                    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hblLt]
                  rw [hshEq, Int.one_mul] at hresDen
                  refine hJ res mC ⟨stC, hwfC, hExt0C,
                    Or.inr ⟨(2 ^ natBitLen (zmx.ediv (zPolyLead P) + 2).natAbs : Nat),
                      Int.natCast_pos.mpr (Nat.two_pow_pos _), hresDen, fun hP2 hlcPos => ?_⟩,
                    by framecalc using hmC'⟩
                  exact qqbar_cauchy_bound_pow2_sound hPnorm hP2 hlcPos hzmx0 hmxBound
      · fbranch hqOom hqOk
        · wp_unfold; exact hJ 0#64 m1 ⟨st1, hwf1, hExt01, Or.inl rfl, by framecalc using hm1'⟩
        · rcases hqRes with h0 | ⟨_, hqDen, _⟩
          · exact absurd h0 hqOk
          · wp_unfold
            refine wp_call_spec hFromI64 ?_; dsimp only [vals, Arg.val]
            refine ⟨st1, WithDom (FmpzPolyAtCap st1 pPtr P allocP) dP ⋆ R, hwf1,
              by framecalc using hm1', fun h2 st2 m2 hwf2 hExt12 hInl _ hm2 => ?_⟩
            dsimp only
            have hExt02 := PoolState.Extends.trans hExt01 hExt12
            have hm2' := sep_mono (P' := WithDom (FmpzPolyAtCap st2 pPtr P allocP) dP)
              (fun _ h => q_fmpzPolyAtCap_withDom_mono hExt12 h)
              (by framecalc using hm2 : (WithDom (FmpzPolyAtCap st1 pPtr P allocP) dP ⋆ _) m2)
            refine wp_call_spec hBiAdd ?_; dsimp only [vals, Arg.val]
            refine ⟨st2, zmx.ediv (zPolyLead P), 2,
              WithDom (FmpzPolyAtCap st2 pPtr P allocP) dP ⋆ R, hwf2,
              BigInt.Denotes.mono hExt12 hqDen, (hInl (by unfold isInlineInt; decide)).2,
              by framecalc using hm2', fun bnd st3 m3 hwf3 hExt23 hbnd hm3 => ?_⟩
            dsimp only
            have hExt03 := PoolState.Extends.trans hExt02 hExt23
            have hm3' := sep_mono (P' := WithDom (FmpzPolyAtCap st3 pPtr P allocP) dP)
              (fun _ h => q_fmpzPolyAtCap_withDom_mono hExt23 h)
              (by framecalc using hm3 : (WithDom (FmpzPolyAtCap st2 pPtr P allocP) dP ⋆ _) m3)
            exact hJ bnd m3 ⟨st3, hwf3, hExt03, hbnd, by framecalc using hm3'⟩
  · wp_unfold
    exact hJ 1#64 0#64 m ⟨st, 0, Nat.zero_le _, hwf, PoolState.Extends.refl st, Int.le_refl 0,
      Or.inl ⟨by unfold isInlineInt; omega, by unfold encodeInline; decide⟩,
      fun _ hk => absurd hk (Nat.not_lt_zero _), hm⟩

/-! ## Shared `WithDom` Split Combinator -/

theorem qr_withDom_sep_extract {P Q R : Mem 64 → Prop} {d : BitVec 64 → Prop} {m : Mem 64}
    (hm : (WithDom (P ⋆ Q) d ⋆ R) m) :
    ∃ dP dQ : BitVec 64 → Prop,
      (WithDom P dP ⋆ WithDom Q dQ ⋆ R) m ∧
      ∀ {P' Q' R' : Mem 64 → Prop} {m' : Mem 64},
        (WithDom P' dP ⋆ WithDom Q' dQ ⋆ R') m' → (WithDom (P' ⋆ Q') d ⋆ R') m' := by
  obtain ⟨m1, m2, hu12, hd12, ⟨hPQ, hd1⟩, hR⟩ := sep_iff.mp hm
  obtain ⟨mP, mQ, huPQ, hdPQ, hP, hQ⟩ := sep_iff.mp hPQ
  refine ⟨fun k => k ∈ mP, fun k => k ∈ mQ, ?_, ?_⟩
  · have hP' : WithDom P (fun k => k ∈ mP) mP := ⟨hP, fun _ => Iff.rfl⟩
    have hQ' : WithDom Q (fun k => k ∈ mQ) mQ := ⟨hQ, fun _ => Iff.rfl⟩
    have h1 : (WithDom P (fun k => k ∈ mP) ⋆ WithDom Q (fun k => k ∈ mQ)) m1 :=
      sep_iff.mpr ⟨mP, mQ, huPQ, hdPQ, hP', hQ'⟩
    have h2 : ((WithDom P (fun k => k ∈ mP) ⋆ WithDom Q (fun k => k ∈ mQ)) ⋆ R) m :=
      sep_iff.mpr ⟨m1, m2, hu12, hd12, h1, hR⟩
    framecalc using h2
  · intro P' Q' R' m' hm'
    have h0 : ((WithDom P' (fun k => k ∈ mP) ⋆ WithDom Q' (fun k => k ∈ mQ)) ⋆ R') m' := by
      framecalc using hm'
    obtain ⟨m1', m2', hu12', hd12', h1', hR'⟩ := sep_iff.mp h0
    obtain ⟨mP', mQ', huPQ', hdPQ', ⟨hP', hdmP'⟩, ⟨hQ', hdmQ'⟩⟩ := sep_iff.mp h1'
    refine sep_iff.mpr
      ⟨m1', m2', hu12', hd12', ⟨sep_iff.mpr ⟨mP', mQ', huPQ', hdPQ', hP', hQ'⟩, ?_⟩,
      hR'⟩
    intro k
    rw [← huPQ', union_eq, mem_union_iff, hdmP' k, hdmQ' k,
      ← mem_union_iff, ← union_eq, huPQ, hd1 k]

private theorem qr_zPolySgnRat_cases (P : FmpzPoly) (x : Rat) :
    zPolySgnRat P x = -1 ∨ zPolySgnRat P x = 0 ∨ zPolySgnRat P x = 1 := by
  unfold zPolySgnRat
  by_cases h1 : evalZPoly P x < 0
  · simp [h1]
  · by_cases h2 : 0 < evalZPoly P x
    · simp [h1, h2]
    · simp [h1, h2]

/-! ## Fn 6: `qqbar_sturm_var` -/

theorem qqbar_sturm_var_wp (Γ : Env)
    (hEvalSgn : Γ.Has "qqbar_eval_zpoly_sgn" qqbarEvalZpolySgnSpec) :
    ∀ xs m Q X, qqbarSturmVarSpec xs m Q X → Func.wp Γ qqbar_sturm_var.body xs m Q X := by
  rintro ⟨poolPtr, tmpPtr, sturmPtr, cnt, xPtr, ⟨⟩⟩ m Q X
    ⟨st, sturmPolys, dSturm, x, R, hwf, hcntLen, hlenLt, hm, hQ⟩
  dsimp only [Func.wp, qqbar_sturm_var, qqbar_sturm_var_body]
  wp_unfold
  fwhile_vars (μ := fun _ _ i => sturmPolys.length - i.toNat)
    (inv := fun last changes i mL =>
      ∃ (stL : PoolState) (lastInt : Int),
        i.toNat ≤ sturmPolys.length ∧ stL.Wf ∧ st.Extends stL ∧
        (lastInt = -1 ∨ lastInt = 0 ∨ lastInt = 1) ∧
        last = BitVec.ofInt 64 lastInt ∧
        changes.toNat ≤ i.toNat ∧
        changes.toNat +
          sturmVarAux lastInt ((sturmPolys.map (fun P => zPolySgnRat P x)).drop i.toNat) =
            sturmVarList sturmPolys x ∧
        (BiPool.At poolPtr stL ⋆ BigRat.Slot tmpPtr ⋆
          WithDom (FmpzPolyArrayAt stL sturmPtr sturmPolys) dSturm ⋆
          BigRat.AtRat stL xPtr x ⋆ R) mL)
  · rintro ⟨stL, lastInt, hiLe, hwfL, hExtL, hlastCases, hlastEq, hchLe, hvarInv, hmL⟩
    fbranch hilt hige
    · have hiNat : i.toNat < sturmPolys.length := by omega
      have hi24 : i * 24 = BitVec.ofNat 64 (24 * i.toNat) := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_mul, BitVec.toNat_ofNat, show (24 : BitVec 64).toNat = 24 from rfl,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
      have hsplit : (WithDom (FmpzPolyAt stL (sturmPtr + BitVec.ofNat 64 (24 * i.toNat))
            (sturmPolys[i.toNat]'hiNat) ⋆
            (FmpzPolyArrayAt stL sturmPtr (sturmPolys.take i.toNat) ⋆
             FmpzPolyArrayAt stL (sturmPtr + BitVec.ofNat 64 (24 * (i.toNat + 1)))
               (sturmPolys.drop (i.toNat + 1)))) dSturm ⋆
          (BiPool.At poolPtr stL ⋆ BigRat.Slot tmpPtr ⋆ BigRat.AtRat stL xPtr x ⋆ R)) mL := by
        have h0 : (WithDom (FmpzPolyArrayAt stL sturmPtr sturmPolys) dSturm ⋆
            (BiPool.At poolPtr stL ⋆ BigRat.Slot tmpPtr ⋆ BigRat.AtRat stL xPtr x ⋆ R)) mL := by
          framecalc using hmL
        obtain ⟨m1, m2, hu, hd, ⟨hA, hdom⟩, hR0⟩ := sep_iff.mp h0
        have hA' : ((FmpzPolyArrayAt stL sturmPtr sturmPolys) ⋆ emp) m1 := by framecalc using hA
        rw [fmpzPolyArrayAt_split_at sturmPolys sturmPtr i.toNat hiNat] at hA'
        have hA'' : (FmpzPolyAt stL (sturmPtr + BitVec.ofNat 64 (24 * i.toNat))
            (sturmPolys[i.toNat]'hiNat) ⋆
            (FmpzPolyArrayAt stL sturmPtr (sturmPolys.take i.toNat) ⋆
             FmpzPolyArrayAt stL (sturmPtr + BitVec.ofNat 64 (24 * (i.toNat + 1)))
               (sturmPolys.drop (i.toNat + 1)))) m1 := by framecalc using hA'
        exact sep_iff.mpr ⟨m1, m2, hu, hd, ⟨hA'', hdom⟩, hR0⟩
      obtain ⟨dI, dRest, hExtSp, hRepack⟩ := qr_withDom_sep_extract hsplit
      obtain ⟨mI, mO, huIO, hdIO, ⟨hAtI, hdomI⟩, hO⟩ := sep_iff.mp
        (by framecalc using hExtSp :
          (WithDom (FmpzPolyAt stL (sturmPtr + BitVec.ofNat 64 (24 * i.toNat))
            (sturmPolys[i.toNat]'hiNat)) dI ⋆
           (WithDom (FmpzPolyArrayAt stL sturmPtr (sturmPolys.take i.toNat) ⋆
             FmpzPolyArrayAt stL (sturmPtr + BitVec.ofNat 64 (24 * (i.toNat + 1)))
               (sturmPolys.drop (i.toNat + 1))) dRest ⋆
            (BiPool.At poolPtr stL ⋆ BigRat.Slot tmpPtr ⋆ BigRat.AtRat stL xPtr x ⋆ R))) mL)
      obtain ⟨allocI, hCapI⟩ := fmpzPolyAt_to_atCap hAtI
      have hCallPre : (BiPool.At poolPtr stL ⋆ BigRat.Slot tmpPtr ⋆
          WithDom (FmpzPolyAtCap stL (sturmPtr + i * 24) (sturmPolys[i.toNat]'hiNat) allocI) dI ⋆
          BigRat.AtRat stL xPtr x ⋆
          (WithDom (FmpzPolyArrayAt stL sturmPtr (sturmPolys.take i.toNat) ⋆
             FmpzPolyArrayAt stL (sturmPtr + BitVec.ofNat 64 (24 * (i.toNat + 1)))
               (sturmPolys.drop (i.toNat + 1))) dRest ⋆ R)) mL := by
        rw [hi24]
        have h1 : (WithDom (FmpzPolyAtCap stL (sturmPtr + BitVec.ofNat 64 (24 * i.toNat))
            (sturmPolys[i.toNat]'hiNat) allocI) dI ⋆
            (WithDom (FmpzPolyArrayAt stL sturmPtr (sturmPolys.take i.toNat) ⋆
              FmpzPolyArrayAt stL (sturmPtr + BitVec.ofNat 64 (24 * (i.toNat + 1)))
                (sturmPolys.drop (i.toNat + 1))) dRest ⋆
             (BiPool.At poolPtr stL ⋆ BigRat.Slot tmpPtr ⋆ BigRat.AtRat stL xPtr x ⋆ R))) mL :=
          sep_iff.mpr ⟨mI, mO, huIO, hdIO, ⟨hCapI, hdomI⟩, hO⟩
        framecalc using h1
      wp_unfold
      refine wp_call_spec hEvalSgn ?_; dsimp only [vals, Arg.val]
      refine ⟨stL, sturmPolys[i.toNat]'hiNat, allocI, dI, x,
        WithDom (FmpzPolyArrayAt stL sturmPtr (sturmPolys.take i.toNat) ⋆
          FmpzPolyArrayAt stL (sturmPtr + BitVec.ofNat 64 (24 * (i.toNat + 1)))
            (sturmPolys.drop (i.toNat + 1))) dRest ⋆ R,
        hwfL, hCallPre, fun s st1 m1 hwf1 hExtL1 hsRes hm1 => ?_⟩
      dsimp only
      have hExt01 := PoolState.Extends.trans hExtL hExtL1
      have hm1Rep : (BiPool.At poolPtr st1 ⋆ BigRat.Slot tmpPtr ⋆
          WithDom (FmpzPolyArrayAt st1 sturmPtr sturmPolys) dSturm ⋆
          BigRat.AtRat st1 xPtr x ⋆ R) m1 := by
        rw [hi24] at hm1
        have h1 := sep_mono (P' := WithDom (FmpzPolyAt st1
            (sturmPtr + BitVec.ofNat 64 (24 * i.toNat)) (sturmPolys[i.toNat]'hiNat)) dI)
          (fun _ h => ⟨fmpzPolyAtCap_to_at h.1, h.2⟩)
          (by framecalc using hm1 :
            (WithDom (FmpzPolyAtCap st1 (sturmPtr + BitVec.ofNat 64 (24 * i.toNat))
              (sturmPolys[i.toNat]'hiNat) allocI) dI ⋆ _) m1)
        have h2 := sep_mono (P' := WithDom (FmpzPolyArrayAt st1 sturmPtr (sturmPolys.take i.toNat) ⋆
            FmpzPolyArrayAt st1 (sturmPtr + BitVec.ofNat 64 (24 * (i.toNat + 1)))
              (sturmPolys.drop (i.toNat + 1))) dRest)
          (fun _ h => ⟨by
            obtain ⟨ma, mb, hua, hda, ha, hb⟩ := sep_iff.mp h.1
            exact sep_iff.mpr ⟨ma, mb, hua, hda, FmpzPolyArrayAt.mono hExtL1 ha,
              FmpzPolyArrayAt.mono hExtL1 hb⟩, h.2⟩)
          (by framecalc using h1 :
            (WithDom (FmpzPolyArrayAt stL sturmPtr (sturmPolys.take i.toNat) ⋆
            FmpzPolyArrayAt stL (sturmPtr + BitVec.ofNat 64 (24 * (i.toNat + 1)))
              (sturmPolys.drop (i.toNat + 1))) dRest ⋆ _) m1)
        have h3 := hRepack (by framecalc using h2 :
          (WithDom (FmpzPolyAt st1 (sturmPtr + BitVec.ofNat 64 (24 * i.toNat))
              (sturmPolys[i.toNat]'hiNat)) dI ⋆
           WithDom (FmpzPolyArrayAt st1 sturmPtr (sturmPolys.take i.toNat) ⋆
             FmpzPolyArrayAt st1 (sturmPtr + BitVec.ofNat 64 (24 * (i.toNat + 1)))
               (sturmPolys.drop (i.toNat + 1))) dRest ⋆ _) m1)
        obtain ⟨mA, mB, huA, hdA, ⟨hA1, hdmA⟩, hB1⟩ := sep_iff.mp h3
        have hA2 : (FmpzPolyArrayAt st1 sturmPtr sturmPolys ⋆ emp) mA :=
          (fmpzPolyArrayAt_split_at sturmPolys sturmPtr i.toNat hiNat).mpr (by framecalc using hA1)
        have hA3 : FmpzPolyArrayAt st1 sturmPtr sturmPolys mA := by framecalc using hA2
        have h4 : (WithDom (FmpzPolyArrayAt st1 sturmPtr sturmPolys) dSturm ⋆
            (BiPool.At poolPtr st1 ⋆ (BigRat.Slot tmpPtr ⋆ (BigRat.AtRat st1 xPtr x ⋆ R)))) m1 :=
          sep_iff.mpr ⟨mA, mB, huA, hdA, ⟨hA3, hdmA⟩, hB1⟩
        framecalc using h4
      fbranch hoom hok
      · wp_unfold
        exact hQ qqbarErrCount st1 m1 hwf1 hExt01 (Or.inl rfl) hm1Rep
      · rcases hsRes with hs2 | hsEq
        · exact absurd hs2 hok
        · let sgn := zPolySgnRat (sturmPolys[i.toNat]'hiNat) x
          change s = BitVec.ofInt 64 sgn at hsEq
          have hsgnCases : sgn = -1 ∨ sgn = 0 ∨ sgn = 1 :=
            qr_zPolySgnRat_cases (sturmPolys[i.toNat]'hiNat) x
          have hdrop : (sturmPolys.map (fun P => zPolySgnRat P x)).drop i.toNat =
              sgn :: (sturmPolys.map (fun P => zPolySgnRat P x)).drop (i.toNat + 1) := by
            rw [List.drop_eq_getElem_cons (by simp; omega), List.getElem_map]
          rw [hdrop] at hvarInv
          fjoin_vars (inv := fun last' changes' mJ =>
            ∃ lastInt' : Int,
              (lastInt' = -1 ∨ lastInt' = 0 ∨ lastInt' = 1) ∧
              last' = BitVec.ofInt 64 lastInt' ∧
              changes'.toNat ≤ i.toNat + 1 ∧
              changes'.toNat +
                sturmVarAux lastInt'
                  ((sturmPolys.map (fun P => zPolySgnRat P x)).drop (i.toNat + 1)) =
                  sturmVarList sturmPolys x ∧
              mJ = m1)
          · rintro ⟨lastInt', hlc', hle', hchLe', hvar', rfl⟩
            wp_unfold
            exact hBack last' changes' (i + 1#64) _ (by rw [q_bv64_add1_toNat (by omega)]; omega)
              ⟨st1, lastInt', by rw [q_bv64_add1_toNat (by omega)]; omega, hwf1, hExt01,
                hlc', hle', by rw [q_bv64_add1_toNat (by omega)]; exact hchLe',
                by rw [q_bv64_add1_toNat (by omega)]; exact hvar', hm1Rep⟩
          · fbranch hsnz hsz
            · have hsgnNz : sgn ≠ 0 := by
                intro h0; rw [h0] at hsEq; exact hsnz (hsEq.trans (by decide))
              have hJouter := hJ
              fjoin_vars (inv := fun changes' mC =>
                changes'.toNat ≤ i.toNat + 1 ∧
                changes'.toNat +
                  sturmVarAux sgn
                    ((sturmPolys.map (fun P => zPolySgnRat P x)).drop (i.toNat + 1)) =
                    sturmVarList sturmPolys x ∧
                mC = m1)
              · rintro ⟨hchLe', hvar', rfl⟩
                wp_unfold
                exact hJouter s changes' _ ⟨sgn, hsgnCases, hsEq, hchLe', hvar', rfl⟩
              · fbranch hlastNz hlastZ
                · have hliNz : lastInt ≠ 0 := by
                    intro h0; rw [h0] at hlastEq; exact hlastNz (hlastEq.trans (by decide))
                  fbranch hsNe hsEqL
                  · wp_unfold
                    have hneInt : sgn ≠ lastInt := by
                      intro heq; rw [heq] at hsEq; exact hsNe (hsEq.trans hlastEq.symm)
                    have hinc : (changes + 1#64).toNat = changes.toNat + 1 :=
                      q_bv64_add1_toNat (by omega)
                    have haux : sturmVarAux lastInt
                        (sgn :: (sturmPolys.map (fun P => zPolySgnRat P x)).drop (i.toNat + 1)) =
                        1 + sturmVarAux sgn
                          ((sturmPolys.map (fun P => zPolySgnRat P x)).drop (i.toNat + 1)) := by
                      simp [sturmVarAux, hsgnNz, hliNz, hneInt]
                    rw [haux] at hvarInv
                    exact hJ (changes + 1#64) m1 ⟨by omega, by omega, rfl⟩
                  · wp_unfold
                    have heqInt : sgn = lastInt := by
                      rcases hsgnCases with h1 | h1 | h1 <;>
                        rcases hlastCases with h2 | h2 | h2 <;>
                        (rw [h1] at hsEq ⊢; rw [h2] at hlastEq ⊢) <;> try rfl
                      all_goals rw [hsEq, hlastEq] at hsEqL
                      all_goals exact absurd hsEqL (by decide)
                    have haux : sturmVarAux lastInt
                        (sgn :: (sturmPolys.map (fun P => zPolySgnRat P x)).drop (i.toNat + 1)) =
                        sturmVarAux sgn
                          ((sturmPolys.map (fun P => zPolySgnRat P x)).drop (i.toNat + 1)) := by
                      simp [sturmVarAux, heqInt]
                    rw [haux] at hvarInv
                    exact hJ changes m1 ⟨by omega, hvarInv, rfl⟩
                · wp_unfold
                  have hliZ : lastInt = 0 := by
                    rcases hlastCases with h2 | h2 | h2
                    · rw [h2] at hlastEq; rw [hlastEq] at hlastZ; exact absurd hlastZ (by decide)
                    · exact h2
                    · rw [h2] at hlastEq; rw [hlastEq] at hlastZ; exact absurd hlastZ (by decide)
                  have haux : sturmVarAux lastInt
                      (sgn :: (sturmPolys.map (fun P => zPolySgnRat P x)).drop (i.toNat + 1)) =
                      sturmVarAux sgn
                        ((sturmPolys.map (fun P => zPolySgnRat P x)).drop (i.toNat + 1)) := by
                    simp [sturmVarAux, hsgnNz, hliZ]
                  rw [haux] at hvarInv
                  exact hJ changes m1 ⟨by omega, hvarInv, rfl⟩
            · wp_unfold
              have hsgnZ : sgn = 0 := by
                rcases hsgnCases with h1 | h1 | h1
                · rw [h1] at hsEq; rw [hsEq] at hsz; exact absurd hsz (by decide)
                · exact h1
                · rw [h1] at hsEq; rw [hsEq] at hsz; exact absurd hsz (by decide)
              have haux : sturmVarAux lastInt
                  (sgn :: (sturmPolys.map (fun P => zPolySgnRat P x)).drop (i.toNat + 1)) =
                  sturmVarAux lastInt
                    ((sturmPolys.map (fun P => zPolySgnRat P x)).drop (i.toNat + 1)) := by
                simp [sturmVarAux, hsgnZ]
              rw [haux] at hvarInv
              exact hJ last changes m1 ⟨lastInt, hlastCases, hlastEq, by omega, hvarInv, rfl⟩
    · have hiEq : i.toNat = sturmPolys.length := by omega
      rw [hiEq, List.drop_eq_nil_of_le (by simp)] at hvarInv
      unfold sturmVarAux at hvarInv
      have hchEq : changes = BitVec.ofNat 64 (sturmVarList sturmPolys x) := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
      exact hQ changes stL mL hwfL hExtL (Or.inr hchEq) hmL
  · wp_unfold
    exact hJ 0#64 0#64 0#64 m ⟨st, 0, Nat.zero_le _, hwf, PoolState.Extends.refl st,
      Or.inr (Or.inl rfl), rfl, by decide, by simp [sturmVarList], hm⟩

/-! ## Fn 8: `qqbar_pull_endpoint` -/

theorem qqbar_pull_endpoint_wp (Γ : Env)
    (hBrMid : Γ.Has "qqbar_br_mid" qqbarBrMidSpec)
    (hEvalSgn : Γ.Has "qqbar_eval_zpoly_sgn" qqbarEvalZpolySgnSpec) :
    ∀ xs m Q X, qqbarPullEndpointSpec xs m Q X → Func.wp Γ qqbar_pull_endpoint.body xs m Q X := by
  rintro ⟨poolPtr, endpPtr, otherPtr, pSfPtr, sgnEnd, ⟨⟩⟩ m Q X
    ⟨st, qe, qo, P, allocP, dP, R, hwf, hsgnEnd, hm, hQ⟩
  dsimp only [Func.wp, qqbar_pull_endpoint, qqbar_pull_endpoint_body]
  have h16 : BitVec.signExtend 64 (1 : BitVec 32) * 16 = 16#64 := by decide
  have h32 : BitVec.signExtend 64 (2 : BitVec 32) * 16 = 32#64 := by decide
  obtain ⟨hne1, hne2, hne3, hPre0⟩ := rootsBigRatBinPre_disj
    (by framecalc using hm : (BigRat.Slot (otherPtr + 16#64) ⋆ BigRat.AtRat st endpPtr qe ⋆
      BigRat.AtRat st otherPtr qo ⋆ _) m)
  wp_unfold
  refine wp_call_spec hBrMid ?_; dsimp only [vals, Arg.val]
  refine ⟨st, qe, qo, BigRat.Slot (otherPtr + 32#64) ⋆
    WithDom (FmpzPolyAtCap st pSfPtr P allocP) dP ⋆ R, hwf,
    by rw [h16]; framecalc using hPre0,
    fun rc1 st1 m1 hrc1 hwf1 hExt1 => ⟨?_, ?_⟩⟩
  · rintro rfl hm1; dsimp only
    rw [h16] at hm1
    unfold RootsBigRatBinPost RootsBigRatBinRest at hm1
    simp only [hne1, hne2, hne3, ↓reduceIte] at hm1
    have hP1 := sep_mono (P' := WithDom (FmpzPolyAtCap st1 pSfPtr P allocP) dP)
      (fun _ h => q_fmpzPolyAtCap_withDom_mono hExt1 h)
      (by framecalc using hm1 : (WithDom (FmpzPolyAtCap st pSfPtr P allocP) dP ⋆ _) m1)
    fbranch hfail1 hok1
    · exact absurd hfail1 (by decide)
    · wp_unfold
      fwhile_vars (μ := fun tries => 64 - tries.toNat)
        (inv := fun tries mL =>
          ∃ (stL : PoolState) (qc : Rat),
            tries.toNat ≤ 64 ∧ stL.Wf ∧ st.Extends stL ∧
            (qe < qo → qe < qc ∧ qc < qo) ∧
            (qo < qe → qo < qc ∧ qc < qe) ∧
            (BiPool.At poolPtr stL ⋆ BigRat.AtRat stL endpPtr qe ⋆ BigRat.AtRat stL otherPtr qo ⋆
              BigRat.AtRat stL (otherPtr + 16#64) qc ⋆ BigRat.Slot (otherPtr + 32#64) ⋆
              WithDom (FmpzPolyAtCap stL pSfPtr P allocP) dP ⋆ R) mL)
      · rintro ⟨stL, qc, htLe, hwfL, hExtL, hltInv, hgtInv, hmL⟩
        fbranch htLt htGe
        · have htNat : tries.toNat < 64 := htLt
          obtain ⟨hneR, hPreR⟩ := rootsBigRatBinPre_inplaceR
            (by framecalc using hmL : (BigRat.AtRat stL (otherPtr + 16#64) qc ⋆
              BigRat.AtRat stL endpPtr qe ⋆ _) mL)
          refine wp_call_spec hBrMid ?_; dsimp only [vals, Arg.val]
          refine ⟨stL, qe, qc, BigRat.AtRat stL otherPtr qo ⋆ BigRat.Slot (otherPtr + 32#64) ⋆
            WithDom (FmpzPolyAtCap stL pSfPtr P allocP) dP ⋆ R, hwfL,
            by rw [h16]; framecalc using hPreR, fun rc2 st2 m2 hrc2 hwf2 hExtL2 => ⟨?_, ?_⟩⟩
          · rintro rfl hm2; dsimp only
            rw [h16] at hm2
            have hExt02 := PoolState.Extends.trans hExtL hExtL2
            unfold RootsBigRatBinPost RootsBigRatBinRest at hm2
            simp only [hneR, ↓reduceIte] at hm2
            have hm2' := sep_mono (P' := BigRat.AtRat st2 otherPtr qo)
              (fun _ h => BigRat.At.mono hExtL2 h)
              (by framecalc using hm2 : (BigRat.AtRat stL otherPtr qo ⋆ _) m2)
            have hm2'' := sep_mono (P' := WithDom (FmpzPolyAtCap st2 pSfPtr P allocP) dP)
              (fun _ h => q_fmpzPolyAtCap_withDom_mono hExtL2 h)
              (by framecalc using hm2' : (WithDom (FmpzPolyAtCap stL pSfPtr P allocP) dP ⋆ _) m2)
            have hlt2 : qe < qo → qe < (qe + qc) / 2 ∧ (qe + qc) / 2 < qo := fun h => by
              obtain ⟨h1, h2⟩ := hltInv h
              obtain ⟨h3, h4⟩ := rat_mid_strict_between h1
              exact ⟨h3, by grind⟩
            have hgt2 : qo < qe → qo < (qe + qc) / 2 ∧ (qe + qc) / 2 < qe := fun h => by
              obtain ⟨h1, h2⟩ := hgtInv h
              obtain ⟨h3, h4⟩ := rat_mid_strict_between h2
              rw [Rat.add_comm] at h3 h4
              exact ⟨by grind, h4⟩
            fbranch hfail2 hok2
            · exact absurd hfail2 (by decide)
            · refine wp_call_spec hEvalSgn ?_; dsimp only [vals, Arg.val]
              refine ⟨st2, P, allocP, dP, (qe + qc) / 2,
                BigRat.AtRat st2 endpPtr qe ⋆ BigRat.AtRat st2 otherPtr qo ⋆ R,
                hwf2, by rw [h16, h32]; framecalc using hm2'',
                fun sc st3 m3 hwf3 hExt23 hsc hm3 => ?_⟩
              dsimp only
              rw [h16, h32] at hm3
              have hExt03 := PoolState.Extends.trans hExt02 hExt23
              have hm3a := sep_mono (P' := BigRat.AtRat st3 endpPtr qe)
                (fun _ h => BigRat.At.mono hExt23 h)
                (by framecalc using hm3 : (BigRat.AtRat st2 endpPtr qe ⋆ _) m3)
              have hm3b := sep_mono (P' := BigRat.AtRat st3 otherPtr qo)
                (fun _ h => BigRat.At.mono hExt23 h)
                (by framecalc using hm3a : (BigRat.AtRat st2 otherPtr qo ⋆ _) m3)
              fbranch hscOom hscOk
              · have hcandSlot := sep_mono (P' := BigRat.Slot (otherPtr + 16#64))
                  (fun _ h => q_bigRatAtRat_to_slot h)
                  (by framecalc using hm3b :
                    (BigRat.AtRat st3 (otherPtr + 16#64) ((qe + qc) / 2) ⋆ _) m3)
                exact (hQ 0#64 st3 qe m3 (Or.inl rfl) hwf3 hExt03).2 rfl
                  (by framecalc using hcandSlot)
              · rcases hsc with h2 | hscEq
                · exact absurd h2 hscOk
                · fbranch hmatch hnoMatch
                  · obtain ⟨hnC, hdC, hdnC, hddC, hflatC⟩ := bigRatAtRat_unpack
                      (by framecalc using hm3b :
                        (BigRat.AtRat st3 (otherPtr + 16#64) ((qe + qc) / 2) ⋆ _) m3)
                    obtain ⟨hnE, hdE, _, _, hflatE⟩ := bigRatAtRat_unpack
                      (by framecalc using hflatC : (BigRat.AtRat st3 endpPtr qe ⋆ _) m3)
                    have hldCn : loadVal m3 i64 (otherPtr + 16#64) = some hnC :=
                      loadVal_cell64 (by framecalc using hflatE)
                    obtain ⟨hokN, hm4⟩ := store_cell64 hnC
                      (by framecalc using hflatE : (cell64 endpPtr hnE ⋆ _) m3)
                    have hldCd : loadVal (storeMem m3 i64 endpPtr hnC) i64
                        (otherPtr + 16#64 + 8#64) = some hdC :=
                      loadVal_cell64 (by framecalc using hm4)
                    obtain ⟨hokD, hm5⟩ := store_cell64 hdC
                      (by framecalc using hm4 :
                        (cell64 (endpPtr + 8#64) hdE ⋆ _) (storeMem m3 i64 endpPtr hnC))
                    wp_unfold
                    rw [h16]
                    refine ⟨hnC, hldCn, hokN, hdC, hldCd, hokD, ?_⟩
                    have hendpPack := bigRatAtRat_pack hdnC hddC
                      (by framecalc using hm5 :
                        (cell64 endpPtr hnC ⋆ cell64 (endpPtr + 8#64) hdC ⋆ _)
                          (storeMem (storeMem m3 i64 endpPtr hnC) i64 (endpPtr + 8#64) hdC))
                    have hcandPack := bigRatAtRat_pack hdnC hddC
                      (by framecalc using hendpPack :
                        (cell64 (otherPtr + 16#64) hnC ⋆ cell64 (otherPtr + 16#64 + 8#64) hdC ⋆ _)
                          (storeMem (storeMem m3 i64 endpPtr hnC) i64 (endpPtr + 8#64) hdC))
                    have hcandSlot := sep_mono (P' := BigRat.Slot (otherPtr + 16#64))
                      (fun _ h => q_bigRatAtRat_to_slot h)
                      (by framecalc using hcandPack :
                        (BigRat.AtRat st3 (otherPtr + 16#64) ((qe + qc) / 2) ⋆ _)
                          (storeMem (storeMem m3 i64 endpPtr hnC) i64 (endpPtr + 8#64) hdC))
                    exact (hQ 1#64 st3 ((qe + qc) / 2) _ (Or.inr rfl) hwf3 hExt03).1 rfl
                      hlt2 hgt2 (hscEq.symm.trans hmatch) (by framecalc using hcandSlot)
                  · wp_unfold
                    exact hBack (tries + 1#64) m3 (by rw [q_bv64_add1_toNat (by omega)]; omega)
                      ⟨st3, (qe + qc) / 2, by rw [q_bv64_add1_toNat (by omega)]; omega,
                        hwf3, hExt03, hlt2, hgt2, by framecalc using hm3b⟩
          · rintro rfl hm2; dsimp only
            rw [h16] at hm2
            have hExt02 := PoolState.Extends.trans hExtL hExtL2
            unfold RootsBigRatBinFail RootsBigRatBinRest at hm2
            simp only [hneR, ↓reduceIte] at hm2
            have hm2' := sep_mono (P' := BigRat.AtRat st2 otherPtr qo)
              (fun _ h => BigRat.At.mono hExtL2 h)
              (by framecalc using hm2 : (BigRat.AtRat stL otherPtr qo ⋆ _) m2)
            have hm2'' := sep_mono (P' := WithDom (FmpzPolyAtCap st2 pSfPtr P allocP) dP)
              (fun _ h => q_fmpzPolyAtCap_withDom_mono hExtL2 h)
              (by framecalc using hm2' : (WithDom (FmpzPolyAtCap stL pSfPtr P allocP) dP ⋆ _) m2)
            fbranch hfail2 hok2
            · exact (hQ 0#64 st2 qe m2 (Or.inl rfl) hwf2 hExt02).2 rfl
                (by framecalc using hm2'')
            · exact absurd rfl hok2
        · have hcandSlot := sep_mono (P' := BigRat.Slot (otherPtr + 16#64))
            (fun _ h => q_bigRatAtRat_to_slot h)
            (by framecalc using hmL : (BigRat.AtRat stL (otherPtr + 16#64) qc ⋆ _) mL)
          exact (hQ 0#64 stL qe mL (Or.inl rfl) hwfL hExtL).2 rfl
            (by framecalc using hcandSlot)
      · wp_unfold
        exact hJ 0#64 m1 ⟨st1, (qe + qo) / 2, by decide, hwf1, hExt1,
          fun h => rat_mid_strict_between h,
          fun h => by
            obtain ⟨h1, h2⟩ := rat_mid_strict_between h
            rw [Rat.add_comm] at h1 h2; exact ⟨h1, h2⟩,
          by framecalc using hP1⟩
  · rintro rfl hm1; dsimp only
    rw [h16] at hm1
    unfold RootsBigRatBinFail RootsBigRatBinRest at hm1
    simp only [hne1, hne2, hne3, ↓reduceIte] at hm1
    have hP1 := sep_mono (P' := WithDom (FmpzPolyAtCap st1 pSfPtr P allocP) dP)
      (fun _ h => q_fmpzPolyAtCap_withDom_mono hExt1 h)
      (by framecalc using hm1 : (WithDom (FmpzPolyAtCap st pSfPtr P allocP) dP ⋆ _) m1)
    fbranch hfail1 hok1
    · exact (hQ 0#64 st1 qe m1 (Or.inl rfl) hwf1 hExt1).2 rfl (by framecalc using hP1)
    · exact absurd rfl hok1

/-! ## Fn 10: `qqbar_sturm_push` -/

theorem qqbar_sturm_push_wp (Γ : Env) :
    ∀ xs m Q X, qqbarSturmPushSpec xs m Q X → Func.wp Γ qqbar_sturm_push.body xs m Q X := by
  rintro ⟨ivStPtr, vStPtr, sp, loPtr, hiPtr, ⟨⟩⟩ m Q X
    ⟨st, qLo, qHi, v0, v1, R, hwf, hspLt, hm, hQ⟩
  dsimp only [Func.wp, qqbar_sturm_push, qqbar_sturm_push_body]
  obtain ⟨ln, ld, hln, hld, hm1⟩ := bigRatAtRat_unpack
    (by framecalc using hm : (BigRat.AtRat st loPtr qLo ⋆ _) m)
  obtain ⟨hn, hd, hhn, hhd, hm2⟩ := bigRatAtRat_unpack
    (by framecalc using hm1 : (BigRat.AtRat st hiPtr qHi ⋆ _) m)
  unfold QqbarIsoIntervalSlot at hm2
  obtain ⟨w0, w1, hm3⟩ := bigRatSlot_unpack
    (by framecalc using hm2 : (BigRat.Slot (ivStPtr + BitVec.ofNat 64 (32 * sp.toNat)) ⋆ _) m)
  obtain ⟨w2, w3, hm4⟩ := bigRatSlot_unpack
    (by framecalc using hm3 :
      (BigRat.Slot (ivStPtr + BitVec.ofNat 64 (32 * sp.toNat) + 16#64) ⋆ _) m)
  have hsp32 : sp * 32 = BitVec.ofNat 64 (32 * sp.toNat) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, show (32 : BitVec 64).toNat = 32 from rfl,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  have hsp16 : (2 * sp) * 8 = BitVec.ofNat 64 (16 * sp.toNat) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_mul, BitVec.toNat_mul, BitVec.toNat_ofNat,
      show (2 : BitVec 64).toNat = 2 from rfl, show (8 : BitVec 64).toNat = 8 from rfl,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  have hsp16p8 : (2 * sp + 1) * 8 = BitVec.ofNat 64 (16 * sp.toNat + 8) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_mul, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat,
      show (2 : BitVec 64).toNat = 2 from rfl, show (1 : BitVec 64).toNat = 1 from rfl,
      show (8 : BitVec 64).toNat = 8 from rfl,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  have h24 : ivStPtr + BitVec.ofNat 64 (32 * sp.toNat) + 16#64 + 8#64 =
      ivStPtr + BitVec.ofNat 64 (32 * sp.toNat) + 24#64 := by rw [BitVec.add_assoc]; rfl
  have hldLn : loadVal m i64 loPtr = some ln := loadVal_cell64 (by framecalc using hm4)
  obtain ⟨hs1, m1⟩ := store_cell64 ln
    (by framecalc using hm4 : (cell64 (ivStPtr + BitVec.ofNat 64 (32 * sp.toNat)) w0 ⋆ _) m)
  wp_unfold; rw [hsp32, hsp16, hsp16p8]; refine ⟨ln, hldLn, hs1, ?_⟩
  generalize storeMem m i64 (ivStPtr + BitVec.ofNat 64 (32 * sp.toNat)) ln = mem1 at m1 ⊢
  have hldLd : loadVal mem1 i64 (loPtr + 8#64) = some ld := loadVal_cell64 (by framecalc using m1)
  obtain ⟨hs2, m2⟩ := store_cell64 ld
    (by framecalc using m1 :
      (cell64 (ivStPtr + BitVec.ofNat 64 (32 * sp.toNat) + 8#64) w1 ⋆ _) mem1)
  refine ⟨ld, hldLd, hs2, ?_⟩
  generalize storeMem mem1 i64 (ivStPtr + BitVec.ofNat 64 (32 * sp.toNat) + 8#64) ld = mem2 at m2 ⊢
  have hldHn : loadVal mem2 i64 hiPtr = some hn := loadVal_cell64 (by framecalc using m2)
  obtain ⟨hs3, m3⟩ := store_cell64 hn
    (by framecalc using m2 :
      (cell64 (ivStPtr + BitVec.ofNat 64 (32 * sp.toNat) + 16#64) w2 ⋆ _) mem2)
  refine ⟨hn, hldHn, hs3, ?_⟩
  generalize storeMem mem2 i64 (ivStPtr + BitVec.ofNat 64 (32 * sp.toNat) + 16#64) hn = mem3 at m3 ⊢
  have hldHd : loadVal mem3 i64 (hiPtr + 8#64) = some hd := loadVal_cell64 (by framecalc using m3)
  obtain ⟨hs4, m4⟩ := store_cell64 hd
    (by rw [← h24]; framecalc using m3 :
      (cell64 (ivStPtr + BitVec.ofNat 64 (32 * sp.toNat) + 24#64) w3 ⋆ _) mem3)
  refine ⟨hd, hldHd, hs4, ?_⟩
  generalize storeMem mem3 i64 (ivStPtr + BitVec.ofNat 64 (32 * sp.toNat) + 24#64) hd = mem4 at m4 ⊢
  obtain ⟨hs5, m5⟩ := store_cell64 0#64
    (by framecalc using m4 : (cell64 (vStPtr + BitVec.ofNat 64 (16 * sp.toNat)) v0 ⋆ _) mem4)
  refine ⟨hs5, ?_⟩
  generalize storeMem mem4 i64 (vStPtr + BitVec.ofNat 64 (16 * sp.toNat)) 0#64 = mem5 at m5 ⊢
  obtain ⟨hs6, m6⟩ := store_cell64 0#64
    (by framecalc using m5 :
      (cell64 (vStPtr + BitVec.ofNat 64 (16 * sp.toNat + 8)) v1 ⋆ _) mem5)
  refine ⟨hs6, ?_⟩
  generalize storeMem mem5 i64 (vStPtr + BitVec.ofNat 64 (16 * sp.toNat + 8)) 0#64 = mem6 at m6 ⊢
  have hp1 := bigRatAtRat_pack hln hld (by framecalc using m6 :
    (cell64 (ivStPtr + BitVec.ofNat 64 (32 * sp.toNat)) ln ⋆
     cell64 (ivStPtr + BitVec.ofNat 64 (32 * sp.toNat) + 8#64) ld ⋆ _) mem6)
  have hp2 := bigRatAtRat_pack hhn hhd (by rw [h24]; framecalc using hp1 :
    (cell64 (ivStPtr + BitVec.ofNat 64 (32 * sp.toNat) + 16#64) hn ⋆
     cell64 (ivStPtr + BitVec.ofNat 64 (32 * sp.toNat) + 16#64 + 8#64) hd ⋆ _) mem6)
  have hp3 := bigRatAtRat_pack hln hld (by framecalc using hp2 :
    (cell64 loPtr ln ⋆ cell64 (loPtr + 8#64) ld ⋆ _) mem6)
  have hp4 := bigRatAtRat_pack hhn hhd (by framecalc using hp3 :
    (cell64 hiPtr hn ⋆ cell64 (hiPtr + 8#64) hd ⋆ _) mem6)
  exact hQ mem6 (by unfold QqbarIsoIntervalAt; framecalc using hp4)

end

end LeanQbe.T.Examples.Flint.Proofs
