/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.Specs
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.FrameHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.MathHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.El0psMathHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.CheckerHelpers
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
import Init.Grind
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalcExt.SubExpr
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.L0CardChecker.ApplyScreenOps`: WP Proof for `l0c1_apply_screen_ops` (`<= std3`)

Verifies `l0c1_apply_screen_ops` (`bwen_l0_card_checker.h:868-965`), establishing
`l0c1ApplyScreenOpsSpec` via a monotonic refinement invariant (`ScreenRefine nd0 ndCur`)
connecting every mutated stack-top node back to the read-only `EvalCjTopPost` and
`CachedDualBound` snapshot `nd0`, dispatching all four verified screening rules (`FIX0`,
`FIX1` non-`COMP_DISTINCT` and intra-cluster `COMP_DISTINCT`, `MP_COMP`, and `MP_DOM0`).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true
set_option framecalc.normIdx true

namespace LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.ApplyScreenOps

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext FC.Head LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Src.L0CardChecker
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.Specs
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.FrameHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.MathHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.El0psMathHelpers
open LeanQbe.T.Examples.GrindCheckers.Common
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind

/-! ## 1. Pure BitVec, Float, List & `ScreenRefine` Soundness Helpers -/

private theorem bv8_eq_of_setWidth32_eq {a b : BitVec 8}
    (h : BitVec.setWidth 32 a = BitVec.setWidth 32 b) : a = b := by
  apply BitVec.eq_of_toNat_eq
  have h1 := congrArg BitVec.toNat h
  simp only [BitVec.toNat_setWidth] at h1
  have ha := a.isLt; have hb := b.isLt
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h1; exact h1

private theorem bv8_toNat_of_setWidth32_lt {a : BitVec 8} {n : Nat}
    (h : (BitVec.setWidth 32 a).toNat < n) : a.toNat < n := by
  simp only [BitVec.toNat_setWidth] at h
  have ha := a.isLt
  rwa [Nat.mod_eq_of_lt (by omega)] at h

private theorem bv8_toNat_of_setWidth32_ge {a : BitVec 8} {n : Nat}
    (h : n ≤ (BitVec.setWidth 32 a).toNat) : n ≤ a.toNat := by
  simp only [BitVec.toNat_setWidth] at h
  have ha := a.isLt
  rwa [Nat.mod_eq_of_lt (by omega)] at h

private theorem bv8_eq_0_or_1_of_lt3_ne2 {a : BitVec 8}
    (hne2 : BitVec.setWidth 32 a ≠ 2#32) (hlt3 : a.toNat < 3) :
    a = 0#8 ∨ a = 1#8 := by
  have hn2 : a ≠ 2#8 := fun h => hne2 (h ▸ rfl)
  have hcases : a.toNat = 0 ∨ a.toNat = 1 ∨ a.toNat = 2 := by omega
  rcases hcases with h0 | h1 | h2
  · exact Or.inl (BitVec.eq_of_toNat_eq h0)
  · exact Or.inr (BitVec.eq_of_toNat_eq h1)
  · exact False.elim (hn2 (BitVec.eq_of_toNat_eq h2))

private theorem bv8_sub3_zext64_toNat {a : BitVec 8} (hge : 3 ≤ a.toNat) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 a - 3#32)).toNat = a.toNat - 3 := by
  have ha := a.isLt
  have hw32 : (BitVec.setWidth 32 a).toNat = a.toNat := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
  have hsub : (BitVec.setWidth 32 a - 3#32).toNat = a.toNat - 3 := by
    rw [BitVec.toNat_sub, hw32, show (3#32 : BitVec 32).toNat = 3 from rfl]
    omega
  rw [BitVec.toNat_setWidth, hsub, Nat.mod_eq_of_lt (by omega)]

private theorem bv8_of_sub3_eq {a : BitVec 8} {g : Nat} (hge : 3 ≤ a.toNat)
    (heq : a.toNat - 3 = g) (hg : g < 64) :
    a = BitVec.ofNat 8 (3 + g) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega

private theorem bv8_setWidth8_3_add (g : BitVec 64) (hg : g.toNat < 64) :
    BitVec.setWidth 8 (3#64 + g) = BitVec.ofNat 8 (3 + g.toNat) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [show (3 : Nat) % 2 ^ 64 = 3 from rfl, Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

private theorem bit_test_ne_zero_iff {x : BitVec 64} {k : Nat} :
    ((x >>> k) &&& 1#64) ≠ 0#64 ↔ ((x >>> k) &&& 1#64) = 1#64 := by
  constructor
  · intro hne
    apply BitVec.eq_of_getLsbD_eq; intro b
    cases b with
    | zero =>
      simp only [BitVec.getLsbD_one]
      cases hv : ((x >>> k) &&& 1#64).getLsbD 0
      · exfalso; apply hne; apply BitVec.eq_of_getLsbD_eq; intro j
        cases j with
        | zero => intro _; exact hv
        | succ j' => simp [BitVec.getLsbD_and, BitVec.getLsbD_one]
      · simp
    | succ b' => simp [BitVec.getLsbD_and, BitVec.getLsbD_one]
  · intro h1; rw [h1]; decide

private theorem bit64_or_shl_test_self (mm : BitVec 64) {g : Nat} (hg : g < 64) :
    (((mm ||| (1#64 <<< g)) >>> g) &&& 1#64) = 1#64 := by
  apply BitVec.eq_of_getLsbD_eq; intro b hb
  cases b with
  | zero => simp [hg]
  | succ b' => simp [BitVec.getLsbD_and, BitVec.getLsbD_one]

private theorem bit64_or_shl_test_of_eq1 (mm : BitVec 64) {g g' : Nat}
    (h : ((mm >>> g') &&& 1#64) = 1#64) :
    (((mm ||| (1#64 <<< g)) >>> g') &&& 1#64) = 1#64 := by
  have hbit : mm.getLsbD g' = true := by
    have h0 := congrArg (fun v : BitVec 64 => v.getLsbD 0) h
    simpa [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight] using h0
  apply BitVec.eq_of_getLsbD_eq; intro b hb
  cases b with
  | zero => simp [BitVec.getLsbD_or, hbit]
  | succ b' => simp [BitVec.getLsbD_and, BitVec.getLsbD_one]

private theorem bit64_or_shl_test_ne (mm : BitVec 64) {g g' : Nat} (hne : g' ≠ g) :
    (((mm ||| (1#64 <<< g)) >>> g') &&& 1#64) = ((mm >>> g') &&& 1#64) := by
  apply BitVec.eq_of_getLsbD_eq; intro b hb
  cases b with
  | zero =>
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or,
      BitVec.getLsbD_shiftLeft, BitVec.getLsbD_one]
    by_cases hlt : g' < g
    · simp [hlt]
    · have hne0 : g' - g ≠ 0 := by omega
      simp [hlt, hne0]
  | succ b' => simp [BitVec.getLsbD_and, BitVec.getLsbD_one]

private theorem bv64_add1_toNat (x : BitVec 64) (h : x.toNat + 1 < 2 ^ 64) :
    (x + 1).toNat = x.toNat + 1 := by
  rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt h]

private theorem fcmp_gt_false_le {a b : BitVec 64}
    (ha : f64IsFinite a = true) (hb : f64IsFinite b = true)
    (hng : fcmpLeaf .gt .d a b = false) :
    f64ValRat a ≤ f64ValRat b := by
  have hnot : ¬(f64ValRat b < f64ValRat a) := fun hlt => by
    have ht := (fcmpLeaf_eq_rat_gt ha hb).mpr hlt
    rw [hng] at ht; cases ht
  grind

private theorem decodeL0C1Stack_congr {p stride : Nat}
    {a1 a2 : List (BitVec 8)} {m1 m2 : List (BitVec 64)} :
    ∀ k : Nat,
      (∀ r < k, ∀ j : Fin p, a1.getD (r * stride + j.val) 0#8 = a2.getD (r * stride + j.val) 0#8) →
      (∀ r < k, m1.getD r 0#64 = m2.getD r 0#64) →
      decodeL0C1Stack p stride a1 m1 k = decodeL0C1Stack p stride a2 m2 k
  | 0, _, _ => rfl
  | k + 1, ha, hm => by
    simp only [decodeL0C1Stack]
    congr 1
    · unfold decodeL0C1Node; congr 1
      · funext j; exact ha k (Nat.lt_succ_self k) j
      · exact hm k (Nat.lt_succ_self k)
    · exact decodeL0C1Stack_congr k (fun r hr => ha r (by omega)) (fun r hr => hm r (by omega))

private theorem i8_row_take_len {bs : List (BitVec 8)} {rows stride r : Nat}
    (hlen : bs.length = rows * stride) (hr : r < rows) :
    ((bs.drop (r * stride)).take stride).length = stride := by
  simp only [List.length_take, List.length_drop, hlen]
  have h1 : r * stride + stride = (r + 1) * stride := (Nat.succ_mul r stride).symm
  have h2 : (r + 1) * stride ≤ rows * stride := Nat.mul_le_mul_right stride hr
  omega

private theorem i8_row_take_getD {bs : List (BitVec 8)} {r stride j : Nat} (hj : j < stride) :
    ((bs.drop (r * stride)).take stride).getD j 0#8 = bs.getD (r * stride + j) 0#8 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take, List.getElem?_drop, hj, ↓reduceIte]

private theorem decodePool_len_eq {p : Nat} (pHiWs betaWs : List (BitVec 64)) (M : Nat) :
    (decodePool p pHiWs betaWs M).len = M := by
  simp [decodePool, TopMPool.len]

private theorem decodePool_pHi_eq {p : Nat} (pHiWs betaWs : List (BitVec 64)) {M a : Nat}
    (ha : a < M) :
    (decodePool p pHiWs betaWs M).pHi a = f64ValRat (pHiWs.getD a 0#64) := by
  simp [decodePool, TopMPool.pHi, List.getD_eq_getElem?_getD,
    List.getElem?_map, List.getElem?_range ha, decodePoolEntry]

/-- Monotonic node refinement relation from `ndA` to `ndB` across `l0c1_apply_screen_ops`:
preserves `FIXED0` and `FIXED1`, never creates new `UNDEC`, and preserves every active `MUST_PICK`
bit in `ndA.mm` together with backward containment of its coordinate set. -/
private def ScreenRefine {p : Nat} (ndA ndB : L0C1Node p) : Prop :=
  (∀ j : Fin p, ndA.raw j = 1#8 → ndB.raw j = 1#8) ∧
  (∀ j : Fin p, ndA.raw j = 2#8 → ndB.raw j = 2#8) ∧
  (∀ j : Fin p, ndB.raw j = 0#8 → ndA.raw j = 0#8) ∧
  (∀ g : Fin 64, bit64Test ndA.mm g.val = true →
    bit64Test ndB.mm g.val = true ∧
    ∀ j : Fin p, ndB.raw j = BitVec.ofNat 8 (3 + g.val) →
      ndA.raw j = BitVec.ofNat 8 (3 + g.val))

private theorem screenRefine_refl {p : Nat} (nd : L0C1Node p) : ScreenRefine nd nd :=
  ⟨fun _ h => h, fun _ h => h, fun _ h => h, fun _ hg => ⟨hg, fun _ h => h⟩⟩

private theorem screenRefine_trans {p : Nat} {a b c : L0C1Node p}
    (hab : ScreenRefine a b) (hbc : ScreenRefine b c) : ScreenRefine a c :=
  ⟨fun j h => hbc.1 j (hab.1 j h),
   fun j h => hbc.2.1 j (hab.2.1 j h),
   fun j h => hab.2.2.1 j (hbc.2.2.1 j h),
   fun g hg =>
     let ⟨hgb, hjb⟩ := hab.2.2.2 g hg
     let ⟨hgc, hjc⟩ := hbc.2.2.2 g hgb
     ⟨hgc, fun j hj => hjb j (hjc j hj)⟩⟩

private theorem screenRefine_consistent {p : Nat} {nd0 ndCur : L0C1Node p} {β : RVec p}
    (href : ScreenRefine nd0 ndCur) (hcons : L0C1NodeConsistent ndCur β) :
    L0C1NodeConsistent nd0 β :=
  ⟨fun j h1 => hcons.1 j (href.1 j h1),
   fun j h2 => hcons.2.1 j (href.2.1 j h2),
   fun g hg => by
     have hgt : bit64Test nd0.mm g.val = true := (bit64Test_eq_true _ _).mpr hg
     obtain ⟨hgCur, hjBack⟩ := href.2.2.2 g hgt
     obtain ⟨j, hjCur, hnz⟩ := hcons.2.2 g ((bit64Test_eq_true _ _).mp hgCur)
     exact ⟨j, hjBack j hjCur, hnz⟩⟩

private theorem screenRefine_cachedDualBound {P : UnifiedProb} {lam0 : RVec P.p}
    {nd0 ndCur : L0C1Node P.p} {fitBit : BitVec 64} {cjWs : List (BitVec 64)}
    (href : ScreenRefine nd0 ndCur) (hcb : CachedDualBound P lam0 nd0 fitBit cjWs) :
    CachedDualBound P lam0 ndCur fitBit cjWs :=
  cachedDualBound_mono_fix0 hcb href.1

/-- Build an `L0C1Node P.p` from the top row `topR` and `mm` word. -/
private def mkTopNode (p : Nat) (topR : List (BitVec 8)) (mm : BitVec 64) : L0C1Node p :=
  ⟨fun j => topR.getD j.val 0#8, mm⟩

/-- Rule 1 (`FIX0`) step preserving `L0C1PoolInv` and `ScreenRefine`. -/
private theorem apply_fix0_step {P : UnifiedProb} {lam0 : RVec P.p} {flags : BitVec 64}
    {nComps K M : Nat} {dmin tol : Rat} {compId : Fin P.p → Nat} {extra : RVec P.p → Prop}
    {pool : TopMPool P.p} {nd0 ndCur ndNew : L0C1Node P.p} {rest : List (L0C1Node P.p)}
    {poolPHiWs tfWs clgWs mmaxWs mcntWs cjWs tmpBetaWs : List (BitVec 64)}
    {fitBit muB dLoBit : BitVec 64}
    (hVal : L0C1ValidProb P lam0 flags nComps compId)
    (hMpos : 0 < M) (htol : 0 ≤ tol) (hmuNN : 0 ≤ f64ValRat muB)
    (hPoolFull : pool.len = M)
    (hPoolPhi : pool.pHi (M - 1) = f64ValRat (poolPHiWs.getD (M - 1) 0#64))
    (hwf0 : L0C1NodeWf flags compId nd0)
    (hCb0 : CachedDualBound P lam0 nd0 fitBit cjWs)
    (hEval0 : EvalCjTopPost P lam0 flags nComps K M compId nd0 poolPHiWs fitBit muB dLoBit
      tfWs clgWs mmaxWs mcntWs cjWs tmpBetaWs)
    (hInvCur : L0C1PoolInv P lam0 flags K dmin compId M pool tol (ndCur :: rest) [] extra)
    (hRef : ScreenRefine nd0 ndCur)
    (j0 : Fin P.p) (huCur : ndCur.raw j0 = 0#8)
    (hscr : f64ValRat (cjWs.getD j0.val 0#64) + f64ValRat (tfWs.getD 1 0#64) <
      lam0 j0 + f64ValRat muB)
    (hrawNew : ∀ j : Fin P.p, ndNew.raw j = if j = j0 then 1#8 else ndCur.raw j)
    (hmmNew : ndNew.mm = ndCur.mm) :
    L0C1PoolInv P lam0 flags K dmin compId M pool tol (ndNew :: rest) [] extra ∧
    ScreenRefine nd0 ndNew := by
  have hwfCur : L0C1NodeWf flags compId ndCur := hInvCur.2.1 ndCur List.mem_cons_self
  have hwfNew : L0C1NodeWf flags compId ndNew := by
    refine ⟨fun j => ?_, fun hcd g j1 j2 h1 h2 => ?_⟩
    · rw [hrawNew j, hmmNew]; by_cases hj : j = j0
      · simp [hj]
      · simp only [hj, ↓reduceIte]; exact hwfCur.1 j
    · rw [hrawNew j1] at h1; rw [hrawNew j2] at h2
      have hne1 : j1 ≠ j0 := fun h => by
        subst h; simp only [↓reduceIte] at h1; exact (bv8_3_add_ne g).2.1 h1.symm
      have hne2 : j2 ≠ j0 := fun h => by
        subst h; simp only [↓reduceIte] at h2; exact (bv8_3_add_ne g).2.1 h2.symm
      simp only [hne1, hne2, ↓reduceIte] at h1 h2
      exact hwfCur.2 hcd g j1 j2 h1 h2
  have hRefStep : ScreenRefine ndCur ndNew := by
    refine ⟨fun j h1 => ?_, fun j h2 => ?_, fun j h0 => ?_, fun g hg => ?_⟩
    · rw [hrawNew j]; by_cases hj : j = j0 <;> simp [hj, h1]
    · have hne : j ≠ j0 := fun h => by subst h; rw [huCur] at h2; cases h2
      rw [hrawNew j]; simp [hne, h2]
    · rw [hrawNew j] at h0; by_cases hj : j = j0
      · subst hj; simp at h0
      · simpa [hj] using h0
    · rw [hmmNew]; refine ⟨hg, fun j hj => ?_⟩
      rw [hrawNew j] at hj; by_cases hj0 : j = j0
      · subst hj0; simp only [↓reduceIte] at hj; exact False.elim ((bv8_3_add_ne g).2.1 hj.symm)
      · simpa [hj0] using hj
  refine ⟨l0c1_poolInv_screen_top_step hInvCur hPoolFull hMpos htol hwfNew
      (fun β hfeas hconsCur hU => ?_),
    screenRefine_trans hRef hRefStep⟩
  have hcons0 := screenRefine_consistent hRef hconsCur
  have hU' : unifiedL0Obj P lam0 β ≤ f64ValRat (poolPHiWs.getD (M - 1) 0#64) := by
    rwa [← hPoolPhi]
  have hbz := l0c1_eval_cj_fix0_sound hVal hwf0 hfeas hcons0 hCb0 hmuNN hEval0 hU'
    j0 (hRef.2.2.1 j0 huCur) hscr
  refine ⟨fun j h1 => ?_, fun j h2 => ?_, fun g hg => ?_⟩
  · rw [hrawNew j] at h1; by_cases hj : j = j0
    · subst hj; exact hbz
    · simp only [hj, ↓reduceIte] at h1; exact hconsCur.1 j h1
  · rw [hrawNew j] at h2; by_cases hj : j = j0
    · subst hj; simp at h2
    · simp only [hj, ↓reduceIte] at h2; exact hconsCur.2.1 j h2
  · rw [hmmNew] at hg
    obtain ⟨j, hj, hnz⟩ := hconsCur.2.2 g hg
    have hne : j ≠ j0 := fun h => by subst h; exact (bv8_3_add_ne g).1 (hj.symm.trans huCur)
    exact ⟨j, by rw [hrawNew j]; simp [hne, hj], hnz⟩

/-- Rule 2a (`FIX1` when `!COMP_DISTINCT`) step preserving `L0C1PoolInv` and `ScreenRefine`. -/
private theorem apply_fix1_noncd_step {P : UnifiedProb} {lam0 : RVec P.p} {flags : BitVec 64}
    {nComps K M : Nat} {dmin tol : Rat} {compId : Fin P.p → Nat} {extra : RVec P.p → Prop}
    {pool : TopMPool P.p} {nd0 ndCur ndNew : L0C1Node P.p} {rest : List (L0C1Node P.p)}
    {poolPHiWs tfWs clgWs mmaxWs mcntWs cjWs tmpBetaWs : List (BitVec 64)}
    {fitBit muB dLoBit : BitVec 64}
    (hncd : l0c1HasCompDist flags = false)
    (hMpos : 0 < M) (htol : 0 ≤ tol) (hmuNN : 0 ≤ f64ValRat muB)
    (hPoolFull : pool.len = M)
    (hPoolPhi : pool.pHi (M - 1) = f64ValRat (poolPHiWs.getD (M - 1) 0#64))
    (hwf0 : L0C1NodeWf flags compId nd0)
    (hCb0 : CachedDualBound P lam0 nd0 fitBit cjWs)
    (hEval0 : EvalCjTopPost P lam0 flags nComps K M compId nd0 poolPHiWs fitBit muB dLoBit
      tfWs clgWs mmaxWs mcntWs cjWs tmpBetaWs)
    (hInvCur : L0C1PoolInv P lam0 flags K dmin compId M pool tol (ndCur :: rest) [] extra)
    (hRef : ScreenRefine nd0 ndCur)
    (j0 : Fin P.p) (huCur : ndCur.raw j0 = 0#8)
    (hscr : f64ValRat (tfWs.getD 1 0#64) < f64ValRat (tmpBetaWs.getD j0.val 0#64))
    (hrawNew : ∀ j : Fin P.p, ndNew.raw j = if j = j0 then 2#8 else ndCur.raw j)
    (hmmNew : ndNew.mm = ndCur.mm) :
    L0C1PoolInv P lam0 flags K dmin compId M pool tol (ndNew :: rest) [] extra ∧
    ScreenRefine nd0 ndNew := by
  have hwfCur : L0C1NodeWf flags compId ndCur := hInvCur.2.1 ndCur List.mem_cons_self
  have hwfNew : L0C1NodeWf flags compId ndNew := by
    refine ⟨fun j => ?_, fun hcd _ _ _ _ _ => by rw [hncd] at hcd; cases hcd⟩
    rw [hrawNew j, hmmNew]; by_cases hj : j = j0
    · simp [hj]
    · simp only [hj, ↓reduceIte]; exact hwfCur.1 j
  have hRefStep : ScreenRefine ndCur ndNew := by
    refine ⟨fun j h1 => ?_, fun j h2 => ?_, fun j h0 => ?_, fun g hg => ?_⟩
    · have hne : j ≠ j0 := fun h => by subst h; rw [huCur] at h1; cases h1
      rw [hrawNew j]; simp [hne, h1]
    · rw [hrawNew j]; by_cases hj : j = j0 <;> simp [hj, h2]
    · rw [hrawNew j] at h0; by_cases hj : j = j0
      · subst hj; simp at h0
      · simpa [hj] using h0
    · rw [hmmNew]; refine ⟨hg, fun j hj => ?_⟩
      rw [hrawNew j] at hj; by_cases hj0 : j = j0
      · subst hj0; simp only [↓reduceIte] at hj; exact False.elim ((bv8_3_add_ne g).2.2 hj.symm)
      · simpa [hj0] using hj
  refine ⟨l0c1_poolInv_screen_top_step hInvCur hPoolFull hMpos htol hwfNew
      (fun β hfeas hconsCur hU => ?_),
    screenRefine_trans hRef hRefStep⟩
  have hcons0 := screenRefine_consistent hRef hconsCur
  have hU' : unifiedL0Obj P lam0 β ≤ f64ValRat (poolPHiWs.getD (M - 1) 0#64) := by
    rwa [← hPoolPhi]
  have hnz0 := l0c1_eval_cj_fix1_noncd_sound hncd hwf0 hfeas hcons0 hCb0 hmuNN hEval0 hU'
    j0 (hRef.2.2.1 j0 huCur) hscr
  refine ⟨fun j h1 => ?_, fun j h2 => ?_, fun g hg => ?_⟩
  · rw [hrawNew j] at h1; by_cases hj : j = j0
    · subst hj; simp at h1
    · simp only [hj, ↓reduceIte] at h1; exact hconsCur.1 j h1
  · rw [hrawNew j] at h2; by_cases hj : j = j0
    · subst hj; exact hnz0
    · simp only [hj, ↓reduceIte] at h2; exact hconsCur.2.1 j h2
  · rw [hmmNew] at hg
    obtain ⟨j, hj, hnz⟩ := hconsCur.2.2 g hg
    have hne : j ≠ j0 := fun h => by subst h; exact (bv8_3_add_ne g).1 (hj.symm.trans huCur)
    exact ⟨j, by rw [hrawNew j]; simp [hne, hj], hnz⟩

/-- Rule 2b (`FIX1` when `COMP_DISTINCT`) step preserving `L0C1PoolInv` and `ScreenRefine`. -/
private theorem apply_fix1_cd_step {P : UnifiedProb} {lam0 : RVec P.p} {flags : BitVec 64}
    {nComps K M : Nat} {dmin tol secHi : Rat} {compId : Fin P.p → Nat} {extra : RVec P.p → Prop}
    {pool : TopMPool P.p} {nd0 ndCur ndNew : L0C1Node P.p} {rest : List (L0C1Node P.p)}
    {poolPHiWs tfWs clgWs mmaxWs mcntWs cjWs tmpBetaWs : List (BitVec 64)}
    {fitBit muB dLoBit : BitVec 64}
    (hVal : L0C1ValidProb P lam0 flags nComps compId)
    (hcd : l0c1HasCompDist flags = true)
    (hMpos : 0 < M) (htol : 0 ≤ tol) (hmuNN : 0 ≤ f64ValRat muB)
    (hPoolFull : pool.len = M)
    (hPoolPhi : pool.pHi (M - 1) = f64ValRat (poolPHiWs.getD (M - 1) 0#64))
    (hwf0 : L0C1NodeWf flags compId nd0)
    (hCb0 : CachedDualBound P lam0 nd0 fitBit cjWs)
    (hEval0 : EvalCjTopPost P lam0 flags nComps K M compId nd0 poolPHiWs fitBit muB dLoBit
      tfWs clgWs mmaxWs mcntWs cjWs tmpBetaWs)
    (hInvCur : L0C1PoolInv P lam0 flags K dmin compId M pool tol (ndCur :: rest) [] extra)
    (hRef : ScreenRefine nd0 ndCur)
    (j0 : Fin P.p) (huCur : ndCur.raw j0 = 0#8)
    (hNoF1Mp : ∀ j : Fin P.p, compId j = compId j0 → ndCur.raw j = 0#8 ∨ ndCur.raw j = 1#8)
    (hSecNN : 0 ≤ secHi)
    (hSecGe : ∀ j : Fin P.p, j ≠ j0 → compId j = compId j0 → ndCur.raw j = 0#8 →
      f64ValRat (tmpBetaWs.getD j.val 0#64) ≤ secHi)
    (hscr : f64ValRat (tfWs.getD 1 0#64) < f64ValRat (tmpBetaWs.getD j0.val 0#64) - secHi)
    (hrawNew : ∀ j : Fin P.p, ndNew.raw j =
      if j = j0 then 2#8 else if compId j = compId j0 then 1#8 else ndCur.raw j)
    (hmmNew : ndNew.mm = ndCur.mm) :
    L0C1PoolInv P lam0 flags K dmin compId M pool tol (ndNew :: rest) [] extra ∧
    ScreenRefine nd0 ndNew := by
  have hwfCur : L0C1NodeWf flags compId ndCur := hInvCur.2.1 ndCur List.mem_cons_self
  have hwfNew : L0C1NodeWf flags compId ndNew := by
    refine ⟨fun j => ?_, fun hcd' g j1 j2 h1 h2 => ?_⟩
    · rw [hrawNew j, hmmNew]
      by_cases hj : j = j0
      · simp [hj]
      · simp only [hj, ↓reduceIte]
        by_cases hc : compId j = compId j0
        · simp [hc]
        · simp only [hc, ↓reduceIte]; exact hwfCur.1 j
    · have hback : ∀ j : Fin P.p, ndNew.raw j = BitVec.ofNat 8 (3 + g.val) →
          ndCur.raw j = BitVec.ofNat 8 (3 + g.val) := by
        intro j hj; rw [hrawNew j] at hj
        by_cases hjj : j = j0
        · subst hjj; simp only [↓reduceIte] at hj; exact False.elim ((bv8_3_add_ne g).2.2 hj.symm)
        · simp only [hjj, ↓reduceIte] at hj
          by_cases hc : compId j = compId j0
          · simp only [hc, ↓reduceIte] at hj; exact False.elim ((bv8_3_add_ne g).2.1 hj.symm)
          · simpa [hc] using hj
      exact hwfCur.2 hcd' g j1 j2 (hback j1 h1) (hback j2 h2)
  have hRefStep : ScreenRefine ndCur ndNew := by
    refine ⟨fun j h1 => ?_, fun j h2 => ?_, fun j h0 => ?_, fun g hg => ?_⟩
    · have hne : j ≠ j0 := fun h => by subst h; rw [huCur] at h1; cases h1
      rw [hrawNew j]; simp only [hne, ↓reduceIte]
      by_cases hc : compId j = compId j0 <;> simp [hc, h1]
    · have hne : j ≠ j0 := fun h => by subst h; rw [huCur] at h2; cases h2
      have hnc : compId j ≠ compId j0 := fun hc => by
        rcases hNoF1Mp j hc with h0 | h1
        · rw [h2] at h0; cases h0
        · rw [h2] at h1; cases h1
      rw [hrawNew j]; simp [hne, hnc, h2]
    · rw [hrawNew j] at h0
      by_cases hj : j = j0
      · subst hj; simp at h0
      · simp only [hj, ↓reduceIte] at h0
        by_cases hc : compId j = compId j0
        · simp [hc] at h0
        · simpa [hc] using h0
    · rw [hmmNew]; refine ⟨hg, fun j hj => ?_⟩
      rw [hrawNew j] at hj
      by_cases hjj : j = j0
      · subst hjj; simp only [↓reduceIte] at hj; exact False.elim ((bv8_3_add_ne g).2.2 hj.symm)
      · simp only [hjj, ↓reduceIte] at hj
        by_cases hc : compId j = compId j0
        · simp only [hc, ↓reduceIte] at hj; exact False.elim ((bv8_3_add_ne g).2.1 hj.symm)
        · simpa [hc] using hj
  refine ⟨l0c1_poolInv_screen_top_step hInvCur hPoolFull hMpos htol hwfNew
      (fun β hfeas hconsCur hU => ?_),
    screenRefine_trans hRef hRefStep⟩
  have hcons0 := screenRefine_consistent hRef hconsCur
  have hU' : unifiedL0Obj P lam0 β ≤ f64ValRat (poolPHiWs.getD (M - 1) 0#64) := by
    rwa [← hPoolPhi]
  obtain ⟨hnz0, hclZero⟩ := l0c1_eval_cj_fix1_cd_sound hVal hcd hwf0 hfeas hcons0 hconsCur
    hRef.2.2.1 hCb0 hmuNN hEval0 hU' j0 huCur hNoF1Mp hSecNN hSecGe hscr
  refine ⟨fun j h1 => ?_, fun j h2 => ?_, fun g hg => ?_⟩
  · rw [hrawNew j] at h1
    by_cases hj : j = j0
    · subst hj; simp at h1
    · simp only [hj, ↓reduceIte] at h1
      by_cases hc : compId j = compId j0
      · exact hclZero j hc hj
      · simp only [hc, ↓reduceIte] at h1; exact hconsCur.1 j h1
  · rw [hrawNew j] at h2
    by_cases hj : j = j0
    · subst hj; exact hnz0
    · simp only [hj, ↓reduceIte] at h2
      by_cases hc : compId j = compId j0
      · simp [hc] at h2
      · simp only [hc, ↓reduceIte] at h2; exact hconsCur.2.1 j h2
  · rw [hmmNew] at hg
    obtain ⟨j, hj, hnz⟩ := hconsCur.2.2 g hg
    have hne : j ≠ j0 := fun h => by subst h; exact (bv8_3_add_ne g).1 (hj.symm.trans huCur)
    have hnc : compId j ≠ compId j0 := fun hc => by
      rcases hNoF1Mp j hc with h0 | h1
      · exact (bv8_3_add_ne g).1 (hj.symm.trans h0)
      · exact (bv8_3_add_ne g).2.1 (hj.symm.trans h1)
    exact ⟨j, by rw [hrawNew j]; simp [hne, hnc, hj], hnz⟩

/-- Rule 3 (`MP_COMP` under `COMP_DISTINCT`) step preserving `L0C1PoolInv` and `ScreenRefine`. -/
private theorem apply_mp_comp_step {P : UnifiedProb} {lam0 : RVec P.p} {flags : BitVec 64}
    {nComps K M : Nat} {dmin tol : Rat} {compId : Fin P.p → Nat} {extra : RVec P.p → Prop}
    {pool : TopMPool P.p} {nd0 ndCur ndNew : L0C1Node P.p} {rest : List (L0C1Node P.p)}
    {poolPHiWs tfWs clgWs mmaxWs mcntWs cjWs tmpBetaWs : List (BitVec 64)}
    {fitBit muB dLoBit : BitVec 64}
    (hVal : L0C1ValidProb P lam0 flags nComps compId)
    (hcd : l0c1HasCompDist flags = true)
    (hMpos : 0 < M) (htol : 0 ≤ tol) (hmuNN : 0 ≤ f64ValRat muB)
    (hPoolFull : pool.len = M)
    (hPoolPhi : pool.pHi (M - 1) = f64ValRat (poolPHiWs.getD (M - 1) 0#64))
    (hwf0 : L0C1NodeWf flags compId nd0)
    (hCb0 : CachedDualBound P lam0 nd0 fitBit cjWs)
    (hEval0 : EvalCjTopPost P lam0 flags nComps K M compId nd0 poolPHiWs fitBit muB dLoBit
      tfWs clgWs mmaxWs mcntWs cjWs tmpBetaWs)
    (hInvCur : L0C1PoolInv P lam0 flags K dmin compId M pool tol (ndCur :: rest) [] extra)
    (hRef : ScreenRefine nd0 ndCur)
    (cid : Nat) (hcidLt : cid < nComps)
    (gF : Fin 64) (hgFree : ((ndCur.mm >>> gF.val) &&& 1#64) = 0#64)
    (hNoF1Mp : ∀ j : Fin P.p, compId j = cid → ndCur.raw j = 0#8 ∨ ndCur.raw j = 1#8)
    (hWit : ∃ j1 : Fin P.p, compId j1 = cid ∧ ndCur.raw j1 = 0#8 ∧
      f64ValRat (tfWs.getD 1 0#64) < f64ValRat (tmpBetaWs.getD j1.val 0#64))
    (hrawNew : ∀ j : Fin P.p, ndNew.raw j =
      if compId j = cid ∧ ndCur.raw j = 0#8 then BitVec.ofNat 8 (3 + gF.val) else ndCur.raw j)
    (hmmNew : ndNew.mm = ndCur.mm ||| (1#64 <<< gF.val)) :
    L0C1PoolInv P lam0 flags K dmin compId M pool tol (ndNew :: rest) [] extra ∧
    ScreenRefine nd0 ndNew := by
  have hwfCur : L0C1NodeWf flags compId ndCur := hInvCur.2.1 ndCur List.mem_cons_self
  have hNoOldG : ∀ j : Fin P.p, ndCur.raw j ≠ BitVec.ofNat 8 (3 + gF.val) := by
    intro j hj
    rcases hwfCur.1 j with h0 | h1 | h2 | ⟨g', hg', hbt⟩
    · exact (bv8_3_add_ne gF).1 (hj.symm.trans h0)
    · exact (bv8_3_add_ne gF).2.1 (hj.symm.trans h1)
    · exact (bv8_3_add_ne gF).2.2 (hj.symm.trans h2)
    · have heq := bv8_3_add_inj (hg'.symm.trans hj); subst heq
      rw [hgFree] at hbt; cases hbt
  have hwfNew : L0C1NodeWf flags compId ndNew := by
    refine ⟨fun j => ?_, fun hcd' g' j1 j2 h1 h2 => ?_⟩
    · rw [hrawNew j, hmmNew]
      by_cases hc : compId j = cid ∧ ndCur.raw j = 0#8
      · simp only [hc]
        exact Or.inr (Or.inr (Or.inr ⟨gF, rfl, bit64_or_shl_test_self ndCur.mm gF.isLt⟩))
      · simp only [hc]
        rcases hwfCur.1 j with h0 | h1 | h2 | ⟨g', hg', hbt⟩
        · exact Or.inl h0
        · exact Or.inr (Or.inl h1)
        · exact Or.inr (Or.inr (Or.inl h2))
        · exact Or.inr (Or.inr (Or.inr ⟨g', hg', bit64_or_shl_test_of_eq1 ndCur.mm hbt⟩))
    · by_cases hgg : g' = gF
      · subst hgg
        have hcomp : ∀ j : Fin P.p, ndNew.raw j = BitVec.ofNat 8 (3 + g'.val) → compId j = cid := by
          intro j hj; rw [hrawNew j] at hj
          by_cases hc : compId j = cid ∧ ndCur.raw j = 0#8
          · exact hc.1
          · simp only [hc] at hj; exact False.elim (hNoOldG j hj)
        exact (hcomp j1 h1).trans (hcomp j2 h2).symm
      · have hneTag : BitVec.ofNat 8 (3 + gF.val) ≠ BitVec.ofNat 8 (3 + g'.val) :=
          fun he => hgg (bv8_3_add_inj he).symm
        have hback : ∀ j : Fin P.p, ndNew.raw j = BitVec.ofNat 8 (3 + g'.val) →
            ndCur.raw j = BitVec.ofNat 8 (3 + g'.val) := by
          intro j hj; rw [hrawNew j] at hj
          by_cases hc : compId j = cid ∧ ndCur.raw j = 0#8
          · simp only [hc] at hj; exact False.elim (hneTag hj)
          · simpa [hc] using hj
        exact hwfCur.2 hcd' g' j1 j2 (hback j1 h1) (hback j2 h2)
  have hRefStep : ScreenRefine ndCur ndNew := by
    refine ⟨fun j h1 => ?_, fun j h2 => ?_, fun j h0 => ?_, fun g' hg' => ?_⟩
    · rw [hrawNew j]; simp [h1]
    · rw [hrawNew j]; simp [h2]
    · rw [hrawNew j] at h0
      by_cases hc : compId j = cid ∧ ndCur.raw j = 0#8
      · simp only [hc] at h0; exact False.elim ((bv8_3_add_ne gF).1 h0)
      · simpa [hc] using h0
    · rw [hmmNew]
      have hbt1 := (bit64Test_eq_true _ _).mp hg'
      have hneG : g' ≠ gF := fun h => by subst h; rw [hgFree] at hbt1; cases hbt1
      have hneTag : BitVec.ofNat 8 (3 + gF.val) ≠ BitVec.ofNat 8 (3 + g'.val) :=
        fun he => hneG (bv8_3_add_inj he).symm
      refine ⟨(bit64Test_eq_true _ _).mpr (bit64_or_shl_test_of_eq1 ndCur.mm hbt1), fun j hj => ?_⟩
      rw [hrawNew j] at hj
      by_cases hc : compId j = cid ∧ ndCur.raw j = 0#8
      · simp only [hc] at hj; exact False.elim (hneTag hj)
      · simpa [hc] using hj
  refine ⟨l0c1_poolInv_screen_top_step hInvCur hPoolFull hMpos htol hwfNew
      (fun β hfeas hconsCur hU => ?_),
    screenRefine_trans hRef hRefStep⟩
  have hcons0 := screenRefine_consistent hRef hconsCur
  have hU' : unifiedL0Obj P lam0 β ≤ f64ValRat (poolPHiWs.getD (M - 1) 0#64) := by
    rwa [← hPoolPhi]
  obtain ⟨jw, hcw, huw, hnzw⟩ := l0c1_eval_cj_mp_comp_sound hVal hcd hwf0 hfeas hcons0 hconsCur
    hRef.2.2.1 hCb0 hmuNN hEval0 hU' cid hcidLt hNoF1Mp hWit
  refine ⟨fun j h1 => ?_, fun j h2 => ?_, fun g' hg' => ?_⟩
  · rw [hrawNew j] at h1
    by_cases hc : compId j = cid ∧ ndCur.raw j = 0#8
    · simp only [hc] at h1; exact False.elim ((bv8_3_add_ne gF).2.1 h1)
    · simp only [hc, ↓reduceIte] at h1; exact hconsCur.1 j h1
  · rw [hrawNew j] at h2
    by_cases hc : compId j = cid ∧ ndCur.raw j = 0#8
    · simp only [hc] at h2; exact False.elim ((bv8_3_add_ne gF).2.2 h2)
    · simp only [hc, ↓reduceIte] at h2; exact hconsCur.2.1 j h2
  · rw [hmmNew] at hg'
    by_cases hgg : g' = gF
    · subst hgg
      exact ⟨jw, by rw [hrawNew jw]; simp [hcw, huw], hnzw⟩
    · have hneNat : g'.val ≠ gF.val := fun h => hgg (Fin.ext h)
      rw [bit64_or_shl_test_ne ndCur.mm hneNat] at hg'
      obtain ⟨j, hj, hnz⟩ := hconsCur.2.2 g' hg'
      have hne0 : ¬(compId j = cid ∧ ndCur.raw j = 0#8) :=
        fun h => (bv8_3_add_ne g').1 (hj.symm.trans h.2)
      exact ⟨j, by rw [hrawNew j, ite_eq_right hne0]; exact hj, hnz⟩

/-- Rule 4 (`MP_DOM0` under `COMP_DISTINCT`) step preserving `L0C1PoolInv` and `ScreenRefine`. -/
private theorem apply_mp_dom0_step {P : UnifiedProb} {lam0 : RVec P.p} {flags : BitVec 64}
    {nComps K M : Nat} {dmin tol : Rat} {compId : Fin P.p → Nat} {extra : RVec P.p → Prop}
    {pool : TopMPool P.p} {nd0 ndCur ndNew : L0C1Node P.p} {rest : List (L0C1Node P.p)}
    {poolPHiWs tfWs clgWs mmaxWs mcntWs cjWs tmpBetaWs : List (BitVec 64)}
    {fitBit muB dLoBit : BitVec 64}
    (hVal : L0C1ValidProb P lam0 flags nComps compId)
    (hcd : l0c1HasCompDist flags = true)
    (hMpos : 0 < M) (htol : 0 ≤ tol) (hmuNN : 0 ≤ f64ValRat muB)
    (hPoolFull : pool.len = M)
    (hPoolPhi : pool.pHi (M - 1) = f64ValRat (poolPHiWs.getD (M - 1) 0#64))
    (hwf0 : L0C1NodeWf flags compId nd0)
    (hCb0 : CachedDualBound P lam0 nd0 fitBit cjWs)
    (hEval0 : EvalCjTopPost P lam0 flags nComps K M compId nd0 poolPHiWs fitBit muB dLoBit
      tfWs clgWs mmaxWs mcntWs cjWs tmpBetaWs)
    (hInvCur : L0C1PoolInv P lam0 flags K dmin compId M pool tol (ndCur :: rest) [] extra)
    (hRef : ScreenRefine nd0 ndCur)
    (g0 : Fin 64) (hg0 : bit64Test nd0.mm g0.val = true)
    (j0 : Fin P.p) (hrawCur : ndCur.raw j0 = BitVec.ofNat 8 (3 + g0.val))
    (hscr : f64ValRat (tfWs.getD 1 0#64) <
      f64ValRat (mmaxWs.getD g0.val 0#64) - (f64ValRat (cjWs.getD j0.val 0#64) - lam0 j0))
    (hrawNew : ∀ j : Fin P.p, ndNew.raw j = if j = j0 then 1#8 else ndCur.raw j)
    (hmmNew : ndNew.mm = ndCur.mm) :
    L0C1PoolInv P lam0 flags K dmin compId M pool tol (ndNew :: rest) [] extra ∧
    ScreenRefine nd0 ndNew := by
  have hwfCur : L0C1NodeWf flags compId ndCur := hInvCur.2.1 ndCur List.mem_cons_self
  have hwfNew : L0C1NodeWf flags compId ndNew := by
    refine ⟨fun j => ?_, fun hcd' g j1 j2 h1 h2 => ?_⟩
    · rw [hrawNew j, hmmNew]; by_cases hj : j = j0
      · simp [hj]
      · simp only [hj, ↓reduceIte]; exact hwfCur.1 j
    · rw [hrawNew j1] at h1; rw [hrawNew j2] at h2
      have hne1 : j1 ≠ j0 := fun h => by
        subst h; simp only [↓reduceIte] at h1; exact (bv8_3_add_ne g).2.1 h1.symm
      have hne2 : j2 ≠ j0 := fun h => by
        subst h; simp only [↓reduceIte] at h2; exact (bv8_3_add_ne g).2.1 h2.symm
      simp only [hne1, hne2, ↓reduceIte] at h1 h2
      exact hwfCur.2 hcd' g j1 j2 h1 h2
  have hRefStep : ScreenRefine ndCur ndNew := by
    refine ⟨fun j h1 => ?_, fun j h2 => ?_, fun j h0 => ?_, fun g hg => ?_⟩
    · rw [hrawNew j]; by_cases hj : j = j0 <;> simp [hj, h1]
    · have hne : j ≠ j0 := fun h => by
        subst h; exact (bv8_3_add_ne g0).2.2 (hrawCur.symm.trans h2)
      rw [hrawNew j]; simp [hne, h2]
    · rw [hrawNew j] at h0; by_cases hj : j = j0
      · subst hj; simp at h0
      · simpa [hj] using h0
    · rw [hmmNew]; refine ⟨hg, fun j hj => ?_⟩
      rw [hrawNew j] at hj; by_cases hj0 : j = j0
      · subst hj0; simp only [↓reduceIte] at hj; exact False.elim ((bv8_3_add_ne g).2.1 hj.symm)
      · simpa [hj0] using hj
  refine ⟨l0c1_poolInv_screen_top_step hInvCur hPoolFull hMpos htol hwfNew
      (fun β hfeas hconsCur hU => ?_),
    screenRefine_trans hRef hRefStep⟩
  have hcons0 := screenRefine_consistent hRef hconsCur
  have hU' : unifiedL0Obj P lam0 β ≤ f64ValRat (poolPHiWs.getD (M - 1) 0#64) := by
    rwa [← hPoolPhi]
  have hraw0 : nd0.raw j0 = BitVec.ofNat 8 (3 + g0.val) := (hRef.2.2.2 g0 hg0).2 j0 hrawCur
  have hbz := l0c1_eval_cj_mp_dom0_sound hVal hcd hwf0 hfeas hcons0 hCb0 hmuNN hEval0 hU'
    g0 hg0 j0 hraw0 hscr
  refine ⟨fun j h1 => ?_, fun j h2 => ?_, fun g hg => ?_⟩
  · rw [hrawNew j] at h1; by_cases hj : j = j0
    · subst hj; exact hbz
    · simp only [hj, ↓reduceIte] at h1; exact hconsCur.1 j h1
  · rw [hrawNew j] at h2; by_cases hj : j = j0
    · subst hj; simp at h2
    · simp only [hj, ↓reduceIte] at h2; exact hconsCur.2.1 j h2
  · rw [hmmNew] at hg
    obtain ⟨j, hj, hnz⟩ := hconsCur.2.2 g hg
    have hne : j ≠ j0 := fun h => hnz (h ▸ hbz)
    exact ⟨j, by rw [hrawNew j]; simp [hne, hj], hnz⟩

/-! ## 2. Compact State & Buffer Split (FrameCalc-Only) -/

private def applyStShield (stPtr : BitVec 64) (st : BwenL0C1StateStruct) : Mem 64 → Prop :=
  Shield (array64 stPtr [st.cert.certified, st.cert.D_lo, st.cert.P_hi, st.cert.gap_hi] ⋆
    array64 (stPtr + 40#64) [st.cert.tmp_lo, st.cert.tmp_hi, st.pPoolPHi, st.pPoolBeta,
      st.pWork2n, st.pColNormHi, st.pColNormOk] ⋆
    array64 (stPtr + 112#64) [st.pTileAssign, st.pTileTheta] ⋆
    array64 (stPtr + 136#64) [st.pTileU64, st.pTileClG] ⋆
    array64 (stPtr + 192#64) [st.cardK, st.poolM, st.maxDepth] ⋆
    cell64 (stPtr + 224#64) st.nEvents ⋆
    cell64 (stPtr + 240#64) st.poolLen ⋆
    array64 (stPtr + 256#64) [st.tileCnt, st.curPos, st.leavesChecked, st.deltaMin,
      st.nCoeffHi, st.etaN, st.minDLo])

private abbrev applyStCells (stPtr : BitVec 64) (st : BwenL0C1StateStruct)
    (errC : BitVec 64) : Mem 64 → Prop :=
  cell64 (stPtr + 32#64) errC ⋆
  cell64 (stPtr + 96#64) st.pStackAssign ⋆ cell64 (stPtr + 104#64) st.pStackMm ⋆
  cell64 (stPtr + 128#64) st.pTileF64 ⋆
  cell64 (stPtr + 152#64) st.pTileMpMax ⋆ cell64 (stPtr + 160#64) st.pTileMpCnt ⋆
  cell64 (stPtr + 168#64) st.pCjBuf ⋆ cell64 (stPtr + 176#64) st.pTmpBeta ⋆
  cell64 (stPtr + 184#64) st.flags ⋆ cell64 (stPtr + 216#64) st.nComps ⋆
  cell64 (stPtr + 232#64) st.stride ⋆ cell64 (stPtr + 248#64) st.sp ⋆
  applyStShield stPtr st

fc_unfold applyStCells

private theorem array64_split_chunk (a : BitVec 64) (xs ys : List (BitVec 64))
    (k : BitVec 64) (hk : BitVec.ofNat 64 (8 * xs.length) = k) :
    array64 a (xs ++ ys) = (array64 a xs ⋆ array64 (a + k) ys) := by
  rw [array64_append, hk]

private theorem array64_split_chunk_off (p off off' : BitVec 64) (xs ys : List (BitVec 64))
    (h : off + BitVec.ofNat 64 (8 * xs.length) = off') :
    array64 (p + off) (xs ++ ys) = (array64 (p + off) xs ⋆ array64 (p + off') ys) := by
  rw [array64_append, BitVec.add_assoc, h]

private theorem array64_cons_off (p off off' x : BitVec 64) (xs : List (BitVec 64))
    (h : off + 8 = off') :
    array64 (p + off) (x :: xs) = (cell64 (p + off) x ⋆ array64 (p + off') xs) := by
  rw [array64_cons, BitVec.add_assoc, h]

private theorem l0c1StMem_split_apply (stPtr : BitVec 64) (st : BwenL0C1StateStruct) :
    BwenL0C1StateMem stPtr st = applyStCells stPtr st st.cert.err_code := by
  unfold BwenL0C1StateMem applyStCells applyStShield Shield
  rw [l0c1StList_eq]; unfold l0c1StList
  let a0 := [st.cert.certified, st.cert.D_lo, st.cert.P_hi, st.cert.gap_hi]
  let a2 := [st.cert.tmp_lo, st.cert.tmp_hi, st.pPoolPHi, st.pPoolBeta,
    st.pWork2n, st.pColNormHi, st.pColNormOk]
  let a5 := [st.pTileAssign, st.pTileTheta]
  let a7 := [st.pTileU64, st.pTileClG]
  let a13 := [st.cardK, st.poolM, st.maxDepth]
  let a19 := [st.tileCnt, st.curPos, st.leavesChecked, st.deltaMin,
    st.nCoeffHi, st.etaN, st.minDLo]
  let s1 := st.cert.err_code :: (a2 ++ st.pStackAssign :: st.pStackMm :: (a5 ++
    st.pTileF64 :: (a7 ++ st.pTileMpMax :: st.pTileMpCnt :: st.pCjBuf :: st.pTmpBeta ::
    st.flags :: (a13 ++ st.nComps :: st.nEvents :: st.stride :: st.poolLen :: st.sp :: a19))))
  change array64 stPtr (a0 ++ s1) = _
  rw [array64_split_chunk stPtr a0 s1 32#64 rfl]
  dsimp only [s1]
  rw [array64_cons_off stPtr 32#64 40#64 _ _ rfl,
    array64_split_chunk_off stPtr 40#64 96#64 a2 _ rfl,
    array64_cons_off stPtr 96#64 104#64 _ _ rfl,
    array64_cons_off stPtr 104#64 112#64 _ _ rfl,
    array64_split_chunk_off stPtr 112#64 128#64 a5 _ rfl,
    array64_cons_off stPtr 128#64 136#64 _ _ rfl,
    array64_split_chunk_off stPtr 136#64 152#64 a7 _ rfl,
    array64_cons_off stPtr 152#64 160#64 _ _ rfl,
    array64_cons_off stPtr 160#64 168#64 _ _ rfl,
    array64_cons_off stPtr 168#64 176#64 _ _ rfl,
    array64_cons_off stPtr 176#64 184#64 _ _ rfl,
    array64_cons_off stPtr 184#64 192#64 _ _ rfl,
    array64_split_chunk_off stPtr 192#64 216#64 a13 _ rfl,
    array64_cons_off stPtr 216#64 224#64 _ _ rfl,
    array64_cons_off stPtr 224#64 232#64 _ _ rfl,
    array64_cons_off stPtr 232#64 240#64 _ _ rfl,
    array64_cons_off stPtr 240#64 248#64 _ _ rfl,
    array64_cons_off stPtr 248#64 256#64 _ _ rfl]
  funext m; exact propext ⟨fun hm => by framecalc, fun hm => by framecalc⟩

private theorem l0c1StMem_join_apply (stPtr : BitVec 64) (st : BwenL0C1StateStruct)
    (errC : BitVec 64) :
    applyStCells stPtr st errC =
      BwenL0C1StateMem stPtr { st with cert := { st.cert with err_code := errC } } :=
  (l0c1StMem_split_apply stPtr { st with cert := { st.cert with err_code := errC } }).symm

/-- Shielded static state cells & read-only buffers unused inside the main `r < n_fix` loop. -/
private def applyLoopSh (stPtr : BitVec 64) (st0 : BwenL0C1StateStruct)
    (sb0 : L0C1Bufs) (RsaRest : Mem 64 → Prop) : Mem 64 → Prop :=
  Shield (cell64 (stPtr + 96#64) st0.pStackAssign ⋆
    cell64 (stPtr + 128#64) st0.pTileF64 ⋆
    cell64 (stPtr + 184#64) st0.flags ⋆
    cell64 (stPtr + 232#64) st0.stride ⋆
    applyStShield stPtr st0 ⋆
    array64 st0.pPoolPHi sb0.poolPHiWs ⋆ array64 st0.pPoolBeta sb0.poolBetaWs ⋆
    array64 st0.pWork2n sb0.w2nWs ⋆ array64 st0.pColNormHi sb0.colNormHiWs ⋆
    array (t := i8) st0.pColNormOk sb0.colNormOkBs ⋆ RsaRest ⋆
    array (t := i8) st0.pTileAssign sb0.tileAssignBs ⋆
    array64 st0.pTileTheta sb0.tileThetaWs ⋆ array64 st0.pTileF64 sb0.tileF64Ws ⋆
    array64 st0.pTileU64 sb0.tileU64Ws ⋆ array64 st0.pTileClG sb0.tileClGWs)

/-- Active memory footprint inside the `r < n_fix` loop. -/
private abbrev applyLoopMem (stPtr topPtr : BitVec 64) (st0 : BwenL0C1StateStruct)
    (sb0 : L0C1Bufs) (errC : BitVec 64) (topR : List (BitVec 8))
    (mmWs : List (BitVec 64)) (RsaRest R : Mem 64 → Prop) : Mem 64 → Prop :=
  cell64 (stPtr + 32#64) errC ⋆
  cell64 (stPtr + 104#64) st0.pStackMm ⋆
  cell64 (stPtr + 152#64) st0.pTileMpMax ⋆
  cell64 (stPtr + 160#64) st0.pTileMpCnt ⋆
  cell64 (stPtr + 168#64) st0.pCjBuf ⋆
  cell64 (stPtr + 176#64) st0.pTmpBeta ⋆
  cell64 (stPtr + 216#64) st0.nComps ⋆
  cell64 (stPtr + 248#64) st0.sp ⋆
  array (t := i8) topPtr topR ⋆
  array64 st0.pStackMm mmWs ⋆
  array64 st0.pTileMpMax sb0.tileMpMaxWs ⋆
  array64 st0.pTileMpCnt sb0.tileMpCntWs ⋆
  array64 st0.pCjBuf sb0.cjWs ⋆
  array64 st0.pTmpBeta sb0.tmpBetaWs ⋆
  applyLoopSh stPtr st0 sb0 RsaRest ⋆ R

fc_unfold applyLoopMem

private theorem applyLoopRo_lift {stPtr topPtr lam0Ptr compPtr fixIdxPtr : BitVec 64}
    {st0 : BwenL0C1StateStruct} {sb0 : L0C1Bufs} {lam0Ws compWs fixWs : List (BitVec 64)}
    {topR : List (BitVec 8)} {mmWs : List (BitVec 64)}
    {RsaRest R : Mem 64 → Prop} {mR : Mem 64}
    (hmR : applyLoopMem stPtr topPtr st0 sb0 st0.cert.err_code topR mmWs RsaRest R mR)
    (hRo : L0C1CertRo st0.flags lam0Ptr compPtr fixIdxPtr lam0Ws compWs fixWs R) :
    (∃ Rl, (array64 lam0Ptr lam0Ws ⋆ Rl) mR) ∧
    (l0c1HasCompDist st0.flags = true → ∃ Rc, (array64 compPtr compWs ⋆ Rc) mR) ∧
    (∃ Rw, (array64 fixIdxPtr fixWs ⋆ Rw) mR) :=
  certRo_lift (m := mR)
    (P := cell64 (stPtr + 32#64) st0.cert.err_code ⋆ cell64 (stPtr + 104#64) st0.pStackMm ⋆
      cell64 (stPtr + 152#64) st0.pTileMpMax ⋆ cell64 (stPtr + 160#64) st0.pTileMpCnt ⋆
      cell64 (stPtr + 168#64) st0.pCjBuf ⋆ cell64 (stPtr + 176#64) st0.pTmpBeta ⋆
      cell64 (stPtr + 216#64) st0.nComps ⋆ cell64 (stPtr + 248#64) st0.sp ⋆
      array (t := i8) topPtr topR ⋆ array64 st0.pStackMm mmWs ⋆
      array64 st0.pTileMpMax sb0.tileMpMaxWs ⋆ array64 st0.pTileMpCnt sb0.tileMpCntWs ⋆
      array64 st0.pCjBuf sb0.cjWs ⋆ array64 st0.pTmpBeta sb0.tmpBetaWs ⋆
      applyLoopSh stPtr st0 sb0 RsaRest)
    (by framecalc using hmR) hRo

/-! ## 3. Branch Sub-ASTs & Modular WP Proofs (`FIX0`, `FIX1`, `MP_COMP`, `MP_DOM0`) -/

private c0_subexpr! fix0Sub from l0c1_apply_screen_ops_body at
  [to_loop 1, body 0, to_jnz 1, jnzT, to_group 1, entry, to_jnz 1, jnzT]

private c0_subexpr! fix1Sub from l0c1_apply_screen_ops_body at
  [to_loop 1, body 0, to_jnz 1, jnzT, to_group 1, entry, to_jnz 1, jnzF,
   to_group 1, entry, to_jnz 1, jnzT]

private c0_subexpr! mpCompSub from l0c1_apply_screen_ops_body at
  [to_loop 1, body 0, to_jnz 1, jnzT, to_group 1, entry, to_jnz 1, jnzF,
   to_group 1, entry, to_jnz 1, jnzF, to_group 1, entry, to_jnz 1, jnzT, to_group 1]

private c0_subexpr! mpDom0Sub from l0c1_apply_screen_ops_body at
  [to_loop 1, body 0, to_jnz 1, jnzT, to_group 1, entry, to_jnz 1, jnzF,
   to_group 1, entry, to_jnz 1, jnzF, to_group 1, entry, to_jnz 1, jnzF,
   to_jnz 1, jnzT]

/-- Branch 0 (`kind == 0`, `L0C1_SCR_KIND_FIX0`): verify `cj[arg] + gap_hi < lam0[arg] + mu` and
set `top[arg] = 1`. -/
private theorem fix0_branch_wp {Γ : Env} {Q : Post [.bool]} {X : XPost} {Jif : Cont [i64]}
    (hAddLo : Γ.Has "f64_add_lo" f64AddLoSpec)
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    {pBV lam0Ptr compPtr fixIdxPtr stPtr topPtr mmBV argBV : BitVec 64}
    {P : UnifiedProb} {lam0Ws compWs fixWs : List (BitVec 64)}
    {st0 : BwenL0C1StateStruct} {sb0 : L0C1Bufs} {tol : Rat} {extra : RVec P.p → Prop}
    {topR : List (BitVec 8)} {mmWs : List (BitVec 64)}
    {RsaRest R : Mem 64 → Prop} {mR : Mem 64}
    (hRo : L0C1CertRo st0.flags lam0Ptr compPtr fixIdxPtr lam0Ws compWs fixWs R)
    (hpEq : pBV.toNat = P.p) (hStrGeP : P.p ≤ bwenAlign8 P.p)
    (hlam0L : lam0Ws.length = P.p) (hcjL : sb0.cjWs.length = P.p)
    (hM1 : 1 ≤ st0.poolM.toNat) (hplEq : st0.poolLen = st0.poolM)
    (htolNN : 0 ≤ tol) (hmuNN : 0 ≤ f64ValRat (sb0.tileF64Ws.getD 2 0#64))
    (hVal : L0C1ValidProb P (fun k => f64ValRat (lam0Ws.getD k.val 0#64)) st0.flags
      st0.nComps.toNat
      (fun k => if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0))
    (hwf0 : L0C1NodeWf st0.flags
      (fun k => if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0)
      (decodeL0C1Node P.p (bwenAlign8 P.p) sb0.stackAssignBs sb0.stackMmWs (st0.sp.toNat - 1)))
    (hCb0 : CachedDualBound P (fun k => f64ValRat (lam0Ws.getD k.val 0#64))
      (decodeL0C1Node P.p (bwenAlign8 P.p) sb0.stackAssignBs sb0.stackMmWs (st0.sp.toNat - 1))
      (sb0.tileF64Ws.getD 0 0#64) sb0.cjWs)
    (hEval0 : EvalCjTopPost P (fun k => f64ValRat (lam0Ws.getD k.val 0#64)) st0.flags
      st0.nComps.toNat st0.cardK.toNat st0.poolM.toNat
      (fun k => if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0)
      (decodeL0C1Node P.p (bwenAlign8 P.p) sb0.stackAssignBs sb0.stackMmWs (st0.sp.toNat - 1))
      sb0.poolPHiWs (sb0.tileF64Ws.getD 0 0#64) (sb0.tileF64Ws.getD 2 0#64) st0.cert.D_lo
      sb0.tileF64Ws sb0.tileClGWs sb0.tileMpMaxWs sb0.tileMpCntWs sb0.cjWs sb0.tmpBetaWs)
    (htopRL : topR.length = bwenAlign8 P.p) (hmmWsL : mmWs.length = st0.maxDepth.toNat)
    (hmmTop : mmWs.getD (st0.sp.toNat - 1) 0#64 = mmBV)
    (hmmRest : ∀ k < st0.sp.toNat - 1, mmWs.getD k 0#64 = sb0.stackMmWs.getD k 0#64)
    (hInvCur : L0C1PoolInv P (fun k => f64ValRat (lam0Ws.getD k.val 0#64)) st0.flags
      st0.cardK.toNat (f64ValRat st0.deltaMin)
      (fun k => if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0)
      st0.poolM.toNat (decodePool P.p sb0.poolPHiWs sb0.poolBetaWs st0.poolLen.toNat) tol
      (mkTopNode P.p topR mmBV ::
        decodeL0C1Stack P.p (bwenAlign8 P.p) sb0.stackAssignBs sb0.stackMmWs (st0.sp.toNat - 1))
        [] extra)
    (hRef : ScreenRefine
      (decodeL0C1Node P.p (bwenAlign8 P.p) sb0.stackAssignBs sb0.stackMmWs (st0.sp.toNat - 1))
      (mkTopNode P.p topR mmBV))
    (hmR : applyLoopMem stPtr topPtr st0 sb0 st0.cert.err_code topR mmWs RsaRest R mR)
    (hErr : ∀ (top' : List (BitVec 8)) (mmWs' : List (BitVec 64)) (m' : Mem 64),
      top'.length = bwenAlign8 P.p → mmWs'.length = st0.maxDepth.toNat →
      applyLoopMem stPtr topPtr st0 sb0 8#64 top' mmWs' RsaRest R m' → Q (false, ()) m')
    (hCont : ∀ (mm' : BitVec 64) (top' : List (BitVec 8)) (mmWs' : List (BitVec 64)) (m' : Mem 64),
      applyLoopMem stPtr topPtr st0 sb0 st0.cert.err_code top' mmWs' RsaRest R m' →
      top'.length = bwenAlign8 P.p → mmWs'.length = st0.maxDepth.toNat →
      mmWs'.getD (st0.sp.toNat - 1) 0#64 = mm' →
      (∀ k < st0.sp.toNat - 1, mmWs'.getD k 0#64 = sb0.stackMmWs.getD k 0#64) →
      L0C1PoolInv P (fun k => f64ValRat (lam0Ws.getD k.val 0#64)) st0.flags
        st0.cardK.toNat (f64ValRat st0.deltaMin)
        (fun k => if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0)
        st0.poolM.toNat (decodePool P.p sb0.poolPHiWs sb0.poolBetaWs st0.poolLen.toNat) tol
        (mkTopNode P.p top' mm' ::
          decodeL0C1Stack P.p (bwenAlign8 P.p) sb0.stackAssignBs sb0.stackMmWs (st0.sp.toNat - 1))
        [] extra →
      ScreenRefine
        (decodeL0C1Node P.p (bwenAlign8 P.p) sb0.stackAssignBs sb0.stackMmWs (st0.sp.toNat - 1))
        (mkTopNode P.p top' mm') →
      Jif (mm', ()) m') :
    wp Γ Q X (fix0Sub pBV lam0Ptr stPtr topPtr (sb0.tileF64Ws.getD 1 0#64)
      (sb0.tileF64Ws.getD 2 0#64) mmBV argBV (Jif, ())) mR := by
  unfold fix0Sub
  have hRoM := certRo_lift (m := mR)
    (P := cell64 (stPtr + 32#64) st0.cert.err_code ⋆ cell64 (stPtr + 104#64) st0.pStackMm ⋆
      cell64 (stPtr + 152#64) st0.pTileMpMax ⋆ cell64 (stPtr + 160#64) st0.pTileMpCnt ⋆
      cell64 (stPtr + 168#64) st0.pCjBuf ⋆ cell64 (stPtr + 176#64) st0.pTmpBeta ⋆
      cell64 (stPtr + 216#64) st0.nComps ⋆ cell64 (stPtr + 248#64) st0.sp ⋆
      array (t := i8) topPtr topR ⋆ array64 st0.pStackMm mmWs ⋆
      array64 st0.pTileMpMax sb0.tileMpMaxWs ⋆ array64 st0.pTileMpCnt sb0.tileMpCntWs ⋆
      array64 st0.pCjBuf sb0.cjWs ⋆ array64 st0.pTmpBeta sb0.tmpBetaWs ⋆
      applyLoopSh stPtr st0 sb0 RsaRest)
    (by framecalc using hmR) hRo
  obtain ⟨⟨Rl, hRl⟩, _, _⟩ := hRoM
  sym =>
    fstep; ftactic =>
      have hJe1 : J () mR := by
        apply hJ () mR; sym => fsteps_nogrp; tactic =>
          exact hErr topR mmWs _ htopRL hmmWsL (by framecalc)
      clear hJ
      sym =>
        fsteps_nogrp
        fcall hAddHi; rename_i sumHi hSumHi
        fsteps_nogrp
        fcall hAddLo; rename_i thrLo hThrLo
        fstep; ftactic =>
          have hJe2 : J () mR := by
            apply hJ () mR; sym => fsteps_nogrp; tactic =>
              exact hErr topR mmWs _ htopRL hmmWsL (by framecalc)
          clear hJ
          sym =>
            fsteps_nogrp
            tactic =>
              have hargLt : argBV.toNat < P.p := by omega
              let j0 : Fin P.p := ⟨argBV.toNat, hargLt⟩
              have htop0 : (mkTopNode P.p topR mmBV).raw j0 = 0#8 := by
                dsimp only [mkTopNode]
                rw [← getElem_eq_getD topR 0#8 (by omega) rfl]
                exact bv8_eq_of_setWidth32_eq (b := 0#8) (by assumption)
              have hSumF : f64IsFinite sumHi = true :=
                (f64IsFinite_iff_expMask sumHi).mpr (by assumption)
              have hThrF : f64IsFinite thrLo = true :=
                (f64IsFinite_iff_expMask thrLo).mpr (by assumption)
              have hSumLt : f64ValRat sumHi < f64ValRat thrLo :=
                (fcmpLeaf_eq_rat_lt hSumF hThrF).mp (by assumption)
              have hSumGe := (hSumHi hSumF).2.2
              have hThrLe := (hThrLo hThrF).2.2
              rw [getElem_eq_getD sb0.cjWs 0#64 (by omega) rfl] at hSumGe
              rw [getElem_eq_getD lam0Ws 0#64 (by omega) rfl] at hThrLe
              have hPoolFull : (decodePool P.p sb0.poolPHiWs sb0.poolBetaWs
                  st0.poolLen.toNat).len = st0.poolM.toNat := by
                rw [hplEq, decodePool_len_eq]
              have hPoolPhi : (decodePool P.p sb0.poolPHiWs sb0.poolBetaWs
                  st0.poolLen.toNat).pHi (st0.poolM.toNat - 1) =
                  f64ValRat (sb0.poolPHiWs.getD (st0.poolM.toNat - 1) 0#64) := by
                rw [hplEq]; exact decodePool_pHi_eq _ _ (by omega)
              let topNew := topR.set argBV.toNat 1#8
              have hStep := apply_fix0_step hVal (by omega) htolNN hmuNN hPoolFull hPoolPhi
                hwf0 hCb0 hEval0 hInvCur hRef j0 htop0 (by grind)
                (ndNew := mkTopNode P.p topNew mmBV)
                (fun k => by
                  dsimp only [mkTopNode, topNew]
                  rw [list_set_getD_eq _ _ _ _ _ (by omega)]
                  by_cases hk : k = j0
                  · subst hk; simp [j0]
                  · have hne : k.val ≠ argBV.toNat := fun h => hk (Fin.ext h)
                    simp [hk, hne])
                rfl
              exact hCont mmBV topNew mmWs _ (by framecalc) (by simp [topNew, htopRL])
                hmmWsL hmmTop hmmRest hStep.1 hStep.2

/-- Branch 3 (`kind == 3`, `L0C1_SCR_KIND_MP_DOM0`): verify `mp_max[g] - (cj[arg] - lam0[arg]) >
gap_hi` on pre-existing `mm0` group `g`, and set `top[arg] = 1`. -/
private theorem mp_dom0_branch_wp {Γ : Env} {Q : Post [.bool]} {X : XPost} {Jif : Cont [i64]}
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec)
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiPosSpec)
    {pBV lam0Ptr compPtr fixIdxPtr stPtr topPtr mm0BV mmBV argBV : BitVec 64}
    {compDB : Bool}
    {P : UnifiedProb} {lam0Ws compWs fixWs : List (BitVec 64)}
    {st0 : BwenL0C1StateStruct} {sb0 : L0C1Bufs} {tol : Rat} {extra : RVec P.p → Prop}
    {topR : List (BitVec 8)} {mmWs : List (BitVec 64)}
    {RsaRest R : Mem 64 → Prop} {mR : Mem 64}
    (hRo : L0C1CertRo st0.flags lam0Ptr compPtr fixIdxPtr lam0Ws compWs fixWs R)
    (hpEq : pBV.toNat = P.p) (hStrGeP : P.p ≤ bwenAlign8 P.p)
    (hlam0L : lam0Ws.length = P.p) (hcjL : sb0.cjWs.length = P.p)
    (hmmaxL : sb0.tileMpMaxWs.length = l0c1TileB * 64)
    (hmcntL : sb0.tileMpCntWs.length = l0c1TileB * 64)
    (hM1 : 1 ≤ st0.poolM.toNat) (hplEq : st0.poolLen = st0.poolM)
    (htolNN : 0 ≤ tol) (hmuNN : 0 ≤ f64ValRat (sb0.tileF64Ws.getD 2 0#64))
    (hCompDEq : compDB = l0c1HasCompDist st0.flags)
    (hmm0Eq : mm0BV = sb0.stackMmWs.getD (st0.sp.toNat - 1) 0#64)
    (hVal : L0C1ValidProb P (fun k => f64ValRat (lam0Ws.getD k.val 0#64)) st0.flags
      st0.nComps.toNat
      (fun k => if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0))
    (hwf0 : L0C1NodeWf st0.flags
      (fun k => if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0)
      (decodeL0C1Node P.p (bwenAlign8 P.p) sb0.stackAssignBs sb0.stackMmWs (st0.sp.toNat - 1)))
    (hCb0 : CachedDualBound P (fun k => f64ValRat (lam0Ws.getD k.val 0#64))
      (decodeL0C1Node P.p (bwenAlign8 P.p) sb0.stackAssignBs sb0.stackMmWs (st0.sp.toNat - 1))
      (sb0.tileF64Ws.getD 0 0#64) sb0.cjWs)
    (hEval0 : EvalCjTopPost P (fun k => f64ValRat (lam0Ws.getD k.val 0#64)) st0.flags
      st0.nComps.toNat st0.cardK.toNat st0.poolM.toNat
      (fun k => if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0)
      (decodeL0C1Node P.p (bwenAlign8 P.p) sb0.stackAssignBs sb0.stackMmWs (st0.sp.toNat - 1))
      sb0.poolPHiWs (sb0.tileF64Ws.getD 0 0#64) (sb0.tileF64Ws.getD 2 0#64) st0.cert.D_lo
      sb0.tileF64Ws sb0.tileClGWs sb0.tileMpMaxWs sb0.tileMpCntWs sb0.cjWs sb0.tmpBetaWs)
    (htopRL : topR.length = bwenAlign8 P.p) (hmmWsL : mmWs.length = st0.maxDepth.toNat)
    (hmmTop : mmWs.getD (st0.sp.toNat - 1) 0#64 = mmBV)
    (hmmRest : ∀ k < st0.sp.toNat - 1, mmWs.getD k 0#64 = sb0.stackMmWs.getD k 0#64)
    (hInvCur : L0C1PoolInv P (fun k => f64ValRat (lam0Ws.getD k.val 0#64)) st0.flags
      st0.cardK.toNat (f64ValRat st0.deltaMin)
      (fun k => if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0)
      st0.poolM.toNat (decodePool P.p sb0.poolPHiWs sb0.poolBetaWs st0.poolLen.toNat) tol
      (mkTopNode P.p topR mmBV ::
        decodeL0C1Stack P.p (bwenAlign8 P.p) sb0.stackAssignBs sb0.stackMmWs (st0.sp.toNat - 1))
        [] extra)
    (hRef : ScreenRefine
      (decodeL0C1Node P.p (bwenAlign8 P.p) sb0.stackAssignBs sb0.stackMmWs (st0.sp.toNat - 1))
      (mkTopNode P.p topR mmBV))
    (hmR : applyLoopMem stPtr topPtr st0 sb0 st0.cert.err_code topR mmWs RsaRest R mR)
    (hErr : ∀ (top' : List (BitVec 8)) (mmWs' : List (BitVec 64)) (m' : Mem 64),
      top'.length = bwenAlign8 P.p → mmWs'.length = st0.maxDepth.toNat →
      applyLoopMem stPtr topPtr st0 sb0 8#64 top' mmWs' RsaRest R m' → Q (false, ()) m')
    (hCont : ∀ (mm' : BitVec 64) (top' : List (BitVec 8)) (mmWs' : List (BitVec 64)) (m' : Mem 64),
      applyLoopMem stPtr topPtr st0 sb0 st0.cert.err_code top' mmWs' RsaRest R m' →
      top'.length = bwenAlign8 P.p → mmWs'.length = st0.maxDepth.toNat →
      mmWs'.getD (st0.sp.toNat - 1) 0#64 = mm' →
      (∀ k < st0.sp.toNat - 1, mmWs'.getD k 0#64 = sb0.stackMmWs.getD k 0#64) →
      L0C1PoolInv P (fun k => f64ValRat (lam0Ws.getD k.val 0#64)) st0.flags
        st0.cardK.toNat (f64ValRat st0.deltaMin)
        (fun k => if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0)
        st0.poolM.toNat (decodePool P.p sb0.poolPHiWs sb0.poolBetaWs st0.poolLen.toNat) tol
        (mkTopNode P.p top' mm' ::
          decodeL0C1Stack P.p (bwenAlign8 P.p) sb0.stackAssignBs sb0.stackMmWs (st0.sp.toNat - 1))
        [] extra →
      ScreenRefine
        (decodeL0C1Node P.p (bwenAlign8 P.p) sb0.stackAssignBs sb0.stackMmWs (st0.sp.toNat - 1))
        (mkTopNode P.p top' mm') →
      Jif (mm', ()) m') :
    wp Γ Q X (mpDom0Sub pBV lam0Ptr stPtr topPtr mm0BV compDB (sb0.tileF64Ws.getD 1 0#64)
      mmBV argBV (Jif, ())) mR := by
  unfold mpDom0Sub
  have hSubHi' := has_f64SubHi_of_pos hSubHi
  have hTileB : l0c1TileB = 16 := rfl
  have hRoM := certRo_lift (m := mR)
    (P := cell64 (stPtr + 32#64) st0.cert.err_code ⋆ cell64 (stPtr + 104#64) st0.pStackMm ⋆
      cell64 (stPtr + 152#64) st0.pTileMpMax ⋆ cell64 (stPtr + 160#64) st0.pTileMpCnt ⋆
      cell64 (stPtr + 168#64) st0.pCjBuf ⋆ cell64 (stPtr + 176#64) st0.pTmpBeta ⋆
      cell64 (stPtr + 216#64) st0.nComps ⋆ cell64 (stPtr + 248#64) st0.sp ⋆
      array (t := i8) topPtr topR ⋆ array64 st0.pStackMm mmWs ⋆
      array64 st0.pTileMpMax sb0.tileMpMaxWs ⋆ array64 st0.pTileMpCnt sb0.tileMpCntWs ⋆
      array64 st0.pCjBuf sb0.cjWs ⋆ array64 st0.pTmpBeta sb0.tmpBetaWs ⋆
      applyLoopSh stPtr st0 sb0 RsaRest)
    (by framecalc using hmR) hRo
  obtain ⟨⟨Rl, hRl⟩, _, _⟩ := hRoM
  sym =>
    fstep; ftactic =>
      have hJe1 : J () mR := by
        apply hJ () mR; sym => fsteps_nogrp; tactic =>
          exact hErr topR mmWs _ htopRL hmmWsL (by framecalc)
      clear hJ
      sym =>
        fsteps_nogrp; fstep; ftactic =>
          have hJe2 : J () mR := by
            apply hJ () mR; sym => fsteps_nogrp; tactic =>
              exact hErr topR mmWs _ htopRL hmmWsL (by framecalc)
          clear hJ
          sym =>
            fsteps_nogrp
            fcall hSubHi'; rename_i gjHi hGjHi
            fsteps_nogrp
            fcall hSubLo; rename_i advLo hAdvLo
            fstep; ftactic =>
              have hJe3 : J () mR := by
                apply hJ () mR; sym => fsteps_nogrp; tactic =>
                  exact hErr topR mmWs _ htopRL hmmWsL (by framecalc)
              clear hJ
              sym =>
                fsteps_nogrp
                tactic =>
                  have hcd : l0c1HasCompDist st0.flags = true := by
                    have hcb : compDB = true := by assumption
                    rw [← hCompDEq]; exact hcb
                  have hargLt : argBV.toNat < P.p := by omega
                  let j0 : Fin P.p := ⟨argBV.toNat, hargLt⟩
                  have hge3 : 3 ≤ (topR[argBV.toNat]'(by omega)).toNat := by assumption
                  have hgLt : (topR[argBV.toNat]'(by omega)).toNat - 3 < 64 := by assumption
                  let g0 : Fin 64 := ⟨(topR[argBV.toNat]'(by omega)).toNat - 3, hgLt⟩
                  have hrawCur : (mkTopNode P.p topR mmBV).raw j0 =
                      BitVec.ofNat 8 (3 + g0.val) := by
                    dsimp only [mkTopNode, g0]
                    rw [← getElem_eq_getD topR 0#8 (by omega) rfl]
                    exact bv8_of_sub3_eq hge3 rfl hgLt
                  have hmm0Bit : bit64Test
                      (decodeL0C1Node P.p (bwenAlign8 P.p) sb0.stackAssignBs sb0.stackMmWs
                        (st0.sp.toNat - 1)).mm g0.val = true := by
                    dsimp only [decodeL0C1Node, g0]
                    rw [← hmm0Eq, bit64Test_eq_true]
                    have hne0 : ((mm0BV >>> ((topR[argBV.toNat]'(by omega)).toNat - 3)) &&&
                        1#64) ≠ 0#64 := by assumption
                    exact bit_test_ne_zero_iff.mp hne0
                  have hGjF : f64IsFinite gjHi = true :=
                    (f64IsFinite_iff_expMask gjHi).mpr (by assumption)
                  have hAdvF : f64IsFinite advLo = true :=
                    (f64IsFinite_iff_expMask advLo).mpr (by assumption)
                  have hGapF : f64IsFinite (sb0.tileF64Ws.getD 1 0#64) = true := hEval0.2.1
                  have hAdvGt : f64ValRat (sb0.tileF64Ws.getD 1 0#64) < f64ValRat advLo :=
                    (fcmpLeaf_eq_rat_gt hAdvF hGapF).mp (by assumption)
                  have hGjGe := (hGjHi hGjF).2.2
                  have hAdvLe := (hAdvLo hAdvF).2.2
                  rw [getElem_eq_getD sb0.cjWs 0#64 (by omega) rfl] at hGjGe
                  rw [getElem_eq_getD lam0Ws 0#64 (by omega) rfl] at hGjGe
                  rw [getElem_eq_getD sb0.tileMpMaxWs 0#64 (by omega) rfl] at hAdvLe
                  have hPoolFull : (decodePool P.p sb0.poolPHiWs sb0.poolBetaWs
                      st0.poolLen.toNat).len = st0.poolM.toNat := by
                    rw [hplEq, decodePool_len_eq]
                  have hPoolPhi : (decodePool P.p sb0.poolPHiWs sb0.poolBetaWs
                      st0.poolLen.toNat).pHi (st0.poolM.toNat - 1) =
                      f64ValRat (sb0.poolPHiWs.getD (st0.poolM.toNat - 1) 0#64) := by
                    rw [hplEq]; exact decodePool_pHi_eq _ _ (by omega)
                  let topNew := topR.set argBV.toNat 1#8
                  have hStep := apply_mp_dom0_step hVal hcd (by omega) htolNN hmuNN hPoolFull
                    hPoolPhi hwf0 hCb0 hEval0 hInvCur hRef g0 hmm0Bit j0 hrawCur (by grind)
                    (ndNew := mkTopNode P.p topNew mmBV)
                    (fun k => by
                      dsimp only [mkTopNode, topNew]
                      rw [list_set_getD_eq _ _ _ _ _ (by omega)]
                      by_cases hk : k = j0
                      · subst hk; simp [j0]
                      · have hne : k.val ≠ argBV.toNat := fun h => hk (Fin.ext h)
                        simp [hk, hne])
                    rfl
                  exact hCont mmBV topNew mmWs _ (by framecalc) (by simp [topNew, htopRL])
                    hmmWsL hmmTop hmmRest hStep.1 hStep.2

/-- Shielded loop memory excluding `top` (for inner `j < p` mutation loops). -/
private def applyLoopNoTopSh (stPtr : BitVec 64) (st0 : BwenL0C1StateStruct)
    (sb0 : L0C1Bufs) (mmWs : List (BitVec 64)) (RsaRest : Mem 64 → Prop) : Mem 64 → Prop :=
  Shield (cell64 (stPtr + 32#64) st0.cert.err_code ⋆
    cell64 (stPtr + 104#64) st0.pStackMm ⋆
    cell64 (stPtr + 152#64) st0.pTileMpMax ⋆
    cell64 (stPtr + 160#64) st0.pTileMpCnt ⋆
    cell64 (stPtr + 168#64) st0.pCjBuf ⋆
    cell64 (stPtr + 176#64) st0.pTmpBeta ⋆
    cell64 (stPtr + 216#64) st0.nComps ⋆
    cell64 (stPtr + 248#64) st0.sp ⋆
    array64 st0.pStackMm mmWs ⋆
    array64 st0.pTileMpMax sb0.tileMpMaxWs ⋆
    array64 st0.pTileMpCnt sb0.tileMpCntWs ⋆
    array64 st0.pCjBuf sb0.cjWs ⋆
    array64 st0.pTmpBeta sb0.tmpBetaWs ⋆
    applyLoopSh stPtr st0 sb0 RsaRest)

private theorem applyLoopMem_to_noTopSh {stPtr topPtr : BitVec 64} {st0 : BwenL0C1StateStruct}
    {sb0 : L0C1Bufs} {topR : List (BitVec 8)} {mmWs : List (BitVec 64)}
    {RsaRest R : Mem 64 → Prop} {m : Mem 64}
    (hm : applyLoopMem stPtr topPtr st0 sb0 st0.cert.err_code topR mmWs RsaRest R m) :
    (array (t := i8) topPtr topR ⋆ applyLoopNoTopSh stPtr st0 sb0 mmWs RsaRest ⋆ R) m := by
  unfold applyLoopNoTopSh Shield; framecalc using hm

private theorem applyLoopMem_of_noTopSh {stPtr topPtr : BitVec 64} {st0 : BwenL0C1StateStruct}
    {sb0 : L0C1Bufs} {topR : List (BitVec 8)} {mmWs : List (BitVec 64)}
    {RsaRest R : Mem 64 → Prop} {m : Mem 64}
    (hm : (array (t := i8) topPtr topR ⋆ applyLoopNoTopSh stPtr st0 sb0 mmWs RsaRest ⋆ R) m) :
    applyLoopMem stPtr topPtr st0 sb0 st0.cert.err_code topR mmWs RsaRest R m := by
  unfold applyLoopNoTopSh Shield at hm; framecalc using hm

private theorem applyLoopNoTop_comp {stPtr topPtr lam0Ptr compPtr fixIdxPtr : BitVec 64}
    {st0 : BwenL0C1StateStruct} {sb0 : L0C1Bufs} {lam0Ws compWs fixWs : List (BitVec 64)}
    {topJ : List (BitVec 8)} {mmWs : List (BitVec 64)}
    {RsaRest R : Mem 64 → Prop} {m : Mem 64}
    (hm : (array (t := i8) topPtr topJ ⋆ applyLoopNoTopSh stPtr st0 sb0 mmWs RsaRest ⋆ R) m)
    (hRo : L0C1CertRo st0.flags lam0Ptr compPtr fixIdxPtr lam0Ws compWs fixWs R)
    (hcd : l0c1HasCompDist st0.flags = true) :
    ∃ Rc, (array64 compPtr compWs ⋆ Rc) m :=
  (certRo_lift (m := m) (P := array (t := i8) topPtr topJ ⋆
    applyLoopNoTopSh stPtr st0 sb0 mmWs RsaRest) (by framecalc using hm) hRo).2.1 hcd

/-- Branch 1 (`kind == 1`, `L0C1_SCR_KIND_FIX1`): handles both `!COMP_DISTINCT` and
intra-cluster `COMP_DISTINCT` `FIX1` + sibling `FIXED0` propagation. -/
private theorem fix1_branch_wp {Γ : Env} {Q : Post [.bool]} {X : XPost} {Jif : Cont [i64]}
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec)
    {pBV lam0Ptr compPtr fixIdxPtr stPtr topPtr mmBV argBV : BitVec 64}
    {compDB : Bool}
    {P : UnifiedProb} {lam0Ws compWs fixWs : List (BitVec 64)}
    {st0 : BwenL0C1StateStruct} {sb0 : L0C1Bufs} {tol : Rat} {extra : RVec P.p → Prop}
    {topR : List (BitVec 8)} {mmWs : List (BitVec 64)}
    {RsaRest R : Mem 64 → Prop} {mR : Mem 64}
    (hRo : L0C1CertRo st0.flags lam0Ptr compPtr fixIdxPtr lam0Ws compWs fixWs R)
    (hpEq : pBV.toNat = P.p) (hp16k : P.p ≤ 16384) (hStrGeP : P.p ≤ bwenAlign8 P.p)
    (hcompL : l0c1HasCompDist st0.flags = true → compWs.length = P.p)
    (htmpL : sb0.tmpBetaWs.length = P.p)
    (hM1 : 1 ≤ st0.poolM.toNat) (hplEq : st0.poolLen = st0.poolM)
    (htolNN : 0 ≤ tol) (hmuNN : 0 ≤ f64ValRat (sb0.tileF64Ws.getD 2 0#64))
    (hCompDEq : compDB = l0c1HasCompDist st0.flags)
    (hVal : L0C1ValidProb P (fun k => f64ValRat (lam0Ws.getD k.val 0#64)) st0.flags
      st0.nComps.toNat
      (fun k => if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0))
    (hwf0 : L0C1NodeWf st0.flags
      (fun k => if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0)
      (decodeL0C1Node P.p (bwenAlign8 P.p) sb0.stackAssignBs sb0.stackMmWs (st0.sp.toNat - 1)))
    (hCb0 : CachedDualBound P (fun k => f64ValRat (lam0Ws.getD k.val 0#64))
      (decodeL0C1Node P.p (bwenAlign8 P.p) sb0.stackAssignBs sb0.stackMmWs (st0.sp.toNat - 1))
      (sb0.tileF64Ws.getD 0 0#64) sb0.cjWs)
    (hEval0 : EvalCjTopPost P (fun k => f64ValRat (lam0Ws.getD k.val 0#64)) st0.flags
      st0.nComps.toNat st0.cardK.toNat st0.poolM.toNat
      (fun k => if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0)
      (decodeL0C1Node P.p (bwenAlign8 P.p) sb0.stackAssignBs sb0.stackMmWs (st0.sp.toNat - 1))
      sb0.poolPHiWs (sb0.tileF64Ws.getD 0 0#64) (sb0.tileF64Ws.getD 2 0#64) st0.cert.D_lo
      sb0.tileF64Ws sb0.tileClGWs sb0.tileMpMaxWs sb0.tileMpCntWs sb0.cjWs sb0.tmpBetaWs)
    (htopRL : topR.length = bwenAlign8 P.p) (hmmWsL : mmWs.length = st0.maxDepth.toNat)
    (hmmTop : mmWs.getD (st0.sp.toNat - 1) 0#64 = mmBV)
    (hmmRest : ∀ k < st0.sp.toNat - 1, mmWs.getD k 0#64 = sb0.stackMmWs.getD k 0#64)
    (hInvCur : L0C1PoolInv P (fun k => f64ValRat (lam0Ws.getD k.val 0#64)) st0.flags
      st0.cardK.toNat (f64ValRat st0.deltaMin)
      (fun k => if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0)
      st0.poolM.toNat (decodePool P.p sb0.poolPHiWs sb0.poolBetaWs st0.poolLen.toNat) tol
      (mkTopNode P.p topR mmBV ::
        decodeL0C1Stack P.p (bwenAlign8 P.p) sb0.stackAssignBs sb0.stackMmWs (st0.sp.toNat - 1))
        [] extra)
    (hRef : ScreenRefine
      (decodeL0C1Node P.p (bwenAlign8 P.p) sb0.stackAssignBs sb0.stackMmWs (st0.sp.toNat - 1))
      (mkTopNode P.p topR mmBV))
    (hmR : applyLoopMem stPtr topPtr st0 sb0 st0.cert.err_code topR mmWs RsaRest R mR)
    (hErr : ∀ (top' : List (BitVec 8)) (mmWs' : List (BitVec 64)) (m' : Mem 64),
      top'.length = bwenAlign8 P.p → mmWs'.length = st0.maxDepth.toNat →
      applyLoopMem stPtr topPtr st0 sb0 8#64 top' mmWs' RsaRest R m' → Q (false, ()) m')
    (hCont : ∀ (mm' : BitVec 64) (top' : List (BitVec 8)) (mmWs' : List (BitVec 64)) (m' : Mem 64),
      applyLoopMem stPtr topPtr st0 sb0 st0.cert.err_code top' mmWs' RsaRest R m' →
      top'.length = bwenAlign8 P.p → mmWs'.length = st0.maxDepth.toNat →
      mmWs'.getD (st0.sp.toNat - 1) 0#64 = mm' →
      (∀ k < st0.sp.toNat - 1, mmWs'.getD k 0#64 = sb0.stackMmWs.getD k 0#64) →
      L0C1PoolInv P (fun k => f64ValRat (lam0Ws.getD k.val 0#64)) st0.flags
        st0.cardK.toNat (f64ValRat st0.deltaMin)
        (fun k => if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0)
        st0.poolM.toNat (decodePool P.p sb0.poolPHiWs sb0.poolBetaWs st0.poolLen.toNat) tol
        (mkTopNode P.p top' mm' ::
          decodeL0C1Stack P.p (bwenAlign8 P.p) sb0.stackAssignBs sb0.stackMmWs (st0.sp.toNat - 1))
        [] extra →
      ScreenRefine
        (decodeL0C1Node P.p (bwenAlign8 P.p) sb0.stackAssignBs sb0.stackMmWs (st0.sp.toNat - 1))
        (mkTopNode P.p top' mm') →
      Jif (mm', ()) m') :
    wp Γ Q X (fix1Sub pBV compPtr stPtr topPtr compDB (sb0.tileF64Ws.getD 1 0#64)
      mmBV argBV (Jif, ())) mR := by
  unfold fix1Sub
  let compId : Fin P.p → Nat := fun k =>
    if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0
  have h0BV : ((0 : BitVec 64)).toNat = 0 := rfl
  have h0Val : f64ValRat (0 : BitVec 64) = 0 := f64ValRat_zero
  have hPoolFull : (decodePool P.p sb0.poolPHiWs sb0.poolBetaWs st0.poolLen.toNat).len =
      st0.poolM.toNat := by rw [hplEq, decodePool_len_eq]
  have hPoolPhi : (decodePool P.p sb0.poolPHiWs sb0.poolBetaWs st0.poolLen.toNat).pHi
      (st0.poolM.toNat - 1) = f64ValRat (sb0.poolPHiWs.getD (st0.poolM.toNat - 1) 0#64) := by
    rw [hplEq]; exact decodePool_pHi_eq _ _ (by omega)
  have hGapF : f64IsFinite (sb0.tileF64Ws.getD 1 0#64) = true := hEval0.2.1
  sym =>
    fstep; ftactic =>
      have hJe1 : J () mR := by
        apply hJ () mR; sym => fsteps_nogrp; tactic =>
          exact hErr topR mmWs _ htopRL hmmWsL (by framecalc)
      clear hJ
      sym =>
        fsteps_nogrp; fstep; ftactic =>
          have hJend : ∀ m', Jif (mmBV, ()) m' → J () m' := fun m' h =>
            hJ () m' (by sym => fsteps_nogrp; tactic => exact h)
          clear hJ
          have hargLt : argBV.toNat < P.p := by omega
          let j0 : Fin P.p := ⟨argBV.toNat, hargLt⟩
          have htop0 : (mkTopNode P.p topR mmBV).raw j0 = 0#8 := by
            dsimp only [mkTopNode]
            rw [← getElem_eq_getD topR 0#8 (by omega) rfl]
            exact bv8_eq_of_setWidth32_eq (b := 0#8) (by assumption)
          have hnd0_j0 : (decodeL0C1Node P.p (bwenAlign8 P.p) sb0.stackAssignBs sb0.stackMmWs
              (st0.sp.toNat - 1)).raw j0 = 0#8 := hRef.2.2.1 j0 htop0
          have hDhF : f64IsFinite (sb0.tmpBetaWs.getD argBV.toNat 0#64) = true :=
            (hEval0.2.2.2.2.2.2.2.2.1 j0 hnd0_j0).1
          cases hcdB : compDB
          · -- `!COMP_DISTINCT`: `if (!(dh > gap_hi)) return false; top[arg] = 2;`
            have hncd : l0c1HasCompDist st0.flags = false := hCompDEq.symm.trans hcdB
            sym =>
              fsteps_nogrp
              · tactic =>
                  have hDhGt : f64ValRat (sb0.tileF64Ws.getD 1 0#64) <
                      f64ValRat (sb0.tmpBetaWs.getD argBV.toNat 0#64) := by
                    have hcmp : fcmpLeaf .gt .d (sb0.tmpBetaWs[argBV.toNat]'(by omega))
                        (sb0.tileF64Ws.getD 1 0#64) = true := by assumption
                    rw [getElem_eq_getD sb0.tmpBetaWs 0#64 (by omega) rfl] at hcmp
                    exact (fcmpLeaf_eq_rat_gt hDhF hGapF).mp hcmp
                  let topNew := topR.set argBV.toNat 2#8
                  have hStep := apply_fix1_noncd_step hncd (by omega) htolNN hmuNN hPoolFull
                    hPoolPhi hwf0 hCb0 hEval0 hInvCur hRef j0 htop0 hDhGt
                    (ndNew := mkTopNode P.p topNew mmBV)
                    (fun k => by
                      dsimp only [mkTopNode, topNew]
                      rw [list_set_getD_eq _ _ _ _ _ (by omega)]
                      by_cases hk : k = j0
                      · subst hk; simp [j0]
                      · have hne : k.val ≠ argBV.toNat := fun h => hk (Fin.ext h)
                        simp [hk, hne])
                    rfl
                  exact hCont mmBV topNew mmWs _ (by framecalc)
                    (by simp [topNew, htopRL]) hmmWsL hmmTop hmmRest hStep.1 hStep.2
              · tactic => exact hErr topR mmWs _ htopRL hmmWsL (by framecalc)
          · -- `COMP_DISTINCT`: scan cluster `cid`, check `dh - sec_hi > gap_hi`, mark siblings `1`
            have hcd : l0c1HasCompDist st0.flags = true := hCompDEq.symm.trans hcdB
            have hcompLen : compWs.length = P.p := hcompL hcd
            obtain ⟨_, hCompEx, _⟩ := applyLoopRo_lift hmR hRo
            obtain ⟨Rc, hRc⟩ := hCompEx hcd
            sym =>
              fsteps_nogrp; ftactic =>
                let cidBV : BitVec 64 := compWs[argBV.toNat]'(by omega)
                have hcidEq : compId j0 = cidBV.toNat := by
                  dsimp only [compId, j0, cidBV]
                  simp only [hcd, ↓reduceIte]
                  rw [getElem_eq_getD compWs 0#64 (by omega) rfl]
                refine wp_loop_inv (ts := [f64, i64])
                  (fun (secHi, jBV, ()) mJ =>
                    mJ = mR ∧ jBV.toNat ≤ P.p ∧
                    f64IsFinite secHi = true ∧ 0 ≤ f64ValRat secHi ∧
                    (∀ k : Fin P.p, k.val < jBV.toNat → compId k = cidBV.toNat →
                      (mkTopNode P.p topR mmBV).raw k = 0#8 ∨
                      (mkTopNode P.p topR mmBV).raw k = 1#8) ∧
                    (∀ k : Fin P.p, k.val < jBV.toNat → k ≠ j0 → compId k = cidBV.toNat →
                      (mkTopNode P.p topR mmBV).raw k = 0#8 →
                      f64ValRat (sb0.tmpBetaWs.getD k.val 0#64) ≤ f64ValRat secHi))
                  (fun (_, jBV, ()) _ => P.p - jBV.toNat)
                  (fun J1 hJ1 => by
                    sym => fsteps_nogrp; tactic =>
                      exact ⟨rfl, by omega, f64IsFinite_zero,
                        by rw [h0Val]; decide,
                        fun _ hlt => by omega, fun _ hlt => by omega⟩)
                  (fun J1 (secHi, jBV, ()) mJ ⟨hmJ, hjLe, hSecF, hSecNN, hNoF1, hSecGe⟩ ih1 => ?_)
                subst mJ
                by_cases hjDone : P.p ≤ jBV.toNat
                · -- Exit Loop 1 (`j == p`): `adv_lo = f64_sub_lo(dh, sec_hi)`
                  have hjEq : jBV.toNat = P.p := by omega
                  sym =>
                    fsteps_nogrp
                    fcall hSubLo; rename_i advLo hAdvLo
                    fstep; ftactic =>
                      have hJe2 : J () mR := by
                        apply hJ () mR; sym => fsteps_nogrp; tactic =>
                          exact hErr topR mmWs _ htopRL hmmWsL (by framecalc)
                      clear hJ
                      sym =>
                        fsteps_nogrp; ftactic =>
                          rename_i m1 _ _ _ _
                          have hAdvF : f64IsFinite advLo = true :=
                            (f64IsFinite_iff_expMask advLo).mpr (by assumption)
                          have hAdvGt : f64ValRat (sb0.tileF64Ws.getD 1 0#64) < f64ValRat advLo :=
                            (fcmpLeaf_eq_rat_gt hAdvF hGapF).mp (by assumption)
                          have hAdvLe := (hAdvLo hAdvF).2.2
                          rw [getElem_eq_getD sb0.tmpBetaWs 0#64 (by omega) rfl] at hAdvLe
                          let top1 := topR.set argBV.toNat 2#8
                          have hm1Sh : (array (t := i8) topPtr top1 ⋆
                              applyLoopNoTopSh stPtr st0 sb0 mmWs RsaRest ⋆ R) m1 :=
                            applyLoopMem_to_noTopSh (by framecalc)
                          refine wp_loop_inv (ts := [i64])
                            (fun (j2BV, ()) m2 =>
                              ∃ topJ : List (BitVec 8),
                                (array (t := i8) topPtr topJ ⋆
                                  applyLoopNoTopSh stPtr st0 sb0 mmWs RsaRest ⋆ R) m2 ∧
                                topJ.length = bwenAlign8 P.p ∧ j2BV.toNat ≤ P.p ∧
                                ∀ k : Fin P.p, topJ.getD k.val 0#8 =
                                  if k = j0 then 2#8
                                  else if k.val < j2BV.toNat ∧ compId k = cidBV.toNat then 1#8
                                  else (mkTopNode P.p topR mmBV).raw k)
                            (fun (j2BV, ()) _ => P.p - j2BV.toNat)
                            (fun J2 hJ2 => by
                              sym => fsteps_nogrp; tactic =>
                                refine ⟨top1, hm1Sh, by simp [top1, htopRL],
                                  by omega, fun k => ?_⟩
                                dsimp only [top1, mkTopNode]
                                rw [list_set_getD_eq _ _ _ _ _ (by omega)]
                                by_cases hk : k = j0
                                · subst hk; simp [j0]
                                · have hne : k.val ≠ argBV.toNat := fun h => hk (Fin.ext h)
                                  simp [hk, hne])
                            (fun J2 (j2BV, ()) m2 ⟨topJ, hm2, htopJL, hj2Le, htopJEq⟩ ih2 => ?_)
                          by_cases hj2Done : P.p ≤ j2BV.toNat
                          · -- Exit Loop 2 (`j2 == p`): apply `apply_fix1_cd_step`, jump to `Jif`
                            have hj2Eq : j2BV.toNat = P.p := by omega
                            sym =>
                              fsteps_nogrp; tactic =>
                                have hm2Full := applyLoopMem_of_noTopSh hm2
                                have hNoF1All : ∀ k : Fin P.p, compId k = compId j0 →
                                    (mkTopNode P.p topR mmBV).raw k = 0#8 ∨
                                    (mkTopNode P.p topR mmBV).raw k = 1#8 := fun k hc =>
                                  hNoF1 k (by omega) (hc.trans hcidEq)
                                have hSecGeAll : ∀ k : Fin P.p, k ≠ j0 → compId k = compId j0 →
                                    (mkTopNode P.p topR mmBV).raw k = 0#8 →
                                    f64ValRat (sb0.tmpBetaWs.getD k.val 0#64) ≤
                                      f64ValRat secHi := fun k hne hc hu =>
                                  hSecGe k (by omega) hne (hc.trans hcidEq) hu
                                have hStep := apply_fix1_cd_step hVal hcd (by omega) htolNN hmuNN
                                  hPoolFull hPoolPhi hwf0 hCb0 hEval0 hInvCur hRef j0 htop0
                                  hNoF1All hSecNN hSecGeAll (by grind)
                                  (ndNew := mkTopNode P.p topJ mmBV)
                                  (fun k => by
                                    dsimp only [mkTopNode]; rw [htopJEq k, ← hcidEq]
                                    dsimp only [compId, mkTopNode]
                                    have hlt : k.val < j2BV.toNat := by omega
                                    simp [hlt])
                                  rfl
                                exact hCont mmBV topJ mmWs m2 hm2Full htopJL hmmWsL
                                  hmmTop hmmRest hStep.1 hStep.2
                          · -- Body Loop 2 (`j2 < p`)
                            have hj2Lt : j2BV.toNat < P.p := by omega
                            have hj2Add1 := bv64_add1_toNat j2BV (by omega)
                            obtain ⟨Rc2, hRc2⟩ := applyLoopNoTop_comp hm2 hRo hcd
                            sym =>
                              fsteps_nogrp; fstep; ftactic =>
                                have hJ2Step : ∀ (topJ' : List (BitVec 8)) (m2' : Mem 64),
                                    (array (t := i8) topPtr topJ' ⋆
                                      applyLoopNoTopSh stPtr st0 sb0 mmWs RsaRest ⋆ R) m2' →
                                    topJ'.length = bwenAlign8 P.p →
                                    (∀ k : Fin P.p, topJ'.getD k.val 0#8 =
                                      if k = j0 then 2#8
                                      else if k.val < j2BV.toNat + 1 ∧ compId k = cidBV.toNat
                                      then 1#8 else (mkTopNode P.p topR mmBV).raw k) →
                                    J () m2' := fun topJ' m2' hm2' hL' hEq' =>
                                  hJ () m2' (by
                                    sym =>
                                      fsteps_nogrp
                                      · tactic => rw [hj2Add1]; omega
                                      · tactic => exact ⟨topJ', hm2', hL', by rw [hj2Add1]; omega,
                                          fun k => by rw [hj2Add1]; exact hEq' k⟩)
                                clear hJ
                                sym =>
                                  fsteps_nogrp
                                  · -- `j2 ≠ arg ∧ comp_id[j2] = cid`: set `top[j2] = 1`
                                    tactic =>
                                      let topJ' := topJ.set j2BV.toNat 1#8
                                      refine hJ2Step topJ' _ (by framecalc)
                                        (by simp [topJ', htopJL]) fun k => ?_
                                      dsimp only [topJ']
                                      rw [list_set_getD_eq _ _ _ _ _ (by omega)]
                                      by_cases hkj : k.val = j2BV.toNat
                                      · have hne0 : k ≠ j0 := fun h =>
                                          (by assumption : j2BV ≠ argBV) (BitVec.eq_of_toNat_eq
                                            (by rw [← hkj]; exact congrArg Fin.val h))
                                        have hck : compId k = cidBV.toNat := by
                                          dsimp only [compId]; simp only [hcd, ↓reduceIte]
                                          rw [hkj, ← getElem_eq_getD compWs 0#64 (by omega) rfl]
                                          exact congrArg BitVec.toNat (by assumption)
                                        simp [hkj, hne0, hck]
                                      · simp only [hkj, ↓reduceIte]; rw [htopJEq k]
                                        simp only [show (k.val < j2BV.toNat) ↔
                                          (k.val < j2BV.toNat + 1) by omega]
                                  · -- `j2 ≠ arg ∧ comp_id[j2] ≠ cid`
                                    tactic =>
                                      refine hJ2Step topJ m2 hm2 htopJL fun k => ?_
                                      rw [htopJEq k]
                                      by_cases hkj : k.val = j2BV.toNat
                                      · have hnc : compId k ≠ cidBV.toNat := fun heq => by
                                          dsimp only [compId] at heq
                                          simp only [hcd, ↓reduceIte] at heq
                                          rw [hkj, ← getElem_eq_getD compWs 0#64
                                            (by omega) rfl] at heq
                                          exact (by assumption : compWs[j2BV.toNat]'(by omega) ≠
                                            cidBV) (BitVec.eq_of_toNat_eq heq)
                                        simp [hnc]
                                      · simp only [show (k.val < j2BV.toNat) ↔
                                          (k.val < j2BV.toNat + 1) by omega]
                                  · -- `j2 = arg`
                                    tactic =>
                                      refine hJ2Step topJ m2 hm2 htopJL fun k => ?_
                                      rw [htopJEq k]
                                      by_cases hkj : k.val = j2BV.toNat
                                      · have hkeq : k = j0 := Fin.ext (by
                                          rw [hkj]; exact congrArg BitVec.toNat (by assumption))
                                        simp [hkeq]
                                      · simp only [show (k.val < j2BV.toNat) ↔
                                          (k.val < j2BV.toNat + 1) by omega]
                · -- Body Loop 1 (`j < p`)
                  have hjLt : jBV.toNat < P.p := by omega
                  have hjAdd1 := bv64_add1_toNat jBV (by omega)
                  sym =>
                    fsteps_nogrp; fstep; ftactic =>
                      have hJ1Step : ∀ secHi',
                          (f64IsFinite secHi' = true ∧ 0 ≤ f64ValRat secHi' ∧
                           (∀ k : Fin P.p, k.val < jBV.toNat + 1 → compId k = cidBV.toNat →
                             (mkTopNode P.p topR mmBV).raw k = 0#8 ∨
                             (mkTopNode P.p topR mmBV).raw k = 1#8) ∧
                           (∀ k : Fin P.p, k.val < jBV.toNat + 1 → k ≠ j0 →
                             compId k = cidBV.toNat → (mkTopNode P.p topR mmBV).raw k = 0#8 →
                             f64ValRat (sb0.tmpBetaWs.getD k.val 0#64) ≤ f64ValRat secHi')) →
                          J (secHi', ()) mR := fun secHi' ⟨hF', hNN', hNF', hSG'⟩ =>
                        hJ (secHi', ()) mR (by
                          sym =>
                            fsteps_nogrp
                            · tactic => rw [hjAdd1]; omega
                            · tactic =>
                                exact ⟨rfl, by rw [hjAdd1]; omega, hF', hNN',
                                  fun k hlt => hNF' k (by rw [hjAdd1] at hlt; exact hlt),
                                  fun k hlt => hSG' k (by rw [hjAdd1] at hlt; exact hlt)⟩)
                      clear hJ
                      sym =>
                        fsteps_nogrp
                        · -- `comp_id[j] == cid`: check `top[j] ≠ 2 ∧ top[j] < 3`
                          fstep; ftactic =>
                            have hJeL1 : J () mR := by
                              apply hJ () mR; sym => fsteps_nogrp; tactic =>
                                exact hErr topR mmWs _ htopRL hmmWsL (by framecalc)
                            clear hJ
                            sym =>
                              fsteps
                              · -- `j ≠ arg ∧ top[j] == 0 ∧ dj > sec_hi`: update `sec_hi := dj`
                                tactic =>
                                  let kJ : Fin P.p := ⟨jBV.toNat, hjLt⟩
                                  have huJ : (mkTopNode P.p topR mmBV).raw kJ = 0#8 := by
                                    dsimp only [mkTopNode, kJ]
                                    rw [← getElem_eq_getD topR 0#8 (by omega) rfl]
                                    exact bv8_eq_of_setWidth32_eq (b := 0#8) (by assumption)
                                  have hdjP := hEval0.2.2.2.2.2.2.2.2.1 kJ (hRef.2.2.1 kJ huJ)
                                  have hdjG := getElem_eq_getD sb0.tmpBetaWs 0#64
                                    (by omega : jBV.toNat < sb0.tmpBetaWs.length) rfl
                                  have hdjF : f64IsFinite (sb0.tmpBetaWs[jBV.toNat]'(by omega)) =
                                      true := by rw [hdjG]; exact hdjP.1
                                  have hgtR : f64ValRat secHi <
                                      f64ValRat (sb0.tmpBetaWs[jBV.toNat]'(by omega)) :=
                                    (fcmpLeaf_eq_rat_gt hdjF hSecF).mp (by assumption)
                                  refine ⟨hdjF, by rw [hdjG]; exact hdjP.2.1, fun k hlt hc => ?_,
                                    fun k hlt hne hc hu => ?_⟩
                                  · by_cases hkj : k.val = jBV.toNat
                                    · exact (Fin.ext hkj : k = kJ) ▸ Or.inl huJ
                                    · exact hNoF1 k (by omega) hc
                                  · by_cases hkj : k.val = jBV.toNat
                                    · rw [hdjG, hkj]; exact Rat.le_refl
                                    · exact Rat.le_trans (hSecGe k (by omega) hne hc hu)
                                        (Rat.le_of_lt hgtR)
                              · -- `j ≠ arg ∧ top[j] == 0 ∧ ¬(dj > sec_hi)`: keep `sec_hi`
                                tactic =>
                                  let kJ : Fin P.p := ⟨jBV.toNat, hjLt⟩
                                  have huJ : (mkTopNode P.p topR mmBV).raw kJ = 0#8 := by
                                    dsimp only [mkTopNode, kJ]
                                    rw [← getElem_eq_getD topR 0#8 (by omega) rfl]
                                    exact bv8_eq_of_setWidth32_eq (b := 0#8) (by assumption)
                                  have hdjG := getElem_eq_getD sb0.tmpBetaWs 0#64
                                    (by omega : jBV.toNat < sb0.tmpBetaWs.length) rfl
                                  have hdjF : f64IsFinite (sb0.tmpBetaWs[jBV.toNat]'(by omega)) =
                                      true := by
                                    rw [hdjG]
                                    exact (hEval0.2.2.2.2.2.2.2.2.1 kJ (hRef.2.2.1 kJ huJ)).1
                                  have hleR := fcmp_gt_false_le hdjF hSecF (by assumption)
                                  refine ⟨hSecF, hSecNN, fun k hlt hc => ?_,
                                    fun k hlt hne hc hu => ?_⟩
                                  · by_cases hkj : k.val = jBV.toNat
                                    · exact (Fin.ext hkj : k = kJ) ▸ Or.inl huJ
                                    · exact hNoF1 k (by omega) hc
                                  · by_cases hkj : k.val = jBV.toNat
                                    · rw [hkj, ← hdjG]; exact hleR
                                    · exact hSecGe k (by omega) hne hc hu
                              · -- `j ≠ arg ∧ top[j] ≠ 0`: `top[j] = 1`
                                tactic =>
                                  let kJ : Fin P.p := ⟨jBV.toNat, hjLt⟩
                                  have h01 : (mkTopNode P.p topR mmBV).raw kJ = 0#8 ∨
                                      (mkTopNode P.p topR mmBV).raw kJ = 1#8 := by
                                    dsimp only [mkTopNode, kJ]
                                    rw [← getElem_eq_getD topR 0#8 (by omega) rfl]
                                    exact bv8_eq_0_or_1_of_lt3_ne2 (by assumption) (by assumption)
                                  have hne0 : (mkTopNode P.p topR mmBV).raw kJ ≠ 0#8 := by
                                    intro h0; dsimp only [mkTopNode, kJ] at h0
                                    rw [← getElem_eq_getD topR 0#8 (by omega) rfl] at h0
                                    have hne : BitVec.setWidth 32 (topR[jBV.toNat]'(by omega)) ≠
                                        0#32 := by assumption
                                    exact hne (by rw [h0]; rfl)
                                  refine ⟨hSecF, hSecNN, fun k hlt hc => ?_,
                                    fun k hlt hne hc hu => ?_⟩
                                  · by_cases hkj : k.val = jBV.toNat
                                    · have hkEq : k = kJ := Fin.ext hkj; subst hkEq; exact h01
                                    · exact hNoF1 k (by omega) hc
                                  · by_cases hkj : k.val = jBV.toNat
                                    · have hkEq : k = kJ := Fin.ext hkj; subst hkEq
                                      exact False.elim (hne0 hu)
                                    · exact hSecGe k (by omega) hne hc hu
                              · -- `j == arg`
                                tactic =>
                                  let kJ : Fin P.p := ⟨jBV.toNat, hjLt⟩
                                  have hkEq0 : kJ = j0 := Fin.ext (congrArg BitVec.toNat
                                    (by assumption))
                                  refine ⟨hSecF, hSecNN, fun k hlt hc => ?_,
                                    fun k hlt hne hc hu => ?_⟩
                                  · by_cases hkj : k.val = jBV.toNat
                                    · have hkEq : k = j0 := (Fin.ext hkj).trans hkEq0
                                      subst hkEq; exact Or.inl htop0
                                    · exact hNoF1 k (by omega) hc
                                  · by_cases hkj : k.val = jBV.toNat
                                    · have hkEq : k = j0 := (Fin.ext hkj).trans hkEq0
                                      exact False.elim (hne hkEq)
                                    · exact hSecGe k (by omega) hne hc hu
                        · -- `comp_id[j] ≠ cid`
                          tactic =>
                            have hnc : ∀ k : Fin P.p, k.val = jBV.toNat →
                                compId k ≠ cidBV.toNat := by
                              intro k hkj hc
                              dsimp only [compId] at hc; simp only [hcd, ↓reduceIte] at hc
                              rw [hkj, ← getElem_eq_getD compWs 0#64 (by omega) rfl] at hc
                              exact (by assumption : compWs[jBV.toNat]'(by omega) ≠ cidBV)
                                (BitVec.eq_of_toNat_eq hc)
                            refine ⟨hSecF, hSecNN, fun k hlt hc => ?_,
                              fun k hlt hne hc hu => ?_⟩
                            · by_cases hkj : k.val = jBV.toNat
                              · exact False.elim (hnc k hkj hc)
                              · exact hNoF1 k (by omega) hc
                            · by_cases hkj : k.val = jBV.toNat
                              · exact False.elim (hnc k hkj hc)
                              · exact hSecGe k (by omega) hne hc hu

/-- Branch 2 (`kind == 2`, `L0C1_SCR_KIND_MP_COMP`): promote `UNDEC` coordinates of cluster `cid`
to a fresh `MUST_PICK` group `g` and set bit `g` in `stack_mm[sp - 1]`. -/
private theorem mp_comp_branch_wp {Γ : Env} {Q : Post [.bool]} {X : XPost} {Jif : Cont [i64]}
    {pBV lam0Ptr compPtr fixIdxPtr stPtr topPtr mmBV cidBV gBV : BitVec 64}
    {compDB : Bool}
    {P : UnifiedProb} {lam0Ws compWs fixWs : List (BitVec 64)}
    {st0 : BwenL0C1StateStruct} {sb0 : L0C1Bufs} {tol : Rat} {extra : RVec P.p → Prop}
    {topR : List (BitVec 8)} {mmWs : List (BitVec 64)}
    {RsaRest R : Mem 64 → Prop} {mR : Mem 64}
    (hRo : L0C1CertRo st0.flags lam0Ptr compPtr fixIdxPtr lam0Ws compWs fixWs R)
    (hpEq : pBV.toNat = P.p) (hp16k : P.p ≤ 16384) (hStrGeP : P.p ≤ bwenAlign8 P.p)
    (hcompL : l0c1HasCompDist st0.flags = true → compWs.length = P.p)
    (htmpL : sb0.tmpBetaWs.length = P.p)
    (hspPos : 0 < st0.sp.toNat) (hspLe : st0.sp.toNat ≤ st0.maxDepth.toNat)
    (hspm1 : (st0.sp - 1#64).toNat = st0.sp.toNat - 1)
    (hM1 : 1 ≤ st0.poolM.toNat) (hplEq : st0.poolLen = st0.poolM)
    (htolNN : 0 ≤ tol) (hmuNN : 0 ≤ f64ValRat (sb0.tileF64Ws.getD 2 0#64))
    (hCompDEq : compDB = l0c1HasCompDist st0.flags)
    (hVal : L0C1ValidProb P (fun k => f64ValRat (lam0Ws.getD k.val 0#64)) st0.flags
      st0.nComps.toNat
      (fun k => if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0))
    (hwf0 : L0C1NodeWf st0.flags
      (fun k => if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0)
      (decodeL0C1Node P.p (bwenAlign8 P.p) sb0.stackAssignBs sb0.stackMmWs (st0.sp.toNat - 1)))
    (hCb0 : CachedDualBound P (fun k => f64ValRat (lam0Ws.getD k.val 0#64))
      (decodeL0C1Node P.p (bwenAlign8 P.p) sb0.stackAssignBs sb0.stackMmWs (st0.sp.toNat - 1))
      (sb0.tileF64Ws.getD 0 0#64) sb0.cjWs)
    (hEval0 : EvalCjTopPost P (fun k => f64ValRat (lam0Ws.getD k.val 0#64)) st0.flags
      st0.nComps.toNat st0.cardK.toNat st0.poolM.toNat
      (fun k => if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0)
      (decodeL0C1Node P.p (bwenAlign8 P.p) sb0.stackAssignBs sb0.stackMmWs (st0.sp.toNat - 1))
      sb0.poolPHiWs (sb0.tileF64Ws.getD 0 0#64) (sb0.tileF64Ws.getD 2 0#64) st0.cert.D_lo
      sb0.tileF64Ws sb0.tileClGWs sb0.tileMpMaxWs sb0.tileMpCntWs sb0.cjWs sb0.tmpBetaWs)
    (htopRL : topR.length = bwenAlign8 P.p) (hmmWsL : mmWs.length = st0.maxDepth.toNat)
    (hmmRest : ∀ k < st0.sp.toNat - 1, mmWs.getD k 0#64 = sb0.stackMmWs.getD k 0#64)
    (hInvCur : L0C1PoolInv P (fun k => f64ValRat (lam0Ws.getD k.val 0#64)) st0.flags
      st0.cardK.toNat (f64ValRat st0.deltaMin)
      (fun k => if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0)
      st0.poolM.toNat (decodePool P.p sb0.poolPHiWs sb0.poolBetaWs st0.poolLen.toNat) tol
      (mkTopNode P.p topR mmBV ::
        decodeL0C1Stack P.p (bwenAlign8 P.p) sb0.stackAssignBs sb0.stackMmWs (st0.sp.toNat - 1))
        [] extra)
    (hRef : ScreenRefine
      (decodeL0C1Node P.p (bwenAlign8 P.p) sb0.stackAssignBs sb0.stackMmWs (st0.sp.toNat - 1))
      (mkTopNode P.p topR mmBV))
    (hmR : applyLoopMem stPtr topPtr st0 sb0 st0.cert.err_code topR mmWs RsaRest R mR)
    (hErr : ∀ (top' : List (BitVec 8)) (mmWs' : List (BitVec 64)) (m' : Mem 64),
      top'.length = bwenAlign8 P.p → mmWs'.length = st0.maxDepth.toNat →
      applyLoopMem stPtr topPtr st0 sb0 8#64 top' mmWs' RsaRest R m' → Q (false, ()) m')
    (hCont : ∀ (mm' : BitVec 64) (top' : List (BitVec 8)) (mmWs' : List (BitVec 64)) (m' : Mem 64),
      applyLoopMem stPtr topPtr st0 sb0 st0.cert.err_code top' mmWs' RsaRest R m' →
      top'.length = bwenAlign8 P.p → mmWs'.length = st0.maxDepth.toNat →
      mmWs'.getD (st0.sp.toNat - 1) 0#64 = mm' →
      (∀ k < st0.sp.toNat - 1, mmWs'.getD k 0#64 = sb0.stackMmWs.getD k 0#64) →
      L0C1PoolInv P (fun k => f64ValRat (lam0Ws.getD k.val 0#64)) st0.flags
        st0.cardK.toNat (f64ValRat st0.deltaMin)
        (fun k => if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0)
        st0.poolM.toNat (decodePool P.p sb0.poolPHiWs sb0.poolBetaWs st0.poolLen.toNat) tol
        (mkTopNode P.p top' mm' ::
          decodeL0C1Stack P.p (bwenAlign8 P.p) sb0.stackAssignBs sb0.stackMmWs (st0.sp.toNat - 1))
        [] extra →
      ScreenRefine
        (decodeL0C1Node P.p (bwenAlign8 P.p) sb0.stackAssignBs sb0.stackMmWs (st0.sp.toNat - 1))
        (mkTopNode P.p top' mm') →
      Jif (mm', ()) m') :
    wp Γ Q X (mpCompSub pBV compPtr stPtr topPtr compDB (sb0.tileF64Ws.getD 1 0#64)
      mmBV (Jif, ()) cidBV gBV) mR := by
  unfold mpCompSub
  let compId : Fin P.p → Nat := fun k =>
    if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0
  have h0BV : ((0 : BitVec 64)).toNat = 0 := rfl
  have h0Val : f64ValRat (0 : BitVec 64) = 0 := f64ValRat_zero
  have hPoolFull : (decodePool P.p sb0.poolPHiWs sb0.poolBetaWs st0.poolLen.toNat).len =
      st0.poolM.toNat := by rw [hplEq, decodePool_len_eq]
  have hPoolPhi : (decodePool P.p sb0.poolPHiWs sb0.poolBetaWs st0.poolLen.toNat).pHi
      (st0.poolM.toNat - 1) = f64ValRat (sb0.poolPHiWs.getD (st0.poolM.toNat - 1) 0#64) := by
    rw [hplEq]; exact decodePool_pHi_eq _ _ (by omega)
  have hGapF : f64IsFinite (sb0.tileF64Ws.getD 1 0#64) = true := hEval0.2.1
  have hGapNN : 0 ≤ f64ValRat (sb0.tileF64Ws.getD 1 0#64) := hEval0.2.2.1
  sym =>
    fstep; ftactic =>
      have hJe1 : J () mR := by
        apply hJ () mR; sym => fsteps_nogrp; tactic =>
          exact hErr topR mmWs _ htopRL hmmWsL (by framecalc)
      clear hJ
      sym =>
        fsteps_nogrp; ftactic =>
          have hcd : l0c1HasCompDist st0.flags = true := by
            have hcb : compDB = true := by assumption
            rw [← hCompDEq]; exact hcb
          have hcompLen : compWs.length = P.p := hcompL hcd
          have hcidLt : cidBV.toNat < st0.nComps.toNat := by omega
          have hgLt : gBV.toNat < 64 := by
            have h64 : ((64 : BitVec 64)).toNat = 64 := rfl; omega
          let gF : Fin 64 := ⟨gBV.toNat, hgLt⟩
          have hgFree : ((mmBV >>> gF.val) &&& 1#64) = 0#64 := by
            dsimp only [gF]; assumption
          obtain ⟨_, hCompEx, _⟩ := applyLoopRo_lift hmR hRo
          obtain ⟨Rc, hRc⟩ := hCompEx hcd
          refine wp_loop_inv (ts := [i64, f64, i64])
            (fun (_, bestDh, jBV, ()) mJ =>
              mJ = mR ∧ jBV.toNat ≤ P.p ∧
              f64IsFinite bestDh = true ∧ 0 ≤ f64ValRat bestDh ∧
              (∀ k : Fin P.p, k.val < jBV.toNat → compId k = cidBV.toNat →
                (mkTopNode P.p topR mmBV).raw k = 0#8 ∨
                (mkTopNode P.p topR mmBV).raw k = 1#8) ∧
              (0 < f64ValRat bestDh →
                ∃ j1 : Fin P.p, compId j1 = cidBV.toNat ∧
                  (mkTopNode P.p topR mmBV).raw j1 = 0#8 ∧
                  f64ValRat (sb0.tmpBetaWs.getD j1.val 0#64) = f64ValRat bestDh))
            (fun (_, _, jBV, ()) _ => P.p - jBV.toNat)
            (fun J1 hJ1 => by
              sym => fsteps_nogrp; tactic =>
                exact ⟨rfl, by omega, f64IsFinite_zero,
                  by rw [h0Val]; decide,
                  fun _ hlt => by omega, fun hpos => by rw [h0Val] at hpos; grind⟩)
            (fun J1 (uCnt, bestDh, jBV, ()) mJ ⟨hmJ, hjLe, hBestF, hBestNN, hNoF1, hBestWit⟩ ih1 =>
              ?_)
          subst mJ
          by_cases hjDone : P.p ≤ jBV.toNat
          · -- Exit Loop 1 (`j == p`): check `u_cnt ≥ 2 ∧ best_dh > gap_hi`, then tag `UNDEC`
            have hjEq : jBV.toNat = P.p := by omega
            sym =>
              fsteps_nogrp; fstep; ftactic =>
                have hJe2 : J () mR := by
                  apply hJ () mR; sym => fsteps_nogrp; tactic =>
                    exact hErr topR mmWs _ htopRL hmmWsL (by framecalc)
                clear hJ
                sym =>
                  fsteps_nogrp; ftactic =>
                    have hBestGt : f64ValRat (sb0.tileF64Ws.getD 1 0#64) < f64ValRat bestDh :=
                      (fcmpLeaf_eq_rat_gt hBestF hGapF).mp (by assumption)
                    obtain ⟨j1, hcj1, hu1, hdj1⟩ := hBestWit (by grind)
                    have hMtagEq : BitVec.setWidth 8 (3#64 + gBV) =
                        BitVec.ofNat 8 (3 + gF.val) := bv8_setWidth8_3_add gBV hgLt
                    have hmRSh := applyLoopMem_to_noTopSh hmR
                    refine wp_loop_inv (ts := [i64])
                      (fun (j2BV, ()) m2 =>
                        ∃ topJ : List (BitVec 8),
                          (array (t := i8) topPtr topJ ⋆
                            applyLoopNoTopSh stPtr st0 sb0 mmWs RsaRest ⋆ R) m2 ∧
                          topJ.length = bwenAlign8 P.p ∧ j2BV.toNat ≤ P.p ∧
                          ∀ k : Fin P.p, topJ.getD k.val 0#8 =
                            if k.val < j2BV.toNat ∧ compId k = cidBV.toNat ∧
                              (mkTopNode P.p topR mmBV).raw k = 0#8
                            then BitVec.ofNat 8 (3 + gF.val)
                            else (mkTopNode P.p topR mmBV).raw k)
                      (fun (j2BV, ()) _ => P.p - j2BV.toNat)
                      (fun J2 hJ2 => by
                        sym => fsteps_nogrp; tactic =>
                          exact ⟨topR, hmRSh, htopRL, by omega,
                            fun k => by simp [mkTopNode]⟩)
                      (fun J2 (j2BV, ()) m2 ⟨topJ, hm2, htopJL, hj2Le, htopJEq⟩ ih2 => ?_)
                    by_cases hj2Done : P.p ≤ j2BV.toNat
                    · -- Exit Loop 2 (`j2 == p`): update `stack_mm[sp - 1] = mm | (1 << g)`
                      have hj2Eq : j2BV.toNat = P.p := by omega
                      have hm2Full := applyLoopMem_of_noTopSh hm2
                      clear hm2
                      have hModG : gBV.toNat % 64 = gF.val := Nat.mod_eq_of_lt hgLt
                      sym =>
                        fsteps_nogrp; tactic =>
                          let mmNew := mmBV ||| (1#64 <<< gF.val)
                          let mmWsNew := mmWs.set (st0.sp.toNat - 1) mmNew
                          have hNoF1All : ∀ k : Fin P.p, compId k = cidBV.toNat →
                              (mkTopNode P.p topR mmBV).raw k = 0#8 ∨
                              (mkTopNode P.p topR mmBV).raw k = 1#8 :=
                            fun k hc => hNoF1 k (by omega) hc
                          have hWit : ∃ jw : Fin P.p, compId jw = cidBV.toNat ∧
                              (mkTopNode P.p topR mmBV).raw jw = 0#8 ∧
                              f64ValRat (sb0.tileF64Ws.getD 1 0#64) <
                                f64ValRat (sb0.tmpBetaWs.getD jw.val 0#64) :=
                            ⟨j1, hcj1, hu1, by rw [hdj1]; exact hBestGt⟩
                          have hStep := apply_mp_comp_step hVal hcd (by omega) htolNN hmuNN
                            hPoolFull hPoolPhi hwf0 hCb0 hEval0 hInvCur hRef cidBV.toNat hcidLt
                            gF hgFree hNoF1All hWit
                            (ndNew := mkTopNode P.p topJ mmNew)
                            (fun k => by
                              dsimp only [mkTopNode]; rw [htopJEq k]
                              dsimp only [compId, mkTopNode]
                              have hlt : k.val < j2BV.toNat := by omega
                              simp [hlt])
                            rfl
                          rw [hModG]
                          refine hCont mmNew topJ mmWsNew _ (by
                              dsimp only [mmWsNew, mmNew]; rw [← hspm1, ← hModG]; framecalc)
                            htopJL (by simp [mmWsNew, hmmWsL])
                            (by dsimp only [mmWsNew]
                                rw [list_set_getD_eq _ _ _ _ _ (by omega)]; simp)
                            (fun k hk => by
                              dsimp only [mmWsNew]
                              rw [list_set_getD_eq _ _ _ _ _ (by omega)]
                              simp only [show k ≠ st0.sp.toNat - 1 by omega, ↓reduceIte]
                              exact hmmRest k hk)
                            hStep.1 hStep.2
                    · -- Body Loop 2 (`j2 < p`)
                      have hj2Lt : j2BV.toNat < P.p := by omega
                      have hj2Add1 := bv64_add1_toNat j2BV (by omega)
                      have hRo2 := certRo_lift (m := m2)
                        (P := array (t := i8) topPtr topJ ⋆
                          applyLoopNoTopSh stPtr st0 sb0 mmWs RsaRest)
                        (by framecalc using hm2) hRo
                      obtain ⟨_, hComp2, _⟩ := hRo2
                      obtain ⟨Rc2, hRc2⟩ := hComp2 hcd
                      sym =>
                        fsteps_nogrp; fstep; ftactic =>
                          have hJ2Step : ∀ (topJ' : List (BitVec 8)) (m2' : Mem 64),
                              (array (t := i8) topPtr topJ' ⋆
                                applyLoopNoTopSh stPtr st0 sb0 mmWs RsaRest ⋆ R) m2' →
                              topJ'.length = bwenAlign8 P.p →
                              (∀ k : Fin P.p, topJ'.getD k.val 0#8 =
                                if k.val < j2BV.toNat + 1 ∧ compId k = cidBV.toNat ∧
                                  (mkTopNode P.p topR mmBV).raw k = 0#8
                                then BitVec.ofNat 8 (3 + gF.val)
                                else (mkTopNode P.p topR mmBV).raw k) →
                              J () m2' := fun topJ' m2' hm2' hL' hEq' =>
                            hJ () m2' (by
                              sym =>
                                fsteps_nogrp
                                · tactic => rw [hj2Add1]; omega
                                · tactic =>
                                    exact ⟨topJ', hm2', hL', by rw [hj2Add1]; omega,
                                      fun k => by rw [hj2Add1]; exact hEq' k⟩)
                          clear hJ
                          sym =>
                            fsteps_nogrp
                            · -- `comp_id[j2] == cid ∧ top[j2] == 0`: set `top[j2] = mtag`
                              tactic =>
                                let topJ' := topJ.set j2BV.toNat (BitVec.ofNat 8 (3 + gF.val))
                                refine hJ2Step topJ' _ (by
                                    dsimp only [topJ']; rw [← hMtagEq]; framecalc)
                                  (by simp [topJ', htopJL]) fun k => ?_
                                dsimp only [topJ']
                                rw [list_set_getD_eq _ _ _ _ _ (by omega)]
                                by_cases hkj : k.val = j2BV.toNat
                                · have hck : compId k = cidBV.toNat := by
                                    dsimp only [compId]; simp only [hcd, ↓reduceIte]
                                    rw [hkj, ← getElem_eq_getD compWs 0#64 (by omega) rfl]
                                    exact congrArg BitVec.toNat (by assumption)
                                  have hraw0 : (mkTopNode P.p topR mmBV).raw k = 0#8 := by
                                    have hcur0 : topJ.getD k.val 0#8 = 0#8 := by
                                      rw [hkj, ← getElem_eq_getD topJ 0#8 (by omega) rfl]
                                      exact bv8_eq_of_setWidth32_eq (b := 0#8) (by assumption)
                                    rw [htopJEq k] at hcur0
                                    have hnl : ¬(k.val < j2BV.toNat) := by omega
                                    simpa [hnl] using hcur0
                                  simp [hkj, hck, hraw0]
                                · simp only [hkj, ↓reduceIte]; rw [htopJEq k]
                                  have hiff : (k.val < j2BV.toNat) ↔
                                      (k.val < j2BV.toNat + 1) := by omega
                                  simp only [hiff]
                            · -- `comp_id[j2] == cid ∧ top[j2] ≠ 0`
                              tactic =>
                                refine hJ2Step topJ m2 hm2 htopJL fun k => ?_
                                rw [htopJEq k]
                                by_cases hkj : k.val = j2BV.toNat
                                · have hrawNe0 : (mkTopNode P.p topR mmBV).raw k ≠ 0#8 := by
                                    intro h0
                                    have hcur : topJ.getD k.val 0#8 = 0#8 := by
                                      rw [htopJEq k]
                                      have hnl : ¬(k.val < j2BV.toNat) := by omega
                                      simpa [hnl] using h0
                                    rw [hkj, ← getElem_eq_getD topJ 0#8 (by omega) rfl] at hcur
                                    have hne : BitVec.setWidth 32 (topJ[j2BV.toNat]'(by omega)) ≠
                                        0#32 := by assumption
                                    exact hne (by rw [hcur]; rfl)
                                  simp [hrawNe0]
                                · have hiff : (k.val < j2BV.toNat) ↔
                                      (k.val < j2BV.toNat + 1) := by omega
                                  simp only [hiff]
                            · -- `comp_id[j2] ≠ cid`
                              tactic =>
                                refine hJ2Step topJ m2 hm2 htopJL fun k => ?_
                                rw [htopJEq k]
                                by_cases hkj : k.val = j2BV.toNat
                                · have hnc : compId k ≠ cidBV.toNat := by
                                    intro heq
                                    dsimp only [compId] at heq
                                    simp only [hcd, ↓reduceIte] at heq
                                    rw [hkj, ← getElem_eq_getD compWs 0#64 (by omega) rfl] at heq
                                    exact (by assumption : compWs[j2BV.toNat]'(by omega) ≠ cidBV)
                                      (BitVec.eq_of_toNat_eq heq)
                                  simp [hnc]
                                · have hiff : (k.val < j2BV.toNat) ↔
                                      (k.val < j2BV.toNat + 1) := by omega
                                  simp only [hiff]
          · -- Body Loop 1 (`j < p`)
            have hjLt : jBV.toNat < P.p := by omega
            have hjAdd1 := bv64_add1_toNat jBV (by omega)
            sym =>
              fsteps_nogrp; fstep; ftactic =>
                have hJ1Step : ∀ (uCnt' bestDh' : BitVec 64),
                    (f64IsFinite bestDh' = true ∧ 0 ≤ f64ValRat bestDh' ∧
                     (∀ k : Fin P.p, k.val < jBV.toNat + 1 → compId k = cidBV.toNat →
                       (mkTopNode P.p topR mmBV).raw k = 0#8 ∨
                       (mkTopNode P.p topR mmBV).raw k = 1#8) ∧
                     (0 < f64ValRat bestDh' →
                       ∃ j1 : Fin P.p, compId j1 = cidBV.toNat ∧
                         (mkTopNode P.p topR mmBV).raw j1 = 0#8 ∧
                         f64ValRat (sb0.tmpBetaWs.getD j1.val 0#64) = f64ValRat bestDh')) →
                    J (uCnt', bestDh', ()) mR := fun uCnt' bestDh' ⟨hF', hNN', hNF', hW'⟩ =>
                  hJ (uCnt', bestDh', ()) mR (by
                    sym =>
                      fsteps_nogrp
                      · tactic => rw [hjAdd1]; omega
                      · tactic =>
                          exact ⟨rfl, by rw [hjAdd1]; omega, hF', hNN',
                            fun k hlt => hNF' k (by rw [hjAdd1] at hlt; exact hlt), hW'⟩)
                clear hJ
                sym =>
                  fsteps_nogrp
                  · -- `comp_id[j] == cid`: check `top[j] ≠ 2 ∧ top[j] < 3`
                    fstep; ftactic =>
                      have hJeL1 : J () mR := by
                        apply hJ () mR; sym => fsteps_nogrp; tactic =>
                          exact hErr topR mmWs _ htopRL hmmWsL (by framecalc)
                      clear hJ
                      sym =>
                        fsteps
                        · -- `top[j] == 0 ∧ dj > best_dh`: update `best_dh := dj`
                          tactic =>
                            let kJ : Fin P.p := ⟨jBV.toNat, hjLt⟩
                            have huJ : (mkTopNode P.p topR mmBV).raw kJ = 0#8 := by
                              dsimp only [mkTopNode, kJ]
                              rw [← getElem_eq_getD topR 0#8 (by omega) rfl]
                              exact bv8_eq_of_setWidth32_eq (b := 0#8) (by assumption)
                            have hckJ : compId kJ = cidBV.toNat := by
                              dsimp only [compId, kJ]; simp only [hcd, ↓reduceIte]
                              rw [← getElem_eq_getD compWs 0#64 (by omega) rfl]
                              exact congrArg BitVec.toNat (by assumption)
                            have hdjP := hEval0.2.2.2.2.2.2.2.2.1 kJ (hRef.2.2.1 kJ huJ)
                            have hdjF : f64IsFinite (sb0.tmpBetaWs[jBV.toNat]'(by omega)) =
                                true := by
                              rw [getElem_eq_getD sb0.tmpBetaWs 0#64 (by omega) rfl]; exact hdjP.1
                            have hdjNN : 0 ≤ f64ValRat (sb0.tmpBetaWs[jBV.toNat]'(by omega)) := by
                              rw [getElem_eq_getD sb0.tmpBetaWs 0#64 (by omega) rfl]; exact hdjP.2.1
                            refine ⟨hdjF, hdjNN, fun k hlt hc => ?_, fun _ => ?_⟩
                            · by_cases hkj : k.val = jBV.toNat
                              · have hkEq : k = kJ := Fin.ext hkj; subst hkEq; exact Or.inl huJ
                              · exact hNoF1 k (by omega) hc
                            · exact ⟨kJ, hckJ, huJ,
                                by rw [← getElem_eq_getD sb0.tmpBetaWs 0#64 (by omega) rfl]⟩
                        · -- `top[j] == 0 ∧ ¬(dj > best_dh)`: keep `best_dh`
                          tactic =>
                            let kJ : Fin P.p := ⟨jBV.toNat, hjLt⟩
                            have huJ : (mkTopNode P.p topR mmBV).raw kJ = 0#8 := by
                              dsimp only [mkTopNode, kJ]
                              rw [← getElem_eq_getD topR 0#8 (by omega) rfl]
                              exact bv8_eq_of_setWidth32_eq (b := 0#8) (by assumption)
                            refine ⟨hBestF, hBestNN, fun k hlt hc => ?_, hBestWit⟩
                            by_cases hkj : k.val = jBV.toNat
                            · have hkEq : k = kJ := Fin.ext hkj; subst hkEq; exact Or.inl huJ
                            · exact hNoF1 k (by omega) hc
                        · -- `top[j] ≠ 0`: `top[j] = 1`
                          tactic =>
                            let kJ : Fin P.p := ⟨jBV.toNat, hjLt⟩
                            have h01 : (mkTopNode P.p topR mmBV).raw kJ = 0#8 ∨
                                (mkTopNode P.p topR mmBV).raw kJ = 1#8 := by
                              dsimp only [mkTopNode, kJ]
                              rw [← getElem_eq_getD topR 0#8 (by omega) rfl]
                              exact bv8_eq_0_or_1_of_lt3_ne2 (by assumption) (by assumption)
                            refine ⟨hBestF, hBestNN, fun k hlt hc => ?_, hBestWit⟩
                            by_cases hkj : k.val = jBV.toNat
                            · have hkEq : k = kJ := Fin.ext hkj; subst hkEq; exact h01
                            · exact hNoF1 k (by omega) hc
                  · -- `comp_id[j] ≠ cid`
                    tactic =>
                      refine ⟨hBestF, hBestNN, fun k hlt hc => ?_, hBestWit⟩
                      by_cases hkj : k.val = jBV.toNat
                      · exfalso
                        dsimp only [compId] at hc
                        simp only [hcd, ↓reduceIte] at hc
                        rw [hkj, ← getElem_eq_getD compWs 0#64 (by omega) rfl] at hc
                        exact (by assumption : compWs[jBV.toNat]'(by omega) ≠ cidBV)
                          (BitVec.eq_of_toNat_eq hc)
                      · exact hNoF1 k (by omega) hc

/-! ## 4. Main WP Proof for `l0c1_apply_screen_ops` -/

public section

theorem l0c1_apply_screen_ops_wp (Γ : Env)
    (hAddLo : Γ.Has "f64_add_lo" f64AddLoSpec)
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec)
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiPosSpec) :
    ∀ xs m Q X, l0c1ApplyScreenOpsSpec xs m Q X →
      Func.wp Γ l0c1_apply_screen_ops_body xs m Q X := by
  rintro ⟨pBV, lam0Ptr, compPtr, fixIdxPtr, nFixBV, stPtr, ⟨⟩⟩ mem Q X
    ⟨P, lam0Ws, compWs, fixWs, st0, sb0, tol, extra, R, hm, hRo, hpEq, hp1, hpM, hlam0L, hcompL,
     hnFixFit, hnFixLe2P, hsbWf, hStrEq, _hKLe, hM1, _hMM, hplEq, hspPos, hspLe, hmdLe,
     htc0, htolNN, _hmuF, hmuNN, ⟨hValid, _hlam0Fin, hInv0, hCb0, hEval0⟩, hQ⟩
  unfold Func.wp l0c1_apply_screen_ops_body
  have hp16k : P.p ≤ 16384 := by unfold l0c1MaxP at hpM; exact hpM
  have hStrGeP : P.p ≤ bwenAlign8 P.p := by unfold bwenAlign8; omega
  have h0BV : ((0 : BitVec 64)).toNat = 0 := rfl
  have hPtSelf : L0C1PtEq st0 st0 := l0c1PtEq_refl st0
  have hSaL : sb0.stackAssignBs.length = st0.maxDepth.toNat * bwenAlign8 P.p :=
    hsbWf.2.2.2.2.2.1
  have hMmL : sb0.stackMmWs.length = st0.maxDepth.toNat := hsbWf.2.2.2.2.2.2.1
  have hTfL : sb0.tileF64Ws.length = 128 := hsbWf.2.2.2.2.2.2.2.2.2.1
  have hMmaxL : sb0.tileMpMaxWs.length = l0c1TileB * 64 :=
    hsbWf.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hMcntL : sb0.tileMpCntWs.length = l0c1TileB * 64 :=
    hsbWf.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hCjL : sb0.cjWs.length = P.p := hsbWf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hTmpL : sb0.tmpBetaWs.length = P.p := hsbWf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hProdStack : st0.maxDepth.toNat * bwenAlign8 P.p < 2 ^ 40 := by
    have h1 : bwenAlign8 P.p ≤ 16392 := by unfold bwenAlign8; omega
    have h2 : st0.maxDepth.toNat ≤ 16386 := by omega
    have := Nat.mul_le_mul h2 h1; omega
  have hspm1 : (st0.sp - 1#64).toNat = st0.sp.toNat - 1 := by
    rw [BitVec.toNat_sub, show (1#64 : BitVec 64).toNat = 1 from rfl]; omega
  let lam0 : RVec P.p := fun k => f64ValRat (lam0Ws.getD k.val 0#64)
  let compId : Fin P.p → Nat := fun k =>
    if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0
  let pool := decodePool P.p sb0.poolPHiWs sb0.poolBetaWs st0.poolLen.toNat
  let nd0 := decodeL0C1Node P.p (bwenAlign8 P.p) sb0.stackAssignBs sb0.stackMmWs (st0.sp.toNat - 1)
  let restStack := decodeL0C1Stack P.p (bwenAlign8 P.p) sb0.stackAssignBs sb0.stackMmWs
    (st0.sp.toNat - 1)
  have hStackDecomp :
      decodeL0C1Stack P.p st0.stride.toNat sb0.stackAssignBs sb0.stackMmWs st0.sp.toNat =
        nd0 :: restStack := by
    rw [hStrEq, show st0.sp.toNat = (st0.sp.toNat - 1) + 1 by omega]; rfl
  rw [hStackDecomp] at hInv0
  have hwf0 : L0C1NodeWf st0.flags compId nd0 := hInv0.2.1 nd0 List.mem_cons_self
  have hCb0' : CachedDualBound P lam0 nd0 (sb0.tileF64Ws.getD 0 0#64) sb0.cjWs := by
    rwa [hStrEq] at hCb0
  have hEval0' : EvalCjTopPost P lam0 st0.flags st0.nComps.toNat st0.cardK.toNat st0.poolM.toNat
      compId nd0 sb0.poolPHiWs (sb0.tileF64Ws.getD 0 0#64) (sb0.tileF64Ws.getD 2 0#64)
      st0.cert.D_lo sb0.tileF64Ws sb0.tileClGWs sb0.tileMpMaxWs sb0.tileMpCntWs
      sb0.cjWs sb0.tmpBetaWs := by rwa [hStrEq] at hEval0
  let topPtr : BitVec 64 := st0.pStackAssign + (st0.sp - 1#64) * st0.stride
  let topInit : List (BitVec 8) :=
    (sb0.stackAssignBs.drop ((st0.sp.toNat - 1) * bwenAlign8 P.p)).take (bwenAlign8 P.p)
  let RsaRest : Mem 64 → Prop := Shield
    (array (t := i8) st0.pStackAssign
        (sb0.stackAssignBs.take ((st0.sp.toNat - 1) * bwenAlign8 P.p)) ⋆
      array (t := i8)
        (st0.pStackAssign + BitVec.ofNat 64 ((st0.sp.toNat - 1) * bwenAlign8 P.p + bwenAlign8 P.p))
        (sb0.stackAssignBs.drop ((st0.sp.toNat - 1) * bwenAlign8 P.p + bwenAlign8 P.p)))
  have htopInitL : topInit.length = bwenAlign8 P.p :=
    i8_row_take_len hSaL (by omega)
  have htopInitEq : mkTopNode P.p topInit nd0.mm = nd0 := by
    unfold mkTopNode nd0 decodeL0C1Node; congr 1
    funext k; dsimp only [topInit]
    exact i8_row_take_getD (by omega)
  have hSaSplit := array_i8_row_split (base := st0.pStackAssign) (bs := sb0.stackAssignBs)
    (rows := st0.maxDepth.toNat) (stride := bwenAlign8 P.p)
    (rBV := st0.sp - 1#64) (sBV := st0.stride)
    hSaL (by rw [hspm1]; omega) hStrEq hProdStack
  rw [hspm1] at hSaSplit
  have hmSplit : (applyStCells stPtr st0 st0.cert.err_code ⋆
      array64 st0.pPoolPHi sb0.poolPHiWs ⋆ array64 st0.pPoolBeta sb0.poolBetaWs ⋆
      array64 st0.pWork2n sb0.w2nWs ⋆ array64 st0.pColNormHi sb0.colNormHiWs ⋆
      array (t := i8) st0.pColNormOk sb0.colNormOkBs ⋆
      array (t := i8) topPtr topInit ⋆ RsaRest ⋆
      array64 st0.pStackMm sb0.stackMmWs ⋆
      array (t := i8) st0.pTileAssign sb0.tileAssignBs ⋆
      array64 st0.pTileTheta sb0.tileThetaWs ⋆ array64 st0.pTileF64 sb0.tileF64Ws ⋆
      array64 st0.pTileU64 sb0.tileU64Ws ⋆ array64 st0.pTileClG sb0.tileClGWs ⋆
      array64 st0.pTileMpMax sb0.tileMpMaxWs ⋆ array64 st0.pTileMpCnt sb0.tileMpCntWs ⋆
      array64 st0.pCjBuf sb0.cjWs ⋆ array64 st0.pTmpBeta sb0.tmpBetaWs ⋆ R) mem := by
    unfold L0C1StateMem at hm
    rw [l0c1StMem_split_apply, hSaSplit] at hm
    dsimp only [topPtr, topInit, RsaRest]; unfold Shield
    framecalc using hm
  have hPackState : ∀ (errC : BitVec 64) (top' : List (BitVec 8)) (mmWs' : List (BitVec 64))
      (m' : Mem 64),
      top'.length = bwenAlign8 P.p → mmWs'.length = st0.maxDepth.toNat →
      applyLoopMem stPtr topPtr st0 sb0 errC top' mmWs' RsaRest R m' →
      let sa' := sb0.stackAssignBs.take ((st0.sp.toNat - 1) * bwenAlign8 P.p) ++
        top' ++ sb0.stackAssignBs.drop ((st0.sp.toNat - 1) * bwenAlign8 P.p + bwenAlign8 P.p)
      L0C1BufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat
        { sb0 with stackAssignBs := sa', stackMmWs := mmWs' } ∧
      (L0C1StateMem stPtr { st0 with cert := { st0.cert with err_code := errC } }
        { sb0 with stackAssignBs := sa', stackMmWs := mmWs' } ⋆ R) m' := by
    intro errC top' mmWs' m' htopL' hmmL' hm'
    have hRej := array_i8_row_rejoin (base := st0.pStackAssign) (bs := sb0.stackAssignBs)
      (rowNew := top') (rows := st0.maxDepth.toNat) (stride := bwenAlign8 P.p)
      (rBV := st0.sp - 1#64) (sBV := st0.stride)
      hSaL htopL' (by rw [hspm1]; omega) hStrEq hProdStack
    rw [hspm1] at hRej
    refine ⟨⟨hsbWf.1, hsbWf.2.1, hsbWf.2.2.1, hsbWf.2.2.2.1, hsbWf.2.2.2.2.1,
      hRej.1, hmmL', hsbWf.2.2.2.2.2.2.2.1, hsbWf.2.2.2.2.2.2.2.2.1, hsbWf.2.2.2.2.2.2.2.2.2.1,
      hsbWf.2.2.2.2.2.2.2.2.2.2.1, hsbWf.2.2.2.2.2.2.2.2.2.2.2.1,
      hsbWf.2.2.2.2.2.2.2.2.2.2.2.2.1, hsbWf.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hsbWf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hsbWf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩, ?_⟩
    unfold L0C1StateMem
    rw [← l0c1StMem_join_apply stPtr st0 errC]
    unfold applyLoopMem applyLoopSh Shield at hm'
    have hSaEq : array (t := i8) st0.pStackAssign
        (sb0.stackAssignBs.take ((st0.sp.toNat - 1) * bwenAlign8 P.p) ++ top' ++
          sb0.stackAssignBs.drop ((st0.sp.toNat - 1) * bwenAlign8 P.p + bwenAlign8 P.p)) =
        (array (t := i8) topPtr top' ⋆ RsaRest) := by
      dsimp only [topPtr, RsaRest]; unfold Shield; exact hRej.2.2.symm
    rw [hSaEq]; framecalc using hm'
  have hErrLoop : ∀ (top' : List (BitVec 8)) (mmWs' : List (BitVec 64)) (m' : Mem 64),
      top'.length = bwenAlign8 P.p → mmWs'.length = st0.maxDepth.toNat →
      applyLoopMem stPtr topPtr st0 sb0 8#64 top' mmWs' RsaRest R m' →
      Q (false, ()) m' := fun top' mmWs' m' htopL' hmmL' hm' => by
    let sa' := sb0.stackAssignBs.take ((st0.sp.toNat - 1) * bwenAlign8 P.p) ++
      top' ++ sb0.stackAssignBs.drop ((st0.sp.toNat - 1) * bwenAlign8 P.p + bwenAlign8 P.p)
    have ⟨hwf', hmem'⟩ := hPackState 8#64 top' mmWs' m' htopL' hmmL' hm'
    exact hQ false { st0 with cert := { st0.cert with err_code := 8#64 } }
      { sb0 with stackAssignBs := sa', stackMmWs := mmWs' } m'
      hPtSelf rfl rfl htc0 rfl rfl rfl rfl rfl rfl rfl rfl rfl hwf' hmem' (fun h => nomatch h)
  clear hm
  sym =>
    fsteps_nogrp; ftactic =>
      have hmLoop0 : applyLoopMem stPtr topPtr st0 sb0 st0.cert.err_code topInit sb0.stackMmWs
          RsaRest R mem := by
        unfold applyLoopMem applyLoopSh Shield; framecalc using hmSplit
      have hmmInitEq : sb0.stackMmWs[st0.sp.toNat - 1]'(by omega) = nd0.mm :=
        getElem_eq_getD sb0.stackMmWs 0#64 (by omega) rfl
      have hgapEq : sb0.tileF64Ws[1]'(by omega) = sb0.tileF64Ws.getD 1 0#64 :=
        getElem_eq_getD sb0.tileF64Ws 0#64 (by omega) rfl
      have hmuEq : sb0.tileF64Ws[2]'(by omega) = sb0.tileF64Ws.getD 2 0#64 :=
        getElem_eq_getD sb0.tileF64Ws 0#64 (by omega) rfl
      have hCompDEq : ((st0.flags &&& 2#64) != 0#64) = l0c1HasCompDist st0.flags := rfl
      clear hmSplit
      refine wp_loop_inv (ts := [i64, i64])
        (fun (mmBV, rBV, ()) mR =>
          ∃ (topR : List (BitVec 8)) (mmWs : List (BitVec 64)),
            applyLoopMem stPtr topPtr st0 sb0 st0.cert.err_code topR mmWs RsaRest R mR ∧
            topR.length = bwenAlign8 P.p ∧ mmWs.length = st0.maxDepth.toNat ∧
            rBV.toNat ≤ nFixBV.toNat ∧
            mmWs.getD (st0.sp.toNat - 1) 0#64 = mmBV ∧
            (∀ k < st0.sp.toNat - 1, mmWs.getD k 0#64 = sb0.stackMmWs.getD k 0#64) ∧
            L0C1PoolInv P lam0 st0.flags st0.cardK.toNat (f64ValRat st0.deltaMin) compId
              st0.poolM.toNat pool tol (mkTopNode P.p topR mmBV :: restStack) [] extra ∧
            ScreenRefine nd0 (mkTopNode P.p topR mmBV))
        (fun (_, rBV, ()) _ => nFixBV.toNat - rBV.toNat)
        (fun Jr hJr => by
          sym => fsteps_nogrp; tactic =>
            rw [hmmInitEq]
            exact ⟨topInit, sb0.stackMmWs, hmLoop0, htopInitL, hMmL, by omega,
              rfl, fun _ _ => rfl, htopInitEq ▸ hInv0, htopInitEq ▸ screenRefine_refl nd0⟩)
        (fun Jr (mmBV, rBV, ()) mR
          ⟨topR, mmWs, hmR, htopRL, hmmWsL, hrLe, hmmTop, hmmRest, hInvCur, hRef⟩ ih => ?_)
      by_cases hrDone : nFixBV.toNat ≤ rBV.toNat
      · -- Exit `r < n_fix` loop: rejoin stack top, preserve `L0C1PoolInv` + `CachedDualBound`!
        sym =>
          fsteps_nogrp; tactic =>
            have hRej := array_i8_row_rejoin (base := st0.pStackAssign) (bs := sb0.stackAssignBs)
              (rowNew := topR) (rows := st0.maxDepth.toNat) (stride := bwenAlign8 P.p)
              (rBV := st0.sp - 1#64) (sBV := st0.stride)
              hSaL htopRL (by rw [hspm1]; omega) hStrEq hProdStack
            rw [hspm1] at hRej
            have ⟨hwfFin, hmemFin⟩ := hPackState st0.cert.err_code topR mmWs mR htopRL hmmWsL hmR
            let saFin := sb0.stackAssignBs.take ((st0.sp.toNat - 1) * bwenAlign8 P.p) ++
              topR ++ sb0.stackAssignBs.drop ((st0.sp.toNat - 1) * bwenAlign8 P.p + bwenAlign8 P.p)
            refine hQ true { st0 with cert := { st0.cert with err_code := st0.cert.err_code } }
              { sb0 with stackAssignBs := saFin, stackMmWs := mmWs } mR
              hPtSelf rfl rfl htc0 rfl rfl rfl rfl rfl rfl rfl rfl rfl hwfFin hmemFin fun _ => ?_
            have hTopEq : decodeL0C1Node P.p (bwenAlign8 P.p) saFin mmWs (st0.sp.toNat - 1) =
                mkTopNode P.p topR mmBV := by
              unfold decodeL0C1Node mkTopNode; rw [hmmTop]; congr 1
              funext k; dsimp only [saFin]
              rw [hRej.2.1 (st0.sp.toNat - 1) (by omega) k.val (by omega)]; simp
            have hStackEq : decodeL0C1Stack P.p st0.stride.toNat saFin mmWs st0.sp.toNat =
                mkTopNode P.p topR mmBV :: restStack := by
              rw [hStrEq, show st0.sp.toNat = (st0.sp.toNat - 1) + 1 by omega]
              simp only [decodeL0C1Stack]; rw [hTopEq]; congr 1
              refine decodeL0C1Stack_congr (st0.sp.toNat - 1) (fun r hr j => ?_) hmmRest
              dsimp only [saFin]
              rw [hRej.2.1 r (by omega) j.val (by omega)]
              simp [show r ≠ st0.sp.toNat - 1 by omega]
            dsimp only
            rw [hStackEq, hStrEq, hTopEq]
            exact ⟨hInvCur, screenRefine_cachedDualBound hRef hCb0'⟩
      · -- Body `r < n_fix`: decode `(kind, arg)` and dispatch to the 4 verified branch proofs!
        have hrLt : rBV.toNat < nFixBV.toNat := by omega
        have hrAdd1 := bv64_add1_toNat rBV (by omega)
        have hRoR := certRo_lift (m := mR)
          (P := cell64 (stPtr + 32#64) st0.cert.err_code ⋆ cell64 (stPtr + 104#64) st0.pStackMm ⋆
            cell64 (stPtr + 152#64) st0.pTileMpMax ⋆ cell64 (stPtr + 160#64) st0.pTileMpCnt ⋆
            cell64 (stPtr + 168#64) st0.pCjBuf ⋆ cell64 (stPtr + 176#64) st0.pTmpBeta ⋆
            cell64 (stPtr + 216#64) st0.nComps ⋆ cell64 (stPtr + 248#64) st0.sp ⋆
            array (t := i8) topPtr topR ⋆ array64 st0.pStackMm mmWs ⋆
            array64 st0.pTileMpMax sb0.tileMpMaxWs ⋆ array64 st0.pTileMpCnt sb0.tileMpCntWs ⋆
            array64 st0.pCjBuf sb0.cjWs ⋆ array64 st0.pTmpBeta sb0.tmpBetaWs ⋆
            applyLoopSh stPtr st0 sb0 RsaRest)
          (by framecalc using hmR) hRo
        obtain ⟨_, _, ⟨Rw, hRw⟩⟩ := hRoR
        sym =>
          fsteps_nogrp; fstep; ftactic =>
            have hCont0 : ∀ (mm' : BitVec 64) (top' : List (BitVec 8))
                (mmWs' : List (BitVec 64)) (m' : Mem 64),
                applyLoopMem stPtr topPtr st0 sb0 st0.cert.err_code top' mmWs' RsaRest R m' →
                top'.length = bwenAlign8 P.p → mmWs'.length = st0.maxDepth.toNat →
                mmWs'.getD (st0.sp.toNat - 1) 0#64 = mm' →
                (∀ k < st0.sp.toNat - 1, mmWs'.getD k 0#64 = sb0.stackMmWs.getD k 0#64) →
                L0C1PoolInv P lam0 st0.flags st0.cardK.toNat (f64ValRat st0.deltaMin) compId
                  st0.poolM.toNat pool tol (mkTopNode P.p top' mm' :: restStack) [] extra →
                ScreenRefine nd0 (mkTopNode P.p top' mm') →
                J (mm', ()) m' := fun mm' top' mmWs' m' hm' htopL' hmmL' htop' hrest' hinv' href' =>
              hJ (mm', ()) m' (by
                sym =>
                  fsteps_nogrp
                  · tactic => rw [hrAdd1]; omega
                  · tactic =>
                      exact ⟨top', mmWs', hm', htopL', hmmL', by rw [hrAdd1]; omega,
                        htop', hrest', hinv', href'⟩)
            clear hJ
            sym =>
              fsteps_nogrp
              · -- `kind == 0`: `FIX0`
                ftactic =>
                  rw [hgapEq, hmuEq]
                  fsplit_wp (fix0_branch_wp hAddLo hAddHi hRo hpEq hStrGeP hlam0L hCjL
                    hM1 hplEq htolNN hmuNN hValid hwf0 hCb0' hEval0' htopRL hmmWsL hmmTop hmmRest
                    hInvCur hRef hmR hErrLoop hCont0)
              · -- `kind ≠ 0`: check `kind == 1`
                fstep; ftactic =>
                  have hCont1 : ∀ (mm' : BitVec 64) (top' : List (BitVec 8))
                      (mmWs' : List (BitVec 64)) (m' : Mem 64),
                      applyLoopMem stPtr topPtr st0 sb0 st0.cert.err_code top' mmWs' RsaRest R m' →
                      top'.length = bwenAlign8 P.p → mmWs'.length = st0.maxDepth.toNat →
                      mmWs'.getD (st0.sp.toNat - 1) 0#64 = mm' →
                      (∀ k < st0.sp.toNat - 1, mmWs'.getD k 0#64 = sb0.stackMmWs.getD k 0#64) →
                      L0C1PoolInv P lam0 st0.flags st0.cardK.toNat (f64ValRat st0.deltaMin) compId
                        st0.poolM.toNat pool tol (mkTopNode P.p top' mm' :: restStack) [] extra →
                      ScreenRefine nd0 (mkTopNode P.p top' mm') →
                      J (mm', ()) m' := fun mm' top' mmWs' m' hm' h1 h2 h3 h4 h5 h6 =>
                    hJ (mm', ()) m' (by
                      sym => fsteps_nogrp; tactic =>
                        exact hCont0 mm' top' mmWs' m' hm' h1 h2 h3 h4 h5 h6)
                  clear hJ
                  sym =>
                    fsteps_nogrp
                    · -- `kind == 1`: `FIX1`
                      ftactic =>
                        rw [hgapEq]
                        fsplit_wp (fix1_branch_wp hSubLo hRo hpEq hp16k hStrGeP hcompL hTmpL
                          hM1 hplEq htolNN hmuNN hCompDEq hValid hwf0 hCb0' hEval0'
                          htopRL hmmWsL hmmTop hmmRest hInvCur hRef hmR hErrLoop hCont1)
                    · -- `kind ≠ 1`: check `kind == 2`
                      fstep; ftactic =>
                        have hCont2 : ∀ (mm' : BitVec 64) (top' : List (BitVec 8))
                            (mmWs' : List (BitVec 64)) (m' : Mem 64),
                            applyLoopMem stPtr topPtr st0 sb0 st0.cert.err_code top' mmWs'
                              RsaRest R m' →
                            top'.length = bwenAlign8 P.p → mmWs'.length = st0.maxDepth.toNat →
                            mmWs'.getD (st0.sp.toNat - 1) 0#64 = mm' →
                            (∀ k < st0.sp.toNat - 1,
                              mmWs'.getD k 0#64 = sb0.stackMmWs.getD k 0#64) →
                            L0C1PoolInv P lam0 st0.flags st0.cardK.toNat (f64ValRat st0.deltaMin)
                              compId st0.poolM.toNat pool tol
                              (mkTopNode P.p top' mm' :: restStack) [] extra →
                            ScreenRefine nd0 (mkTopNode P.p top' mm') →
                            J (mm', ()) m' := fun mm' top' mmWs' m' hm' h1 h2 h3 h4 h5 h6 =>
                          hJ (mm', ()) m' (by
                            sym => fsteps_nogrp; tactic =>
                              exact hCont1 mm' top' mmWs' m' hm' h1 h2 h3 h4 h5 h6)
                        clear hJ
                        sym =>
                          fsteps_nogrp
                          · -- `kind == 2`: `MP_COMP`
                            ftactic =>
                              rw [hgapEq]
                              fsplit_wp (mp_comp_branch_wp hRo hpEq hp16k hStrGeP hcompL hTmpL
                                hspPos hspLe hspm1 hM1 hplEq htolNN hmuNN hCompDEq hValid hwf0
                                hCb0' hEval0' htopRL hmmWsL hmmRest hInvCur hRef hmR
                                hErrLoop hCont2)
                          · -- `kind == 3`: `MP_DOM0`
                            ftactic =>
                              rw [hgapEq]
                              fsplit_wp (mp_dom0_branch_wp hSubLo hSubHi hRo hpEq hStrGeP hlam0L
                                hCjL hMmaxL hMcntL hM1 hplEq htolNN hmuNN hCompDEq hmmInitEq
                                hValid hwf0 hCb0' hEval0' htopRL hmmWsL hmmTop hmmRest
                                hInvCur hRef hmR hErrLoop hCont2)
                          · -- unknown `kind`: error
                            tactic => exact hErrLoop topR mmWs _ htopRL hmmWsL (by framecalc)

end

#assert_std3 l0c1_apply_screen_ops_wp

end LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.ApplyScreenOps
