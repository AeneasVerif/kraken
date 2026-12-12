/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Src.Acb
public import LeanQbe.T.Examples.Flint.Spec.BigNumOom
public import LeanQbe.T.Examples.Flint.Spec.Mag
public import LeanQbe.T.Examples.Flint.Spec.ArfOom
public import LeanQbe.T.Examples.Flint.Spec.ArbFull
public import LeanQbe.T.Examples.Flint.Spec.AcbFull
public import LeanQbe.T.Examples.Flint.Proofs.AcbMath
public import LeanQbe.T.Examples.Flint.Proofs.RealTrans
import LeanQbe.T.Examples.Flint.Proofs.BigNumOom
import LeanQbe.T.Examples.Flint.Proofs.ArfOom
import LeanQbe.T.Examples.Flint.Proofs.ArbModule
import LeanQbe.T.Examples.Flint.Proofs.AcbCore
import LeanQbe.T.Examples.Flint.Proofs.AcbArith
import LeanQbe.T.Examples.Flint.Proofs.AcbPolar
import LeanQbe.T.Examples.Flint.Proofs.AcbTrans
import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
import Init.Data.Rat.Lemmas
import Init.Grind.Ordered.Rat
import Init.Omega

/-!
# Closed Whole-Module FrameCalc Proof for FLINT / Arb `acb` (`182` Fns) (`Proofs/AcbModule.lean`)

Bridges all `Spec/ArbFull.lean` contracts into `Spec/AcbFull.lean`'s `AcbArbDeps` and assembles
all `32` `acb_*` FrameCalc WP proofs (`AcbCore`, `AcbArith`, `AcbPolar`, `AcbTrans`) together with
`bigNumOomSegCert` (`44` fns), `flintMagSegCert_pub` (`30` fns), `flintArfOomSegCert` (`32` fns),
and `flintArbSegCert` (`44` fns) into:
* `realTransLaws_of_ref : RealRefSpec → RealTransLaws` (`#assert_std3`)
* `flintAcbSegCert : RealTransLaws → SegCert (bigNumOomSpecs ++ flintMagSpecs ++ flintArfOomSpecs
    ++ flintArbFullSpecs) flintAcb_fns flintAcbFullSpecs` (`#assert_std3`)
* `flintAcbMod_ok : RealTransLaws → ModuleOk flintAcbFullEnv flintAcbMod` (`182` fns, `0` externs,
  `0` exits, strictly acyclic).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Flint.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.Std.BigNum
open LeanQbe.T.Std.BigNum.Src.BigRat
open LeanQbe.T.Std.BigNum.Proofs
open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Src.Mag
open LeanQbe.T.Examples.Flint.Src.Arf
open LeanQbe.T.Examples.Flint.Src.Arb
open LeanQbe.T.Examples.Flint.Src.Acb
open LeanQbe.T.Examples.Flint.Spec

/-! ## 1. Private `Spec/ArbFull` → `Spec/AcbArbDeps` Bridge Lemmas -/

private theorem arbCtxPtrs_of_acbCtxPtrs {ctx pool scr : BitVec 64} {st : PoolState}
    {cap : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hcap : cap < 2 ^ 58) (hpos : 0 < scr.toNat) (hfit : scr.toNat + cap < 2 ^ 64)
    (hm : (AcbCtxPtrs ctx pool st scr cap ⋆ R) m) :
    (ArbCtxPtrs ctx pool st scr cap ⋆ R) m := by
  obtain ⟨m1, m2, hu, hd, h1, h2⟩ := sep_iff.mp hm
  exact sep_iff.mpr ⟨m1, m2, hu, hd, ⟨hcap, hpos, hfit, h1⟩, h2⟩

private theorem acbCtxPtrs_of_arbCtxPtrs {ctx pool scr : BitVec 64} {st : PoolState}
    {cap : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (ArbCtxPtrs ctx pool st scr cap ⋆ R) m) :
    (AcbCtxPtrs ctx pool st scr cap ⋆ R) m := by
  obtain ⟨m1, m2, hu, hd, ⟨_, _, _, h1⟩, h2⟩ := sep_iff.mp hm
  exact sep_iff.mpr ⟨m1, m2, hu, hd, h1, h2⟩

private theorem acb_sep_cell64_disjoint {p v1 v2 : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (h : (cell64 p v1 ⋆ cell64 p v2 ⋆ R) m) : False := by
  have hm' : ((cell64 p v1 ⋆ cell64 p v2) ⋆ R) m := by framecalc using h
  obtain ⟨m12, _, _, _, h12, _⟩ := sep_iff.mp hm'
  obtain ⟨m1, m2, _, hd12, h1, h2⟩ := sep_iff.mp h12
  have hp1 : p ∈ m1 := by
    rw [← h1, mem_At_iff]; exact ⟨0, by simp [Int.toBytes_length], by simp⟩
  have hp2 : p ∈ m2 := by
    rw [← h2, mem_At_iff]; exact ⟨0, by simp [Int.toBytes_length], by simp⟩
  exact eq_empty_iff_forall_not_mem.mp hd12 p (by rw [inter_eq, mem_inter_iff]; exact ⟨hp1, hp2⟩)

private theorem spec_or_le {as bs : List Ty} {S1 S2 T : Spec as bs}
    (h1 : S1.Le T) (h2 : S2.Le T) : (S1.or S2).Le T :=
  fun xs m Q X h => h.elim (h1 xs m Q X) (h2 xs m Q X)

private theorem acb_arbSlot_ne_arbAt {st : PoolState} {p q : BitVec 64} {v : ArbVal}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (ArbSlot p ⋆ ArbAt st q v ⋆ R) m) : p ≠ q := by
  intro heq; subst heq
  have hs := arbSlot_unpack (by framecalc using hm : (ArbSlot p ⋆ _) m)
  obtain ⟨_, _, _, ha⟩ := arbAt_unpack (by framecalc using hs : (ArbAt st p v ⋆ _) m)
  obtain ⟨_, _, _, hu⟩ := arfSlot_unpack (by framecalc using ha : (ArfSlot p ⋆ _) m)
  obtain ⟨_, _, _, _, hv⟩ := arfAt_unpack (by framecalc using hu : (ArfAt st p _ ⋆ _) m)
  exact acb_sep_cell64_disjoint (by framecalc using hv : (cell64 p _ ⋆ cell64 p _ ⋆ _) m)

private theorem acb_arbAt_ne_arbAt {st : PoolState} {p q : BitVec 64} {vp vq : ArbVal}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (ArbAt st p vp ⋆ ArbAt st q vq ⋆ R) m) : p ≠ q :=
  acb_arbSlot_ne_arbAt (by
    have h := arbAt_to_slot_sep (by framecalc using hm : (ArbAt st p vp ⋆ _) m)
    framecalc using h : (ArbSlot p ⋆ ArbAt st q vq ⋆ R) m)

private theorem acb_arbReads_of_arbAt {st : PoolState} {p : BitVec 64} {v : ArbVal}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (ArbAt st p v ⋆ R) m) : ArbReads st m p v := by
  obtain ⟨mv, rv, hrel, hu⟩ := arbAt_unpack hm
  obtain ⟨man, exp, sp, hwfA, ha⟩ := arfAt_unpack (by framecalc using hu : (ArfAt st p mv ⋆ _) m)
  have hrf : ArfReads st m p mv :=
    ⟨man, exp, sp, hwfA, loadVal_cell64 (by framecalc using ha),
      loadVal_cell64 (by framecalc using ha), loadVal_cell64 (by framecalc using ha)⟩
  have hrm : MagReads m (p + 24#64) rv :=
    ⟨ArfAt st p mv ⋆ R, by framecalc using hu⟩
  cases v with
  | ball b => exact ⟨mv, rv, hrel, hrf, hrm⟩
  | indet => exact ⟨mv, rv, hrel, hrf, hrm⟩

private theorem arbVal_neg_contains {v : ArbVal} {r : CReal} (h : v.contains r) :
    v.neg.contains (-r) := by
  cases v with
  | indet => trivial
  | ball b =>
    unfold ArbVal.neg ArbVal.contains at *
    exact CReal.inBall_neg h

private theorem arbIsFiniteFullSpec_le_acb :
    Spec.Le (AcbArbDeps.arbIsFiniteSpec) (arbIsFiniteFullSpec) := by
  rintro ⟨xPtr, ⟨⟩⟩ m Q X ⟨st, vx, R, hwf, hm, hQ⟩
  exact ⟨st, vx, hwf, acb_arbReads_of_arbAt hm, hQ⟩

private theorem arbIsZeroFullSpec_le_acb :
    Spec.Le (AcbArbDeps.arbIsZeroSpec) (arbIsZeroFullSpec) := by
  rintro ⟨xPtr, ⟨⟩⟩ m Q X ⟨st, vx, R, hwf, hm, hQ⟩
  refine ⟨st, vx, hwf, acb_arbReads_of_arbAt hm, fun rc h01 hiff => ?_⟩
  have hrc : rc = if vx.isExactZero then 1#64 else 0#64 := by
    cases vx with
    | indet =>
      simp only [ArbVal.isExactZero, Bool.false_eq_true, ↓reduceIte]
      rcases h01 with rfl | rfl
      · rfl
      · exfalso; obtain ⟨_, h, _, _⟩ := hiff.mp rfl; cases h
    | ball b =>
      simp only [ArbVal.isExactZero]
      by_cases hb : b.mid = 0 ∧ b.rad = 0
      · simp [hb]
        exact hiff.mpr ⟨b, rfl, hb.1, hb.2⟩
      · simp only [hb, decide_false, Bool.false_eq_true, ↓reduceIte]
        rcases h01 with rfl | rfl
        · rfl
        · exfalso; obtain ⟨b', hEq, hm0, hr0⟩ := hiff.mp rfl
          cases ArbVal.ball.inj hEq; exact hb ⟨hm0, hr0⟩
  rwa [hrc]

private theorem arbIsPositiveFullSpec_le_acb :
    Spec.Le (AcbArbDeps.arbIsPositiveFullSpec) (arbIsPositiveFullSpec) := by
  rintro ⟨poolPtr, xPtr, ⟨⟩⟩ m Q X ⟨st, vx, R, hwf, hm, hQ⟩
  refine ⟨st, vx, ArbAt st xPtr vx ⋆ R, hwf,
    acb_arbReads_of_arbAt (by framecalc using hm : (ArbAt st xPtr vx ⋆ _) m),
    by framecalc using hm, fun rc h01 hiff _ => ?_⟩
  have hrc : rc = if vx.isStrictlyPos then 1#64 else 0#64 := by
    cases vx with
    | indet =>
      simp only [ArbVal.isStrictlyPos, Bool.false_eq_true, ↓reduceIte]
      rcases h01 with rfl | rfl
      · rfl
      · exfalso; obtain ⟨_, h, _⟩ := hiff.mp rfl; cases h
    | ball b =>
      simp only [ArbVal.isStrictlyPos]
      by_cases hb : (0 : Rat) < b.mid - b.rad
      · simp only [hb, decide_true, ↓reduceIte]
        exact hiff.mpr ⟨b, rfl, by grind⟩
      · simp only [hb, decide_false, Bool.false_eq_true, ↓reduceIte]
        rcases h01 with rfl | rfl
        · rfl
        · exfalso; obtain ⟨b', hEq, hlt⟩ := hiff.mp rfl
          cases ArbVal.ball.inj hEq; exact hb (by grind)
  rwa [hrc]

private theorem arbIsNegativeFullSpec_le_acb :
    Spec.Le (AcbArbDeps.arbIsNegativeFullSpec) (arbIsNegativeFullSpec) := by
  rintro ⟨poolPtr, xPtr, ⟨⟩⟩ m Q X ⟨st, vx, R, hwf, hm, hQ⟩
  refine ⟨st, vx, ArbAt st xPtr vx ⋆ R, hwf,
    acb_arbReads_of_arbAt (by framecalc using hm : (ArbAt st xPtr vx ⋆ _) m),
    by framecalc using hm, fun rc h01 hiff _ => ?_⟩
  have hrc : rc = if vx.isStrictlyNeg then 1#64 else 0#64 := by
    cases vx with
    | indet =>
      simp only [ArbVal.isStrictlyNeg, Bool.false_eq_true, ↓reduceIte]
      rcases h01 with rfl | rfl
      · rfl
      · exfalso; obtain ⟨_, h, _⟩ := hiff.mp rfl; cases h
    | ball b =>
      simp only [ArbVal.isStrictlyNeg]
      by_cases hb : b.mid + b.rad < (0 : Rat)
      · simp only [hb, decide_true, ↓reduceIte]
        exact hiff.mpr ⟨b, rfl, by grind⟩
      · simp only [hb, decide_false, Bool.false_eq_true, ↓reduceIte]
        rcases h01 with rfl | rfl
        · rfl
        · exfalso; obtain ⟨b', hEq, hlt⟩ := hiff.mp rfl
          cases ArbVal.ball.inj hEq; exact hb (by grind)
  rwa [hrc]

private theorem arbContainsZeroFullSpec_le_acb :
    Spec.Le (arbContainsZeroSpec) (arbContainsZeroFullSpec) := by
  rintro ⟨poolPtr, xPtr, ⟨⟩⟩ m Q X ⟨st, vx, R, hwf, hm, hQ⟩
  exact ⟨st, vx, ArbAt st xPtr vx ⋆ R, hwf,
    acb_arbReads_of_arbAt (by framecalc using hm : (ArbAt st xPtr vx ⋆ _) m),
    by framecalc using hm, fun rc h01 hiff => hQ rc h01 (fun h0 => hiff.mp h0)⟩

private theorem arbSetFullSpec_le_acb :
    Spec.Le (AcbArbDeps.arbSetSpec) (arbSetFullSpec) := by
  refine spec_or_le ?_ ?_
  · rintro ⟨resPtr, xPtr, ⟨⟩⟩ m Q X ⟨st, vx, R, hwf, hm, hQ⟩
    have hne : resPtr ≠ xPtr := acb_arbSlot_ne_arbAt hm
    refine ⟨st, vx, R, hwf, by unfold ArbUnaryPre; simp only [hne, ↓reduceIte]; exact hm,
      fun m' hm' => ?_⟩
    unfold ArbUnaryRest at hm'; simp only [hne, ↓reduceIte] at hm'
    exact hQ m' hm'
  · rintro ⟨resPtr, xPtr, ⟨⟩⟩ m Q X ⟨st, vx, R, heq, hwf, hm, hQ⟩
    subst heq
    refine ⟨st, vx, R, hwf, by unfold ArbUnaryPre; simp only [↓reduceIte]; exact hm,
      fun m' hm' => ?_⟩
    unfold ArbUnaryRest at hm'; simp only [↓reduceIte] at hm'
    exact hQ m' (by framecalc using hm')

private theorem arbSetSiFullSpec_le_acb :
    Spec.Le (AcbArbDeps.arbSetSiSpec) (arbSetSiFullSpec) := by
  rintro ⟨poolPtr, resPtr, v, ⟨⟩⟩ m Q X ⟨st, R, hwf, hm, hQ⟩
  exact ⟨st, R, hwf, hm, hQ⟩

private theorem arbSetFmpqFullSpec_le_acb :
    Spec.Le (AcbArbDeps.arbSetFmpqSpec) (arbSetFmpqFullSpec) := by
  rintro ⟨ctxPtr, resPtr, qPtr, prec, ⟨⟩⟩ m Q X
    ⟨poolPtr, scrPtr, scrCap, st, q, R, hwf, hcap, hpos, hfit, hm, hQ⟩
  have hm1 := arbCtxPtrs_of_acbCtxPtrs hcap hpos hfit
    (by framecalc using hm : (AcbCtxPtrs ctxPtr poolPtr st scrPtr scrCap ⋆ _) m)
  refine ⟨poolPtr, scrPtr, st, scrCap, q, R, hwf, by framecalc using hm1,
    fun rc st' vres m' h01 hwf' hExt => ?_⟩
  exact ⟨fun h1 hinc hm' =>
      (hQ rc st' vres m' h01 hwf' hExt).1 h1 hinc
        (by have h := acbCtxPtrs_of_arbCtxPtrs
              (by framecalc using hm' : (ArbCtxPtrs ctxPtr poolPtr st' scrPtr scrCap ⋆ _) m')
            framecalc using h),
    fun h0 hm' =>
      (hQ rc st' vres m' h01 hwf' hExt).2 h0
        (by have h := acbCtxPtrs_of_arbCtxPtrs
              (by framecalc using hm' : (ArbCtxPtrs ctxPtr poolPtr st' scrPtr scrCap ⋆ _) m')
            framecalc using h)⟩

private theorem arbNegFullSpec_le_acb :
    Spec.Le (AcbArbDeps.arbNegSpec) (arbNegFullSpec) := by
  refine spec_or_le ?_ ?_
  · rintro ⟨poolPtr, resPtr, xPtr, ⟨⟩⟩ m Q X ⟨st, vx, R, hwf, hm, hQ⟩
    have hne : resPtr ≠ xPtr :=
      acb_arbSlot_ne_arbAt (by framecalc using hm : (ArbSlot resPtr ⋆ ArbAt st xPtr vx ⋆ _) m)
    refine ⟨st, vx, R, hwf,
      by unfold ArbUnaryPre; simp only [hne, ↓reduceIte]; framecalc using hm,
      fun rc st' m' h01 hwf' hExt => ?_⟩
    exact ⟨fun h1 hm' => by
        unfold ArbUnaryRest at hm'; simp only [hne, ↓reduceIte] at hm'
        exact (hQ rc st' vx.neg m' h01 hwf' hExt).1 h1 ⟨rfl, fun _ hr => arbVal_neg_contains hr⟩
          (by framecalc using hm'),
      fun h0 hm' => by
        unfold ArbUnaryRest at hm'; simp only [hne, ↓reduceIte] at hm'
        exact (hQ rc st' vx.neg m' h01 hwf' hExt).2 h0 (by framecalc using hm')⟩
  · rintro ⟨poolPtr, resPtr, xPtr, ⟨⟩⟩ m Q X ⟨st, vx, R, heq, hwf, hm, hQ⟩
    subst heq
    refine ⟨st, vx, R, hwf,
      by unfold ArbUnaryPre; simp only [↓reduceIte]; framecalc using hm,
      fun rc st' m' h01 hwf' hExt => ?_⟩
    exact ⟨fun h1 hm' => by
        unfold ArbUnaryRest at hm'; simp only [↓reduceIte] at hm'
        exact (hQ rc st' vx.neg m' h01 hwf' hExt).1 h1 ⟨rfl, fun _ hr => arbVal_neg_contains hr⟩
          (by framecalc using hm'),
      fun h0 hm' => by
        unfold ArbUnaryRest at hm'; simp only [↓reduceIte] at hm'
        exact (hQ rc st' vx.neg m' h01 hwf' hExt).2 h0 (by framecalc using hm')⟩

private theorem arbOverlapsFullSpec_le_acb :
    Spec.Le (AcbArbDeps.arbOverlapsSpec) (arbOverlapsFullSpec) := by
  refine spec_or_le ?_ ?_
  · rintro ⟨ctxPtr, xPtr, yPtr, ⟨⟩⟩ m Q X
      ⟨poolPtr, scrPtr, scrCap, st, vx, vy, R, hwf, hcap, hpos, hfit, hm, hQ⟩
    have hne : xPtr ≠ yPtr :=
      acb_arbAt_ne_arbAt (by framecalc using hm : (ArbAt st xPtr vx ⋆ ArbAt st yPtr vy ⋆ _) m)
    have hm1 := arbCtxPtrs_of_acbCtxPtrs hcap hpos hfit
      (by framecalc using hm : (AcbCtxPtrs ctxPtr poolPtr st scrPtr scrCap ⋆ _) m)
    refine ⟨poolPtr, scrPtr, st, scrCap, vx, vy, R, hwf,
      by unfold ArbCmpPair; simp only [hne, ↓reduceIte]; framecalc using hm1,
      fun rc st' m' h01 hwf' hExt hdisj hm' => ?_⟩
    unfold ArbCmpPair at hm'; simp only [hne, ↓reduceIte] at hm'
    have h := acbCtxPtrs_of_arbCtxPtrs
      (by framecalc using hm' : (ArbCtxPtrs ctxPtr poolPtr st' scrPtr scrCap ⋆ _) m')
    exact hQ rc st' m' h01 hwf' hExt hdisj (by framecalc using h)
  · rintro ⟨ctxPtr, xPtr, yPtr, ⟨⟩⟩ m Q X
      ⟨poolPtr, scrPtr, scrCap, st, vx, R, heq, hwf, hcap, hpos, hfit, hm, hQ⟩
    subst heq
    have hm1 := arbCtxPtrs_of_acbCtxPtrs hcap hpos hfit
      (by framecalc using hm : (AcbCtxPtrs ctxPtr poolPtr st scrPtr scrCap ⋆ _) m)
    refine ⟨poolPtr, scrPtr, st, scrCap, vx, vx, R, hwf, ?_,
      fun rc st' m' h01 hwf' hExt hdisj hm' => ?_⟩
    · unfold ArbCmpPair; simp only [↓reduceIte]
      let Qx : Mem 64 → Prop := fun m => True ∧ ArbAt st xPtr vx m
      change (ArbCtxPtrs ctxPtr poolPtr st scrPtr scrCap ⋆ Qx ⋆ R) m
      obtain ⟨ma, mb, hu, hd, hma, hmb⟩ :=
        sep_iff.mp (by framecalc using hm1 : (ArbAt st xPtr vx ⋆ _) m)
      have ht : (Qx ⋆ (ArbCtxPtrs ctxPtr poolPtr st scrPtr scrCap ⋆ R)) m :=
        sep_iff.mpr ⟨ma, mb, hu, hd, ⟨trivial, hma⟩, hmb⟩
      framecalc using ht
    · unfold ArbCmpPair at hm'; simp only [↓reduceIte] at hm'
      let Qx : Mem 64 → Prop := fun m => True ∧ ArbAt st' xPtr vx m
      change (ArbCtxPtrs ctxPtr poolPtr st' scrPtr scrCap ⋆ Qx ⋆ R) m' at hm'
      obtain ⟨ma, mb, hu, hd, ⟨_, hma⟩, hmb⟩ :=
        sep_iff.mp (by framecalc using hm' : (Qx ⋆ _) m')
      have ht := acbCtxPtrs_of_arbCtxPtrs (by
        have h0 := sep_iff.mpr ⟨ma, mb, hu, hd, hma, hmb⟩
        framecalc using h0 : (ArbCtxPtrs ctxPtr poolPtr st' scrPtr scrCap ⋆ _) m')
      exact hQ rc st' m' h01 hwf' hExt (fun h0 r hr => hdisj h0 r ⟨hr, hr⟩) (by framecalc using ht)

private theorem arbMul2ExpSiFullSpec_le_acb :
    Spec.Le (AcbArbDeps.arbMul2ExpSiSpec) (arbMul2ExpSiFullSpec) := by
  refine spec_or_le ?_ ?_
  · rintro ⟨resPtr, xPtr, e, ⟨⟩⟩ m Q X ⟨st, vx, R, hwf, hm, hQ⟩
    have hne : resPtr ≠ xPtr := acb_arbSlot_ne_arbAt hm
    refine ⟨st, vx, R, hwf, by unfold ArbUnaryPre; simp only [hne, ↓reduceIte]; exact hm,
      fun vres m' hinc _ _ hm' => ?_⟩
    unfold ArbUnaryRest at hm'; simp only [hne, ↓reduceIte] at hm'
    exact hQ vres m' hinc hm'
  · rintro ⟨resPtr, xPtr, e, ⟨⟩⟩ m Q X ⟨st, vx, R, heq, hwf, hm, hQ⟩
    subst heq
    refine ⟨st, vx, R, hwf, by unfold ArbUnaryPre; simp only [↓reduceIte]; exact hm,
      fun vres m' hinc _ _ hm' => ?_⟩
    unfold ArbUnaryRest at hm'; simp only [↓reduceIte] at hm'
    exact hQ vres m' hinc (by framecalc using hm')

private theorem arbSetRoundFullSpec_le_acb :
    Spec.Le (AcbArbDeps.arbSetRoundSpec) (arbSetRoundFullSpec) := by
  refine spec_or_le ?_ ?_
  · rintro ⟨ctxPtr, resPtr, xPtr, prec, ⟨⟩⟩ m Q X
      ⟨poolPtr, scrPtr, scrCap, st, vx, R, hwf, hcap, hpos, hfit, hm, hQ⟩
    have hne : resPtr ≠ xPtr :=
      acb_arbSlot_ne_arbAt (by framecalc using hm : (ArbSlot resPtr ⋆ ArbAt st xPtr vx ⋆ _) m)
    have hm1 := arbCtxPtrs_of_acbCtxPtrs hcap hpos hfit
      (by framecalc using hm : (AcbCtxPtrs ctxPtr poolPtr st scrPtr scrCap ⋆ _) m)
    refine ⟨poolPtr, scrPtr, st, scrCap, vx, R, hwf,
      by unfold ArbUnaryPre; simp only [hne, ↓reduceIte]; framecalc using hm1,
      fun rc st' vres m' h01 hwf' hExt => ?_⟩
    exact ⟨fun h1 hinc _ hm' => by
        unfold ArbUnaryRest at hm'; simp only [hne, ↓reduceIte] at hm'
        exact (hQ rc st' vres m' h01 hwf' hExt).1 h1 (fun r hr _ => hinc r hr)
          (by have h := acbCtxPtrs_of_arbCtxPtrs
                (by framecalc using hm' : (ArbCtxPtrs ctxPtr poolPtr st' scrPtr scrCap ⋆ _) m')
              framecalc using h),
      fun h0 hm' => by
        unfold ArbUnaryRest at hm'; simp only [hne, ↓reduceIte] at hm'
        exact (hQ rc st' vres m' h01 hwf' hExt).2 h0
          (by have h := acbCtxPtrs_of_arbCtxPtrs
                (by framecalc using hm' : (ArbCtxPtrs ctxPtr poolPtr st' scrPtr scrCap ⋆ _) m')
              framecalc using h)⟩
  · rintro ⟨ctxPtr, resPtr, xPtr, prec, ⟨⟩⟩ m Q X
      ⟨poolPtr, scrPtr, scrCap, st, vx, R, heq, hwf, hcap, hpos, hfit, hm, hQ⟩
    subst heq
    have hm1 := arbCtxPtrs_of_acbCtxPtrs hcap hpos hfit
      (by framecalc using hm : (AcbCtxPtrs ctxPtr poolPtr st scrPtr scrCap ⋆ _) m)
    refine ⟨poolPtr, scrPtr, st, scrCap, vx, R, hwf,
      by unfold ArbUnaryPre; simp only [↓reduceIte]; framecalc using hm1,
      fun rc st' vres m' h01 hwf' hExt => ?_⟩
    exact ⟨fun h1 hinc _ hm' => by
        unfold ArbUnaryRest at hm'; simp only [↓reduceIte] at hm'
        exact (hQ rc st' vres m' h01 hwf' hExt).1 h1 (fun r hr _ => hinc r hr)
          (by have h := acbCtxPtrs_of_arbCtxPtrs
                (by framecalc using hm' : (ArbCtxPtrs ctxPtr poolPtr st' scrPtr scrCap ⋆ _) m')
              framecalc using h),
      fun h0 hm' => by
        unfold ArbUnaryRest at hm'; simp only [↓reduceIte] at hm'
        exact (hQ rc st' vres m' h01 hwf' hExt).2 h0
          (by have h := acbCtxPtrs_of_arbCtxPtrs
                (by framecalc using hm' : (ArbCtxPtrs ctxPtr poolPtr st' scrPtr scrCap ⋆ _) m')
              framecalc using h)⟩

private theorem arbUnaryFullSpec_le_acb_core {B : Option Nat} {P : CReal → Prop}
    {f g : CReal → CReal} {certDom : Bool} (hfg : ∀ r, P r → f r = g r) :
    Spec.Le (as := [i64, i64, i64, i64]) (bs := [i64])
      (fun (ctxPtr, resPtr, xPtr, prec, ()) m Q X =>
        (∀ b, B = some b → prec.toNat ≤ b) ∧
        AcbArbDeps.arbUnaryFullSpec P g (ctxPtr, resPtr, xPtr, prec, ()) m Q X)
      (arbUnaryFullSpec B P f certDom) := by
  rintro ⟨ctxPtr, resPtr, xPtr, prec, ⟨⟩⟩ m Q X ⟨hB, hspec⟩
  rcases hspec with
    ⟨poolPtr, scrPtr, scrCap, st, vx, R, hwf, hcap, hpos, hfit, hm, hQ⟩ |
    ⟨poolPtr, scrPtr, scrCap, st, vx, R, heq, hwf, hcap, hpos, hfit, hm, hQ⟩
  · have hne : resPtr ≠ xPtr :=
      acb_arbSlot_ne_arbAt (by framecalc using hm : (ArbSlot resPtr ⋆ ArbAt st xPtr vx ⋆ _) m)
    have hm1 := arbCtxPtrs_of_acbCtxPtrs hcap hpos hfit
      (by framecalc using hm : (AcbCtxPtrs ctxPtr poolPtr st scrPtr scrCap ⋆ _) m)
    refine ⟨poolPtr, scrPtr, st, scrCap, vx, R, hwf, hB,
      by unfold ArbUnaryPre; simp only [hne, ↓reduceIte]; framecalc using hm1,
      fun rc st' vres m' h01 hwf' hExt => ?_⟩
    exact ⟨fun h1 hinc _ hm' => by
        unfold ArbUnaryRest at hm'; simp only [hne, ↓reduceIte] at hm'
        exact (hQ rc st' vres m' h01 hwf' hExt).1 h1
          (fun r hr hp => hfg r hp ▸ hinc r hr hp)
          (by have h := acbCtxPtrs_of_arbCtxPtrs
                (by framecalc using hm' : (ArbCtxPtrs ctxPtr poolPtr st' scrPtr scrCap ⋆ _) m')
              framecalc using h),
      fun h0 hm' => by
        unfold ArbUnaryRest at hm'; simp only [hne, ↓reduceIte] at hm'
        exact (hQ rc st' vres m' h01 hwf' hExt).2 h0
          (by have h := acbCtxPtrs_of_arbCtxPtrs
                (by framecalc using hm' : (ArbCtxPtrs ctxPtr poolPtr st' scrPtr scrCap ⋆ _) m')
              framecalc using h)⟩
  · subst heq
    have hm1 := arbCtxPtrs_of_acbCtxPtrs hcap hpos hfit
      (by framecalc using hm : (AcbCtxPtrs ctxPtr poolPtr st scrPtr scrCap ⋆ _) m)
    refine ⟨poolPtr, scrPtr, st, scrCap, vx, R, hwf, hB,
      by unfold ArbUnaryPre; simp only [↓reduceIte]; framecalc using hm1,
      fun rc st' vres m' h01 hwf' hExt => ?_⟩
    exact ⟨fun h1 hinc _ hm' => by
        unfold ArbUnaryRest at hm'; simp only [↓reduceIte] at hm'
        exact (hQ rc st' vres m' h01 hwf' hExt).1 h1
          (fun r hr hp => hfg r hp ▸ hinc r hr hp)
          (by have h := acbCtxPtrs_of_arbCtxPtrs
                (by framecalc using hm' : (ArbCtxPtrs ctxPtr poolPtr st' scrPtr scrCap ⋆ _) m')
              framecalc using h),
      fun h0 hm' => by
        unfold ArbUnaryRest at hm'; simp only [↓reduceIte] at hm'
        exact (hQ rc st' vres m' h01 hwf' hExt).2 h0
          (by have h := acbCtxPtrs_of_arbCtxPtrs
                (by framecalc using hm' : (ArbCtxPtrs ctxPtr poolPtr st' scrPtr scrCap ⋆ _) m')
              framecalc using h)⟩

private theorem arbSqrFullSpec_le_acb :
    Spec.Le (AcbArbDeps.arbSqrSpec) (arbSqrFullSpec) := by
  rintro ⟨ctxPtr, resPtr, xPtr, prec, ⟨⟩⟩ m Q X
    ⟨poolPtr, scrPtr, scrCap, st, vx, R, hwf, hcap, hpos, hfit, hm, hQ⟩
  have hne : resPtr ≠ xPtr :=
    acb_arbSlot_ne_arbAt (by framecalc using hm : (ArbSlot resPtr ⋆ ArbAt st xPtr vx ⋆ _) m)
  have hm1 := arbCtxPtrs_of_acbCtxPtrs hcap hpos hfit
    (by framecalc using hm : (AcbCtxPtrs ctxPtr poolPtr st scrPtr scrCap ⋆ _) m)
  refine ⟨poolPtr, scrPtr, st, scrCap, vx, R, hwf,
    by unfold ArbUnaryPre; simp only [hne, ↓reduceIte]; framecalc using hm1,
    fun rc st' vres m' h01 hwf' hExt => ?_⟩
  exact ⟨fun h1 hinc _ hm' => by
      unfold ArbUnaryRest at hm'; simp only [hne, ↓reduceIte] at hm'
      exact (hQ rc st' vres m' h01 hwf' hExt).1 h1 (fun r hr _ => hinc r hr)
        (by have h := acbCtxPtrs_of_arbCtxPtrs
              (by framecalc using hm' : (ArbCtxPtrs ctxPtr poolPtr st' scrPtr scrCap ⋆ _) m')
            framecalc using h),
    fun h0 hm' => by
      unfold ArbUnaryRest at hm'; simp only [hne, ↓reduceIte] at hm'
      exact (hQ rc st' vres m' h01 hwf' hExt).2 h0
        (by have h := acbCtxPtrs_of_arbCtxPtrs
              (by framecalc using hm' : (ArbCtxPtrs ctxPtr poolPtr st' scrPtr scrCap ⋆ _) m')
            framecalc using h)⟩

private theorem arbBinaryFullSpec_le_acb_disj {P : CReal → CReal → Prop}
    {f : CReal → CReal → CReal} {certDom : Bool} :
    Spec.Le (AcbArbDeps.arbBinaryDisjSpec P f) (arbBinaryFullSpec P f certDom) := by
  rintro ⟨ctxPtr, resPtr, xPtr, yPtr, prec, ⟨⟩⟩ m Q X
    ⟨poolPtr, scrPtr, scrCap, st, vx, vy, R, hwf, hcap, hpos, hfit, hm, hQ⟩
  have hrx : resPtr ≠ xPtr :=
    acb_arbSlot_ne_arbAt (by framecalc using hm : (ArbSlot resPtr ⋆ ArbAt st xPtr vx ⋆ _) m)
  have hry : resPtr ≠ yPtr :=
    acb_arbSlot_ne_arbAt (by framecalc using hm : (ArbSlot resPtr ⋆ ArbAt st yPtr vy ⋆ _) m)
  have hxy : xPtr ≠ yPtr :=
    acb_arbAt_ne_arbAt (by framecalc using hm : (ArbAt st xPtr vx ⋆ ArbAt st yPtr vy ⋆ _) m)
  have hm1 := arbCtxPtrs_of_acbCtxPtrs hcap hpos hfit
    (by framecalc using hm : (AcbCtxPtrs ctxPtr poolPtr st scrPtr scrCap ⋆ _) m)
  refine ⟨poolPtr, scrPtr, st, scrCap, vx, vy, R, hwf,
    by unfold Spec.ArbBinPre; simp only [hrx, hry, hxy, ↓reduceIte]; framecalc using hm1,
    fun rc st' vres m' h01 hwf' hExt => ?_⟩
  exact ⟨fun h1 hinc _ hm' => by
      unfold ArbBinRest at hm'; simp only [hrx, hry, hxy, ↓reduceIte] at hm'
      exact (hQ rc st' vres m' h01 hwf' hExt).1 h1 hinc
        (by have h := acbCtxPtrs_of_arbCtxPtrs
              (by framecalc using hm' : (ArbCtxPtrs ctxPtr poolPtr st' scrPtr scrCap ⋆ _) m')
            framecalc using h),
    fun h0 hm' => by
      unfold ArbBinRest at hm'; simp only [hrx, hry, hxy, ↓reduceIte] at hm'
      exact (hQ rc st' vres m' h01 hwf' hExt).2 h0
        (by have h := acbCtxPtrs_of_arbCtxPtrs
              (by framecalc using hm' : (ArbCtxPtrs ctxPtr poolPtr st' scrPtr scrCap ⋆ _) m')
            framecalc using h)⟩

private theorem arbBinaryFullSpec_le_acb_inplaceL {P : CReal → CReal → Prop}
    {f : CReal → CReal → CReal} {certDom : Bool} :
    Spec.Le (AcbArbDeps.arbBinaryInplaceLSpec P f) (arbBinaryFullSpec P f certDom) := by
  rintro ⟨ctxPtr, resPtr, xPtr, yPtr, prec, ⟨⟩⟩ m Q X
    ⟨poolPtr, scrPtr, scrCap, st, vx, vy, R, heq, hwf, hcap, hpos, hfit, hm, hQ⟩
  subst heq
  have hry : resPtr ≠ yPtr :=
    acb_arbAt_ne_arbAt (by framecalc using hm : (ArbAt st resPtr vx ⋆ ArbAt st yPtr vy ⋆ _) m)
  have hm1 := arbCtxPtrs_of_acbCtxPtrs hcap hpos hfit
    (by framecalc using hm : (AcbCtxPtrs ctxPtr poolPtr st scrPtr scrCap ⋆ _) m)
  refine ⟨poolPtr, scrPtr, st, scrCap, vx, vy, R, hwf,
    by unfold Spec.ArbBinPre; simp only [hry, ↓reduceIte]; framecalc using hm1,
    fun rc st' vres m' h01 hwf' hExt => ?_⟩
  exact ⟨fun h1 hinc _ hm' => by
      unfold ArbBinRest at hm'; simp only [hry, ↓reduceIte] at hm'
      exact (hQ rc st' vres m' h01 hwf' hExt).1 h1 hinc
        (by have h := acbCtxPtrs_of_arbCtxPtrs
              (by framecalc using hm' : (ArbCtxPtrs ctxPtr poolPtr st' scrPtr scrCap ⋆ _) m')
            framecalc using h),
    fun h0 hm' => by
      unfold ArbBinRest at hm'; simp only [hry, ↓reduceIte] at hm'
      exact (hQ rc st' vres m' h01 hwf' hExt).2 h0
        (by have h := acbCtxPtrs_of_arbCtxPtrs
              (by framecalc using hm' : (ArbCtxPtrs ctxPtr poolPtr st' scrPtr scrCap ⋆ _) m')
            framecalc using h)⟩

private theorem arbBinaryFullSpec_le_acb_inplaceR {P : CReal → CReal → Prop}
    {f : CReal → CReal → CReal} {certDom : Bool} :
    Spec.Le (AcbArbDeps.arbBinaryInplaceRSpec P f) (arbBinaryFullSpec P f certDom) := by
  rintro ⟨ctxPtr, resPtr, xPtr, yPtr, prec, ⟨⟩⟩ m Q X
    ⟨poolPtr, scrPtr, scrCap, st, vx, vy, R, heq, hwf, hcap, hpos, hfit, hm, hQ⟩
  subst heq
  have hrx : resPtr ≠ xPtr :=
    (acb_arbAt_ne_arbAt (by framecalc using hm : (ArbAt st xPtr vx ⋆ ArbAt st resPtr vy ⋆
      _) m)).symm
  have hm1 := arbCtxPtrs_of_acbCtxPtrs hcap hpos hfit
    (by framecalc using hm : (AcbCtxPtrs ctxPtr poolPtr st scrPtr scrCap ⋆ _) m)
  refine ⟨poolPtr, scrPtr, st, scrCap, vx, vy, R, hwf,
    by unfold Spec.ArbBinPre; simp only [hrx, ↓reduceIte]; framecalc using hm1,
    fun rc st' vres m' h01 hwf' hExt => ?_⟩
  exact ⟨fun h1 hinc _ hm' => by
      unfold ArbBinRest at hm'; simp only [hrx, ↓reduceIte] at hm'
      exact (hQ rc st' vres m' h01 hwf' hExt).1 h1 hinc
        (by have h := acbCtxPtrs_of_arbCtxPtrs
              (by framecalc using hm' : (ArbCtxPtrs ctxPtr poolPtr st' scrPtr scrCap ⋆ _) m')
            framecalc using h),
    fun h0 hm' => by
      unfold ArbBinRest at hm'; simp only [hrx, ↓reduceIte] at hm'
      exact (hQ rc st' vres m' h01 hwf' hExt).2 h0
        (by have h := acbCtxPtrs_of_arbCtxPtrs
              (by framecalc using hm' : (ArbCtxPtrs ctxPtr poolPtr st' scrPtr scrCap ⋆ _) m')
            framecalc using h)⟩

private theorem arbBinaryFullSpec_le_acb_eqArgs {P : CReal → CReal → Prop}
    {f : CReal → CReal → CReal} {certDom : Bool} :
    Spec.Le (AcbArbDeps.arbBinaryEqArgsSpec P f) (arbBinaryFullSpec P f certDom) := by
  rintro ⟨ctxPtr, resPtr, xPtr, yPtr, prec, ⟨⟩⟩ m Q X
    ⟨poolPtr, scrPtr, scrCap, st, vx, R, heq, hwf, hcap, hpos, hfit, hm, hQ⟩
  subst heq
  have hrx : resPtr ≠ xPtr :=
    acb_arbSlot_ne_arbAt (by framecalc using hm : (ArbSlot resPtr ⋆ ArbAt st xPtr vx ⋆ _) m)
  have hm1 := arbCtxPtrs_of_acbCtxPtrs hcap hpos hfit
    (by framecalc using hm : (AcbCtxPtrs ctxPtr poolPtr st scrPtr scrCap ⋆ _) m)
  refine ⟨poolPtr, scrPtr, st, scrCap, vx, vx, R, hwf, ?_,
    fun rc st' vres m' h01 hwf' hExt => ?_⟩
  · unfold Spec.ArbBinPre; simp only [hrx, ↓reduceIte]
    let Qx : Mem 64 → Prop := fun m => True ∧ (ArbSlot resPtr ⋆ ArbAt st xPtr vx) m
    change (ArbCtxPtrs ctxPtr poolPtr st scrPtr scrCap ⋆ Qx ⋆ R) m
    obtain ⟨ma, mb, hu, hd, hma, hmb⟩ :=
      sep_iff.mp (by framecalc using hm1 : ((ArbSlot resPtr ⋆ ArbAt st xPtr vx) ⋆ _) m)
    have ht : (Qx ⋆ (ArbCtxPtrs ctxPtr poolPtr st scrPtr scrCap ⋆ R)) m :=
      sep_iff.mpr ⟨ma, mb, hu, hd, ⟨trivial, hma⟩, hmb⟩
    framecalc using ht
  · exact ⟨fun h1 hinc _ hm' => by
        unfold ArbBinRest at hm'; simp only [hrx, ↓reduceIte] at hm'
        exact (hQ rc st' vres m' h01 hwf' hExt).1 h1 hinc
          (by have h := acbCtxPtrs_of_arbCtxPtrs
                (by framecalc using hm' : (ArbCtxPtrs ctxPtr poolPtr st' scrPtr scrCap ⋆ _) m')
              framecalc using h),
      fun h0 hm' => by
        unfold ArbBinRest at hm'; simp only [hrx, ↓reduceIte] at hm'
        exact (hQ rc st' vres m' h01 hwf' hExt).2 h0
          (by have h := acbCtxPtrs_of_arbCtxPtrs
                (by framecalc using hm' : (ArbCtxPtrs ctxPtr poolPtr st' scrPtr scrCap ⋆ _) m')
              framecalc using h)⟩

private theorem arbBinaryFullSpec_le_acb_sq {P : CReal → CReal → Prop}
    {f : CReal → CReal → CReal} {certDom : Bool} :
    Spec.Le (AcbArbDeps.arbBinarySqSpec P f) (arbBinaryFullSpec P f certDom) := by
  rintro ⟨ctxPtr, resPtr, xPtr, yPtr, prec, ⟨⟩⟩ m Q X
    ⟨poolPtr, scrPtr, scrCap, st, vx, R, hx, hy, hwf, hcap, hpos, hfit, hm, hQ⟩
  subst hx; subst hy
  have hm1 := arbCtxPtrs_of_acbCtxPtrs hcap hpos hfit
    (by framecalc using hm : (AcbCtxPtrs ctxPtr poolPtr st scrPtr scrCap ⋆ _) m)
  refine ⟨poolPtr, scrPtr, st, scrCap, vx, vx, R, hwf, ?_,
    fun rc st' vres m' h01 hwf' hExt => ?_⟩
  · unfold Spec.ArbBinPre; simp only [↓reduceIte]
    let Qx : Mem 64 → Prop := fun m => True ∧ ArbAt st resPtr vx m
    change (ArbCtxPtrs ctxPtr poolPtr st scrPtr scrCap ⋆ Qx ⋆ R) m
    obtain ⟨ma, mb, hu, hd, hma, hmb⟩ :=
      sep_iff.mp (by framecalc using hm1 : (ArbAt st resPtr vx ⋆ _) m)
    have ht : (Qx ⋆ (ArbCtxPtrs ctxPtr poolPtr st scrPtr scrCap ⋆ R)) m :=
      sep_iff.mpr ⟨ma, mb, hu, hd, ⟨trivial, hma⟩, hmb⟩
    framecalc using ht
  · exact ⟨fun h1 hinc _ hm' => by
        unfold ArbBinRest at hm'; simp only [↓reduceIte] at hm'
        exact (hQ rc st' vres m' h01 hwf' hExt).1 h1 hinc
          (by have h := acbCtxPtrs_of_arbCtxPtrs
                (by framecalc using hm' : (ArbCtxPtrs ctxPtr poolPtr st' scrPtr scrCap ⋆ _) m')
              framecalc using h),
      fun h0 hm' => by
        unfold ArbBinRest at hm'; simp only [↓reduceIte] at hm'
        exact (hQ rc st' vres m' h01 hwf' hExt).2 h0
          (by have h := acbCtxPtrs_of_arbCtxPtrs
                (by framecalc using hm' : (ArbCtxPtrs ctxPtr poolPtr st' scrPtr scrCap ⋆ _) m')
              framecalc using h)⟩

private theorem arbBinaryFullSpec_le_acb {P : CReal → CReal → Prop}
    {f : CReal → CReal → CReal} {certDom : Bool} :
    Spec.Le (AcbArbDeps.arbBinaryFullSpec P f) (arbBinaryFullSpec P f certDom) :=
  spec_or_le arbBinaryFullSpec_le_acb_disj
    (spec_or_le arbBinaryFullSpec_le_acb_inplaceL
      (spec_or_le arbBinaryFullSpec_le_acb_inplaceR
        (spec_or_le arbBinaryFullSpec_le_acb_eqArgs arbBinaryFullSpec_le_acb_sq)))

private theorem arbConstPiFullSpec_le_acb :
    Spec.Le (AcbArbDeps.arbConstPiFullSpec) (arbConstPiFullSpec) := by
  rintro ⟨ctxPtr, resPtr, prec, ⟨⟩⟩ m Q X
    ⟨poolPtr, scrPtr, scrCap, st, R, hwf, hprec, hcap, hpos, hfit, hm, hQ⟩
  have hm1 := arbCtxPtrs_of_acbCtxPtrs hcap hpos hfit
    (by framecalc using hm : (AcbCtxPtrs ctxPtr poolPtr st scrPtr scrCap ⋆ _) m)
  refine ⟨poolPtr, scrPtr, st, scrCap, R, hwf, hprec, by framecalc using hm1,
    fun rc st' vres m' h01 hwf' hExt => ?_⟩
  exact ⟨fun h1 hpi hm' =>
      (hQ rc st' vres m' h01 hwf' hExt).1 h1 hpi
        (by have h := acbCtxPtrs_of_arbCtxPtrs
              (by framecalc using hm' : (ArbCtxPtrs ctxPtr poolPtr st' scrPtr scrCap ⋆ _) m')
            framecalc using h),
    fun h0 hm' =>
      (hQ rc st' vres m' h01 hwf' hExt).2 h0
        (by have h := acbCtxPtrs_of_arbCtxPtrs
              (by framecalc using hm' : (ArbCtxPtrs ctxPtr poolPtr st' scrPtr scrCap ⋆ _) m')
            framecalc using h)⟩

private theorem arbSinCosFullSpec_le_acb :
    Spec.Le (AcbArbDeps.arbSinCosFullSpec) (arbSinCosFullSpec) := by
  rintro ⟨ctxPtr, sPtr, cPtr, xPtr, prec, ⟨⟩⟩ m Q X ⟨hprec, hmode⟩
  rcases hmode with
    ⟨poolPtr, scrPtr, scrCap, st, vx, R, hsNz, hcNz, hwf, hcap, hpos, hfit, hm, hQ⟩ |
    ⟨poolPtr, scrPtr, scrCap, st, vx, R, hsNz, hcZ, hwf, hcap, hpos, hfit, hm, hQ⟩ |
    ⟨poolPtr, scrPtr, scrCap, st, vx, R, hsNz, hcZ, hsx, hwf, hcap, hpos, hfit, hm, hQ⟩ |
    ⟨poolPtr, scrPtr, scrCap, st, vx, R, hsZ, hcNz, hwf, hcap, hpos, hfit, hm, hQ⟩ |
    ⟨poolPtr, scrPtr, scrCap, st, vx, R, hsZ, hcNz, hcx, hwf, hcap, hpos, hfit, hm, hQ⟩
  · have hsx : sPtr ≠ xPtr :=
      acb_arbSlot_ne_arbAt (by framecalc using hm : (ArbSlot sPtr ⋆ ArbAt st xPtr vx ⋆ _) m)
    have hcx : cPtr ≠ xPtr :=
      acb_arbSlot_ne_arbAt (by framecalc using hm : (ArbSlot cPtr ⋆ ArbAt st xPtr vx ⋆ _) m)
    have hxs : xPtr ≠ sPtr := hsx.symm
    have hxc : xPtr ≠ cPtr := hcx.symm
    have hm1 := arbCtxPtrs_of_acbCtxPtrs hcap hpos hfit
      (by framecalc using hm : (AcbCtxPtrs ctxPtr poolPtr st scrPtr scrCap ⋆ _) m)
    refine ⟨poolPtr, scrPtr, st, scrCap, vx, R, hwf, hprec,
      by unfold ArbSinCosPre OptArbSlot; simp only [hsx, hcx, hsNz, hcNz, ↓reduceIte]
         framecalc using hm1,
      fun rc st' vs vc m' h01 hwf' hExt => ?_⟩
    exact ⟨fun h1 hsc hm' => by
        unfold OptArbAt ArbSinCosRest at hm'
        simp only [hsNz, hcNz, hxs, hxc, or_self, ↓reduceIte] at hm'
        exact (hQ rc st' vs vc m' h01 hwf' hExt).1 h1 hsc
          (by have h := acbCtxPtrs_of_arbCtxPtrs
                (by framecalc using hm' : (ArbCtxPtrs ctxPtr poolPtr st' scrPtr scrCap ⋆ _) m')
              framecalc using h),
      fun h0 hm' => by
        unfold OptArbSlot ArbSinCosRest at hm'
        simp only [hsNz, hcNz, hxs, hxc, or_self, ↓reduceIte] at hm'
        exact (hQ rc st' vs vc m' h01 hwf' hExt).2 h0
          (by have h := acbCtxPtrs_of_arbCtxPtrs
                (by framecalc using hm' : (ArbCtxPtrs ctxPtr poolPtr st' scrPtr scrCap ⋆ _) m')
              framecalc using h)⟩
  · subst hcZ
    have hsx : sPtr ≠ xPtr :=
      acb_arbSlot_ne_arbAt (by framecalc using hm : (ArbSlot sPtr ⋆ ArbAt st xPtr vx ⋆ _) m)
    have hxs : xPtr ≠ sPtr := hsx.symm
    have hm1 := arbCtxPtrs_of_acbCtxPtrs hcap hpos hfit
      (by framecalc using hm : (AcbCtxPtrs ctxPtr poolPtr st scrPtr scrCap ⋆ _) m)
    refine ⟨poolPtr, scrPtr, st, scrCap, vx, R, hwf, hprec, ?_,
      fun rc st' vs vc m' h01 hwf' hExt => ?_⟩
    · unfold ArbSinCosPre OptArbSlot; simp only [hsx, hsNz, ↓reduceIte]
      by_cases h0 : 0#64 = xPtr
      · simp only [h0, ↓reduceIte]; framecalc using hm1
      · simp only [h0, ↓reduceIte]; framecalc using hm1
    · exact ⟨fun h1 hsc hm' => by
          unfold OptArbAt ArbSinCosRest at hm'; simp only [hsNz, hxs, false_or, ↓reduceIte] at hm'
          by_cases h0 : xPtr = 0#64
          · simp only [h0, ↓reduceIte] at hm'
            exact (hQ rc st' vs m' h01 hwf' hExt).1 h1 (fun r hr => (hsc r hr).1)
              (by have h := acbCtxPtrs_of_arbCtxPtrs
                    (by framecalc using hm' : (ArbCtxPtrs ctxPtr poolPtr st' scrPtr scrCap ⋆ _) m')
                  framecalc using h)
          · simp only [h0, ↓reduceIte] at hm'
            exact (hQ rc st' vs m' h01 hwf' hExt).1 h1 (fun r hr => (hsc r hr).1)
              (by have h := acbCtxPtrs_of_arbCtxPtrs
                    (by framecalc using hm' : (ArbCtxPtrs ctxPtr poolPtr st' scrPtr scrCap ⋆ _) m')
                  framecalc using h),
        fun h0 hm' => by
          unfold OptArbSlot ArbSinCosRest at hm'; simp only [hsNz, hxs, false_or, ↓reduceIte] at hm'
          by_cases hx0 : xPtr = 0#64
          · simp only [hx0, ↓reduceIte] at hm'
            exact (hQ rc st' vs m' h01 hwf' hExt).2 h0
              (by have h := acbCtxPtrs_of_arbCtxPtrs
                    (by framecalc using hm' : (ArbCtxPtrs ctxPtr poolPtr st' scrPtr scrCap ⋆ _) m')
                  framecalc using h)
          · simp only [hx0, ↓reduceIte] at hm'
            exact (hQ rc st' vs m' h01 hwf' hExt).2 h0
              (by have h := acbCtxPtrs_of_arbCtxPtrs
                    (by framecalc using hm' : (ArbCtxPtrs ctxPtr poolPtr st' scrPtr scrCap ⋆ _) m')
                  framecalc using h)⟩
  · subst hcZ; subst hsx
    have hm1 := arbCtxPtrs_of_acbCtxPtrs hcap hpos hfit
      (by framecalc using hm : (AcbCtxPtrs ctxPtr poolPtr st scrPtr scrCap ⋆ _) m)
    refine ⟨poolPtr, scrPtr, st, scrCap, vx, R, hwf, hprec,
      by unfold ArbSinCosPre OptArbSlot; simp only [hsNz, ↓reduceIte]; framecalc using hm1,
      fun rc st' vs vc m' h01 hwf' hExt => ?_⟩
    exact ⟨fun h1 hsc hm' => by
        unfold OptArbAt ArbSinCosRest at hm'
        simp only [hsNz, true_or, ↓reduceIte] at hm'
        exact (hQ rc st' vs m' h01 hwf' hExt).1 h1 (fun r hr => (hsc r hr).1)
          (by have h := acbCtxPtrs_of_arbCtxPtrs
                (by framecalc using hm' : (ArbCtxPtrs ctxPtr poolPtr st' scrPtr scrCap ⋆ _) m')
              framecalc using h),
      fun h0 hm' => by
        unfold OptArbSlot ArbSinCosRest at hm'
        simp only [hsNz, true_or, ↓reduceIte] at hm'
        exact (hQ rc st' vs m' h01 hwf' hExt).2 h0
          (by have h := acbCtxPtrs_of_arbCtxPtrs
                (by framecalc using hm' : (ArbCtxPtrs ctxPtr poolPtr st' scrPtr scrCap ⋆ _) m')
              framecalc using h)⟩
  · subst hsZ
    have hcx : cPtr ≠ xPtr :=
      acb_arbSlot_ne_arbAt (by framecalc using hm : (ArbSlot cPtr ⋆ ArbAt st xPtr vx ⋆ _) m)
    have hxc : xPtr ≠ cPtr := hcx.symm
    have hm1 := arbCtxPtrs_of_acbCtxPtrs hcap hpos hfit
      (by framecalc using hm : (AcbCtxPtrs ctxPtr poolPtr st scrPtr scrCap ⋆ _) m)
    refine ⟨poolPtr, scrPtr, st, scrCap, vx, R, hwf, hprec, ?_,
      fun rc st' vs vc m' h01 hwf' hExt => ?_⟩
    · unfold ArbSinCosPre OptArbSlot; simp only [hcx, hcNz, ↓reduceIte]
      by_cases h0 : 0#64 = xPtr
      · simp only [h0, ↓reduceIte]; framecalc using hm1
      · simp only [h0, ↓reduceIte]; framecalc using hm1
    · exact ⟨fun h1 hsc hm' => by
          unfold OptArbAt ArbSinCosRest at hm'; simp only [hcNz, hxc, or_false, ↓reduceIte] at hm'
          by_cases h0 : xPtr = 0#64
          · simp only [h0, ↓reduceIte] at hm'
            exact (hQ rc st' vc m' h01 hwf' hExt).1 h1 (fun r hr => (hsc r hr).2)
              (by have h := acbCtxPtrs_of_arbCtxPtrs
                    (by framecalc using hm' : (ArbCtxPtrs ctxPtr poolPtr st' scrPtr scrCap ⋆ _) m')
                  framecalc using h)
          · simp only [h0, ↓reduceIte] at hm'
            exact (hQ rc st' vc m' h01 hwf' hExt).1 h1 (fun r hr => (hsc r hr).2)
              (by have h := acbCtxPtrs_of_arbCtxPtrs
                    (by framecalc using hm' : (ArbCtxPtrs ctxPtr poolPtr st' scrPtr scrCap ⋆ _) m')
                  framecalc using h),
        fun h0 hm' => by
          unfold OptArbSlot ArbSinCosRest at hm'; simp only [hcNz, hxc, or_false, ↓reduceIte] at hm'
          by_cases hx0 : xPtr = 0#64
          · simp only [hx0, ↓reduceIte] at hm'
            exact (hQ rc st' vc m' h01 hwf' hExt).2 h0
              (by have h := acbCtxPtrs_of_arbCtxPtrs
                    (by framecalc using hm' : (ArbCtxPtrs ctxPtr poolPtr st' scrPtr scrCap ⋆ _) m')
                  framecalc using h)
          · simp only [hx0, ↓reduceIte] at hm'
            exact (hQ rc st' vc m' h01 hwf' hExt).2 h0
              (by have h := acbCtxPtrs_of_arbCtxPtrs
                    (by framecalc using hm' : (ArbCtxPtrs ctxPtr poolPtr st' scrPtr scrCap ⋆ _) m')
                  framecalc using h)⟩
  · subst hsZ; subst hcx
    have hne : 0#64 ≠ cPtr := hcNz.symm
    have hm1 := arbCtxPtrs_of_acbCtxPtrs hcap hpos hfit
      (by framecalc using hm : (AcbCtxPtrs ctxPtr poolPtr st scrPtr scrCap ⋆ _) m)
    refine ⟨poolPtr, scrPtr, st, scrCap, vx, R, hwf, hprec,
      by unfold ArbSinCosPre OptArbSlot; simp only [hne, hcNz, ↓reduceIte]; framecalc using hm1,
      fun rc st' vs vc m' h01 hwf' hExt => ?_⟩
    exact ⟨fun h1 hsc hm' => by
        unfold OptArbAt ArbSinCosRest at hm'
        simp only [hcNz, or_true, ↓reduceIte] at hm'
        exact (hQ rc st' vc m' h01 hwf' hExt).1 h1 (fun r hr => (hsc r hr).2)
          (by have h := acbCtxPtrs_of_arbCtxPtrs
                (by framecalc using hm' : (ArbCtxPtrs ctxPtr poolPtr st' scrPtr scrCap ⋆ _) m')
              framecalc using h),
      fun h0 hm' => by
        unfold OptArbSlot ArbSinCosRest at hm'
        simp only [hcNz, or_true, ↓reduceIte] at hm'
        exact (hQ rc st' vc m' h01 hwf' hExt).2 h0
          (by have h := acbCtxPtrs_of_arbCtxPtrs
                (by framecalc using hm' : (ArbCtxPtrs ctxPtr poolPtr st' scrPtr scrCap ⋆ _) m')
              framecalc using h)⟩

private theorem arbAtanhFullSpec_le_acb :
    Spec.Le (AcbArbDeps.arbAtanhFullSpec) (arbAtanhFullSpec) := by
  rintro ⟨ctxPtr, resPtr, xPtr, prec, ⟨⟩⟩ m Q X
    ⟨poolPtr, scrPtr, scrCap, st, vx, R, hwf, hprec, hcap, hpos, hfit, hm, hQ⟩
  have hne : resPtr ≠ xPtr :=
    acb_arbSlot_ne_arbAt (by framecalc using hm : (ArbSlot resPtr ⋆ ArbAt st xPtr vx ⋆ _) m)
  have hm1 := arbCtxPtrs_of_acbCtxPtrs hcap hpos hfit
    (by framecalc using hm : (AcbCtxPtrs ctxPtr poolPtr st scrPtr scrCap ⋆ _) m)
  refine ⟨poolPtr, scrPtr, st, scrCap, vx, R, hwf,
    fun b hb => by cases Option.some.inj hb; exact hprec,
    by unfold ArbUnaryPre; simp only [hne, ↓reduceIte]; framecalc using hm1,
    fun rc st' vres m' h01 hwf' hExt => ?_⟩
  exact ⟨fun h1 hinc hdom hm' => by
      unfold ArbUnaryRest at hm'; simp only [hne, ↓reduceIte] at hm'
      exact (hQ rc st' vres m' h01 hwf' hExt).1 h1
        (fun r hr h1' h2' => hinc r hr ⟨h1', h2'⟩) (hdom rfl)
        (by have h := acbCtxPtrs_of_arbCtxPtrs
              (by framecalc using hm' : (ArbCtxPtrs ctxPtr poolPtr st' scrPtr scrCap ⋆ _) m')
            framecalc using h),
    fun h0 hm' => by
      unfold ArbUnaryRest at hm'; simp only [hne, ↓reduceIte] at hm'
      exact (hQ rc st' vres m' h01 hwf' hExt).2 h0
        (by have h := acbCtxPtrs_of_arbCtxPtrs
              (by framecalc using hm' : (ArbCtxPtrs ctxPtr poolPtr st' scrPtr scrCap ⋆ _) m')
            framecalc using h)⟩

/-! ## 2. Closed 182-Function `flintAcbSegCert` & `flintAcbMod_ok` -/

public section

/-- Closed 182-function specification environment for `flintAcbMod`
(`44` `BigNumOom` + `30` `Mag` + `32` `ArfOom` + `44` `Arb` + `32` `Acb`). -/
abbrev flintAcbFullEnv : Env :=
  Env.ofTable
    (bigNumOomSpecs ++ flintMagSpecs ++ flintArfOomSpecs ++ flintArbFullSpecs ++ flintAcbFullSpecs)

/-- Discharges all 14 `AcbMath.RealTransLaws` fields from `RealTrans.rt_all_realTransLaws`. -/
theorem realTransLaws_of_ref (hR : RealRefSpec) : RealTransLaws := by
  have h := rt_all_realTransLaws hR
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

theorem flintAcb_allFns_wf : AllFns Fn.Wf flintAcb_fns := by
  simp only [AllFns, flintAcb_fns]
  exact ⟨acb_is_finite_wf, acb_zero_wf, acb_one_wf, acb_onei_wf, acb_indeterminate_wf, acb_set_wf,
    acb_set_arb_wf, acb_set_si_wf, acb_set_fmpq_wf, acb_set_round_wf, acb_neg_wf, acb_conj_wf,
    acb_contains_zero_wf, acb_is_zero_wf, acb_overlaps_wf, acb_is_real_wf, acb_add_wf, acb_sub_wf,
    acb_mul_wf, acb_mul_arb_wf, acb_inv_wf, acb_div_wf, acb_pow_ui_wf, acb_abs_wf, acb_arg_wf,
    acb_sqrt_wf, acb_exp_wf, acb_log_wf, acb_sin_wf, acb_cos_wf, acb_atan_wf, acb_atanh_wf,
    trivial⟩

theorem flintAcbMod_allFns_wf : AllFns Fn.Wf flintAcbMod.fns :=
  AllFns.append flintArbMod_allFns_wf flintAcb_allFns_wf

private theorem acbMod_mag_sigs :
    flintMagSpecs.map SpecEntry.sig = flintMag_fns.map Fn.sig := rfl

private theorem acbMod_arf_sigs :
    flintArfOomSpecs.map SpecEntry.sig = flintArf_fns.map Fn.sig := rfl

theorem flintAcbFullSpecs_sigs :
    flintAcbFullSpecs.map SpecEntry.sig = flintAcb_fns.map Fn.sig := rfl

theorem flintAcbMod_sigs :
    (bigNumOomSpecs ++ flintMagSpecs ++ flintArfOomSpecs ++ flintArbFullSpecs ++
      flintAcbFullSpecs).map SpecEntry.sig = flintAcbMod.fns.map Fn.sig := by
  simp only [flintAcbMod, List.map_append, bigNumOomSpecs_sigs, acbMod_mag_sigs,
    acbMod_arf_sigs, flintArbFullSpecs_sigs, flintAcbFullSpecs_sigs]

theorem flintAcbMod_checkAcyclicTrie : flintAcbMod.checkAcyclicTrie = true := by
  decide +kernel

/-- Reusable `Γ`-parametric segment certificate for all `32` FLINT / Arb `acb` C0 functions over
`bigNumOomSpecs ++ flintMagSpecs ++ flintArfOomSpecs ++ flintArbFullSpecs`. -/
theorem flintAcbSegCert (hLaws : RealTransLaws) :
    SegCert (bigNumOomSpecs ++ flintMagSpecs ++ flintArfOomSpecs ++ flintArbFullSpecs)
      flintAcb_fns flintAcbFullSpecs := by
  intro Γ hDeps hOwn
  have hMag : Γ.Sat flintMagSpecs :=
    fun e he =>
      hDeps e (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ he)))
  have hArf : Γ.Sat flintArfOomSpecs :=
    fun e he => hDeps e (List.mem_append_left _ (List.mem_append_right _ he))
  have hArb : Γ.Sat flintArbFullSpecs :=
    fun e he => hDeps e (List.mem_append_right _ he)
  -- Mag & Arf dependencies
  have hMagSet : Γ.Has "mag_set" magSetSpec :=
    hMag.has (e := ⟨"mag_set", [i64, i64], [], magSetSpec, true⟩)
      (by simp [flintMagSpecs]) (by xfree)
  have hMagAdd : Γ.Has "mag_add" magAddSpec :=
    hMag.has (e := ⟨"mag_add", [i64, i64, i64], [], magAddSpec, true⟩)
      (by simp [flintMagSpecs]) (by xfree)
  have hMagSqrt : Γ.Has "mag_sqrt" magSqrtSpec :=
    hMag.has (e := ⟨"mag_sqrt", [i64, i64], [], magSqrtSpec, true⟩)
      (by simp [flintMagSpecs]) (by xfree)
  have hAlloc := has_arb_ctx_alloc hArf
  have hArfZero := has_arf_zero hArf
  have hArf0 : Γ.Sat flintArfSpecs := sat_flintArfSpecs_of_oom hArf
  have hArfSgn : Γ.Has "arf_sgn" arfSgnSpec :=
    hArf0.has_of_noExit_false (e := ⟨"arf_sgn", [i64, i64], [i64], arfSgnSpec, false⟩)
      (by simp [flintArfSpecs]) rfl
  have hArfGetMag : Γ.Has "arf_get_mag" arfGetMagSpec :=
    hArf0.has_of_noExit_false (e := ⟨"arf_get_mag", [i64, i64, i64], [], arfGetMagSpec, false⟩)
      (by simp [flintArfSpecs]) rfl
  -- Bridged `AcbArbDeps` capabilities from `flintArbFullSpecs`
  have hArbFin := (has_arb_is_finite hArb).of_le arbIsFiniteFullSpec_le_acb
  have hArbZero := has_arb_zero hArb
  have hArbOne := has_arb_one hArb
  have hArbIndet := has_arb_indeterminate hArb
  have hArbSet := (has_arb_set hArb).of_le arbSetFullSpec_le_acb
  have hArbSetDisj : Γ.Has "arb_set" AcbArbDeps.arbSetDisjSpec := hArbSet.of_le Spec.le_or_left
  have hArbSetSi := (has_arb_set_si hArb).of_le arbSetSiFullSpec_le_acb
  have hArbSetFmpq := (has_arb_set_fmpq hArb).of_le arbSetFmpqFullSpec_le_acb
  have hArbRnd := (has_arb_set_round hArb).of_le arbSetRoundFullSpec_le_acb
  have hArbRndDisj : Γ.Has "arb_set_round" (AcbArbDeps.arbUnaryDisjSpec (fun _ => True) id) :=
    hArbRnd.of_le Spec.le_or_left
  have hArbNeg := (has_arb_neg hArb).of_le arbNegFullSpec_le_acb
  have hArbNegDisj : Γ.Has "arb_neg" AcbArbDeps.arbNegDisjSpec := hArbNeg.of_le Spec.le_or_left
  have hArbCz := (has_arb_contains_zero hArb).of_le arbContainsZeroFullSpec_le_acb
  have hArbIsZero := (has_arb_is_zero hArb).of_le arbIsZeroFullSpec_le_acb
  have hArbPos := (has_arb_is_positive hArb).of_le arbIsPositiveFullSpec_le_acb
  have hArbNegP := (has_arb_is_negative hArb).of_le arbIsNegativeFullSpec_le_acb
  have hArbMul2 := (has_arb_mul_2exp_si hArb).of_le arbMul2ExpSiFullSpec_le_acb
  have hArbMul2Inp : Γ.Has "arb_mul_2exp_si" AcbArbDeps.arbMul2ExpSiInplaceSpec :=
    hArbMul2.of_le Spec.le_or_right
  have hArbOv := (has_arb_overlaps hArb).of_le arbOverlapsFullSpec_le_acb
  have hArbAdd := (has_arb_add hArb).of_le arbBinaryFullSpec_le_acb
  have hArbAddDisj : Γ.Has "arb_add" (AcbArbDeps.arbBinaryDisjSpec (fun _ _ => True) (· + ·)) :=
    hArbAdd.of_le Spec.le_or_left
  have hArbSub := (has_arb_sub hArb).of_le arbBinaryFullSpec_le_acb
  have hArbSubDisj : Γ.Has "arb_sub" (AcbArbDeps.arbBinaryDisjSpec (fun _ _ => True) (· - ·)) :=
    hArbSub.of_le Spec.le_or_left
  have hArbMul := (has_arb_mul hArb).of_le arbBinaryFullSpec_le_acb
  have hArbMulDisj : Γ.Has "arb_mul" (AcbArbDeps.arbBinaryDisjSpec (fun _ _ => True) (· * ·)) :=
    hArbMul.of_le Spec.le_or_left
  have hArbSqr := (has_arb_sqr hArb).of_le arbSqrFullSpec_le_acb
  have hArbDiv : Γ.Has "arb_div" AcbArbDeps.arbDivFullSpec :=
    (has_arb_div hArb).of_le
      (spec_or_le arbBinaryFullSpec_le_acb_disj arbBinaryFullSpec_le_acb_inplaceL)
  have hArbDivDisj : Γ.Has "arb_div"
      (AcbArbDeps.arbBinaryDisjSpec (fun _ ry => ry ≠ 0) (· / ·)) :=
    hArbDiv.of_le Spec.le_or_left
  have hArbInv : Γ.Has "arb_inv" AcbArbDeps.arbInvSpec :=
    (has_arb_inv hArb).of_le (fun xs m Q X h => by
      have hcore := arbUnaryFullSpec_le_acb_core (B := none) (P := fun r => r ≠ 0)
        (f := (·⁻¹)) (g := fun r => 1 / r) (certDom := true)
        (fun r _ => by rw [CReal.div_eq_mul_inv, CReal.one_mul])
      exact hcore xs m Q X ⟨(fun _ h0 => nomatch h0), h⟩)
  have hArbInvDisj : Γ.Has "arb_inv"
      (AcbArbDeps.arbUnaryDisjSpec (fun r => r ≠ 0) (fun r => 1 / r)) :=
    hArbInv.of_le Spec.le_or_left
  have hArbSqrt : Γ.Has "arb_sqrt" AcbArbDeps.arbSqrtFullSpec :=
    (has_arb_sqrt hArb).of_le (fun xs m Q X h =>
      arbUnaryFullSpec_le_acb_core (B := none) (fun _ _ => rfl) xs m Q X
        ⟨(fun _ h0 => nomatch h0), h⟩)
  have hArbHypot := (has_arb_hypot hArb).of_le arbBinaryFullSpec_le_acb_disj
  have hArbAtan : Γ.Has "arb_atan" AcbArbDeps.arbAtanFullSpec :=
    (has_arb_atan hArb).of_le (fun xs m Q X ⟨hprec, h⟩ =>
      arbUnaryFullSpec_le_acb_core (B := some (2 ^ 27)) (fun _ _ => rfl) xs m Q X
        ⟨fun b hb => by cases Option.some.inj hb; exact hprec, h⟩)
  have hArbPi := (has_arb_const_pi hArb).of_le arbConstPiFullSpec_le_acb
  have hArbExp : Γ.Has "arb_exp" AcbArbDeps.arbExpFullSpec :=
    (has_arb_exp hArb).of_le (fun xs m Q X ⟨hprec, h⟩ =>
      arbUnaryFullSpec_le_acb_core (B := some (2 ^ 28)) (fun _ _ => rfl) xs m Q X
        ⟨fun b hb => by cases Option.some.inj hb; exact hprec, h⟩)
  have hArbLog : Γ.Has "arb_log" AcbArbDeps.arbLogFullSpec :=
    (has_arb_log hArb).of_le (fun xs m Q X ⟨hprec, h⟩ =>
      arbUnaryFullSpec_le_acb_core (B := some (2 ^ 26)) (fun _ _ => rfl) xs m Q X
        ⟨fun b hb => by cases Option.some.inj hb; exact hprec, h⟩)
  have hArbSinCos := (has_arb_sin_cos hArb).of_le arbSinCosFullSpec_le_acb
  have hArbAtanh := (has_arb_atanh hArb).of_le arbAtanhFullSpec_le_acb
  -- Internal `acb` capabilities from `flintAcbFullSpecs`
  have hAcbFin := has_acb_is_finite hOwn
  have hAcbZero := has_acb_zero hOwn
  have hAcbOne := has_acb_one hOwn
  have hAcbIndet := has_acb_indeterminate hOwn
  have hAcbSetDisj := has_acb_set_disj hOwn
  have hAcbRndDisj : Γ.Has "acb_set_round" (acbUnaryDisjFullSpec (fun _ => True) id) :=
    (has_acb_set_round hOwn).of_le Spec.le_or_left
  have hAcbCz := has_acb_contains_zero hOwn
  have hAcbIsZero := has_acb_is_zero hOwn
  have hAcbReal := has_acb_is_real hOwn
  have hAcbAddDisj : Γ.Has "acb_add" (acbBinaryDisjFullSpec (fun _ _ => True) CComplex.cAdd) :=
    (has_acb_add hOwn).of_le Spec.le_or_left
  have hAcbSubDisj : Γ.Has "acb_sub" (acbBinaryDisjFullSpec (fun _ _ => True) CComplex.cSub) :=
    (has_acb_sub hOwn).of_le Spec.le_or_left
  have hAcbMul := has_acb_mul hOwn
  have hAcbDivDisj : Γ.Has "acb_div"
      (acbBinaryDisjFullSpec (fun _ v => v ≠ (0, 0)) cComplexDiv) :=
    (has_acb_div hOwn).of_le Spec.le_or_left
  have hAcbAbs := has_acb_abs hOwn
  have hAcbArg := has_acb_arg hOwn
  have hAcbLog := has_acb_log hOwn
  simp only [TableImpl, flintAcb_fns, flintAcbFullSpecs]
  exact ⟨
    ⟨⟨rfl, rfl, rfl⟩, acb_is_finite_wp Γ hArbFin⟩,
    ⟨⟨rfl, rfl, rfl⟩, acb_zero_wp Γ hArbZero⟩,
    ⟨⟨rfl, rfl, rfl⟩, acb_one_wp Γ hArbOne hArbZero⟩,
    ⟨⟨rfl, rfl, rfl⟩, acb_onei_wp Γ hArbZero hArbOne⟩,
    ⟨⟨rfl, rfl, rfl⟩, acb_indeterminate_wp Γ hArbIndet⟩,
    ⟨⟨rfl, rfl, rfl⟩, acb_set_wp Γ hArbSet⟩,
    ⟨⟨rfl, rfl, rfl⟩, acb_set_arb_wp Γ hArbSetDisj hArbZero⟩,
    ⟨⟨rfl, rfl, rfl⟩, acb_set_si_wp Γ hArbSetSi hArbZero⟩,
    ⟨⟨rfl, rfl, rfl⟩, acb_set_fmpq_wp Γ hArbSetFmpq hArbZero⟩,
    ⟨⟨rfl, rfl, rfl⟩, acb_set_round_wp Γ hArbRnd⟩,
    ⟨⟨rfl, rfl, rfl⟩, acb_neg_wp Γ hArbNeg⟩,
    ⟨⟨rfl, rfl, rfl⟩, acb_conj_wp Γ hArbSet hArbNeg⟩,
    ⟨⟨rfl, rfl, rfl⟩, acb_contains_zero_wp Γ hArbCz⟩,
    ⟨⟨rfl, rfl, rfl⟩, acb_is_zero_wp Γ hArbIsZero⟩,
    ⟨⟨rfl, rfl, rfl⟩, acb_overlaps_wp Γ hArbOv⟩,
    ⟨⟨rfl, rfl, rfl⟩, acb_is_real_wp Γ hArbIsZero⟩,
    ⟨⟨rfl, rfl, rfl⟩, acb_add_wp Γ hArbAdd⟩,
    ⟨⟨rfl, rfl, rfl⟩, acb_sub_wp Γ hArbSub⟩,
    ⟨⟨rfl, rfl, rfl⟩, acb_mul_wp Γ hAlloc hAcbFin hAcbIndet hArbSetDisj hArbMul hArbAddDisj
      hArbSubDisj⟩,
    ⟨⟨rfl, rfl, rfl⟩, acb_mul_arb_wp Γ hAlloc hArbSetDisj hArbMul⟩,
    ⟨⟨rfl, rfl, rfl⟩, acb_inv_wp Γ hAlloc hAcbFin hAcbCz hAcbIndet hAcbReal hArbZero hArbSetDisj
      hArbNegDisj hArbSqr hArbAddDisj hArbDivDisj hArbInv⟩,
    ⟨⟨rfl, rfl, rfl⟩, acb_div_wp Γ hAlloc hAcbFin hAcbCz hAcbIndet hAcbReal hArbSetDisj hArbSqr
      hArbMul hArbAddDisj hArbSubDisj hArbDiv⟩,
    ⟨⟨rfl, rfl, rfl⟩, acb_pow_ui_wp Γ hAlloc hAcbFin hAcbOne hAcbIndet hAcbSetDisj hAcbMul
      hAcbRndDisj⟩,
    ⟨⟨rfl, rfl, rfl⟩, acb_abs_wp Γ hArbHypot⟩,
    ⟨⟨rfl, rfl, rfl⟩, acb_arg_wp Γ hLaws hAlloc hAcbFin hAcbIsZero hArbZero hArbIndet hArbIsZero
      hArbPos hArbNegP hArbDivDisj hArbAtan hArbPi hArbMul2Inp hArbAddDisj hArbSubDisj
      hArbNegDisj hArfZero hArfGetMag hMagAdd hMagSet⟩,
    ⟨⟨rfl, rfl, rfl⟩, acb_sqrt_wp Γ hAlloc hAcbFin hAcbIndet hAcbZero hAcbAbs hArbZero hArbSetDisj
      hArbIsZero hArbPos hArbNegP hArbNeg hArbSqrt hArbAddDisj hArbSubDisj hArbMul2 hArbDivDisj
      hArbRndDisj hArfSgn hArfZero hArfGetMag hMagAdd hMagSqrt hMagSet⟩,
    ⟨⟨rfl, rfl, rfl⟩, acb_exp_wp Γ hLaws hAlloc hAcbFin hAcbIndet hAcbReal hArbZero hArbExp
      hArbSinCos hArbMulDisj⟩,
    ⟨⟨rfl, rfl, rfl⟩, acb_log_wp Γ hLaws hAlloc hAcbFin hAcbCz hAcbIndet hAcbReal hAcbArg hArbZero
      hArbPos hArbSqr hArbAddDisj hArbLog hArbMul2Inp hArbRndDisj⟩,
    ⟨⟨rfl, rfl, rfl⟩, acb_sin_wp Γ hLaws hAlloc hAcbFin hAcbIndet hAcbReal hArbZero hArbSinCos
      hArbExp hArbInvDisj hArbAddDisj hArbSubDisj hArbMul2Inp hArbMulDisj⟩,
    ⟨⟨rfl, rfl, rfl⟩, acb_cos_wp Γ hLaws hAlloc hAcbFin hAcbIndet hAcbReal hArbZero hArbSinCos
      hArbExp hArbInvDisj hArbAddDisj hArbSubDisj hArbMul2Inp hArbMulDisj hArbNegDisj⟩,
    ⟨⟨rfl, rfl, rfl⟩, acb_atan_wp Γ hLaws hAlloc hAcbFin hAcbIndet hAcbReal hAcbOne hAcbAddDisj
      hAcbSubDisj hAcbDivDisj hAcbLog hArbZero hArbSetDisj hArbNeg hArbAtan hArbMul2Inp
      hArbRndDisj⟩,
    ⟨⟨rfl, rfl, rfl⟩, acb_atanh_wp Γ hLaws hAlloc hAcbFin hAcbIndet hAcbReal hAcbOne hAcbAddDisj
      hAcbSubDisj hAcbDivDisj hAcbLog hAcbRndDisj hArbZero hArbSetDisj hArbFin hArbAtanh
      hArbMul2Inp⟩,
    trivial⟩

/-- Closed whole-module FrameCalc soundness for all `182` functions (`44` `BigNumOom` +
`30` `Mag` + `32` `ArfOom` + `44` `Arb` + `32` `Acb`) in `flintAcbMod` (`0` externs, `0` exits,
strictly acyclic). -/
theorem flintAcbMod_ok (hLaws : RealTransLaws) : ModuleOk flintAcbFullEnv flintAcbMod := by
  refine ModuleOk.ofCanonicalTrie flintAcbMod_checkAcyclicTrie flintAcbMod_allFns_wf
    (names_eq_of_sigs_eq flintAcbMod_sigs) (fun Γ hSat => ?_)
  have hBma : Γ.Sat (bigNumOomSpecs ++ flintMagSpecs ++ flintArfOomSpecs) :=
    fun e he => hSat e (List.mem_append_left _ (List.mem_append_left _ he))
  have hArb : Γ.Sat flintArbFullSpecs :=
    fun e he => hSat e (List.mem_append_left _ (List.mem_append_right _ he))
  have hAcb : Γ.Sat flintAcbFullSpecs :=
    fun e he => hSat e (List.mem_append_right _ he)
  have hBn : Γ.Sat bigNumOomSpecs :=
    fun e he => hBma e (List.mem_append_left _ (List.mem_append_left _ he))
  have hMag : Γ.Sat flintMagSpecs :=
    fun e he => hBma e (List.mem_append_left _ (List.mem_append_right _ he))
  have hArf : Γ.Sat flintArfOomSpecs :=
    fun e he => hBma e (List.mem_append_right _ he)
  have hBm : Γ.Sat (bigNumOomSpecs ++ flintMagSpecs) :=
    fun e he => hBma e (List.mem_append_left _ he)
  have hBmaa : Γ.Sat (bigNumOomSpecs ++ flintMagSpecs ++ flintArfOomSpecs ++ flintArbFullSpecs) :=
    fun e he => hSat e (List.mem_append_left _ he)
  have hBmSigs : (bigNumOomSpecs ++ flintMagSpecs).map SpecEntry.sig =
      (bigNumMod.fns ++ flintMag_fns).map Fn.sig := by
    simp only [List.map_append, bigNumOomSpecs_sigs, acbMod_mag_sigs]
  have hBmaSigs : (bigNumOomSpecs ++ flintMagSpecs ++ flintArfOomSpecs).map SpecEntry.sig =
      (bigNumMod.fns ++ flintMag_fns ++ flintArf_fns).map Fn.sig := by
    simp only [List.map_append, bigNumOomSpecs_sigs, acbMod_mag_sigs, acbMod_arf_sigs]
  have hBmaaSigs :
      (bigNumOomSpecs ++ flintMagSpecs ++ flintArfOomSpecs ++ flintArbFullSpecs).map SpecEntry.sig =
      (bigNumMod.fns ++ flintMag_fns ++ flintArf_fns ++ flintArb_fns).map Fn.sig := by
    simp only [List.map_append, bigNumOomSpecs_sigs, acbMod_mag_sigs, acbMod_arf_sigs,
      flintArbFullSpecs_sigs]
  exact TableImpl.append_sigs
    (TableImpl.append_sigs
      (TableImpl.append_sigs
        (TableImpl.append_sigs
          (bigNumOomSegCert Γ (Env.Sat.nil Γ) hBn)
          bigNumOomSpecs_sigs
          (flintMagSegCert_pub Γ (Env.Sat.nil Γ) hMag))
        hBmSigs
        (flintArfOomSegCert Γ hBm hArf))
      hBmaSigs
      (flintArbSegCert Γ hBma hArb))
    hBmaaSigs
    (flintAcbSegCert hLaws Γ hBmaa hAcb)

#assert_std3 realTransLaws_of_ref
#assert_std3 flintAcbSegCert
#assert_std3 flintAcbMod_ok

end

end LeanQbe.T.Examples.Flint.Proofs
