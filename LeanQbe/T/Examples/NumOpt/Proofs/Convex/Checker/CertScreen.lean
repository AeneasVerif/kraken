/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.CheckerSpecs
public import LeanQbe.T.Examples.NumOpt.Spec.Convex.GapSafeScreen
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.CheckerHelpers
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
import Init.Data.Rat.Lemmas
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalcExt.SubExpr
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.Checker.CertScreen`: Verified Gap-Safe Screening (`bwen_cert_screen_wp`)

Proves `bwen_cert_screen_wp` against `bwenCertScreenSpec` (`<= std3`, zero `sorry`/`admit`/`axiom`):
1. Preserves `out'.{D_lo, P_hi, gap_hi, rad_hi, certified, errCode} = out0.*` and writes
   `out'.screenedCount = cnt` across all paths (including the early-exit path and all three
   block kinds `BWEN`, `GROUP_SGL`, `ELITIST`).
2. Proves full **Tier-1 Gap-Safe screening soundness** (`ScreenFlagsSound`): whenever all blocks
   have `gKind = .bwen ∨ gWeight = 0`, bounds are finite, `βstar` is a global minimizer of
   `B := P.toBwenProblem ...`, `‖B.res βstar - θ‖₂² ≤ rad_hi²`, and `col_norm_hi[j] ≥ ‖X_j‖₂`,
   every coordinate screened to `ZERO` / `LO` / `HI` satisfies `βstar j = 0` / `B.lo j` / `B.hi j`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.NumOpt.Proofs.Checker.CertScreen

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext FC.Head LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Src.Checker
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerHelpers
open LeanQbe.T.Examples.GrindCheckers.Common
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind

/-! ## 1. Pure Bound-Decoding & `ScreenFlagCertRel` Helpers -/

/-- Per-coordinate `ScreenFlagCert` property at a single coordinate `j` and code `c`. -/
@[expose] public def ScreenFlagCertAt (P : UnifiedProb) (θ : RVec P.n) (rad : Rat)
    (c : BitVec 8) (j : Fin P.p) : Prop :=
  (c = 1#8 → (P.lo j = some 0 ∧ P.hi j = some 0) ∨
    (loSat (P.lo j) 0 ∧ hiSat (P.hi j) 0 ∧ ∃ tmpLo tmpHi cn delta vlo vhi : Rat,
      0 ≤ cn ∧ finSum (fun i : Fin P.n => ratSq (P.X i j)) ≤ ratSq cn ∧
      tmpLo ≤ P.xtVec θ j ∧ P.xtVec θ j ≤ tmpHi ∧ cn * rad ≤ delta ∧
      vlo ≤ tmpLo - delta ∧ tmpHi + delta ≤ vhi ∧
      (vhi < P.lamPos j ∨ ∃ h, P.hi j = some h ∧ h ≤ 0) ∧
      (-P.lamNeg j < vlo ∨ ∃ l, P.lo j = some l ∧ 0 ≤ l))) ∧
  (c = 2#8 → ∃ lj : Rat, P.lo j = some lj ∧ (P.hi j = some lj ∨
    ∃ tmpLo tmpHi cn delta vlo vhi : Rat,
      0 ≤ cn ∧ finSum (fun i : Fin P.n => ratSq (P.X i j)) ≤ ratSq cn ∧
      tmpLo ≤ P.xtVec θ j ∧ P.xtVec θ j ≤ tmpHi ∧ cn * rad ≤ delta ∧
      vlo ≤ tmpLo - delta ∧ tmpHi + delta ≤ vhi ∧
      vhi < (if 0 ≤ lj then P.lamPos j else -P.lamNeg j) + P.rho j * lj)) ∧
  (c = 3#8 → ∃ hj : Rat, P.hi j = some hj ∧ (P.lo j = some hj ∨
    ∃ tmpLo tmpHi cn delta vlo vhi : Rat,
      0 ≤ cn ∧ finSum (fun i : Fin P.n => ratSq (P.X i j)) ≤ ratSq cn ∧
      tmpLo ≤ P.xtVec θ j ∧ P.xtVec θ j ≤ tmpHi ∧ cn * rad ≤ delta ∧
      vlo ≤ tmpLo - delta ∧ tmpHi + delta ≤ vhi ∧
      (if hj ≤ 0 then -P.lamNeg j else P.lamPos j) + P.rho j * hj < vlo))

/-- Relational screening certificate: every coordinate either kept its initial flag or acquired a
verified `ScreenFlagCertAt` certificate (valid for arbitrary `Option Rat` boxes). -/
@[expose] public def ScreenFlagCertRel (P : UnifiedProb) (θ : RVec P.n) (rad : Rat)
    (scrBs0 scrBs : List (BitVec 8)) : Prop :=
  ∀ j : Fin P.p, scrBs.getD j.val 0#8 = scrBs0.getD j.val 0#8 ∨
    ScreenFlagCertAt P θ rad (scrBs.getD j.val 0#8) j

/-- Upgraded `bwen_cert_screen` contract delivering `ScreenFlagCert` under arbitrary `Option Rat`
box bounds and `ColNormHiOk`. -/
@[expose] public def bwenCertScreenFlagCertSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (probPtr, thetaPtr, colNormPtr, screenPtr, outPtr, ()) m Q _ =>
    ∃ (ps : BwenProbStruct) (pb : ProbBufs) (P : UnifiedProb)
      (thetaWs colNormWs : List (BitVec 64)) (scrBs : List (BitVec 8))
      (out0 : BwenCertOutStruct) (R : Mem 64 → Prop),
      (ProbMem probPtr ps pb ⋆ array64 thetaPtr thetaWs ⋆ array64 colNormPtr colNormWs ⋆
        array (t := i8) screenPtr scrBs ⋆ BwenCertOutMem outPtr out0 ⋆ R) m ∧
      ValidatedProb ps pb P ∧ thetaWs.length = P.n ∧ colNormWs.length = P.p ∧ scrBs.length = P.p ∧
      ∀ (cnt : BitVec 64) (scrBs' : List (BitVec 8)) (out' : BwenCertOutStruct) (m' : Mem 64),
        scrBs'.length = P.p → out'.D_lo = out0.D_lo → out'.P_hi = out0.P_hi →
        out'.gap_hi = out0.gap_hi → out'.rad_hi = out0.rad_hi → out'.certified = out0.certified →
        out'.errCode = out0.errCode → out'.screenedCount = cnt →
        (ProbMem probPtr ps pb ⋆ array64 thetaPtr thetaWs ⋆ array64 colNormPtr colNormWs ⋆
          array (t := i8) screenPtr scrBs' ⋆ BwenCertOutMem outPtr out' ⋆ R) m' →
        ((∀ g : Fin P.effNg, P.gKind g = .bwen ∨ P.gWeight g = 0) →
          (∀ i : Fin P.n, f64IsFinite (thetaWs.getD i.val 0#64) = true) →
          f64IsFinite out0.rad_hi = true → 0 ≤ f64ValRat out0.rad_hi →
          (∀ j : Fin P.p, f64IsFinite (colNormWs.getD j.val 0#64) = true →
            0 ≤ f64ValRat (colNormWs.getD j.val 0#64) ∧
            finSum (fun i : Fin P.n => ratSq (P.X i j)) ≤
              ratSq (f64ValRat (colNormWs.getD j.val 0#64))) →
          let θ : RVec P.n := fun i => f64ValRat (thetaWs.getD i.val 0#64)
          ScreenFlagCert P θ (f64ValRat out0.rad_hi) scrBs →
          ScreenFlagCert P θ (f64ValRat out0.rad_hi) scrBs') → Q (cnt, ()) m'

private theorem decodeLoBound_eq_some_of_fin {w : BitVec 64} {lo : Option Rat}
    (h : decodeLoBound w = some lo) (hf : f64IsFinite w = true) : lo = some (f64ValRat w) := by
  unfold decodeLoBound at h; simp only [hf, ↓reduceIte, Option.some.injEq] at h; exact h.symm

private theorem decodeHiBound_eq_some_of_fin {w : BitVec 64} {hi : Option Rat}
    (h : decodeHiBound w = some hi) (hf : f64IsFinite w = true) : hi = some (f64ValRat w) := by
  unfold decodeHiBound at h; simp only [hf, ↓reduceIte, Option.some.injEq] at h; exact h.symm

private theorem decodeLoBound_cases {w : BitVec 64} {lo : Option Rat}
    (h : decodeLoBound w = some lo) :
    (f64IsFinite w = true ∧ lo = some (f64ValRat w)) ∨ (w = ivNInfBits ∧ lo = none) := by
  unfold decodeLoBound at h
  by_cases hf : f64IsFinite w = true
  · simp only [hf, ↓reduceIte, Option.some.injEq] at h; exact Or.inl ⟨hf, h.symm⟩
  · simp only [hf, Bool.false_eq_true, ↓reduceIte] at h
    by_cases hni : (w == 0xFFF0000000000000#64) = true
    · simp only [hni, ↓reduceIte, Option.some.injEq] at h
      exact Or.inr ⟨beq_iff_eq.mp hni, h.symm⟩
    · simp only [Bool.eq_false_iff.mpr hni, Bool.false_eq_true, ↓reduceIte] at h; cases h

private theorem decodeHiBound_cases {w : BitVec 64} {hi : Option Rat}
    (h : decodeHiBound w = some hi) :
    (f64IsFinite w = true ∧ hi = some (f64ValRat w)) ∨ (w = ivPInfBits ∧ hi = none) := by
  unfold decodeHiBound at h
  by_cases hf : f64IsFinite w = true
  · simp only [hf, ↓reduceIte, Option.some.injEq] at h; exact Or.inl ⟨hf, h.symm⟩
  · simp only [hf, Bool.false_eq_true, ↓reduceIte] at h
    by_cases hpi : (w == 0x7FF0000000000000#64) = true
    · simp only [hpi, ↓reduceIte, Option.some.injEq] at h
      exact Or.inr ⟨beq_iff_eq.mp hpi, h.symm⟩
    · simp only [Bool.eq_false_iff.mpr hpi, Bool.false_eq_true, ↓reduceIte] at h; cases h

private theorem f64IsFinite_pinf_false : f64IsFinite 0x7FF0000000000000#64 = false := by decide

private theorem fcmpLeaf_eq_ninf_left_false {hj : BitVec 64} (hhF : f64IsFinite hj = true) :
    fcmpLeaf .eq .d ivNInfBits hj = false := by
  have hu : (unpackFloat .d hj).isFinite = true := (f64IsFinite_iff_isFinite hj).symm.trans hhF
  have hn : (match unpackFloat .d ivNInfBits with | .infinity _ => true | _ => false) = true := by
    decide
  unfold fcmpLeaf
  cases hni : unpackFloat .d ivNInfBits <;> rw [hni] at hn <;> try cases hn
  rename_i s; cases s <;> cases h : unpackFloat .d hj <;> rw [h] at hu <;> try cases hu
  all_goals rfl

private theorem decodeLoHi_eq_of_fcmp_eq {lj hj : BitVec 64} {lo hi : Option Rat}
    (hlo : decodeLoBound lj = some lo) (hhi : decodeHiBound hj = some hi)
    (heq : fcmpLeaf .eq .d lj hj = true) :
    f64IsFinite lj = true ∧ f64IsFinite hj = true ∧
    lo = some (f64ValRat lj) ∧ hi = some (f64ValRat lj) := by
  rcases decodeLoBound_cases hlo with ⟨hlF, rfl⟩ | ⟨rfl, rfl⟩
  · rcases decodeHiBound_cases hhi with ⟨hhF, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨hlF, hhF, rfl, congrArg some ((fcmpLeaf_eq_rat_eq hlF hhF).mp heq).symm⟩
    · exfalso; have hinf := (fcmpLeaf_eq_pinf_iff lj).mp heq
      rw [hinf, f64IsFinite_pinf_false] at hlF; cases hlF
  · rcases decodeHiBound_cases hhi with ⟨hhF, rfl⟩ | ⟨rfl, rfl⟩
    · exfalso; rw [fcmpLeaf_eq_ninf_left_false hhF] at heq; cases heq
    · exfalso
      exact Bool.false_ne_true
        ((show fcmpLeaf .eq .d ivNInfBits ivPInfBits = false by decide).symm.trans heq)

private theorem loSat_zero_of_le_zero {lj : BitVec 64} {lo : Option Rat}
    (hlo : decodeLoBound lj = some lo) (hle : fcmpLeaf .le .d lj 0#64 = true) : loSat lo 0 := by
  rcases decodeLoBound_cases hlo with ⟨hlF, rfl⟩ | ⟨_, rfl⟩
  · exact (fcmpLeaf_le_zero_iff hlF).mp hle
  · trivial

private theorem hiSat_zero_of_ge_zero {hj : BitVec 64} {hi : Option Rat}
    (hhi : decodeHiBound hj = some hi) (hge : fcmpLeaf .le .d 0#64 hj = true) : hiSat hi 0 := by
  rcases decodeHiBound_cases hhi with ⟨hhF, rfl⟩ | ⟨_, rfl⟩
  · have hle := (fcmpLeaf_eq_rat_le f64IsFinite_zero hhF).mp hge; rwa [f64ValRat_zero] at hle
  · trivial

private theorem lo_ge_zero_of_fcmp_ge {lj : BitVec 64} {lo : Option Rat}
    (hlo : decodeLoBound lj = some lo) (hge : fcmpLeaf .ge .d lj 0#64 = true) :
    ∃ l : Rat, lo = some l ∧ 0 ≤ l := by
  rcases decodeLoBound_cases hlo with ⟨hlF, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨f64ValRat lj, rfl, (fcmpLeaf_ge_zero_iff hlF).mp hge⟩
  · exfalso
    exact Bool.false_ne_true
      ((show fcmpLeaf .ge .d ivNInfBits 0#64 = false by decide).symm.trans hge)

private theorem hi_le_zero_of_fcmp_le {hj : BitVec 64} {hi : Option Rat}
    (hhi : decodeHiBound hj = some hi) (hle : fcmpLeaf .le .d hj 0#64 = true) :
    ∃ h : Rat, hi = some h ∧ h ≤ 0 := by
  rcases decodeHiBound_cases hhi with ⟨hhF, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨f64ValRat hj, rfl, (fcmpLeaf_le_zero_iff hhF).mp hle⟩
  · exfalso
    exact Bool.false_ne_true
      ((show fcmpLeaf .le .d ivPInfBits 0#64 = false by decide).symm.trans hle)

private theorem not_tier1_of_non_bwen {P : UnifiedProb} (gF : Fin P.effNg)
    {kd : BitVec 32} {gw : BitVec 64}
    (hkd : (P.ng = 0 → kd = 0#32) ∧ (P.ng > 0 → decodeBlockKind kd.toNat = some (P.gKind gF)))
    (hgw : f64IsFinite gw = true ∧ f64ValRat gw = P.gWeight gF)
    (hkdNe : kd ≠ 0#32) (hgwNe : fcmpLeaf .eq .d gw 0#64 = false) :
    ¬(∀ g' : Fin P.effNg, P.gKind g' = .bwen ∨ P.gWeight g' = 0) := by
  intro hbwen
  have hPpos : P.ng > 0 := by
    by_cases h0 : P.ng = 0
    · exact absurd (hkd.1 h0) hkdNe
    · omega
  have hdec := hkd.2 hPpos
  have hkdNat : kd.toNat ≠ 0 := fun h => hkdNe (BitVec.eq_of_toNat_eq h)
  rcases hbwen gF with hk | hw
  · rw [hk] at hdec; unfold decodeBlockKind at hdec
    match h : kd.toNat with
    | 0 => exact hkdNat h
    | 1 | 2 | _ + 3 => rw [h] at hdec; cases hdec
  · have heq := (fcmpLeaf_eq_zero_iff hgw.1).mpr (hgw.2.trans hw); rw [heq] at hgwNe; cases hgwNe

/-! ## 2. Spatial Invariants, `ScreenInv`, & Reusable Call/Framing Helpers -/

private abbrev ScreenMem (probPtr : BitVec 64) (ps : BwenProbStruct) (pb : ProbBufs)
    (thetaPtr : BitVec 64) (thetaWs : List (BitVec 64)) (colNormPtr : BitVec 64)
    (colNormWs : List (BitVec 64)) (screenPtr : BitVec 64) (scrBs : List (BitVec 8))
    (outPtr : BitVec 64) (out : BwenCertOutStruct) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  ProbMem probPtr ps pb ⋆ array64 thetaPtr thetaWs ⋆ array64 colNormPtr colNormWs ⋆
    array (t := i8) screenPtr scrBs ⋆ BwenCertOutMem outPtr out ⋆ R

private def OutPreserved (out0 out : BwenCertOutStruct) : Prop :=
  out.D_lo = out0.D_lo ∧ out.P_hi = out0.P_hi ∧ out.gap_hi = out0.gap_hi ∧
  out.rad_hi = out0.rad_hi ∧ out.certified = out0.certified ∧ out.errCode = out0.errCode

private def ScreenCertCtx (P : UnifiedProb) (thetaWs colNormWs : List (BitVec 64))
    (radHi : BitVec 64) : Prop :=
  (∀ g : Fin P.effNg, P.gKind g = .bwen ∨ P.gWeight g = 0) ∧
  (∀ i : Fin P.n, f64IsFinite (thetaWs.getD i.val 0#64) = true) ∧
  f64IsFinite radHi = true ∧ 0 ≤ f64ValRat radHi ∧
  (∀ j : Fin P.p, f64IsFinite (colNormWs.getD j.val 0#64) = true →
    0 ≤ f64ValRat (colNormWs.getD j.val 0#64) ∧
    finSum (fun i : Fin P.n => ratSq (P.X i j)) ≤ ratSq (f64ValRat (colNormWs.getD j.val 0#64)))

private def ScreenInv (P : UnifiedProb) (thetaWs colNormWs : List (BitVec 64))
    (radHi : BitVec 64) (scrBs0 scrBs : List (BitVec 8)) : Prop :=
  scrBs.length = P.p ∧ (ScreenCertCtx P thetaWs colNormWs radHi →
    ScreenFlagCertRel P (fun i => f64ValRat (thetaWs.getD i.val 0#64))
      (f64ValRat radHi) scrBs0 scrBs)

private def ScreenState (probPtr : BitVec 64) (ps : BwenProbStruct) (pb : ProbBufs)
    (P : UnifiedProb) (thetaPtr : BitVec 64) (thetaWs : List (BitVec 64))
    (colNormPtr : BitVec 64) (colNormWs : List (BitVec 64)) (screenPtr : BitVec 64)
    (scrBs0 : List (BitVec 8)) (outPtr : BitVec 64) (out0 : BwenCertOutStruct)
    (R : Mem 64 → Prop) (ml : Mem 64) : Prop :=
  ∃ (scrBs : List (BitVec 8)) (out : BwenCertOutStruct),
    ScreenInv P thetaWs colNormWs out0.rad_hi scrBs0 scrBs ∧ OutPreserved out0 out ∧
    ScreenMem probPtr ps pb thetaPtr thetaWs colNormPtr colNormWs screenPtr scrBs outPtr out R ml

private def MemSafeState (probPtr : BitVec 64) (ps : BwenProbStruct) (pb : ProbBufs)
    (P : UnifiedProb) (thetaPtr : BitVec 64) (thetaWs : List (BitVec 64))
    (colNormPtr : BitVec 64) (colNormWs : List (BitVec 64)) (screenPtr outPtr : BitVec 64)
    (out0 : BwenCertOutStruct) (R : Mem 64 → Prop) (ml : Mem 64) : Prop :=
  ∃ (scrBs : List (BitVec 8)) (out : BwenCertOutStruct),
    scrBs.length = P.p ∧ OutPreserved out0 out ∧
    ScreenMem probPtr ps pb thetaPtr thetaWs colNormPtr colNormWs screenPtr scrBs outPtr out R ml

private theorem screenInv_refl (P : UnifiedProb) (thetaWs colNormWs : List (BitVec 64))
    (radHi : BitVec 64) (scrBs : List (BitVec 8)) (hL : scrBs.length = P.p) :
    ScreenInv P thetaWs colNormWs radHi scrBs scrBs := ⟨hL, fun _ _ => Or.inl rfl⟩

private theorem screenInv_set {P : UnifiedProb} {thetaWs colNormWs : List (BitVec 64)}
    {radHi : BitVec 64} {scrBs0 scrBs : List (BitVec 8)}
    (hInv : ScreenInv P thetaWs colNormWs radHi scrBs0 scrBs) (j : Fin P.p) (code : BitVec 8)
    (hcode : ScreenCertCtx P thetaWs colNormWs radHi →
      ScreenFlagCertAt P (fun i => f64ValRat (thetaWs.getD i.val 0#64)) (f64ValRat radHi) code j) :
    ScreenInv P thetaWs colNormWs radHi scrBs0 (scrBs.set j.val code) := by
  refine ⟨by rw [List.length_set]; exact hInv.1, fun hctx k => ?_⟩
  by_cases hkj : k.val = j.val
  · have hkeq : k = j := Fin.ext hkj; subst hkeq
    rw [getD_set_self scrBs k.val code 0#8 (by rw [hInv.1]; exact k.isLt)]
    exact Or.inr (hcode hctx)
  · rw [getD_set_ne scrBs j.val k.val code 0#8 hkj]; exact hInv.2 hctx k

private theorem screenState_of_memSafe_not_tier1 {probPtr : BitVec 64} {ps : BwenProbStruct}
    {pb : ProbBufs} {P : UnifiedProb} {thetaPtr : BitVec 64} {thetaWs : List (BitVec 64)}
    {colNormPtr : BitVec 64} {colNormWs : List (BitVec 64)}
    {screenPtr : BitVec 64} {scrBs0 : List (BitVec 8)}
    {outPtr : BitVec 64} {out0 : BwenCertOutStruct} {R : Mem 64 → Prop} {ml : Mem 64}
    (hNot : ¬(∀ g : Fin P.effNg, P.gKind g = .bwen ∨ P.gWeight g = 0))
    (hms : MemSafeState probPtr ps pb P thetaPtr thetaWs colNormPtr colNormWs
      screenPtr outPtr out0 R ml) :
    ScreenState probPtr ps pb P thetaPtr thetaWs colNormPtr colNormWs
      screenPtr scrBs0 outPtr out0 R ml := by
  obtain ⟨scrBs, out, hL, hOut, hm⟩ := hms
  exact ⟨scrBs, out, ⟨hL, fun hctx => absurd hctx.1 hNot⟩, hOut, hm⟩

private theorem memSafeState_of_screenState {probPtr : BitVec 64} {ps : BwenProbStruct}
    {pb : ProbBufs} {P : UnifiedProb} {thetaPtr : BitVec 64} {thetaWs : List (BitVec 64)}
    {colNormPtr : BitVec 64} {colNormWs : List (BitVec 64)}
    {screenPtr : BitVec 64} {scrBs0 : List (BitVec 8)}
    {outPtr : BitVec 64} {out0 : BwenCertOutStruct} {R : Mem 64 → Prop} {ml : Mem 64}
    (hs : ScreenState probPtr ps pb P thetaPtr thetaWs colNormPtr colNormWs
      screenPtr scrBs0 outPtr out0 R ml) :
    MemSafeState probPtr ps pb P thetaPtr thetaWs colNormPtr colNormWs
      screenPtr outPtr out0 R ml := by
  obtain ⟨scrBs, out, hInv, hOut, hm⟩ := hs
  exact ⟨scrBs, out, hInv.1, hOut, hm⟩

private theorem bwenCertOutMem_tmp_split (outPtr : BitVec 64) (out : BwenCertOutStruct) :
    BwenCertOutMem outPtr out =
      (cell64 (outPtr + 32#64) out.tmp_lo ⋆ cell64 (outPtr + 40#64) out.tmp_hi ⋆
        (array64 outPtr [out.D_lo, out.P_hi, out.gap_hi, out.rad_hi] ⋆
         array64 (outPtr + 48#64) [out.certified, out.screenedCount, out.errCode])) := by
  unfold BwenCertOutMem BwenCertOutStruct.toWords
  rw [array64_split_at outPtr _ 4 (by simp)]
  simp only [List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero]
  rw [show (BitVec.ofNat 64 (8 * 4)) = 32#64 from rfl]
  rw [array64_split_at (outPtr + 32#64) _ 2 (by simp)]
  simp only [List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero]
  rw [BitVec.add_assoc, show (32#64 : BitVec 64) + BitVec.ofNat 64 (8 * 2) = 48#64 from rfl]
  rw [array64_split_at (outPtr + 32#64) _ 1 (by simp)]
  simp only [List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero]
  rw [BitVec.add_assoc, show (32#64 : BitVec 64) + BitVec.ofNat 64 (8 * 1) = 40#64 from rfl]
  simp only [array64, sep_emp]
  fperm

private theorem probMem_has_col {probPtr : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs}
    {P : UnifiedProb} {R : Mem 64 → Prop} {m : Mem 64}
    (hVal : ValidatedProb ps pb P) (j : BitVec 64) (hj : j.toNat < P.p)
    (hm : (ProbMem probPtr ps pb ⋆ R) m) :
    ∃ Ra, (array64 (ps.pX + j * ps.n * 8#64)
      ((pb.xWs.drop (j.toNat * P.n)).take P.n) ⋆ Ra) m := by
  have hnM := P.hn.2; have hpM := P.hp.2; unfold bwenMaxDim at hnM hpM
  have hPn := hVal.1; have hxL := hVal.2.2.2.2.2.2.2.2.2.2.2.1
  have hjn_lt : j.toNat * P.n + P.n ≤ pb.xWs.length := by
    rw [hxL]
    have h1 : (j.toNat + 1) * P.n ≤ P.p * P.n := Nat.mul_le_mul_right P.n (by omega)
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm P.p P.n] at h1; exact h1
  have hjn_small : j.toNat * P.n < 2 ^ 58 := by
    have : j.toNat * P.n ≤ 1048576 * 1048576 := Nat.mul_le_mul (by omega) (by omega)
    omega
  have hptr : ps.pX + j * ps.n * 8#64 = ps.pX + BitVec.ofNat 64 (8 * (j.toNat * P.n)) := by
    congr 1; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_mul, BitVec.toNat_mul, hPn, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  rw [hptr]
  unfold ProbMem at hm
  have hsplit : array64 ps.pX pb.xWs =
      (array64 ps.pX (pb.xWs.take (j.toNat * P.n)) ⋆
        array64 (ps.pX + BitVec.ofNat 64 (8 * (j.toNat * P.n)))
          ((pb.xWs.drop (j.toNat * P.n)).take P.n) ⋆
        array64 (ps.pX + BitVec.ofNat 64 (8 * (j.toNat * P.n)) + BitVec.ofNat 64 (8 * P.n))
          ((pb.xWs.drop (j.toNat * P.n)).drop P.n)) := by
    rw [array64_split_at ps.pX pb.xWs (j.toNat * P.n) (by omega),
      array64_split_at _ (pb.xWs.drop (j.toNat * P.n)) P.n (by simp; omega)]
    fperm
  rw [hsplit] at hm
  exact ⟨BwenProbMem probPtr ps ⋆
    array64 ps.pX (pb.xWs.take (j.toNat * P.n)) ⋆
    array64 (ps.pX + BitVec.ofNat 64 (8 * (j.toNat * P.n)) + BitVec.ofNat 64 (8 * P.n))
      ((pb.xWs.drop (j.toNat * P.n)).drop P.n) ⋆
    array64 ps.pY pb.yWs ⋆ array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
    array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
    (if ps.nGroups = 0#64 then emp
     else array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆
          array (t := i32) ps.pGroupKind pb.gKindWs ⋆
          array64 ps.pGroupW pb.gWws) ⋆ R,
    sep_cast hm (by fperm)⟩

/-- One-shot `iv_dot_f64(prob->X + j * n, theta, n, &out->tmp_lo, &out->tmp_hi)` caller on
`ScreenMem`: preserves `ScreenMem` (updating only `tmp_lo, tmp_hi`) and delivers the exact
rational bracket around `P.xtVec θ j`! -/
private theorem wp_call_iv_dot_col {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {probPtr : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    {thetaPtr : BitVec 64} {thetaWs : List (BitVec 64)}
    {colNormPtr : BitVec 64} {colNormWs : List (BitVec 64)}
    {screenPtr : BitVec 64} {scrBs : List (BitVec 8)}
    {outPtr : BitVec 64} {out : BwenCertOutStruct} {R : Mem 64 → Prop} {m : Mem 64}
    {j : BitVec 64} {args : Tup (Arg Val) [i64, i64, i64, i64, i64]}
    {K : Tup Val [.bool] → Expr Val Cont rs}
    (hDot : Γ.Has "iv_dot_f64" ivDotF64Spec)
    (hVal : ValidatedProb ps pb P) (hthetaL : thetaWs.length = P.n)
    (hj : j.toNat < P.p)
    (hm : ScreenMem probPtr ps pb thetaPtr thetaWs colNormPtr colNormWs
      screenPtr scrBs outPtr out R m)
    (hvs : vals args = (ps.pX + j * ps.n * 8#64, thetaPtr, ps.n,
      outPtr + 32#64, outPtr + 40#64, ()))
    (hcont : ∀ (ok : Bool) (lo' hi' : BitVec 64) (m' : Mem 64),
      ScreenMem probPtr ps pb thetaPtr thetaWs colNormPtr colNormWs
        screenPtr scrBs outPtr { out with tmp_lo := lo', tmp_hi := hi' } R m' →
      (ok = true →
        f64IsFinite lo' = true ∧ f64IsFinite hi' = true ∧
        let θ : RVec P.n := fun i => f64ValRat (thetaWs.getD i.val 0#64)
        f64ValRat lo' ≤ P.xtVec θ ⟨j.toNat, hj⟩ ∧ P.xtVec θ ⟨j.toNat, hj⟩ ≤ f64ValRat hi') →
      wp Γ Q X (K (ok, ())) m') :
    wp Γ Q X (Expr.call "iv_dot_f64" args K) m := by
  let colWs := (pb.xWs.drop (j.toNat * P.n)).take P.n
  let Rrest : Mem 64 → Prop :=
    ProbMem probPtr ps pb ⋆ array64 thetaPtr thetaWs ⋆ array64 colNormPtr colNormWs ⋆
      array (t := i8) screenPtr scrBs ⋆
      (array64 outPtr [out.D_lo, out.P_hi, out.gap_hi, out.rad_hi] ⋆
       array64 (outPtr + 48#64) [out.certified, out.screenedCount, out.errCode]) ⋆ R
  have hmSplit : (cell64 (outPtr + 32#64) out.tmp_lo ⋆
      cell64 (outPtr + 40#64) out.tmp_hi ⋆ Rrest) m := by
    unfold ScreenMem at hm; rw [bwenCertOutMem_tmp_split] at hm
    exact sep_cast hm (by dsimp only [Rrest]; fperm)
  have hPn := hVal.1; have hxL := hVal.2.2.2.2.2.2.2.2.2.2.2.1
  have hnM := P.hn.2; unfold bwenMaxDim at hnM
  have hcolLen : colWs.length = ps.n.toNat := by
    dsimp only [colWs]; rw [List.length_take, List.length_drop, hxL, hPn]
    have h1 : (j.toNat + 1) * P.n ≤ P.p * P.n := Nat.mul_le_mul_right P.n (by omega)
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm P.p P.n] at h1; omega
  refine head_wp_call hvs
    (hDot _ m _ X ⟨colWs, thetaWs, out.tmp_lo, out.tmp_hi, Rrest, hmSplit, ?_,
      hcolLen, by omega, by omega, fun ok lo' hi' m' hm' hok => ?_⟩)
  · intro mR hmR
    exact ⟨probMem_has_col (R := array64 thetaPtr thetaWs ⋆ array64 colNormPtr colNormWs ⋆
        array (t := i8) screenPtr scrBs ⋆
        (array64 outPtr [out.D_lo, out.P_hi, out.gap_hi, out.rad_hi] ⋆
         array64 (outPtr + 48#64) [out.certified, out.screenedCount, out.errCode]) ⋆ R)
        hVal j hj (sep_cast hmR (by dsimp only [Rrest]; fperm)),
      ⟨ProbMem probPtr ps pb ⋆ array64 colNormPtr colNormWs ⋆
        array (t := i8) screenPtr scrBs ⋆
        (array64 outPtr [out.D_lo, out.P_hi, out.gap_hi, out.rad_hi] ⋆
         array64 (outPtr + 48#64) [out.certified, out.screenedCount, out.errCode]) ⋆ R,
       sep_cast hmR (by dsimp only [Rrest]; fperm)⟩⟩
  · have hmBack : ScreenMem probPtr ps pb thetaPtr thetaWs colNormPtr colNormWs
        screenPtr scrBs outPtr { out with tmp_lo := lo', tmp_hi := hi' } R m' := by
      unfold ScreenMem; rw [bwenCertOutMem_tmp_split]
      exact sep_cast hm' (by dsimp only [Rrest]; fperm)
    refine hcont ok lo' hi' m' hmBack fun hokT => ?_
    obtain ⟨hloF, hhiF, _, hloLe, hhiGe⟩ := hok hokT
    refine ⟨hloF, hhiF, ?_⟩
    have hdotEq : dot (fun i : Fin ps.n.toNat => f64ValRat (colWs.getD i.val 0#64))
        (fun i : Fin ps.n.toNat => f64ValRat (thetaWs.getD i.val 0#64)) =
        P.xtVec (fun i : Fin P.n => f64ValRat (thetaWs.getD i.val 0#64)) ⟨j.toNat, hj⟩ := by
      have hX := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      unfold UnifiedProb.xtVec UnifiedProb.col dot
      have hfin : ∀ (m1 m2 : Nat) (heq : m1 = m2) (f1 : Fin m1 → Rat) (f2 : Fin m2 → Rat),
          (∀ (k : Nat) (hk1 : k < m1) (hk2 : k < m2), f1 ⟨k, hk1⟩ = f2 ⟨k, hk2⟩) →
          finSum f1 = finSum f2 := by
        intro m1 m2 heq; subst heq; intro f1 f2 hf
        exact finSum_congr fun k => hf k.val k.isLt k.isLt
      refine hfin ps.n.toNat P.n hPn _ _ fun k hk1 hk2 => ?_
      have hget : colWs.getD k 0#64 = pb.xWs.getD (j.toNat * P.n + k) 0#64 := by
        dsimp only [colWs]
        have hlt : j.toNat * P.n + k < pb.xWs.length := by
          rw [hxL]
          have h1 : (j.toNat + 1) * P.n ≤ P.p * P.n := Nat.mul_le_mul_right P.n (by omega)
          rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm P.p P.n] at h1; omega
        rw [getD_eq_getElem _ k 0#64 (by rw [hcolLen]; exact hk1),
          List.getElem_take, List.getElem_drop, getElem_eq_getD pb.xWs 0#64 hlt rfl]
      dsimp only
      rw [hget, (hX ⟨k, hk2⟩ ⟨j.toNat, hj⟩).2]
    rw [hdotEq] at hloLe hhiGe
    exact ⟨hloLe, hhiGe⟩

private theorem wp_call_group_is_pure {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {probPtr : BitVec 64} {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    {thetaPtr : BitVec 64} {thetaWs : List (BitVec 64)}
    {colNormPtr : BitVec 64} {colNormWs : List (BitVec 64)}
    {screenPtr : BitVec 64} {scrBs : List (BitVec 8)}
    {outPtr : BitVec 64} {out : BwenCertOutStruct} {R : Mem 64 → Prop} {m : Mem 64}
    {g0 g1 : BitVec 64} {args : Tup (Arg Val) [i64, i64, i64]}
    {K : Tup Val [.bool] → Expr Val Cont rs}
    (hPure : Γ.Has "bwen_group_is_pure" bwenGroupIsPureSpec)
    (hVal : ValidatedProb ps pb P)
    (hg01 : g0.toNat ≤ g1.toNat) (hg1p : g1.toNat ≤ P.p)
    (hm : ScreenMem probPtr ps pb thetaPtr thetaWs colNormPtr colNormWs
      screenPtr scrBs outPtr out R m)
    (hvs : vals args = (probPtr, g0, g1, ()))
    (hcont : ∀ ok : Bool, wp Γ Q X (K (ok, ())) m) :
    wp Γ Q X (Expr.call "bwen_group_is_pure" args K) m := by
  refine head_wp_call hvs
    (hPure _ m _ X ⟨ps, pb, P,
      array64 thetaPtr thetaWs ⋆ array64 colNormPtr colNormWs ⋆
        array (t := i8) screenPtr scrBs ⋆ BwenCertOutMem outPtr out ⋆ R,
      sep_cast hm (by unfold ScreenMem; fperm),
      hVal, hg01, hg1p, fun ok _ => hcont ok⟩)

/-! ## 3. Structural Sub-ASTs (`c0_subexpr!`) for the Three Block Branches -/

private c0_subexpr! dispatchSub from bwen_cert_screen_body at
  [to_group, entry, to_jnz, jnzT, to_jnz, jnzT, to_group, body 0, body 0,
   to_jnz, jnzT, to_group, body 0, to_group, body 0, to_group, body 0, to_group, body 0,
   to_group, entry]

private c0_subexpr! bwenBranchSub from bwen_cert_screen_body at
  [to_group, entry, to_jnz, jnzT, to_jnz, jnzT, to_group, body 0, body 0,
   to_jnz, jnzT, to_group, body 0, to_group, body 0, to_group, body 0, to_group, body 0,
   to_group, entry, body 0]

private c0_subexpr! groupSglBranchSub from bwen_cert_screen_body at
  [to_group, entry, to_jnz, jnzT, to_jnz, jnzT, to_group, body 0, body 0,
   to_jnz, jnzT, to_group, body 0, to_group, body 0, to_group, body 0, to_group, body 0,
   to_group, entry, entry, to_jnz, jnzF, to_jnz, jnzF, to_group, entry, to_jnz, jnzT]

private c0_subexpr! elitistBranchSub from bwen_cert_screen_body at
  [to_group, entry, to_jnz, jnzT, to_jnz, jnzT, to_group, body 0, body 0,
   to_jnz, jnzT, to_group, body 0, to_group, body 0, to_group, body 0, to_group, body 0,
   to_group, entry, entry, to_jnz, jnzF, to_jnz, jnzF, to_group, entry, to_jnz, jnzF,
   to_group, entry, to_jnz, jnzT]

private c0_subexpr! bwenBranchRule3Sub from bwenBranchSub at
  [to_group, body 0, to_jnz, jnzT, to_group, entry, to_jnz, jnzT,
   to_group, entry, to_jnz, jnzF, to_group, entry,
   to_call "iv_dot_f64", callSkip, to_jnz, jnzT,
   to_call "f64_add_hi", callSkip, to_group, entry,
   to_jnz, jnzT, to_jnz, jnzT, to_group, body 0]

private c0_subexpr! bwenBranchRules12Sub from bwenBranchSub at
  [to_group, body 0, to_jnz, jnzT, to_group, entry, to_jnz, jnzT,
   to_group, entry, to_jnz, jnzF, to_group, entry,
   to_call "iv_dot_f64", callSkip, to_jnz, jnzT,
   to_call "f64_add_hi", callSkip, to_group, entry,
   to_jnz, jnzT, to_jnz, jnzT, to_group, entry]

/-! ## 4. Branch 3 (`ELITIST`): Memory-Safety & Termination (`elitist_branch_wp`) -/

private theorem elitist_branch_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {probPtr thetaPtr colNormPtr screenPtr outPtr g0 g1 : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    {thetaWs colNormWs : List (BitVec 64)} {out0 : BwenCertOutStruct} {R : Mem 64 → Prop}
    {J : Cont []} {ml : Mem 64}
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec)
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hDot : Γ.Has "iv_dot_f64" ivDotF64Spec)
    (hPure : Γ.Has "bwen_group_is_pure" bwenGroupIsPureSpec)
    (hVal : ValidatedProb ps pb P)
    (hthetaL : thetaWs.length = P.n) (hcnL : colNormWs.length = P.p)
    (hg01 : g0.toNat ≤ g1.toNat) (hg1p : g1.toNat ≤ P.p)
    (hSt : MemSafeState probPtr ps pb P thetaPtr thetaWs colNormPtr colNormWs
      screenPtr outPtr out0 R ml)
    (hJ : ∀ m', MemSafeState probPtr ps pb P thetaPtr thetaWs colNormPtr colNormWs
      screenPtr outPtr out0 R m' → J () m') :
    wp Γ Q X
      (elitistBranchSub probPtr thetaPtr colNormPtr screenPtr outPtr
        ps.n out0.rad_hi g0 g1 (J, ())) ml := by
  unfold elitistBranchSub
  have hpM := P.hp.2; unfold bwenMaxDim at hpM
  have hlpL := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hlnL := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hloL := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hhiL := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  -- Outer join after `if (bwen_group_is_pure(...)) { Loop 3a }`
  fjoin (fun (_mg, _) m1 => MemSafeState probPtr ps pb P thetaPtr thetaWs colNormPtr colNormWs
    screenPtr outPtr out0 R m1)
  · -- Loop 3b: `while (j < g1)`
    rename_i mg m1 hSt1
    floop_inv
      (inv := fun (j, _) m2 => g0.toNat ≤ j.toNat ∧ j.toNat ≤ g1.toNat ∧
        MemSafeState probPtr ps pb P thetaPtr thetaWs colNormPtr colNormWs
          screenPtr outPtr out0 R m2)
      (μ := fun (j, _) => g1.toNat - j.toNat)
    · fjump
      exact ⟨Nat.le_refl _, hg01, hSt1⟩
    · rename_i Jb m2 ihb hj0 hj1 hSt2
      obtain ⟨scr2, out2, hscrL2, hOut2, hm2⟩ := hSt2
      dsimp only [ScreenMem, ProbMem, BwenProbMem, BwenProbStruct.toWords,
        BwenCertOutMem, BwenCertOutStruct.toWords] at hm2
      sym =>
        fsteps_nogrp
        · -- `j < g1`
          ftactic =>
            have hjLt : j.toNat < P.p := by omega
            have hjS : j.toNat < scr2.length := by omega
            have hjLo : j.toNat < pb.loWs.length := by omega
            have hjHi : j.toNat < pb.hiWs.length := by omega
            have hj1' := bv64_add1_toNat j (by omega)
            fjoin0 (MemSafeState probPtr ps pb P thetaPtr thetaWs colNormPtr colNormWs
              screenPtr outPtr out0 R)
            · rename_i m3 hSt3
              sym =>
                fsteps_nogrp
                · ftactic => rw [hj1']; omega
                · ftactic => exact ⟨by rw [hj1']; omega, by rw [hj1']; omega, hSt3⟩
            · sym =>
                fsteps_nogrp
                · ftactic =>
                    fjoin0 (MemSafeState probPtr ps pb P thetaPtr thetaWs colNormPtr colNormWs
                      screenPtr outPtr out0 R)
                    · rename_i m3 hSt3
                      fjump
                      exact hSt3
                    · sym =>
                        fsteps_nogrp
                        ftactic =>
                          refine wp_call_iv_dot_col hDot hVal hthetaL hjLt hm2 rfl
                            fun ok lo' hi' m3 hm3 _ => ?_
                          let out3 := { out2 with tmp_lo := lo', tmp_hi := hi' }
                          have hOut3 : OutPreserved out0 out3 := hOut2
                          have hSt3 : MemSafeState probPtr ps pb P thetaPtr thetaWs
                              colNormPtr colNormWs screenPtr outPtr out0 R m3 :=
                            ⟨scr2, out3, hscrL2, hOut3, hm3⟩
                          dsimp only [ScreenMem, ProbMem, BwenProbMem, BwenProbStruct.toWords,
                            BwenCertOutMem, BwenCertOutStruct.toWords] at hm3
                          have hjCn : j.toNat < colNormWs.length := by omega
                          have hjLp : j.toNat < pb.lpWs.length := by omega
                          have hjLn : j.toNat < pb.lnWs.length := by omega
                          sym =>
                            fsteps_nogrp
                            · fcall hMulHi
                              fsteps_nogrp
                              fcall hSubLo
                              fsteps_nogrp
                              fcall hAddHi
                              fsteps_nogrp
                              ftactic =>
                                fjoin0 (MemSafeState probPtr ps pb P thetaPtr thetaWs
                                  colNormPtr colNormWs screenPtr outPtr out0 R)
                                · rename_i m4 hSt4
                                  fjump; exact hSt4
                                · sym =>
                                    fsteps_nogrp
                                    · fcall hSubHi
                                      fsteps_nogrp
                                      fcall hSubHi
                                      fsteps_nogrp
                                      ftactic =>
                                        fjoin0 (MemSafeState probPtr ps pb P thetaPtr thetaWs
                                          colNormPtr colNormWs screenPtr outPtr out0 R)
                                        · rename_i m4 hSt4
                                          fjump; exact hSt4
                                        · sym =>
                                            fsteps_nogrp
                                            · ftactic =>
                                                refine ⟨scr2.set j.toNat 1#8, out3,
                                                  by rw [List.length_set]; exact hscrL2, hOut3, ?_⟩
                                                dsimp only [ScreenMem, ProbMem, BwenProbMem,
                                                  BwenProbStruct.toWords, BwenCertOutMem,
                                                  BwenCertOutStruct.toWords]
                                                framecalc
                                            · ftactic => exact hSt3
                                            · ftactic => exact hSt3
                                            · ftactic => exact hSt3
                                            · ftactic => exact hSt3
                                    · ftactic => exact hSt3
                                    · ftactic => exact hSt3
                            · ftactic => exact hSt3
                · ftactic => exact ⟨scr2, out2, hscrL2, hOut2, hm2⟩
                · ftactic => exact ⟨scr2, out2, hscrL2, hOut2, hm2⟩
                · ftactic => exact ⟨scr2, out2, hscrL2, hOut2, hm2⟩
        · -- `j = g1`: jump to outer `J`
          ftactic => exact ⟨scr2, out2, hscrL2, hOut2, hm2⟩
  · -- Entry: `if (bwen_group_is_pure(prob, g0, g1)) { Loop 3a }`
    obtain ⟨scr0, outS, hscrL0, hOutS, hm0⟩ := hSt
    refine wp_call_group_is_pure hPure hVal hg01 hg1p hm0 rfl fun okP => ?_
    sym =>
      fsteps_nogrp
      · -- Pure Elitist: Loop 3a (`while (k < g1)`)
        ftactic =>
          floop_inv
            (inv := fun (_mg, k, _) m2 => g0.toNat ≤ k.toNat ∧ k.toNat ≤ g1.toNat ∧
              MemSafeState probPtr ps pb P thetaPtr thetaWs colNormPtr colNormWs
                screenPtr outPtr out0 R m2)
            (μ := fun (_, k, _) => g1.toNat - k.toNat)
          · fjump
            exact ⟨Nat.le_refl _, hg01, scr0, outS, hscrL0, hOutS, hm0⟩
          · rename_i Ja m2 iha hk0 hk1 hSt2
            obtain ⟨scr2, out2, hscrL2, hOut2, hm2⟩ := hSt2
            dsimp only [ScreenMem, ProbMem, BwenProbMem, BwenProbStruct.toWords,
              BwenCertOutMem, BwenCertOutStruct.toWords] at hm2
            sym =>
              fsteps_nogrp
              · -- `k < g1`
                ftactic =>
                  have hkLt : k.toNat < P.p := by omega
                  have hk1' := bv64_add1_toNat k (by omega)
                  fjoin (fun (_mg', _) m3 =>
                    MemSafeState probPtr ps pb P thetaPtr thetaWs colNormPtr colNormWs
                      screenPtr outPtr out0 R m3)
                  · rename_i mg' m3 hSt3
                    sym =>
                      fsteps_nogrp
                      · ftactic => rw [hk1']; omega
                      · ftactic => exact ⟨by rw [hk1']; omega, by rw [hk1']; omega, hSt3⟩
                  · sym =>
                      fsteps_nogrp
                      ftactic =>
                        refine wp_call_iv_dot_col hDot hVal hthetaL hkLt hm2 rfl
                          fun ok lo' hi' m3 hm3 _ => ?_
                        let out3 := { out2 with tmp_lo := lo', tmp_hi := hi' }
                        have hOut3 : OutPreserved out0 out3 := hOut2
                        have hSt3 : MemSafeState probPtr ps pb P thetaPtr thetaWs
                            colNormPtr colNormWs screenPtr outPtr out0 R m3 :=
                          ⟨scr2, out3, hscrL2, hOut3, hm3⟩
                        dsimp only [ScreenMem, ProbMem, BwenProbMem, BwenProbStruct.toWords,
                          BwenCertOutMem, BwenCertOutStruct.toWords] at hm3
                        have hkCn : k.toNat < colNormWs.length := by omega
                        have hkLp : k.toNat < pb.lpWs.length := by omega
                        have hkLn : k.toNat < pb.lnWs.length := by omega
                        sym =>
                          fsteps_nogrp
                          · fcall hMulHi
                            fsteps_nogrp
                            fcall hSubLo
                            fsteps_nogrp
                            fcall hAddHi
                            fsteps_nogrp
                            ftactic =>
                              fjoin (fun (_mg', _) m4 =>
                                MemSafeState probPtr ps pb P thetaPtr thetaWs colNormPtr colNormWs
                                  screenPtr outPtr out0 R m4)
                              · rename_i mg' m4 hSt4
                                fjump; exact hSt4
                              · sym =>
                                  fsteps_nogrp
                                  · fcall hSubLo
                                    fsteps_nogrp
                                    fcall hSubLo
                                    fsteps_nogrp
                                    ftactic =>
                                      -- `iv_max(lb_p, lb_n)`
                                      fjoin_same
                                      · -- `iv_max(0.0, ...)`
                                        fjoin_same
                                        · -- `if (iv_is_finite(lb_k) && lb_k > mg_lo)`
                                          fjoin_same
                                          · sym => fsteps_nogrp; ftactic => exact hSt3
                                          · sym => fsteps
                                        · sym => fsteps
                                      · sym => fsteps
                                  · ftactic => exact hSt3
                                  · ftactic => exact hSt3
                          · ftactic => exact hSt3
              · -- `k = g1`: jump to outer join
                ftactic => exact ⟨scr2, out2, hscrL2, hOut2, hm2⟩
      · -- Not pure Elitist: jump to outer join with `mg_lo = 0`
        ftactic => exact ⟨scr0, outS, hscrL0, hOutS, hm0⟩

/-! ## 5. Branch 2 (`GROUP_SGL`): Memory-Safety & Termination (`group_sgl_branch_wp`) -/

private theorem group_sgl_branch_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {probPtr thetaPtr colNormPtr screenPtr outPtr g0 g1 gw : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    {thetaWs colNormWs : List (BitVec 64)} {out0 : BwenCertOutStruct} {R : Mem 64 → Prop}
    {J : Cont []} {ml : Mem 64}
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec)
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hSqrtHi : Γ.Has "f64_sqrt_hi" f64SqrtHiSpec)
    (hDot : Γ.Has "iv_dot_f64" ivDotF64Spec)
    (hVal : ValidatedProb ps pb P)
    (hthetaL : thetaWs.length = P.n) (hcnL : colNormWs.length = P.p)
    (hg01 : g0.toNat ≤ g1.toNat) (hg1p : g1.toNat ≤ P.p)
    (hSt : MemSafeState probPtr ps pb P thetaPtr thetaWs colNormPtr colNormWs
      screenPtr outPtr out0 R ml)
    (hJ : ∀ m', MemSafeState probPtr ps pb P thetaPtr thetaWs colNormPtr colNormWs
      screenPtr outPtr out0 R m' → J () m') :
    wp Γ Q X
      (groupSglBranchSub probPtr thetaPtr colNormPtr screenPtr outPtr
        ps.n out0.rad_hi g0 g1 gw (J, ())) ml := by
  unfold groupSglBranchSub
  have hpM := P.hp.2; unfold bwenMaxDim at hpM
  have hlpL := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hlnL := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hrhoL := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hloL := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hhiL := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  -- Loop 2a: `while (j < g1)`
  floop_inv
    (inv := fun (_az, _gsq, j, _) m2 => g0.toNat ≤ j.toNat ∧ j.toNat ≤ g1.toNat ∧
      MemSafeState probPtr ps pb P thetaPtr thetaWs colNormPtr colNormWs
        screenPtr outPtr out0 R m2)
    (μ := fun (_, _, j, _) => g1.toNat - j.toNat)
  · fjump
    exact ⟨Nat.le_refl _, hg01, hSt⟩
  · rename_i J2a m2 ih2a hj0 hj1 hSt2
    obtain ⟨scr2, out2, hscrL2, hOut2, hm2⟩ := hSt2
    dsimp only [ScreenMem, ProbMem, BwenProbMem, BwenProbStruct.toWords,
      BwenCertOutMem, BwenCertOutStruct.toWords] at hm2
    sym =>
      fsteps_nogrp
      · -- `j < g1`
        ftactic =>
          have hjLt : j.toNat < P.p := by omega
          have hjS : j.toNat < scr2.length := by omega
          have hjRho : j.toNat < pb.rhoWs.length := by omega
          have hjLo : j.toNat < pb.loWs.length := by omega
          have hjHi : j.toNat < pb.hiWs.length := by omega
          have hj1' := bv64_add1_toNat j (by omega)
          -- Join A: `if (rho[j] != 0 || lo[j] > 0 || hi[j] < 0) { all_zero_ok = false; }`
          fjoin_same
          · -- Join B: merge `if (scj == ACTIVE) ... else if (scj != ZERO)`
            sym =>
              fsteps_nogrp
              ftactic =>
                fjoin (fun (_az', _gsq', _) m3 =>
                  MemSafeState probPtr ps pb P thetaPtr thetaWs colNormPtr colNormWs
                    screenPtr outPtr out0 R m3)
                · rename_i az' gsq' m3 hSt3
                  sym =>
                    fsteps_nogrp
                    · ftactic => rw [hj1']; omega
                    · ftactic => exact ⟨by rw [hj1']; omega, by rw [hj1']; omega, hSt3⟩
                · sym =>
                    fsteps_nogrp
                    · ftactic =>
                        -- Pass-through join for `if (!iv_dot_f64(...)) ... else ...`
                        fjoin (fun (_az', _gsq', _) m3 =>
                          MemSafeState probPtr ps pb P thetaPtr thetaWs colNormPtr colNormWs
                            screenPtr outPtr out0 R m3)
                        · rename_i az' gsq' m3 hSt3
                          sym => fsteps_nogrp; ftactic => exact hSt3
                        · sym =>
                            fsteps_nogrp
                            ftactic =>
                              refine wp_call_iv_dot_col hDot hVal hthetaL hjLt hm2 rfl
                                fun ok lo' hi' m3 hm3 _ => ?_
                              let out3 := { out2 with tmp_lo := lo', tmp_hi := hi' }
                              have hOut3 : OutPreserved out0 out3 := hOut2
                              have hSt3 : MemSafeState probPtr ps pb P thetaPtr thetaWs
                                  colNormPtr colNormWs screenPtr outPtr out0 R m3 :=
                                ⟨scr2, out3, hscrL2, hOut3, hm3⟩
                              dsimp only [ScreenMem, ProbMem, BwenProbMem, BwenProbStruct.toWords,
                                BwenCertOutMem, BwenCertOutStruct.toWords] at hm3
                              have hjCn : j.toNat < colNormWs.length := by omega
                              have hjLp : j.toNat < pb.lpWs.length := by omega
                              have hjLn : j.toNat < pb.lnWs.length := by omega
                              sym =>
                                fsteps_nogrp
                                · fcall hMulHi
                                  fsteps_nogrp
                                  fcall hSubLo
                                  fsteps_nogrp
                                  fcall hAddHi
                                  fsteps_nogrp
                                  ftactic =>
                                    -- Join for `if (iv_is_finite(vlo_s) && iv_is_finite(vhi_s))`
                                    fjoin (fun (_az', _gsq', _) m4 =>
                                      MemSafeState probPtr ps pb P thetaPtr thetaWs colNormPtr
                                        colNormWs screenPtr outPtr out0 R m4)
                                    · rename_i az' gsq' m4 hSt4
                                      sym => fsteps_nogrp; ftactic => exact hSt4
                                    · sym =>
                                        fsteps_nogrp
                                        · ftactic =>
                                            -- Join for optional `screen_out[j] = BWEN_SCREEN_ZERO`
                                            fjoin0 (MemSafeState probPtr ps pb P thetaPtr thetaWs
                                              colNormPtr colNormWs screenPtr outPtr out0 R)
                                            · rename_i m4 hSt4
                                              sym =>
                                                fsteps_nogrp
                                                fcall hSubHi
                                                fsteps_nogrp
                                                fcall hSubHi
                                                fsteps_nogrp
                                                ftactic =>
                                                  -- `iv_max(sp, sn)`
                                                  fjoin_same
                                                  · -- `iv_max(0.0, ...)`
                                                    fjoin_same
                                                    · sym =>
                                                        fsteps_nogrp
                                                        fcall hMulHi
                                                        fsteps_nogrp
                                                        fcall hAddHi
                                                        fsteps_nogrp
                                                        ftactic => exact hSt4
                                                    · sym => fsteps
                                                  · sym => fsteps
                                            · sym =>
                                                fsteps_nogrp
                                                · ftactic =>
                                                    refine ⟨scr2.set j.toNat 1#8, out3,
                                                      by rw [List.length_set]; exact hscrL2, hOut3,
                                                      ?_⟩
                                                    dsimp only [ScreenMem, ProbMem, BwenProbMem,
                                                      BwenProbStruct.toWords, BwenCertOutMem,
                                                      BwenCertOutStruct.toWords]
                                                    framecalc
                                                · ftactic => exact hSt3
                                                · ftactic => exact hSt3
                                                · ftactic => exact hSt3
                                                · ftactic => exact hSt3
                                        · ftactic => exact hSt3
                                        · ftactic => exact hSt3
                                · ftactic => exact hSt3
                    · ftactic =>
                        fjoin_same
                        · sym => fsteps_nogrp; ftactic => exact ⟨scr2, out2, hscrL2, hOut2, hm2⟩
                        · sym => fsteps
          · sym => fsteps_nogrp
      · -- Exit Loop 2a (`j = g1`): optional group-zero Loop 2b
        ftactic =>
          fjoin (fun (_j', _) m3 =>
            MemSafeState probPtr ps pb P thetaPtr thetaWs colNormPtr colNormWs
              screenPtr outPtr out0 R m3)
          · rename_i j' m3 hSt3
            fjump; exact hSt3
          · sym =>
              fsteps_nogrp
              · fcall hSqrtHi
                fsteps_nogrp
                · ftactic =>
                    -- Loop 2b: `while (j < g1) { screen_out[j] = BWEN_SCREEN_ZERO; j++; }`
                    floop_inv
                      (inv := fun (j2, _) m3 => g0.toNat ≤ j2.toNat ∧ j2.toNat ≤ g1.toNat ∧
                        MemSafeState probPtr ps pb P thetaPtr thetaWs colNormPtr colNormWs
                          screenPtr outPtr out0 R m3)
                      (μ := fun (j2, _) => g1.toNat - j2.toNat)
                    · fjump
                      exact ⟨Nat.le_refl _, hg01, scr2, out2, hscrL2, hOut2, hm2⟩
                    · rename_i J2b m3 ih2b hj20 hj21 hSt3
                      obtain ⟨scr3, out3, hscrL3, hOut3, hm3⟩ := hSt3
                      dsimp only [ScreenMem, ProbMem, BwenProbMem, BwenProbStruct.toWords,
                        BwenCertOutMem, BwenCertOutStruct.toWords] at hm3
                      sym =>
                        fsteps_nogrp
                        · ftactic =>
                            have hj2Lt : j2.toNat < P.p := by omega
                            have hj2S : j2.toNat < scr3.length := by omega
                            have hj21' := bv64_add1_toNat j2 (by omega)
                            fjoin0 (MemSafeState probPtr ps pb P thetaPtr thetaWs colNormPtr
                              colNormWs screenPtr outPtr out0 R)
                            · rename_i m4 hSt4
                              sym =>
                                fsteps_nogrp
                                · ftactic => rw [hj21']; omega
                                · ftactic =>
                                    exact ⟨by rw [hj21']; omega, by rw [hj21']; omega, hSt4⟩
                            · sym =>
                                fsteps_nogrp
                                · ftactic =>
                                    refine ⟨scr3.set j2.toNat 1#8, out3,
                                      by rw [List.length_set]; exact hscrL3, hOut3, ?_⟩
                                    dsimp only [ScreenMem, ProbMem, BwenProbMem,
                                      BwenProbStruct.toWords, BwenCertOutMem,
                                      BwenCertOutStruct.toWords]
                                    framecalc
                                · ftactic => exact ⟨scr3, out3, hscrL3, hOut3, hm3⟩
                        · ftactic => exact ⟨scr3, out3, hscrL3, hOut3, hm3⟩
                · ftactic => exact ⟨scr2, out2, hscrL2, hOut2, hm2⟩
              · ftactic => exact ⟨scr2, out2, hscrL2, hOut2, hm2⟩
              · ftactic => exact ⟨scr2, out2, hscrL2, hOut2, hm2⟩

/-! ## 6. Branch 1 (`BWEN` / `gw = 0`): Tier-1 Gap-Safe Soundness (`bwen_branch_wp`) -/

private theorem bwen_branch_rule3_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {probPtr thetaPtr colNormPtr screenPtr outPtr j hj lp ln rho vlo : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    {thetaWs colNormWs : List (BitVec 64)} {scrBs0 : List (BitVec 8)}
    {out0 : BwenCertOutStruct} {R : Mem 64 → Prop} {J : Cont []} {m4 : Mem 64}
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hVal : ValidatedProb ps pb P) (hjLt : j.toNat < P.p)
    (hhj : hj = pb.hiWs.getD j.toNat 0#64)
    (hlp : lp = pb.lpWs.getD j.toNat 0#64)
    (hln : ln = pb.lnWs.getD j.toNat 0#64)
    (hrho : rho = pb.rhoWs.getD j.toNat 0#64)
    (hvloF : f64IsFinite vlo = true)
    (hBracket : ScreenCertCtx P thetaWs colNormWs out0.rad_hi →
      ∃ tmpLo tmpHi cn delta vhi' : Rat,
        0 ≤ cn ∧ finSum (fun i : Fin P.n => ratSq (P.X i ⟨j.toNat, hjLt⟩)) ≤ ratSq cn ∧
        tmpLo ≤ P.xtVec (fun i => f64ValRat (thetaWs.getD i.val 0#64)) ⟨j.toNat, hjLt⟩ ∧
        P.xtVec (fun i => f64ValRat (thetaWs.getD i.val 0#64)) ⟨j.toNat, hjLt⟩ ≤ tmpHi ∧
        cn * f64ValRat out0.rad_hi ≤ delta ∧
        f64ValRat vlo ≤ tmpLo - delta ∧ tmpHi + delta ≤ vhi')
    (hSt4 : ScreenState probPtr ps pb P thetaPtr thetaWs colNormPtr colNormWs
      screenPtr scrBs0 outPtr out0 R m4)
    (hJ : ∀ m', ScreenState probPtr ps pb P thetaPtr thetaWs colNormPtr colNormWs
      screenPtr scrBs0 outPtr out0 R m' → J () m') :
    wp Γ Q X (bwenBranchRule3Sub screenPtr j hj vlo lp ln rho (J, ())) m4 := by
  unfold bwenBranchRule3Sub
  subst hhj hlp hln hrho
  let jF : Fin P.p := ⟨j.toNat, hjLt⟩
  have hCj := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 jF
  obtain ⟨scr4, out4, hInv4, hOut4, hm4⟩ := hSt4
  have hscrL4 : scr4.length = P.p := hInv4.1
  have hjS4 : j.toNat < scr4.length := by omega
  have hSt4' : ScreenState probPtr ps pb P thetaPtr thetaWs colNormPtr colNormWs
      screenPtr scrBs0 outPtr out0 R m4 := ⟨scr4, out4, hInv4, hOut4, hm4⟩
  dsimp only [ScreenMem, ProbMem, BwenProbMem, BwenProbStruct.toWords,
    BwenCertOutMem, BwenCertOutStruct.toWords] at hm4
  fjoin0 (ScreenState probPtr ps pb P thetaPtr thetaWs colNormPtr colNormWs
    screenPtr scrBs0 outPtr out0 R)
  · rename_i m5 hSt5
    fjump; exact hSt5
  · sym =>
      fsteps_nogrp
      · -- `screen_out[j] == 0 && fin(hj)`
        ftactic =>
          have hhjF : f64IsFinite (pb.hiWs.getD j.toNat 0#64) = true :=
            (f64IsFinite_iff_expMask _).mpr (by assumption)
          -- `base_h = (hj <= 0.0) ? -ln : lp`
          fjoin_same (fun (bh, _) =>
            f64IsFinite bh = true ∧
            f64ValRat bh =
              if f64ValRat (pb.hiWs.getD j.toNat 0#64) ≤ 0 then -P.lamNeg jF
              else P.lamPos jF)
          · rename_i bh hbh
            sym =>
              fsteps_nogrp
              fcall hMulHi; rename_i rhHi hrhHi
              fsteps_nogrp
              fcall hAddHi; rename_i thrHi hthrHi
              fsteps_nogrp
              ftactic =>
                fjoin0 (ScreenState probPtr ps pb P thetaPtr thetaWs colNormPtr colNormWs
                  screenPtr scrBs0 outPtr out0 R)
                · rename_i m5 hSt5
                  fjump; exact hSt5
                · sym =>
                    fsteps_nogrp
                    · -- Rule 3 fires: store HI (3)
                      ftactic =>
                        have hthrF : f64IsFinite thrHi = true :=
                          (f64IsFinite_iff_expMask thrHi).mpr (by assumption)
                        obtain ⟨_, hrhF, haddGe⟩ := hthrHi hthrF
                        obtain ⟨_, _, hmulGe⟩ := hrhHi hrhF
                        have hgtV : f64ValRat thrHi < f64ValRat vlo :=
                          (fcmpLeaf_eq_rat_gt hvloF hthrF).mp (by assumption)
                        refine ⟨scr4.set j.toNat 3#8, out4, ?_, hOut4, ?_⟩
                        · refine screenInv_set hInv4 jF 3#8 fun hctx => ?_
                          have hhiEq := decodeHiBound_eq_some_of_fin hCj.2.2.2.2.2.2.2 hhjF
                          obtain ⟨tmpLo, tmpHi, cn, delta, vhi', hcn0, hcnSq, hdl, hdh, hdel,
                            hvl, hvh⟩ := hBracket hctx
                          refine ⟨fun h => absurd h (by decide),
                            fun h => absurd h (by decide), fun _ => ?_⟩
                          refine ⟨f64ValRat (pb.hiWs.getD j.toNat 0#64), hhiEq, Or.inr
                            ⟨tmpLo, tmpHi, cn, delta, f64ValRat vlo, vhi', hcn0, hcnSq,
                              hdl, hdh, hdel, hvl, hvh, ?_⟩⟩
                          rw [← hbh, ← hCj.2.2.2.2.2.1]; grind
                        · dsimp only [ScreenMem, ProbMem, BwenProbMem, BwenProbStruct.toWords,
                            BwenCertOutMem, BwenCertOutStruct.toWords]
                          framecalc
                    · ftactic => exact hSt4'
                    · ftactic => exact hSt4'
          · -- Entry of `base_h`
            sym =>
              fsteps_nogrp
              · ftactic =>
                  have hle : f64ValRat (pb.hiWs.getD j.toNat 0#64) ≤ 0 :=
                    (fcmpLeaf_le_zero_iff hhjF).mp (by assumption)
                  rw [f64IsFinite_fneg, f64ValRat_neg, hCj.2.2.2.1]
                  exact ⟨hCj.2.2.1, by simp only [hle, ↓reduceIte]⟩
              · ftactic =>
                  have hnot : ¬(f64ValRat (pb.hiWs.getD j.toNat 0#64) ≤ 0) :=
                    fun h => by
                      have ht := (fcmpLeaf_le_zero_iff hhjF).mpr h
                      have hf : fcmpLeaf .le .d (pb.hiWs.getD j.toNat 0#64) 0#64 = false :=
                        by assumption
                      rw [ht] at hf; cases hf
                  rw [hCj.2.1]
                  exact ⟨hCj.1, by simp only [hnot, ↓reduceIte]⟩
      · ftactic => exact hSt4'
      · ftactic => exact hSt4'

private theorem bwen_branch_rules12_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {probPtr thetaPtr colNormPtr screenPtr outPtr j lj hj lp ln rho vlo vhi : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    {thetaWs colNormWs : List (BitVec 64)} {scrBs0 : List (BitVec 8)}
    {out0 : BwenCertOutStruct} {R : Mem 64 → Prop} {J : Cont []} {m3 : Mem 64}
    (hAddLo : Γ.Has "f64_add_lo" f64AddLoSpec)
    (hMulLo : Γ.Has "f64_mul_lo" f64MulLoSpec)
    (hVal : ValidatedProb ps pb P) (hjLt : j.toNat < P.p)
    (hlj : lj = pb.loWs.getD j.toNat 0#64)
    (hhj : hj = pb.hiWs.getD j.toNat 0#64)
    (hlp : lp = pb.lpWs.getD j.toNat 0#64)
    (hln : ln = pb.lnWs.getD j.toNat 0#64)
    (hrho : rho = pb.rhoWs.getD j.toNat 0#64)
    (hvloF : f64IsFinite vlo = true) (hvhiF : f64IsFinite vhi = true)
    (hBracket : ScreenCertCtx P thetaWs colNormWs out0.rad_hi →
      ∃ tmpLo tmpHi cn delta : Rat,
        0 ≤ cn ∧ finSum (fun i : Fin P.n => ratSq (P.X i ⟨j.toNat, hjLt⟩)) ≤ ratSq cn ∧
        tmpLo ≤ P.xtVec (fun i => f64ValRat (thetaWs.getD i.val 0#64)) ⟨j.toNat, hjLt⟩ ∧
        P.xtVec (fun i => f64ValRat (thetaWs.getD i.val 0#64)) ⟨j.toNat, hjLt⟩ ≤ tmpHi ∧
        cn * f64ValRat out0.rad_hi ≤ delta ∧
        f64ValRat vlo ≤ tmpLo - delta ∧ tmpHi + delta ≤ f64ValRat vhi)
    (hSt3 : ScreenState probPtr ps pb P thetaPtr thetaWs colNormPtr colNormWs
      screenPtr scrBs0 outPtr out0 R m3)
    (hJ : ∀ m', ScreenState probPtr ps pb P thetaPtr thetaWs colNormPtr colNormWs
      screenPtr scrBs0 outPtr out0 R m' → J () m') :
    wp Γ Q X (bwenBranchRules12Sub screenPtr j lj hj vlo vhi lp ln rho (J, ())) m3 := by
  unfold bwenBranchRules12Sub
  subst hlj hhj hlp hln hrho
  let jF : Fin P.p := ⟨j.toNat, hjLt⟩
  have hCj := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 jF
  -- Join R2_else: `else if (iv_is_finite(lj))`
  fjoin0 (ScreenState probPtr ps pb P thetaPtr thetaWs colNormPtr colNormWs
    screenPtr scrBs0 outPtr out0 R)
  · -- Body of R2_else: Rule 2
    rename_i m4 hSt4
    obtain ⟨scr4, out4, hInv4, hOut4, hm4⟩ := hSt4
    have hscrL4 : scr4.length = P.p := hInv4.1
    have hjS4 : j.toNat < scr4.length := by omega
    have hSt4' : ScreenState probPtr ps pb P thetaPtr thetaWs colNormPtr colNormWs
        screenPtr scrBs0 outPtr out0 R m4 := ⟨scr4, out4, hInv4, hOut4, hm4⟩
    dsimp only [ScreenMem, ProbMem, BwenProbMem, BwenProbStruct.toWords,
      BwenCertOutMem, BwenCertOutStruct.toWords] at hm4
    fjoin0 (ScreenState probPtr ps pb P thetaPtr thetaWs colNormPtr colNormWs
      screenPtr scrBs0 outPtr out0 R)
    · rename_i m5 hSt5
      fjump; exact hSt5
    · sym =>
        fsteps_nogrp
        · -- `iv_is_finite(lj)`
          ftactic =>
            have hljF : f64IsFinite (pb.loWs.getD j.toNat 0#64) = true :=
              (f64IsFinite_iff_expMask _).mpr (by assumption)
            -- `base_l = (lj >= 0.0) ? lp : -ln`
            fjoin_same (fun (bl, _) =>
              f64IsFinite bl = true ∧
              f64ValRat bl =
                if 0 ≤ f64ValRat (pb.loWs.getD j.toNat 0#64) then P.lamPos jF
                else -P.lamNeg jF)
            · rename_i bl hbl
              sym =>
                fsteps_nogrp
                fcall hMulLo; rename_i rlLo hrlLo
                fsteps_nogrp
                fcall hAddLo; rename_i thrLo hthrLo
                fsteps_nogrp
                ftactic =>
                  fjoin0 (ScreenState probPtr ps pb P thetaPtr thetaWs colNormPtr colNormWs
                    screenPtr scrBs0 outPtr out0 R)
                  · rename_i m5 hSt5
                    fjump; exact hSt5
                  · sym =>
                      fsteps_nogrp
                      · -- Rule 2 fires: store LO (2)
                        ftactic =>
                          have hthrF : f64IsFinite thrLo = true :=
                            (f64IsFinite_iff_expMask thrLo).mpr (by assumption)
                          obtain ⟨_, hrlF, haddLe⟩ := hthrLo hthrF
                          obtain ⟨_, _, hmulLe⟩ := hrlLo hrlF
                          have hltV : f64ValRat vhi < f64ValRat thrLo :=
                            (fcmpLeaf_eq_rat_lt hvhiF hthrF).mp (by assumption)
                          refine ⟨scr4.set j.toNat 2#8, out4, ?_, hOut4, ?_⟩
                          · refine screenInv_set hInv4 jF 2#8 fun hctx => ?_
                            have hloEq := decodeLoBound_eq_some_of_fin hCj.2.2.2.2.2.2.1 hljF
                            obtain ⟨tmpLo, tmpHi, cn, delta, hcn0, hcnSq, hdl, hdh, hdel,
                              hvl, hvh⟩ := hBracket hctx
                            refine ⟨fun h => absurd h (by decide), fun _ => ?_,
                              fun h => absurd h (by decide)⟩
                            refine ⟨f64ValRat (pb.loWs.getD j.toNat 0#64), hloEq, Or.inr
                              ⟨tmpLo, tmpHi, cn, delta, f64ValRat vlo, f64ValRat vhi, hcn0, hcnSq,
                                hdl, hdh, hdel, hvl, hvh, ?_⟩⟩
                            rw [← hbl, ← hCj.2.2.2.2.2.1]; grind
                          · dsimp only [ScreenMem, ProbMem, BwenProbMem, BwenProbStruct.toWords,
                              BwenCertOutMem, BwenCertOutStruct.toWords]
                            framecalc
                      · ftactic => exact hSt4'
                      · ftactic => exact hSt4'
            · -- Entry of `base_l`
              sym =>
                fsteps_nogrp
                · ftactic =>
                    have hge : 0 ≤ f64ValRat (pb.loWs.getD j.toNat 0#64) :=
                      (fcmpLeaf_ge_zero_iff hljF).mp (by assumption)
                    rw [hCj.2.1]
                    exact ⟨hCj.1, by simp only [hge, ↓reduceIte]⟩
                · ftactic =>
                    have hnot : ¬(0 ≤ f64ValRat (pb.loWs.getD j.toNat 0#64)) :=
                      fun h => by
                        have ht := (fcmpLeaf_ge_zero_iff hljF).mpr h
                        have hf : fcmpLeaf .ge .d (pb.loWs.getD j.toNat 0#64) 0#64 = false :=
                          by assumption
                        rw [ht] at hf; cases hf
                    rw [f64IsFinite_fneg, f64ValRat_neg, hCj.2.2.2.1]
                    exact ⟨hCj.2.2.1, by simp only [hnot, ↓reduceIte]⟩
        · ftactic => exact hSt4'
  · -- Entry of R2_else: Rule 1
    obtain ⟨scr2, out3, hInv2, hOut3, hm3⟩ := hSt3
    have hscrL2 : scr2.length = P.p := hInv2.1
    have hjS : j.toNat < scr2.length := by omega
    have hSt3' : ScreenState probPtr ps pb P thetaPtr thetaWs colNormPtr colNormWs
        screenPtr scrBs0 outPtr out0 R m3 := ⟨scr2, out3, hInv2, hOut3, hm3⟩
    dsimp only [ScreenMem, ProbMem, BwenProbMem, BwenProbStruct.toWords,
      BwenCertOutMem, BwenCertOutStruct.toWords] at hm3
    sym =>
      fsteps_nogrp
      · -- `lj <= 0 && 0 <= hj`
        ftactic =>
          have hljLe0 : fcmpLeaf .le .d (pb.loWs.getD j.toNat 0#64) 0#64 = true := by assumption
          have hhjGe0 : fcmpLeaf .le .d 0#64 (pb.hiWs.getD j.toNat 0#64) = true := by assumption
          -- Join R1_cond1: `vhi < lp || hj <= 0`
          fjoin0_same (f64ValRat vhi < P.lamPos jF ∨ ∃ h : Rat, P.hi jF = some h ∧ h ≤ 0)
          · rename_i hCond1
            -- Join R1_cond2: `vlo > -ln || lj >= 0`
            fjoin0_same (-P.lamNeg jF < f64ValRat vlo ∨ ∃ l : Rat, P.lo jF = some l ∧ 0 ≤ l)
            · rename_i hCond2
              -- Rule 1 fires: store ZERO (1)
              sym =>
                fsteps_nogrp
                ftactic =>
                  refine ⟨scr2.set j.toNat 1#8, out3, ?_, hOut3, ?_⟩
                  · refine screenInv_set hInv2 jF 1#8 fun hctx => ?_
                    have hlo0 := loSat_zero_of_le_zero hCj.2.2.2.2.2.2.1 hljLe0
                    have hhi0 := hiSat_zero_of_ge_zero hCj.2.2.2.2.2.2.2 hhjGe0
                    obtain ⟨tmpLo, tmpHi, cn, delta, hcn0, hcnSq, hdl, hdh, hdel,
                      hvl, hvh⟩ := hBracket hctx
                    refine ⟨fun _ => Or.inr ⟨hlo0, hhi0, tmpLo, tmpHi, cn, delta,
                        f64ValRat vlo, f64ValRat vhi, hcn0, hcnSq, hdl, hdh, hdel, hvl, hvh,
                        hCond1, hCond2⟩,
                      fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
                  · dsimp only [ScreenMem, ProbMem, BwenProbMem, BwenProbStruct.toWords,
                      BwenCertOutMem, BwenCertOutStruct.toWords]
                    framecalc
            · -- Entry of R1_cond2
              sym =>
                fsteps_nogrp
                · ftactic =>
                    left
                    have hnf : f64IsFinite
                        (pb.lnWs.getD j.toNat 0#64 ^^^ 0x8000000000000000#64) = true := by
                      rw [f64IsFinite_fneg]; exact hCj.2.2.1
                    have hgt := (fcmpLeaf_eq_rat_gt hvloF hnf).mp (by assumption)
                    rw [f64ValRat_neg, hCj.2.2.2.1] at hgt
                    exact hgt
                · ftactic =>
                    right
                    exact lo_ge_zero_of_fcmp_ge hCj.2.2.2.2.2.2.1 (by assumption)
                · ftactic => exact hSt3'
          · -- Entry of R1_cond1
            sym =>
              fsteps_nogrp
              · ftactic =>
                  left
                  have hlt :=
                    (fcmpLeaf_eq_rat_lt hvhiF (b := pb.lpWs.getD j.toNat 0#64) hCj.1).mp
                      (by assumption)
                  rw [hCj.2.1] at hlt
                  exact hlt
              · ftactic =>
                  right
                  exact hi_le_zero_of_fcmp_le hCj.2.2.2.2.2.2.2 (by assumption)
              · ftactic => exact hSt3'
      · ftactic => exact hSt3'
      · ftactic => exact hSt3'

private theorem bwen_branch_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {probPtr thetaPtr colNormPtr screenPtr outPtr g0 g1 : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    {thetaWs colNormWs : List (BitVec 64)} {scrBs0 : List (BitVec 8)}
    {out0 : BwenCertOutStruct} {R : Mem 64 → Prop} {J : Cont []} {ml : Mem 64}
    (hAddLo : Γ.Has "f64_add_lo" f64AddLoSpec)
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec)
    (hMulLo : Γ.Has "f64_mul_lo" f64MulLoSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hDot : Γ.Has "iv_dot_f64" ivDotF64Spec)
    (hVal : ValidatedProb ps pb P)
    (hthetaL : thetaWs.length = P.n) (hcnL : colNormWs.length = P.p)
    (hg01 : g0.toNat ≤ g1.toNat) (hg1p : g1.toNat ≤ P.p)
    (hSt : ScreenState probPtr ps pb P thetaPtr thetaWs colNormPtr colNormWs
      screenPtr scrBs0 outPtr out0 R ml)
    (hJ : ∀ m', ScreenState probPtr ps pb P thetaPtr thetaWs colNormPtr colNormWs
      screenPtr scrBs0 outPtr out0 R m' → J () m') :
    wp Γ Q X
      (bwenBranchSub probPtr thetaPtr colNormPtr screenPtr outPtr
        ps.n out0.rad_hi g0 g1 (J, ())) ml := by
  unfold bwenBranchSub
  have hpM := P.hp.2; unfold bwenMaxDim at hpM
  have hlpL := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hlnL := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hrhoL := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hloL := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hhiL := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hCoord := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  floop_inv
    (inv := fun (j, _) m2 => g0.toNat ≤ j.toNat ∧ j.toNat ≤ g1.toNat ∧
      ScreenState probPtr ps pb P thetaPtr thetaWs colNormPtr colNormWs
        screenPtr scrBs0 outPtr out0 R m2)
    (μ := fun (j, _) => g1.toNat - j.toNat)
  · fjump
    exact ⟨Nat.le_refl _, hg01, hSt⟩
  · rename_i J1 m2 ih1 hj0 hj1 hSt2
    obtain ⟨scr2, out2, hInv2, hOut2, hm2⟩ := hSt2
    have hscrL2 : scr2.length = P.p := hInv2.1
    dsimp only [ScreenMem, ProbMem, BwenProbMem, BwenProbStruct.toWords,
      BwenCertOutMem, BwenCertOutStruct.toWords] at hm2
    sym =>
      fsteps_nogrp
      · -- `j < g1`
        ftactic =>
          have hjLt : j.toNat < P.p := by omega
          let jF : Fin P.p := ⟨j.toNat, hjLt⟩
          have hjS : j.toNat < scr2.length := by omega
          have hjLo : j.toNat < pb.loWs.length := by omega
          have hjHi : j.toNat < pb.hiWs.length := by omega
          have hj1' := bv64_add1_toNat j (by omega)
          have hCj := hCoord jF
          let lj := pb.loWs.getD j.toNat 0#64
          let hj := pb.hiWs.getD j.toNat 0#64
          have hloElem : pb.loWs[j.toNat]'hjLo = lj := getElem_eq_getD pb.loWs 0#64 hjLo rfl
          have hhiElem : pb.hiWs[j.toNat]'hjHi = hj := getElem_eq_getD pb.hiWs 0#64 hjHi rfl
          -- Join 1: merge `if (screen_out[j] == ACTIVE)` before `j = j + 1; jump J1`
          fjoin0 (ScreenState probPtr ps pb P thetaPtr thetaWs colNormPtr colNormWs
            screenPtr scrBs0 outPtr out0 R)
          · rename_i m3 hSt3
            sym =>
              fsteps_nogrp
              · ftactic => rw [hj1']; omega
              · ftactic => exact ⟨by rw [hj1']; omega, by rw [hj1']; omega, hSt3⟩
          · sym =>
              fsteps_nogrp
              · -- `screen_out[j] == ACTIVE`
                ftactic =>
                  -- Join 2: merge `if (lj == hj)` and `else if (iv_dot_f64(...))`
                  fjoin0 (ScreenState probPtr ps pb P thetaPtr thetaWs colNormPtr colNormWs
                    screenPtr scrBs0 outPtr out0 R)
                  · rename_i m3 hSt3
                    fjump; exact hSt3
                  · sym =>
                      fsteps_nogrp
                      · -- Case `lj == hj`
                        ftactic =>
                          have hEqLH : fcmpLeaf .eq .d lj hj = true := by
                            rw [← hloElem, ← hhiElem]; assumption
                          fjoin_same (fun (code, _) =>
                            (code = 1#32 ∧ fcmpLeaf .eq .d lj 0#64 = true) ∨
                            (code = 2#32 ∧ fcmpLeaf .eq .d lj 0#64 = false))
                          · rename_i code hcode
                            sym =>
                              fsteps_nogrp
                              ftactic =>
                                refine ⟨scr2.set j.toNat (BitVec.truncate 8 code), out2, ?_,
                                  hOut2, ?_⟩
                                · refine screenInv_set hInv2 jF _ fun _ => ?_
                                  obtain ⟨hljF, _, hloEq, hhiEq⟩ :=
                                    decodeLoHi_eq_of_fcmp_eq hCj.2.2.2.2.2.2.1 hCj.2.2.2.2.2.2.2
                                      hEqLH
                                  rcases hcode with ⟨rfl, hlj0⟩ | ⟨rfl, _⟩
                                  · have h0 : f64ValRat lj = 0 :=
                                      (fcmpLeaf_eq_zero_iff hljF).mp hlj0
                                    rw [h0] at hloEq hhiEq
                                    exact ⟨fun _ => Or.inl ⟨hloEq, hhiEq⟩,
                                      fun h => absurd h (by decide),
                                      fun h => absurd h (by decide)⟩
                                  · exact ⟨fun h => absurd h (by decide),
                                      fun _ => ⟨f64ValRat lj, hloEq, Or.inl hhiEq⟩,
                                      fun h => absurd h (by decide)⟩
                                · dsimp only [ScreenMem, ProbMem, BwenProbMem,
                                    BwenProbStruct.toWords, BwenCertOutMem,
                                    BwenCertOutStruct.toWords]
                                  framecalc
                          · sym =>
                              fsteps_nogrp
                              · ftactic => left; exact ⟨rfl, by rw [← hloElem]; assumption⟩
                              · ftactic => right; exact ⟨rfl, by rw [← hloElem]; assumption⟩
                      · -- Case `lj != hj`: call `iv_dot_f64`
                        ftactic =>
                          fjoin0 (ScreenState probPtr ps pb P thetaPtr thetaWs colNormPtr colNormWs
                            screenPtr scrBs0 outPtr out0 R)
                          · rename_i m3 hSt3
                            fjump; exact hSt3
                          · sym =>
                              fsteps_nogrp
                              ftactic =>
                                refine wp_call_iv_dot_col hDot hVal hthetaL hjLt hm2 rfl
                                  fun ok lo' hi' m3 hm3 hdotOk => ?_
                                let out3 := { out2 with tmp_lo := lo', tmp_hi := hi' }
                                have hOut3 : OutPreserved out0 out3 := hOut2
                                have hSt3 : ScreenState probPtr ps pb P thetaPtr thetaWs
                                    colNormPtr colNormWs screenPtr scrBs0 outPtr out0 R m3 :=
                                  ⟨scr2, out3, hInv2, hOut3, hm3⟩
                                dsimp only [ScreenMem, ProbMem, BwenProbMem, BwenProbStruct.toWords,
                                  BwenCertOutMem, BwenCertOutStruct.toWords] at hm3
                                have hjCn : j.toNat < colNormWs.length := by omega
                                have hjLp : j.toNat < pb.lpWs.length := by omega
                                have hjLn : j.toNat < pb.lnWs.length := by omega
                                have hjRh : j.toNat < pb.rhoWs.length := by omega
                                have hcnElem : colNormWs[j.toNat]'hjCn =
                                    colNormWs.getD j.toNat 0#64 :=
                                  getElem_eq_getD colNormWs 0#64 hjCn rfl
                                have hlpElem : pb.lpWs[j.toNat]'hjLp = pb.lpWs.getD j.toNat 0#64 :=
                                  getElem_eq_getD pb.lpWs 0#64 hjLp rfl
                                have hlnElem : pb.lnWs[j.toNat]'hjLn = pb.lnWs.getD j.toNat 0#64 :=
                                  getElem_eq_getD pb.lnWs 0#64 hjLn rfl
                                have hrhElem : pb.rhoWs[j.toNat]'hjRh =
                                    pb.rhoWs.getD j.toNat 0#64 :=
                                  getElem_eq_getD pb.rhoWs 0#64 hjRh rfl
                                sym =>
                                  fsteps_nogrp
                                  · -- `iv_dot_f64` returned `true`
                                    fcall hMulHi; rename_i delta hdel
                                    fsteps_nogrp
                                    fcall hSubLo; rename_i vlo hvlo
                                    fsteps_nogrp
                                    fcall hAddHi; rename_i vhi hvhi
                                    fsteps_nogrp
                                    ftactic =>
                                      obtain ⟨hlo'F, hhi'F, hdotLo, hdotHi⟩ :=
                                        hdotOk (by assumption)
                                      -- Join for `if (iv_is_finite(vlo) && iv_is_finite(vhi))`
                                      fjoin0 (ScreenState probPtr ps pb P thetaPtr thetaWs
                                        colNormPtr colNormWs screenPtr scrBs0 outPtr out0 R)
                                      · rename_i m4 hSt4
                                        fjump; exact hSt4
                                      · sym =>
                                          fsteps_nogrp
                                          · -- Both `vlo` and `vhi` finite!
                                            ftactic =>
                                              have hvloF : f64IsFinite vlo = true :=
                                                (f64IsFinite_iff_expMask vlo).mpr (by assumption)
                                              have hvhiF : f64IsFinite vhi = true :=
                                                (f64IsFinite_iff_expMask vhi).mpr (by assumption)
                                              obtain ⟨_, hdelF, hvloLe⟩ := hvlo hvloF
                                              obtain ⟨_, _, hvhiGe⟩ := hvhi hvhiF
                                              obtain ⟨hcnF, _, hdelGe⟩ := hdel hdelF
                                              rw [hcnElem] at hcnF hdelGe
                                              have hBracket :
                                                  ScreenCertCtx P thetaWs colNormWs out0.rad_hi →
                                                  ∃ tmpLo tmpHi cn delta : Rat,
                                                    0 ≤ cn ∧
                                                    finSum (fun i : Fin P.n => ratSq (P.X i jF)) ≤
                                                      ratSq cn ∧
                                                    tmpLo ≤ P.xtVec
                                                      (fun i => f64ValRat (thetaWs.getD i.val 0#64))
                                                      jF ∧
                                                    P.xtVec
                                                      (fun i => f64ValRat (thetaWs.getD i.val 0#64))
                                                      jF ≤ tmpHi ∧
                                                    cn * f64ValRat out0.rad_hi ≤ delta ∧
                                                    f64ValRat vlo ≤ tmpLo - delta ∧
                                                    tmpHi + delta ≤ f64ValRat vhi :=
                                                fun hctx => by
                                                  obtain ⟨hcn0, hcnSq⟩ := hctx.2.2.2.2 jF hcnF
                                                  exact ⟨f64ValRat lo', f64ValRat hi',
                                                    f64ValRat (colNormWs.getD j.toNat 0#64),
                                                    f64ValRat delta, hcn0, hcnSq, hdotLo, hdotHi,
                                                    hdelGe, hvloLe, hvhiGe⟩
                                              -- Join R12_after: merges Rules 1 & 2 before Rule 3
                                              have hBracket3 :
                                                  ScreenCertCtx P thetaWs colNormWs out0.rad_hi →
                                                    ∃ tmpLo tmpHi cn delta vhi' : Rat,
                                                      0 ≤ cn ∧
                                                      finSum (fun i : Fin P.n =>
                                                        ratSq (P.X i ⟨j.toNat, hjLt⟩)) ≤
                                                        ratSq cn ∧
                                                      tmpLo ≤ P.xtVec (fun i =>
                                                        f64ValRat (thetaWs.getD i.val 0#64))
                                                        ⟨j.toNat, hjLt⟩ ∧
                                                      P.xtVec (fun i =>
                                                        f64ValRat (thetaWs.getD i.val 0#64))
                                                        ⟨j.toNat, hjLt⟩ ≤ tmpHi ∧
                                                      cn * f64ValRat out0.rad_hi ≤ delta ∧
                                                      f64ValRat vlo ≤ tmpLo - delta ∧
                                                      tmpHi + delta ≤ vhi' := fun hctx => by
                                                obtain ⟨a, b, c, d, h1, h2, h3, h4, h5, h6, h7⟩ :=
                                                  hBracket hctx
                                                exact ⟨a, b, c, d, f64ValRat vhi,
                                                  h1, h2, h3, h4, h5, h6, h7⟩
                                              fjoin0 (ScreenState probPtr ps pb P thetaPtr thetaWs
                                                colNormPtr colNormWs screenPtr scrBs0 outPtr out0 R)
                                              · -- Rule 3 (`if (screen_out[j] == 0 && fin(hj))`)
                                                rename_i m4 hSt4
                                                fsplit_wp (bwen_branch_rule3_wp hAddHi hMulHi hVal
                                                  hjLt hhiElem hlpElem hlnElem hrhElem hvloF
                                                  hBracket3 hSt4)
                                                assumption
                                              · -- Entry of R12_after: Rule 1 + Rule 2
                                                fsplit_wp (bwen_branch_rules12_wp hAddLo hMulLo
                                                  hVal hjLt hloElem hhiElem hlpElem hlnElem hrhElem
                                                  hvloF hvhiF hBracket hSt3)
                                                assumption
                                          · ftactic => exact hSt3
                                          · ftactic => exact hSt3
                                  · -- `iv_dot_f64` returned `false`
                                    ftactic => exact hSt3
              · -- `screen_out[j] != ACTIVE`
                ftactic => exact ⟨scr2, out2, hInv2, hOut2, hm2⟩
      · -- Exit Loop 1 (`j = g1`)
        ftactic => exact ⟨scr2, out2, hInv2, hOut2, hm2⟩

/-! ## 7. Block Dispatcher (`dispatch_wp`) & Main WP Theorem (`bwen_cert_screen_wp`) -/

private theorem dispatch_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {probPtr thetaPtr colNormPtr screenPtr outPtr g0 g1 gw : BitVec 64} {kd : BitVec 32}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    {thetaWs colNormWs : List (BitVec 64)} {scrBs0 : List (BitVec 8)}
    {out0 : BwenCertOutStruct} {R : Mem 64 → Prop} {J : Cont []} {ml : Mem 64}
    (hAddLo : Γ.Has "f64_add_lo" f64AddLoSpec)
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec)
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec)
    (hMulLo : Γ.Has "f64_mul_lo" f64MulLoSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hSqrtHi : Γ.Has "f64_sqrt_hi" f64SqrtHiSpec)
    (hDot : Γ.Has "iv_dot_f64" ivDotF64Spec)
    (hPure : Γ.Has "bwen_group_is_pure" bwenGroupIsPureSpec)
    (hVal : ValidatedProb ps pb P)
    (hthetaL : thetaWs.length = P.n) (hcnL : colNormWs.length = P.p)
    (gF : Fin P.effNg) (hg01 : g0.toNat ≤ g1.toNat) (hg1p : g1.toNat ≤ P.p)
    (hkd : (P.ng = 0 → kd = 0#32) ∧ (P.ng > 0 → decodeBlockKind kd.toNat = some (P.gKind gF)))
    (hgw : f64IsFinite gw = true ∧ f64ValRat gw = P.gWeight gF)
    (hSt : ScreenState probPtr ps pb P thetaPtr thetaWs colNormPtr colNormWs
      screenPtr scrBs0 outPtr out0 R ml)
    (hJ : ∀ m', ScreenState probPtr ps pb P thetaPtr thetaWs colNormPtr colNormWs
      screenPtr scrBs0 outPtr out0 R m' → J () m') :
    wp Γ Q X
      (dispatchSub probPtr thetaPtr colNormPtr screenPtr outPtr
        ps.n out0.rad_hi g0 g1 kd gw (J, ())) ml := by
  unfold dispatchSub
  fjoin0_same
  · -- Branch 1: `BWEN` or `gw == 0.0`
    fsplit_wp (bwen_branch_wp hAddLo hAddHi hSubLo hMulLo hMulHi hDot
      hVal hthetaL hcnL hg01 hg1p hSt hJ)
  · -- Entry of `kd == 0 || gw == 0.0`
    sym =>
      fsteps_nogrp
      ftactic =>
        have hNotTier1 : ¬(∀ g' : Fin P.effNg, P.gKind g' = .bwen ∨ P.gWeight g' = 0) :=
          not_tier1_of_non_bwen gF hkd hgw (by assumption) (by assumption)
        have hMS : MemSafeState probPtr ps pb P thetaPtr thetaWs colNormPtr colNormWs
            screenPtr outPtr out0 R ml :=
          memSafeState_of_screenState hSt
        fjoin0 (ScreenState probPtr ps pb P thetaPtr thetaWs colNormPtr colNormWs
          screenPtr scrBs0 outPtr out0 R)
        · rename_i ml1 hSt1
          exact hJ ml1 hSt1
        · rename_i Jelse hJelse
          sym =>
            fsteps_nogrp
            · -- Branch 2: `GROUP_SGL`
              ftactic =>
                fsplit_wp (group_sgl_branch_wp hAddHi hSubLo hSubHi hMulHi hSqrtHi hDot
                  hVal hthetaL hcnL hg01 hg1p hMS
                  (fun m' hm' => hJelse m' (screenState_of_memSafe_not_tier1 hNotTier1 hm')))
            · -- `else if (kd == ELITIST)`
              ftactic =>
                fjoin0 (ScreenState probPtr ps pb P thetaPtr thetaWs colNormPtr colNormWs
                  screenPtr scrBs0 outPtr out0 R)
                · rename_i ml1 hSt1
                  exact hJelse ml1 hSt1
                · rename_i Jel hJel
                  sym =>
                    fsteps_nogrp
                    · -- Branch 3: `ELITIST`
                      ftactic =>
                        fsplit_wp (elitist_branch_wp hAddHi hSubLo hSubHi hMulHi hDot hPure
                          hVal hthetaL hcnL hg01 hg1p hMS
                          (fun m' hm' => hJel m' (screenState_of_memSafe_not_tier1 hNotTier1 hm')))
                    · ftactic => exact hSt

private theorem bwen_cert_screen_core_wp (Γ : Env)
    (hAddLo : Γ.Has "f64_add_lo" f64AddLoSpec)
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec)
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec)
    (hMulLo : Γ.Has "f64_mul_lo" f64MulLoSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hSqrtHi : Γ.Has "f64_sqrt_hi" f64SqrtHiSpec)
    (hDot : Γ.Has "iv_dot_f64" ivDotF64Spec)
    (hPure : Γ.Has "bwen_group_is_pure" bwenGroupIsPureSpec)
    {probPtr thetaPtr colNormPtr screenPtr outPtr : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    {thetaWs colNormWs : List (BitVec 64)} {scrBs : List (BitVec 8)}
    {out0 : BwenCertOutStruct} {R : Mem 64 → Prop} {mem : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hm : ScreenMem probPtr ps pb thetaPtr thetaWs colNormPtr colNormWs screenPtr scrBs outPtr out0
      R mem)
    (hVal : ValidatedProb ps pb P)
    (hthetaL : thetaWs.length = P.n) (hcnL : colNormWs.length = P.p) (hscrL : scrBs.length = P.p)
    (hQ : ∀ (cnt : BitVec 64) (scrBs' : List (BitVec 8)) (out' : BwenCertOutStruct) (m' : Mem 64),
      scrBs'.length = P.p →
      out'.D_lo = out0.D_lo → out'.P_hi = out0.P_hi → out'.gap_hi = out0.gap_hi →
      out'.rad_hi = out0.rad_hi → out'.certified = out0.certified →
      out'.errCode = out0.errCode → out'.screenedCount = cnt →
      ScreenMem probPtr ps pb thetaPtr thetaWs colNormPtr colNormWs screenPtr scrBs' outPtr out'
        R m' →
      (ScreenCertCtx P thetaWs colNormWs out0.rad_hi →
        ScreenFlagCertRel P (fun i => f64ValRat (thetaWs.getD i.val 0#64))
          (f64ValRat out0.rad_hi) scrBs scrBs') →
      Q (cnt, ()) m') :
    Func.wp Γ bwen_cert_screen_body
      (probPtr, thetaPtr, colNormPtr, screenPtr, outPtr, ()) mem Q X := by
  unfold Func.wp bwen_cert_screen_body
  dsimp only
  have hPn := hVal.1
  have hPp := hVal.2.1
  have hPng := hVal.2.2.1
  have hGpos := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hGzero := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hGrpLens := hVal.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hnM := P.hn.2; have hpM := P.hp.2; unfold bwenMaxDim at hnM hpM
  dsimp only [ScreenMem, ProbMem, BwenProbMem, BwenProbStruct.toWords,
    BwenCertOutMem, BwenCertOutStruct.toWords] at hm
  sym =>
    fsteps_nogrp
    ftactic =>
      -- Join for early-return path (`!iv_is_finite(rad_hi) || !(rad_hi >= 0.0)`)
      fjoin0_same
      · -- Early-return body: count non-active `screen_out[0..p)`, write `out->screened_count`
        floop_inv (inv := fun (cnt, j, _) m' => m' = mem ∧ j.toNat ≤ P.p)
          (μ := fun (_, j, _) => P.p - j.toNat)
        · fjump
          exact ⟨rfl, Nat.zero_le _⟩
        · rename_i J ih hjLe
          sym =>
            fsteps_nogrp
            · ftactic =>
                have hjLt : j.toNat < scrBs.length := by omega
                have hj1 := bv64_add1_toNat j (by omega)
                fjoin_same
                · sym =>
                    fsteps_nogrp
                    · ftactic => rw [hj1]; omega
                    · ftactic => exact ⟨rfl, by rw [hj1]; omega⟩
                · sym => fsteps_nogrp
            · ftactic =>
                sym =>
                  fsteps_nogrp
                  tactic =>
                    refine hQ cnt scrBs { out0 with screenedCount := cnt } _ hscrL
                      rfl rfl rfl rfl rfl rfl rfl ?_ (fun _ _ => Or.inl rfl)
                    dsimp only [ProbMem, BwenProbMem, BwenProbStruct.toWords,
                      BwenCertOutMem, BwenCertOutStruct.toWords]
                    framecalc
      · -- Entry: branch on `!iv_is_finite(rad_hi) || !(rad_hi >= 0.0)`
        sym =>
          fsteps_nogrp
          ftactic =>
            -- Main path: `ng = bwen_eff_n_groups(prob)`
            fjoin_same (fun (ng, _) => ng.toNat = P.effNg)
            · rename_i ng hngEq
              -- Outer loop `while (g < ng)`
              floop_inv
                (inv := fun (g, _) ml => g.toNat ≤ P.effNg ∧
                  ScreenState probPtr ps pb P thetaPtr thetaWs colNormPtr colNormWs
                    screenPtr scrBs outPtr out0 R ml)
                (μ := fun (g, _) => P.effNg - g.toNat)
              · fjump
                exact ⟨Nat.zero_le _, scrBs, out0,
                  screenInv_refl P thetaWs colNormWs out0.rad_hi scrBs hscrL,
                  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hm⟩
              · rename_i Jg ml ihg hgLe hSt
                obtain ⟨scrL, outL, hInvL, hOutL, hmL⟩ := hSt
                dsimp only [ScreenMem, ProbMem, BwenProbMem, BwenProbStruct.toWords,
                  BwenCertOutMem, BwenCertOutStruct.toWords] at hmL
                sym =>
                  fsteps_nogrp
                  · -- Loop G body (`g < ng`)
                    ftactic =>
                      have hgLt : g.toNat < P.effNg := by
                        have hlt : g.toNat < ng.toNat := hc
                        dsimp only [UnifiedProb.effNg] at hngEq ⊢; omega
                      let gF : Fin P.effNg := ⟨g.toNat, hgLt⟩
                      have hg1 : (g + 1).toNat = g.toNat + 1 := bv64_add1_toNat g (by
                        have := P.hng; unfold UnifiedProb.effNg at hgLt; split at hgLt <;> omega)
                      have hGrpArrs : ps.nGroups ≠ 0#64 →
                          P.ng > 0 ∧ P.effNg = P.ng ∧
                          pb.gPtrWs.length = P.ng + 1 ∧
                          pb.gKindWs.length = P.ng ∧
                          pb.gWws.length = P.ng := fun hne => by
                        have hpos : P.ng > 0 := by
                          have : ps.nGroups.toNat ≠ 0 := fun h => hne (BitVec.eq_of_toNat_eq h)
                          omega
                        have hne0 : (P.ng == 0) = false := beq_false_of_ne (by omega)
                        obtain ⟨h1, h2, h3⟩ := hGrpLens hpos
                        exact ⟨hpos, by unfold UnifiedProb.effNg; simp [hne0], h1, h2, h3⟩
                      -- Join 1: `g0 = bwen_grp_start(prob, g)`
                      fjoin_same (fun (g0, _) => g0.toNat = P.g0 gF)
                      · rename_i g0 hg0Eq
                        -- Join 2: `g1 = bwen_grp_end(prob, g)`
                        fjoin_same (fun (g1, _) => g1.toNat = P.g1 gF)
                        · rename_i g1 hg1Eq
                          have hg01 : g0.toNat ≤ g1.toNat :=
                            Nat.le_of_lt (by rw [hg0Eq, hg1Eq]; exact P.hgPtrMono gF)
                          have hg1p : g1.toNat ≤ P.p := by
                            rw [hg1Eq]; exact P.g1_le_p gF
                          -- Join 3: `kd = bwen_grp_kind(prob, g)`
                          fjoin_same (fun (kd, _) =>
                            (P.ng = 0 → kd = 0#32) ∧
                            (P.ng > 0 → decodeBlockKind kd.toNat = some (P.gKind gF)))
                          · rename_i kd hkd0 hkdPos
                            -- Join 4: `gw = bwen_grp_weight(prob, g)`
                            fjoin_same (fun (gw, _) =>
                              f64IsFinite gw = true ∧ f64ValRat gw = P.gWeight gF)
                            · rename_i gw hgwFin hgwVal
                              -- Join 5: merge all 3 block branches before `g = g + 1; jump Jg`
                              fjoin0 (ScreenState probPtr ps pb P thetaPtr thetaWs
                                colNormPtr colNormWs screenPtr scrBs outPtr out0 R)
                              · rename_i ml1 hSt1
                                sym =>
                                  fsteps_nogrp
                                  · ftactic => rw [hg1]; exact Nat.sub_lt_sub_left hgLt (by omega)
                                  · ftactic => exact ⟨by rw [hg1]; omega, hSt1⟩
                              · -- Dispatch: `if (kd == 0 || gw == 0.0) ... else ...`
                                rename_i J5 hJ5
                                fsplit_wp (dispatch_wp hAddLo hAddHi hSubLo hSubHi hMulLo hMulHi
                                  hSqrtHi hDot hPure hVal hthetaL hcnL gF hg01 hg1p
                                  ⟨hkd0, hkdPos⟩ ⟨hgwFin, hgwVal⟩
                                  ⟨scrL, outL, hInvL, hOutL, hmL⟩ hJ5)
                            · -- Compute `gw = bwen_grp_weight(prob, g)`
                              by_cases hng0 : ps.nGroups = 0#64
                              · have hP0 : P.ng = 0 := by rw [← hPng, hng0]; rfl
                                have hgw0 := ((hGzero hP0).2.2 gF).2
                                sym =>
                                  fsteps_nogrp
                                  ftactic =>
                                    exact ⟨f64IsFinite_zero, by
                                      rw [show (0 : BitVec 64) = 0#64 from rfl, f64ValRat_zero,
                                        hgw0]⟩
                              · obtain ⟨hpos, heff, _, _, hgwL⟩ := hGrpArrs hng0
                                simp only [hng0, ↓reduceIte] at hmL
                                have hgWlt : g.toNat < pb.gWws.length := by omega
                                sym =>
                                  fsteps_nogrp
                                  ftactic =>
                                    have hG := (hGpos hpos).2 gF
                                    rw [getElem_eq_getD pb.gWws 0#64 hgWlt rfl]
                                    exact hG.2
                          · -- Compute `kd = bwen_grp_kind(prob, g)`
                            by_cases hng0 : ps.nGroups = 0#64
                            · have hP0 : P.ng = 0 := by rw [← hPng, hng0]; rfl
                              sym =>
                                fsteps_nogrp
                                ftactic => exact ⟨fun _ => rfl, fun h => by omega⟩
                            · obtain ⟨hpos, heff, _, hgkL, _⟩ := hGrpArrs hng0
                              simp only [hng0, ↓reduceIte] at hmL
                              have hgKlt : g.toNat < pb.gKindWs.length := by omega
                              sym =>
                                fsteps_nogrp
                                ftactic =>
                                  have hG := (hGpos hpos).2 gF
                                  rw [getElem_eq_getD pb.gKindWs 0#32 hgKlt rfl]
                                  exact ⟨fun h => by omega, fun _ => hG.1⟩
                        · -- Compute `g1 = bwen_grp_end(prob, g)`
                          by_cases hng0 : ps.nGroups = 0#64
                          · have hP0 : P.ng = 0 := by rw [← hPng, hng0]; rfl
                            have hlast := (hGzero hP0).2.1
                            have hg0z : g.toNat = 0 := by
                              have : P.effNg = 1 := by unfold UnifiedProb.effNg; simp [hP0]
                              omega
                            have hEqF : gF.succ = ⟨P.effNg, Nat.lt_succ_self _⟩ := by
                              apply Fin.ext; simp [gF, hg0z, UnifiedProb.effNg, hP0]
                            sym =>
                              fsteps_nogrp
                              ftactic => unfold UnifiedProb.g1; rw [hEqF, hlast, hPp]
                          · obtain ⟨hpos, heff, hgpL, _, _⟩ := hGrpArrs hng0
                            simp only [hng0, ↓reduceIte] at hmL
                            have hgPlt : g.toNat + 1 < pb.gPtrWs.length := by omega
                            sym =>
                              fsteps_nogrp
                              ftactic =>
                                have hGp := (hGpos hpos).1 gF.succ
                                rw [setWidth64_toNat_32]
                                simp only [getElem_eq_getD pb.gPtrWs 0#32 hgPlt rfl]
                                exact hGp
                      · -- Compute `g0 = bwen_grp_start(prob, g)`
                        by_cases hng0 : ps.nGroups = 0#64
                        · have hP0 : P.ng = 0 := by rw [← hPng, hng0]; rfl
                          have h0 := (hGzero hP0).1
                          have hg0z : g.toNat = 0 := by
                            have : P.effNg = 1 := by unfold UnifiedProb.effNg; simp [hP0]
                            omega
                          have hEqF : gF.castSucc = ⟨0, Nat.zero_lt_succ _⟩ := by
                            apply Fin.ext; simp [gF, hg0z]
                          sym =>
                            fsteps_nogrp
                            ftactic => unfold UnifiedProb.g0; rw [hEqF, h0]; rfl
                        · obtain ⟨hpos, heff, hgpL, _, _⟩ := hGrpArrs hng0
                          simp only [hng0, ↓reduceIte] at hmL
                          have hgPlt : g.toNat < pb.gPtrWs.length := by omega
                          sym =>
                            fsteps_nogrp
                            ftactic =>
                              have hGp := (hGpos hpos).1 gF.castSucc
                              rw [setWidth64_toNat_32, getElem_eq_getD pb.gPtrWs 0#32 hgPlt rfl]
                              exact hGp
                  · -- Loop G exit (`g = ng`): final counting loop `while (j < p)`
                    ftactic =>
                      floop_inv (inv := fun (cnt, j, _) m' => m' = ml ∧ j.toNat ≤ P.p)
                        (μ := fun (_, j, _) => P.p - j.toNat)
                      · fjump
                        exact ⟨rfl, Nat.zero_le _⟩
                      · rename_i Jf ihf hjLe
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                              have hjLt : j.toNat < scrL.length := by rw [hInvL.1]; omega
                              have hj1 := bv64_add1_toNat j (by omega)
                              fjoin_same
                              · sym =>
                                  fsteps_nogrp
                                  · ftactic => rw [hj1]; omega
                                  · ftactic => exact ⟨rfl, by rw [hj1]; omega⟩
                              · sym => fsteps_nogrp
                          · ftactic =>
                              sym =>
                                fsteps_nogrp
                                tactic =>
                                  refine hQ cnt scrL { outL with screenedCount := cnt } _ hInvL.1
                                    hOutL.1 hOutL.2.1 hOutL.2.2.1 hOutL.2.2.2.1
                                    hOutL.2.2.2.2.1 hOutL.2.2.2.2.2 rfl ?_ ?_
                                  · dsimp only [ProbMem, BwenProbMem, BwenProbStruct.toWords,
                                      BwenCertOutMem, BwenCertOutStruct.toWords]
                                    framecalc
                                  · exact hInvL.2
            · sym =>
                fsteps_nogrp
                · ftactic =>
                    have h0 : P.ng = 0 := by rw [← hPng, hc]; rfl
                    simp [h0]
                · ftactic =>
                    have hne : (P.ng == 0) = false := beq_false_of_ne (by
                      intro h; exact hc (BitVec.eq_of_toNat_eq (by rw [hPng, h]; rfl)))
                    simp [hne, hPng]

/-- `bwen_cert_screen` satisfies `bwenCertScreenFlagCertSpec`: delivers universe-0
`ScreenFlagCert` under arbitrary `Option Rat` box bounds and `ColNormHiOk`. -/
public theorem bwen_cert_screen_flag_cert_wp (Γ : Env)
    (hAddLo : Γ.Has "f64_add_lo" f64AddLoSpec) (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec) (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec)
    (hMulLo : Γ.Has "f64_mul_lo" f64MulLoSpec) (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hSqrtHi : Γ.Has "f64_sqrt_hi" f64SqrtHiSpec) (hDot : Γ.Has "iv_dot_f64" ivDotF64Spec)
    (hPure : Γ.Has "bwen_group_is_pure" bwenGroupIsPureSpec) :
    ∀ xs m Q X, bwenCertScreenFlagCertSpec xs m Q X → Func.wp Γ bwen_cert_screen_body xs m Q X := by
  rintro ⟨probPtr, thetaPtr, colNormPtr, screenPtr, outPtr, ⟨⟩⟩ mem Q X
    ⟨ps, pb, P, thetaWs, colNormWs, scrBs, out0, R, hm, hVal, hthetaL, hcnL, hscrL, hQ⟩
  refine bwen_cert_screen_core_wp Γ hAddLo hAddHi hSubLo hSubHi hMulLo hMulHi hSqrtHi hDot hPure
    hm hVal hthetaL hcnL hscrL fun cnt scrBs' out' m' hL h1 h2 h3 h4 h5 h6 h7 hm' hRel =>
    hQ cnt scrBs' out' m' hL h1 h2 h3 h4 h5 h6 h7 hm'
      fun hbwen hThF hRadF hRadNN hCN hCert0 j =>
        (hRel ⟨hbwen, hThF, hRadF, hRadNN, hCN⟩ j).elim (fun hEq => hEq ▸ hCert0 j) id

/-- `bwen_cert_screen` satisfies `bwenCertScreenSpec` (backward-compatible Tier-1
`ScreenFlagsSound` corollary via `UnifiedProb.screenFlagCert_rat`). -/
public theorem bwen_cert_screen_wp (Γ : Env)
    (hAddLo : Γ.Has "f64_add_lo" f64AddLoSpec) (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec) (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec)
    (hMulLo : Γ.Has "f64_mul_lo" f64MulLoSpec) (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hSqrtHi : Γ.Has "f64_sqrt_hi" f64SqrtHiSpec) (hDot : Γ.Has "iv_dot_f64" ivDotF64Spec)
    (hPure : Γ.Has "bwen_group_is_pure" bwenGroupIsPureSpec) :
    ∀ xs m Q X, bwenCertScreenSpec xs m Q X → Func.wp Γ bwen_cert_screen_body xs m Q X := by
  rintro ⟨probPtr, thetaPtr, colNormPtr, screenPtr, outPtr, ⟨⟩⟩ mem Q X
    ⟨ps, pb, P, thetaWs, colNormWs, scrBs, out0, R, hm, hVal, hthetaL, hcnL, hscrL, hQ⟩
  refine bwen_cert_screen_core_wp Γ hAddLo hAddHi hSubLo hSubHi hMulLo hMulHi hSqrtHi hDot hPure
    hm hVal hthetaL hcnL hscrL fun cnt scrBs' out' m' hL h1 h2 h3 h4 h5 h6 h7 hm' hRel =>
    hQ cnt scrBs' out' m' hL h1 h2 h3 h4 h5 h6 h7 hm'
      fun loVal hiVal hlo hhi hcurv hbwen βstar hBox hMin hThF hRadF hRadNN hSph hCN hScr0 j => by
        let θ : RVec P.n := fun i => f64ValRat (thetaWs.getD i.val 0#64)
        rcases hRel ⟨hbwen, hThF, hRadF, hRadNN, fun k _ => (hCN k).2⟩ j with hEq | hAt
        · rw [hEq]; exact hScr0 j
        · let scr1 : List (BitVec 8) := (List.replicate P.p 0#8).set j.val (scrBs'.getD j.val 0#8)
          have hCert1 : ScreenFlagCert P θ (f64ValRat out0.rad_hi) scr1 := fun k => by
            by_cases hkj : k.val = j.val
            · have hkeq : k = j := Fin.ext hkj; subst hkeq
              rw [getD_set_self _ k.val _ 0#8 (by simp [k.isLt])]; exact hAt
            · rw [getD_set_ne _ j.val k.val _ 0#8 hkj]
              exact P.screenFlagCert_replicate_zero θ (f64ValRat out0.rad_hi) k
          let B := P.toBwenProblem loVal hiVal hlo hhi hcurv
          have hBoxU : P.BoxFeas βstar := fun k => by
            have ⟨a, b⟩ := hBox k; rw [hlo k, hhi k]; exact ⟨a, b⟩
          obtain ⟨sStar, hsStar⟩ : ∃ sStar : Fin P.effNg → Rat, P.NormBounds βstar sStar := by
            let M := 1 + finSum (fun k : Fin P.p => (βstar k).abs)
            refine ⟨fun _ => M, fun g => ⟨?_, ?_⟩⟩
            · have := finSum_nonneg (n := P.p) (f := fun k => (βstar k).abs)
                (fun k => rat_abs_nonneg _); dsimp only [M]; grind
            · have h1 : rangeSum (P.g0 g) (P.g1 g) (fun k => ratSq (βstar k)) ≤ normSq βstar := by
                unfold rangeSum normSq; refine finSum_le fun k => ?_
                split
                · exact Rat.le_refl
                · exact ratSq_nonneg _
              have hl1nn : 0 ≤ l1Norm βstar := finSum_nonneg fun k => rat_abs_nonneg _
              have hleM : l1Norm βstar ≤ M := by dsimp only [M, l1Norm]; grind
              exact Rat.le_trans h1 (Rat.le_trans (normSq_le_l1Norm_sq βstar)
                (Rat.le_trans (Rat.mul_le_mul_of_nonneg_left hleM hl1nn)
                  (Rat.mul_le_mul_of_nonneg_right hleM (Rat.le_trans hl1nn hleM))))
          have hObjEq : ∀ (z : RVec P.p) (sz : Fin P.effNg → Rat), P.unifiedObj z sz = B.obj z :=
            fun z sz => by
              dsimp only [B]
              unfold UnifiedProb.unifiedObj BwenProblem.obj UnifiedProb.toBwenProblem
              have hcongr : finSum (fun g : Fin P.effNg => P.blockPen g z (sz g)) =
                  finSum (fun g : Fin P.effNg =>
                    rangeSum (P.gPtr g.castSucc) (P.gPtr g.succ)
                      (fun j => P.penCoord j (z j))) := by
                refine finSum_congr fun g => ?_
                unfold UnifiedProb.blockPen UnifiedProb.g0 UnifiedProb.g1
                rcases hbwen g with hk | hw
                · simp [hk]
                · cases P.gKind g <;> simp [hw] <;> grind
              rw [hcongr, finSum_rangeSum_partition P.gPtr P.hgPtr0 P.hgPtrLast P.hgPtrMono]; rfl
          have hMinU : ∀ (z : RVec P.p) (sz : Fin P.effNg → Rat),
              P.BoxFeas z → P.NormBounds z sz → P.unifiedObj βstar sStar ≤ P.unifiedObj z sz :=
            fun z sz hz _ => by
              rw [hObjEq βstar sStar, hObjEq z sz]
              exact hMin z fun k => by
                have ⟨a, b⟩ := hz k; rw [hlo k] at a; rw [hhi k] at b; exact ⟨a, b⟩
          have hSound := P.screenFlagCert_rat hbwen hRadNN hCert1 hBoxU hsStar hMinU hSph j
          rw [getD_set_self _ j.val _ 0#8 (by simp [j.isLt])] at hSound
          exact ⟨hSound.1, fun hl => by
              obtain ⟨l, hloEq, hEq⟩ := hSound.2.1 hl
              rw [hlo j, Option.some.injEq] at hloEq; exact hEq.trans hloEq.symm,
            fun hh => by
              obtain ⟨h', hhiEq, hEq⟩ := hSound.2.2 hh
              rw [hhi j, Option.some.injEq] at hhiEq; exact hEq.trans hhiEq.symm⟩

#assert_std3 bwen_cert_screen_flag_cert_wp
#assert_std3 bwen_cert_screen_wp

end LeanQbe.T.Examples.NumOpt.Proofs.Checker.CertScreen
