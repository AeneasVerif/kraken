/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.L0.PwqChecker.Specs
import LeanQbe.T.Examples.NumOpt.Proofs.L0.PwqChecker.PrimalPoolHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Card.MathHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.CheckerHelpers
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
import Init.Data.Rat.Lemmas
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalcExt.SubExpr
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.L0.PwqChecker.Obbt`: Verified Strict-Root Nonnegative `PWQ_OBBT` WP (`<= std3`)

Verifies `pwq1_step_obbt` (`bwen_pwq_l0_checker.h:1004-1081`):
1. Strict-root & nonnegativity certification (`flags & PWQ1_FLAG_OBBT`, `sp == 1`, `leaves == 0`,
   `pool_len == M`, `stack_mm[0] == 0`, `stack_assign[0..p) == UNDEC`, `lo[0..p) >= 0`,
   `w_neg[i] > 0 → d_lo[i] == -Inf`, `X[0..n*p) >= 0`).
2. Per-coordinate outward-rounded weighted primal-sphere tightening via
   `Spec.pwq_primal_obbt_sound` (`L0PwqDuality.lean`).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true
set_option framecalc.normIdx true

namespace LeanQbe.T.Examples.NumOpt.Proofs.L0.PwqChecker.Obbt

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext FC.Head LeanQbe.T.Frontend.C0
open Float.Model Spec Src.L0.PwqChecker Proofs CheckerSpecs CheckerHelpers L0CardSpecs
open L0Card.MathHelpers Specs PrimalPoolHelpers Examples.GrindCheckers.Common
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.MathHelpers.Kit (bv_sub1_toNat fcmpLeaf_eq_zero_iff
  list_set_getD_eq)

/-! ## 1. Pure Math, Framing Splits, & `PwqObbtTightenInv` -/

private local instance : Std.Associative (α := Nat) (· + ·) := ⟨Nat.add_assoc⟩
private local instance : Std.Commutative (α := Nat) (· + ·) := ⟨Nat.add_comm⟩
private local instance : Std.Associative (α := Rat) (· + ·) := ⟨Rat.add_assoc⟩
private local instance : Std.Commutative (α := Rat) (· + ·) := ⟨Rat.add_comm⟩
private local instance : Std.Associative (α := Rat) (· * ·) := ⟨Rat.mul_assoc⟩
private local instance : Std.Commutative (α := Rat) (· * ·) := ⟨Rat.mul_comm⟩

private theorem n_le_align8 (p : Nat) : p ≤ bwenAlign8 p := by
  unfold bwenAlign8
  have h1 := Nat.div_add_mod (p + 7) 8
  have h2 : (p + 7) % 8 ≤ 7 := Nat.le_sub_one_of_lt (Nat.mod_lt (p + 7) (by decide))
  rw [Nat.mul_comm] at h1
  have h3 := Nat.add_le_add_left h2 ((p + 7) / 8 * 8)
  rw [h1] at h3
  exact Nat.le_of_add_le_add_right h3

private theorem n_mul_add_lt {a b c d : Nat} (ha : a < d) (hb : b < c) : a * c + b < c * d :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left hb _)
    (Nat.mul_comm d c ▸ Nat.succ_mul a c ▸ Nat.mul_le_mul_right c ha)

private theorem rangeSum_zero {n : Nat} (f : Fin n → Rat) : rangeSum 0 0 f = 0 := by
  unfold rangeSum
  rw [finSum_congr (g := fun _ => (0 : Rat)) (fun _ => by simp), finSum_zero]

private theorem rangeSum_all {n : Nat} (f : Fin n → Rat) : rangeSum 0 n f = finSum f :=
  finSum_congr fun i => by simp [i.isLt]

private theorem rangeSum_step {n i : Nat} (hi : i < n) (f : Fin n → Rat) :
    rangeSum 0 (i + 1) f = rangeSum 0 i f + f ⟨i, hi⟩ := by
  unfold rangeSum; rw [← finSum_ite_eq ⟨i, hi⟩ (f ⟨i, hi⟩), ← finSum_add]
  refine finSum_congr fun k => ?_
  by_cases hki : k.val = i
  · have hkf : k = ⟨i, hi⟩ := Fin.ext hki; subst hkf
    simp [Nat.lt_irrefl, Rat.zero_add]
  · have hne : k ≠ ⟨i, hi⟩ := fun h => hki (congrArg Fin.val h)
    have hiff : k.val < i + 1 ↔ k.val < i := ⟨fun h => n_lt_succ_ne h hki, Nat.lt_succ_of_lt⟩
    simp [hne, hiff, Rat.add_zero]

private theorem obbt_hiOptLe_of_lt {hiB hiN : BitVec 64} {hiO : Option Rat}
    (hdec : decodeHiBound hiB = some hiO) (hhiF : f64IsFinite hiN = true)
    (hlt : fcmpLeaf .lt .d hiN hiB = true) : pwqHiOptLe (some (f64ValRat hiN)) hiO := by
  unfold decodeHiBound at hdec
  by_cases hf : f64IsFinite hiB = true
  · simp only [hf, ↓reduceIte, Option.some.injEq] at hdec
    rw [← hdec]; exact Rat.le_of_lt ((fcmpLeaf_eq_rat_lt hhiF hf).mp hlt)
  · simp only [hf, Bool.false_eq_true, ↓reduceIte] at hdec
    split at hdec
    · simp only [Option.some.injEq] at hdec; rw [← hdec]; trivial
    · cases hdec

private theorem f64_pos_of_gt_1e18 {a : BitVec 64} (haF : f64IsFinite a = true)
    (hgt : fcmpLeaf .gt .d a 4337655138388951980#64 = true) : 0 < f64ValRat a := by
  have hcF : f64IsFinite 4337655138388951980#64 = true := by decide
  have hcPos : 0 < f64ValRat 4337655138388951980#64 := (fcmpLeaf_gt_zero_iff hcF).mp (by decide)
  have hlt := (fcmpLeaf_eq_rat_gt haF hcF).mp hgt
  exact Rat.not_le.mp fun h0 => Rat.not_le.mpr hcPos (Rat.le_trans (Rat.le_of_lt hlt) h0)

private theorem pwq_obbt_coord_bound {P : UnifiedProb} {ch : PwqChannels P.n} {lam0 : RVec P.p}
    {j : Fin P.p} {pCutB twoPB rHiB aLoB aHiB bHiB saHiB radHiB numB hiNB : BitVec 64}
    (hObbt : PwqNonnegObbtHyp P ch lam0)
    (hLo0 : ∀ k : Fin P.p, P.lo k = some 0)
    (hpCutNN : 0 ≤ f64ValRat pCutB)
    (hrHiF : f64IsFinite rHiB = true) (hrHiNN : 0 ≤ f64ValRat rHiB)
    (htwoP : 2 * f64ValRat pCutB ≤ f64ValRat twoPB)
    (hrSq : f64ValRat twoPB ≤ ratSq (f64ValRat rHiB))
    (haLoPos : 0 < f64ValRat aLoB)
    (haLo : f64ValRat aLoB ≤ finSum fun i => ch.wNeg i * ratSq (P.X i j))
    (haHi : finSum (fun i => ch.wNeg i * ratSq (P.X i j)) ≤ f64ValRat aHiB)
    (hbHi : finSum (fun i => ch.wNeg i * P.X i j * P.y i) ≤ f64ValRat bHiB)
    (hnumF : f64IsFinite numB = true) (hhiNF : f64IsFinite hiNB = true)
    (hsa : f64IsFinite saHiB = true →
      f64IsFinite aHiB = true ∧ 0 ≤ f64ValRat aHiB ∧ 0 ≤ f64ValRat saHiB ∧
      f64ValRat aHiB ≤ ratSq (f64ValRat saHiB))
    (hrad : f64IsFinite radHiB = true →
      f64IsFinite saHiB = true ∧ f64IsFinite rHiB = true ∧
      f64ValRat saHiB * f64ValRat rHiB ≤ f64ValRat radHiB)
    (hnum : f64IsFinite numB = true →
      f64IsFinite bHiB = true ∧ f64IsFinite radHiB = true ∧
      f64ValRat bHiB + f64ValRat radHiB ≤ f64ValRat numB)
    (hdiv : f64IsFinite hiNB = true →
      f64IsFinite numB = true ∧ f64IsFinite aLoB = true ∧ f64ValRat aLoB ≠ 0 ∧
      f64ValRat numB / f64ValRat aLoB ≤ f64ValRat hiNB)
    {β : RVec P.p} (hβ : P.BoxFeas β) (hObj : pwqL0Obj P ch lam0 β ≤ f64ValRat pCutB) :
    β j ≤ f64ValRat hiNB := by
  have _ := hrHiF; have _ := hpCutNN
  obtain ⟨_, hradF, hnumLe⟩ := hnum hnumF
  obtain ⟨hsaF, _, hradLe⟩ := hrad hradF
  obtain ⟨_, haHiNN, hsaNN, hsaSq⟩ := hsa hsaF
  obtain ⟨_, _, _, hdivLe⟩ := hdiv hhiNF
  have hrad0 : 0 ≤ f64ValRat radHiB := Rat.le_trans (Rat.mul_nonneg hsaNN hrHiNN) hradLe
  have hradSq : 2 * f64ValRat pCutB * f64ValRat aHiB ≤ ratSq (f64ValRat radHiB) := by
    have h1 := Rat.mul_le_mul_of_nonneg_right (Rat.le_trans htwoP hrSq) haHiNN
    have h2 := Rat.mul_le_mul_of_nonneg_left hsaSq (ratSq_nonneg (f64ValRat rHiB))
    have hmul : ratSq (f64ValRat rHiB) * ratSq (f64ValRat saHiB) =
        ratSq (f64ValRat saHiB * f64ValRat rHiB) := by unfold ratSq; ac_rfl
    have h3 : ratSq (f64ValRat saHiB * f64ValRat rHiB) ≤ ratSq (f64ValRat radHiB) := by
      unfold ratSq
      have hsrNN := Rat.mul_nonneg hsaNN hrHiNN
      exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left hradLe hsrNN)
        (Rat.mul_le_mul_of_nonneg_right hradLe hrad0)
    exact Rat.le_trans h1 (Rat.le_trans h2 (hmul ▸ h3))
  have hβnn : ∀ k : Fin P.p, 0 ≤ β k := fun k => by have h := (hβ k).1; rwa [hLo0 k] at h
  have hbd := pwq_primal_obbt_sound P ch lam0 j hObbt hβnn hObj haLoPos haLo haHi hbHi hrad0 hradSq
  exact Rat.le_trans hbd (Rat.le_trans (rat_div_le_div_of_nonneg_right hnumLe haLoPos) hdivLe)

private def pwqObbtStShield (stPtr : BitVec 64) (st : BwenPwqStateStruct) : Mem 64 → Prop :=
  Shield (array64 stPtr [st.cert.certified, st.cert.D_lo, st.cert.P_hi, st.cert.gap_hi] ⋆
    array64 (stPtr + 40#64) [st.cert.tmp_lo, st.cert.tmp_hi] ⋆
    array64 (stPtr + 64#64) [st.pPoolBeta, st.pWork2n, st.pColNormHi, st.pColNormOk] ⋆
    array64 (stPtr + 112#64) [st.pClG, st.pMpMax, st.pMpCnt, st.pCjBuf, st.pDhpBuf, st.pTmpBeta] ⋆
    cell64 (stPtr + 176#64) st.cardK ⋆
    array64 (stPtr + 192#64) [st.maxDepth, st.nComps, st.nEvents, st.stride] ⋆
    cell64 (stPtr + 240#64) st.curPos ⋆
    array64 (stPtr + 256#64) [st.deltaMin, st.nCoeffHi, st.etaN, st.minDLo,
      st.curDualFit, st.curCtHi])

private abbrev pwqObbtStCells (stPtr : BitVec 64) (st : BwenPwqStateStruct)
    (errC : BitVec 64) : Mem 64 → Prop :=
  cell64 (stPtr + 32#64) errC ⋆ cell64 (stPtr + 56#64) st.pPoolPHi ⋆
  cell64 (stPtr + 96#64) st.pStackAssign ⋆ cell64 (stPtr + 104#64) st.pStackMm ⋆
  cell64 (stPtr + 160#64) st.pEffHi ⋆ cell64 (stPtr + 168#64) st.flags ⋆
  cell64 (stPtr + 184#64) st.poolM ⋆ cell64 (stPtr + 224#64) st.poolLen ⋆
  cell64 (stPtr + 232#64) st.sp ⋆ cell64 (stPtr + 248#64) st.leavesChecked ⋆
  pwqObbtStShield stPtr st

private abbrev pwqObbtProbHdr (probPtr : BitVec 64) (ps : BwenPwqProbStruct) : Mem 64 → Prop :=
  array64 probPtr [ps.n, ps.p, ps.pX, ps.pY, ps.pWPos, ps.pWNeg, ps.pDLo, ps.pDHi,
    ps.pLamPos, ps.pLamNeg, ps.pRho, ps.pLo, ps.pHi]

fc_unfold pwqObbtStCells
fc_unfold pwqObbtProbHdr

private theorem pwqStMem_split_obbt (stPtr : BitVec 64) (st : BwenPwqStateStruct) :
    BwenPwqStateMem stPtr st = pwqObbtStCells stPtr st st.cert.err_code := by
  unfold BwenPwqStateMem BwenPwqStateStruct.toWords BwenPwqOutStruct.toWords
    pwqObbtStCells pwqObbtStShield Shield
  simp only [List.cons_append, List.nil_append]
  let a0 := [st.cert.certified, st.cert.D_lo, st.cert.P_hi, st.cert.gap_hi]
  let a1 := [st.cert.tmp_lo, st.cert.tmp_hi]
  let a2 := [st.pPoolBeta, st.pWork2n, st.pColNormHi, st.pColNormOk]
  let a3 := [st.pClG, st.pMpMax, st.pMpCnt, st.pCjBuf, st.pDhpBuf, st.pTmpBeta]
  let a4 := [st.maxDepth, st.nComps, st.nEvents, st.stride]
  let a5 := [st.deltaMin, st.nCoeffHi, st.etaN, st.minDLo, st.curDualFit, st.curCtHi]
  change array64 stPtr (a0 ++ st.cert.err_code :: (a1 ++ st.pPoolPHi :: (a2 ++
    st.pStackAssign :: st.pStackMm :: (a3 ++ st.pEffHi :: st.flags :: st.cardK :: st.poolM ::
    (a4 ++ st.poolLen :: st.sp :: st.curPos :: st.leavesChecked :: a5))))) = _
  rw [array64_append, show BitVec.ofNat 64 (8 * a0.length) = 32#64 from rfl,
    pwq_array64_cons_off stPtr 32#64 40#64 _ _ rfl,
    pwq_array64_chunk_off stPtr 40#64 56#64 a1 _ rfl,
    pwq_array64_cons_off stPtr 56#64 64#64 _ _ rfl,
    pwq_array64_chunk_off stPtr 64#64 96#64 a2 _ rfl,
    pwq_array64_cons_off stPtr 96#64 104#64 _ _ rfl,
    pwq_array64_cons_off stPtr 104#64 112#64 _ _ rfl,
    pwq_array64_chunk_off stPtr 112#64 160#64 a3 _ rfl,
    pwq_array64_cons_off stPtr 160#64 168#64 _ _ rfl,
    pwq_array64_cons_off stPtr 168#64 176#64 _ _ rfl,
    pwq_array64_cons_off stPtr 176#64 184#64 _ _ rfl,
    pwq_array64_cons_off stPtr 184#64 192#64 _ _ rfl,
    pwq_array64_chunk_off stPtr 192#64 224#64 a4 _ rfl,
    pwq_array64_cons_off stPtr 224#64 232#64 _ _ rfl,
    pwq_array64_cons_off stPtr 232#64 240#64 _ _ rfl,
    pwq_array64_cons_off stPtr 240#64 248#64 _ _ rfl,
    pwq_array64_cons_off stPtr 248#64 256#64 _ _ rfl]
  sep_perm!

private theorem pwqStMem_join_obbt (stPtr : BitVec 64) (st : BwenPwqStateStruct)
    (errC : BitVec 64) :
    pwqObbtStCells stPtr st errC =
      BwenPwqStateMem stPtr { st with cert := { st.cert with err_code := errC } } :=
  (pwqStMem_split_obbt stPtr { st with cert := { st.cert with err_code := errC } }).symm

private def PwqObbtTightenInv (P : UnifiedProb) (ch : PwqChannels P.n) (pCutVal : Rat)
    (jLim : Nat) (hiWs : List (BitVec 64)) : Prop :=
  hiWs.length = P.p ∧
  ∀ k : Fin P.p,
    ∃ hOpt : Option Rat,
      decodeHiBound (hiWs.getD k.val 0#64) = some hOpt ∧
      pwqHiOptLe hOpt (P.hi k) ∧ hiSat hOpt 0 ∧
      (k.val < jLim →
        ∀ (lam0 : RVec P.p), (∀ t : Fin P.p, 0 ≤ lam0 t) →
        ∀ (β : RVec P.p), P.BoxFeas β → pwqL0Obj P ch lam0 β ≤ pCutVal → hiSat hOpt (β k)) ∧
      (jLim ≤ k.val → hOpt = P.hi k)

private theorem pwqObbtTightenInv_init (P : UnifiedProb) (ch : PwqChannels P.n) (pCutVal : Rat)
    {ps : BwenPwqProbStruct} {pb : PwqProbBufs} (hVal : ValidatedPwqProb ps pb P ch) :
    PwqObbtTightenInv P ch pCutVal 0 pb.hiWs := by
  refine ⟨hVal.hhiL, fun k => ⟨P.hi k, hVal.hhiDec k, ?_, (hVal.hzero k).2,
    fun h => absurd h (Nat.not_lt_zero _), fun _ => rfl⟩⟩
  cases P.hi k with | none => trivial | some _ => exact Rat.le_refl

private theorem pwqObbtTightenInv_keep {P : UnifiedProb} {ch : PwqChannels P.n} {pCutVal : Rat}
    {j : Nat} {hiWs : List (BitVec 64)} (hInv : PwqObbtTightenInv P ch pCutVal j hiWs) :
    PwqObbtTightenInv P ch pCutVal (j + 1) hiWs := by
  refine ⟨hInv.1, fun k => ?_⟩
  obtain ⟨hOpt, hdec, hle, h0, hlt, hge⟩ := hInv.2 k
  refine ⟨hOpt, hdec, hle, h0, fun hk lam0 hlam β hβ hObj => ?_,
    fun hk => hge (Nat.le_trans (Nat.le_succ j) hk)⟩
  by_cases hkj : k.val = j
  · rw [hge (Nat.le_of_eq hkj.symm)]; exact (hβ k).2
  · exact hlt (n_lt_succ_ne hk hkj) lam0 hlam β hβ hObj

private theorem pwqObbtTightenInv_set {P : UnifiedProb} {ch : PwqChannels P.n} {pCutVal : Rat}
    {j : Nat} {hiWs : List (BitVec 64)} {hiN : BitVec 64} (hj : j < P.p)
    (hInv : PwqObbtTightenInv P ch pCutVal j hiWs)
    (hhiF : f64IsFinite hiN = true) (hhiNN : 0 ≤ f64ValRat hiN)
    (hlt : fcmpLeaf .lt .d hiN (hiWs.getD j 0#64) = true)
    (hBd : ∀ (lam0 : RVec P.p), (∀ t : Fin P.p, 0 ≤ lam0 t) →
      ∀ (β : RVec P.p), P.BoxFeas β → pwqL0Obj P ch lam0 β ≤ pCutVal → β ⟨j, hj⟩ ≤ f64ValRat hiN) :
    PwqObbtTightenInv P ch pCutVal (j + 1) (hiWs.set j hiN) := by
  have hhiL := hInv.1; refine ⟨by simp [hhiL], fun k => ?_⟩
  by_cases hkj : k.val = j
  · have hkf : k = ⟨j, hj⟩ := Fin.ext hkj; subst hkf
    obtain ⟨oldOpt, hdecOld, _, _, _, hgeOld⟩ := hInv.2 ⟨j, hj⟩
    rw [hgeOld (Nat.le_refl _)] at hdecOld
    refine ⟨some (f64ValRat hiN), ?_, obbt_hiOptLe_of_lt hdecOld hhiF hlt, hhiNN,
      fun _ => hBd, fun h => absurd h (Nat.not_le_of_lt (Nat.lt_succ_self j))⟩
    rw [list_set_getD_eq _ _ _ _ _ (hhiL ▸ hj)]; simp [decodeHiBound, hhiF]
  · obtain ⟨hOpt, hdec, hle, h0, hltK, hgeK⟩ := hInv.2 k
    refine ⟨hOpt, ?_, hle, h0, fun hk => hltK (n_lt_succ_ne hk hkj),
      fun hk => hgeK (Nat.le_trans (Nat.le_succ j) hk)⟩
    rw [list_set_getD_eq _ _ _ _ _ (hhiL ▸ hj)]; simp only [hkj, ↓reduceIte]; exact hdec

private theorem pwqObbtTightenInv_finish {P : UnifiedProb} {ch : PwqChannels P.n} {pCutVal : Rat}
    {ps : BwenPwqProbStruct} {pb : PwqProbBufs} {hiWs : List (BitVec 64)}
    (hVal : ValidatedPwqProb ps pb P ch) (hInv : PwqObbtTightenInv P ch pCutVal P.p hiWs) :
    ∃ (hi' : Fin P.p → Option Rat) (hbox' : ∀ j, optBoundLe (P.lo j) (hi' j) = true),
      ValidatedPwqProb ps { pb with hiWs := hiWs } (pwqUnifiedProbWithHi P hi' hbox') ch ∧
      (∀ j : Fin P.p, pwqHiOptLe (hi' j) (P.hi j) ∧ hiSat (hi' j) 0) ∧
      ∀ (lam0 : RVec P.p), (∀ k : Fin P.p, 0 ≤ lam0 k) →
      ∀ (β : RVec P.p), P.BoxFeas β → pwqL0Obj P ch lam0 β ≤ pCutVal →
        ∀ j : Fin P.p, hiSat (hi' j) (β j) := by
  let hi' : Fin P.p → Option Rat := fun j => (decodeHiBound (hiWs.getD j.val 0#64)).getD none
  have hEx : ∀ j : Fin P.p,
      decodeHiBound (hiWs.getD j.val 0#64) = some (hi' j) ∧
      pwqHiOptLe (hi' j) (P.hi j) ∧ hiSat (hi' j) 0 ∧
      ∀ (lam0 : RVec P.p), (∀ t : Fin P.p, 0 ≤ lam0 t) →
      ∀ (β : RVec P.p), P.BoxFeas β → pwqL0Obj P ch lam0 β ≤ pCutVal → hiSat (hi' j) (β j) := by
    intro j; obtain ⟨hOpt, hdec, hle, h0, hlt, _⟩ := hInv.2 j
    have heq : hi' j = hOpt := by dsimp only [hi']; rw [hdec]; rfl
    rw [heq]; exact ⟨hdec, hle, h0, hlt j.isLt⟩
  have hbox' : ∀ j : Fin P.p, optBoundLe (P.lo j) (hi' j) = true := fun j => by
    have hlo0 := (hVal.hzero j).1; have hhi0 := (hEx j).2.2.1
    cases hl : P.lo j <;> cases hh : hi' j <;>
      simp only [optBoundLe, decide_eq_true_eq, loSat, hiSat, hl, hh] at hlo0 hhi0 ⊢
    exact Rat.le_trans hlo0 hhi0
  refine ⟨hi', hbox', ?_, fun j => ⟨(hEx j).2.1, (hEx j).2.2.1⟩,
    fun lam0 hlam β hβ hO j => (hEx j).2.2.2 lam0 hlam β hβ hO⟩
  exact
    { hn := hVal.hn, hp := hVal.hp, hPng := hVal.hPng, hPkind := hVal.hPkind,
      hPgWeight := hVal.hPgWeight, hn1 := hVal.hn1, hnM := hVal.hnM, hp1 := hVal.hp1,
      hpM := hVal.hpM, hxL := hVal.hxL, hyL := hVal.hyL, hwPosL := hVal.hwPosL,
      hwNegL := hVal.hwNegL, hdLoL := hVal.hdLoL, hdHiL := hVal.hdHiL, hlpL := hVal.hlpL,
      hlnL := hVal.hlnL, hrhoL := hVal.hrhoL, hloL := hVal.hloL, hhiL := hInv.1,
      hxVal := hVal.hxVal, hyFin := hVal.hyFin, hwPosFin := hVal.hwPosFin,
      hwNegFin := hVal.hwNegFin, hdLoDec := hVal.hdLoDec, hdHiDec := hVal.hdHiDec,
      hChValid := hVal.hChValid, hlpFin := hVal.hlpFin, hlnFin := hVal.hlnFin,
      hrhoFin := hVal.hrhoFin, hloDec := hVal.hloDec, hhiDec := fun j => (hEx j).1,
      hzero := fun j => ⟨(hVal.hzero j).1, (hEx j).2.2.1⟩ }

private c0_subexpr! pwqObbtLoop2Sub from pwq1_step_obbt_body at [to_loop 2]
private c0_subexpr! pwqObbtLoop3Sub from pwq1_step_obbt_body at [to_loop 3]
private c0_subexpr! pwqObbtLoop4Sub from pwq1_step_obbt_body at [to_loop 4]
private c0_subexpr! pwqObbtInnerSub from pwqObbtLoop4Sub at
  [body 0, to_jnz 1, jnzT, to_group 1, entry]

/-! ## 2. Sub-WPs for Inner Loop, Loops 4, 3, 2 and Main Entry (`pwq1_step_obbt_wp`) -/

private theorem pwq_obbt_inner_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (hAddLo : Γ.Has "f64_add_lo" f64AddLoSpec)
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hMulLo : Γ.Has "f64_mul_lo" f64MulLoNoPInfSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiNoNInfSpec)
    {probPtr jBV xjPtr : BitVec 64} {ps : BwenPwqProbStruct} {pb : PwqProbBufs}
    {P : UnifiedProb} {ch : PwqChannels P.n} {xCol : List (BitVec 64)}
    {Rinner : Mem 64 → Prop} {mJ : Mem 64}
    {J : Cont [i64, f64, f64, f64, .bool]}
    (hVal : ValidatedPwqProb ps pb P ch) (hjLt : jBV.toNat < P.p)
    (hxColL : xCol.length = P.n)
    (hxColGet : ∀ {i : Nat}, i < P.n →
      xCol.getD i 0#64 = pb.xWs.getD (jBV.toNat * P.n + i) 0#64)
    (hXAll : ∀ (i : Fin P.n) (j : Fin P.p),
      f64IsFinite (pb.xWs.getD (j.val * P.n + i.val) 0#64) = true ∧ 0 ≤ P.X i j)
    (hmIn : (pwqObbtProbHdr probPtr ps ⋆ array64 xjPtr xCol ⋆
      array64 ps.pY pb.yWs ⋆ array64 ps.pWNeg pb.wNegWs ⋆ Rinner) mJ)
    (hPost : ∀ (iOut aLo aHi bHi : BitVec 64) (okB : Bool),
      (okB = true →
        f64IsFinite aLo = true ∧ f64IsFinite aHi = true ∧ f64IsFinite bHi = true ∧
        f64ValRat aLo ≤ finSum (fun i : Fin P.n => ch.wNeg i * ratSq (P.X i ⟨jBV.toNat, hjLt⟩)) ∧
        finSum (fun i : Fin P.n => ch.wNeg i * ratSq (P.X i ⟨jBV.toNat, hjLt⟩)) ≤ f64ValRat aHi ∧
        finSum (fun i : Fin P.n => ch.wNeg i * P.X i ⟨jBV.toNat, hjLt⟩ * P.y i) ≤ f64ValRat bHi) →
      J (iOut, aLo, aHi, bHi, okB, ()) mJ) :
    wp Γ Q X (pwqObbtInnerSub probPtr ps.n xjPtr (J, ())) mJ := by
  unfold pwqObbtInnerSub
  have hnEq := hVal.hn; have hwNegL := hVal.hwNegL; have hyL := hVal.hyL
  let jF : Fin P.p := ⟨jBV.toNat, hjLt⟩
  let fA : Fin P.n → Rat := fun i => ch.wNeg i * ratSq (P.X i jF)
  let fB : Fin P.n → Rat := fun i => ch.wNeg i * P.X i jF * P.y i
  refine wp_loop_inv_same (ts := [i64, f64, f64, f64])
    (fun (iBV, aLo, aHi, bHi, ()) => iBV.toNat ≤ P.n ∧
      f64IsFinite aLo = true ∧ f64IsFinite aHi = true ∧ f64IsFinite bHi = true ∧
      f64ValRat aLo ≤ rangeSum 0 iBV.toNat fA ∧
      rangeSum 0 iBV.toNat fA ≤ f64ValRat aHi ∧
      rangeSum 0 iBV.toNat fB ≤ f64ValRat bHi)
    (fun (iBV, _, _, _, ()) => P.n - iBV.toNat)
    ?_ ?_
  · intro _ _; sym => fsteps; tactic =>
      refine ⟨Nat.zero_le _, f64IsFinite_zero, f64IsFinite_zero, f64IsFinite_zero, ?_, ?_, ?_⟩
      · rw [show (0 : BitVec 64).toNat = 0 from rfl, rangeSum_zero]
        change f64ValRat 0#64 ≤ 0; rw [f64ValRat_zero]; rfl
      · rw [show (0 : BitVec 64).toNat = 0 from rfl, rangeSum_zero]
        change 0 ≤ f64ValRat 0#64; rw [f64ValRat_zero]; rfl
      · rw [show (0 : BitVec 64).toNat = 0 from rfl, rangeSum_zero]
        change 0 ≤ f64ValRat 0#64; rw [f64ValRat_zero]; rfl
  intro _ ⟨iBV, aLo, aHi, bHi, ⟨⟩⟩ ⟨hiLe, haLF0, haHF0, hbHF0, haLoP, haHiP, hbHiP⟩ _
  sym =>
    fstep; fstep
    · -- `i < n` body
      ftactic =>
        have hiLt : iBV.toNat < P.n := by
          rw [← hnEq]; first | assumption | exact Nat.lt_of_not_ge (by assumption)
        have hi1 := bv_inc iBV hiLt hVal.hnM rfl
        let iF : Fin P.n := ⟨iBV.toNat, hiLt⟩
        have hwnE := getElem_eq_getD pb.wNegWs 0#64 (hwNegL ▸ hiLt) rfl
        have hyE := getElem_eq_getD pb.yWs 0#64 (hyL ▸ hiLt) rfl
        have hxE : xCol[iBV.toNat]'(hxColL ▸ hiLt) =
            pb.xWs.getD (jBV.toNat * P.n + iBV.toNat) 0#64 := by
          rw [getElem_eq_getD xCol 0#64 (hxColL ▸ hiLt) rfl]; exact hxColGet hiLt
        have hwnF := (hVal.hwNegFin iF).1
        have hxF := (hXAll iF jF).1
        have hyF := (hVal.hyFin iF).1
        have hSkipTerm :
            (fcmpLeaf .gt .d (pb.wNegWs[iBV.toNat]'(hwNegL ▸ hiLt)) 0 = false ∨
             fcmpLeaf .gt .d (xCol[iBV.toNat]'(hxColL ▸ hiLt)) 0 = false) →
            fA iF = 0 ∧ fB iF = 0 := fun hnf => by
          have hz : ch.wNeg iF = 0 ∨ P.X iF jF = 0 := by
            rcases hnf with h1 | h2
            · left; rw [hwnE] at h1
              have hle : ch.wNeg iF ≤ 0 := Rat.not_lt.mp fun hgt => by
                rw [(hVal.hwNegFin iF).2.1.symm] at hgt
                have hgtT := (fcmpLeaf_gt_zero_iff hwnF).mpr hgt
                dsimp only [iF] at hgtT
                have h1' : fcmpLeaf .gt .d (pb.wNegWs.getD iBV.toNat 0#64) 0#64 = false := h1
                rw [hgtT] at h1'; cases h1'
              exact Rat.le_antisymm hle (hVal.hwNegFin iF).2.2
            · right; rw [hxE] at h2
              have hle : P.X iF jF ≤ 0 := Rat.not_lt.mp fun hgt => by
                rw [← hVal.hxVal iF jF hxF] at hgt
                have hgtT := (fcmpLeaf_gt_zero_iff hxF).mpr hgt
                dsimp only [iF, jF] at hgtT
                have h2' : fcmpLeaf .gt .d
                    (pb.xWs.getD (jBV.toNat * P.n + iBV.toNat) 0#64) 0#64 = false := h2
                rw [hgtT] at h2'; cases h2'
              exact Rat.le_antisymm hle (hXAll iF jF).2
          rcases hz with hw0 | hx0
          · exact ⟨by dsimp only [fA]; rw [hw0, Rat.zero_mul],
                   by dsimp only [fB]; rw [hw0, Rat.zero_mul, Rat.zero_mul]⟩
          · exact ⟨by dsimp only [fA]; rw [hx0]; unfold ratSq; rw [Rat.zero_mul, Rat.mul_zero],
                   by dsimp only [fB]; rw [hx0, Rat.mul_zero, Rat.zero_mul]⟩
        sym =>
          fsteps_nogrp
          fstep
          ftactic =>
            have hJnext : ∀ (aL' aH' bH' : BitVec 64) (ok' : Bool),
                (f64IsFinite aL' = true ∧ f64IsFinite aH' = true ∧ f64IsFinite bH' = true ∧
                  f64ValRat aL' ≤ rangeSum 0 (iBV.toNat + 1) fA ∧
                  rangeSum 0 (iBV.toNat + 1) fA ≤ f64ValRat aH' ∧
                  rangeSum 0 (iBV.toNat + 1) fB ≤ f64ValRat bH') →
                J (aL', aH', bH', ok', ()) mJ := fun aL' aH' bH' ok' hOk' => by
              apply hJ (aL', aH', bH', ok', ()) mJ
              sym =>
                fsteps_nogrp
                · tactic => rw [hi1]; exact n_sub_lt hiLt
                · tactic => rw [hi1]; exact ⟨hiLt, hOk'⟩
            clear hJ
            sym =>
              fsteps_nogrp
              · -- `wn > 0 && xij > 0`
                fcall hMulLo; rename_i x2Lo hx2Lo _
                fcall hMulHi; rename_i x2Hi hx2Hi _
                fcall hMulLo; rename_i wx2Lo hwx2Lo _
                fcall hAddLo; rename_i aLo' haLo'
                fcall hMulHi; rename_i wx2Hi hwx2Hi _
                fcall hAddHi; rename_i aHi' haHi'
                fcall hMulLo; rename_i wxLo hwxLo _
                fcall hMulHi; rename_i wxHi hwxHi _
                fsteps_nogrp
                ftactic =>
                  refine wp_join_same_eb (ts := [f64])
                    (fun (termHi, ()) => f64IsFinite termHi = true → fB iF ≤ f64ValRat termHi)
                    ?_ ?_
                  · intro _ _
                    sym =>
                      fsteps_nogrp
                      · fcall hMulHi; rename_i tH htH _
                        fsteps_nogrp; tactic =>
                          intro htF; obtain ⟨hwxF, _, htLe⟩ := htH htF
                          obtain ⟨_, _, hwxGe⟩ := hwxHi hwxF
                          have hyNN : 0 ≤ P.y iF := by
                            rw [← (hVal.hyFin iF).2]
                            exact (fcmpLeaf_ge_zero_iff hyF).mp (by rw [← hyE]; assumption)
                          rw [hwnE, (hVal.hwNegFin iF).2.1, hxE, hVal.hxVal iF jF hxF] at hwxGe
                          rw [hyE, (hVal.hyFin iF).2] at htLe
                          exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right hwxGe hyNN) htLe
                      · fcall hMulHi; rename_i tH htH _
                        fsteps_nogrp; tactic =>
                          intro htF; obtain ⟨hwxF, _, htLe⟩ := htH htF
                          obtain ⟨_, _, hwxLe⟩ := hwxLo hwxF
                          have hyLe : P.y iF ≤ 0 := Rat.not_lt.mp fun hgt => by
                            have hge := (fcmpLeaf_ge_zero_iff hyF).mpr
                              (by rw [(hVal.hyFin iF).2]; exact Rat.le_of_lt hgt)
                            rw [← hyE] at hge
                            have hyF' : fcmpLeaf .ge .d
                                (pb.yWs[iBV.toNat]'(hyL ▸ hiLt)) 0#64 = false := by assumption
                            rw [hyF'] at hge; cases hge
                          rw [hwnE, (hVal.hwNegFin iF).2.1, hxE, hVal.hxVal iF jF hxF] at hwxLe
                          rw [hyE, (hVal.hyFin iF).2] at htLe
                          have hneg : 0 ≤ -P.y iF := by
                            have := Rat.neg_le_neg hyLe; rwa [Rat.neg_zero] at this
                          have hm := Rat.mul_le_mul_of_nonneg_right hwxLe hneg
                          rw [Rat.mul_neg, Rat.mul_neg] at hm
                          have hflip := Rat.neg_le_neg hm
                          rw [Rat.neg_neg, Rat.neg_neg] at hflip
                          exact Rat.le_trans hflip htLe
                  intro _ ⟨termHi, ⟨⟩⟩ hTermB
                  sym =>
                    fcall hAddHi; rename_i bHi' hbHi'
                    fsteps_nogrp
                    all_goals tactic =>
                      first
                      | (intro h; cases h)
                      | (have haLF : f64IsFinite aLo' = true :=
                           (f64IsFinite_iff_expMask aLo').mpr (by assumption)
                         have haHF : f64IsFinite aHi' = true :=
                           (f64IsFinite_iff_expMask aHi').mpr (by assumption)
                         have hbHF : f64IsFinite bHi' = true :=
                           (f64IsFinite_iff_expMask bHi').mpr (by assumption)
                         obtain ⟨_, hwx2LF, haLLe⟩ := haLo' haLF
                         obtain ⟨_, hx2LF, hwx2LLe⟩ := hwx2Lo hwx2LF
                         obtain ⟨_, _, hx2LLe⟩ := hx2Lo hx2LF
                         obtain ⟨_, hwx2HF, haHGe⟩ := haHi' haHF
                         obtain ⟨_, hx2HF, hwx2HGe⟩ := hwx2Hi hwx2HF
                         obtain ⟨_, _, hx2HGe⟩ := hx2Hi hx2HF
                         obtain ⟨_, htermF, hbHGe⟩ := hbHi' hbHF
                         rw [hwnE, (hVal.hwNegFin iF).2.1] at hwx2LLe hwx2HGe
                         rw [hxE, hVal.hxVal iF jF hxF] at hx2LLe hx2HGe
                         have hA_lo : f64ValRat wx2Lo ≤ fA iF :=
                           Rat.le_trans hwx2LLe
                             (Rat.mul_le_mul_of_nonneg_left hx2LLe (hVal.hwNegFin iF).2.2)
                         have hA_hi : fA iF ≤ f64ValRat wx2Hi :=
                           Rat.le_trans
                             (Rat.mul_le_mul_of_nonneg_left hx2HGe (hVal.hwNegFin iF).2.2)
                             hwx2HGe
                         refine ⟨haLF, haHF, hbHF, ?_, ?_, ?_⟩
                         · rw [rangeSum_step hiLt fA]
                           exact Rat.le_trans haLLe (r_add_le haLoP hA_lo)
                         · rw [rangeSum_step hiLt fA]
                           exact Rat.le_trans (r_add_le haHiP hA_hi) haHGe
                         · rw [rangeSum_step hiLt fB]
                           exact Rat.le_trans (r_add_le hbHiP (hTermB htermF)) hbHGe)
              · tactic =>
                  have ⟨hzA, hzB⟩ := hSkipTerm (Or.inr (by assumption))
                  refine ⟨haLF0, haHF0, hbHF0, ?_, ?_, ?_⟩
                  · rw [rangeSum_step hiLt fA, hzA, Rat.add_zero]; exact haLoP
                  · rw [rangeSum_step hiLt fA, hzA, Rat.add_zero]; exact haHiP
                  · rw [rangeSum_step hiLt fB, hzB, Rat.add_zero]; exact hbHiP
              · tactic =>
                  have ⟨hzA, hzB⟩ := hSkipTerm (Or.inl (by assumption))
                  refine ⟨haLF0, haHF0, hbHF0, ?_, ?_, ?_⟩
                  · rw [rangeSum_step hiLt fA, hzA, Rat.add_zero]; exact haLoP
                  · rw [rangeSum_step hiLt fA, hzA, Rat.add_zero]; exact haHiP
                  · rw [rangeSum_step hiLt fB, hzB, Rat.add_zero]; exact hbHiP
    · -- `i == n` exit
      fsteps_nogrp
      tactic =>
        have hiEq : iBV.toNat = P.n := Nat.le_antisymm hiLe
          (by rw [← hnEq]; first | assumption | exact Nat.le_of_not_lt (by assumption))
        exact fun _ =>
          ⟨haLF0, haHF0, hbHF0, by rwa [hiEq, rangeSum_all] at haLoP,
           by rwa [hiEq, rangeSum_all] at haHiP, by rwa [hiEq, rangeSum_all] at hbHiP⟩

private theorem pwq_obbt_loop4_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (hAddLo : Γ.Has "f64_add_lo" f64AddLoSpec)
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hMulLo : Γ.Has "f64_mul_lo" f64MulLoNoPInfSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiNoNInfSpec)
    (hDivHi : Γ.Has "f64_div_hi" f64DivHiSpec)
    (hSqrtHi : Γ.Has "f64_sqrt_hi" f64SqrtHiSpec)
    {probPtr stPtr iInit pCutB twoPB rHiB : BitVec 64}
    {ps : BwenPwqProbStruct} {pb : PwqProbBufs} {P : UnifiedProb} {ch : PwqChannels P.n}
    {st0 : BwenPwqStateStruct} {sb0 : PwqBufs} {RprobSh RsbSh R : Mem 64 → Prop} {mem : Mem 64}
    (hVal : ValidatedPwqProb ps pb P ch)
    (hObbt : pwq1HasObbt st0.flags = true) (_hEffEq : ps.pHi = st0.pEffHi)
    (hsp1 : st0.sp = 1#64) (hlc0 : st0.leavesChecked = 0#64) (hplM : st0.poolLen = st0.poolM)
    (hRootA : ∀ j : Fin P.p, sb0.stackAssignBs.getD j.val 0#8 = 0#8)
    (hRootM : sb0.stackMmWs.getD 0 0#64 = 0#64)
    (hLo0 : ∀ j : Fin P.p, P.lo j = some 0)
    (hUnbNeg : ∀ i : Fin P.n, 0 < ch.wNeg i → ch.dLo i = none)
    (hXAll : ∀ (i : Fin P.n) (j : Fin P.p),
      f64IsFinite (pb.xWs.getD (j.val * P.n + i.val) 0#64) = true ∧ 0 ≤ P.X i j)
    (hpCutEq : pCutB = sb0.poolPHiWs.getD (st0.poolM.toNat - 1) 0#64)
    (hpCutNN : 0 ≤ f64ValRat pCutB)
    (hrHiF : f64IsFinite rHiB = true) (hrHiNN : 0 ≤ f64ValRat rHiB)
    (htwoP : 2 * f64ValRat pCutB ≤ f64ValRat twoPB)
    (hrSq : f64ValRat twoPB ≤ ratSq (f64ValRat rHiB))
    (hmU : (pwqObbtProbHdr probPtr ps ⋆ array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
      array64 ps.pWNeg pb.wNegWs ⋆ array64 ps.pDLo pb.dLoWs ⋆ array64 ps.pLo pb.loWs ⋆
      array64 st0.pEffHi pb.hiWs ⋆ RprobSh ⋆
      pwqObbtStCells stPtr st0 st0.cert.err_code ⋆ array64 st0.pPoolPHi sb0.poolPHiWs ⋆
      array (t := i8) st0.pStackAssign sb0.stackAssignBs ⋆ array64 st0.pStackMm sb0.stackMmWs ⋆
      RsbSh ⋆ R) mem)
    (hPack : ∀ (errC : BitVec 64) (hiWs : List (BitVec 64)) (m' : Mem 64),
      (pwqObbtProbHdr probPtr ps ⋆ array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
        array64 ps.pWNeg pb.wNegWs ⋆ array64 ps.pDLo pb.dLoWs ⋆ array64 ps.pLo pb.loWs ⋆
        array64 st0.pEffHi hiWs ⋆ RprobSh ⋆
        pwqObbtStCells stPtr st0 errC ⋆ array64 st0.pPoolPHi sb0.poolPHiWs ⋆
        array (t := i8) st0.pStackAssign sb0.stackAssignBs ⋆ array64 st0.pStackMm sb0.stackMmWs ⋆
        RsbSh ⋆ R) m' →
      (PwqProbMem probPtr ps { pb with hiWs := hiWs } ⋆
        PwqStateMem stPtr { st0 with cert := { st0.cert with err_code := errC } } sb0 ⋆ R) m')
    (hQ : ∀ (ok : Bool) (pb' : PwqProbBufs) (st' : BwenPwqStateStruct) (m' : Mem 64),
      PwqPtEq st' st0 → st'.poolLen = st0.poolLen → st'.sp = st0.sp → st'.curPos = st0.curPos →
      st'.leavesChecked = st0.leavesChecked → st'.minDLo = st0.minDLo →
      st'.curDualFit = st0.curDualFit → st'.curCtHi = st0.curCtHi →
      pb'.xWs = pb.xWs → pb'.yWs = pb.yWs → pb'.wPosWs = pb.wPosWs → pb'.wNegWs = pb.wNegWs →
      pb'.dLoWs = pb.dLoWs → pb'.dHiWs = pb.dHiWs → pb'.lpWs = pb.lpWs → pb'.lnWs = pb.lnWs →
      pb'.rhoWs = pb.rhoWs → pb'.loWs = pb.loWs → pb'.hiWs.length = P.p →
      (pwq1HasObbt st0.flags = false → pb'.hiWs = pb.hiWs) →
      (PwqProbMem probPtr ps pb' ⋆ PwqStateMem stPtr st' sb0 ⋆ R) m' →
      (ok = true →
        pwq1HasObbt st0.flags = true ∧
        st0.sp = 1#64 ∧ st0.leavesChecked = 0#64 ∧ st0.poolLen = st0.poolM ∧
        (∀ j : Fin P.p, sb0.stackAssignBs.getD j.val 0#8 = 0#8) ∧
        sb0.stackMmWs.getD 0 0#64 = 0#64 ∧
        ∃ (hi' : Fin P.p → Option Rat) (hbox' : ∀ j, optBoundLe (P.lo j) (hi' j) = true),
          ValidatedPwqProb ps pb' (pwqUnifiedProbWithHi P hi' hbox') ch ∧
          (∀ j : Fin P.p, pwqHiOptLe (hi' j) (P.hi j) ∧ hiSat (hi' j) 0) ∧
          ∀ (lam0 : RVec P.p), (∀ k : Fin P.p, 0 ≤ lam0 k) →
          ∀ (β : RVec P.p), P.BoxFeas β →
            pwqL0Obj P ch lam0 β ≤ f64ValRat (sb0.poolPHiWs.getD (st0.poolM.toNat - 1) 0#64) →
            ∀ j : Fin P.p, hiSat (hi' j) (β j)) →
      Q (ok, ()) m') :
    wp Γ Q X (pwqObbtLoop4Sub probPtr stPtr ps.n ps.p iInit rHiB) mem := by
  unfold pwqObbtLoop4Sub
  have hnEq := hVal.hn; have hpEq := hVal.hp
  have hwNegL := hVal.hwNegL; have hyL := hVal.hyL
  let pCutVal := f64ValRat pCutB
  refine wp_loop_inv (ts := [i64, i64])
    (fun (jBV, _, ()) mJ =>
      ∃ hiWsJ : List (BitVec 64),
        (pwqObbtProbHdr probPtr ps ⋆ array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
          array64 ps.pWNeg pb.wNegWs ⋆ array64 ps.pDLo pb.dLoWs ⋆ array64 ps.pLo pb.loWs ⋆
          array64 st0.pEffHi hiWsJ ⋆ RprobSh ⋆
          pwqObbtStCells stPtr st0 st0.cert.err_code ⋆ array64 st0.pPoolPHi sb0.poolPHiWs ⋆
          array (t := i8) st0.pStackAssign sb0.stackAssignBs ⋆ array64 st0.pStackMm sb0.stackMmWs ⋆
          RsbSh ⋆ R) mJ ∧
        jBV.toNat ≤ P.p ∧ PwqObbtTightenInv P ch pCutVal jBV.toNat hiWsJ)
    (fun (jBV, _, ()) _ => P.p - jBV.toNat)
    ?_ ?_
  · intro _ _; sym => fsteps; tactic =>
      exact ⟨pb.hiWs, hmU, Nat.zero_le _, pwqObbtTightenInv_init P ch pCutVal hVal⟩
  intro J4 ⟨jBV, _iCarry, ⟨⟩⟩ mJ ⟨hiWsJ, hmJ, hjLe, hTightJ⟩ ih4
  have hhiLJ : hiWsJ.length = P.p := hTightJ.1
  sym =>
    fstep; fstep
    · -- `j < p` body
      ftactic =>
        have hjLt : jBV.toNat < P.p := by
          rw [← hpEq]; first | assumption | exact Nat.lt_of_not_ge (by assumption)
        have hj1 := bv_inc jBV hjLt hVal.hpM rfl
        let jF : Fin P.p := ⟨jBV.toNat, hjLt⟩
        let fA : Fin P.n → Rat := fun i => ch.wNeg i * ratSq (P.X i jF)
        let fB : Fin P.n → Rat := fun i => ch.wNeg i * P.X i jF * P.y i
        have hColSp := pwq_array64_col_split (base := ps.pX) hVal.hxL hjLt hnEq hVal.hnM hVal.hpM
        let xCol := (pb.xWs.drop (jBV.toNat * P.n)).take P.n
        have hxColL : xCol.length = P.n := pwq_col_take_len hVal.hxL hjLt
        let RcolSh : Mem 64 → Prop := Shield (array64 ps.pX (pb.xWs.take (jBV.toNat * P.n)) ⋆
          array64 (ps.pX + BitVec.ofNat 64 (8 * (jBV.toNat * P.n + P.n)))
            (pb.xWs.drop (jBV.toNat * P.n + P.n)) ⋆
          array64 ps.pDLo pb.dLoWs ⋆ array64 ps.pLo pb.loWs ⋆ RprobSh ⋆
          array64 st0.pPoolPHi sb0.poolPHiWs ⋆ array (t := i8) st0.pStackAssign sb0.stackAssignBs ⋆
          array64 st0.pStackMm sb0.stackMmWs ⋆ RsbSh ⋆ R)
        have hmCol : (pwqObbtProbHdr probPtr ps ⋆ array64 (ps.pX + jBV * ps.n * 8#64) xCol ⋆
            array64 ps.pY pb.yWs ⋆ array64 ps.pWNeg pb.wNegWs ⋆ array64 st0.pEffHi hiWsJ ⋆
            pwqObbtStCells stPtr st0 st0.cert.err_code ⋆ RcolSh) mJ := by
          dsimp only [RcolSh, xCol]; unfold Shield; rw [hColSp] at hmJ; fperm hmJ
        have hRejoinCol : ∀ (hiWs' : List (BitVec 64)) (m' : Mem 64),
            (pwqObbtProbHdr probPtr ps ⋆ array64 (ps.pX + jBV * ps.n * 8#64) xCol ⋆
              array64 ps.pY pb.yWs ⋆ array64 ps.pWNeg pb.wNegWs ⋆ array64 st0.pEffHi hiWs' ⋆
              pwqObbtStCells stPtr st0 st0.cert.err_code ⋆ RcolSh) m' →
            (pwqObbtProbHdr probPtr ps ⋆ array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
              array64 ps.pWNeg pb.wNegWs ⋆ array64 ps.pDLo pb.dLoWs ⋆ array64 ps.pLo pb.loWs ⋆
              array64 st0.pEffHi hiWs' ⋆ RprobSh ⋆
              pwqObbtStCells stPtr st0 st0.cert.err_code ⋆ array64 st0.pPoolPHi sb0.poolPHiWs ⋆
              array (t := i8) st0.pStackAssign sb0.stackAssignBs ⋆
              array64 st0.pStackMm sb0.stackMmWs ⋆
              RsbSh ⋆ R) m' := by
          intro hiWs' m' hm'; rw [hColSp]; dsimp only [RcolSh, xCol] at hm'
          unfold Shield at hm'; fperm hm'
        clear hmJ
        sym =>
          fsteps_nogrp
          fstep
          ftactic =>
            -- Post-inner-loop continuation (shared by normal loop exit and `break`!)
            have hPostInner : ∀ (iOut aLo aHi bHi : BitVec 64) (okB : Bool),
                (okB = true →
                  f64IsFinite aLo = true ∧ f64IsFinite aHi = true ∧ f64IsFinite bHi = true ∧
                  f64ValRat aLo ≤ finSum fA ∧ finSum fA ≤ f64ValRat aHi ∧
                  finSum fB ≤ f64ValRat bHi) →
                J (iOut, aLo, aHi, bHi, okB, ()) mJ := fun iOut aLo aHi bHi okB hOk => by
              apply hJ (iOut, aLo, aHi, bHi, okB, ()) mJ
              have hStepNext : ∀ (hiWs' : List (BitVec 64)) (m' : Mem 64),
                  (pwqObbtProbHdr probPtr ps ⋆ array64 (ps.pX + jBV * ps.n * 8#64) xCol ⋆
                    array64 ps.pY pb.yWs ⋆ array64 ps.pWNeg pb.wNegWs ⋆
                    array64 st0.pEffHi hiWs' ⋆ pwqObbtStCells stPtr st0 st0.cert.err_code ⋆
                    RcolSh) m' →
                  PwqObbtTightenInv P ch pCutVal (jBV.toNat + 1) hiWs' →
                  J4 (jBV + 1, iOut, ()) m' := fun hiWs' m' hm' hT' =>
                ih4 (jBV + 1, iOut, ()) m' (by dsimp only; rw [hj1]; exact n_sub_lt hjLt)
                  ⟨hiWs', hRejoinCol hiWs' m' hm', hj1.symm ▸ hjLt, hj1.symm ▸ hT'⟩
              sym =>
                fstep
                ftactic =>
                  have hJend : ∀ (hiWs' : List (BitVec 64)) (m' : Mem 64),
                      (pwqObbtProbHdr probPtr ps ⋆ array64 (ps.pX + jBV * ps.n * 8#64) xCol ⋆
                        array64 ps.pY pb.yWs ⋆ array64 ps.pWNeg pb.wNegWs ⋆
                        array64 st0.pEffHi hiWs' ⋆ pwqObbtStCells stPtr st0 st0.cert.err_code ⋆
                        RcolSh) m' →
                      PwqObbtTightenInv P ch pCutVal (jBV.toNat + 1) hiWs' →
                      J () m' := fun hiWs' m' hm' hT' => by
                    apply hJ () m'; sym => fsteps_nogrp; tactic => exact hStepNext hiWs' m' hm' hT'
                  have hJkeep : J () mJ :=
                    hJend hiWsJ mJ hmCol (pwqObbtTightenInv_keep hTightJ)
                  clear hJ
                  sym =>
                    fsteps_nogrp
                    · fcall hSqrtHi; rename_i saHi hsaHi
                      fcall hMulHi; rename_i radHi hradHi _
                      fcall hAddHi; rename_i numB hnumB
                      fstep
                      ftactic =>
                        have hJ2 : ∀ (hiWs' : List (BitVec 64)) (m' : Mem 64),
                            (pwqObbtProbHdr probPtr ps ⋆ array64 (ps.pX + jBV * ps.n * 8#64) xCol ⋆
                              array64 ps.pY pb.yWs ⋆ array64 ps.pWNeg pb.wNegWs ⋆
                              array64 st0.pEffHi hiWs' ⋆
                              pwqObbtStCells stPtr st0 st0.cert.err_code ⋆
                              RcolSh) m' →
                            PwqObbtTightenInv P ch pCutVal (jBV.toNat + 1) hiWs' →
                            J () m' := fun hiWs' m' hm' hT' => by
                          apply hJ () m'; sym => fsteps_nogrp; tactic =>
                            exact hJend hiWs' m' hm' hT'
                        have hJ2keep : J () mJ :=
                          hJ2 hiWsJ mJ hmCol (pwqObbtTightenInv_keep hTightJ)
                        clear hJ
                        sym =>
                          fsteps_nogrp
                          · fcall hDivHi; rename_i hiNB hdivB
                            fstep
                            ftactic =>
                              have hJ3upd : ∀ (m' : Mem 64),
                                  (pwqObbtProbHdr probPtr ps ⋆
                                    array64 (ps.pX + jBV * ps.n * 8#64) xCol ⋆
                                    array64 ps.pY pb.yWs ⋆ array64 ps.pWNeg pb.wNegWs ⋆
                                    array64 st0.pEffHi (hiWsJ.set jBV.toNat hiNB) ⋆
                                    pwqObbtStCells stPtr st0 st0.cert.err_code ⋆ RcolSh) m' →
                                  PwqObbtTightenInv P ch pCutVal (jBV.toNat + 1)
                                    (hiWsJ.set jBV.toNat hiNB) →
                                  J () m' := fun m' hm' hT' => by
                                apply hJ () m'; sym => fsteps_nogrp; tactic =>
                                  exact hJ2 (hiWsJ.set jBV.toNat hiNB) m' hm' hT'
                              have hJ3keep : J () mJ := by
                                apply hJ () mJ; sym => fsteps_nogrp; tactic => exact hJ2keep
                              clear hJ
                              sym =>
                                fsteps_nogrp
                                all_goals tactic =>
                                  first
                                  | exact hJ3keep
                                  | (have ⟨haLoF, _, _, haLoBd, haHiBd, hbHiBd⟩ :=
                                       hOk (by assumption)
                                     have hnumF : f64IsFinite numB = true :=
                                       (f64IsFinite_iff_expMask numB).mpr (by assumption)
                                     have hhiNF : f64IsFinite hiNB = true :=
                                       (f64IsFinite_iff_expMask hiNB).mpr (by assumption)
                                     have hhiNNN : 0 ≤ f64ValRat hiNB :=
                                       (fcmpLeaf_ge_zero_iff hhiNF).mp (by assumption)
                                     have haLoPos : 0 < f64ValRat aLo :=
                                       f64_pos_of_gt_1e18 haLoF (by assumption)
                                     have hhiLtRaw : fcmpLeaf .lt .d hiNB
                                         (hiWsJ.getD jBV.toNat 0#64) = true := by
                                       rw [← getElem_eq_getD hiWsJ 0#64 (hTightJ.1 ▸ hjLt) rfl]
                                       assumption
                                     refine hJ3upd _ (by framecalc) ?_
                                     refine pwqObbtTightenInv_set hjLt hTightJ hhiNF hhiNNN
                                       hhiLtRaw fun lam0 hlam β hβ hObj => ?_
                                     exact pwq_obbt_coord_bound ⟨hVal.hChValid, hUnbNeg, hlam,
                                       fun i k => (hXAll i k).2⟩ hLo0 hpCutNN hrHiF hrHiNN htwoP
                                       hrSq haLoPos haLoBd haHiBd hbHiBd hnumF hhiNF hsaHi hradHi
                                       hnumB hdivB hβ hObj)
                          · tactic => exact hJ2keep
                          · tactic => exact hJ2keep
                    · tactic => exact hJkeep
                    · tactic => exact hJkeep
            clear hJ
            have hmIn : (pwqObbtProbHdr probPtr ps ⋆ array64 (ps.pX + jBV * ps.n * 8#64) xCol ⋆
                array64 ps.pY pb.yWs ⋆ array64 ps.pWNeg pb.wNegWs ⋆
                (array64 st0.pEffHi hiWsJ ⋆ pwqObbtStCells stPtr st0 st0.cert.err_code ⋆
                  RcolSh)) mJ := by fperm hmCol
            fsplit_wp (pwq_obbt_inner_wp hAddLo hAddHi hMulLo hMulHi hVal hjLt hxColL
              (fun {i} hi => pwq_col_take_getD hi) hXAll hmIn hPostInner)
    · -- `j == p` exit -> return true!
      fsteps_nogrp
      tactic =>
        have hjEq : jBV.toNat = P.p := Nat.le_antisymm hjLe
          (by rw [← hVal.hp]; first | assumption | exact Nat.le_of_not_lt (by assumption))
        rw [hjEq] at hTightJ
        exact hQ true { pb with hiWs := hiWsJ } st0 mJ (pwqPtEq_refl st0)
          rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hTightJ.1
          (fun hf => by rw [hObbt] at hf; cases hf) (hPack st0.cert.err_code hiWsJ mJ hmJ)
          fun _ => ⟨hObbt, hsp1, hlc0, hplM, hRootA, hRootM, by
            rw [← hpCutEq]; exact pwqObbtTightenInv_finish hVal hTightJ⟩

private theorem pwq_obbt_loop3_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (hAddLo : Γ.Has "f64_add_lo" f64AddLoSpec)
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hMulLo : Γ.Has "f64_mul_lo" f64MulLoNoPInfSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiNoNInfSpec)
    (hDivHi : Γ.Has "f64_div_hi" f64DivHiSpec)
    (hSqrtHi : Γ.Has "f64_sqrt_hi" f64SqrtHiSpec)
    {probPtr stPtr iInit : BitVec 64}
    {ps : BwenPwqProbStruct} {pb : PwqProbBufs} {P : UnifiedProb} {ch : PwqChannels P.n}
    {st0 : BwenPwqStateStruct} {sb0 : PwqBufs} {RprobSh RsbSh R : Mem 64 → Prop} {mem : Mem 64}
    (hVal : ValidatedPwqProb ps pb P ch)
    (hsbWf : PwqBufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sb0) (hM1 : 1 ≤ st0.poolM.toNat)
    (hObbt : pwq1HasObbt st0.flags = true) (hEffEq : ps.pHi = st0.pEffHi)
    (hsp1 : st0.sp = 1#64) (hlc0 : st0.leavesChecked = 0#64) (hplM : st0.poolLen = st0.poolM)
    (hRootA : ∀ j : Fin P.p, sb0.stackAssignBs.getD j.val 0#8 = 0#8)
    (hRootM : sb0.stackMmWs.getD 0 0#64 = 0#64)
    (hLo0 : ∀ j : Fin P.p, P.lo j = some 0)
    (hUnbNeg : ∀ i : Fin P.n, 0 < ch.wNeg i → ch.dLo i = none)
    (hm0 : (pwqObbtProbHdr probPtr ps ⋆ array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
      array64 ps.pWNeg pb.wNegWs ⋆ array64 ps.pDLo pb.dLoWs ⋆ array64 ps.pLo pb.loWs ⋆
      array64 ps.pHi pb.hiWs ⋆ RprobSh ⋆ pwqObbtStCells stPtr st0 st0.cert.err_code ⋆
      array64 st0.pPoolPHi sb0.poolPHiWs ⋆ array (t := i8) st0.pStackAssign sb0.stackAssignBs ⋆
      array64 st0.pStackMm sb0.stackMmWs ⋆ RsbSh ⋆ R) mem)
    (hFail0 : ∀ (errC : BitVec 64) (m' : Mem 64),
      (pwqObbtProbHdr probPtr ps ⋆ array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
        array64 ps.pWNeg pb.wNegWs ⋆ array64 ps.pDLo pb.dLoWs ⋆ array64 ps.pLo pb.loWs ⋆
        array64 ps.pHi pb.hiWs ⋆ RprobSh ⋆ pwqObbtStCells stPtr st0 errC ⋆
        array64 st0.pPoolPHi sb0.poolPHiWs ⋆ array (t := i8) st0.pStackAssign sb0.stackAssignBs ⋆
        array64 st0.pStackMm sb0.stackMmWs ⋆ RsbSh ⋆ R) m' → Q (false, ()) m')
    (hPack : ∀ (errC : BitVec 64) (hiWs : List (BitVec 64)) (m' : Mem 64),
      (pwqObbtProbHdr probPtr ps ⋆ array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
        array64 ps.pWNeg pb.wNegWs ⋆ array64 ps.pDLo pb.dLoWs ⋆ array64 ps.pLo pb.loWs ⋆
        array64 st0.pEffHi hiWs ⋆ RprobSh ⋆ pwqObbtStCells stPtr st0 errC ⋆
        array64 st0.pPoolPHi sb0.poolPHiWs ⋆ array (t := i8) st0.pStackAssign sb0.stackAssignBs ⋆
        array64 st0.pStackMm sb0.stackMmWs ⋆ RsbSh ⋆ R) m' →
      (PwqProbMem probPtr ps { pb with hiWs := hiWs } ⋆
        PwqStateMem stPtr { st0 with cert := { st0.cert with err_code := errC } } sb0 ⋆ R) m')
    (hQ : ∀ (ok : Bool) (pb' : PwqProbBufs) (st' : BwenPwqStateStruct) (m' : Mem 64),
      PwqPtEq st' st0 → st'.poolLen = st0.poolLen → st'.sp = st0.sp → st'.curPos = st0.curPos →
      st'.leavesChecked = st0.leavesChecked → st'.minDLo = st0.minDLo →
      st'.curDualFit = st0.curDualFit → st'.curCtHi = st0.curCtHi →
      pb'.xWs = pb.xWs → pb'.yWs = pb.yWs → pb'.wPosWs = pb.wPosWs → pb'.wNegWs = pb.wNegWs →
      pb'.dLoWs = pb.dLoWs → pb'.dHiWs = pb.dHiWs → pb'.lpWs = pb.lpWs → pb'.lnWs = pb.lnWs →
      pb'.rhoWs = pb.rhoWs → pb'.loWs = pb.loWs → pb'.hiWs.length = P.p →
      (pwq1HasObbt st0.flags = false → pb'.hiWs = pb.hiWs) →
      (PwqProbMem probPtr ps pb' ⋆ PwqStateMem stPtr st' sb0 ⋆ R) m' →
      (ok = true →
        pwq1HasObbt st0.flags = true ∧
        st0.sp = 1#64 ∧ st0.leavesChecked = 0#64 ∧ st0.poolLen = st0.poolM ∧
        (∀ j : Fin P.p, sb0.stackAssignBs.getD j.val 0#8 = 0#8) ∧
        sb0.stackMmWs.getD 0 0#64 = 0#64 ∧
        ∃ (hi' : Fin P.p → Option Rat) (hbox' : ∀ j, optBoundLe (P.lo j) (hi' j) = true),
          ValidatedPwqProb ps pb' (pwqUnifiedProbWithHi P hi' hbox') ch ∧
          (∀ j : Fin P.p, pwqHiOptLe (hi' j) (P.hi j) ∧ hiSat (hi' j) 0) ∧
          ∀ (lam0 : RVec P.p), (∀ k : Fin P.p, 0 ≤ lam0 k) →
          ∀ (β : RVec P.p), P.BoxFeas β →
            pwqL0Obj P ch lam0 β ≤ f64ValRat (sb0.poolPHiWs.getD (st0.poolM.toNat - 1) 0#64) →
            ∀ j : Fin P.p, hiSat (hi' j) (β j)) →
      Q (ok, ()) m') :
    wp Γ Q X (pwqObbtLoop3Sub probPtr stPtr ps.n ps.p iInit (ps.n * ps.p)) mem := by
  unfold pwqObbtLoop3Sub
  have hxL := hVal.hxL; have hpL := hsbWf.1
  have hTotLt : P.n * P.p < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul hVal.hnM hVal.hpM) (by decide)
  have hTotEq : (ps.n * ps.p).toNat = P.n * P.p := by
    rw [BitVec.toNat_mul, hVal.hn, hVal.hp, Nat.mod_eq_of_lt hTotLt]
  let Rsh3 : Mem 64 → Prop := Shield (array64 ps.pY pb.yWs ⋆ array64 ps.pWNeg pb.wNegWs ⋆
    array64 ps.pDLo pb.dLoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆ RprobSh ⋆
    array (t := i8) st0.pStackAssign sb0.stackAssignBs ⋆ array64 st0.pStackMm sb0.stackMmWs ⋆
    RsbSh ⋆ R)
  have hm0Save : Unit → _ := fun _ => hm0
  have hm3 : (pwqObbtProbHdr probPtr ps ⋆ array64 ps.pX pb.xWs ⋆
      pwqObbtStCells stPtr st0 st0.cert.err_code ⋆ array64 st0.pPoolPHi sb0.poolPHiWs ⋆
      Rsh3) mem := by
    dsimp only [Rsh3]; unfold Shield; fperm hm0
  clear hm0
  have hFail3 : ∀ (errC : BitVec 64) (m' : Mem 64),
      (pwqObbtProbHdr probPtr ps ⋆ array64 ps.pX pb.xWs ⋆
        pwqObbtStCells stPtr st0 errC ⋆ array64 st0.pPoolPHi sb0.poolPHiWs ⋆
        Rsh3) m' → Q (false, ()) m' :=
    fun errC m' hm' => hFail0 errC m' (by dsimp only [Rsh3] at hm'; unfold Shield at hm'; fperm hm')
  refine wp_loop_inv_same (ts := [i64])
    (fun (kBV, ()) => kBV.toNat ≤ P.n * P.p ∧
      ∀ m : Nat, m < kBV.toNat →
        f64IsFinite (pb.xWs.getD m 0#64) = true ∧ 0 ≤ f64ValRat (pb.xWs.getD m 0#64))
    (fun (kBV, ()) => P.n * P.p - kBV.toNat)
    ?_ ?_
  · intro _ _; sym => fsteps; tactic =>
      exact ⟨Nat.zero_le _, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  intro _ ⟨kBV, ⟨⟩⟩ ⟨hkLe, hkInv⟩ _
  sym =>
    fstep; fstep
    · fstep
      ftactic =>
        have hJerr1 : J () mem := by
          apply hJ () mem; sym => fsteps_nogrp; tactic => exact hFail3 1#64 _ (by framecalc)
        clear hJ
        have hkLt : kBV.toNat < P.n * P.p := by
          rw [← hTotEq]; first | assumption | exact Nat.lt_of_not_ge (by assumption)
        have hk1 := bv64_add1_toNat kBV (Nat.lt_of_le_of_lt hkLt hTotLt)
        sym =>
          fsteps_nogrp
          · tactic => rw [hk1]; exact n_sub_lt hkLt
          · tactic =>
              have hxE := getElem_eq_getD pb.xWs 0#64 (hxL ▸ hkLt) rfl
              have hxF : f64IsFinite (pb.xWs.getD kBV.toNat 0#64) = true := by
                rw [← hxE]; exact (f64IsFinite_iff_expMask _).mpr (by assumption)
              have hxNN : 0 ≤ f64ValRat (pb.xWs.getD kBV.toNat 0#64) :=
                (fcmpLeaf_ge_zero_iff hxF).mp (by rw [← hxE]; assumption)
              refine ⟨hk1.symm ▸ hkLt, fun m hm => ?_⟩
              rw [hk1] at hm
              by_cases hmk : m = kBV.toNat
              · subst hmk; exact ⟨hxF, hxNN⟩
              · exact hkInv m (n_lt_succ_ne hm hmk)
    · fsteps_nogrp
      ftactic =>
        have hkEq : kBV.toNat = P.n * P.p := Nat.le_antisymm hkLe
          (by rw [← hTotEq]; first | assumption | exact Nat.le_of_not_lt (by assumption))
        have hXAll : ∀ (i : Fin P.n) (j : Fin P.p),
            f64IsFinite (pb.xWs.getD (j.val * P.n + i.val) 0#64) = true ∧ 0 ≤ P.X i j := by
          intro i j
          have hlt := n_mul_add_lt j.isLt i.isLt
          have ⟨hf, hnn⟩ := hkInv (j.val * P.n + i.val) (hkEq.symm ▸ hlt)
          exact ⟨hf, hVal.hxVal i j hf ▸ hnn⟩
        have hMm1 : (st0.poolM - 1#64).toNat = st0.poolM.toNat - 1 := bv_sub1_toNat hM1
        have hMm1Lt : st0.poolM.toNat - 1 < sb0.poolPHiWs.length := by
          rw [hpL]; exact n_sub1_lt hM1
        sym =>
          fstep
          ftactic =>
            have hJerr8 : J () mem := by
              apply hJ () mem; sym => fsteps_nogrp; tactic => exact hFail3 8#64 _ (by framecalc)
            clear hJ
            sym =>
              fsteps_nogrp
              fcall hMulHi; rename_i twoPB htwoP _
              fcall hSqrtHi; rename_i rHiB hrHi
              fsteps_nogrp
              · tactic =>
                  have hpCutE := getElem_eq_getD sb0.poolPHiWs 0#64 hMm1Lt rfl
                  have hpCutF : f64IsFinite (sb0.poolPHiWs.getD
                      (st0.poolM.toNat - 1) 0#64) = true := by
                    rw [← hpCutE]; exact (f64IsFinite_iff_expMask _).mpr (by assumption)
                  have hpCutNN : 0 ≤ f64ValRat (sb0.poolPHiWs.getD
                      (st0.poolM.toNat - 1) 0#64) :=
                    (fcmpLeaf_ge_zero_iff hpCutF).mp (by rw [← hpCutE]; assumption)
                  have hrHiF : f64IsFinite rHiB = true :=
                    (f64IsFinite_iff_expMask rHiB).mpr (by assumption)
                  obtain ⟨htwoPF, _, hrHiNN, hrSq⟩ := hrHi hrHiF
                  obtain ⟨_, _, htwoPLe⟩ := htwoP htwoPF
                  have htwoPLe' : f64ValRat 4611686018427387904#64 *
                      f64ValRat (sb0.poolPHiWs[st0.poolM.toNat - 1]'hMm1Lt) ≤
                      f64ValRat twoPB := htwoPLe
                  rw [f64ValRat_two, hpCutE] at htwoPLe'
                  have hm0' : (pwqObbtProbHdr probPtr ps ⋆ array64 ps.pX pb.xWs ⋆
                      array64 ps.pY pb.yWs ⋆ array64 ps.pWNeg pb.wNegWs ⋆
                      array64 ps.pDLo pb.dLoWs ⋆ array64 ps.pLo pb.loWs ⋆
                      array64 st0.pEffHi pb.hiWs ⋆ RprobSh ⋆
                      pwqObbtStCells stPtr st0 st0.cert.err_code ⋆
                      array64 st0.pPoolPHi sb0.poolPHiWs ⋆
                      array (t := i8) st0.pStackAssign sb0.stackAssignBs ⋆
                      array64 st0.pStackMm sb0.stackMmWs ⋆ RsbSh ⋆ R) mem := by
                    have h := hm0Save ()
                    rw [show array64 ps.pHi pb.hiWs = array64 st0.pEffHi pb.hiWs from
                      congrArg (fun p => array64 p pb.hiWs) hEffEq] at h
                    exact h
                  exact pwq_obbt_loop4_wp hAddLo hAddHi hMulLo hMulHi hDivHi hSqrtHi
                    hVal hObbt hEffEq hsp1 hlc0 hplM hRootA hRootM hLo0 hUnbNeg hXAll
                    rfl hpCutNN hrHiF hrHiNN htwoPLe' hrSq hm0' hPack hQ
              · tactic => exact hFail3 5#64 _ (by framecalc)

private theorem pwq_obbt_loop2_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (hAddLo : Γ.Has "f64_add_lo" f64AddLoSpec)
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hMulLo : Γ.Has "f64_mul_lo" f64MulLoNoPInfSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiNoNInfSpec)
    (hDivHi : Γ.Has "f64_div_hi" f64DivHiSpec)
    (hSqrtHi : Γ.Has "f64_sqrt_hi" f64SqrtHiSpec)
    {probPtr stPtr : BitVec 64}
    {ps : BwenPwqProbStruct} {pb : PwqProbBufs} {P : UnifiedProb} {ch : PwqChannels P.n}
    {st0 : BwenPwqStateStruct} {sb0 : PwqBufs} {RprobSh RsbSh R : Mem 64 → Prop} {mem : Mem 64}
    (hVal : ValidatedPwqProb ps pb P ch)
    (hsbWf : PwqBufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sb0) (hM1 : 1 ≤ st0.poolM.toNat)
    (hObbt : pwq1HasObbt st0.flags = true) (hEffEq : ps.pHi = st0.pEffHi)
    (hsp1 : st0.sp = 1#64) (hlc0 : st0.leavesChecked = 0#64) (hplM : st0.poolLen = st0.poolM)
    (hRootA : ∀ j : Fin P.p, sb0.stackAssignBs.getD j.val 0#8 = 0#8)
    (hRootM : sb0.stackMmWs.getD 0 0#64 = 0#64)
    (hLo0 : ∀ j : Fin P.p, P.lo j = some 0)
    (hm0 : (pwqObbtProbHdr probPtr ps ⋆ array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
      array64 ps.pWNeg pb.wNegWs ⋆ array64 ps.pDLo pb.dLoWs ⋆ array64 ps.pLo pb.loWs ⋆
      array64 ps.pHi pb.hiWs ⋆ RprobSh ⋆ pwqObbtStCells stPtr st0 st0.cert.err_code ⋆
      array64 st0.pPoolPHi sb0.poolPHiWs ⋆ array (t := i8) st0.pStackAssign sb0.stackAssignBs ⋆
      array64 st0.pStackMm sb0.stackMmWs ⋆ RsbSh ⋆ R) mem)
    (hFail0 : ∀ (errC : BitVec 64) (m' : Mem 64),
      (pwqObbtProbHdr probPtr ps ⋆ array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
        array64 ps.pWNeg pb.wNegWs ⋆ array64 ps.pDLo pb.dLoWs ⋆ array64 ps.pLo pb.loWs ⋆
        array64 ps.pHi pb.hiWs ⋆ RprobSh ⋆ pwqObbtStCells stPtr st0 errC ⋆
        array64 st0.pPoolPHi sb0.poolPHiWs ⋆ array (t := i8) st0.pStackAssign sb0.stackAssignBs ⋆
        array64 st0.pStackMm sb0.stackMmWs ⋆ RsbSh ⋆ R) m' → Q (false, ()) m')
    (hPack : ∀ (errC : BitVec 64) (hiWs : List (BitVec 64)) (m' : Mem 64),
      (pwqObbtProbHdr probPtr ps ⋆ array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
        array64 ps.pWNeg pb.wNegWs ⋆ array64 ps.pDLo pb.dLoWs ⋆ array64 ps.pLo pb.loWs ⋆
        array64 st0.pEffHi hiWs ⋆ RprobSh ⋆ pwqObbtStCells stPtr st0 errC ⋆
        array64 st0.pPoolPHi sb0.poolPHiWs ⋆ array (t := i8) st0.pStackAssign sb0.stackAssignBs ⋆
        array64 st0.pStackMm sb0.stackMmWs ⋆ RsbSh ⋆ R) m' →
      (PwqProbMem probPtr ps { pb with hiWs := hiWs } ⋆
        PwqStateMem stPtr { st0 with cert := { st0.cert with err_code := errC } } sb0 ⋆ R) m')
    (hQ : ∀ (ok : Bool) (pb' : PwqProbBufs) (st' : BwenPwqStateStruct) (m' : Mem 64),
      PwqPtEq st' st0 → st'.poolLen = st0.poolLen → st'.sp = st0.sp → st'.curPos = st0.curPos →
      st'.leavesChecked = st0.leavesChecked → st'.minDLo = st0.minDLo →
      st'.curDualFit = st0.curDualFit → st'.curCtHi = st0.curCtHi →
      pb'.xWs = pb.xWs → pb'.yWs = pb.yWs → pb'.wPosWs = pb.wPosWs → pb'.wNegWs = pb.wNegWs →
      pb'.dLoWs = pb.dLoWs → pb'.dHiWs = pb.dHiWs → pb'.lpWs = pb.lpWs → pb'.lnWs = pb.lnWs →
      pb'.rhoWs = pb.rhoWs → pb'.loWs = pb.loWs → pb'.hiWs.length = P.p →
      (pwq1HasObbt st0.flags = false → pb'.hiWs = pb.hiWs) →
      (PwqProbMem probPtr ps pb' ⋆ PwqStateMem stPtr st' sb0 ⋆ R) m' →
      (ok = true →
        pwq1HasObbt st0.flags = true ∧
        st0.sp = 1#64 ∧ st0.leavesChecked = 0#64 ∧ st0.poolLen = st0.poolM ∧
        (∀ j : Fin P.p, sb0.stackAssignBs.getD j.val 0#8 = 0#8) ∧
        sb0.stackMmWs.getD 0 0#64 = 0#64 ∧
        ∃ (hi' : Fin P.p → Option Rat) (hbox' : ∀ j, optBoundLe (P.lo j) (hi' j) = true),
          ValidatedPwqProb ps pb' (pwqUnifiedProbWithHi P hi' hbox') ch ∧
          (∀ j : Fin P.p, pwqHiOptLe (hi' j) (P.hi j) ∧ hiSat (hi' j) 0) ∧
          ∀ (lam0 : RVec P.p), (∀ k : Fin P.p, 0 ≤ lam0 k) →
          ∀ (β : RVec P.p), P.BoxFeas β →
            pwqL0Obj P ch lam0 β ≤ f64ValRat (sb0.poolPHiWs.getD (st0.poolM.toNat - 1) 0#64) →
            ∀ j : Fin P.p, hiSat (hi' j) (β j)) →
      Q (ok, ()) m') :
    wp Γ Q X (pwqObbtLoop2Sub probPtr stPtr ps.n ps.p) mem := by
  unfold pwqObbtLoop2Sub
  have hnEq := hVal.hn; have hwNegL := hVal.hwNegL; have hdLoL := hVal.hdLoL
  let Rsh2 : Mem 64 → Prop := Shield (array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
    array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆ RprobSh ⋆ array64 st0.pPoolPHi sb0.poolPHiWs ⋆
    array (t := i8) st0.pStackAssign sb0.stackAssignBs ⋆ array64 st0.pStackMm sb0.stackMmWs ⋆
    RsbSh ⋆ R)
  have hm0Save : Unit → _ := fun _ => hm0
  have hm2 : (pwqObbtProbHdr probPtr ps ⋆ array64 ps.pWNeg pb.wNegWs ⋆
      array64 ps.pDLo pb.dLoWs ⋆ pwqObbtStCells stPtr st0 st0.cert.err_code ⋆ Rsh2) mem := by
    dsimp only [Rsh2]; unfold Shield; fperm hm0
  clear hm0
  have hFail2 : ∀ (errC : BitVec 64) (m' : Mem 64),
      (pwqObbtProbHdr probPtr ps ⋆ array64 ps.pWNeg pb.wNegWs ⋆
        array64 ps.pDLo pb.dLoWs ⋆ pwqObbtStCells stPtr st0 errC ⋆ Rsh2) m' → Q (false, ()) m' :=
    fun errC m' hm' => hFail0 errC m' (by dsimp only [Rsh2] at hm'; unfold Shield at hm'; fperm hm')
  refine wp_loop_inv_same (ts := [i64])
    (fun (iBV, ()) => iBV.toNat ≤ P.n ∧
      ∀ t : Fin P.n, t.val < iBV.toNat → 0 < ch.wNeg t → ch.dLo t = none)
    (fun (iBV, ()) => P.n - iBV.toNat)
    ?_ ?_
  · intro _ _; sym => fsteps; tactic =>
      exact ⟨Nat.zero_le _, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  intro _ ⟨iBV, ⟨⟩⟩ ⟨hiLe, hiInv⟩ _
  sym =>
    fstep; fstep
    · fstep
      ftactic =>
        have hiLt : iBV.toNat < P.n := by
          rw [← hnEq]; first | assumption | exact Nat.lt_of_not_ge (by assumption)
        have hi1 := bv_inc iBV hiLt hVal.hnM rfl
        let iF : Fin P.n := ⟨iBV.toNat, hiLt⟩
        have hJnext : (0 < ch.wNeg iF → ch.dLo iF = none) → J () mem := fun hStep => by
          apply hJ () mem
          sym =>
            fsteps_nogrp
            · tactic => rw [hi1]; exact n_sub_lt hiLt
            · tactic =>
                refine ⟨hi1.symm ▸ hiLt, fun t ht => ?_⟩
                rw [hi1] at ht
                by_cases hti : t.val = iBV.toNat
                · have htf : t = iF := Fin.ext hti; subst htf; exact hStep
                · exact hiInv t (n_lt_succ_ne ht hti)
        clear hJ
        have hwnE := getElem_eq_getD pb.wNegWs 0#64 (hwNegL ▸ hiLt) rfl
        have hdlE := getElem_eq_getD pb.dLoWs 0#64 (hdLoL ▸ hiLt) rfl
        sym =>
          fsteps_nogrp
          · tactic => exact hFail2 1#64 _ (by framecalc)
          · tactic =>
              intro _
              have hneF : fcmpLeaf .ne .d (pb.dLoWs[iBV.toNat]'(hdLoL ▸ hiLt))
                  ivNInfBits = false := by assumption
              rw [hdlE] at hneF
              have hdec := hVal.hdLoDec iF; unfold decodeLoBound at hdec
              by_cases hfin : f64IsFinite (pb.dLoWs.getD iBV.toNat 0#64) = true
              · exfalso
                have hff := (f64IsFinite_iff_isFinite _).symm.trans hfin
                unfold fcmpLeaf at hneF
                rw [show unpackFloat .d ivNInfBits = .infinity .negative from rfl] at hneF
                cases hu : unpackFloat .d (pb.dLoWs.getD iBV.toNat 0#64) <;>
                  rw [hu] at hff hneF <;> cases hff <;> cases hneF
              · have hf' : f64IsFinite (pb.dLoWs.getD iBV.toNat 0#64) = false :=
                  Bool.eq_false_iff.mpr hfin
                dsimp only [iF] at hdec
                simp only [hf', Bool.false_eq_true, ↓reduceIte] at hdec
                split at hdec
                · exact (Option.some.inj hdec).symm
                · cases hdec
          · tactic =>
              intro hpos
              have hgtF : fcmpLeaf .gt .d (pb.wNegWs[iBV.toNat]'(hwNegL ▸ hiLt))
                  0 = false := by assumption
              rw [hwnE] at hgtF
              have hgtT := (fcmpLeaf_gt_zero_iff (hVal.hwNegFin iF).1).mpr
                ((hVal.hwNegFin iF).2.1.symm ▸ hpos)
              dsimp only [iF] at hgtT
              have hgtF' : fcmpLeaf .gt .d (pb.wNegWs.getD iBV.toNat 0#64) 0#64 = false := hgtF
              rw [hgtT] at hgtF'; cases hgtF'
    · fsteps_nogrp
      ftactic =>
        have hiEq : iBV.toNat = P.n := Nat.le_antisymm hiLe
          (by rw [← hnEq]; first | assumption | exact Nat.le_of_not_lt (by assumption))
        have hUnbNeg : ∀ t : Fin P.n, 0 < ch.wNeg t → ch.dLo t = none :=
          fun t => hiInv t (hiEq.symm ▸ t.isLt)
        exact pwq_obbt_loop3_wp hAddLo hAddHi hMulLo hMulHi hDivHi hSqrtHi
          hVal hsbWf hM1 hObbt hEffEq hsp1 hlc0 hplM hRootA hRootM hLo0 hUnbNeg
          (hm0Save ()) hFail0 hPack hQ

public theorem pwq1_step_obbt_wp (Γ : Env)
    (hAddLo : Γ.Has "f64_add_lo" f64AddLoSpec)
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hMulLo : Γ.Has "f64_mul_lo" f64MulLoNoPInfSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiNoNInfSpec)
    (hDivHi : Γ.Has "f64_div_hi" f64DivHiSpec)
    (hSqrtHi : Γ.Has "f64_sqrt_hi" f64SqrtHiSpec) :
    ∀ xs m Q X, pwq1StepObbtSpec xs m Q X →
      Func.wp Γ pwq1_step_obbt_body xs m Q X := by
  rintro ⟨probPtr, stPtr, ⟨⟩⟩ mem Q X
    ⟨ps, pb, P, ch, st0, sb0, R, hm, hVal, hsbWf, hStr, hM1, hMM, hplLeM, hspLe, hd1, hdM,
     hEffPtr, hQ⟩
  let RprobSh : Mem 64 → Prop := Shield (array64 ps.pWPos pb.wPosWs ⋆ array64 ps.pDHi pb.dHiWs ⋆
    array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆ array64 ps.pRho pb.rhoWs)
  let RsbSh : Mem 64 → Prop := Shield (array64 st0.pPoolBeta sb0.poolBetaWs ⋆
    array64 st0.pWork2n sb0.w2nWs ⋆ array64 st0.pColNormHi sb0.colNormHiWs ⋆
    array (t := i8) st0.pColNormOk sb0.colNormOkBs ⋆ array64 st0.pClG sb0.clGWs ⋆
    array64 st0.pMpMax sb0.mpMaxWs ⋆ array64 st0.pMpCnt sb0.mpCntWs ⋆
    array64 st0.pCjBuf sb0.cjWs ⋆ array64 st0.pDhpBuf sb0.dhpWs ⋆
    array64 st0.pTmpBeta sb0.tmpBetaWs)
  have hFail0 : ∀ (errC : BitVec 64) (m' : Mem 64),
      (pwqObbtProbHdr probPtr ps ⋆ array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
        array64 ps.pWNeg pb.wNegWs ⋆ array64 ps.pDLo pb.dLoWs ⋆ array64 ps.pLo pb.loWs ⋆
        array64 ps.pHi pb.hiWs ⋆ RprobSh ⋆ pwqObbtStCells stPtr st0 errC ⋆
        array64 st0.pPoolPHi sb0.poolPHiWs ⋆ array (t := i8) st0.pStackAssign sb0.stackAssignBs ⋆
        array64 st0.pStackMm sb0.stackMmWs ⋆ RsbSh ⋆ R) m' → Q (false, ()) m' := by
    intro errC m' hm'
    refine hQ false pb { st0 with cert := { st0.cert with err_code := errC } } m'
      (pwqPtEq_refl st0) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      hVal.hhiL (fun _ => rfl) ?_ (fun h => nomatch h)
    unfold PwqProbMem BwenPwqProbMem BwenPwqProbStruct.toWords PwqStateMem
    rw [← pwqStMem_join_obbt stPtr st0 errC]
    dsimp only [RprobSh, RsbSh] at hm'; unfold Shield at hm'; fperm hm'
  have hm0 : (pwqObbtProbHdr probPtr ps ⋆ array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
      array64 ps.pWNeg pb.wNegWs ⋆ array64 ps.pDLo pb.dLoWs ⋆ array64 ps.pLo pb.loWs ⋆
      array64 ps.pHi pb.hiWs ⋆ RprobSh ⋆ pwqObbtStCells stPtr st0 st0.cert.err_code ⋆
      array64 st0.pPoolPHi sb0.poolPHiWs ⋆ array (t := i8) st0.pStackAssign sb0.stackAssignBs ⋆
      array64 st0.pStackMm sb0.stackMmWs ⋆ RsbSh ⋆ R) mem := by
    unfold PwqProbMem BwenPwqProbMem BwenPwqProbStruct.toWords PwqStateMem at hm
    rw [pwqStMem_split_obbt] at hm; dsimp only [RprobSh, RsbSh]; unfold Shield; fperm hm
  have hpEq := hVal.hp; have hloL := hVal.hloL
  have hm0Save : Unit → _ := fun _ => hm0
  let Rsh1 : Mem 64 → Prop := Shield (array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
    array64 ps.pWNeg pb.wNegWs ⋆ array64 ps.pDLo pb.dLoWs ⋆ array64 ps.pHi pb.hiWs ⋆ RprobSh ⋆
    array64 st0.pPoolPHi sb0.poolPHiWs ⋆ RsbSh ⋆ R)
  have hm1 : (pwqObbtProbHdr probPtr ps ⋆ array64 ps.pLo pb.loWs ⋆
      pwqObbtStCells stPtr st0 st0.cert.err_code ⋆
      array (t := i8) st0.pStackAssign sb0.stackAssignBs ⋆ array64 st0.pStackMm sb0.stackMmWs ⋆
      Rsh1) mem := by
    dsimp only [Rsh1]; unfold Shield; fperm hm0
  clear hm0
  have hFail1 : ∀ (errC : BitVec 64) (m' : Mem 64),
      (pwqObbtProbHdr probPtr ps ⋆ array64 ps.pLo pb.loWs ⋆
        pwqObbtStCells stPtr st0 errC ⋆
        array (t := i8) st0.pStackAssign sb0.stackAssignBs ⋆ array64 st0.pStackMm sb0.stackMmWs ⋆
        Rsh1) m' → Q (false, ()) m' :=
    fun errC m' hm' => hFail0 errC m' (by dsimp only [Rsh1] at hm'; unfold Shield at hm'; fperm hm')
  have hStackMmL : 0 < sb0.stackMmWs.length := hsbWf.2.2.2.2.2.2.1 ▸ hd1
  have hStackAsL : P.p ≤ sb0.stackAssignBs.length := by
    rw [hsbWf.2.2.2.2.2.1]
    exact Nat.le_trans (n_le_align8 P.p)
      (Nat.le_trans (Nat.le_of_eq (Nat.one_mul _).symm) (Nat.mul_le_mul_right _ hd1))
  clear hm
  sym =>
    fsteps_nogrp
    fstep
    ftactic =>
      have hJerr8 : J () mem := by
        apply hJ () mem; sym => fsteps_nogrp; tactic => exact hFail1 8#64 _ (by framecalc)
      clear hJ
      sym =>
        fsteps_nogrp
        ftactic =>
          have hObbt : pwq1HasObbt st0.flags = true := by
            unfold pwq1HasObbt pwq1FlagObbt; exact bne_iff_ne.mpr (by assumption)
          have hEffEq : ps.pHi = st0.pEffHi := hEffPtr hObbt
          have hsp1 : st0.sp = 1#64 := by assumption
          have hlc0 : st0.leavesChecked = 0#64 := by assumption
          have hplM : st0.poolLen = st0.poolM := by assumption
          have hRootM : sb0.stackMmWs.getD 0 0#64 = 0#64 := by
            rw [← getElem_eq_getD sb0.stackMmWs 0#64 hStackMmL rfl]; assumption
          -- Loop 1 (`j < p`): check `stack_assign[j] == 0` and `lo[j] >= 0` finite
          refine wp_loop_inv_same (ts := [i64])
            (fun (jBV, ()) => jBV.toNat ≤ P.p ∧
              ∀ k : Fin P.p, k.val < jBV.toNat →
                sb0.stackAssignBs.getD k.val 0#8 = 0#8 ∧ P.lo k = some 0)
            (fun (jBV, ()) => P.p - jBV.toNat)
            ?_ ?_
          · intro _ _; sym => fsteps; tactic =>
              exact ⟨Nat.zero_le _, fun _ h => absurd h (Nat.not_lt_zero _)⟩
          intro _ ⟨jBV, ⟨⟩⟩ ⟨hjLe, hjInv⟩ _
          sym =>
            fstep; fstep
            · fsteps_nogrp
              · tactic => exact hFail1 8#64 _ (by framecalc)
              · fstep
                ftactic =>
                  have hJerr1 : J () mem := by
                    apply hJ () mem
                    sym => fsteps_nogrp; tactic => exact hFail1 1#64 _ (by framecalc)
                  clear hJ
                  have hjLt : jBV.toNat < P.p := by
                    rw [← hpEq]; first | assumption | exact Nat.lt_of_not_ge (by assumption)
                  have hj1 := bv_inc jBV hjLt hVal.hpM rfl
                  let jF : Fin P.p := ⟨jBV.toNat, hjLt⟩
                  sym =>
                    fsteps_nogrp
                    · tactic => rw [hj1]; exact n_sub_lt hjLt
                    · tactic =>
                        have hsa0 : sb0.stackAssignBs.getD jBV.toNat 0#8 = 0#8 := by
                          rw [← getElem_eq_getD sb0.stackAssignBs 0#8
                            (Nat.lt_of_lt_of_le hjLt hStackAsL) rfl]
                          have hz : BitVec.setWidth 32 (sb0.stackAssignBs[jBV.toNat]'(
                              Nat.lt_of_lt_of_le hjLt hStackAsL)) = 0#32 := by assumption
                          apply BitVec.eq_of_toNat_eq
                          have h := congrArg BitVec.toNat hz
                          rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt
                            (Nat.lt_trans (sb0.stackAssignBs[jBV.toNat]'(
                              Nat.lt_of_lt_of_le hjLt hStackAsL)).isLt (by decide))] at h
                          exact h
                        have hloE := getElem_eq_getD pb.loWs 0#64 (hloL ▸ hjLt) rfl
                        have hloF : f64IsFinite (pb.loWs.getD jBV.toNat 0#64) = true := by
                          rw [← hloE]; exact (f64IsFinite_iff_expMask _).mpr (by assumption)
                        have hloGe0 : 0 ≤ f64ValRat (pb.loWs.getD jBV.toNat 0#64) :=
                          (fcmpLeaf_ge_zero_iff hloF).mp (by rw [← hloE]; assumption)
                        have hloEq0 : P.lo jF = some 0 := by
                          have hdec := hVal.hloDec jF; unfold decodeLoBound at hdec
                          dsimp only [jF] at hdec
                          simp only [hloF, ↓reduceIte, Option.some.injEq] at hdec
                          have hle0 := (hVal.hzero jF).1; rw [← hdec] at hle0
                          rw [← hdec, Rat.le_antisymm hle0 hloGe0]
                        refine ⟨hj1.symm ▸ hjLt, fun k hk => ?_⟩
                        rw [hj1] at hk
                        by_cases hkj : k.val = jBV.toNat
                        · have hkf : k = jF := Fin.ext hkj; subst hkf; exact ⟨hsa0, hloEq0⟩
                        · exact hjInv k (n_lt_succ_ne hk hkj)
            · fsteps_nogrp
              ftactic =>
                have hjEq : jBV.toNat = P.p := Nat.le_antisymm hjLe
                  (by rw [← hpEq]; first | assumption | exact Nat.le_of_not_lt (by assumption))
                have hRootA : ∀ k : Fin P.p, sb0.stackAssignBs.getD k.val 0#8 = 0#8 :=
                  fun k => (hjInv k (hjEq.symm ▸ k.isLt)).1
                have hLo0 : ∀ k : Fin P.p, P.lo k = some 0 :=
                  fun k => (hjInv k (hjEq.symm ▸ k.isLt)).2
                have hPack : ∀ (errC : BitVec 64) (hiWs : List (BitVec 64)) (m' : Mem 64),
                    (pwqObbtProbHdr probPtr ps ⋆ array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
                      array64 ps.pWNeg pb.wNegWs ⋆ array64 ps.pDLo pb.dLoWs ⋆
                      array64 ps.pLo pb.loWs ⋆
                      array64 st0.pEffHi hiWs ⋆ RprobSh ⋆ pwqObbtStCells stPtr st0 errC ⋆
                      array64 st0.pPoolPHi sb0.poolPHiWs ⋆
                      array (t := i8) st0.pStackAssign sb0.stackAssignBs ⋆
                      array64 st0.pStackMm sb0.stackMmWs ⋆ RsbSh ⋆ R) m' →
                    (PwqProbMem probPtr ps { pb with hiWs := hiWs } ⋆
                      PwqStateMem stPtr { st0 with cert := { st0.cert with err_code := errC } }
                        sb0 ⋆ R) m' := fun errC hiWs m' hm' => by
                  unfold PwqProbMem BwenPwqProbMem BwenPwqProbStruct.toWords PwqStateMem
                  rw [← pwqStMem_join_obbt stPtr st0 errC]
                  rw [show array64 ps.pHi hiWs = array64 st0.pEffHi hiWs from
                    congrArg (fun p => array64 p hiWs) hEffEq]
                  dsimp only [RprobSh, RsbSh] at hm'; unfold Shield at hm'; fperm hm'
                exact pwq_obbt_loop2_wp hAddLo hAddHi hMulLo hMulHi hDivHi hSqrtHi
                  hVal hsbWf hM1 hObbt hEffEq hsp1 hlc0 hplM hRootA hRootM hLo0
                  (hm0Save ()) hFail0 hPack hQ

#assert_std3 pwq1_step_obbt_wp

end LeanQbe.T.Examples.NumOpt.Proofs.L0.PwqChecker.Obbt
