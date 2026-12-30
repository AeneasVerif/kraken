/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.Specs
public import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.ObbtHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.ObbtDualRadius
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.FrameHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.MathHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.CheckerHelpers
import LeanQbe.T.Examples.NumOpt.Spec.L0.L0KktObbt
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalcExt.SubExpr
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.L0CardChecker.KktObbt`: Verified Signed-`ŷ` KKT-OBBT WPs (`<= std3`)

Standalone FrameCalc V2 WP proofs for Study D Upgrade 1A (`bwen_l0_card_kkt_obbt.h`, `tag 15`,
`mode 2 = L0C1_OBBT_DUAL_KKT`):
1. `l0c1_obbt_apply_kkt_wp`: applies `n_kkt` signed-`ŷ` KKT nonnegative witnesses
   `u_i = max(0, X_ij - τ * yh_hi[i])` to tighten `eff_hi = prob->hi`, consuming
   `Spec.kkt_obbt_f64_step_sound` and `Spec.kktClampHiBit_sound`.
2. `l0c1_step_obbt_kkt_wp`: strict-root `mode 2` step computing `r_hi` via
   `l0c1_obbt_dual_radius`, outward-rounded `yh_hi[i] = f64_sub_hi(y[i], θ[i])`, applying
   `l0c1_obbt_apply_kkt`, and advancing `st->cur_pos` by `3 + n + 2 * n_kkt`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true
set_option framecalc.normIdx true

namespace LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.KktObbt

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
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.ObbtHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.ObbtDualRadius
open LeanQbe.T.Examples.GrindCheckers.Common
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind

/-! ## 1. Nat Micro-Kit & Compact Memory Framing for `KktObbt` -/

private theorem d_true {p : Prop} [Decidable p] (h : decide p = true) : p := of_decide_eq_true h
private theorem n_lt_succ_ne {a b : Nat} (h1 : a < b + 1) (h2 : a ≠ b) : a < b :=
  Nat.lt_of_le_of_ne (Nat.le_of_lt_succ h1) h2
private theorem n_sub_succ_lt {a b : Nat} (h : b < a) : a - (b + 1) < a - b :=
  Nat.sub_lt_sub_left h (Nat.lt_succ_self b)
private theorem n_mul2_add1_lt {k m : Nat} (hk : k < m) : 2 * k + 1 < 2 * m := by
  have h1 : 2 * (k + 1) ≤ 2 * m := Nat.mul_le_mul_left 2 hk
  rw [Nat.mul_add, Nat.mul_one] at h1
  exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left (d_true rfl : 1 < 2) (2 * k)) h1

private theorem array64_chunk_off (p off off' : BitVec 64) (xs ys : List (BitVec 64))
    (h : off + BitVec.ofNat 64 (8 * xs.length) = off') :
    array64 (p + off) (xs ++ ys) = (array64 (p + off) xs ⋆ array64 (p + off') ys) := by
  rw [array64_append, BitVec.add_assoc, h]

private theorem array64_cons_off (p off off' x : BitVec 64) (xs : List (BitVec 64))
    (h : off + 8 = off') :
    array64 (p + off) (x :: xs) = (cell64 (p + off) x ⋆ array64 (p + off') xs) := by
  rw [array64_cons, BitVec.add_assoc, h]

private def kktStShield (stPtr : BitVec 64) (st : BwenL0C1StateStruct) : Mem 64 → Prop :=
  Shield (array64 stPtr [st.cert.certified, st.cert.D_lo, st.cert.P_hi, st.cert.gap_hi] ⋆
    array64 (stPtr + 56#64) [st.pPoolPHi, st.pPoolBeta] ⋆
    array64 (stPtr + 80#64) [st.pColNormHi, st.pColNormOk, st.pStackAssign, st.pStackMm,
      st.pTileAssign, st.pTileTheta, st.pTileF64, st.pTileU64, st.pTileClG, st.pTileMpMax,
      st.pTileMpCnt, st.pCjBuf] ⋆
    array64 (stPtr + 192#64) [st.cardK, st.poolM, st.maxDepth, st.nComps, st.nEvents,
      st.stride, st.poolLen, st.sp, st.tileCnt] ⋆
    array64 (stPtr + 272#64) [st.leavesChecked, st.deltaMin, st.nCoeffHi, st.etaN, st.minDLo])

private abbrev kktStCells (stPtr : BitVec 64) (st : BwenL0C1StateStruct)
    (errC tlo thi curP : BitVec 64) : Mem 64 → Prop :=
  cell64 (stPtr + 32#64) errC ⋆ cell64 (stPtr + 40#64) tlo ⋆ cell64 (stPtr + 48#64) thi ⋆
  cell64 (stPtr + 72#64) st.pWork2n ⋆ cell64 (stPtr + 176#64) st.pTmpBeta ⋆
  cell64 (stPtr + 184#64) st.flags ⋆ cell64 (stPtr + 264#64) curP ⋆
  kktStShield stPtr st

private def kktStNoTmp (stPtr : BitVec 64) (st : BwenL0C1StateStruct)
    (errC curP : BitVec 64) : Mem 64 → Prop :=
  cell64 (stPtr + 32#64) errC ⋆
  cell64 (stPtr + 72#64) st.pWork2n ⋆ cell64 (stPtr + 176#64) st.pTmpBeta ⋆
  cell64 (stPtr + 184#64) st.flags ⋆ cell64 (stPtr + 264#64) curP ⋆
  kktStShield stPtr st

fc_unfold kktStCells

private theorem kktStCells_split_tmp (stPtr : BitVec 64) (st : BwenL0C1StateStruct)
    (errC tlo thi curP : BitVec 64) :
    kktStCells stPtr st errC tlo thi curP =
      (cell64 (stPtr + 40#64) tlo ⋆ cell64 (stPtr + 48#64) thi ⋆
        kktStNoTmp stPtr st errC curP) := by
  unfold kktStCells kktStNoTmp; sep_perm!

private theorem l0c1StMem_split_kkt (stPtr : BitVec 64) (st : BwenL0C1StateStruct) :
    BwenL0C1StateMem stPtr st =
      kktStCells stPtr st st.cert.err_code st.cert.tmp_lo st.cert.tmp_hi st.curPos := by
  unfold BwenL0C1StateMem kktStCells kktStShield Shield
  rw [l0c1StList_eq]; unfold l0c1StList
  let a0 := [st.cert.certified, st.cert.D_lo, st.cert.P_hi, st.cert.gap_hi]
  let a2 := [st.pPoolPHi, st.pPoolBeta]
  let a4 := [st.pColNormHi, st.pColNormOk, st.pStackAssign, st.pStackMm, st.pTileAssign,
    st.pTileTheta, st.pTileF64, st.pTileU64, st.pTileClG, st.pTileMpMax, st.pTileMpCnt, st.pCjBuf]
  let a6 := [st.cardK, st.poolM, st.maxDepth, st.nComps, st.nEvents, st.stride, st.poolLen,
    st.sp, st.tileCnt]
  let a8 := [st.leavesChecked, st.deltaMin, st.nCoeffHi, st.etaN, st.minDLo]
  change array64 stPtr (a0 ++ st.cert.err_code :: st.cert.tmp_lo :: st.cert.tmp_hi ::
    (a2 ++ st.pWork2n :: (a4 ++ st.pTmpBeta :: st.flags :: (a6 ++ st.curPos :: a8)))) = _
  rw [array64_append, show BitVec.ofNat 64 (8 * a0.length) = 32#64 from rfl,
    array64_cons_off stPtr 32#64 40#64 _ _ rfl, array64_cons_off stPtr 40#64 48#64 _ _ rfl,
    array64_cons_off stPtr 48#64 56#64 _ _ rfl, array64_chunk_off stPtr 56#64 72#64 a2 _ rfl,
    array64_cons_off stPtr 72#64 80#64 _ _ rfl, array64_chunk_off stPtr 80#64 176#64 a4 _ rfl,
    array64_cons_off stPtr 176#64 184#64 _ _ rfl, array64_cons_off stPtr 184#64 192#64 _ _ rfl,
    array64_chunk_off stPtr 192#64 264#64 a6 _ rfl, array64_cons_off stPtr 264#64 272#64 _ _ rfl]
  sep_perm!

private theorem l0c1StMem_join_kkt (stPtr : BitVec 64) (st : BwenL0C1StateStruct)
    (errC tlo thi curP : BitVec 64) :
    kktStCells stPtr st errC tlo thi curP =
      BwenL0C1StateMem stPtr
        { st with
          cert := { st.cert with err_code := errC, tmp_lo := tlo, tmp_hi := thi },
          curPos := curP } :=
  (l0c1StMem_split_kkt stPtr
    { st with
      cert := { st.cert with err_code := errC, tmp_lo := tlo, tmp_hi := thi },
      curPos := curP }).symm

/-! ## 2. Pure Soundness Bridges (`KktHiInv` & Zero-Clamp) -/

private def KktHiInv (P : UnifiedProb) (Feas : RVec P.p → Prop) (obj : RVec P.p → Rat)
    (pCutVal : Rat) (hiWs : List (BitVec 64)) : Prop :=
  hiWs.length = P.p ∧
  ∀ c : Fin P.p,
    ∃ hOpt : Option Rat,
      decodeHiBound (hiWs.getD c.val 0#64) = some hOpt ∧
      hiOptLe hOpt (P.hi c) ∧ hiSat hOpt 0 ∧
      ∀ β : RVec P.p, Feas β → obj β ≤ pCutVal → hiSat hOpt (β c)

private theorem hiOptLe_trans_kkt {a b c : Option Rat}
    (h1 : hiOptLe a b) (h2 : hiOptLe b c) : hiOptLe a c := by
  cases a <;> cases b <;> cases c <;> simp only [hiOptLe] at h1 h2 ⊢ <;>
    first | trivial | exact False.elim h1 | exact False.elim h2 | exact Rat.le_trans h1 h2

private theorem kktHiInv_init {P : UnifiedProb} {Feas : RVec P.p → Prop} {obj : RVec P.p → Rat}
    {pCutVal : Rat} {ps : BwenL0C1ProbStruct} {pb : L0C1ProbBufs}
    (hVal : ValidatedL0C1Prob ps pb P) (hFeasBox : ∀ β : RVec P.p, Feas β → P.BoxFeas β) :
    KktHiInv P Feas obj pCutVal pb.hiWs := by
  refine ⟨hVal.hhiL, fun c => ⟨P.hi c, hVal.hhiDec c, ?_, (hVal.hzero c).2,
    fun β hF _ => (hFeasBox β hF c).2⟩⟩
  cases h : P.hi c with
  | none => trivial
  | some _ => exact Rat.le_refl

private theorem kktHiInv_set {P : UnifiedProb} {Feas : RVec P.p → Prop} {obj : RVec P.p → Rat}
    {pCutVal : Rat} {j : Nat} {hiWs : List (BitVec 64)} {hiN : BitVec 64} (hj : j < P.p)
    (hInv : KktHiInv P Feas obj pCutVal hiWs)
    (hhiF : f64IsFinite hiN = true) (hhiNN : 0 ≤ f64ValRat hiN)
    (hlt : fcmpLeaf .lt .d hiN (hiWs.getD j 0#64) = true)
    (hBd : ∀ β : RVec P.p, Feas β → obj β ≤ pCutVal → β ⟨j, hj⟩ ≤ f64ValRat hiN) :
    KktHiInv P Feas obj pCutVal (hiWs.set j hiN) := by
  have hhiL := hInv.1
  refine ⟨by simp [hhiL], fun c => ?_⟩
  by_cases hcj : c.val = j
  · have hcf : c = ⟨j, hj⟩ := Fin.ext hcj; subst hcf
    obtain ⟨oldOpt, hdecOld, hleOld, _, _⟩ := hInv.2 ⟨j, hj⟩
    refine ⟨some (f64ValRat hiN), ?_,
      hiOptLe_trans_kkt (obbt_hiOptLe_of_lt hdecOld hhiF hlt) hleOld, hhiNN,
      fun β hF hO => hBd β hF hO⟩
    rw [list_set_getD_eq _ _ _ _ _ (hhiL ▸ hj)]; simp [decodeHiBound, hhiF]
  · obtain ⟨hOpt, hdec, hle, h0, hbd⟩ := hInv.2 c
    refine ⟨hOpt, ?_, hle, h0, hbd⟩
    rw [list_set_getD_eq _ _ _ _ _ (hhiL ▸ hj)]; simp only [hcj, ↓reduceIte]; exact hdec

private theorem kktHiInv_finish {P : UnifiedProb} {Feas : RVec P.p → Prop} {obj : RVec P.p → Rat}
    {pCutVal : Rat} {ps : BwenL0C1ProbStruct} {pb : L0C1ProbBufs} {hiWs : List (BitVec 64)}
    (hVal : ValidatedL0C1Prob ps pb P) (hInv : KktHiInv P Feas obj pCutVal hiWs) :
    ∃ (hi' : Fin P.p → Option Rat) (hbox' : ∀ j, optBoundLe (P.lo j) (hi' j) = true),
      ValidatedL0C1Prob ps { pb with hiWs := hiWs } (unifiedProbWithHi P hi' hbox') ∧
      (∀ j : Fin P.p, hiOptLe (hi' j) (P.hi j) ∧ hiSat (hi' j) 0) ∧
      ∀ β : RVec P.p, Feas β → obj β ≤ pCutVal → ∀ j : Fin P.p, hiSat (hi' j) (β j) := by
  let hi' : Fin P.p → Option Rat := fun j => (decodeHiBound (hiWs.getD j.val 0#64)).getD none
  have hEx : ∀ j : Fin P.p,
      decodeHiBound (hiWs.getD j.val 0#64) = some (hi' j) ∧
      hiOptLe (hi' j) (P.hi j) ∧ hiSat (hi' j) 0 ∧
      ∀ β : RVec P.p, Feas β → obj β ≤ pCutVal → hiSat (hi' j) (β j) := by
    intro j
    obtain ⟨hOpt, hdec, hle, h0, hbd⟩ := hInv.2 j
    have heq : hi' j = hOpt := by dsimp only [hi']; rw [hdec]; rfl
    rw [heq]; exact ⟨hdec, hle, h0, hbd⟩
  have hbox' : ∀ j : Fin P.p, optBoundLe (P.lo j) (hi' j) = true := by
    intro j
    have hlo0 := (hVal.hzero j).1; have hhi0 := (hEx j).2.2.1
    cases hl : P.lo j <;> cases hh : hi' j <;>
      simp only [optBoundLe, decide_eq_true_eq, loSat, hiSat, hl, hh] at hlo0 hhi0 ⊢
    exact Rat.le_trans hlo0 hhi0
  refine ⟨hi', hbox', ?_, fun j => ⟨(hEx j).2.1, (hEx j).2.2.1⟩,
    fun β hF hO j => (hEx j).2.2.2 β hF hO⟩
  exact
    { hn := hVal.hn, hp := hVal.hp, hng := hVal.hng, hPng := hVal.hPng,
      hPkind := hVal.hPkind, hPgWeight := hVal.hPgWeight,
      hn1 := hVal.hn1, hnM := hVal.hnM, hp1 := hVal.hp1, hpM := hVal.hpM,
      hpXNe := hVal.hpXNe, hpYNe := hVal.hpYNe, hpLpNe := hVal.hpLpNe,
      hpLnNe := hVal.hpLnNe, hpRhoNe := hVal.hpRhoNe, hpLoNe := hVal.hpLoNe,
      hxL := hVal.hxL, hyL := hVal.hyL, hlpL := hVal.hlpL, hlnL := hVal.hlnL,
      hrhoL := hVal.hrhoL, hloL := hVal.hloL, hhiL := hInv.1,
      hxVal := hVal.hxVal, hyFin := hVal.hyFin, hlpFin := hVal.hlpFin,
      hlnFin := hVal.hlnFin, hrhoFin := hVal.hrhoFin, hloDec := hVal.hloDec,
      hhiDec := fun j => (hEx j).1,
      hzero := fun j => ⟨(hVal.hzero j).1, (hEx j).2.2.1⟩ }

private theorem f64_nonneg_of_gt_zero {v : BitVec 64} (hF : f64IsFinite v = true)
    (hgt : fcmpLeaf .gt .d v 0#64 = true) : 0 ≤ f64ValRat v := by
  have h := (fcmpLeaf_eq_rat_gt hF f64IsFinite_zero).mp hgt
  rw [f64ValRat_zero] at h
  exact Rat.le_of_lt h

private theorem f64_lt_zero_of_cmp {v : BitVec 64} (hF : f64IsFinite v = true)
    (hlt : fcmpLeaf .lt .d v 0#64 = true) : f64ValRat v < 0 := by
  have h := (fcmpLeaf_eq_rat_lt hF f64IsFinite_zero).mp hlt
  rwa [f64ValRat_zero] at h

private theorem f64_ge_zero_of_not_lt {v : BitVec 64} (hF : f64IsFinite v = true)
    (hnlt : fcmpLeaf .lt .d v 0#64 = false) : 0 ≤ f64ValRat v := by
  have hnot : ¬ (f64ValRat v < f64ValRat 0#64) := fun h => by
    have h1 := (fcmpLeaf_eq_rat_lt hF f64IsFinite_zero).mpr h
    rw [hnlt] at h1; cases h1
  rw [f64ValRat_zero] at hnot
  grind

private theorem kkt_w2n_wf {n p M md : Nat} {sb0 : L0C1Bufs} {w2n' : List (BitVec 64)}
    (hsb : L0C1BufsWf n p M md sb0) (hw : w2n'.length = 2 * n) :
    L0C1BufsWf n p M md { sb0 with w2nWs := w2n' } :=
  ⟨hsb.1, hsb.2.1, hw, hsb.2.2.2.1, hsb.2.2.2.2.1, hsb.2.2.2.2.2.1, hsb.2.2.2.2.2.2.1,
    hsb.2.2.2.2.2.2.2.1, hsb.2.2.2.2.2.2.2.2.1, hsb.2.2.2.2.2.2.2.2.2.1,
    hsb.2.2.2.2.2.2.2.2.2.2.1, hsb.2.2.2.2.2.2.2.2.2.2.2.1,
    hsb.2.2.2.2.2.2.2.2.2.2.2.2.1, hsb.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hsb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hsb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

/-! ## 3. Split WP & Full Proof for `l0c1_obbt_apply_kkt` (`<= std3`) -/

private c0_subexpr! kktAfterUSub from l0c1_obbt_apply_kkt_body at
  [to_loop 2, body 0, to_jnz 1, jnzF]

private theorem kkt_apply_after_u_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hDivHi : Γ.Has "f64_div_hi" f64DivHiSpec)
    (hSqrtHi : Γ.Has "f64_sqrt_hi" f64SqrtHiSpec)
    (hDot : Γ.Has "iv_dot_f64" ivDotF64Spec)
    (hNorm : Γ.Has "iv_norm2_sq_f64" ivNorm2SqF64Spec)
    {rHi stPtr kBV jBV tloK thiK : BitVec 64}
    {ps : BwenL0C1ProbStruct} {pb : L0C1ProbBufs} {P : UnifiedProb}
    {st0 : BwenL0C1StateStruct} {θ : RVec P.n}
    {Feas : RVec P.p → Prop} {obj : RVec P.p → Rat} {pCutVal : Rat}
    {hiWsK yhWs uWsI : List (BitVec 64)} {Rrest : Mem 64 → Prop} {mI : Mem 64}
    {Jk : Cont [i64]}
    (hVal : ValidatedL0C1Prob ps pb P)
    (hLoAll0 : ∀ j : Fin P.p, P.lo j = some 0)
    (hXAllNN : ∀ (i : Fin P.n) (j : Fin P.p), 0 ≤ P.X i j)
    (hFeasBox : ∀ β : RVec P.p, Feas β → P.BoxFeas β)
    (hrF : f64IsFinite rHi = true) (hrNN : 0 ≤ f64ValRat rHi)
    (hSph : ∀ β : RVec P.p, Feas β → obj β ≤ pCutVal →
      normSq (vecSub (P.matVec β) (vecSub P.y θ)) ≤ ratSq (f64ValRat rHi))
    (hyhL : yhWs.length = P.n)
    (hyhEnc : ∀ i : Fin P.n,
      f64IsFinite (yhWs.getD i.val 0#64) = true ∧ P.y i - θ i ≤ f64ValRat (yhWs.getD i.val 0#64))
    (hjLt : jBV.toNat < P.p)
    (huL : uWsI.length = P.n)
    (huNN : ∀ i : Fin P.n,
      f64IsFinite (uWsI.getD i.val 0#64) = true ∧ 0 ≤ f64ValRat (uWsI.getD i.val 0#64))
    (hInvK : KktHiInv P Feas obj pCutVal hiWsK)
    (hmI :
      (array64 (ps.pX + jBV * ps.n * 8#64) ((pb.xWs.drop (jBV.toNat * P.n)).take P.n) ⋆
        array64 ps.pHi hiWsK ⋆
        kktStCells stPtr st0 st0.cert.err_code tloK thiK st0.curPos ⋆
        array64 st0.pWork2n yhWs ⋆ array64 (st0.pWork2n + ps.n * 8#64) uWsI ⋆ Rrest) mI)
    (hFail : ∀ (errC tlo thi : BitVec 64) (m' : Mem 64),
      (array64 (ps.pX + jBV * ps.n * 8#64) ((pb.xWs.drop (jBV.toNat * P.n)).take P.n) ⋆
        array64 ps.pHi hiWsK ⋆
        kktStCells stPtr st0 errC tlo thi st0.curPos ⋆
        array64 st0.pWork2n yhWs ⋆ array64 (st0.pWork2n + ps.n * 8#64) uWsI ⋆ Rrest) m' →
      Q (false, ()) m')
    (hJkNext : ∀ (tloN thiN : BitVec 64) (hiWsN : List (BitVec 64)) (m' : Mem 64),
      (array64 (ps.pX + jBV * ps.n * 8#64) ((pb.xWs.drop (jBV.toNat * P.n)).take P.n) ⋆
        array64 ps.pHi hiWsN ⋆
        kktStCells stPtr st0 st0.cert.err_code tloN thiN st0.curPos ⋆
        array64 st0.pWork2n yhWs ⋆ array64 (st0.pWork2n + ps.n * 8#64) uWsI ⋆ Rrest) m' →
      KktHiInv P Feas obj pCutVal hiWsN →
      Jk (kBV + 1#64, ()) m') :
    wp Γ Q X (kktAfterUSub rHi ps.pHi stPtr ps.n st0.pWork2n (st0.pWork2n + ps.n * 8#64)
      (Jk, ()) kBV jBV (ps.pX + jBV * ps.n * 8#64)) mI := by
  unfold kktAfterUSub
  have hPn := hVal.hn; have hnM := hVal.hnM
  have hn58 : ps.n.toNat < 2 ^ 58 := Nat.lt_of_le_of_lt (hPn ▸ hnM) (d_true rfl)
  let jF : Fin P.p := ⟨jBV.toNat, hjLt⟩
  let xCol := (pb.xWs.drop (jBV.toNat * P.n)).take P.n
  have hxColL : xCol.length = P.n := col_take_len hVal.hxL hjLt
  have hhiKL : hiWsK.length = P.p := hInvK.1
  let Rdot : Mem 64 → Prop :=
    array64 (ps.pX + jBV * ps.n * 8#64) xCol ⋆ array64 ps.pHi hiWsK ⋆
    kktStNoTmp stPtr st0 st0.cert.err_code st0.curPos ⋆
    array64 st0.pWork2n yhWs ⋆ array64 (st0.pWork2n + ps.n * 8#64) uWsI ⋆ Rrest
  sym =>
    fsteps_nogrp
    ftactic =>
      refine head_wp_call
        (vs := (st0.pWork2n + ps.n * 8#64, ps.pX + jBV * ps.n * 8#64, ps.n,
          stPtr + 40#64, stPtr + 48#64, ())) rfl
        (hDot (st0.pWork2n + ps.n * 8#64, ps.pX + jBV * ps.n * 8#64, ps.n,
          stPtr + 40#64, stPtr + 48#64, ()) mI _ X
          ⟨uWsI, xCol, tloK, thiK, Rdot,
            by dsimp only [Rdot, kktStNoTmp, xCol]; fperm hmI,
            fun mR hmR =>
              ⟨⟨array64 (ps.pX + jBV * ps.n * 8#64) xCol ⋆ array64 ps.pHi hiWsK ⋆
                  kktStNoTmp stPtr st0 st0.cert.err_code st0.curPos ⋆
                  array64 st0.pWork2n yhWs ⋆ Rrest, by dsimp only [Rdot] at hmR; fperm hmR⟩,
               ⟨array64 ps.pHi hiWsK ⋆ kktStNoTmp stPtr st0 st0.cert.err_code st0.curPos ⋆
                  array64 st0.pWork2n yhWs ⋆ array64 (st0.pWork2n + ps.n * 8#64) uWsI ⋆ Rrest,
                  by dsimp only [Rdot] at hmR; fperm hmR⟩⟩,
            huL.trans hPn.symm, hxColL.trans hPn.symm, hn58,
            fun ok1 uxLo uxHi m1 hm1 hok1 => ?_⟩)
      have hm1' : (array64 (ps.pX + jBV * ps.n * 8#64) xCol ⋆ array64 ps.pHi hiWsK ⋆
          kktStCells stPtr st0 st0.cert.err_code uxLo uxHi st0.curPos ⋆
          array64 st0.pWork2n yhWs ⋆ array64 (st0.pWork2n + ps.n * 8#64) uWsI ⋆ Rrest) m1 := by
        dsimp only [Rdot] at hm1; rw [kktStCells_split_tmp]; fperm hm1
      clear hm1 hmI
      cases ok1
      · sym => fsteps; tactic => exact hFail 5#64 uxLo uxHi _ (by dsimp only [xCol] at *; fperm)
      obtain ⟨huxLoF, _, hfin1, huxLoLe, _⟩ := hok1 rfl
      have huxDotEq : dot (fun i : Fin ps.n.toNat => f64ValRat (uWsI.getD i.val 0#64))
          (fun i : Fin ps.n.toNat => f64ValRat (xCol.getD i.val 0#64)) =
          dot (fun i : Fin P.n => f64ValRat (uWsI.getD i.val 0#64)) (P.col jF) := by
        have hf : ∀ (n' : Nat) (hE : n' = P.n)
            (hf1 : ∀ i : Fin n', f64IsFinite (xCol.getD i.val 0#64) = true),
            dot (fun i : Fin n' => f64ValRat (uWsI.getD i.val 0#64))
              (fun i : Fin n' => f64ValRat (xCol.getD i.val 0#64)) =
              dot (fun i : Fin P.n => f64ValRat (uWsI.getD i.val 0#64)) (P.col jF) := by
          intro n' hE hf1; subst hE; unfold dot UnifiedProb.col
          refine finSum_congr fun i => ?_
          have hxf : f64IsFinite (pb.xWs.getD (jBV.toNat * P.n + i.val) 0#64) = true := by
            have h := hf1 i; dsimp only [xCol] at h; rwa [col_take_getD i.isLt] at h
          dsimp only [xCol]; rw [col_take_getD i.isLt, hVal.hxVal i jF hxf]
        exact hf ps.n.toNat hPn (fun i => (hfin1 i).2)
      rw [huxDotEq] at huxLoLe
      let Rnorm : Mem 64 → Prop :=
        array64 (ps.pX + jBV * ps.n * 8#64) xCol ⋆ array64 ps.pHi hiWsK ⋆
        kktStNoTmp stPtr st0 st0.cert.err_code st0.curPos ⋆
        array64 st0.pWork2n yhWs ⋆ Rrest
      sym =>
        fsteps_nogrp
        ftactic =>
          refine head_wp_call
            (vs := (st0.pWork2n + ps.n * 8#64, ps.n, stPtr + 40#64, stPtr + 48#64, ())) rfl
            (hNorm (st0.pWork2n + ps.n * 8#64, ps.n, stPtr + 40#64, stPtr + 48#64, ()) m1 _ X
              ⟨uWsI, uxLo, uxHi, Rnorm,
                by dsimp only [Rnorm, kktStNoTmp]; fperm hm1',
                huL.trans hPn.symm, hn58,
                fun ok2 u2Lo u2Hi m2 hm2 hok2 => ?_⟩)
          have hm2' : (array64 (ps.pX + jBV * ps.n * 8#64) xCol ⋆ array64 ps.pHi hiWsK ⋆
              kktStCells stPtr st0 st0.cert.err_code u2Lo u2Hi st0.curPos ⋆
              array64 st0.pWork2n yhWs ⋆ array64 (st0.pWork2n + ps.n * 8#64) uWsI ⋆ Rrest) m2 := by
            dsimp only [Rnorm] at hm2; rw [kktStCells_split_tmp]; fperm hm2
          clear hm2 hm1'
          cases ok2
          · sym => fsteps; tactic => exact hFail 5#64 u2Lo u2Hi _ (by dsimp only [xCol] at *; fperm)
          obtain ⟨_, _, _, _, _, hu2HiGe⟩ := hok2 rfl
          have hu2Eq : normSq (fun i : Fin ps.n.toNat => f64ValRat (uWsI.getD i.val 0#64)) =
              normSq (fun i : Fin P.n => f64ValRat (uWsI.getD i.val 0#64)) := by
            have hf : ∀ (n' : Nat) (hE : n' = P.n),
                normSq (fun i : Fin n' => f64ValRat (uWsI.getD i.val 0#64)) =
                normSq (fun i : Fin P.n => f64ValRat (uWsI.getD i.val 0#64)) := by
              intro n' hE; subst hE; rfl
            exact hf ps.n.toNat hPn
          rw [hu2Eq] at hu2HiGe
          sym =>
            fsteps_nogrp
            ftactic =>
              refine head_wp_call
                (vs := (st0.pWork2n + ps.n * 8#64, st0.pWork2n, ps.n,
                  stPtr + 40#64, stPtr + 48#64, ())) rfl
                (hDot (st0.pWork2n + ps.n * 8#64, st0.pWork2n, ps.n,
                  stPtr + 40#64, stPtr + 48#64, ()) m2 _ X
                  ⟨uWsI, yhWs, u2Lo, u2Hi, Rdot,
                    by dsimp only [Rdot, kktStNoTmp]; fperm hm2',
                    fun mR hmR =>
                      ⟨⟨array64 (ps.pX + jBV * ps.n * 8#64) xCol ⋆ array64 ps.pHi hiWsK ⋆
                          kktStNoTmp stPtr st0 st0.cert.err_code st0.curPos ⋆
                          array64 st0.pWork2n yhWs ⋆ Rrest, by dsimp only [Rdot] at hmR; fperm hmR⟩,
                       ⟨array64 (ps.pX + jBV * ps.n * 8#64) xCol ⋆ array64 ps.pHi hiWsK ⋆
                          kktStNoTmp stPtr st0 st0.cert.err_code st0.curPos ⋆
                          array64 (st0.pWork2n + ps.n * 8#64) uWsI ⋆ Rrest,
                          by dsimp only [Rdot] at hmR; fperm hmR⟩⟩,
                    huL.trans hPn.symm, hyhL.trans hPn.symm, hn58,
                    fun ok3 uyLo uyHi m3 hm3 hok3 => ?_⟩)
              have hm3' : (array64 (ps.pX + jBV * ps.n * 8#64) xCol ⋆ array64 ps.pHi hiWsK ⋆
                  kktStCells stPtr st0 st0.cert.err_code uyLo uyHi st0.curPos ⋆
                  array64 st0.pWork2n yhWs ⋆ array64 (st0.pWork2n + ps.n * 8#64) uWsI ⋆
                  Rrest) m3 := by
                dsimp only [Rdot] at hm3; rw [kktStCells_split_tmp]; fperm hm3
              clear hm3 hm2'
              cases ok3
              · sym => fsteps; tactic =>
                  exact hFail 5#64 uyLo uyHi _ (by dsimp only [xCol] at *; fperm)
              obtain ⟨_, _, _, _, huyHiGe⟩ := hok3 rfl
              have huyDotEq : dot (fun i : Fin ps.n.toNat => f64ValRat (uWsI.getD i.val 0#64))
                  (fun i : Fin ps.n.toNat => f64ValRat (yhWs.getD i.val 0#64)) =
                  dot (fun i : Fin P.n => f64ValRat (uWsI.getD i.val 0#64))
                    (fun i : Fin P.n => f64ValRat (yhWs.getD i.val 0#64)) := by
                have hf : ∀ (n' : Nat) (hE : n' = P.n),
                    dot (fun i : Fin n' => f64ValRat (uWsI.getD i.val 0#64))
                      (fun i : Fin n' => f64ValRat (yhWs.getD i.val 0#64)) =
                    dot (fun i : Fin P.n => f64ValRat (uWsI.getD i.val 0#64))
                      (fun i : Fin P.n => f64ValRat (yhWs.getD i.val 0#64)) := by
                  intro n' hE; subst hE; rfl
                exact hf ps.n.toNat hPn
              rw [huyDotEq] at huyHiGe
              sym =>
                fsteps_nogrp
                fstep
                ftactic =>
                  have hNextK : ∀ (hiWsN : List (BitVec 64)) (m' : Mem 64),
                      (array64 (ps.pX + jBV * ps.n * 8#64) xCol ⋆ array64 ps.pHi hiWsN ⋆
                        kktStCells stPtr st0 st0.cert.err_code uyLo uyHi st0.curPos ⋆
                        array64 st0.pWork2n yhWs ⋆ array64 (st0.pWork2n + ps.n * 8#64) uWsI ⋆
                        Rrest) m' →
                      KktHiInv P Feas obj pCutVal hiWsN → J () m' := by
                    intro hiWsN m' hm' hI'
                    apply hJ () m'
                    sym => fsteps; tactic => exact hJkNext uyLo uyHi hiWsN m' hm' hI'
                  clear hJ
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        have huxPos : 0 < f64ValRat uxLo :=
                          f64Pos_of_gt_1e18 huxLoF (by assumption)
                        sym =>
                          fcall hSqrtHi; rename_i unormHi hSqrt
                          fcall hMulHi; rename_i prodHi hMul
                          fcall hAddHi; rename_i numHi hAdd
                          fcall hDivHi; rename_i hiN hDiv
                          fsteps_nogrp
                          ftactic =>
                            refine wp_join_group (ts := [f64])
                              (fun _ m' => J () m')
                              (fun _ _ m' h => ?_)
                              (fun Jfin hJfin => ?_)
                            · sym => fsteps; tactic => exact h
                            · sym =>
                                fsteps_nogrp
                                · ftactic =>
                                    have hhiF : f64IsFinite hiN = true :=
                                      (f64IsFinite_iff_expMask hiN).mpr (by assumption)
                                    have hLoNN : UnifiedLoNonneg P :=
                                      fun c => ⟨0, hLoAll0 c, Rat.le_refl⟩
                                    have ⟨_, hStepBd⟩ := kkt_obbt_f64_step_sound P (Feas := Feas)
                                      (obj := obj) (θ := θ) (yhHi := fun i => yhWs.getD i.val 0#64)
                                      (u := fun i => uWsI.getD i.val 0#64) (pRef := pCutVal)
                                      (rSq := ratSq (f64ValRat rHi)) jF hXAllNN hLoNN hFeasBox
                                      hrF hrNN Rat.le_refl hSph hyhEnc huNN huxPos huxLoLe hu2HiGe
                                      huyHiGe hSqrt hMul hAdd hDiv hhiF
                                    refine wp_join_group (ts := [f64])
                                      (fun (hiC, ()) mC =>
                                        mC = m3 ∧ hiC = kktClampHiBit hiN)
                                      (fun _ (hiC, ()) mC ⟨hmCEq, hhiCEq⟩ => ?_)
                                      (fun Jcl hJcl => ?_)
                                    · subst hmCEq; subst hhiCEq
                                      obtain ⟨hCFin, hCVal, hCNN⟩ := kktClampHiBit_sound hhiF
                                      refine wp_join_group (ts := [])
                                        (fun () m' => J () m')
                                        (fun _ () m' h => ?_)
                                        (fun Jst hJst => ?_)
                                      · sym => fsteps; tactic => exact h
                                      · sym =>
                                          fsteps_nogrp
                                          · tactic =>
                                              rename_i pkHi hpkHi _ hmHi
                                              rw [hpkHi] at hmHi
                                              have hltRaw : fcmpLeaf .lt .d (kktClampHiBit hiN)
                                                  (hiWsK.getD jBV.toNat 0#64) = true := by
                                                rw [← getElem_eq_getD hiWsK 0#64 (i := jBV.toNat)
                                                  (hhiKL ▸ hjLt) rfl]
                                                assumption
                                              refine hNextK
                                                (hiWsK.set jBV.toNat (kktClampHiBit hiN))
                                                _ (fperm% hmHi) ?_
                                              exact kktHiInv_set hjLt hInvK hCFin hCNN hltRaw
                                                (fun β hF hO => hCVal.symm ▸ hStepBd β hF hO)
                                          · tactic => exact hNextK hiWsK mC hm3' hInvK
                                    · sym =>
                                        fsteps_nogrp
                                        · tactic =>
                                            have hlt0 : f64ValRat hiN < 0 :=
                                              f64_lt_zero_of_cmp hhiF (by assumption)
                                            refine ⟨rfl, ?_⟩
                                            unfold kktClampHiBit; simp [hlt0]
                                        · tactic =>
                                            have hge0 : 0 ≤ f64ValRat hiN :=
                                              f64_ge_zero_of_not_lt hhiF (by assumption)
                                            have hnlt : ¬ (f64ValRat hiN < 0) := by grind
                                            refine ⟨rfl, ?_⟩
                                            unfold kktClampHiBit; simp [hnlt]
                                · tactic => exact hNextK hiWsK m3 hm3' hInvK
                    · tactic => exact hNextK hiWsK m3 hm3' hInvK

public theorem l0c1_obbt_apply_kkt_wp (Γ : Env)
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hDivHi : Γ.Has "f64_div_hi" f64DivHiSpec)
    (hSqrtHi : Γ.Has "f64_sqrt_hi" f64SqrtHiSpec)
    (hDot : Γ.Has "iv_dot_f64" ivDotF64Spec)
    (hNorm : Γ.Has "iv_norm2_sq_f64" ivNorm2SqF64Spec) :
    ∀ xs m Q X, l0c1ObbtApplyKktSpec xs m Q X →
      Func.wp Γ l0c1_obbt_apply_kkt_body xs m Q X := by
  intro ⟨probPtr, kktWPtr, nKktBV, rHi, effHiPtr, stPtr, ⟨⟩⟩ m Q X
    ⟨ps, pb, P, kktWs, st0, sb0, θ, Feas, obj, pCutVal, R,
      hm, hKktRo, hVal, hsbWf, heffEq, hnKktLe, hkktL,
      hLoAll0, hXAllNN, hFeasBox, hrF, hrNN, hSph, hyhEnc0, hQ⟩
  subst heffEq
  unfold Func.wp l0c1_obbt_apply_kkt_body
  have hPn := hVal.hn; have hPp := hVal.hp; have hnM := hVal.hnM; have hpM := hVal.hpM
  have hw2nL : sb0.w2nWs.length = 2 * P.n := hsbWf.2.2.1
  let yhWs := sb0.w2nWs.take P.n
  let uWs0 := sb0.w2nWs.drop P.n
  have hyhL : yhWs.length = P.n := by
    simp only [yhWs, List.length_take, hw2nL]
    exact Nat.min_eq_left (Nat.le_mul_of_pos_left _ (d_true rfl))
  have hu0L : uWs0.length = P.n := by
    simp only [uWs0, List.length_drop, hw2nL]; rw [Nat.two_mul, Nat.add_sub_cancel_left]
  have hyhEnc : ∀ i : Fin P.n,
      f64IsFinite (yhWs.getD i.val 0#64) = true ∧
      P.y i - θ i ≤ f64ValRat (yhWs.getD i.val 0#64) := by
    intro i; dsimp only [yhWs]
    rw [list_getD_take_lt _ _ _ _ i.isLt]; exact hyhEnc0 i
  have hw2nSplit : array64 st0.pWork2n sb0.w2nWs =
      (array64 st0.pWork2n yhWs ⋆ array64 (st0.pWork2n + ps.n * 8#64) uWs0) := by
    rw [obbt_ptr_eq hPn (Nat.lt_of_le_of_lt hnM (d_true rfl))]
    exact array64_split_at st0.pWork2n sb0.w2nWs P.n
      (hw2nL ▸ Nat.le_mul_of_pos_left _ (d_true rfl))
  have hw2nJoin : ∀ uWs : List (BitVec 64),
      (array64 st0.pWork2n yhWs ⋆ array64 (st0.pWork2n + ps.n * 8#64) uWs) =
        array64 st0.pWork2n (yhWs ++ uWs) := by
    intro uWs
    rw [array64_append, hyhL, obbt_ptr_eq hPn (Nat.lt_of_le_of_lt hnM (d_true rfl))]
  let Rsh : Mem 64 → Prop :=
    Shield (array64 ps.pY pb.yWs ⋆ array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
      array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆
      array64 st0.pPoolPHi sb0.poolPHiWs ⋆ array64 st0.pPoolBeta sb0.poolBetaWs ⋆
      array64 st0.pColNormHi sb0.colNormHiWs ⋆ array (t := i8) st0.pColNormOk sb0.colNormOkBs ⋆
      array (t := i8) st0.pStackAssign sb0.stackAssignBs ⋆ array64 st0.pStackMm sb0.stackMmWs ⋆
      array (t := i8) st0.pTileAssign sb0.tileAssignBs ⋆ array64 st0.pTileTheta sb0.tileThetaWs ⋆
      array64 st0.pTileF64 sb0.tileF64Ws ⋆ array64 st0.pTileU64 sb0.tileU64Ws ⋆
      array64 st0.pTileClG sb0.tileClGWs ⋆ array64 st0.pTileMpMax sb0.tileMpMaxWs ⋆
      array64 st0.pTileMpCnt sb0.tileMpCntWs ⋆ array64 st0.pCjBuf sb0.cjWs ⋆
      array64 st0.pTmpBeta sb0.tmpBetaWs)
  have hmUnp : (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
      ps.pRho, ps.pLo, ps.pHi] ⋆ array64 ps.pX pb.xWs ⋆ array64 ps.pHi pb.hiWs ⋆
      kktStCells stPtr st0 st0.cert.err_code st0.cert.tmp_lo st0.cert.tmp_hi st0.curPos ⋆
      array64 st0.pWork2n yhWs ⋆ array64 (st0.pWork2n + ps.n * 8#64) uWs0 ⋆ Rsh ⋆ R) m := by
    unfold L0C1ProbMem BwenL0C1ProbMem BwenL0C1ProbStruct.toWords L0C1StateMem at hm
    rw [l0c1StMem_split_kkt, hw2nSplit] at hm
    dsimp only [Rsh]; unfold Shield; fperm hm
  obtain ⟨Pkkt, hmKkt, hRejKkt⟩ := norm_ro_split
    (A := array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
      ps.pRho, ps.pLo, ps.pHi] ⋆ array64 ps.pX pb.xWs ⋆ array64 ps.pHi pb.hiWs ⋆
      kktStCells stPtr st0 st0.cert.err_code st0.cert.tmp_lo st0.cert.tmp_hi st0.curPos ⋆
      array64 st0.pWork2n yhWs ⋆ array64 (st0.pWork2n + ps.n * 8#64) uWs0 ⋆ Rsh)
    (R := R) (ptr := kktWPtr) (ws := kktWs) (m := m) (fperm% hmUnp) hKktRo
  have hPack : ∀ (errC tlo thi : BitVec 64) (hiWs uWs : List (BitVec 64)) (m' : Mem 64),
      (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg, ps.pRho,
        ps.pLo, ps.pHi] ⋆ array64 ps.pX pb.xWs ⋆ array64 ps.pHi hiWs ⋆
        kktStCells stPtr st0 errC tlo thi st0.curPos ⋆
        array64 st0.pWork2n yhWs ⋆ array64 (st0.pWork2n + ps.n * 8#64) uWs ⋆ Rsh ⋆
        array64 kktWPtr kktWs ⋆ Pkkt) m' →
      (L0C1ProbMem probPtr ps { pb with hiWs := hiWs } ⋆
        L0C1StateMem stPtr
          { st0 with cert := { st0.cert with err_code := errC, tmp_lo := tlo, tmp_hi := thi } }
          { sb0 with w2nWs := yhWs ++ uWs } ⋆ R) m' := by
    intro errC tlo thi hiWs uWs m' hm'
    have h1 := hRejKkt _ m' (fperm% hm')
    unfold L0C1ProbMem BwenL0C1ProbMem BwenL0C1ProbStruct.toWords L0C1StateMem
    rw [← l0c1StMem_join_kkt stPtr st0 errC tlo thi st0.curPos, ← hw2nJoin uWs]
    dsimp only [Rsh] at h1; unfold Shield at h1; fperm h1
  clear hm hmUnp
  have h0BV : ((0 : BitVec 64)).toNat = 0 := rfl
  have h1BV : (1#64 : BitVec 64).toNat = 1 := rfl
  have h2BV : (2#64 : BitVec 64).toNat = 2 := rfl
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_loop_inv (ts := [i64])
        (fun (kBV, ()) mK =>
          ∃ (tloK thiK : BitVec 64) (hiWsK uWsK : List (BitVec 64)),
            (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
              ps.pRho, ps.pLo, ps.pHi] ⋆ array64 ps.pX pb.xWs ⋆ array64 ps.pHi hiWsK ⋆
              kktStCells stPtr st0 st0.cert.err_code tloK thiK st0.curPos ⋆
              array64 st0.pWork2n yhWs ⋆ array64 (st0.pWork2n + ps.n * 8#64) uWsK ⋆ Rsh ⋆
              array64 kktWPtr kktWs ⋆ Pkkt) mK ∧
            uWsK.length = P.n ∧ kBV.toNat ≤ nKktBV.toNat ∧ KktHiInv P Feas obj pCutVal hiWsK)
        (fun (kBV, ()) _ => nKktBV.toNat - kBV.toNat)
        (fun Jk hJk => by sym => fsteps; tactic =>
          exact ⟨st0.cert.tmp_lo, st0.cert.tmp_hi, pb.hiWs, uWs0, fperm% hmKkt, hu0L,
            Nat.zero_le _, kktHiInv_init hVal hFeasBox⟩)
        (fun Jk (kBV, ()) mK ⟨tloK, thiK, hiWsK, uWsK, hmK, huKL, hkLe, hInvK⟩ ihK => ?_)
      by_cases hkDone : nKktBV.toNat ≤ kBV.toNat
      · sym => fsteps; tactic =>
          refine hQ true hiWsK (yhWs ++ uWsK) st0.cert.err_code tloK thiK mK
            hInvK.1 (by rw [List.length_append, hyhL, huKL, Nat.two_mul])
            (hPack st0.cert.err_code tloK thiK hiWsK uWsK mK hmK) ?_
          intro _; exact kktHiInv_finish hVal hInvK
      · have hkLt : kBV.toNat < nKktBV.toNat := Nat.lt_of_not_ge hkDone
        have hkLtP : kBV.toNat < P.p := Nat.lt_of_lt_of_le hkLt hnKktLe
        have hk1 := bv64_add1_toNat kBV
          (Nat.lt_trans (Nat.succ_lt_succ (Nat.lt_of_lt_of_le hkLtP hpM)) (d_true rfl))
        have h2k1Lt : 2 * kBV.toNat + 1 < kktWs.length := hkktL ▸ n_mul2_add1_lt hkLt
        have h2kLt : 2 * kBV.toNat < kktWs.length := Nat.lt_trans (Nat.lt_succ_self _) h2k1Lt
        have h2kLt64 : 2 * kBV.toNat + 1 < 2 ^ 64 :=
          Nat.lt_of_lt_of_le h2k1Lt (hkktL ▸ Nat.le_trans (Nat.mul_le_mul_left 2
            (Nat.le_trans hnKktLe hpM)) (d_true rfl))
        have h2kToNat : (2#64 * kBV).toNat = 2 * kBV.toNat := by
          rw [BitVec.toNat_mul, h2BV, Nat.mod_eq_of_lt (Nat.lt_trans (Nat.lt_succ_self _) h2kLt64)]
        have h2k1ToNat : (2#64 * kBV + 1#64).toNat = 2 * kBV.toNat + 1 := by
          rw [BitVec.toNat_add, h2kToNat, h1BV, Nat.mod_eq_of_lt h2kLt64]
        let jBV := kktWs[2 * kBV.toNat]'h2kLt
        sym =>
          fsteps_nogrp
          fstep
          ftactic =>
            have hErrBad : J () mK := by
              apply hJ () mK
              sym => fsteps; tactic =>
                exact hQ false hiWsK (yhWs ++ uWsK) 8#64 tloK thiK _
                  hInvK.1 (by rw [List.length_append, hyhL, huKL, Nat.two_mul])
                  (hPack 8#64 tloK thiK hiWsK uWsK _ (by fperm)) (fun h => nomatch h)
            clear hJ
            sym =>
              fsteps_nogrp
              ftactic =>
                have hjLt : jBV.toNat < P.p := hPp ▸ (by assumption)
                have hXColSplit := array64_col_split (base := ps.pX) hVal.hxL hjLt hPn hnM hpM
                let xCol := (pb.xWs.drop (jBV.toNat * P.n)).take P.n
                have hxColL : xCol.length = P.n := col_take_len hVal.hxL hjLt
                let Rinner : Mem 64 → Prop :=
                  array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
                    ps.pRho, ps.pLo, ps.pHi] ⋆
                  array64 ps.pX (pb.xWs.take (jBV.toNat * P.n)) ⋆
                  array64 (ps.pX + BitVec.ofNat 64 (8 * (jBV.toNat * P.n + P.n)))
                    (pb.xWs.drop (jBV.toNat * P.n + P.n)) ⋆
                  Rsh ⋆ array64 kktWPtr kktWs ⋆ Pkkt
                have hmSplit : (array64 (ps.pX + jBV * ps.n * 8#64) xCol ⋆ array64 ps.pHi hiWsK ⋆
                    kktStCells stPtr st0 st0.cert.err_code tloK thiK st0.curPos ⋆
                    array64 st0.pWork2n yhWs ⋆ array64 (st0.pWork2n + ps.n * 8#64) uWsK ⋆
                    Rinner) mK := by
                  rw [hXColSplit] at hmK; dsimp only [xCol, Rinner]; fperm hmK
                have hUnsplit : ∀ (errC tlo thi : BitVec 64) (hiWs uWs : List (BitVec 64))
                    (m' : Mem 64),
                    (array64 (ps.pX + jBV * ps.n * 8#64) xCol ⋆ array64 ps.pHi hiWs ⋆
                      kktStCells stPtr st0 errC tlo thi st0.curPos ⋆
                      array64 st0.pWork2n yhWs ⋆ array64 (st0.pWork2n + ps.n * 8#64) uWs ⋆
                      Rinner) m' →
                    (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
                      ps.pRho, ps.pLo, ps.pHi] ⋆ array64 ps.pX pb.xWs ⋆ array64 ps.pHi hiWs ⋆
                      kktStCells stPtr st0 errC tlo thi st0.curPos ⋆
                      array64 st0.pWork2n yhWs ⋆ array64 (st0.pWork2n + ps.n * 8#64) uWs ⋆ Rsh ⋆
                      array64 kktWPtr kktWs ⋆ Pkkt) m' := by
                  intro errC tlo thi hiWs uWs m' hm'
                  dsimp only [Rinner, xCol] at hm'; rw [hXColSplit]; fperm hm'
                clear hmK hErrBad
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    refine wp_loop_inv (ts := [i64])
                      (fun (iBV, ()) mI =>
                        ∃ uWsI : List (BitVec 64),
                          (array64 (ps.pX + jBV * ps.n * 8#64) xCol ⋆ array64 ps.pHi hiWsK ⋆
                            kktStCells stPtr st0 st0.cert.err_code tloK thiK st0.curPos ⋆
                            array64 st0.pWork2n yhWs ⋆ array64 (st0.pWork2n + ps.n * 8#64) uWsI ⋆
                            Rinner) mI ∧
                          uWsI.length = P.n ∧ iBV.toNat ≤ P.n ∧
                          ∀ idx : Fin P.n, idx.val < iBV.toNat →
                            f64IsFinite (uWsI.getD idx.val 0#64) = true ∧
                            0 ≤ f64ValRat (uWsI.getD idx.val 0#64))
                      (fun (iBV, ()) _ => P.n - iBV.toNat)
                      (fun Ji hJi => by sym => fsteps; tactic =>
                        exact ⟨uWsK, hmSplit, huKL, Nat.zero_le _,
                          fun _ h => absurd h (Nat.not_lt_zero _)⟩)
                      (fun Ji (iBV, ()) mI ⟨uWsI, hmI, huIL, hiLe, huSo⟩ ihI => ?_)
                    by_cases hiDone : P.n ≤ iBV.toNat
                    · have huAll : ∀ idx : Fin P.n,
                          f64IsFinite (uWsI.getD idx.val 0#64) = true ∧
                          0 ≤ f64ValRat (uWsI.getD idx.val 0#64) :=
                        fun idx => huSo idx (Nat.lt_of_lt_of_le idx.isLt hiDone)
                      have hw2nIL : (yhWs ++ uWsI).length = 2 * P.n := by
                        rw [List.length_append, hyhL, huIL, Nat.two_mul]
                      have hFailI : ∀ (errC tlo thi : BitVec 64) (m' : Mem 64),
                          (array64 (ps.pX + jBV * ps.n * 8#64)
                            ((pb.xWs.drop (jBV.toNat * P.n)).take P.n) ⋆ array64 ps.pHi hiWsK ⋆
                            kktStCells stPtr st0 errC tlo thi st0.curPos ⋆
                            array64 st0.pWork2n yhWs ⋆ array64 (st0.pWork2n + ps.n * 8#64) uWsI ⋆
                            Rinner) m' → Q (false, ()) m' :=
                        fun errC tlo thi m' hm' =>
                          hQ false hiWsK (yhWs ++ uWsI) errC tlo thi m' hInvK.1 hw2nIL
                            (hPack errC tlo thi hiWsK uWsI m'
                              (hUnsplit errC tlo thi hiWsK uWsI m' hm'))
                            (fun h => nomatch h)
                      have hNextI : ∀ (tloN thiN : BitVec 64) (hiWsN : List (BitVec 64))
                          (m' : Mem 64),
                          (array64 (ps.pX + jBV * ps.n * 8#64)
                            ((pb.xWs.drop (jBV.toNat * P.n)).take P.n) ⋆ array64 ps.pHi hiWsN ⋆
                            kktStCells stPtr st0 st0.cert.err_code tloN thiN st0.curPos ⋆
                            array64 st0.pWork2n yhWs ⋆ array64 (st0.pWork2n + ps.n * 8#64) uWsI ⋆
                            Rinner) m' →
                          KktHiInv P Feas obj pCutVal hiWsN → Jk (kBV + 1#64, ()) m' :=
                        fun tloN thiN hiWsN m' hm' hInvN =>
                          ihK (kBV + 1, ()) m'
                            (by dsimp only; rw [hk1]; exact n_sub_succ_lt hkLt)
                            ⟨tloN, thiN, hiWsN, uWsI,
                              hUnsplit st0.cert.err_code tloN thiN hiWsN uWsI m' hm',
                              huIL, hk1 ▸ hkLt, hInvN⟩
                      sym =>
                        fstep; fstep
                        ftactic =>
                          fsplit_wp (kkt_apply_after_u_wp hAddHi hMulHi hDivHi hSqrtHi hDot hNorm
                            hVal hLoAll0 hXAllNN hFeasBox hrF hrNN hSph hyhL hyhEnc hjLt huIL huAll
                            hInvK hmI hFailI hNextI)
                    · have hiLt : iBV.toNat < P.n := Nat.lt_of_not_ge hiDone
                      have hi1 := bv64_add1_toNat iBV
                        (Nat.lt_trans (Nat.succ_lt_succ (Nat.lt_of_lt_of_le hiLt hnM))
                          (d_true rfl))
                      sym =>
                        fsteps_nogrp
                        · ftactic =>
                            have hvF : f64IsFinite _ = true :=
                              (f64IsFinite_iff_expMask _).mpr (by assumption)
                            refine wp_join_group (ts := [f64])
                              (fun (uVal, ()) mU =>
                                mU = mI ∧ f64IsFinite uVal = true ∧ 0 ≤ f64ValRat uVal)
                              (fun _ (uVal, ()) mU ⟨hmUEq, huVF, huVNN⟩ => ?_)
                              (fun Ju hJu => ?_)
                            · subst hmUEq
                              sym =>
                                fsteps_nogrp
                                · tactic => rw [hi1]; exact n_sub_succ_lt hiLt
                                · tactic =>
                                    rename_i pkU hpkU _ hmU
                                    rw [hpkU] at hmU
                                    refine ⟨uWsI.set iBV.toNat uVal, fperm% hmU, by simp [huIL],
                                      hi1 ▸ hiLt, fun idx hidx => ?_⟩
                                    rw [list_set_getD_eq _ _ _ _ _ (huIL ▸ hiLt)]
                                    rw [hi1] at hidx
                                    by_cases hix : idx.val = iBV.toNat
                                    · simp only [hix, ↓reduceIte]; exact ⟨huVF, huVNN⟩
                                    · simp only [hix, ↓reduceIte]
                                      exact huSo idx (n_lt_succ_ne hidx hix)
                            · sym =>
                                fsteps_nogrp
                                · tactic =>
                                    exact ⟨rfl, hvF, f64_nonneg_of_gt_zero hvF (by assumption)⟩
                                · tactic =>
                                    exact ⟨rfl, f64IsFinite_zero, by
                                      change 0 ≤ f64ValRat 0#64
                                      rw [f64ValRat_zero]; exact Rat.le_refl⟩
                        · tactic =>
                            exact hQ false hiWsK (yhWs ++ uWsI) 5#64 tloK thiK _
                              hInvK.1 (by rw [List.length_append, hyhL, huIL, Nat.two_mul])
                              (hPack 5#64 tloK thiK hiWsK uWsI _
                                (hUnsplit 5#64 tloK thiK hiWsK uWsI _ (by fperm)))
                              (fun h => nomatch h)

/-! ## 4. Split WP & Full Proof for `l0c1_step_obbt_kkt` (`<= std3`) -/

private c0_subexpr! kktStepYhLoopSub from l0c1_step_obbt_kkt_body at [to_loop 1]

private theorem kkt_step_yh_loop_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec)
    (hApplyKkt : Γ.Has "l0c1_obbt_apply_kkt" l0c1ObbtApplyKktSpec)
    {probPtr certWPtr clenW stPtr nKktBV : BitVec 64}
    {ps : BwenL0C1ProbStruct} {pb : L0C1ProbBufs} {P : UnifiedProb}
    {lam0Ws compWs certWs thWs : List (BitVec 64)}
    {st0 stD : BwenL0C1StateStruct} {sb0 sbD : L0C1Bufs} {R : Mem 64 → Prop} {mD : Mem 64}
    (hCertRo : ∀ mR, R mR → ∃ Rw, (array64 certWPtr certWs ⋆ Rw) mR)
    (hVal : ValidatedL0C1Prob ps pb P)
    (hclenEq : clenW.toNat = certWs.length) (hclen58 : certWs.length < 2 ^ 58)
    (hMode2 : certWs.getD st0.curPos.toNat 0#64 = l0c1ObbtDualKkt)
    (hObbt : l0c1HasObbt st0.flags = true)
    (hObbtPtr : ps.pHi = st0.pTmpBeta + BitVec.ofNat 64 (8 * P.p))
    (hLoAll0 : ∀ j : Fin P.p, P.lo j = some 0)
    (hXAllNN : ∀ (i : Fin P.n) (j : Fin P.p), 0 ≤ P.X i j)
    (hsp1 : st0.sp = 1#64) (htc0 : st0.tileCnt = 0#64) (hlc0 : st0.leavesChecked = 0#64)
    (hplM : st0.poolLen = st0.poolM)
    (hNoShard : l0c1HasShardInit st0.flags = false →
      (∀ k : Fin P.p, sb0.stackAssignBs.getD k.val 0#8 = 0#8) ∧
      sb0.stackMmWs.getD 0 0#64 = 0#64)
    (hpos3Lt58 : st0.curPos.toNat + 3 < 2 ^ 58)
    (hcpLt2 : st0.curPos.toNat + 2 < certWs.length)
    (hnKktEq : nKktBV = certWs[st0.curPos.toNat + 2]'hcpLt2)
    (hnKktLe : nKktBV.toNat ≤ P.p)
    (hEndBV : (st0.curPos + 3#64 + ps.n + 2#64 * nKktBV).toNat =
      st0.curPos.toNat + 3 + P.n + 2 * nKktBV.toNat)
    (hEndLe : st0.curPos.toNat + 3 + P.n + 2 * nKktBV.toNat ≤ certWs.length)
    (hThPtrEq : certWPtr + st0.curPos * 8#64 + 24#64 =
      certWPtr + BitVec.ofNat 64 (8 * (st0.curPos.toNat + 3)))
    (hthL : thWs.length = P.n)
    (hThRo : ∀ mR, R mR → ∃ Rt, (array64 (certWPtr + st0.curPos * 8#64 + 24#64) thWs ⋆ Rt) mR)
    (hPtD : L0C1PtEq stD st0)
    (hplD : stD.poolLen = st0.poolLen) (hspD : stD.sp = st0.sp) (htcD : stD.tileCnt = 0#64)
    (hlcD : stD.leavesChecked = st0.leavesChecked) (hmdD : stD.minDLo = st0.minDLo)
    (hphD : sbD.poolPHiWs = sb0.poolPHiWs) (hpbD : sbD.poolBetaWs = sb0.poolBetaWs)
    (hsaD : sbD.stackAssignBs = sb0.stackAssignBs) (hsmD : sbD.stackMmWs = sb0.stackMmWs)
    (hwfD : L0C1BufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sbD)
    (hmD : (L0C1ProbMem probPtr ps pb ⋆ L0C1StateMem stPtr stD sbD ⋆ R) mD)
    (hCnD : ColNormCacheOk P pb sbD.colNormHiWs sbD.colNormOkBs)
    (hrFD : f64IsFinite stD.cert.tmp_hi = true) (hrNND : 0 ≤ f64ValRat stD.cert.tmp_hi)
    (hSphD : ∀ β : RVec P.p,
      L0C1Feas P st0.flags st0.cardK.toNat (f64ValRat st0.deltaMin)
        (fun k => if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0) β →
      unifiedL0Obj P (fun k => f64ValRat (lam0Ws.getD k.val 0#64)) β ≤
        f64ValRat (sb0.poolPHiWs.getD (st0.poolM.toNat - 1) 0#64) →
      normSq (vecSub (P.matVec β) (vecSub P.y (fun i => f64ValRat (thWs.getD i.val 0#64)))) ≤
        ratSq (f64ValRat stD.cert.tmp_hi))
    (hQ : ∀ (ok : Bool) (pb' : L0C1ProbBufs) (st' : BwenL0C1StateStruct) (sb' : L0C1Bufs)
      (m' : Mem 64),
      L0C1PtEq st' st0 →
      st'.poolLen = st0.poolLen → st'.sp = st0.sp → st'.tileCnt = st0.tileCnt →
      st'.leavesChecked = st0.leavesChecked → st'.minDLo = st0.minDLo →
      pb'.xWs = pb.xWs → pb'.yWs = pb.yWs → pb'.lpWs = pb.lpWs → pb'.lnWs = pb.lnWs →
      pb'.rhoWs = pb.rhoWs → pb'.loWs = pb.loWs → pb'.hiWs.length = P.p →
      (l0c1HasObbt st0.flags = false → pb'.hiWs = pb.hiWs) →
      sb'.poolPHiWs = sb0.poolPHiWs → sb'.poolBetaWs = sb0.poolBetaWs →
      sb'.stackAssignBs = sb0.stackAssignBs → sb'.stackMmWs = sb0.stackMmWs →
      L0C1BufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sb' →
      (L0C1ProbMem probPtr ps pb' ⋆ L0C1StateMem stPtr st' sb' ⋆ R) m' →
      (ok = true →
        l0c1HasObbt st0.flags = true ∧
        st0.sp = 1#64 ∧ st0.tileCnt = 0#64 ∧ st0.leavesChecked = 0#64 ∧
        st0.poolLen = st0.poolM ∧
        (l0c1HasShardInit st0.flags = false →
          (∀ j : Fin P.p, sb0.stackAssignBs.getD j.val 0#8 = 0#8) ∧
          sb0.stackMmWs.getD 0 0#64 = 0#64) ∧
        st0.curPos.toNat ≤ st'.curPos.toNat ∧ st'.curPos.toNat ≤ clenW.toNat ∧
        st'.curPos.toNat = st0.curPos.toNat + l0c1OpBodyWords P.n P.p certWs 15#64
          st0.curPos.toNat ∧
        ColNormCacheOk P pb' sb'.colNormHiWs sb'.colNormOkBs ∧
        ∃ (hi' : Fin P.p → Option Rat) (hbox' : ∀ j, optBoundLe (P.lo j) (hi' j) = true),
          ValidatedL0C1Prob ps pb' (unifiedProbWithHi P hi' hbox') ∧
          (∀ j : Fin P.p, hiOptLe (hi' j) (P.hi j) ∧ hiSat (hi' j) 0) ∧
          let lam0 : RVec P.p := fun k => f64ValRat (lam0Ws.getD k.val 0#64)
          let compId : Fin P.p → Nat := fun k =>
            if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0
          ∀ β : RVec P.p,
            L0C1Feas P st0.flags st0.cardK.toNat (f64ValRat st0.deltaMin) compId β →
            unifiedL0Obj P lam0 β ≤ f64ValRat (sb0.poolPHiWs.getD (st0.poolM.toNat - 1) 0#64) →
            ∀ j : Fin P.p, hiSat (hi' j) (β j)) →
      Q (ok, ()) m') :
    wp Γ Q X (kktStepYhLoopSub probPtr certWPtr stPtr st0.curPos ps.n ps.p nKktBV
      (certWPtr + st0.curPos * 8#64 + 24#64) stD.cert.tmp_hi stD.pWork2n) mD := by
  unfold kktStepYhLoopSub
  have hPn := hVal.hn; have hPp := hVal.hp; have hnM := hVal.hnM; have hpM := hVal.hpM
  have hyL := hVal.hyL
  let rHi := stD.cert.tmp_hi
  let thPtr := certWPtr + st0.curPos * 8#64 + 24#64
  let θ : RVec P.n := fun i => f64ValRat (thWs.getD i.val 0#64)
  let lam0 : RVec P.p := fun k => f64ValRat (lam0Ws.getD k.val 0#64)
  let compId : Fin P.p → Nat := fun k =>
    if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0
  have hpos3NLe : st0.curPos.toNat + 3 + P.n ≤ certWs.length :=
    Nat.le_trans (Nat.le_add_right _ _) hEndLe
  let RprobY : Mem 64 → Prop :=
    Shield (array64 ps.pX pb.xWs ⋆ array64 ps.pLamPos pb.lpWs ⋆
      array64 ps.pLamNeg pb.lnWs ⋆ array64 ps.pRho pb.rhoWs ⋆
      array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs)
  let RsbD : Mem 64 → Prop :=
    Shield (array64 stD.pPoolPHi sbD.poolPHiWs ⋆ array64 stD.pPoolBeta sbD.poolBetaWs ⋆
      array64 stD.pColNormHi sbD.colNormHiWs ⋆ array (t := i8) stD.pColNormOk sbD.colNormOkBs ⋆
      array (t := i8) stD.pStackAssign sbD.stackAssignBs ⋆ array64 stD.pStackMm sbD.stackMmWs ⋆
      array (t := i8) stD.pTileAssign sbD.tileAssignBs ⋆ array64 stD.pTileTheta sbD.tileThetaWs ⋆
      array64 stD.pTileF64 sbD.tileF64Ws ⋆ array64 stD.pTileU64 sbD.tileU64Ws ⋆
      array64 stD.pTileClG sbD.tileClGWs ⋆ array64 stD.pTileMpMax sbD.tileMpMaxWs ⋆
      array64 stD.pTileMpCnt sbD.tileMpCntWs ⋆ array64 stD.pCjBuf sbD.cjWs ⋆
      array64 stD.pTmpBeta sbD.tmpBetaWs)
  have hmDUnp : (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
      ps.pRho, ps.pLo, ps.pHi] ⋆ array64 ps.pY pb.yWs ⋆ RprobY ⋆
      kktStCells stPtr stD stD.cert.err_code stD.cert.tmp_lo rHi stD.curPos ⋆
      array64 stD.pWork2n sbD.w2nWs ⋆ RsbD ⋆ R) mD := by
    unfold L0C1ProbMem BwenL0C1ProbMem BwenL0C1ProbStruct.toWords L0C1StateMem at hmD
    rw [l0c1StMem_split_kkt] at hmD
    dsimp only [RprobY, RsbD, rHi]; unfold Shield; fperm hmD
  obtain ⟨Pth, hmTh, hRejTh⟩ := norm_ro_split
    (A := array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
      ps.pRho, ps.pLo, ps.pHi] ⋆ array64 ps.pY pb.yWs ⋆ RprobY ⋆
      kktStCells stPtr stD stD.cert.err_code stD.cert.tmp_lo rHi stD.curPos ⋆
      array64 stD.pWork2n sbD.w2nWs ⋆ RsbD)
    (R := R) (ptr := thPtr) (ws := thWs) (m := mD) (fperm% hmDUnp) hThRo
  have hPackD : ∀ (errC : BitVec 64) (w2nWs : List (BitVec 64)) (m' : Mem 64),
      (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg, ps.pRho,
        ps.pLo, ps.pHi] ⋆ array64 ps.pY pb.yWs ⋆ RprobY ⋆
        kktStCells stPtr stD errC stD.cert.tmp_lo rHi stD.curPos ⋆
        array64 stD.pWork2n w2nWs ⋆ RsbD ⋆ array64 thPtr thWs ⋆ Pth) m' →
      (L0C1ProbMem probPtr ps pb ⋆
        L0C1StateMem stPtr { stD with cert := { stD.cert with err_code := errC } }
          { sbD with w2nWs := w2nWs } ⋆ R) m' := by
    intro errC w2nWs m' hm'
    have h1 := hRejTh _ m' (fperm% hm')
    unfold L0C1ProbMem BwenL0C1ProbMem BwenL0C1ProbStruct.toWords L0C1StateMem
    rw [← l0c1StMem_join_kkt stPtr stD errC stD.cert.tmp_lo rHi stD.curPos]
    dsimp only [RprobY, RsbD, rHi] at h1; unfold Shield at h1; fperm h1
  clear hmD hmDUnp
  have h0BV : ((0 : BitVec 64)).toNat = 0 := rfl
  have hw2nDL : sbD.w2nWs.length = 2 * P.n := hwfD.2.2.1
  refine wp_loop_inv (ts := [i64])
    (fun (iBV, ()) mI =>
      ∃ w2nI : List (BitVec 64),
        (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg, ps.pRho,
          ps.pLo, ps.pHi] ⋆ array64 ps.pY pb.yWs ⋆ RprobY ⋆
          kktStCells stPtr stD stD.cert.err_code stD.cert.tmp_lo rHi stD.curPos ⋆
          array64 stD.pWork2n w2nI ⋆ RsbD ⋆ array64 thPtr thWs ⋆ Pth) mI ∧
        w2nI.length = 2 * P.n ∧ iBV.toNat ≤ P.n ∧
        ∀ idx : Fin P.n, idx.val < iBV.toNat →
          f64IsFinite (w2nI.getD idx.val 0#64) = true ∧
          P.y idx - θ idx ≤ f64ValRat (w2nI.getD idx.val 0#64))
    (fun (iBV, ()) _ => P.n - iBV.toNat)
    (fun Ji hJi => by sym => fsteps; tactic =>
      exact ⟨sbD.w2nWs, fperm% hmTh, hw2nDL, Nat.zero_le _,
        fun _ h => absurd h (Nat.not_lt_zero _)⟩)
    (fun Ji (iBV, ()) mI ⟨w2nI, hmI, hw2nIL, hiLe, hyhSo⟩ ihI => ?_)
  by_cases hiDone : P.n ≤ iBV.toNat
  · have hyhAll : ∀ idx : Fin P.n,
        f64IsFinite (w2nI.getD idx.val 0#64) = true ∧
        P.y idx - θ idx ≤ f64ValRat (w2nI.getD idx.val 0#64) :=
      fun idx => hyhSo idx (Nat.lt_of_lt_of_le idx.isLt hiDone)
    have hEffPtr : stD.pTmpBeta + ps.p * 8#64 = ps.pHi := by
      rw [hPtD.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hObbtPtr]
      exact obbt_ptr_eq hPp (Nat.lt_of_le_of_lt hpM (d_true rfl))
    let kktWPtr := thPtr + ps.n * 8#64
    have hKktPtrEq : kktWPtr =
        certWPtr + BitVec.ofNat 64 (8 * (st0.curPos.toNat + 3 + P.n)) := by
      dsimp only [kktWPtr, thPtr]
      rw [hThPtrEq, BitVec.add_assoc]; congr 1
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, hPn]
      have h8 : 8 % 2 ^ 64 = 8 := rfl
      have h1 : 8 * (st0.curPos.toNat + 3) < 2 ^ 64 :=
        Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hpos3Lt58 (d_true rfl)) (d_true rfl)
      have h2 : P.n * 8 < 2 ^ 64 :=
        Nat.lt_of_le_of_lt (Nat.mul_le_mul_right 8 hnM) (d_true rfl)
      have h3 : 8 * (st0.curPos.toNat + 3 + P.n) < 2 ^ 64 :=
        Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left
          (Nat.lt_of_le_of_lt hpos3NLe hclen58) (d_true rfl)) (d_true rfl)
      rw [h8, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2, Nat.mul_comm P.n 8,
        ← Nat.mul_add, Nat.mod_eq_of_lt h3]
    let kktWs := (certWs.drop (st0.curPos.toNat + 3 + P.n)).take (2 * nKktBV.toNat)
    have hkktL : kktWs.length = 2 * nKktBV.toNat := by
      simp only [kktWs, List.length_take, List.length_drop]
      exact Nat.min_eq_left (Nat.le_sub_of_add_le' hEndLe)
    have hKktRo : ∀ mR, R mR → ∃ Rk, (array64 kktWPtr kktWs ⋆ Rk) mR := by
      intro mR hmR; obtain ⟨Rw, hRw⟩ := hCertRo mR hmR
      rw [hKktPtrEq]; exact array64_slice_ro hRw hEndLe
    let sbPre := { sbD with w2nWs := w2nI }
    have hwfPre : L0C1BufsWf P.n P.p stD.poolM.toNat stD.maxDepth.toNat sbPre := by
      rw [hPtD.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hPtD.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
      exact kkt_w2n_wf hwfD hw2nIL
    have hmPre : (L0C1ProbMem probPtr ps pb ⋆ L0C1StateMem stPtr stD sbPre ⋆ R) mI :=
      hPackD stD.cert.err_code w2nI mI hmI
    sym =>
      fsteps_nogrp
      ftactic =>
        refine head_wp_call
          (vs := (probPtr, kktWPtr, nKktBV, rHi, stD.pTmpBeta + ps.p * 8#64, stPtr, ())) rfl
          (hApplyKkt (probPtr, kktWPtr, nKktBV, rHi, stD.pTmpBeta + ps.p * 8#64, stPtr, ()) mI _ X
            ⟨ps, pb, P, kktWs, stD, sbPre, θ,
              L0C1Feas P st0.flags st0.cardK.toNat (f64ValRat st0.deltaMin) compId,
              unifiedL0Obj P lam0,
              f64ValRat (sb0.poolPHiWs.getD (st0.poolM.toNat - 1) 0#64),
              R, hmPre, hKktRo, hVal, hwfPre, hEffPtr, hnKktLe, hkktL,
              hLoAll0, hXAllNN, fun _ hF => hF.1, hrFD, hrNND, hSphD, hyhAll,
              fun okA hiWsA w2nA errA tloA thiA mA hhiAL hw2nAL hmA hokA => ?_⟩)
        let stA : BwenL0C1StateStruct :=
          { stD with cert := { stD.cert with err_code := errA, tmp_lo := tloA, tmp_hi := thiA } }
        let sbA : L0C1Bufs := { sbD with w2nWs := w2nA }
        have hwfA : L0C1BufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sbA :=
          kkt_w2n_wf hwfD hw2nAL
        cases okA
        · sym => fsteps; tactic =>
            exact hQ false { pb with hiWs := hiWsA } stA sbA mA
              (l0c1PtEq_trans (l0c1PtEq_refl stD) hPtD) hplD hspD
              (htcD.trans htc0.symm) hlcD hmdD
              rfl rfl rfl rfl rfl rfl hhiAL
              (fun hf => by rw [hObbt] at hf; cases hf)
              hphD hpbD hsaD hsmD hwfA hmA (fun h => nomatch h)
        obtain ⟨hi', hbox', hVal', hhiLe', hSound'⟩ := hokA rfl
        have hmACur : (cell64 (stPtr + 264#64) stD.curPos ⋆
            Shield (L0C1ProbMem probPtr ps { pb with hiWs := hiWsA } ⋆
              cell64 (stPtr + 32#64) errA ⋆ cell64 (stPtr + 40#64) tloA ⋆
              cell64 (stPtr + 48#64) thiA ⋆ cell64 (stPtr + 72#64) stD.pWork2n ⋆
              cell64 (stPtr + 176#64) stD.pTmpBeta ⋆
              cell64 (stPtr + 184#64) stD.flags ⋆ kktStShield stPtr stD ⋆
              array64 stD.pWork2n w2nA ⋆ RsbD ⋆ R)) mA := by
          unfold L0C1StateMem at hmA
          rw [← l0c1StMem_join_kkt stPtr stD errA tloA thiA stD.curPos] at hmA
          dsimp only [RsbD]; unfold Shield; fperm hmA
        sym =>
          fsteps_nogrp
          tactic =>
            rename_i mF hmF
            let curEnd := st0.curPos + 3#64 + ps.n + 2#64 * nKktBV
            let stFin : BwenL0C1StateStruct := { stA with curPos := curEnd }
            have hmFin : (L0C1ProbMem probPtr ps { pb with hiWs := hiWsA } ⋆
                L0C1StateMem stPtr stFin sbA ⋆ R) mF := by
              unfold L0C1StateMem
              rw [← l0c1StMem_join_kkt stPtr stD errA tloA thiA curEnd]
              dsimp only [stFin, stA, sbA, RsbD] at hmF ⊢; unfold Shield at hmF; fperm hmF
            refine hQ true { pb with hiWs := hiWsA } stFin sbA mF
              (l0c1PtEq_trans (l0c1PtEq_refl stD) hPtD) hplD hspD
              (htcD.trans htc0.symm) hlcD hmdD
              rfl rfl rfl rfl rfl rfl hhiAL
              (fun hf => by rw [hObbt] at hf; cases hf)
              hphD hpbD hsaD hsmD hwfA hmFin ?_
            intro _
            have hnKktGet : nKktBV = certWs.getD (st0.curPos.toNat + 2) 0#64 :=
              hnKktEq.trans (getElem_eq_getD certWs 0#64 hcpLt2 rfl)
            have hOp15 : l0c1OpBodyWords P.n P.p certWs 15#64 st0.curPos.toNat =
                3 + P.n + 2 * nKktBV.toNat := by
              unfold l0c1OpBodyWords
              rw [hMode2, ← hnKktGet]
              simp [l0c1ObbtDualKkt]
            refine ⟨hObbt, hsp1, htc0, hlc0, hplM, hNoShard,
              by dsimp only [stFin, curEnd]; rw [hEndBV]
                 exact Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
                   (Nat.le_add_right _ _),
              by dsimp only [stFin, curEnd]; rw [hEndBV, hclenEq]; exact hEndLe,
              by dsimp only [stFin, curEnd]; rw [hEndBV, hOp15]; simp only [Nat.add_assoc],
              hCnD, hi', hbox', hVal', hhiLe', hSound'⟩
  · have hiLt : iBV.toNat < P.n := Nat.lt_of_not_ge hiDone
    have hi1 := bv64_add1_toNat iBV
      (Nat.lt_trans (Nat.succ_lt_succ (Nat.lt_of_lt_of_le hiLt hnM)) (d_true rfl))
    have hi2n : iBV.toNat < w2nI.length :=
      hw2nIL ▸ Nat.lt_of_lt_of_le hiLt (Nat.le_mul_of_pos_left _ (d_true rfl))
    sym =>
      fsteps_nogrp
      fcall hSubHi; rename_i yhi hSub
      fsteps_nogrp
      · tactic => rw [hi1]; exact n_sub_succ_lt hiLt
      · tactic =>
          rename_i pkW hpkW _ hmW
          rw [hpkW] at hmW
          have hyhiF : f64IsFinite yhi = true :=
            (f64IsFinite_iff_expMask yhi).mpr (by assumption)
          have hsubLe := (hSub hyhiF).2.2
          have hyE : pb.yWs[iBV.toNat]'(hVal.hyL ▸ hiLt) = pb.yWs.getD iBV.toNat 0#64 :=
            getElem_eq_getD pb.yWs 0#64 (hVal.hyL ▸ hiLt) rfl
          have hthE : thWs[iBV.toNat]'(hthL ▸ hiLt) = thWs.getD iBV.toNat 0#64 :=
            getElem_eq_getD thWs 0#64 (hthL ▸ hiLt) rfl
          rw [hyE, hthE, (hVal.hyFin ⟨iBV.toNat, hiLt⟩).2] at hsubLe
          refine ⟨w2nI.set iBV.toNat yhi, fperm% hmW, by simp [hw2nIL],
            hi1 ▸ hiLt, fun idx hidx => ?_⟩
          rw [list_set_getD_eq _ _ _ _ _ hi2n]
          rw [hi1] at hidx
          by_cases hix : idx.val = iBV.toNat
          · have hidxf : idx = ⟨iBV.toNat, hiLt⟩ := Fin.ext hix; subst hidxf
            simp only [↓reduceIte]; exact ⟨hyhiF, hsubLe⟩
          · simp only [hix, ↓reduceIte]
            exact hyhSo idx (n_lt_succ_ne hidx hix)
      · tactic =>
          exact hQ false pb { stD with cert := { stD.cert with err_code := 5#64 } }
            { sbD with w2nWs := w2nI } _
            (l0c1PtEq_trans (l0c1PtEq_refl stD) hPtD) hplD hspD
            (htcD.trans htc0.symm) hlcD hmdD
            rfl rfl rfl rfl rfl rfl hVal.hhiL (fun _ => rfl)
            hphD hpbD hsaD hsmD (kkt_w2n_wf hwfD hw2nIL)
            (hPackD 5#64 w2nI _ (by fperm)) (fun h => nomatch h)

public theorem l0c1_step_obbt_kkt_wp (Γ : Env)
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec)
    (hDualRad : Γ.Has "l0c1_obbt_dual_radius" l0c1ObbtDualRadiusSpec)
    (hApplyKkt : Γ.Has "l0c1_obbt_apply_kkt" l0c1ObbtApplyKktSpec) :
    ∀ xs m Q X, l0c1StepObbtKktSpec xs m Q X →
      Func.wp Γ l0c1_step_obbt_kkt_body xs m Q X := by
  intro ⟨probPtr, lam0Ptr, compPtr, certWPtr, clenW, stPtr, ⟨⟩⟩ m Q X
    ⟨ps, pb, P, lam0Ws, compWs, certWs, st0, sb0, R,
      hm, hRo, hVal, hlamL, hcompL, hclenEq, hclen58, hcpLe, hMode2,
      hsbWf, hStrEq, hKLe, hM1, hMM, hmd1, hmdLe, hCs, hCn0, hPoolFin,
      hObbt, hObbtPtr, hLoAll0, hXAllNN, hsp1, htc0, hlc0, hplM, hNoShard,
      ⟨hVP, hlamFin⟩, hQ⟩
  unfold Func.wp l0c1_step_obbt_kkt_body
  have hPn := hVal.hn; have hPp := hVal.hp; have hnM := hVal.hnM; have hpM := hVal.hpM
  have hPtSelf := l0c1PtEq_refl st0
  let RprobSh : Mem 64 → Prop :=
    Shield (array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆ array64 ps.pLamPos pb.lpWs ⋆
      array64 ps.pLamNeg pb.lnWs ⋆ array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆
      array64 ps.pHi pb.hiWs)
  let RsbSh : Mem 64 → Prop :=
    Shield (array64 st0.pPoolPHi sb0.poolPHiWs ⋆ array64 st0.pPoolBeta sb0.poolBetaWs ⋆
      array64 st0.pWork2n sb0.w2nWs ⋆ array64 st0.pColNormHi sb0.colNormHiWs ⋆
      array (t := i8) st0.pColNormOk sb0.colNormOkBs ⋆
      array (t := i8) st0.pStackAssign sb0.stackAssignBs ⋆ array64 st0.pStackMm sb0.stackMmWs ⋆
      array (t := i8) st0.pTileAssign sb0.tileAssignBs ⋆ array64 st0.pTileTheta sb0.tileThetaWs ⋆
      array64 st0.pTileF64 sb0.tileF64Ws ⋆ array64 st0.pTileU64 sb0.tileU64Ws ⋆
      array64 st0.pTileClG sb0.tileClGWs ⋆ array64 st0.pTileMpMax sb0.tileMpMaxWs ⋆
      array64 st0.pTileMpCnt sb0.tileMpCntWs ⋆ array64 st0.pCjBuf sb0.cjWs ⋆
      array64 st0.pTmpBeta sb0.tmpBetaWs)
  have hmUnp : (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
      ps.pRho, ps.pLo, ps.pHi] ⋆ RprobSh ⋆
      kktStCells stPtr st0 st0.cert.err_code st0.cert.tmp_lo st0.cert.tmp_hi st0.curPos ⋆
      RsbSh ⋆ R) m := by
    unfold L0C1ProbMem BwenL0C1ProbMem BwenL0C1ProbStruct.toWords L0C1StateMem at hm
    rw [l0c1StMem_split_kkt] at hm
    dsimp only [RprobSh, RsbSh]; unfold Shield; fperm hm
  obtain ⟨Pcert, hmCert, hRejCert⟩ := norm_ro_split
    (A := array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
      ps.pRho, ps.pLo, ps.pHi] ⋆ RprobSh ⋆
      kktStCells stPtr st0 st0.cert.err_code st0.cert.tmp_lo st0.cert.tmp_hi st0.curPos ⋆ RsbSh)
    (R := R) (ptr := certWPtr) (ws := certWs) (m := m) (fperm% hmUnp)
    (fun mR hmR => (hRo mR hmR).2.2)
  have hPackErr0 : ∀ (errC : BitVec 64) (m' : Mem 64),
      (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg, ps.pRho,
        ps.pLo, ps.pHi] ⋆ RprobSh ⋆
        kktStCells stPtr st0 errC st0.cert.tmp_lo st0.cert.tmp_hi st0.curPos ⋆ RsbSh ⋆
        array64 certWPtr certWs ⋆ Pcert) m' →
      Q (false, ()) m' := by
    intro errC m' hm'
    have h1 := hRejCert _ m' (fperm% hm')
    refine hQ false pb { st0 with cert := { st0.cert with err_code := errC } } sb0 m'
      hPtSelf rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hVal.hhiL (fun _ => rfl)
      rfl rfl rfl rfl hsbWf ?_ (fun h => nomatch h)
    unfold L0C1ProbMem BwenL0C1ProbMem BwenL0C1ProbStruct.toWords L0C1StateMem
    rw [← l0c1StMem_join_kkt stPtr st0 errC st0.cert.tmp_lo st0.cert.tmp_hi st0.curPos]
    dsimp only [RprobSh, RsbSh] at h1; unfold Shield at h1; fperm h1
  clear hmUnp
  have h1BV : (1#64 : BitVec 64).toNat = 1 := rfl
  have h2BV : (2#64 : BitVec 64).toNat = 2 := rfl
  have h3BV : (3#64 : BitVec 64).toNat = 3 := rfl
  have hcp3 : (st0.curPos + 3#64).toNat = st0.curPos.toNat + 3 := by
    rw [BitVec.toNat_add, h3BV, Nat.mod_eq_of_lt
      (Nat.lt_of_le_of_lt (Nat.add_le_add_right
        (Nat.le_trans (hclenEq ▸ hcpLe) (Nat.le_of_lt hclen58)) 3) (d_true rfl))]
  sym =>
    fsteps_nogrp
    fstep
    ftactic =>
      have hErrHdr : J () m := by
        apply hJ () m
        sym => fsteps; tactic => exact hPackErr0 8#64 _ (by fperm)
      clear hJ
      sym =>
        fsteps_nogrp
        ftactic =>
          have hNoShF : l0c1HasShardInit st0.flags = false := by
            unfold l0c1HasShardInit l0c1FlagShardInit
            simp only [bne_eq_false_iff_eq]; assumption
          have hpos3Le : st0.curPos.toNat + 3 ≤ certWs.length := hclenEq ▸ hc
          have hpos3Lt58 : st0.curPos.toNat + 3 < 2 ^ 58 := Nat.lt_of_le_of_lt hpos3Le hclen58
          have hcpLt2 : st0.curPos.toNat + 2 < certWs.length :=
            Nat.lt_of_lt_of_le (Nat.add_lt_add_left (d_true rfl : 2 < 3) _) hpos3Le
          have hcpLt1 : st0.curPos.toNat + 1 < certWs.length :=
            Nat.lt_trans (Nat.lt_succ_self _) hcpLt2
          have hcp1 : (st0.curPos + 1#64).toNat = st0.curPos.toNat + 1 := by
            rw [BitVec.toNat_add, h1BV,
              Nat.mod_eq_of_lt (Nat.lt_trans (Nat.lt_trans hcpLt1 hclen58) (d_true rfl))]
          have hcp2 : (st0.curPos + 2#64).toNat = st0.curPos.toNat + 2 := by
            rw [BitVec.toNat_add, h2BV,
              Nat.mod_eq_of_lt (Nat.lt_trans (Nat.lt_trans hcpLt2 hclen58) (d_true rfl))]
          let muBV := certWs[st0.curPos.toNat + 1]'hcpLt1
          let nKktBV := certWs[st0.curPos.toNat + 2]'hcpLt2
          sym =>
            fsteps_nogrp
            fstep
            ftactic =>
              have hErrParam : J () m := by
                apply hJ () m
                sym => fsteps; tactic => exact hPackErr0 8#64 _ (by fperm)
              clear hJ
              sym =>
                fsteps_nogrp
                ftactic =>
                  have hmuF : f64IsFinite muBV = true :=
                    (f64IsFinite_iff_expMask muBV).mpr (by assumption)
                  have hmuNN : 0 ≤ f64ValRat muBV := f64Ge_zero_of_cmp hmuF (by assumption)
                  have hnKktLe : nKktBV.toNat ≤ P.p :=
                    hPp ▸ Nat.le_of_not_lt (by assumption)
                  have hpos3N64 : st0.curPos.toNat + 3 + P.n < 2 ^ 64 :=
                    Nat.lt_of_le_of_lt (Nat.add_le_add (Nat.le_of_lt hpos3Lt58) hnM) (d_true rfl)
                  have hpos3N : (st0.curPos + 3#64 + ps.n).toNat = st0.curPos.toNat + 3 + P.n := by
                    rw [BitVec.toNat_add, hcp3, hPn, Nat.mod_eq_of_lt hpos3N64]
                  have h2nKkt64 : 2 * nKktBV.toNat < 2 ^ 64 :=
                    Nat.lt_of_le_of_lt
                      (Nat.mul_le_mul_left 2 (Nat.le_trans hnKktLe hpM)) (d_true rfl)
                  have h2nKkt : (2#64 * nKktBV).toNat = 2 * nKktBV.toNat := by
                    rw [BitVec.toNat_mul, h2BV, Nat.mod_eq_of_lt h2nKkt64]
                  have hEnd64 : st0.curPos.toNat + 3 + P.n + 2 * nKktBV.toNat < 2 ^ 64 :=
                    Nat.lt_of_le_of_lt
                      (Nat.add_le_add (Nat.add_le_add (Nat.le_of_lt hpos3Lt58) hnM)
                        (Nat.mul_le_mul_left 2 (Nat.le_trans hnKktLe hpM)))
                      (d_true rfl)
                  have hEndBV : (st0.curPos + 3#64 + ps.n + 2#64 * nKktBV).toNat =
                      st0.curPos.toNat + 3 + P.n + 2 * nKktBV.toNat := by
                    rw [BitVec.toNat_add, hpos3N, h2nKkt, Nat.mod_eq_of_lt hEnd64]
                  have hEndLe : st0.curPos.toNat + 3 + P.n + 2 * nKktBV.toNat ≤ certWs.length := by
                    rw [← hclenEq]
                    rw [hPn, Nat.mod_eq_of_lt hEnd64] at hc
                    exact hc
                  have hpos3NLe : st0.curPos.toNat + 3 + P.n ≤ certWs.length :=
                    Nat.le_trans (Nat.le_add_right _ _) hEndLe
                  let thPtr := certWPtr + st0.curPos * 8#64 + 24#64
                  have hThPtrEq :
                      thPtr = certWPtr + BitVec.ofNat 64 (8 * (st0.curPos.toNat + 3)) := by
                    dsimp only [thPtr]
                    rw [BitVec.add_assoc]; congr 1
                    apply BitVec.eq_of_toNat_eq
                    have hcp58 : st0.curPos.toNat < 2 ^ 58 :=
                      Nat.lt_of_le_of_lt (Nat.le_add_right _ 3) hpos3Lt58
                    simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
                    have h8 : 8 % 2 ^ 64 = 8 := rfl
                    have h24 : 24 % 2 ^ 64 = 24 := rfl
                    have hcp8 : st0.curPos.toNat * 8 < 2 ^ 64 :=
                      Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hcp58 (d_true rfl))
                        (d_true rfl)
                    have hcp8_24 : st0.curPos.toNat * 8 + 24 < 2 ^ 64 :=
                      Nat.lt_of_lt_of_le
                        (Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_right hcp58 (d_true rfl)) 24)
                        (d_true rfl)
                    have hpos3_8 : 8 * (st0.curPos.toNat + 3) < 2 ^ 64 :=
                      Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hpos3Lt58 (d_true rfl))
                        (d_true rfl)
                    rw [h8, h24, Nat.mod_eq_of_lt hcp8, Nat.mod_eq_of_lt hcp8_24,
                      Nat.mod_eq_of_lt hpos3_8]
                    rw [Nat.mul_add, Nat.mul_comm 8]
                  let thWs := (certWs.drop (st0.curPos.toNat + 3)).take P.n
                  have hthL : thWs.length = P.n := by
                    simp only [thWs, List.length_take, List.length_drop]
                    exact Nat.min_eq_left (Nat.le_sub_of_add_le' hpos3NLe)
                  have hThRo : ∀ mR, R mR → ∃ Rt, (array64 thPtr thWs ⋆ Rt) mR := by
                    intro mR hmR; obtain ⟨Rw, hRw⟩ := (hRo mR hmR).2.2
                    rw [hThPtrEq]; exact array64_slice_ro hRw hpos3NLe
                  have hpCutF :
                      f64IsFinite (sb0.poolPHiWs.getD (st0.poolM.toNat - 1) 0#64) = true :=
                    (hPoolFin (st0.poolM.toNat - 1) (hplM.symm ▸ Nat.sub_lt hM1 (d_true rfl))).1
                  obtain ⟨hsaAll0, hsm0⟩ := hNoShard hNoShF
                  clear hmCert hErrHdr hErrParam
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      refine head_wp_call
                        (vs := (probPtr, lam0Ptr, compPtr, thPtr, muBV, stPtr, ())) rfl
                        (hDualRad (probPtr, lam0Ptr, compPtr, thPtr, muBV, stPtr, ()) m _ X
                          ⟨ps, pb, P, lam0Ws, compWs, thWs, st0, sb0, R, hm,
                            fun mR hmR => ⟨(hRo mR hmR).1, (hRo mR hmR).2.1, hThRo mR hmR⟩,
                            hVal, hlamL, hcompL, hthL, hsbWf, hStrEq, hKLe, hM1, hMM, hplM,
                            hsp1, hmd1, hmdLe, htc0, hmuF, hmuNN, hCs, hCn0, hpCutF, hsaAll0, hsm0,
                            ⟨hVP, hlamFin⟩,
                            fun okD stD sbD mD hPtD hplD hspD htcD _ hlcD hmdD
                              hphD hpbD hsaD hsmD hwfD hmD hokD => ?_⟩)
                      cases okD
                      · sym => fsteps; tactic =>
                          exact hQ false pb stD sbD mD hPtD hplD hspD (htcD.trans htc0.symm)
                            hlcD hmdD rfl rfl rfl rfl rfl rfl hVal.hhiL (fun _ => rfl)
                            hphD hpbD hsaD hsmD hwfD hmD (fun h => nomatch h)
                      obtain ⟨hCnD, hrFD, hrNND, _, _, hSphD⟩ := hokD rfl
                      have hmD2 : (cell64 (stPtr + 48#64) stD.cert.tmp_hi ⋆
                          cell64 (stPtr + 72#64) stD.pWork2n ⋆
                          Shield (L0C1ProbMem probPtr ps pb ⋆
                            cell64 (stPtr + 32#64) stD.cert.err_code ⋆
                            cell64 (stPtr + 40#64) stD.cert.tmp_lo ⋆
                            cell64 (stPtr + 176#64) stD.pTmpBeta ⋆
                            cell64 (stPtr + 184#64) stD.flags ⋆
                            cell64 (stPtr + 264#64) stD.curPos ⋆
                            kktStShield stPtr stD ⋆
                            array64 stD.pPoolPHi sbD.poolPHiWs ⋆
                            array64 stD.pPoolBeta sbD.poolBetaWs ⋆
                            array64 stD.pWork2n sbD.w2nWs ⋆
                            array64 stD.pColNormHi sbD.colNormHiWs ⋆
                            array (t := i8) stD.pColNormOk sbD.colNormOkBs ⋆
                            array (t := i8) stD.pStackAssign sbD.stackAssignBs ⋆
                            array64 stD.pStackMm sbD.stackMmWs ⋆
                            array (t := i8) stD.pTileAssign sbD.tileAssignBs ⋆
                            array64 stD.pTileTheta sbD.tileThetaWs ⋆
                            array64 stD.pTileF64 sbD.tileF64Ws ⋆
                            array64 stD.pTileU64 sbD.tileU64Ws ⋆
                            array64 stD.pTileClG sbD.tileClGWs ⋆
                            array64 stD.pTileMpMax sbD.tileMpMaxWs ⋆
                            array64 stD.pTileMpCnt sbD.tileMpCntWs ⋆
                            array64 stD.pCjBuf sbD.cjWs ⋆
                            array64 stD.pTmpBeta sbD.tmpBetaWs ⋆ R)) mD := by
                        unfold L0C1StateMem at hmD
                        rw [l0c1StMem_split_kkt] at hmD
                        unfold Shield; fperm hmD
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          fsplit_wp (kkt_step_yh_loop_wp hSubHi hApplyKkt
                            (fun mR hmR => (hRo mR hmR).2.2) hVal hclenEq hclen58 hMode2
                            hObbt hObbtPtr hLoAll0 hXAllNN hsp1 htc0 hlc0 hplM hNoShard
                            hpos3Lt58 hcpLt2 rfl hnKktLe hEndBV hEndLe hThPtrEq hthL hThRo
                            hPtD hplD hspD htcD hlcD hmdD hphD hpbD hsaD hsmD hwfD hmD hCnD
                            hrFD hrNND hSphD hQ)

#assert_std3 l0c1_obbt_apply_kkt_wp
#assert_std3 l0c1_step_obbt_kkt_wp

end LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.KktObbt
