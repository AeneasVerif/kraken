/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.Specs
public import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.FrameHelpers
public import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.MathHelpers
public import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.StepHelpers
public import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.TileColStepHelpers
public import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.ScreenTopHelpers
public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.CheckerHelpers
public import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardSpecs
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalcExt.SubExpr
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.L0CardChecker.ScreenTopCommon`: Pack Lemmas & Sub-ASTs (`<= std3`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true
set_option framecalc.normIdx true

namespace LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.ScreenTopCommon

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext FC.Head LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Src.L0CardChecker
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.Specs
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.FrameHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.MathHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.StepHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.TileColStepHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.ScreenTopHelpers
open LeanQbe.T.Examples.GrindCheckers.Common
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind

public theorem wp_join_same_eb {Γ : Env} {rs ts : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {bodies : Tup Cont [ts] → Blocks Val Cont rs [ts]}
    {entry : Tup Cont [ts] → Expr Val Cont rs} (P : Tup Val ts → Prop)
    (hentry : ∀ (J : Cont ts), (∀ xs, P xs → J xs m) → wp Γ Q X (entry (J, ())) m)
    (hbody : ∀ (J : Cont ts) xs, P xs → wp Γ Q X ((bodies (J, ())).get Member.here xs) m) :
    wp Γ Q X (Expr.group bodies entry) m :=
  wp_join_same P hbody hentry

public theorem wp_join_group_eb {Γ : Env} {rs ts : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {bodies : Tup Cont [ts] → Blocks Val Cont rs [ts]}
    {entry : Tup Cont [ts] → Expr Val Cont rs} (Inv : Tup Val ts → Mem 64 → Prop)
    (hentry : ∀ (J : Cont ts), (∀ xs m', Inv xs m' → J xs m') → wp Γ Q X (entry (J, ())) m)
    (hbody : ∀ (J : Cont ts) xs m', Inv xs m' → wp Γ Q X ((bodies (J, ())).get Member.here xs) m') :
    wp Γ Q X (Expr.group bodies entry) m :=
  wp_join_group Inv hbody hentry

public theorem bv8_eq_of_setWidth32_eq {a b : BitVec 8}
    (h : BitVec.setWidth 32 a = BitVec.setWidth 32 b) : a = b := by
  have h' := congrArg BitVec.toNat h
  simp only [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans a.isLt (by decide : 2 ^ 8 <
    2 ^ 32)),
    Nat.mod_eq_of_lt (Nat.lt_trans b.isLt (by decide : 2 ^ 8 < 2 ^ 32))] at h'
  exact BitVec.eq_of_toNat_eq h'

public theorem bv8_ne_of_setWidth32_ne {a b : BitVec 8}
    (h : BitVec.setWidth 32 a ≠ BitVec.setWidth 32 b) : a ≠ b :=
  fun heq => h (congrArg (BitVec.setWidth 32) heq)

@[expose] public def scrGuardSh (stPtr : BitVec 64) (ps : BwenL0C1ProbStruct) (pb : L0C1ProbBufs)
    (st0 : BwenL0C1StateStruct) (sb0 : L0C1Bufs) (RprobSh RsbSh : Mem 64 → Prop) : Mem 64 → Prop :=
  Shield (array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆ RprobSh ⋆
    cell64 (stPtr + 40#64) st0.cert.tmp_lo ⋆ cell64 (stPtr + 48#64) st0.cert.tmp_hi ⋆
    cell64 (stPtr + 56#64) st0.pPoolPHi ⋆ cell64 (stPtr + 80#64) st0.pColNormHi ⋆
    cell64 (stPtr + 88#64) st0.pColNormOk ⋆ cell64 (stPtr + 144#64) st0.pTileClG ⋆
    cell64 (stPtr + 152#64) st0.pTileMpMax ⋆ cell64 (stPtr + 160#64) st0.pTileMpCnt ⋆
    cell64 (stPtr + 168#64) st0.pCjBuf ⋆ cell64 (stPtr + 184#64) st0.flags ⋆
    cell64 (stPtr + 216#64) st0.nComps ⋆ cell64 (stPtr + 288#64) st0.nCoeffHi ⋆
    cell64 (stPtr + 296#64) st0.etaN ⋆ scrStShield stPtr st0 ⋆
    array64 st0.pPoolPHi sb0.poolPHiWs ⋆ array64 st0.pColNormHi sb0.colNormHiWs ⋆
    array (t := i8) st0.pColNormOk sb0.colNormOkBs ⋆
      array (t := i8) st0.pStackAssign sb0.stackAssignBs ⋆
    array64 st0.pTileClG sb0.tileClGWs ⋆
    array64 st0.pTileMpMax sb0.tileMpMaxWs ⋆ array64 st0.pTileMpCnt sb0.tileMpCntWs ⋆
    array64 st0.pCjBuf sb0.cjWs ⋆ RsbSh)

@[expose] public def scrColNormSh (probPtr stPtr topPtr : BitVec 64)
    (ps : BwenL0C1ProbStruct) (pb : L0C1ProbBufs) (jNat nNat : Nat)
    (st0 : BwenL0C1StateStruct) (sb0 : L0C1Bufs)
    (cnHiS clgS mmaxS mcntS cjS : List (BitVec 64)) (cnOkS topInit : List (BitVec 8))
    (RprobSh RsaRest RsbSh R : Mem 64 → Prop) : Mem 64 → Prop :=
  Shield (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
      ps.pRho, ps.pLo, ps.pHi] ⋆
    (array64 ps.pX (pb.xWs.take (jNat * nNat)) ⋆
     array64 (ps.pX + BitVec.ofNat 64 (8 * (jNat * nNat + nNat)))
       (pb.xWs.drop (jNat * nNat + nNat))) ⋆ array64 ps.pY pb.yWs ⋆ RprobSh ⋆
    cell64 (stPtr + 32#64) st0.cert.err_code ⋆ cell64 (stPtr + 56#64) st0.pPoolPHi ⋆
    cell64 (stPtr + 80#64) st0.pColNormHi ⋆ cell64 (stPtr + 88#64) st0.pColNormOk ⋆
    cell64 (stPtr + 96#64) st0.pStackAssign ⋆ cell64 (stPtr + 104#64) st0.pStackMm ⋆
    cell64 (stPtr + 144#64) st0.pTileClG ⋆ cell64 (stPtr + 152#64) st0.pTileMpMax ⋆
    cell64 (stPtr + 160#64) st0.pTileMpCnt ⋆ cell64 (stPtr + 168#64) st0.pCjBuf ⋆
    cell64 (stPtr + 184#64) st0.flags ⋆ cell64 (stPtr + 192#64) st0.cardK ⋆
    cell64 (stPtr + 200#64) st0.poolM ⋆ cell64 (stPtr + 216#64) st0.nComps ⋆
    cell64 (stPtr + 232#64) st0.stride ⋆ cell64 (stPtr + 240#64) st0.poolLen ⋆
    cell64 (stPtr + 248#64) st0.sp ⋆ cell64 (stPtr + 264#64) st0.curPos ⋆
    cell64 (stPtr + 288#64) st0.nCoeffHi ⋆ cell64 (stPtr + 296#64) st0.etaN ⋆
    scrStShield stPtr st0 ⋆
    array64 st0.pPoolPHi sb0.poolPHiWs ⋆ array64 st0.pColNormHi cnHiS ⋆
    array (t := i8) st0.pColNormOk cnOkS ⋆
    array (t := i8) topPtr topInit ⋆ RsaRest ⋆
    array64 st0.pStackMm sb0.stackMmWs ⋆ array64 st0.pTileClG clgS ⋆
    array64 st0.pTileMpMax mmaxS ⋆ array64 st0.pTileMpCnt mcntS ⋆
    array64 st0.pCjBuf cjS ⋆ RsbSh ⋆ R)

@[expose] public def scrFinClgSh (probPtr stPtr topPtr : BitVec 64)
    (ps : BwenL0C1ProbStruct) (pb : L0C1ProbBufs)
    (st0 : BwenL0C1StateStruct) (sb0 : L0C1Bufs) (tloS thiS : BitVec 64)
    (cnHiS mmaxS mcntS cjS : List (BitVec 64)) (cnOkS topInit : List (BitVec 8))
    (RprobSh RsaRest RsbSh R : Mem 64 → Prop) : Mem 64 → Prop :=
  Shield (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
      ps.pRho, ps.pLo, ps.pHi] ⋆ array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆ RprobSh ⋆
    cell64 (stPtr + 32#64) st0.cert.err_code ⋆ cell64 (stPtr + 40#64) tloS ⋆
    cell64 (stPtr + 48#64) thiS ⋆ cell64 (stPtr + 56#64) st0.pPoolPHi ⋆
    cell64 (stPtr + 80#64) st0.pColNormHi ⋆ cell64 (stPtr + 88#64) st0.pColNormOk ⋆
    cell64 (stPtr + 96#64) st0.pStackAssign ⋆ cell64 (stPtr + 104#64) st0.pStackMm ⋆
    cell64 (stPtr + 152#64) st0.pTileMpMax ⋆ cell64 (stPtr + 160#64) st0.pTileMpCnt ⋆
    cell64 (stPtr + 168#64) st0.pCjBuf ⋆ cell64 (stPtr + 184#64) st0.flags ⋆
    cell64 (stPtr + 192#64) st0.cardK ⋆ cell64 (stPtr + 200#64) st0.poolM ⋆
    cell64 (stPtr + 232#64) st0.stride ⋆ cell64 (stPtr + 240#64) st0.poolLen ⋆
    cell64 (stPtr + 248#64) st0.sp ⋆ cell64 (stPtr + 264#64) st0.curPos ⋆
    cell64 (stPtr + 288#64) st0.nCoeffHi ⋆ cell64 (stPtr + 296#64) st0.etaN ⋆
    scrStShield stPtr st0 ⋆
    array64 st0.pPoolPHi sb0.poolPHiWs ⋆ array64 st0.pColNormHi cnHiS ⋆
    array (t := i8) st0.pColNormOk cnOkS ⋆
    array (t := i8) topPtr topInit ⋆ RsaRest ⋆
    array64 st0.pStackMm sb0.stackMmWs ⋆ array64 st0.pTileMpMax mmaxS ⋆
    array64 st0.pTileMpCnt mcntS ⋆ array64 st0.pCjBuf cjS ⋆ RsbSh ⋆ R)

@[expose] public def scrFinMpSh (probPtr stPtr topPtr : BitVec 64)
    (ps : BwenL0C1ProbStruct) (pb : L0C1ProbBufs)
    (st0 : BwenL0C1StateStruct) (sb0 : L0C1Bufs) (tloS thiS : BitVec 64)
    (cnHiS clgS cjS : List (BitVec 64)) (cnOkS topInit : List (BitVec 8))
    (RprobSh RsaRest RsbSh R : Mem 64 → Prop) : Mem 64 → Prop :=
  Shield (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
      ps.pRho, ps.pLo, ps.pHi] ⋆ array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆ RprobSh ⋆
    cell64 (stPtr + 40#64) tloS ⋆ cell64 (stPtr + 48#64) thiS ⋆
    cell64 (stPtr + 56#64) st0.pPoolPHi ⋆ cell64 (stPtr + 80#64) st0.pColNormHi ⋆
    cell64 (stPtr + 88#64) st0.pColNormOk ⋆ cell64 (stPtr + 96#64) st0.pStackAssign ⋆
    cell64 (stPtr + 104#64) st0.pStackMm ⋆ cell64 (stPtr + 144#64) st0.pTileClG ⋆
    cell64 (stPtr + 168#64) st0.pCjBuf ⋆ cell64 (stPtr + 184#64) st0.flags ⋆
    cell64 (stPtr + 192#64) st0.cardK ⋆ cell64 (stPtr + 200#64) st0.poolM ⋆
    cell64 (stPtr + 216#64) st0.nComps ⋆ cell64 (stPtr + 232#64) st0.stride ⋆
    cell64 (stPtr + 240#64) st0.poolLen ⋆ cell64 (stPtr + 248#64) st0.sp ⋆
    cell64 (stPtr + 264#64) st0.curPos ⋆ cell64 (stPtr + 288#64) st0.nCoeffHi ⋆
    cell64 (stPtr + 296#64) st0.etaN ⋆ scrStShield stPtr st0 ⋆
    array64 st0.pPoolPHi sb0.poolPHiWs ⋆ array64 st0.pColNormHi cnHiS ⋆
    array (t := i8) st0.pColNormOk cnOkS ⋆
    array (t := i8) topPtr topInit ⋆ RsaRest ⋆
    array64 st0.pStackMm sb0.stackMmWs ⋆ array64 st0.pTileClG clgS ⋆
    array64 st0.pCjBuf cjS ⋆ RsbSh ⋆ R)

@[expose] public def scrColSqSh (probPtr stPtr topPtr : BitVec 64)
    (ps : BwenL0C1ProbStruct) (pb : L0C1ProbBufs)
    (st0 : BwenL0C1StateStruct) (sb0 : L0C1Bufs) (nLo : BitVec 64)
    (clgS mmaxS mcntS cjS : List (BitVec 64)) (topInit : List (BitVec 8))
    (RprobSh RsaRest RsbSh R : Mem 64 → Prop) : Mem 64 → Prop :=
  Shield (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
      ps.pRho, ps.pLo, ps.pHi] ⋆ array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆ RprobSh ⋆
    cell64 (stPtr + 40#64) nLo ⋆ cell64 (stPtr + 56#64) st0.pPoolPHi ⋆
    cell64 (stPtr + 96#64) st0.pStackAssign ⋆ cell64 (stPtr + 104#64) st0.pStackMm ⋆
    cell64 (stPtr + 144#64) st0.pTileClG ⋆ cell64 (stPtr + 152#64) st0.pTileMpMax ⋆
    cell64 (stPtr + 160#64) st0.pTileMpCnt ⋆ cell64 (stPtr + 168#64) st0.pCjBuf ⋆
    cell64 (stPtr + 184#64) st0.flags ⋆ cell64 (stPtr + 192#64) st0.cardK ⋆
    cell64 (stPtr + 200#64) st0.poolM ⋆ cell64 (stPtr + 216#64) st0.nComps ⋆
    cell64 (stPtr + 232#64) st0.stride ⋆ cell64 (stPtr + 240#64) st0.poolLen ⋆
    cell64 (stPtr + 248#64) st0.sp ⋆ cell64 (stPtr + 264#64) st0.curPos ⋆
    cell64 (stPtr + 288#64) st0.nCoeffHi ⋆ cell64 (stPtr + 296#64) st0.etaN ⋆
    scrStShield stPtr st0 ⋆ array64 st0.pPoolPHi sb0.poolPHiWs ⋆
    array (t := i8) topPtr topInit ⋆ RsaRest ⋆
    array64 st0.pStackMm sb0.stackMmWs ⋆ array64 st0.pTileClG clgS ⋆
    array64 st0.pTileMpMax mmaxS ⋆ array64 st0.pTileMpCnt mcntS ⋆
    array64 st0.pCjBuf cjS ⋆ RsbSh ⋆ R)

@[expose] public def scrDotMidSh (probPtr stPtr : BitVec 64)
    (ps : BwenL0C1ProbStruct) (pb : L0C1ProbBufs)
    (st0 : BwenL0C1StateStruct) (sb0 : L0C1Bufs) (topInit : List (BitVec 8))
    (RprobSh RsaRest RsbSh : Mem 64 → Prop) : Mem 64 → Prop :=
  Shield (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
      ps.pRho, ps.pLo, ps.pHi] ⋆ array64 ps.pX pb.xWs ⋆ RprobSh ⋆
    cell64 (stPtr + 32#64) st0.cert.err_code ⋆ cell64 (stPtr + 56#64) st0.pPoolPHi ⋆
    cell64 (stPtr + 80#64) st0.pColNormHi ⋆ cell64 (stPtr + 88#64) st0.pColNormOk ⋆
    cell64 (stPtr + 96#64) st0.pStackAssign ⋆ cell64 (stPtr + 104#64) st0.pStackMm ⋆
    cell64 (stPtr + 144#64) st0.pTileClG ⋆ cell64 (stPtr + 152#64) st0.pTileMpMax ⋆
    cell64 (stPtr + 160#64) st0.pTileMpCnt ⋆ cell64 (stPtr + 168#64) st0.pCjBuf ⋆
    cell64 (stPtr + 184#64) st0.flags ⋆ cell64 (stPtr + 192#64) st0.cardK ⋆
    cell64 (stPtr + 200#64) st0.poolM ⋆ cell64 (stPtr + 216#64) st0.nComps ⋆
    cell64 (stPtr + 232#64) st0.stride ⋆ cell64 (stPtr + 240#64) st0.poolLen ⋆
    cell64 (stPtr + 248#64) st0.sp ⋆ cell64 (stPtr + 264#64) st0.curPos ⋆
    cell64 (stPtr + 288#64) st0.nCoeffHi ⋆ cell64 (stPtr + 296#64) st0.etaN ⋆
    scrStShield stPtr st0 ⋆ array64 st0.pPoolPHi sb0.poolPHiWs ⋆
    array64 st0.pColNormHi sb0.colNormHiWs ⋆ array (t := i8) st0.pColNormOk sb0.colNormOkBs ⋆
    array (t := i8) (st0.pStackAssign + (st0.sp - 1#64) * st0.stride) topInit ⋆ RsaRest ⋆
    array64 st0.pStackMm sb0.stackMmWs ⋆ array64 st0.pTileClG sb0.tileClGWs ⋆
    array64 st0.pTileMpMax sb0.tileMpMaxWs ⋆ array64 st0.pTileMpCnt sb0.tileMpCntWs ⋆
    array64 st0.pCjBuf sb0.cjWs ⋆ RsbSh)

/-! ## 1. Pure Helpers for `ScreenTop` -/

public theorem decodeL0C1Stack_congr {p stride : Nat}
    {a1 a2 : List (BitVec 8)} {m1 m2 : List (BitVec 64)} :
    ∀ k : Nat,
      (∀ r < k, ∀ j : Fin p, a1.getD (r * stride + j.val) 0#8 = a2.getD (r * stride + j.val) 0#8) →
      (∀ r < k, m1.getD r 0#64 = m2.getD r 0#64) →
      decodeL0C1Stack p stride a1 m1 k = decodeL0C1Stack p stride a2 m2 k
  | 0, _, _ => rfl
  | k + 1, ha, hm => by
    simp only [decodeL0C1Stack]; congr 1
    · unfold decodeL0C1Node; congr 1
      · funext j; exact ha k (Nat.lt_succ_self k) j
      · exact hm k (Nat.lt_succ_self k)
    · exact decodeL0C1Stack_congr k (fun r hr => ha r (by omega)) (fun r hr => hm r (by omega))

public theorem i8_row_take_len {bs : List (BitVec 8)} {rows stride r : Nat}
    (hlen : bs.length = rows * stride) (hr : r < rows) :
    ((bs.drop (r * stride)).take stride).length = stride := by
  simp only [List.length_take, List.length_drop, hlen]
  have h1 : r * stride + stride = (r + 1) * stride := (Nat.succ_mul r stride).symm
  have h2 : (r + 1) * stride ≤ rows * stride := Nat.mul_le_mul_right stride hr
  omega

public theorem i8_row_take_getD {bs : List (BitVec 8)} {r stride j : Nat} (hj : j < stride) :
    ((bs.drop (r * stride)).take stride).getD j 0#8 = bs.getD (r * stride + j) 0#8 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take, List.getElem?_drop, hj, ↓reduceIte]

public theorem array64_cert_slice {base : BitVec 64} {ws : List (BitVec 64)}
    {offBV nBV : BitVec 64} {n : Nat}
    (hnEq : nBV.toNat = n) (hfit : offBV.toNat + n ≤ ws.length) (h58 : ws.length < 2 ^ 58) :
    ((ws.drop offBV.toNat).take n).length = n ∧
    array64 base ws =
      (array64 (base + offBV * 8#64) ((ws.drop offBV.toNat).take n) ⋆
        (array64 base (ws.take offBV.toNat) ⋆
         array64 (base + BitVec.ofNat 64 (8 * (offBV.toNat + n))) (ws.drop (offBV.toNat + n)))) :=
           by
  refine ⟨by simp; omega, ?_⟩
  have ha1 : base + BitVec.ofNat 64 (8 * offBV.toNat) = base + offBV * 8#64 := by
    congr 1; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]
    have h8 : 8 % 2 ^ 64 = 8 := rfl
    rw [h8, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  have ha2 : base + BitVec.ofNat 64 (8 * offBV.toNat) + BitVec.ofNat 64 (8 * n) =
      base + BitVec.ofNat 64 (8 * (offBV.toNat + n)) := by
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq;
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  rw [array64_split_at base ws offBV.toNat (by omega),
    array64_split_at (base + BitVec.ofNat 64 (8 *
      offBV.toNat)) (ws.drop offBV.toNat) n (by simp; omega),
    List.drop_drop, ha2, ha1]
  rw [sep_comm (array64 base _), sep_assoc, sep_comm (array64 base _)]

public theorem finSum_fin64_step' {g : Nat} (hg : g < 64) (f : Fin 64 → Rat) :
    finSum (fun k : Fin 64 => if k.val < g + 1 then f k else 0) =
      finSum (fun k : Fin 64 => if k.val < g then f k else 0) + f ⟨g, hg⟩ := by
  rw [show f ⟨g, hg⟩ = finSum (fun k : Fin 64 => if k = ⟨g, hg⟩ then f ⟨g, hg⟩ else 0) from
      (finSum_ite_eq ⟨g, hg⟩ _).symm, ← finSum_add]
  refine finSum_congr fun k => ?_
  by_cases hkg : k.val = g
  · have hkf : k = ⟨g, hg⟩ := Fin.ext hkg; subst hkf; simp; exact (Rat.zero_add _).symm
  · have hne : k ≠ ⟨g, hg⟩ := fun h => hkg (congrArg Fin.val h)
    have hiff : (k.val < g + 1) ↔ (k.val < g) := by omega
    simp [hne, hiff]; exact (Rat.add_zero _).symm

public theorem finSum_lt_zero' {n : Nat} (f : Fin n → Rat) :
    finSum (fun k : Fin n => if k.val < 0 then f k else 0) = 0 := by
  have hz : (fun k : Fin n => if k.val < 0 then f k else 0) = fun _ => 0 := funext fun _ => by simp
  rw [hz]; exact finSum_zero

public theorem finSum_lt_full' {n : Nat} (f : Fin n → Rat) :
    finSum (fun k : Fin n => if k.val < n then f k else 0) = finSum f :=
  finSum_congr fun k => by simp [k.isLt]

public theorem rat_max_zero_eq_zero {x : Rat} (hx : x ≤ 0) : max (0 : Rat) x = 0 := by
  change (if (0 : Rat) ≤ x then x else 0) = 0; split <;> grind

public theorem rat_sub_le_sub_right {a b c : Rat} (h : a ≤ b) : a - c ≤ b - c := by grind

public theorem rat_add_max_le {ch cj l mu lm dh chN : Rat}
    (hlm : lm ≤ l + mu) (hdh : cj - lm ≤ dh) (hdh0 : 0 ≤ dh) (hadd : ch + dh ≤ chN) :
    ch + max 0 (cj - l - mu) ≤ chN := by
  change ch + (if (0 : Rat) ≤ cj - l - mu then cj - l - mu else 0) ≤ chN; split <;> grind

public theorem rat_add_max_le_self {ch cj l mu lm dh : Rat}
    (hlm : lm ≤ l + mu) (hdh : cj - lm ≤ dh) (hdh0 : dh ≤ 0) :
    ch + max 0 (cj - l - mu) ≤ ch := by
  change ch + (if (0 : Rat) ≤ cj - l - mu then cj - l - mu else 0) ≤ ch; split <;> grind

public theorem wp_with_ro_lam0 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {e : Expr Val Cont rs} {m : Mem 64}
    {flags lam0Ptr compPtr certWPtr : BitVec 64} {lam0Ws compWs certWs : List (BitVec 64)}
    {P R : Mem 64 → Prop}
    (hm : (P ⋆ R) m) (hRo : L0C1CertRo flags lam0Ptr compPtr certWPtr lam0Ws compWs certWs R)
    (h : (∃ Rl, (array64 lam0Ptr lam0Ws ⋆ Rl) m) → wp Γ Q X e m) : wp Γ Q X e m :=
  h (certRo_lift hm hRo).1

public theorem array64_det {a : BitVec 64} : ∀ {ws : List (BitVec 64)} {m1 m2 : Mem 64},
    array64 a ws m1 → array64 a ws m2 → m1 = m2
  | [], _, _, h1, h2 => by
      rw [array64] at h1 h2; rw [emp_iff] at h1 h2; exact h1.trans h2.symm
  | _ :: _, _, _, h1, h2 => by
      rw [array64] at h1 h2
      rcases sep_iff.mp h1 with ⟨c1, r1, rfl, _, hc1, hr1⟩
      rcases sep_iff.mp h2 with ⟨c2, r2, rfl, _, hc2, hr2⟩
      unfold cell64 at hc1 hc2; rw [← hc1, ← hc2, array64_det hr1 hr2]

/-! ## 2. `l0c1_screen_top_wp` (Function 13) -/

@[expose] public def scrStNoTmp (stPtr : BitVec 64) (st : BwenL0C1StateStruct)
    (errC curP : BitVec 64) : Mem 64 → Prop :=
  cell64 (stPtr + 32#64) errC ⋆ cell64 (stPtr + 56#64) st.pPoolPHi ⋆
  cell64 (stPtr + 80#64) st.pColNormHi ⋆ cell64 (stPtr + 88#64) st.pColNormOk ⋆
  cell64 (stPtr + 96#64) st.pStackAssign ⋆ cell64 (stPtr + 104#64) st.pStackMm ⋆
  cell64 (stPtr + 144#64) st.pTileClG ⋆ cell64 (stPtr + 152#64) st.pTileMpMax ⋆
  cell64 (stPtr + 160#64) st.pTileMpCnt ⋆ cell64 (stPtr + 168#64) st.pCjBuf ⋆
  cell64 (stPtr + 184#64) st.flags ⋆ cell64 (stPtr + 192#64) st.cardK ⋆
  cell64 (stPtr + 200#64) st.poolM ⋆ cell64 (stPtr + 216#64) st.nComps ⋆
  cell64 (stPtr + 232#64) st.stride ⋆ cell64 (stPtr + 240#64) st.poolLen ⋆
  cell64 (stPtr + 248#64) st.sp ⋆ cell64 (stPtr + 264#64) curP ⋆
  cell64 (stPtr + 288#64) st.nCoeffHi ⋆ cell64 (stPtr + 296#64) st.etaN ⋆
  scrStShield stPtr st

public theorem scrStCells_split_tmp (stPtr : BitVec 64) (st : BwenL0C1StateStruct)
    (errC tlo thi curP : BitVec 64) :
    scrStCells stPtr st errC tlo thi curP =
      (cell64 (stPtr + 40#64) tlo ⋆ cell64 (stPtr + 48#64) thi ⋆ scrStNoTmp stPtr st errC curP) :=
        by
  unfold scrStCells scrStNoTmp; ac_rfl

public theorem scr_mp_pack {probPtr stPtr topPtr errC tloS thiS : BitVec 64}
    {ps : BwenL0C1ProbStruct} {pb : L0C1ProbBufs}
    {st0 : BwenL0C1StateStruct} {sb0 : L0C1Bufs}
    {cnHiS clgS mmaxS mcntS cjS : List (BitVec 64)} {cnOkS topInit : List (BitVec 8)}
    {RprobSh RsaRest RsbSh R : Mem 64 → Prop} :
    (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
        ps.pRho, ps.pLo, ps.pHi] ⋆ array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆ RprobSh ⋆
      scrStCells stPtr st0 errC tloS thiS st0.curPos ⋆
      array64 st0.pPoolPHi sb0.poolPHiWs ⋆ array64 st0.pColNormHi cnHiS ⋆
      array (t := i8) st0.pColNormOk cnOkS ⋆
      array (t := i8) topPtr topInit ⋆ RsaRest ⋆
      array64 st0.pStackMm sb0.stackMmWs ⋆ array64 st0.pTileClG clgS ⋆
      array64 st0.pTileMpMax mmaxS ⋆ array64 st0.pTileMpCnt mcntS ⋆
      array64 st0.pCjBuf cjS ⋆ RsbSh ⋆ R) =
    (cell64 (stPtr + 32#64) errC ⋆
      cell64 (stPtr + 152#64) st0.pTileMpMax ⋆ cell64 (stPtr + 160#64) st0.pTileMpCnt ⋆
      array64 st0.pTileMpMax mmaxS ⋆ array64 st0.pTileMpCnt mcntS ⋆
      scrFinMpSh probPtr stPtr topPtr ps pb st0 sb0 tloS thiS cnHiS clgS cjS cnOkS topInit RprobSh
        RsaRest RsbSh R) := by
  unfold scrStCells scrFinMpSh Shield; ac_rfl

public theorem scr_col_norm_pack {probPtr stPtr topPtr tloS thiS : BitVec 64}
    {ps : BwenL0C1ProbStruct} {pb : L0C1ProbBufs} {jNat nNat : Nat}
    {st0 : BwenL0C1StateStruct} {sb0 : L0C1Bufs}
    {xCol cnHiS clgS mmaxS mcntS cjS : List (BitVec 64)} {cnOkS topInit : List (BitVec 8)}
    {RprobSh RsaRest RsbSh R : Mem 64 → Prop} {xColPtr : BitVec 64} :
    (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
        ps.pRho, ps.pLo, ps.pHi] ⋆
      (array64 xColPtr xCol ⋆
        (array64 ps.pX (pb.xWs.take (jNat * nNat)) ⋆
         array64 (ps.pX + BitVec.ofNat 64 (8 * (jNat * nNat + nNat)))
           (pb.xWs.drop (jNat * nNat + nNat)))) ⋆
      array64 ps.pY pb.yWs ⋆ RprobSh ⋆
      scrStCells stPtr st0 st0.cert.err_code tloS thiS st0.curPos ⋆
      array64 st0.pPoolPHi sb0.poolPHiWs ⋆ array64 st0.pColNormHi cnHiS ⋆
      array (t := i8) st0.pColNormOk cnOkS ⋆
      array (t := i8) topPtr topInit ⋆ RsaRest ⋆
      array64 st0.pStackMm sb0.stackMmWs ⋆ array64 st0.pTileClG clgS ⋆
      array64 st0.pTileMpMax mmaxS ⋆ array64 st0.pTileMpCnt mcntS ⋆
      array64 st0.pCjBuf cjS ⋆ RsbSh ⋆ R) =
    (cell64 (stPtr + 40#64) tloS ⋆ cell64 (stPtr + 48#64) thiS ⋆ array64 xColPtr xCol ⋆
      scrColNormSh probPtr stPtr topPtr ps pb jNat nNat st0 sb0 cnHiS clgS mmaxS mcntS cjS cnOkS
        topInit RprobSh RsaRest RsbSh R) := by
  unfold scrStCells scrColNormSh Shield; ac_rfl

public theorem scr_col_sq_pack {probPtr stPtr topPtr errC nLo nHi : BitVec 64}
    {ps : BwenL0C1ProbStruct} {pb : L0C1ProbBufs}
    {st0 : BwenL0C1StateStruct} {sb0 : L0C1Bufs}
    {cnHiS clgS mmaxS mcntS cjS : List (BitVec 64)} {cnOkS topInit : List (BitVec 8)}
    {RprobSh RsaRest RsbSh R : Mem 64 → Prop} :
    (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
        ps.pRho, ps.pLo, ps.pHi] ⋆ array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆ RprobSh ⋆
      scrStCells stPtr st0 errC nLo nHi st0.curPos ⋆
      array64 st0.pPoolPHi sb0.poolPHiWs ⋆ array64 st0.pColNormHi cnHiS ⋆
      array (t := i8) st0.pColNormOk cnOkS ⋆
      array (t := i8) topPtr topInit ⋆ RsaRest ⋆
      array64 st0.pStackMm sb0.stackMmWs ⋆ array64 st0.pTileClG clgS ⋆
      array64 st0.pTileMpMax mmaxS ⋆ array64 st0.pTileMpCnt mcntS ⋆
      array64 st0.pCjBuf cjS ⋆ RsbSh ⋆ R) =
    (cell64 (stPtr + 32#64) errC ⋆ cell64 (stPtr + 48#64) nHi ⋆
      cell64 (stPtr + 80#64) st0.pColNormHi ⋆ cell64 (stPtr + 88#64) st0.pColNormOk ⋆
      array64 st0.pColNormHi cnHiS ⋆ array (t := i8) st0.pColNormOk cnOkS ⋆
      scrColSqSh probPtr stPtr topPtr ps pb st0 sb0 nLo clgS mmaxS mcntS cjS topInit RprobSh RsaRest
        RsbSh R) := by
  unfold scrStCells scrColSqSh Shield; ac_rfl

@[expose] public def scrAstSh (probPtr stPtr topPtr : BitVec 64)
    (ps : BwenL0C1ProbStruct) (pb : L0C1ProbBufs)
    (st0 : BwenL0C1StateStruct) (sb0 : L0C1Bufs) (dLo dHi : BitVec 64)
    (cnHiN cjN : List (BitVec 64)) (cnOkN topInit : List (BitVec 8))
    (RprobSh RsaRest RsbSh : Mem 64 → Prop) : Mem 64 → Prop :=
  Shield (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
      ps.pRho, ps.pLo, ps.pHi] ⋆ array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆ RprobSh ⋆
    cell64 (stPtr + 40#64) dLo ⋆ cell64 (stPtr + 48#64) dHi ⋆
    cell64 (stPtr + 56#64) st0.pPoolPHi ⋆ cell64 (stPtr + 80#64) st0.pColNormHi ⋆
    cell64 (stPtr + 88#64) st0.pColNormOk ⋆ cell64 (stPtr + 96#64) st0.pStackAssign ⋆
    cell64 (stPtr + 104#64) st0.pStackMm ⋆ cell64 (stPtr + 168#64) st0.pCjBuf ⋆
    cell64 (stPtr + 184#64) st0.flags ⋆ cell64 (stPtr + 192#64) st0.cardK ⋆
    cell64 (stPtr + 200#64) st0.poolM ⋆ cell64 (stPtr + 216#64) st0.nComps ⋆
    cell64 (stPtr + 232#64) st0.stride ⋆ cell64 (stPtr + 240#64) st0.poolLen ⋆
    cell64 (stPtr + 248#64) st0.sp ⋆ cell64 (stPtr + 264#64) st0.curPos ⋆
    cell64 (stPtr + 288#64) st0.nCoeffHi ⋆ cell64 (stPtr + 296#64) st0.etaN ⋆
    scrStShield stPtr st0 ⋆
    array64 st0.pPoolPHi sb0.poolPHiWs ⋆ array64 st0.pColNormHi cnHiN ⋆
    array (t := i8) st0.pColNormOk cnOkN ⋆ array (t := i8) topPtr topInit ⋆ RsaRest ⋆
    array64 st0.pStackMm sb0.stackMmWs ⋆ array64 st0.pCjBuf cjN ⋆ RsbSh)

public theorem scr_ast_pack {probPtr stPtr topPtr errC dLo dHi : BitVec 64}
    {ps : BwenL0C1ProbStruct} {pb : L0C1ProbBufs}
    {st0 : BwenL0C1StateStruct} {sb0 : L0C1Bufs}
    {cnHiN clgS mmaxS mcntS cjN : List (BitVec 64)} {cnOkN topInit : List (BitVec 8)}
    {RprobSh RsaRest RsbSh R : Mem 64 → Prop} :
    (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
        ps.pRho, ps.pLo, ps.pHi] ⋆ array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆ RprobSh ⋆
      scrStCells stPtr st0 errC dLo dHi st0.curPos ⋆
      array64 st0.pPoolPHi sb0.poolPHiWs ⋆ array64 st0.pColNormHi cnHiN ⋆
      array (t := i8) st0.pColNormOk cnOkN ⋆
      array (t := i8) topPtr topInit ⋆ RsaRest ⋆
      array64 st0.pStackMm sb0.stackMmWs ⋆ array64 st0.pTileClG clgS ⋆
      array64 st0.pTileMpMax mmaxS ⋆ array64 st0.pTileMpCnt mcntS ⋆
      array64 st0.pCjBuf cjN ⋆ RsbSh ⋆ R) =
    (cell64 (stPtr + 32#64) errC ⋆ cell64 (stPtr + 144#64) st0.pTileClG ⋆
      cell64 (stPtr + 152#64) st0.pTileMpMax ⋆ cell64 (stPtr + 160#64) st0.pTileMpCnt ⋆
      array64 st0.pTileClG clgS ⋆ array64 st0.pTileMpMax mmaxS ⋆ array64 st0.pTileMpCnt mcntS ⋆
      scrAstSh probPtr stPtr topPtr ps pb st0 sb0 dLo dHi cnHiN cjN cnOkN topInit RprobSh RsaRest
        RsbSh ⋆ R) := by
  unfold scrStCells scrAstSh Shield; ac_rfl

public theorem scr_guard_pack {probPtr stPtr errC : BitVec 64}
    {ps : BwenL0C1ProbStruct} {pb : L0C1ProbBufs}
    {st0 : BwenL0C1StateStruct} {sb0 : L0C1Bufs}
    {RprobSh RsbSh R : Mem 64 → Prop} :
    (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
        ps.pRho, ps.pLo, ps.pHi] ⋆ array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆ RprobSh ⋆
      scrStCells stPtr st0 errC st0.cert.tmp_lo st0.cert.tmp_hi st0.curPos ⋆
      array64 st0.pPoolPHi sb0.poolPHiWs ⋆ array64 st0.pColNormHi sb0.colNormHiWs ⋆
      array (t := i8) st0.pColNormOk sb0.colNormOkBs ⋆
        array (t := i8) st0.pStackAssign sb0.stackAssignBs ⋆
      array64 st0.pStackMm sb0.stackMmWs ⋆ array64 st0.pTileClG sb0.tileClGWs ⋆
      array64 st0.pTileMpMax sb0.tileMpMaxWs ⋆ array64 st0.pTileMpCnt sb0.tileMpCntWs ⋆
      array64 st0.pCjBuf sb0.cjWs ⋆ RsbSh ⋆ R) =
    (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
        ps.pRho, ps.pLo, ps.pHi] ⋆
      cell64 (stPtr + 32#64) errC ⋆ cell64 (stPtr + 96#64) st0.pStackAssign ⋆
      cell64 (stPtr + 104#64) st0.pStackMm ⋆ cell64 (stPtr + 192#64) st0.cardK ⋆
      cell64 (stPtr + 200#64) st0.poolM ⋆ cell64 (stPtr + 232#64) st0.stride ⋆
      cell64 (stPtr + 240#64) st0.poolLen ⋆ cell64 (stPtr + 248#64) st0.sp ⋆
      cell64 (stPtr + 264#64) st0.curPos ⋆ array64 st0.pStackMm sb0.stackMmWs ⋆
      scrGuardSh stPtr ps pb st0 sb0 RprobSh RsbSh ⋆ R) := by
  unfold scrStCells scrGuardSh Shield; ac_rfl

public theorem scr_dot_mid_pack {probPtr stPtr tlo thi : BitVec 64}
    {ps : BwenL0C1ProbStruct} {pb : L0C1ProbBufs}
    {st0 : BwenL0C1StateStruct} {sb0 : L0C1Bufs} {topInit : List (BitVec 8)}
    {RprobSh RsaRest RsbSh R : Mem 64 → Prop} :
    (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
        ps.pRho, ps.pLo, ps.pHi] ⋆ array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆ RprobSh ⋆
      scrStCells stPtr st0 st0.cert.err_code tlo thi st0.curPos ⋆
      array64 st0.pPoolPHi sb0.poolPHiWs ⋆ array64 st0.pColNormHi sb0.colNormHiWs ⋆
      array (t := i8) st0.pColNormOk sb0.colNormOkBs ⋆
      array (t := i8) (st0.pStackAssign + (st0.sp - 1#64) * st0.stride) topInit ⋆ RsaRest ⋆
      array64 st0.pStackMm sb0.stackMmWs ⋆ array64 st0.pTileClG sb0.tileClGWs ⋆
      array64 st0.pTileMpMax sb0.tileMpMaxWs ⋆ array64 st0.pTileMpCnt sb0.tileMpCntWs ⋆
      array64 st0.pCjBuf sb0.cjWs ⋆ RsbSh ⋆ R) =
    (cell64 (stPtr + 40#64) tlo ⋆ cell64 (stPtr + 48#64) thi ⋆
      (array64 ps.pY pb.yWs ⋆ scrDotMidSh probPtr stPtr ps pb st0 sb0 topInit RprobSh RsaRest RsbSh)
        ⋆ R) := by
  unfold scrStCells scrDotMidSh Shield; ac_rfl

@[expose] public def scrInitClgSh (probPtr stPtr topPtr tlo thi : BitVec 64)
    (ps : BwenL0C1ProbStruct) (pb : L0C1ProbBufs)
    (st0 : BwenL0C1StateStruct) (sb0 : L0C1Bufs) (topInit : List (BitVec 8))
    (RprobSh RsaRest RsbSh R : Mem 64 → Prop) : Mem 64 → Prop :=
  Shield (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
      ps.pRho, ps.pLo, ps.pHi] ⋆ array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆ RprobSh ⋆
    cell64 (stPtr + 32#64) st0.cert.err_code ⋆ cell64 (stPtr + 40#64) tlo ⋆
    cell64 (stPtr + 48#64) thi ⋆ cell64 (stPtr + 56#64) st0.pPoolPHi ⋆
    cell64 (stPtr + 80#64) st0.pColNormHi ⋆ cell64 (stPtr + 88#64) st0.pColNormOk ⋆
    cell64 (stPtr + 96#64) st0.pStackAssign ⋆ cell64 (stPtr + 104#64) st0.pStackMm ⋆
    cell64 (stPtr + 152#64) st0.pTileMpMax ⋆ cell64 (stPtr + 160#64) st0.pTileMpCnt ⋆
    cell64 (stPtr + 168#64) st0.pCjBuf ⋆ cell64 (stPtr + 184#64) st0.flags ⋆
    cell64 (stPtr + 192#64) st0.cardK ⋆ cell64 (stPtr + 200#64) st0.poolM ⋆
    cell64 (stPtr + 232#64) st0.stride ⋆ cell64 (stPtr + 240#64) st0.poolLen ⋆
    cell64 (stPtr + 248#64) st0.sp ⋆ cell64 (stPtr + 264#64) st0.curPos ⋆
    cell64 (stPtr + 288#64) st0.nCoeffHi ⋆ cell64 (stPtr + 296#64) st0.etaN ⋆
    scrStShield stPtr st0 ⋆ array64 st0.pPoolPHi sb0.poolPHiWs ⋆
    array64 st0.pColNormHi sb0.colNormHiWs ⋆ array (t := i8) st0.pColNormOk sb0.colNormOkBs ⋆
    array (t := i8) topPtr topInit ⋆ RsaRest ⋆ array64 st0.pStackMm sb0.stackMmWs ⋆
    array64 st0.pTileMpMax sb0.tileMpMaxWs ⋆ array64 st0.pTileMpCnt sb0.tileMpCntWs ⋆
    array64 st0.pCjBuf sb0.cjWs ⋆ RsbSh ⋆ R)

public theorem scr_init_clg_pack {probPtr stPtr topPtr tlo thi : BitVec 64}
    {ps : BwenL0C1ProbStruct} {pb : L0C1ProbBufs}
    {st0 : BwenL0C1StateStruct} {sb0 : L0C1Bufs} {clgC : List (BitVec 64)} {topInit :
      List (BitVec 8)}
    {RprobSh RsaRest RsbSh R : Mem 64 → Prop} :
    (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
        ps.pRho, ps.pLo, ps.pHi] ⋆ array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆ RprobSh ⋆
      scrStCells stPtr st0 st0.cert.err_code tlo thi st0.curPos ⋆
      array64 st0.pPoolPHi sb0.poolPHiWs ⋆ array64 st0.pColNormHi sb0.colNormHiWs ⋆
      array (t := i8) st0.pColNormOk sb0.colNormOkBs ⋆
      array (t := i8) topPtr topInit ⋆ RsaRest ⋆
      array64 st0.pStackMm sb0.stackMmWs ⋆ array64 st0.pTileClG clgC ⋆
      array64 st0.pTileMpMax sb0.tileMpMaxWs ⋆ array64 st0.pTileMpCnt sb0.tileMpCntWs ⋆
      array64 st0.pCjBuf sb0.cjWs ⋆ RsbSh ⋆ R) =
    (cell64 (stPtr + 144#64) st0.pTileClG ⋆ cell64 (stPtr + 216#64) st0.nComps ⋆
      array64 st0.pTileClG clgC ⋆
      scrInitClgSh probPtr stPtr topPtr tlo thi ps pb st0 sb0 topInit RprobSh RsaRest RsbSh R) := by
  unfold scrStCells scrInitClgSh Shield; ac_rfl

@[expose] public def scrInitMpSh (probPtr stPtr topPtr tlo thi : BitVec 64)
    (ps : BwenL0C1ProbStruct) (pb : L0C1ProbBufs)
    (st0 : BwenL0C1StateStruct) (sb0 : L0C1Bufs) (clg3 : List (BitVec 64)) (topInit :
      List (BitVec 8))
    (RprobSh RsaRest RsbSh R : Mem 64 → Prop) : Mem 64 → Prop :=
  Shield (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
      ps.pRho, ps.pLo, ps.pHi] ⋆ array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆ RprobSh ⋆
    cell64 (stPtr + 32#64) st0.cert.err_code ⋆ cell64 (stPtr + 40#64) tlo ⋆
    cell64 (stPtr + 48#64) thi ⋆ cell64 (stPtr + 56#64) st0.pPoolPHi ⋆
    cell64 (stPtr + 80#64) st0.pColNormHi ⋆ cell64 (stPtr + 88#64) st0.pColNormOk ⋆
    cell64 (stPtr + 96#64) st0.pStackAssign ⋆ cell64 (stPtr + 104#64) st0.pStackMm ⋆
    cell64 (stPtr + 144#64) st0.pTileClG ⋆ cell64 (stPtr + 168#64) st0.pCjBuf ⋆
    cell64 (stPtr + 184#64) st0.flags ⋆ cell64 (stPtr + 192#64) st0.cardK ⋆
    cell64 (stPtr + 200#64) st0.poolM ⋆ cell64 (stPtr + 216#64) st0.nComps ⋆
    cell64 (stPtr + 232#64) st0.stride ⋆ cell64 (stPtr + 240#64) st0.poolLen ⋆
    cell64 (stPtr + 248#64) st0.sp ⋆ cell64 (stPtr + 264#64) st0.curPos ⋆
    cell64 (stPtr + 288#64) st0.nCoeffHi ⋆ cell64 (stPtr + 296#64) st0.etaN ⋆
    scrStShield stPtr st0 ⋆ array64 st0.pPoolPHi sb0.poolPHiWs ⋆
    array64 st0.pColNormHi sb0.colNormHiWs ⋆ array (t := i8) st0.pColNormOk sb0.colNormOkBs ⋆
    array (t := i8) topPtr topInit ⋆ RsaRest ⋆ array64 st0.pStackMm sb0.stackMmWs ⋆
    array64 st0.pTileClG clg3 ⋆ array64 st0.pCjBuf sb0.cjWs ⋆ RsbSh ⋆ R)

public theorem scr_init_mp_pack {probPtr stPtr topPtr tlo thi : BitVec 64}
    {ps : BwenL0C1ProbStruct} {pb : L0C1ProbBufs}
    {st0 : BwenL0C1StateStruct} {sb0 : L0C1Bufs} {clg3 mmaxG mcntG : List (BitVec 64)} {topInit :
      List (BitVec 8)}
    {RprobSh RsaRest RsbSh R : Mem 64 → Prop} :
    (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
        ps.pRho, ps.pLo, ps.pHi] ⋆ array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆ RprobSh ⋆
      scrStCells stPtr st0 st0.cert.err_code tlo thi st0.curPos ⋆
      array64 st0.pPoolPHi sb0.poolPHiWs ⋆ array64 st0.pColNormHi sb0.colNormHiWs ⋆
      array (t := i8) st0.pColNormOk sb0.colNormOkBs ⋆
      array (t := i8) topPtr topInit ⋆ RsaRest ⋆
      array64 st0.pStackMm sb0.stackMmWs ⋆ array64 st0.pTileClG clg3 ⋆
      array64 st0.pTileMpMax mmaxG ⋆ array64 st0.pTileMpCnt mcntG ⋆
      array64 st0.pCjBuf sb0.cjWs ⋆ RsbSh ⋆ R) =
    (cell64 (stPtr + 152#64) st0.pTileMpMax ⋆ cell64 (stPtr + 160#64) st0.pTileMpCnt ⋆
      array64 st0.pTileMpMax mmaxG ⋆ array64 st0.pTileMpCnt mcntG ⋆
      scrInitMpSh probPtr stPtr topPtr tlo thi ps pb st0 sb0 clg3 topInit RprobSh RsaRest RsbSh
        R) := by
  unfold scrStCells scrInitMpSh Shield; ac_rfl

public theorem scr_pack_all {probPtr stPtr errC tlo thi curP : BitVec 64}
    {ps : BwenL0C1ProbStruct} {pb : L0C1ProbBufs}
    {st0 : BwenL0C1StateStruct} {sb0 : L0C1Bufs}
    {cnHi clg mmax mcnt cj : List (BitVec 64)} {cnOk sa' : List (BitVec 8)}
    {R : Mem 64 → Prop} :
    (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
        ps.pRho, ps.pLo, ps.pHi] ⋆ array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
      Shield (array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
        array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs) ⋆
      scrStCells stPtr st0 errC tlo thi curP ⋆
      array64 st0.pPoolPHi sb0.poolPHiWs ⋆ array64 st0.pColNormHi cnHi ⋆
      array (t := i8) st0.pColNormOk cnOk ⋆ array (t := i8) st0.pStackAssign sa' ⋆
      array64 st0.pStackMm sb0.stackMmWs ⋆ array64 st0.pTileClG clg ⋆
      array64 st0.pTileMpMax mmax ⋆ array64 st0.pTileMpCnt mcnt ⋆ array64 st0.pCjBuf cj ⋆
      Shield (array64 st0.pPoolBeta sb0.poolBetaWs ⋆ array64 st0.pWork2n sb0.w2nWs ⋆
        array (t := i8) st0.pTileAssign sb0.tileAssignBs ⋆ array64 st0.pTileTheta sb0.tileThetaWs ⋆
        array64 st0.pTileF64 sb0.tileF64Ws ⋆ array64 st0.pTileU64 sb0.tileU64Ws ⋆
        array64 st0.pTmpBeta sb0.tmpBetaWs) ⋆ R) =
    (L0C1ProbMem probPtr ps pb ⋆
      L0C1StateMem stPtr
        { st0 with cert :=
          { st0.cert with err_code := errC, tmp_lo := tlo, tmp_hi := thi }, curPos := curP }
        { sb0 with colNormHiWs := cnHi, colNormOkBs := cnOk, stackAssignBs := sa',
                   tileClGWs := clg, tileMpMaxWs := mmax, tileMpCntWs := mcnt, cjWs := cj } ⋆
                     R) := by
  unfold L0C1ProbMem BwenL0C1ProbMem BwenL0C1ProbStruct.toWords L0C1StateMem Shield
  rw [← l0c1StMem_join_scr stPtr st0 errC tlo thi curP]; ac_rfl

public theorem scr_dot_norm_pack {probPtr stPtr topPtr tlo thi : BitVec 64}
    {ps : BwenL0C1ProbStruct} {pb : L0C1ProbBufs}
    {st0 : BwenL0C1StateStruct} {sb0 : L0C1Bufs}
    {cnHiN clgS mmaxS mcntS cjS : List (BitVec 64)} {cnOkN topInit : List (BitVec 8)}
    {RprobSh RsaRest RsbSh R : Mem 64 → Prop} :
    (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
        ps.pRho, ps.pLo, ps.pHi] ⋆ array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆ RprobSh ⋆
      scrStCells stPtr st0 st0.cert.err_code tlo thi st0.curPos ⋆
      array64 st0.pPoolPHi sb0.poolPHiWs ⋆ array64 st0.pColNormHi cnHiN ⋆
      array (t := i8) st0.pColNormOk cnOkN ⋆
      array (t := i8) topPtr topInit ⋆ RsaRest ⋆
      array64 st0.pStackMm sb0.stackMmWs ⋆ array64 st0.pTileClG clgS ⋆
      array64 st0.pTileMpMax mmaxS ⋆ array64 st0.pTileMpCnt mcntS ⋆
      array64 st0.pCjBuf cjS ⋆ RsbSh ⋆ R) =
    (cell64 (stPtr + 40#64) tlo ⋆ cell64 (stPtr + 48#64) thi ⋆
      (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
          ps.pRho, ps.pLo, ps.pHi] ⋆ array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆ RprobSh ⋆
        scrStNoTmp stPtr st0 st0.cert.err_code st0.curPos ⋆
        array64 st0.pPoolPHi sb0.poolPHiWs ⋆ array64 st0.pColNormHi cnHiN ⋆
        array (t := i8) st0.pColNormOk cnOkN ⋆
        array (t := i8) topPtr topInit ⋆ RsaRest ⋆
        array64 st0.pStackMm sb0.stackMmWs ⋆ array64 st0.pTileClG clgS ⋆
        array64 st0.pTileMpMax mmaxS ⋆ array64 st0.pTileMpCnt mcntS ⋆
        array64 st0.pCjBuf cjS ⋆ RsbSh ⋆ R)) := by
  rw [scrStCells_split_tmp]; ac_rfl

c0_subexpr! scrColLoopSub from l0c1_screen_top_body at [to_loop 3]

c0_subexpr! scrColNormSub from scrColLoopSub at
  [body 0, to_jnz 1, jnzT, to_group 1, entry, to_jnz 1, jnzF, to_group 1, entry, to_jnz 1, jnzT,
   to_call "iv_norm2_sq_f64"]

c0_subexpr! scrGuard2Sub from l0c1_screen_top_body at
  [to_group 1, entry, to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF, to_group 1]

c0_subexpr! scrFinSub from scrColLoopSub at [body 0, to_jnz 1, jnzF]

c0_subexpr! scrFixLoopSub from scrFinSub at [to_loop 3]

c0_subexpr! scrColBodySub from scrColLoopSub at
  [body 0, to_jnz 1, jnzT, to_group 1, entry, to_jnz 1, jnzF, to_group 1, body 0]

c0_subexpr! scrColAstSub from scrColLoopSub at
  [body 0, to_jnz 1, jnzT, to_group 1, entry, to_jnz 1, jnzF, to_group 1, body 0,
   after_call "f64_mul_hi", after_call "f64_add_hi",
   after_call "iv_dot_norm_f64", to_jnz 1, jnzT,
   after_call "l0c1_coord_conj_hi", to_jnz 1, jnzT, to_group 1]

c0_subexpr! scrColAstMpSub from scrColAstSub at
  [entry, to_jnz 1, jnzF, entry, to_jnz 1, jnzT, to_jnz 1, jnzF, after_call "f64_sub_hi", to_jnz 1,
    jnzT]

c0_subexpr! scrFinMpSub from scrFinSub at [to_jnz 1, jnzF, to_group 1, body 0, to_group 1, body 0]

c0_subexpr! scrFinTailSub from scrFinMpSub at [body 0]

c0_subexpr! scrFinMpBodySub from scrFinMpSub at
  [entry, to_jnz 1, jnzT, to_group 1, body 0, to_jnz 1, jnzT, to_group 1, entry,
   to_jnz 1, jnzT, to_jnz 1, jnzF, to_jnz 1, jnzT]

c0_subexpr! scrAfterGuardsSub from l0c1_screen_top_body at
  [to_group 1, entry, to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF,
   to_group 1, entry, to_jnz 1, jnzT, to_jnz 1, jnzT, to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1,
     jnzF,
   to_call "iv_dot_f64"]

c0_subexpr! scrInitLoopsSub from scrAfterGuardsSub at
  [after_call "iv_dot_f64", to_jnz 1, jnzT,
   after_call "iv_norm2_sq_f64", to_jnz 1, jnzT,
   after_call "f64_mul_hi", after_call "f64_sub_lo",
   after_call "f64_sqrt_hi", after_call "f64_mul_hi",
   to_group 1, entry, to_jnz 1, jnzT, to_jnz 1, jnzT, to_group 1]


end LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.ScreenTopCommon
