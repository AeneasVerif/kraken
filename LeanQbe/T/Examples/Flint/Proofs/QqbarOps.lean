/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Src.Qqbar
public import LeanQbe.T.Examples.Flint.Spec.QqbarFull
public import LeanQbe.T.Examples.Flint.Proofs.QqbarAuxMath
public import LeanQbe.T.Examples.Flint.Proofs.QqbarHeap
public import LeanQbe.T.Examples.Flint.Proofs.QqbarScale
public import LeanQbe.T.Examples.Flint.Proofs.QqbarRoot
public import LeanQbe.T.Examples.Flint.Proofs.QqbarUnary
public import LeanQbe.T.Examples.Flint.Proofs.QqbarPowRat
public import LeanQbe.T.Examples.Flint.Proofs.FmpzPolyMath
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
# FrameCalc WP Proofs for FLINT `qqbar` Layer 6 Rational-Add & Dispatch/Derived/Abs Ops

`Γ`-parametric FrameCalc WP soundness (`set_option framecalc.check true`, `<= std3`, `0` `sorry`)
for functions `61` & `64`–`71` of `Flint/Src/Qqbar.lean`:
* `qqbar_add_rat`, `qqbar_binop`, `qqbar_add`, `qqbar_mul`, `qqbar_derived_binop`,
  `qqbar_sub`, `qqbar_div`, `qqbar_abs2`, `qqbar_abs`.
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
open LeanQbe.T.Examples.Flint.Spec.QqbarDeps
open scoped LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.C0Grind

public section

/-! ## 61. `qqbar_add_rat_wp` -/

private def AddRatHornerInv (ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr algPtr linPtr
    accPtr termPtr rPtr : BitVec 64) (c0 allocR allocX : Nat) (st0 : PoolState)
    (ar ar3 : ArenaState) (Palg : FmpzPoly) (q : Rat) (encX : AcbVal)
    (dPR dER dPX dEX dLin dAcc dTerm : BitVec 64 → Prop) (R : Mem 64 → Prop)
    (okL qpowL kL : BitVec 64) (mL : Mem 64) : Prop :=
  ∃ stL : PoolState, (okL = 0#64 ∨ okL = 1#64) ∧ stL.Wf ∧ st0.Extends stL ∧
    kL.toNat < Palg.length ∧
    (okL = 1#64 → ∃ (Acc : FmpzPoly) (cTerm ltW wT : BitVec 64),
      zPolyIsNormal Acc ∧ Acc.length = Palg.length - kL.toNat ∧
      (∀ j, dTerm j ↔ inRange termPtr 24 j ∨ inRange cTerm 8 j) ∧
      BigInt.Denotes stL qpowL (polyIntPow (q.den : Int) (Palg.length - 1 - kL.toNat)) ∧
      (∀ u : CComplex, evalZPolyComplex Acc (CComplex.cAdd u (CReal.ofRat q, 0)) =
        CComplex.ofRat ((q.den : Int) : Rat) ^ (Palg.length - 1 - kL.toNat) *
          evalZPolyComplex (Palg.drop kL.toNat) u) ∧
      (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stL ar3 s0 c0 ⋆ MemDom ar.retired ⋆
       WithDom (FmpzPolyAtCap stL linPtr [-q.num, (q.den : Int)] 2) dLin ⋆
       WithDom (FmpzPolyAtCap stL accPtr Acc Palg.length) dAcc ⋆
       cell64 termPtr cTerm ⋆ cell64 (termPtr + 8#64) ltW ⋆ cell64 (termPtr + 16#64) 1#64 ⋆
       cell64 cTerm wT ⋆ FmpzPolyUnaryCapPre stL resPtr algPtr Palg allocR allocX dPR dPX ⋆
       (if resPtr = algPtr then WithDom (AcbAt stL (resPtr + 24#64) encX) dER
        else WithDom (AcbSlot (resPtr + 24#64)) dER ⋆
             WithDom (AcbAt stL (algPtr + 24#64) encX) dEX) ⋆ BigRat.AtRat stL rPtr q ⋆ R) mL) ∧
    (okL = 0#64 →
      (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stL ar3 s0 c0 ⋆ MemDom ar.retired ⋆
       MemDom dLin ⋆ MemDom dAcc ⋆ MemDom dTerm ⋆
       FmpzPolyUnaryCapPre stL resPtr algPtr Palg allocR allocX dPR dPX ⋆
       (if resPtr = algPtr then WithDom (AcbAt stL (resPtr + 24#64) encX) dER
        else WithDom (AcbSlot (resPtr + 24#64)) dER ⋆
             WithDom (AcbAt stL (algPtr + 24#64) encX) dEX) ⋆ BigRat.AtRat stL rPtr q ⋆ R) mL)

private def AddRatPrimPost (ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr algPtr accPtr
    rPtr : BitVec 64) (c0 allocR allocX : Nat) (st0 : PoolState) (ar ar3 : ArenaState)
    (Palg : FmpzPoly) (zr : CComplex) (q : Rat) (encX : AcbVal)
    (dPR dER dPX dEX dLin dAcc dTerm : BitVec 64 → Prop) (R : Mem 64 → Prop)
    (okP : BitVec 64) (mP : Mem 64) : Prop :=
  ∃ stP : PoolState, (okP = 0#64 ∨ okP = 1#64) ∧ stP.Wf ∧ st0.Extends stP ∧
    (okP = 1#64 → ∃ AccP : FmpzPoly, AccP ≠ [] ∧ evalZPolyC AccP zr = (0, 0) ∧
      (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stP ar3 s0 c0 ⋆ MemDom ar.retired ⋆
       MemDom dLin ⋆ MemDom dTerm ⋆ WithDom (FmpzPolyAtCap stP accPtr AccP Palg.length) dAcc ⋆
       FmpzPolyUnaryCapPre stP resPtr algPtr Palg allocR allocX dPR dPX ⋆
       (if resPtr = algPtr then WithDom (AcbAt stP (resPtr + 24#64) encX) dER
        else WithDom (AcbSlot (resPtr + 24#64)) dER ⋆
             WithDom (AcbAt stP (algPtr + 24#64) encX) dEX) ⋆ BigRat.AtRat stP rPtr q ⋆ R) mP) ∧
    (okP = 0#64 →
      (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stP ar3 s0 c0 ⋆ MemDom ar.retired ⋆
       MemDom dLin ⋆ MemDom dAcc ⋆ MemDom dTerm ⋆
       FmpzPolyUnaryCapPre stP resPtr algPtr Palg allocR allocX dPR dPX ⋆
       (if resPtr = algPtr then WithDom (AcbAt stP (resPtr + 24#64) encX) dER
        else WithDom (AcbSlot (resPtr + 24#64)) dER ⋆
             WithDom (AcbAt stP (algPtr + 24#64) encX) dEX) ⋆ BigRat.AtRat stP rPtr q ⋆ R) mP)

private def AddRatLoopBase (ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr algPtr accPtr
    rPtr : BitVec 64) (c0 allocR allocX : Nat) (ar ar3 : ArenaState) (Palg AccP : FmpzPoly)
    (q : Rat) (encX : AcbVal) (dPR dER dPX dEX dLin dAcc dTerm : BitVec 64 → Prop)
    (R : Mem 64 → Prop) (stL : PoolState) : Mem 64 → Prop :=
  cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
  cell64 (polyPtr + 8#64) arenaPtr ⋆ FlintArenaAt arenaPtr ar3 ⋆ MemDom ar.retired ⋆
  ArbCtxPtrs arbPtr poolPtr stL (s0 + BitVec.ofNat 64 320) (c0 - 320) ⋆
  MemDom dLin ⋆ MemDom dTerm ⋆ WithDom (FmpzPolyAtCap stL accPtr AccP Palg.length) dAcc ⋆
  FmpzPolyUnaryCapPre stL resPtr algPtr Palg allocR allocX dPR dPX ⋆
  (if resPtr = algPtr then WithDom (AcbAt stL (resPtr + 24#64) encX) dER
   else WithDom (AcbSlot (resPtr + 24#64)) dER ⋆
        WithDom (AcbAt stL (algPtr + 24#64) encX) dEX) ⋆ BigRat.AtRat stL rPtr q ⋆ R

private def AddRatScrPost (ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr algPtr accPtr
    rPtr : BitVec 64) (c0 u1 allocR allocX : Nat) (stP : PoolState) (ar ar3 : ArenaState)
    (Palg AccP : FmpzPoly) (zr : CComplex) (q : Rat) (encX : AcbVal)
    (dPR dER dPX dEX dLin dAcc dTerm : BitVec 64 → Prop) (R : Mem 64 → Prop)
    (okS : BitVec 64) (mS : Mem 64) : Prop :=
  ∃ stS : PoolState, (okS = 0#64 ∨ okS = 1#64) ∧ stS.Wf ∧ stP.Extends stS ∧
    (okS = 1#64 → ∃ vRes : AcbVal, vRes.contains zr ∧
      (∀ w, vRes.contains w → evalZPolyC AccP w = (0, 0) → w = zr) ∧
      (cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
       cell64 (polyPtr + 8#64) arenaPtr ⋆ FlintArenaAt arenaPtr ar3 ⋆ MemDom ar.retired ⋆
       ArbCtxPtrs arbPtr poolPtr stS (s0 + BitVec.ofNat 64 u1) (c0 - u1) ⋆ region s0 u1 ⋆
       MemDom dLin ⋆ MemDom dTerm ⋆ WithDom (FmpzPolyAtCap stS accPtr AccP Palg.length) dAcc ⋆
       FmpzPolyUnaryCapPre stS resPtr algPtr Palg allocR allocX dPR dPX ⋆
       WithDom (AcbAt stS (resPtr + 24#64) vRes) dER ⋆
       (if resPtr = algPtr then emp else WithDom (AcbAt stS (algPtr + 24#64) encX) dEX) ⋆
       BigRat.AtRat stS rPtr q ⋆ R) mS) ∧
    (okS = 0#64 →
      (cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
       cell64 (polyPtr + 8#64) arenaPtr ⋆ FlintArenaAt arenaPtr ar3 ⋆ MemDom ar.retired ⋆
       ArbCtxPtrs arbPtr poolPtr stS (s0 + BitVec.ofNat 64 u1) (c0 - u1) ⋆ region s0 u1 ⋆
       MemDom dLin ⋆ MemDom dAcc ⋆ MemDom dTerm ⋆
       FmpzPolyUnaryCapFail stS resPtr algPtr Palg allocR allocX dPR dPX ⋆
       WithDom (AcbSlot (resPtr + 24#64)) dER ⋆
       (if resPtr = algPtr then emp else WithDom (AcbAt stS (algPtr + 24#64) encX) dEX) ⋆
       BigRat.AtRat stS rPtr q ⋆ R) mS)

private def AddRatLoopExitPost (ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr algPtr accPtr
    rPtr zwPtr : BitVec 64) (c0 allocR allocX : Nat) (stP : PoolState) (ar ar3 : ArenaState)
    (Palg AccP : FmpzPoly) (zr : CComplex) (q : Rat) (encX : AcbVal)
    (dPR dER dPX dEX dLin dAcc dTerm : BitVec 64 → Prop) (R : Mem 64 → Prop)
    (okE : BitVec 64) (mE : Mem 64) : Prop :=
  ∃ stE : PoolState, (okE = 0#64 ∨ okE = 1#64) ∧ stE.Wf ∧ stP.Extends stE ∧
    (okE = 1#64 → ∃ vRes : AcbVal, vRes.contains zr ∧
      (∀ w, vRes.contains w → evalZPolyC AccP w = (0, 0) → w = zr) ∧
      (cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
       cell64 (polyPtr + 8#64) arenaPtr ⋆ FlintArenaAt arenaPtr ar3 ⋆ MemDom ar.retired ⋆
       ArbCtxPtrs arbPtr poolPtr stE (s0 + BitVec.ofNat 64 320) (c0 - 320) ⋆
       AcbSlot zwPtr ⋆ AcbSlot (zwPtr + 80#64) ⋆ AcbSlot (zwPtr + 160#64) ⋆
       AcbSlot (zwPtr + 240#64) ⋆ MemDom dLin ⋆ MemDom dTerm ⋆
       WithDom (FmpzPolyAtCap stE accPtr AccP Palg.length) dAcc ⋆
       FmpzPolyUnaryCapPre stE resPtr algPtr Palg allocR allocX dPR dPX ⋆
       WithDom (AcbAt stE (resPtr + 24#64) vRes) dER ⋆
       (if resPtr = algPtr then emp else WithDom (AcbAt stE (algPtr + 24#64) encX) dEX) ⋆
       BigRat.AtRat stE rPtr q ⋆ R) mE) ∧
    (okE = 0#64 →
      (AcbSlot zwPtr ⋆ AcbSlot (zwPtr + 80#64) ⋆ AcbSlot (zwPtr + 160#64) ⋆
       AcbSlot (zwPtr + 240#64) ⋆
       AddRatLoopBase ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr algPtr accPtr rPtr
         c0 allocR allocX ar ar3 Palg AccP q encX dPR dER dPX dEX dLin dAcc dTerm R stE) mE)

private theorem q_add_rat_loop_ref_mono {stR stR2 : PoolState}
    {ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr algPtr accPtr rPtr : BitVec 64}
    {c0 allocR allocX : Nat} {ar ar3 : ArenaState} {Palg AccP : FmpzPoly} {q : Rat}
    {encX : AcbVal} {dPR dER dPX dEX dLin dAcc dTerm : BitVec 64 → Prop} {P R : Mem 64 → Prop}
    {m : Mem 64} (hExt : stR.Extends stR2)
    (hm : (P ⋆ cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
      cell64 (polyPtr + 8#64) arenaPtr ⋆ FlintArenaAt arenaPtr ar3 ⋆ MemDom ar.retired ⋆
      ArbCtxPtrs arbPtr poolPtr stR2 (s0 + BitVec.ofNat 64 320) (c0 - 320) ⋆
      MemDom dLin ⋆ MemDom dTerm ⋆ WithDom (FmpzPolyAtCap stR accPtr AccP Palg.length) dAcc ⋆
      FmpzPolyUnaryCapPre stR2 resPtr algPtr Palg allocR allocX dPR dPX ⋆
      (if resPtr = algPtr then WithDom (AcbAt stR (resPtr + 24#64) encX) dER
       else WithDom (AcbSlot (resPtr + 24#64)) dER ⋆
            WithDom (AcbAt stR (algPtr + 24#64) encX) dEX) ⋆ BigRat.AtRat stR rPtr q ⋆ R) m) :
    (P ⋆ AddRatLoopBase ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr algPtr accPtr rPtr
      c0 allocR allocX ar ar3 Palg AccP q encX dPR dER dPX dEX dLin dAcc dTerm R stR2) m := by
  have hM := q_unary_refine_post_mono (m := m) hExt (by framecalc using hm)
  have hR := sep_mono (P' := BigRat.AtRat stR2 rPtr q) (fun _ h => q_bigRat_atRat_mono hExt h)
    (by framecalc using hM : (BigRat.AtRat stR rPtr q ⋆ _) m)
  unfold AddRatLoopBase; framecalc using hR

private theorem q_add_rat_loop_q0_pack {stL stQ : PoolState}
    {ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr algPtr accPtr rPtr zwPtr : BitVec 64}
    {c0 allocR allocX : Nat} {ar ar3 : ArenaState} {Palg AccP : FmpzPoly} {q : Rat}
    {encX encL : AcbVal} {dPR dER dPX dEX dLin dAcc dTerm : BitVec 64 → Prop} {R : Mem 64 → Prop}
    {m : Mem 64} (hExt : stL.Extends stQ)
    (hm : (cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
      cell64 (polyPtr + 8#64) arenaPtr ⋆ FlintArenaAt arenaPtr ar3 ⋆ MemDom ar.retired ⋆
      ArbCtxPtrs arbPtr poolPtr stQ (s0 + BitVec.ofNat 64 320) (c0 - 320) ⋆
      AcbAt stL zwPtr encL ⋆ AcbSlot (zwPtr + 80#64) ⋆ AcbSlot (zwPtr + 160#64) ⋆
      AcbSlot (zwPtr + 240#64) ⋆ MemDom dLin ⋆ MemDom dTerm ⋆
      WithDom (FmpzPolyAtCap stL accPtr AccP Palg.length) dAcc ⋆
      FmpzPolyUnaryCapPre stL resPtr algPtr Palg allocR allocX dPR dPX ⋆
      (if resPtr = algPtr then WithDom (AcbAt stL (resPtr + 24#64) encX) dER
       else WithDom (AcbSlot (resPtr + 24#64)) dER ⋆
            WithDom (AcbAt stL (algPtr + 24#64) encX) dEX) ⋆ BigRat.AtRat stQ rPtr q ⋆ R) m) :
    (AcbAt stQ zwPtr encL ⋆ AcbSlot (zwPtr + 80#64) ⋆ AcbSlot (zwPtr + 160#64) ⋆
      AcbSlot (zwPtr + 240#64) ⋆
      AddRatLoopBase ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr algPtr accPtr rPtr
        c0 allocR allocX ar ar3 Palg AccP q encX dPR dER dPX dEX dLin dAcc dTerm R stQ) m := by
  have hM := q_unary_loop_post_mono (m := m) hExt (by framecalc using hm)
  have hZ := sep_mono (P' := AcbAt stQ zwPtr encL) (fun _ h => q_acbAt_mono hExt h)
    (by framecalc using hM : (AcbAt stL zwPtr encL ⋆ _) m)
  unfold AddRatLoopBase; framecalc using hZ

private theorem q_add_rat_loop_a0_pack {stL stQ stA : PoolState}
    {ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr algPtr accPtr rPtr zwPtr : BitVec 64}
    {c0 allocR allocX : Nat} {ar ar3 : ArenaState} {Palg AccP : FmpzPoly} {q : Rat}
    {encX encL vQ : AcbVal} {dPR dER dPX dEX dLin dAcc dTerm : BitVec 64 → Prop} {R : Mem 64 → Prop}
    {m : Mem 64} (hExtLQ : stL.Extends stQ) (hExtQA : stQ.Extends stA)
    (hm : (cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
      cell64 (polyPtr + 8#64) arenaPtr ⋆ FlintArenaAt arenaPtr ar3 ⋆ MemDom ar.retired ⋆
      ArbCtxPtrs arbPtr poolPtr stA (s0 + BitVec.ofNat 64 320) (c0 - 320) ⋆
      AcbAt stA zwPtr encL ⋆ AcbAt stA (zwPtr + 80#64) vQ ⋆ AcbSlot (zwPtr + 160#64) ⋆
      AcbSlot (zwPtr + 240#64) ⋆ MemDom dLin ⋆ MemDom dTerm ⋆
      WithDom (FmpzPolyAtCap stL accPtr AccP Palg.length) dAcc ⋆
      FmpzPolyUnaryCapPre stL resPtr algPtr Palg allocR allocX dPR dPX ⋆
      (if resPtr = algPtr then WithDom (AcbAt stL (resPtr + 24#64) encX) dER
       else WithDom (AcbSlot (resPtr + 24#64)) dER ⋆
            WithDom (AcbAt stL (algPtr + 24#64) encX) dEX) ⋆ BigRat.AtRat stQ rPtr q ⋆ R) m) :
    (AcbAt stA zwPtr encL ⋆ AcbSlot (zwPtr + 80#64) ⋆ AcbSlot (zwPtr + 160#64) ⋆
      AcbSlot (zwPtr + 240#64) ⋆
      AddRatLoopBase ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr algPtr accPtr rPtr
        c0 allocR allocX ar ar3 Palg AccP q encX dPR dER dPX dEX dLin dAcc dTerm R stA) m := by
  have hExtLA := PoolState.Extends.trans hExtLQ hExtQA
  have hZ1 := q_acbAt_to_slot_sep (by framecalc using hm : (AcbAt stA (zwPtr + 80#64) vQ ⋆ _) m)
  have hM := q_unary_loop_post_mono (m := m) hExtLA (by framecalc using hZ1)
  have hR := sep_mono (P' := BigRat.AtRat stA rPtr q) (fun _ h => q_bigRat_atRat_mono hExtQA h)
    (by framecalc using hM : (BigRat.AtRat stQ rPtr q ⋆ _) m)
  unfold AddRatLoopBase; framecalc using hR

private theorem q_add_rat_loop_d0_pack {stL stQ stA stD : PoolState}
    {ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr algPtr accPtr rPtr zwPtr : BitVec 64}
    {c0 allocR allocX : Nat} {ar ar3 : ArenaState} {Palg AccP : FmpzPoly} {q : Rat}
    {encX encL vQ vAdd : AcbVal} {dPR dER dPX dEX dLin dAcc dTerm : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hExtLQ : stL.Extends stQ) (hExtQA : stQ.Extends stA) (hExtAD : stA.Extends stD)
    (hm : (cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
      cell64 (polyPtr + 8#64) arenaPtr ⋆ FlintArenaAt arenaPtr ar3 ⋆ MemDom ar.retired ⋆
      ArbCtxPtrs arbPtr poolPtr stD (s0 + BitVec.ofNat 64 320) (c0 - 320) ⋆
      AcbAt stA zwPtr encL ⋆ AcbAt stA (zwPtr + 80#64) vQ ⋆ AcbAt stD (zwPtr + 160#64) vAdd ⋆
      AcbSlot (zwPtr + 240#64) ⋆ MemDom dLin ⋆ MemDom dTerm ⋆
      WithDom (FmpzPolyAtCap stD accPtr AccP Palg.length) dAcc ⋆
      FmpzPolyUnaryCapPre stL resPtr algPtr Palg allocR allocX dPR dPX ⋆
      (if resPtr = algPtr then WithDom (AcbAt stL (resPtr + 24#64) encX) dER
       else WithDom (AcbSlot (resPtr + 24#64)) dER ⋆
            WithDom (AcbAt stL (algPtr + 24#64) encX) dEX) ⋆ BigRat.AtRat stQ rPtr q ⋆ R) m) :
    (AcbAt stD zwPtr encL ⋆ AcbSlot (zwPtr + 80#64) ⋆ AcbSlot (zwPtr + 160#64) ⋆
      AcbSlot (zwPtr + 240#64) ⋆
      AddRatLoopBase ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr algPtr accPtr rPtr
        c0 allocR allocX ar ar3 Palg AccP q encX dPR dER dPX dEX dLin dAcc dTerm R stD) m := by
  have hExtLD := PoolState.Extends.trans (PoolState.Extends.trans hExtLQ hExtQA) hExtAD
  have hZ1 := q_acbAt_to_slot_sep (by framecalc using hm : (AcbAt stA (zwPtr + 80#64) vQ ⋆ _) m)
  have hZ2 := q_acbAt_to_slot_sep (by framecalc using hZ1 : (AcbAt stD (zwPtr + 160#64) vAdd ⋆ _) m)
  have hZx := sep_mono (P' := AcbAt stD zwPtr encL) (fun _ h => q_acbAt_mono hExtAD h)
    (by framecalc using hZ2 : (AcbAt stA zwPtr encL ⋆ _) m)
  have hP := q_fmpzPolyUnaryCapPre_mono (m := m) hExtLD (by framecalc using hZx)
  have hA := q_unary_acb_ite_mono hExtLD (by framecalc using hP :
    ((if resPtr = algPtr then WithDom (AcbAt stL (resPtr + 24#64) encX) dER
      else WithDom (AcbSlot (resPtr + 24#64)) dER ⋆
           WithDom (AcbAt stL (algPtr + 24#64) encX) dEX) ⋆ _) m)
  have hR := sep_mono (P' := BigRat.AtRat stD rPtr q)
    (fun _ h => q_bigRat_atRat_mono (PoolState.Extends.trans hExtQA hExtAD) h)
    (by framecalc using hA : (BigRat.AtRat stQ rPtr q ⋆ _) m)
  unfold AddRatLoopBase; framecalc using hR

private theorem q_add_rat_dz0_prep {stL stQ stA stD : PoolState}
    {resPtr algPtr rPtr zwPtr : BitVec 64} {allocR allocX : Nat} {Palg : FmpzPoly} {q : Rat}
    {encX vQ : AcbVal} {dPR dER dPX dEX : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hExtLQ : stL.Extends stQ) (hExtQA : stQ.Extends stA) (hExtAD : stA.Extends stD)
    (hm : (AcbAt stA (zwPtr + 80#64) vQ ⋆
      FmpzPolyUnaryCapPre stL resPtr algPtr Palg allocR allocX dPR dPX ⋆
      (if resPtr = algPtr then WithDom (AcbAt stL (resPtr + 24#64) encX) dER
       else WithDom (AcbSlot (resPtr + 24#64)) dER ⋆
            WithDom (AcbAt stL (algPtr + 24#64) encX) dEX) ⋆ BigRat.AtRat stQ rPtr q ⋆ R) m) :
    (AcbSlot (zwPtr + 80#64) ⋆ FmpzPolyUnaryCapPre stD resPtr algPtr Palg allocR allocX dPR dPX ⋆
      WithDom (AcbSlot (resPtr + 24#64)) dER ⋆
      (if resPtr = algPtr then emp else WithDom (AcbAt stD (algPtr + 24#64) encX) dEX) ⋆
      BigRat.AtRat stD rPtr q ⋆ R) m := by
  have hExtLD := PoolState.Extends.trans (PoolState.Extends.trans hExtLQ hExtQA) hExtAD
  have hZ1 := q_acbAt_to_slot_sep (by framecalc using hm : (AcbAt stA (zwPtr + 80#64) vQ ⋆ _) m)
  have hR := sep_mono (P' := BigRat.AtRat stD rPtr q)
    (fun _ h => q_bigRat_atRat_mono (PoolState.Extends.trans hExtQA hExtAD) h)
    (by framecalc using hZ1 : (BigRat.AtRat stQ rPtr q ⋆ _) m)
  have hPD := q_fmpzPolyUnaryCapPre_mono (m := m) hExtLD (by framecalc using hR)
  have hAcbD := q_unary_acb_ite_mono hExtLD (by framecalc using hPD :
    ((if resPtr = algPtr then WithDom (AcbAt stL (resPtr + 24#64) encX) dER
      else WithDom (AcbSlot (resPtr + 24#64)) dER ⋆
           WithDom (AcbAt stL (algPtr + 24#64) encX) dEX) ⋆ _) m)
  have hSlotE := q_unary_acb_to_slot (by framecalc using hAcbD :
    ((if resPtr = algPtr then WithDom (AcbAt stD (resPtr + 24#64) encX) dER
      else WithDom (AcbSlot (resPtr + 24#64)) dER ⋆
           WithDom (AcbAt stD (algPtr + 24#64) encX) dEX) ⋆ _) m)
  framecalc using hSlotE

private theorem q_add_rat_dz0_cert {zalg : CComplex} {q : Rat} {AccP : FmpzPoly}
    {encL vQ vAdd vD : AcbVal}
    (hConL : encL.contains zalg) (hConQ : vQ.contains (CReal.ofRat q, 0))
    (hvAdd : ∀ u v, encL.contains u → vQ.contains v → True → vAdd.contains (CComplex.cAdd u v))
    (hvD : ∀ u, vAdd.contains u → vD.contains (evalZPolyC (zPolyDeriv AccP) u))
    (hD0 : ¬ vD.contains (0, 0))
    (hAccRoot : evalZPolyC AccP (CComplex.cAdd zalg (CReal.ofRat q, 0)) = (0, 0)) :
    vAdd.contains (CComplex.cAdd zalg (CReal.ofRat q, 0)) ∧
    (∀ w, vAdd.contains w → evalZPolyC AccP w = (0, 0) →
      w = CComplex.cAdd zalg (CReal.ofRat q, 0)) := by
  have hConR : vAdd.contains (CComplex.cAdd zalg (CReal.ofRat q, 0)) :=
    hvAdd zalg (CReal.ofRat q, 0) hConL hConQ trivial
  refine ⟨hConR, fun w hw hwr => ?_⟩
  rw [evalZPolyC_eq_evalZPolyComplex] at hwr
  exact qqbar_unique_root_of_any_deriv_encl
    (fun u hu => by rw [← evalZPolyC_eq_evalZPolyComplex]; exact hvD u hu)
    hD0 w _ hw hConR hwr (by rw [← evalZPolyC_eq_evalZPolyComplex]; exact hAccRoot)

private theorem q_add_rat_loop_exit_to_scr
    {ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr algPtr accPtr rPtr zwPtr okE : BitVec 64}
    {c0 allocR allocX : Nat} {stP : PoolState} {ar ar3 : ArenaState}
    {Palg AccP : FmpzPoly} {zr : CComplex} {q : Rat} {encX : AcbVal}
    {dPR dER dPX dEX dLin dAcc dTerm : BitVec 64 → Prop} {R : Mem 64 → Prop} {mE : Mem 64}
    (hzwEq : zwPtr = s0)
    (hE : AddRatLoopExitPost ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr algPtr accPtr rPtr
      zwPtr c0 allocR allocX stP ar ar3 Palg AccP zr q encX dPR dER dPX dEX dLin dAcc dTerm R
      okE mE) :
    AddRatScrPost ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr algPtr accPtr rPtr
      c0 320 allocR allocX stP ar ar3 Palg AccP zr q encX dPR dER dPX dEX dLin dAcc dTerm R
      okE mE := by
  obtain ⟨stE, hokE01, hwfE, hExtPE, hE1, hE0⟩ := hE
  rcases hokE01 with rfl | rfl
  · have hmE0' := hE0 rfl; unfold AddRatLoopBase at hmE0'
    have hmE0 := q_rejoin_acb4 (p := zwPtr) (m := mE) (by framecalc using hmE0')
    rw [hzwEq] at hmE0
    have hD := sep_mono (P' := MemDom dAcc) (fun _ h => h.2)
      (by framecalc using hmE0 : (WithDom (FmpzPolyAtCap stE accPtr AccP Palg.length) dAcc ⋆ _) mE)
    have hSE := q_rat_pre_to_fail_parts (m := mE) (by framecalc using hD)
    exact ⟨stE, Or.inl rfl, hwfE, hExtPE, fun h => absurd h (by decide),
      fun _ => by framecalc using hSE⟩
  · obtain ⟨vRes, hConR, hUniqR, hmE1⟩ := hE1 rfl
    have hmE1' := q_rejoin_acb4 (p := zwPtr) (m := mE) (by framecalc using hmE1)
    rw [hzwEq] at hmE1'
    exact ⟨stE, Or.inr rfl, hwfE, hExtPE,
      fun _ => ⟨vRes, hConR, hUniqR, by framecalc using hmE1'⟩, fun h => absurd h (by decide)⟩

private theorem q_add_rat_scr_to_frame
    {ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr algPtr accPtr rPtr okS : BitVec 64}
    {c0 u1 allocR allocX : Nat} {st stP : PoolState} {ar ar3 : ArenaState}
    {Palg AccP : FmpzPoly} {zr : CComplex} {q : Rat} {encX : AcbVal}
    {dPR dER dPX dEX dLin dAcc dTerm : BitVec 64 → Prop} {R : Mem 64 → Prop} {mS : Mem 64}
    (hu1 : u1 ≤ c0) (hc0 : c0 < 2 ^ 58) (hs0 : 0 < s0.toNat) (hfit : s0.toNat + c0 < 2 ^ 64)
    (hExt0P : st.Extends stP) (hwfAr3 : ar3.Wf) (hExt03 : ar.clearRetired.Extends ar3)
    (hcovAll : ∀ j, (dAcc j ∨ (dLin j ∨ dTerm j) ∨ ar3.retired j) ↔
      inRange (ar.bufPtr + BitVec.ofNat 64 ar.top) (ar3.top - ar.top) j)
    (hAccNe : AccP ≠ []) (hAccRoot : evalZPolyC AccP zr = (0, 0))
    (hS : AddRatScrPost ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr algPtr accPtr rPtr
      c0 u1 allocR allocX stP ar ar3 Palg AccP zr q encX dPR dER dPX dEX dLin dAcc dTerm R okS mS) :
    storeOk mS i64 (arbPtr + 8#64) ∧
    storeOk (storeMem mS i64 (arbPtr + 8#64) s0) i64 (arbPtr + 16#64) ∧
    RatFrameOkPost ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr algPtr accPtr
      c0 allocR allocX st ar Palg zr encX dPR dER dPX dEX
      (fun s => BigRat.AtRat s rPtr q ⋆ R) okS
      (storeMem (storeMem mS i64 (arbPtr + 8#64) s0) i64
        (arbPtr + 16#64) (BitVec.ofNat 64 c0)) := by
  obtain ⟨stS, hokS01, hwfS, hExtPS, hS1, hS0⟩ := hS
  rcases hokS01 with rfl | rfl
  · have hmS0 := hS0 rfl
    obtain ⟨hok1, hok2, hmR⟩ := q_qqbarCtxPtrs_restore_scr (m := mS) hu1 hc0 hs0 hfit
      (by framecalc using hmS0)
    refine ⟨hok1, hok2, ?_⟩
    generalize hmR0 : storeMem (storeMem mS i64 (arbPtr + 8#64) s0) i64
      (arbPtr + 16#64) (BitVec.ofNat 64 c0) = mR0 at hmR ⊢
    have hDlt := q_memDom_or_sep (m := mR0) (by framecalc using hmR :
      (MemDom dLin ⋆ MemDom dTerm ⋆ _) mR0)
    have hDall := q_memDom_or_sep (m := mR0) (by framecalc using hDlt :
      (MemDom dAcc ⋆ MemDom (fun j => dLin j ∨ dTerm j) ⋆ _) mR0)
    unfold RatFrameOkPost
    exact ⟨stS, ar3, Or.inl rfl, hwfS, PoolState.Extends.trans hExt0P hExtPS, hwfAr3, hExt03,
      fun h => absurd h (by decide),
      fun _ => ⟨fun j => dAcc j ∨ (dLin j ∨ dTerm j),
        fun j => by rw [or_assoc]; exact hcovAll j, by dsimp only; framecalc using hDall⟩⟩
  · obtain ⟨vRes, hConR, hUniqR, hmS1⟩ := hS1 rfl
    obtain ⟨hok1, hok2, hmR⟩ := q_qqbarCtxPtrs_restore_scr (m := mS) hu1 hc0 hs0 hfit
      (by framecalc using hmS1)
    refine ⟨hok1, hok2, ?_⟩
    generalize hmR0 : storeMem (storeMem mS i64 (arbPtr + 8#64) s0) i64
      (arbPtr + 16#64) (BitVec.ofNat 64 c0) = mR0 at hmR ⊢
    have hAtT := withDom_mono_pred (P' := FmpzPolyAt stS accPtr AccP)
      (fun _ h => fmpzPolyAtCap_to_at h)
      (by framecalc using hmR : (WithDom (FmpzPolyAtCap stS accPtr AccP Palg.length) dAcc ⋆ _) mR0)
    have hDlt := q_memDom_or_sep (m := mR0) (by framecalc using hAtT :
      (MemDom dLin ⋆ MemDom dTerm ⋆ _) mR0)
    unfold RatFrameOkPost
    exact ⟨stS, ar3, Or.inr rfl, hwfS, PoolState.Extends.trans hExt0P hExtPS, hwfAr3, hExt03,
      fun _ => ⟨AccP, vRes, dAcc, fun j => dLin j ∨ dTerm j, hAccNe, hAccRoot, hConR, hUniqR,
        hcovAll, by dsimp only; framecalc using hDlt⟩,
      fun h => absurd h (by decide)⟩

private theorem q_add_rat_bi_mono {stA stB : PoolState}
    {ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr algPtr linPtr accPtr rPtr : BitVec 64}
    {c0 allocR allocX : Nat} {ar3 : ArenaState} {Palg Acc : FmpzPoly} {q : Rat} {encX : AcbVal}
    {dPR dER dPX dEX dLin dAcc : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hc0 : c0 < 2 ^ 58) (hs0 : 0 < s0.toNat) (hfit : s0.toNat + c0 < 2 ^ 64)
    (hExt : stA.Extends stB)
    (hm : (BiPool.At poolPtr stB ⋆ cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆
      cell64 polyPtr poolPtr ⋆ cell64 (polyPtr + 8#64) arenaPtr ⋆ cell64 arbPtr poolPtr ⋆
      cell64 (arbPtr + 8#64) s0 ⋆ cell64 (arbPtr + 16#64) (BitVec.ofNat 64 c0) ⋆
      FlintArenaAt arenaPtr ar3 ⋆ region s0 c0 ⋆
      WithDom (FmpzPolyAtCap stA linPtr [-q.num, (q.den : Int)] 2) dLin ⋆
      WithDom (FmpzPolyAtCap stA accPtr Acc Palg.length) dAcc ⋆
      FmpzPolyUnaryCapPre stA resPtr algPtr Palg allocR allocX dPR dPX ⋆
      (if resPtr = algPtr then WithDom (AcbAt stA (resPtr + 24#64) encX) dER
       else WithDom (AcbSlot (resPtr + 24#64)) dER ⋆
            WithDom (AcbAt stA (algPtr + 24#64) encX) dEX) ⋆ BigRat.AtRat stA rPtr q ⋆ R) m) :
    (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stB ar3 s0 c0 ⋆
      WithDom (FmpzPolyAtCap stB linPtr [-q.num, (q.den : Int)] 2) dLin ⋆
      WithDom (FmpzPolyAtCap stB accPtr Acc Palg.length) dAcc ⋆
      FmpzPolyUnaryCapPre stB resPtr algPtr Palg allocR allocX dPR dPX ⋆
      (if resPtr = algPtr then WithDom (AcbAt stB (resPtr + 24#64) encX) dER
       else WithDom (AcbSlot (resPtr + 24#64)) dER ⋆
            WithDom (AcbAt stB (algPtr + 24#64) encX) dEX) ⋆ BigRat.AtRat stB rPtr q ⋆ R) m := by
  have hctx := qqbarCtxPtrs_pack hc0 hs0 hfit (by framecalc using hm :
    (cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
     cell64 (polyPtr + 8#64) arenaPtr ⋆ cell64 arbPtr poolPtr ⋆ cell64 (arbPtr + 8#64) s0 ⋆
     cell64 (arbPtr + 16#64) (BitVec.ofNat 64 c0) ⋆ BiPool.At poolPtr stB ⋆
     FlintArenaAt arenaPtr ar3 ⋆ region s0 c0 ⋆ _) m)
  have hL := sep_mono (P' := WithDom (FmpzPolyAtCap stB linPtr [-q.num, (q.den : Int)] 2) dLin)
    (fun _ h => q_fmpzPolyAtCap_withDom_mono hExt h) (by framecalc using hctx :
      (WithDom (FmpzPolyAtCap stA linPtr [-q.num, (q.den : Int)] 2) dLin ⋆ _) m)
  have hAcc := sep_mono (P' := WithDom (FmpzPolyAtCap stB accPtr Acc Palg.length) dAcc)
    (fun _ h => q_fmpzPolyAtCap_withDom_mono hExt h) (by framecalc using hL :
      (WithDom (FmpzPolyAtCap stA accPtr Acc Palg.length) dAcc ⋆ _) m)
  have hP := q_fmpzPolyUnaryCapPre_mono (m := m) hExt (by framecalc using hAcc)
  have hA := q_unary_acb_ite_mono hExt (by framecalc using hP :
    ((if resPtr = algPtr then WithDom (AcbAt stA (resPtr + 24#64) encX) dER
      else WithDom (AcbSlot (resPtr + 24#64)) dER ⋆
           WithDom (AcbAt stA (algPtr + 24#64) encX) dEX) ⋆ _) m)
  have hR := sep_mono (P' := BigRat.AtRat stB rPtr q) (fun _ h => q_bigRat_atRat_mono hExt h)
    (by framecalc using hA : (BigRat.AtRat stA rPtr q ⋆ _) m)
  framecalc using hR

private theorem q_add_rat_poly_mono {stA stB : PoolState}
    {resPtr algPtr rPtr : BitVec 64} {allocR allocX : Nat} {Palg : FmpzPoly} {q : Rat}
    {encX : AcbVal} {dPR dER dPX dEX : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hExt : stA.Extends stB)
    (hm : (FmpzPolyUnaryCapPre stA resPtr algPtr Palg allocR allocX dPR dPX ⋆
      (if resPtr = algPtr then WithDom (AcbAt stA (resPtr + 24#64) encX) dER
       else WithDom (AcbSlot (resPtr + 24#64)) dER ⋆
            WithDom (AcbAt stA (algPtr + 24#64) encX) dEX) ⋆ BigRat.AtRat stA rPtr q ⋆ R) m) :
    (FmpzPolyUnaryCapPre stB resPtr algPtr Palg allocR allocX dPR dPX ⋆
      (if resPtr = algPtr then WithDom (AcbAt stB (resPtr + 24#64) encX) dER
       else WithDom (AcbSlot (resPtr + 24#64)) dER ⋆
            WithDom (AcbAt stB (algPtr + 24#64) encX) dEX) ⋆ BigRat.AtRat stB rPtr q ⋆ R) m := by
  have hP := q_fmpzPolyUnaryCapPre_mono (m := m) hExt (by framecalc using hm)
  have hA := q_unary_acb_ite_mono hExt (by framecalc using hP :
    ((if resPtr = algPtr then WithDom (AcbAt stA (resPtr + 24#64) encX) dER
      else WithDom (AcbSlot (resPtr + 24#64)) dER ⋆
           WithDom (AcbAt stA (algPtr + 24#64) encX) dEX) ⋆ _) m)
  have hR := sep_mono (P' := BigRat.AtRat stB rPtr q) (fun _ h => q_bigRat_atRat_mono hExt h)
    (by framecalc using hA : (BigRat.AtRat stA rPtr q ⋆ _) m)
  framecalc using hR

private theorem q_add_rat_term_unpack {st : PoolState} {termPtr : BitVec 64} {cVal : Int}
    {dTerm : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (WithDom (FmpzPolyAtCap st termPtr [cVal] 1) dTerm ⋆ R) m) :
    ∃ cT wT : BitVec 64,
      (∀ j, dTerm j ↔ inRange termPtr 24 j ∨ inRange cT 8 j) ∧
      (cell64 termPtr cT ⋆ cell64 (termPtr + 8#64) 1#64 ⋆ cell64 (termPtr + 16#64) 1#64 ⋆
       cell64 cT wT ⋆ R) m := by
  obtain ⟨cT, hsT, tT, _, hhs, hal, _, _, hdT, huT⟩ := q_fmpzPolyAtCap_withDom_unpack hm
  have htNil : tT = [] := List.eq_nil_of_length_eq_zero (by
    simp only [List.length_singleton] at hal; omega)
  obtain ⟨wT, rfl⟩ : ∃ w, hsT = [w] := by
    cases hsT with | nil => simp at hhs | cons a t =>
    cases t with | nil => exact ⟨a, rfl⟩ | cons _ _ => simp at hhs
  subst htNil; simp only [List.append_nil, List.length_singleton] at huT
  unfold array64 at huT
  exact ⟨cT, wT, fun j => by simpa using hdT j, by framecalc using huT⟩

private theorem q_add_rat_prim_root {Palg Acc : FmpzPoly} {zalg : CComplex} {q : Rat}
    (hAccNorm : zPolyIsNormal Acc) (hAccLen : Acc.length = Palg.length) (hPxGe2 : 2 ≤ Palg.length)
    (hPxEv : evalZPolyC Palg zalg = (0, 0))
    (hEv : ∀ u : CComplex, evalZPolyComplex Acc (CComplex.cAdd u (CReal.ofRat q, 0)) =
      CComplex.ofRat ((q.den : Int) : Rat) ^ (Palg.length - 1) * evalZPolyComplex Palg u) :
    zPolyPrimitivePart Acc ≠ [] ∧
      evalZPolyC (zPolyPrimitivePart Acc) (CComplex.cAdd zalg (CReal.ofRat q, 0)) = (0, 0) := by
  have hAccNe : Acc ≠ [] := fun h => by rw [h] at hAccLen; simp at hAccLen; omega
  refine ⟨zPolyPrimitivePart_ne_nil hAccNorm hAccNe, ?_⟩
  rw [evalZPolyC_eq_evalZPolyComplex, zPolyPrimitivePart_root_iff, hEv zalg]
  rw [evalZPolyC_eq_evalZPolyComplex] at hPxEv; rw [hPxEv]
  change CComplex.cMul _ (0, 0) = (0, 0); unfold CComplex.cMul; dsimp only
  exact Prod.ext (by grind) (by grind)

private theorem q_add_rat_horner_init_eval {Palg : FmpzPoly} {q : Rat}
    (hPxGe2 : 2 ≤ Palg.length) (u : CComplex) :
    evalZPolyComplex [Palg.getD (Palg.length - 1) 0] (CComplex.cAdd u (CReal.ofRat q, 0)) =
      CComplex.ofRat ((q.den : Int) : Rat) ^ (Palg.length - 1 - (Palg.length - 1)) *
        evalZPolyComplex (Palg.drop (Palg.length - 1)) u := by
  rw [show Palg.length - 1 - (Palg.length - 1) = 0 by omega]
  have hdrop : Palg.drop (Palg.length - 1) = [Palg.getD (Palg.length - 1) 0] := by
    rw [List.drop_eq_getElem_cons (by omega), List.drop_of_length_le (by omega),
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
  rw [hdrop]; change _ + _ * (0 : CComplex) = 1 * (_ + _ * 0); grind

private theorem q_add_rat_init_pack {st1 : PoolState} {ar ar3 : ArenaState}
    {ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr algPtr linPtr accPtr termPtr rPtr
      np : BitVec 64} {c0 allocR allocX : Nat} {Palg : FmpzPoly} {q : Rat} {encX : AcbVal}
    {wsL0 wsA0 wsT0 : List (BitVec 64)} {dPR dER dPX dEX dLin dAcc dTerm : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {m4 : Mem 64}
    (hPxNorm : zPolyIsNormal Palg) (hPxNe : Palg ≠ []) (hPxGe2 : 2 ≤ Palg.length)
    (hPxLenNat : (BitVec.ofNat 64 Palg.length).toNat = Palg.length)
    (hDegBv : (BitVec.ofNat 64 Palg.length - 1#64).toNat = Palg.length - 1)
    (hnpD : BigInt.Denotes st1 np (-q.num))
    (hwsL2 : wsL0.length = 2) (hwsA0Len : wsA0.length = Palg.length) (hwsT1 : wsT0.length = 1)
    (hm4 : (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st1 ar3 s0 c0 ⋆ MemDom ar.retired ⋆
      WithDom (FmpzPolyBufAt linPtr 0 wsL0) dLin ⋆ WithDom (FmpzPolyBufAt accPtr 0 wsA0) dAcc ⋆
      WithDom (FmpzPolyBufAt termPtr 0 wsT0) dTerm ⋆
      FmpzPolyUnaryCapPre st1 resPtr algPtr Palg allocR allocX dPR dPX ⋆
      (if resPtr = algPtr then WithDom (AcbAt st1 (resPtr + 24#64) encX) dER
       else WithDom (AcbSlot (resPtr + 24#64)) dER ⋆
            WithDom (AcbAt st1 (algPtr + 24#64) encX) dEX) ⋆ BigRat.AtRat st1 rPtr q ⋆ R) m4) :
    ∃ (cLin cAcc cTerm0 hd4 cX3 wTop wT0 : BitVec 64),
      let m1 := storeMem m4 i64 (cLin + 0#64) np
      let m2 := storeMem m1 i64 (cLin + 8#64) hd4
      let m3 := storeMem m2 i64 (linPtr + 8#64) 2#64
      let m5 := storeMem m3 i64 (cAcc + 0#64) wTop
      let m6 := storeMem m5 i64 (accPtr + 8#64) 1#64
      (∀ j, dTerm j ↔ inRange termPtr 24 j ∨ inRange cTerm0 8 j) ∧
      loadVal m4 i64 linPtr = some cLin ∧ storeOk m4 i64 (cLin + 0#64) ∧
      loadVal m1 i64 linPtr = some cLin ∧ loadVal m1 i64 (rPtr + 8#64) = some hd4 ∧
      storeOk m1 i64 (cLin + 8#64) ∧ storeOk m2 i64 (linPtr + 8#64) ∧
      loadVal m3 i64 accPtr = some cAcc ∧ loadVal m3 i64 algPtr = some cX3 ∧
      loadVal m3 i64 (cX3 + (BitVec.ofNat 64 Palg.length - 1#64) * 8#64) = some wTop ∧
      storeOk m3 i64 (cAcc + 0#64) ∧ storeOk m5 i64 (accPtr + 8#64) ∧
      (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st1 ar3 s0 c0 ⋆ MemDom ar.retired ⋆
       WithDom (FmpzPolyAtCap st1 linPtr [-q.num, (q.den : Int)] 2) dLin ⋆
       WithDom (FmpzPolyAtCap st1 accPtr [Palg.getD (Palg.length - 1) 0] Palg.length) dAcc ⋆
       cell64 termPtr cTerm0 ⋆ cell64 (termPtr + 8#64) 0#64 ⋆ cell64 (termPtr + 16#64) 1#64 ⋆
       cell64 cTerm0 wT0 ⋆ FmpzPolyUnaryCapPre st1 resPtr algPtr Palg allocR allocX dPR dPX ⋆
       (if resPtr = algPtr then WithDom (AcbAt st1 (resPtr + 24#64) encX) dER
        else WithDom (AcbSlot (resPtr + 24#64)) dER ⋆
             WithDom (AcbAt st1 (algPtr + 24#64) encX) dEX) ⋆ BigRat.AtRat st1 rPtr q ⋆ R) m6 := by
  obtain ⟨cLin, _, _, hdLin0, hflatL⟩ := q_fmpzPolyBufAt_withDom_unpack
    (by framecalc using hm4 : (WithDom (FmpzPolyBufAt linPtr 0 wsL0) dLin ⋆ _) m4)
  obtain ⟨cAcc, _, hltAcc, hdAcc0, hflatA⟩ := q_fmpzPolyBufAt_withDom_unpack
    (by framecalc using hflatL : (WithDom (FmpzPolyBufAt accPtr 0 wsA0) dAcc ⋆ _) m4)
  obtain ⟨cTerm0, _, _, hdTerm0, hflatT⟩ := q_fmpzPolyBufAt_withDom_unpack
    (by framecalc using hflatA : (WithDom (FmpzPolyBufAt termPtr 0 wsT0) dTerm ⋆ _) m4)
  obtain ⟨wT0, rfl⟩ : ∃ w, wsT0 = [w] := by cases wsT0 with | nil => simp at hwsT1 | cons a t =>
    cases t with | nil => exact ⟨a, rfl⟩ | cons _ _ => simp at hwsT1
  have hflatT' := sep_mono (P' := cell64 cTerm0 wT0)
    (fun _ h => by unfold array64 at h; framecalc using h)
    (by framecalc using hflatT : (array64 cTerm0 [wT0] ⋆ _) m4)
  obtain ⟨hn4, hd4, hdn4, hdd4, hmR4⟩ := q_bigRat_atRat_unpack (by framecalc using hflatT' :
    (BigRat.AtRat st1 rPtr q ⋆ _) m4)
  obtain ⟨hokL0, hmS1⟩ := store_array64 (i := 0) np (by omega)
    (by framecalc using hmR4 : (array64 cLin wsL0 ⋆ _) m4)
  rw [show BitVec.ofNat 64 (8 * 0) = 0#64 from rfl] at hokL0 hmS1
  have hldR1 : loadVal (storeMem m4 i64 (cLin + 0#64) np) i64 (rPtr + 8#64) = some hd4 :=
    loadVal_cell64 (by framecalc using hmS1)
  have hmS1R := q_bigRat_atRat_pack hdn4 hdd4 (by framecalc using hmS1 :
    (cell64 rPtr hn4 ⋆ cell64 (rPtr + 8#64) hd4 ⋆ _) (storeMem m4 i64 (cLin + 0#64) np))
  have hldL1 : loadVal (storeMem m4 i64 (cLin + 0#64) np) i64 linPtr = some cLin :=
    loadVal_cell64 (by framecalc using hmS1R)
  generalize hm1Eq : storeMem m4 i64 (cLin + 0#64) np = m1 at hldR1 hldL1 hmS1R
  obtain ⟨hokL1, hmS2⟩ := store_array64 (i := 1) hd4 (by simp; omega)
    (by framecalc using hmS1R : (array64 cLin (wsL0.set 0 np) ⋆ _) m1)
  rw [show BitVec.ofNat 64 (8 * 1) = 8#64 from rfl] at hokL1 hmS2
  generalize hm2Eq : storeMem m1 i64 (cLin + 8#64) hd4 = m2 at hmS2
  obtain ⟨hokLL, hmS3⟩ := store_cell64 2#64
    (by framecalc using hmS2 : (cell64 (linPtr + 8#64) 0#64 ⋆ _) m2)
  generalize hm3Eq : storeMem m2 i64 (linPtr + 8#64) 2#64 = m3 at hmS3
  obtain ⟨cX3, wTop, hldCX3, hldTopW, hdenTop⟩ := q_poly_coeff_load
    (idx := BitVec.ofNat 64 Palg.length - 1#64)
    (q_fmpzPolyUnaryCapPre_x_reads (m := m3) (by framecalc using hmS3)) (by rw [hDegBv]; omega)
  rw [hDegBv] at hdenTop
  have hldA3 : loadVal m3 i64 accPtr = some cAcc := loadVal_cell64 (by framecalc using hmS3)
  obtain ⟨hokA0, hmS4⟩ := store_array64 (i := 0) wTop (by omega)
    (by framecalc using hmS3 : (array64 cAcc wsA0 ⋆ _) m3)
  rw [show BitVec.ofNat 64 (8 * 0) = 0#64 from rfl] at hokA0 hmS4
  generalize hm5Eq : storeMem m3 i64 (cAcc + 0#64) wTop = m5 at hmS4
  obtain ⟨hokAL, hmS5⟩ := store_cell64 1#64
    (by framecalc using hmS4 : (cell64 (accPtr + 8#64) 0#64 ⋆ _) m5)
  generalize hm6Eq : storeMem m5 i64 (accPtr + 8#64) 1#64 = m6 at hmS5
  have hwsLSet : (wsL0.set 0 np).set 1 hd4 = [np, hd4] := by
    cases wsL0 with | nil => simp at hwsL2 | cons a t =>
    cases t with | nil => simp at hwsL2 | cons b t2 =>
    cases t2 with | nil => rfl | cons _ _ => simp at hwsL2
  have hLinNorm : zPolyIsNormal [-q.num, (q.den : Int)] :=
    zPolyIsNormal_of_last_ne_zero (Or.inr (by have := q.den_nz; simp; omega))
  rw [hwsLSet] at hmS5
  have hLinAt := q_fmpzPolyAtCap_withDom_pack (p := linPtr) (P := [-q.num, (q.den : Int)])
    (alloc := 2) (d := dLin) (m := m6) (hs := [np, hd4]) (tail := []) hLinNorm
    rfl rfl (by decide) ⟨hnpD, hdd4, trivial⟩
    (fun j => by rw [hdLin0 j, hwsL2])
    (by rw [hwsL2] at hmS5; rw [List.append_nil]
        rw [show BitVec.ofNat 64 ([-q.num, (q.den : Int)] : FmpzPoly).length = 2#64 from rfl]
        exact (by framecalc using hmS5 : (cell64 linPtr cLin ⋆ cell64 (linPtr + 8#64) 2#64 ⋆
          cell64 (linPtr + 16#64) 2#64 ⋆ array64 cLin [np, hd4] ⋆ _) m6))
  obtain ⟨tA, htA⟩ : ∃ t, wsA0.set 0 wTop = wTop :: t ∧ t.length = Palg.length - 1 := by
    cases wsA0 with | nil => simp at hwsA0Len; omega | cons _ t =>
    exact ⟨t, rfl, by simp at hwsA0Len; omega⟩
  have hA0Norm : zPolyIsNormal [Palg.getD (Palg.length - 1) 0] :=
    zPolyIsNormal_of_last_ne_zero
      (Or.inr (by simpa using zPolyIsNormal_last_ne_zero hPxNorm hPxNe))
  rw [htA.1] at hLinAt
  have hAccAt := q_fmpzPolyAtCap_withDom_pack (p := accPtr)
    (P := [Palg.getD (Palg.length - 1) 0]) (alloc := Palg.length) (d := dAcc) (m := m6)
    (hs := [wTop]) (tail := tA) hA0Norm rfl (by simp [htA.2]; omega) (by omega)
    ⟨hdenTop, trivial⟩ (fun j => by rw [hdAcc0 j, hwsA0Len])
    (by rw [hwsA0Len] at hLinAt
        rw [show BitVec.ofNat 64 ([Palg.getD (Palg.length - 1) 0] : FmpzPoly).length = 1#64
          from rfl]
        rw [show [wTop] ++ tA = wTop :: tA from rfl]
        exact (by framecalc using hLinAt : (cell64 accPtr cAcc ⋆ cell64 (accPtr + 8#64) 1#64 ⋆
          cell64 (accPtr + 16#64) (BitVec.ofNat 64 Palg.length) ⋆
          array64 cAcc (wTop :: tA) ⋆ _) m6))
  refine ⟨cLin, cAcc, cTerm0, hd4, cX3, wTop, wT0, fun j => by rw [hdTerm0 j, hwsT1],
    loadVal_cell64 (by framecalc using hflatT'), hokL0, ?_⟩
  rw [hm1Eq, hm2Eq, hm3Eq, hm5Eq, hm6Eq]
  exact ⟨hldL1, hldR1, hokL1, hokLL, hldA3, hldCX3, hldTopW, hokA0, hokAL,
    by simp only [List.length_singleton] at hAccAt; framecalc using hAccAt⟩

private theorem q_add_rat_horner_fail_pack {st1 stS : PoolState} {ar ar3 : ArenaState}
    {ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr algPtr linPtr accPtr termPtr rPtr
      cTerm ltW wT qpow' kNext : BitVec 64} {c0 allocR allocX : Nat} {Palg : FmpzPoly} {q : Rat}
    {encX : AcbVal} {dPR dER dPX dEX dLin dAcc dTerm : BitVec 64 → Prop} {R : Mem 64 → Prop}
    {m : Mem 64}
    (hwfS : stS.Wf) (hExt1S : st1.Extends stS) (hkNext : kNext.toNat < Palg.length)
    (hdTerm : ∀ j, dTerm j ↔ inRange termPtr 24 j ∨ inRange cTerm 8 j)
    (hm : (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stS ar3 s0 c0 ⋆ MemDom ar.retired ⋆
      WithDom (FmpzPolyAtCap stS linPtr [-q.num, (q.den : Int)] 2) dLin ⋆ MemDom dAcc ⋆
      cell64 termPtr cTerm ⋆ cell64 (termPtr + 8#64) ltW ⋆ cell64 (termPtr + 16#64) 1#64 ⋆
      cell64 cTerm wT ⋆ FmpzPolyUnaryCapPre stS resPtr algPtr Palg allocR allocX dPR dPX ⋆
      (if resPtr = algPtr then WithDom (AcbAt stS (resPtr + 24#64) encX) dER
       else WithDom (AcbSlot (resPtr + 24#64)) dER ⋆
            WithDom (AcbAt stS (algPtr + 24#64) encX) dEX) ⋆ BigRat.AtRat stS rPtr q ⋆ R) m) :
    AddRatHornerInv ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr algPtr linPtr accPtr
      termPtr rPtr c0 allocR allocX st1 ar ar3 Palg q encX dPR dER dPX dEX dLin dAcc dTerm R
      0#64 qpow' kNext m := by
  have hD1 := sep_mono (P' := MemDom dLin) (fun _ h => h.2)
    (by framecalc using hm : (WithDom (FmpzPolyAtCap stS linPtr _ 2) dLin ⋆ _) m)
  have hD3 := q_term_cells_to_memDom (m := m) hdTerm (by framecalc using hD1)
  exact ⟨stS, Or.inl rfl, hwfS, hExt1S, hkNext, fun h => absurd h (by decide),
    fun _ => by framecalc using hD3⟩

private theorem q_add_rat_term_add_fail_pack {st1 st4 st5 : PoolState} {ar ar3 : ArenaState}
    {ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr algPtr linPtr accPtr termPtr rPtr
      qpow' kNext : BitVec 64} {c0 allocR allocX : Nat} {Palg : FmpzPoly} {q : Rat} {cVal : Int}
    {encX : AcbVal} {dPR dER dPX dEX dLin dAcc dTerm : BitVec 64 → Prop} {R : Mem 64 → Prop}
    {mA : Mem 64}
    (hwf5 : st5.Wf) (hExt15 : st1.Extends st5) (hExt45 : st4.Extends st5)
    (hkNext : kNext.toNat < Palg.length)
    (hmA : (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st5 ar3 s0 c0 ⋆ MemDom ar.retired ⋆
      WithDom (FmpzPolyAtCap st4 linPtr [-q.num, (q.den : Int)] 2) dLin ⋆
      WithDom (FmpzPolySlotCap accPtr Palg.length) dAcc ⋆
      WithDom (FmpzPolyAtCap st5 termPtr [cVal] 1) dTerm ⋆
      FmpzPolyUnaryCapPre st4 resPtr algPtr Palg allocR allocX dPR dPX ⋆
      (if resPtr = algPtr then WithDom (AcbAt st4 (resPtr + 24#64) encX) dER
       else WithDom (AcbSlot (resPtr + 24#64)) dER ⋆
            WithDom (AcbAt st4 (algPtr + 24#64) encX) dEX) ⋆ BigRat.AtRat st4 rPtr q ⋆ R) mA) :
    AddRatHornerInv ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr algPtr linPtr accPtr
      termPtr rPtr c0 allocR allocX st1 ar ar3 Palg q encX dPR dER dPX dEX dLin dAcc dTerm R
      0#64 qpow' kNext mA := by
  have hD1 := sep_mono (P' := MemDom dLin) (fun _ h => h.2)
    (by framecalc using hmA : (WithDom (FmpzPolyAtCap st4 linPtr _ 2) dLin ⋆ _) mA)
  have hDA := sep_mono (P' := MemDom dAcc) (fun _ h => h.2)
    (by framecalc using hD1 : (WithDom (FmpzPolySlotCap accPtr Palg.length) dAcc ⋆ _) mA)
  have hD3 := sep_mono (P' := MemDom dTerm) (fun _ h => h.2)
    (by framecalc using hDA : (WithDom (FmpzPolyAtCap st5 termPtr _ 1) dTerm ⋆ _) mA)
  have hR5 := q_add_rat_poly_mono (m := mA) hExt45 (by framecalc using hD3)
  exact ⟨st5, Or.inl rfl, hwf5, hExt15, hkNext, fun h => absurd h (by decide),
    fun _ => by framecalc using hR5⟩

private theorem q_add_rat_term_add_ok_pack {st1 st4 st5 : PoolState} {ar ar3 : ArenaState}
    {ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr algPtr linPtr accPtr termPtr rPtr
      qpow' kNext : BitVec 64} {c0 allocR allocX : Nat} {Palg AccN : FmpzPoly} {q : Rat}
    {cVal : Int} {encX : AcbVal} {dPR dER dPX dEX dLin dAcc dTerm : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {mA : Mem 64}
    (hwf5 : st5.Wf) (hExt15 : st1.Extends st5) (hExt45 : st4.Extends st5)
    (hkNext : kNext.toNat < Palg.length)
    (hAccNorm : zPolyIsNormal AccN) (hAccLen : AccN.length = Palg.length - kNext.toNat)
    (hqpow5 : BigInt.Denotes st5 qpow' (polyIntPow (q.den : Int) (Palg.length - 1 - kNext.toNat)))
    (hAccEv : ∀ u : CComplex, evalZPolyComplex AccN (CComplex.cAdd u (CReal.ofRat q, 0)) =
      CComplex.ofRat ((q.den : Int) : Rat) ^ (Palg.length - 1 - kNext.toNat) *
        evalZPolyComplex (Palg.drop kNext.toNat) u)
    (hmA : (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st5 ar3 s0 c0 ⋆ MemDom ar.retired ⋆
      WithDom (FmpzPolyAtCap st4 linPtr [-q.num, (q.den : Int)] 2) dLin ⋆
      WithDom (FmpzPolyAtCap st5 accPtr AccN Palg.length) dAcc ⋆
      WithDom (FmpzPolyAtCap st5 termPtr [cVal] 1) dTerm ⋆
      FmpzPolyUnaryCapPre st4 resPtr algPtr Palg allocR allocX dPR dPX ⋆
      (if resPtr = algPtr then WithDom (AcbAt st4 (resPtr + 24#64) encX) dER
       else WithDom (AcbSlot (resPtr + 24#64)) dER ⋆
            WithDom (AcbAt st4 (algPtr + 24#64) encX) dEX) ⋆ BigRat.AtRat st4 rPtr q ⋆ R) mA) :
    AddRatHornerInv ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr algPtr linPtr accPtr
      termPtr rPtr c0 allocR allocX st1 ar ar3 Palg q encX dPR dER dPX dEX dLin dAcc dTerm R
      1#64 qpow' kNext mA := by
  obtain ⟨cT5, wT5, hdT5, hmT5⟩ := q_add_rat_term_unpack (by framecalc using hmA :
    (WithDom (FmpzPolyAtCap st5 termPtr _ 1) dTerm ⋆ _) mA)
  have hL5 := sep_mono (P' := WithDom (FmpzPolyAtCap st5 linPtr [-q.num, (q.den : Int)] 2) dLin)
    (fun _ h => q_fmpzPolyAtCap_withDom_mono hExt45 h) (by framecalc using hmT5 :
      (WithDom (FmpzPolyAtCap st4 linPtr [-q.num, (q.den : Int)] 2) dLin ⋆ _) mA)
  have hR5 := q_add_rat_poly_mono (m := mA) hExt45 (by framecalc using hL5)
  exact ⟨st5, Or.inr rfl, hwf5, hExt15, hkNext,
    fun _ => ⟨AccN, cT5, 1#64, wT5, hAccNorm, hAccLen, hdT5, hqpow5, hAccEv,
      by framecalc using hR5⟩,
    fun h => absurd h (by decide)⟩

private theorem q_add_rat_okP0_to_frame {st stP : PoolState} {ar ar3 : ArenaState}
    {ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr algPtr accPtr rPtr : BitVec 64}
    {c0 allocR allocX : Nat} {Palg : FmpzPoly} {zr : CComplex} {q : Rat} {encX : AcbVal}
    {dPR dER dPX dEX dLin dAcc dTerm : BitVec 64 → Prop} {R : Mem 64 → Prop} {mP : Mem 64}
    (hwfP : stP.Wf) (hExt0P : st.Extends stP) (hwfAr3 : ar3.Wf)
    (hExt03 : ar.clearRetired.Extends ar3)
    (hcovAll : ∀ j, (dAcc j ∨ (dLin j ∨ dTerm j) ∨ ar3.retired j) ↔
      inRange (ar.bufPtr + BitVec.ofNat 64 ar.top) (ar3.top - ar.top) j)
    (hmP0 : (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stP ar3 s0 c0 ⋆ MemDom ar.retired ⋆
      MemDom dLin ⋆ MemDom dAcc ⋆ MemDom dTerm ⋆
      FmpzPolyUnaryCapPre stP resPtr algPtr Palg allocR allocX dPR dPX ⋆
      (if resPtr = algPtr then WithDom (AcbAt stP (resPtr + 24#64) encX) dER
       else WithDom (AcbSlot (resPtr + 24#64)) dER ⋆
            WithDom (AcbAt stP (algPtr + 24#64) encX) dEX) ⋆ BigRat.AtRat stP rPtr q ⋆ R) mP) :
    RatFrameOkPost ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr algPtr accPtr
      c0 allocR allocX st ar Palg zr encX dPR dER dPX dEX
      (fun s => BigRat.AtRat s rPtr q ⋆ R) 0#64 mP := by
  have hSE := q_rat_pre_to_fail_parts (m := mP) (by framecalc using hmP0)
  have hDlt := q_memDom_or_sep (m := mP) (by framecalc using hSE :
    (MemDom dLin ⋆ MemDom dTerm ⋆ _) mP)
  have hDall := q_memDom_or_sep (m := mP) (by framecalc using hDlt :
    (MemDom dAcc ⋆ MemDom (fun j => dLin j ∨ dTerm j) ⋆ _) mP)
  exact ⟨stP, ar3, Or.inl rfl, hwfP, hExt0P, hwfAr3, hExt03, fun h => absurd h (by decide),
    fun _ => ⟨fun j => dAcc j ∨ (dLin j ∨ dTerm j), fun j => by rw [or_assoc]; exact hcovAll j,
      by dsimp only; framecalc using hDall⟩⟩

private theorem q_add_rat_cov_rearrange {ar ar3 : ArenaState}
    {dLin dAcc dTerm : BitVec 64 → Prop}
    (hcov3 : ∀ j, (((dLin j ∨ dAcc j) ∨ dTerm j) ∨ ar3.retired j) ↔
      inRange (ar.bufPtr + BitVec.ofNat 64 ar.top) (ar3.top - ar.top) j) :
    ∀ j, (dAcc j ∨ (dLin j ∨ dTerm j) ∨ ar3.retired j) ↔
      inRange (ar.bufPtr + BitVec.ofNat 64 ar.top) (ar3.top - ar.top) j := fun j => by
  rw [← hcov3 j]; constructor
  · rintro (h | (h | h) | h)
    · exact Or.inl (Or.inl (Or.inr h))
    · exact Or.inl (Or.inl (Or.inl h))
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
  · rintro (((h | h) | h) | h)
    · exact Or.inr (Or.inl (Or.inl h))
    · exact Or.inl h
    · exact Or.inr (Or.inl (Or.inr h))
    · exact Or.inr (Or.inr h)

private theorem q_add_rat_term_pack {st4 : PoolState} {termPtr cTerm cH : BitVec 64}
    {Palg Acc : FmpzPoly} {q : Rat} {kNat : Nat} {dTerm : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {mT : Mem 64}
    (hcNz : Palg.getD kNat 0 ≠ 0) (hcHD : BigInt.Denotes st4 cH
      (Palg.getD kNat 0 * polyIntPow (q.den : Int) (Palg.length - 1 - kNat)))
    (hMlen : (zPolyMul Acc [-q.num, (q.den : Int)]).length ≤ Palg.length)
    (hdTerm : ∀ j, dTerm j ↔ inRange termPtr 24 j ∨ inRange cTerm 8 j)
    (hmT2 : (cell64 termPtr cTerm ⋆ cell64 (termPtr + 8#64) 1#64 ⋆
      cell64 (termPtr + 16#64) 1#64 ⋆ cell64 cTerm cH ⋆ R) mT) :
    let cVal := Palg.getD kNat 0 * polyIntPow (q.den : Int) (Palg.length - 1 - kNat)
    ((if ("fmpz_poly_add" : Sym) = "fmpz_poly_mul"
        then (zPolyMul (zPolyMul Acc [-q.num, (q.den : Int)]) [cVal]).length
        else max (zPolyMul Acc [-q.num, (q.den : Int)]).length ([cVal] : FmpzPoly).length) ≤
      Palg.length) ∧
    (WithDom (FmpzPolyAtCap st4 termPtr [cVal] 1) dTerm ⋆ R) mT := by
  dsimp only
  have hcValNz : Palg.getD kNat 0 * polyIntPow (q.den : Int) (Palg.length - 1 - kNat) ≠ 0 :=
    Int.mul_ne_zero hcNz (q_polyIntPow_ne_zero (by have := q.den_nz; omega) _)
  have hTNorm : zPolyIsNormal
      [Palg.getD kNat 0 * polyIntPow (q.den : Int) (Palg.length - 1 - kNat)] :=
    zPolyIsNormal_of_last_ne_zero (Or.inr (by simpa using hcValNz))
  refine ⟨?_, ?_⟩
  · have hne : ("fmpz_poly_add" : Sym) ≠ "fmpz_poly_mul" := by decide
    simp only [hne, ↓reduceIte, List.length_singleton]
    have : 1 ≤ Palg.length := by
      cases Palg with | nil => simp at hcNz | cons _ _ => simp
    omega
  · exact q_fmpzPolyAtCap_withDom_pack (p := termPtr) (alloc := 1) (d := dTerm) (m := mT)
      (hs := [cH]) (tail := []) hTNorm rfl rfl (by decide) ⟨hcHD, trivial⟩ hdTerm
      (by simp only [List.append_nil, List.length_singleton]; unfold array64; framecalc using hmT2)

private theorem q_add_rat_ok0_fail_pack {st st1 : PoolState} {ar ar3 : ArenaState}
    {ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr algPtr accPtr rPtr : BitVec 64}
    {c0 allocR allocX : Nat} {Palg : FmpzPoly} {zr : CComplex} {q : Rat} {encX : AcbVal}
    {dPR dER dPX dEX dLin dAcc dTerm : BitVec 64 → Prop} {PLin PAcc PTerm R : Mem 64 → Prop}
    {m4 : Mem 64} (hwf1 : st1.Wf) (hExt01 : st.Extends st1)
    (hLinDom : ∀ m', PLin m' → MemDom dLin m') (hAccDom : ∀ m', PAcc m' → MemDom dAcc m')
    (hTermDom : ∀ m', PTerm m' → MemDom dTerm m')
    (hm4 : (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st1 ar3 s0 c0 ⋆ MemDom ar.retired ⋆
      PLin ⋆ PAcc ⋆ PTerm ⋆ FmpzPolyUnaryCapPre st1 resPtr algPtr Palg allocR allocX dPR dPX ⋆
      (if resPtr = algPtr then WithDom (AcbAt st1 (resPtr + 24#64) encX) dER
       else WithDom (AcbSlot (resPtr + 24#64)) dER ⋆
            WithDom (AcbAt st1 (algPtr + 24#64) encX) dEX) ⋆ BigRat.AtRat st1 rPtr q ⋆ R) m4) :
    AddRatPrimPost ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr algPtr accPtr rPtr
      c0 allocR allocX st ar ar3 Palg zr q encX dPR dER dPX dEX dLin dAcc dTerm R 0#64 m4 := by
  have hD1 := sep_mono (P' := MemDom dLin) hLinDom (by framecalc using hm4 : (PLin ⋆ _) m4)
  have hD2 := sep_mono (P' := MemDom dAcc) hAccDom (by framecalc using hD1 : (PAcc ⋆ _) m4)
  have hD3 := sep_mono (P' := MemDom dTerm) hTermDom (by framecalc using hD2 : (PTerm ⋆ _) m4)
  exact ⟨st1, Or.inl rfl, hwf1, hExt01, fun h => absurd h (by decide),
    fun _ => by framecalc using hD3⟩

private theorem q_add_rat_scr_null_fail {stP : PoolState} {ar ar3 : ArenaState}
    {ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr algPtr accPtr rPtr : BitVec 64}
    {c0 u1 allocR allocX : Nat} {Palg AccP : FmpzPoly} {zr : CComplex} {q : Rat} {encX : AcbVal}
    {dPR dER dPX dEX dLin dAcc dTerm : BitVec 64 → Prop} {R : Mem 64 → Prop} {mS1 : Mem 64}
    (hwfP : stP.Wf)
    (hmS1 : (cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
      cell64 (polyPtr + 8#64) arenaPtr ⋆ FlintArenaAt arenaPtr ar3 ⋆ MemDom ar.retired ⋆
      ArbCtxPtrs arbPtr poolPtr stP (s0 + BitVec.ofNat 64 u1) (c0 - u1) ⋆ region s0 u1 ⋆
      MemDom dLin ⋆ MemDom dTerm ⋆ WithDom (FmpzPolyAtCap stP accPtr AccP Palg.length) dAcc ⋆
      FmpzPolyUnaryCapPre stP resPtr algPtr Palg allocR allocX dPR dPX ⋆
      (if resPtr = algPtr then WithDom (AcbAt stP (resPtr + 24#64) encX) dER
       else WithDom (AcbSlot (resPtr + 24#64)) dER ⋆
            WithDom (AcbAt stP (algPtr + 24#64) encX) dEX) ⋆ BigRat.AtRat stP rPtr q ⋆ R) mS1) :
    AddRatScrPost ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr algPtr accPtr rPtr
      c0 u1 allocR allocX stP ar ar3 Palg AccP zr q encX dPR dER dPX dEX dLin dAcc dTerm R
      0#64 mS1 := by
  have hD := sep_mono (P' := MemDom dAcc) (fun _ h => h.2)
    (by framecalc using hmS1 : (WithDom (FmpzPolyAtCap stP accPtr AccP Palg.length) dAcc ⋆ _) mS1)
  have hSE := q_rat_pre_to_fail_parts (m := mS1) (by framecalc using hD)
  exact ⟨stP, Or.inl rfl, hwfP, PoolState.Extends.refl stP,
    fun h => absurd h (by decide), fun _ => by framecalc using hSE⟩

private theorem q_add_rat_horner_init_inv {st1 : PoolState} {ar ar3 : ArenaState}
    {ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr algPtr linPtr accPtr termPtr rPtr
      cTerm0 wT0 ok0 : BitVec 64} {c0 allocR allocX : Nat} {Palg : FmpzPoly} {q : Rat}
    {encX : AcbVal} {dPR dER dPX dEX dLin dAcc dTerm : BitVec 64 → Prop} {R : Mem 64 → Prop}
    {mInit : Mem 64}
    (hwf1 : st1.Wf) (hok001 : ok0 = 0#64 ∨ ok0 = 1#64) (hok01 : ok0 = 1#64)
    (hPxNorm : zPolyIsNormal Palg) (hPxNe : Palg ≠ []) (hPxGe2 : 2 ≤ Palg.length)
    (hDegBv : (BitVec.ofNat 64 Palg.length - 1#64).toNat = Palg.length - 1)
    (hdTerm0 : ∀ j, dTerm j ↔ inRange termPtr 24 j ∨ inRange cTerm0 8 j)
    (hmInit0 : (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st1 ar3 s0 c0 ⋆
      MemDom ar.retired ⋆ WithDom (FmpzPolyAtCap st1 linPtr [-q.num, (q.den : Int)] 2) dLin ⋆
      WithDom (FmpzPolyAtCap st1 accPtr [Palg.getD (Palg.length - 1) 0] Palg.length) dAcc ⋆
      cell64 termPtr cTerm0 ⋆ cell64 (termPtr + 8#64) 0#64 ⋆ cell64 (termPtr + 16#64) 1#64 ⋆
      cell64 cTerm0 wT0 ⋆ FmpzPolyUnaryCapPre st1 resPtr algPtr Palg allocR allocX dPR dPX ⋆
      (if resPtr = algPtr then WithDom (AcbAt st1 (resPtr + 24#64) encX) dER
       else WithDom (AcbSlot (resPtr + 24#64)) dER ⋆
            WithDom (AcbAt st1 (algPtr + 24#64) encX) dEX) ⋆ BigRat.AtRat st1 rPtr q ⋆ R) mInit) :
    AddRatHornerInv ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr algPtr linPtr accPtr
      termPtr rPtr c0 allocR allocX st1 ar ar3 Palg q encX dPR dER dPX dEX dLin dAcc dTerm R
      ok0 3#64 (BitVec.ofNat 64 Palg.length - 1#64) mInit :=
  ⟨st1, hok001, hwf1, PoolState.Extends.refl st1, by rw [hDegBv]; omega, fun _ =>
    ⟨[Palg.getD (Palg.length - 1) 0], cTerm0, 0#64, wT0,
      zPolyIsNormal_of_last_ne_zero
        (Or.inr (by simpa using zPolyIsNormal_last_ne_zero hPxNorm hPxNe)),
      by rw [hDegBv]; simp; omega, hdTerm0,
      by rw [hDegBv, show Palg.length - 1 - (Palg.length - 1) = 0 by omega]
         exact BigInt.Denotes.one st1,
      fun u => by rw [hDegBv]; exact q_add_rat_horner_init_eval hPxGe2 u, hmInit0⟩,
    fun h => absurd (hok01.symm.trans h) (by decide)⟩

private theorem q_add_rat_max_bits_step {rs : List Ty} {Γ : Env}
    {arbPtr poolPtr scrPtr accPtr : BitVec 64} {scrCap allocA : Nat} {st : PoolState}
    {AccP : FmpzPoly} {dAcc : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post rs} {X : XPost} {k : Tup Val [i64] → Expr Val Cont rs}
    (hMaxBits : Γ.Has "qqbar_poly_max_bits" qqbarPolyMaxBitsSpec) (hwf : st.Wf)
    (hm : (ArbCtxPtrs arbPtr poolPtr st scrPtr scrCap ⋆
      WithDom (FmpzPolyAtCap st accPtr AccP allocA) dAcc ⋆ R) m)
    (hK : ∀ mb : BitVec 64, loadVal m i64 (accPtr + 8#64) = some (BitVec.ofNat 64 AccP.length) →
      wp Γ Q X (k (mb, ())) m) :
    wp Γ Q X (Expr.call (as := [i64, i64]) (bs := [i64]) "qqbar_poly_max_bits"
      (Arg.var poolPtr, Arg.var accPtr, ()) k) m := by
  obtain ⟨_, _, _, hAcb⟩ := arbCtxPtrs_to_acbCtx (by framecalc using hm :
    (ArbCtxPtrs arbPtr poolPtr st scrPtr scrCap ⋆ _) m)
  unfold AcbCtxPtrs at hAcb
  obtain ⟨_, _, _, _, _, _, _, _, _, hld, _, _⟩ := fmpzPolyAtCap_reads (withDom_elim
    (by framecalc using hm : (WithDom (FmpzPolyAtCap st accPtr AccP allocA) dAcc ⋆ _) m))
  refine wp_call_spec hMaxBits ?_; dsimp only [vals, Arg.val]
  exact ⟨st, AccP, allocA, dAcc, _, hwf, by framecalc using hAcb, fun mb => hK mb hld⟩

private theorem q_add_rat_arb0_pack {stP : PoolState} {ar3 : ArenaState}
    {ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 : BitVec 64} {c0 : Nat}
    {R : Mem 64 → Prop} {mP : Mem 64}
    (hm : (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stP ar3 s0 c0 ⋆ R) mP) :
    (ArbCtxPtrs arbPtr poolPtr stP (s0 + BitVec.ofNat 64 0) (c0 - 0) ⋆ region s0 0 ⋆
      (cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
       cell64 (polyPtr + 8#64) arenaPtr ⋆ FlintArenaAt arenaPtr ar3 ⋆ R)) mP := by
  rw [show (BitVec.ofNat 64 0 : BitVec 64) = 0#64 from rfl, BitVec.add_zero,
    Nat.sub_zero, region_zero]
  have h0 := qqbarCtxPtrs_to_arbCtx hm; framecalc using h0

theorem qqbar_add_rat_wp (Γ : Env)
    (hSet : Γ.Has "qqbar_set" qqbarSetFullSpec)
    (hAllocZp : Γ.Has "qqbar_alloc_zp" qqbarAllocZpWideSpec)
    (hBiNeg : Γ.Has "bi_neg" biNegOomSpec)
    (hBiMul : Γ.Has "bi_mul" biMulOomSpec)
    (hPolyMul : Γ.Has "fmpz_poly_mul" fmpzPolyMulCapSpec)
    (hPolyAdd : Γ.Has "fmpz_poly_add" fmpzPolyAddCapSpec)
    (hPrim : Γ.Has "fmpz_poly_primitive_part" fmpzPolyPrimitivePartCapSpec)
    (hArbAlloc : Γ.Has "arb_ctx_alloc" arbCtxAllocSpec)
    (hAcbSet : Γ.Has "acb_set" acbSetFullSpec)
    (hMaxBits : Γ.Has "qqbar_poly_max_bits" qqbarPolyMaxBitsSpec)
    (hAcbSetQ : Γ.Has "acb_set_fmpq" acbSetFmpqFullSpec)
    (hAcbAdd : Γ.Has "acb_add" acbAddFullSpec)
    (hClamp : Γ.Has "qqbar_clamp_prec" qqbarClampPrecSpec)
    (hEvalD : Γ.Has "qqbar_eval_poly_deriv_acb" qqbarEvalPolyDerivAcbFullSpec)
    (hAcbZero : Γ.Has "acb_contains_zero" acbContainsZeroFullSpec)
    (hRefine : Γ.Has "qqbar_refine_enclosure" qqbarRefineEnclosureFullSpec)
    (hCommit : Γ.Has "qqbar_poly_commit" qqbarPolyCommitFullSpec) :
    ∀ xs m Q X, qqbarAddRatSpec xs m Q X → Func.wp Γ qqbar_add_rat.body xs m Q X := by
  rintro ⟨ctxPtr, resPtr, algPtr, rPtr, ⟨⟩⟩ m Q X
    ⟨polyPtr, arbPtr, poolPtr, arenaPtr, s0, c0, st, ar, Palg, zalg, q, dRes, dAlg, R,
     hwfSt, hwfAr, hm, hQ⟩
  dsimp only [Func.wp, qqbar_add_rat, qqbar_add_rat_body]
  obtain ⟨hn0, hd0, hdn0, hdd0, hmR0⟩ := q_bigRat_atRat_unpack (by framecalc using hm :
    (BigRat.AtRat st rPtr q ⋆ _) m)
  wp_unfold; refine ⟨hn0, loadVal_cell64 (by framecalc using hmR0), ?_⟩
  fbranch hnum0 hnumNz
  · exact q_add_rat_r0_step hSet hwfSt hwfAr ((BigInt.Denotes.eq_one_iff hdn0).mp hnum0)
      (by framecalc using hm) hQ
  obtain ⟨encX, allocR, allocX, dPR, dER, dPX, dEX, hPxNe, hPxEv, hConX, hUniqX, hdRes, hdX,
    hmSp⟩ := q_qqbarUnaryDom_split (by framecalc using hm :
      (QqbarUnaryDomPre st resPtr algPtr Palg zalg dRes dAlg ⋆ _) m)
  have hrd0 := q_fmpzPolyUnaryCapPre_x_reads (m := m) (by framecalc using hmSp)
  have ⟨_, _, _, hPxNorm, _, _, hltX, _, _, hldLenX, _, _⟩ := hrd0
  have hPxGe2 : 2 ≤ Palg.length := q_qqbarIsoAt_len_ge2 hPxNorm hPxNe hPxEv
  have hPxLenNat : (BitVec.ofNat 64 Palg.length).toNat = Palg.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hDegBv : (BitVec.ofNat 64 Palg.length - 1#64).toNat = Palg.length - 1 := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hPxLenNat]; change 1 ≤ Palg.length; omega),
      hPxLenNat]; rfl
  have hmEnt := qqbarCtxPtrs_enter_frame (by framecalc using hmSp :
    (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar s0 c0 ⋆ _) m)
  obtain ⟨hc0, hs0, hfit, huEnt⟩ := qqbarCtxPtrs_unpack (by framecalc using hmEnt :
    (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar.clearRetired s0 c0 ⋆ _) m)
  have hldTop : loadVal m i64 (arenaPtr + 8#64) = some (BitVec.ofNat 64 ar.top) := by
    unfold FlintArenaAt at huEnt; dsimp only [ArenaState.clearRetired] at huEnt
    exact loadVal_cell64 (by framecalc using huEnt)
  refine ⟨polyPtr, q_qqbarCtxPtrs_load_poly (by framecalc using hm),
    arenaPtr, q_qqbarCtxPtrs_load_arena (by framecalc using hm),
    polyPtr, q_qqbarCtxPtrs_load_poly (by framecalc using hm),
    poolPtr, q_qqbarCtxPtrs_load_pool (by framecalc using hm),
    arbPtr, q_qqbarCtxPtrs_load_arb (by framecalc using hm),
    BitVec.ofNat 64 ar.top, hldTop, BitVec.ofNat 64 Palg.length, hldLenX, ?_⟩
  refine q_unary_alloc_zp_step hAllocZp (ArenaState.Wf.clearRetired hwfAr) (by decide)
    (by framecalc using huEnt)
    (fun linPtr ar1 dLin PLin m1 hwfAr1 hExtAr1 hCons1 hLinNz hLinDom hm1 => ?_)
  refine q_unary_alloc_zp_step hAllocZp hwfAr1 (by dsimp only [Arg.val]; omega)
    (by framecalc using hm1)
    (fun accPtr ar2 dAcc PAcc m2 hwfAr2 hExtAr2 hCons2 hAccNz hAccDom hm2 => ?_)
  refine q_unary_alloc_zp_step hAllocZp hwfAr2 (by decide) (by framecalc using hm2)
    (fun termPtr ar3 dTerm PTerm m3 hwfAr3 hExtAr3 hCons3 hTermNz hTermDom hm3 => ?_)
  have hExt02 := ArenaState.Extends.trans hExtAr1 hExtAr2
  have hExt03 := ArenaState.Extends.trans hExt02 hExtAr3
  have hcovAll := q_add_rat_cov_rearrange (q_arena_frame_conserve_new hwfAr hExt02 hExtAr3 hwfAr3
    hCons3 (q_arena_frame_conserve_new hwfAr hExtAr1 hExtAr2 hwfAr2 hCons2
      (fun j => by simpa [ArenaState.Delta, ArenaState.clearRetired] using hCons1 j)))
  obtain ⟨hn3, _, hdn3, _, hmR3⟩ := q_bigRat_atRat_unpack (by framecalc using hm3 :
    (BigRat.AtRat st rPtr q ⋆ _) m3)
  wp_unfold; refine ⟨hn3, loadVal_cell64 (by framecalc using hmR3), ?_⟩
  refine q_bi_neg_step hBiNeg hwfSt hdn3 (by framecalc using hm3)
    (fun np st1 m4 hwf1 hExt01 hnp hm4 => ?_)
  have hp4 := qqbarCtxPtrs_pack hc0 hs0 hfit (by framecalc using hm4 :
    (cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
     cell64 (polyPtr + 8#64) arenaPtr ⋆ cell64 arbPtr poolPtr ⋆ cell64 (arbPtr + 8#64) s0 ⋆
     cell64 (arbPtr + 16#64) (BitVec.ofNat 64 c0) ⋆ BiPool.At poolPtr st1 ⋆
     FlintArenaAt arenaPtr ar3 ⋆ region s0 c0 ⋆ _) m4)
  have hR4 := q_add_rat_poly_mono (m := m4) hExt01 (by framecalc using hp4)
  let zr := CComplex.cAdd zalg (CReal.ofRat q, 0)
  let REx : PoolState → Mem 64 → Prop := fun s => BigRat.AtRat s rPtr q ⋆ R
  let FPost := RatFrameOkPost ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr algPtr accPtr
    c0 allocR allocX st ar Palg zr encX dPR dER dPX dEX REx
  fjoin_vars (inv := fun ok0 mA => m4 = mA ∧ (ok0 = 0#64 ∨ ok0 = 1#64) ∧
    (ok0 = 1#64 → linPtr ≠ 0#64 ∧ accPtr ≠ 0#64 ∧ termPtr ≠ 0#64 ∧ np ≠ 0#64))
  rotate_left
  · have h0 := hJ 0#64 m4 ⟨rfl, Or.inl rfl, fun h => absurd h (by decide)⟩
    fbranch h1Nz h10; rotate_left; · exact h0
    fbranch h2Nz h20; rotate_left; · exact h0
    fbranch h3Nz h30; rotate_left; · exact h0
    fbranch h4Nz h40; rotate_left; · exact h0
    exact hJ 1#64 m4 ⟨rfl, Or.inr rfl, fun _ => ⟨h1Nz, h2Nz, h3Nz, h4Nz⟩⟩
  rintro ⟨rfl, hok001, hok0Nz⟩
  fjoin_vars (inv := fun okP mP => AddRatPrimPost ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr
    algPtr accPtr rPtr c0 allocR allocX st ar ar3 Palg zr q encX dPR dER dPX dEX dLin dAcc dTerm R
    okP mP)
  rotate_left
  · fbranch hok0NzB hok00B; rotate_left
    · wp_unfold; rw [hok00B]
      exact hJ 0#64 m4 (q_add_rat_ok0_fail_pack hwf1 hExt01 hLinDom hAccDom hTermDom
        (by framecalc using hR4))
    have hok01 : ok0 = 1#64 := hok001.resolve_left hok0NzB
    obtain ⟨hLinN, hAccN, hTermN, hnpN⟩ := hok0Nz hok01
    obtain ⟨wsL0, hwsL0Len, rfl⟩ := hLinNz hLinN
    obtain ⟨wsA0, hwsA0Len0, rfl⟩ := hAccNz hAccN
    obtain ⟨wsT0, hwsT0Len, rfl⟩ := hTermNz hTermN
    have hwsA0Len : wsA0.length = Palg.length := by
      simp only [Arg.val, hPxLenNat] at hwsA0Len0; rw [hwsA0Len0]; split <;> omega
    obtain ⟨cLin, cAcc, cTerm0, hd4, cX3, wTop, wT0, hdTerm0, hldL0, hokL0, hldL1, hldR1,
      hokL1, hokLL, hldA, hldCX3, hldTopW, hokA0, hokAL, hmInit0⟩ :=
      q_add_rat_init_pack (m4 := m4) hPxNorm hPxNe hPxGe2 hPxLenNat hDegBv
        (hnp.resolve_left hnpN) (by simpa [Arg.val] using hwsL0Len) hwsA0Len
        (by simpa [Arg.val] using hwsT0Len) (by framecalc using hR4)
    wp_unfold
    rw [show (0 : BitVec 64) * 8 = 0#64 from by decide,
      show (1 : BitVec 64) * 8 = 8#64 from by decide]
    refine ⟨cLin, hldL0, hokL0, cLin, hldL1, hd4, hldR1, hokL1, hokLL, cAcc, hldA,
      cX3, hldCX3, wTop, hldTopW, hokA0, hokAL, ?_⟩
    generalize hmInit : storeMem (storeMem (storeMem (storeMem (storeMem m4 i64 (cLin + 0#64) np)
      i64 (cLin + 8#64) hd4) i64 (linPtr + 8#64) 2#64) i64 (cAcc + 0#64) wTop)
      i64 (accPtr + 8#64) 1#64 = mInit at hmInit0 ⊢
    have hPrimExit := hJ
    fwhile_vars (μ := fun _ _ kL => kL.toNat)
      (inv := fun okL qpowL kL mL => AddRatHornerInv ctxPtr polyPtr arbPtr poolPtr arenaPtr s0
        resPtr algPtr linPtr accPtr termPtr rPtr c0 allocR allocX st1 ar ar3 Palg q encX
        dPR dER dPX dEX dLin dAcc dTerm R okL qpowL kL mL)
    rotate_left
    · wp_unfold; exact hJ ok0 3#64 (BitVec.ofNat 64 Palg.length - 1#64) mInit
        (q_add_rat_horner_init_inv hwf1 hok001 hok01 hPxNorm hPxNe hPxGe2 hDegBv hdTerm0 hmInit0)
    rintro ⟨stL, hokL01, hwfL, hExt1L, hkLt, hL1, hL0⟩
    refine wp_join0 (fun mAfter => AddRatHornerInv ctxPtr polyPtr arbPtr poolPtr arenaPtr s0
        resPtr algPtr linPtr accPtr termPtr rPtr c0 allocR allocX st1 ar ar3 Palg q encX
        dPR dER dPX dEX dLin dAcc dTerm R okL qpowL kL mAfter ∧ (okL = 1#64 → kL.toNat = 0))
      (fun _ mAfter ⟨⟨stA, _, hwfA, hExt1A, _, hA1, hA0⟩, hkZ⟩ => ?_)
      (fun _ hLoopExit => ?_)
    rotate_left
    · fbranch hkGt hkLe; rotate_left
      · exact hLoopExit mL ⟨⟨stL, hokL01, hwfL, hExt1L, hkLt, hL1, hL0⟩,
          fun _ => by change kL.toNat ≤ 0 at hkLe; omega⟩
      fbranch hokNz hokZ; rotate_left
      · exact hLoopExit mL ⟨⟨stL, hokL01, hwfL, hExt1L, hkLt, hL1, hL0⟩,
          fun h => absurd (hokZ.symm.trans h) (by decide)⟩
      have hkPos : 1 ≤ kL.toNat := by change 0 < kL.toNat at hkGt; omega
      have hkSub : (kL - 1#64).toNat = kL.toNat - 1 := by
        rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 1 ≤ kL.toNat; omega)]; rfl
      have hok1 : okL = 1#64 := hokL01.resolve_left hokNz
      obtain ⟨Acc, cTerm, ltW, wT, hAccNorm, hAccLen, hdTerm, hqpowD, hAccEv, hmL⟩ := hL1 hok1
      obtain ⟨_, hdL, _, hddL, hmRL⟩ := q_bigRat_atRat_unpack (by framecalc using hmL :
        (BigRat.AtRat stL rPtr q ⋆ _) mL)
      obtain ⟨_, _, _, huL⟩ := qqbarCtxPtrs_unpack (by framecalc using hmL :
        (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stL ar3 s0 c0 ⋆ _) mL)
      wp_unfold; refine ⟨hdL, loadVal_cell64 (by framecalc using hmRL), ?_⟩
      refine q_bi_mul_step hBiMul hwfL hqpowD hddL (by framecalc using huL)
        (fun qpow' st2 mM1 hwf2 hExtL2 hqpow' hmM1 => ?_)
      have hR2 := q_add_rat_bi_mono (m := mM1) hc0 hs0 hfit hExtL2 (by framecalc using hmM1)
      fjoin_vars (inv := fun okI mI => AddRatHornerInv ctxPtr polyPtr arbPtr poolPtr arenaPtr s0
        resPtr algPtr linPtr accPtr termPtr rPtr c0 allocR allocX st1 ar ar3 Palg q encX
        dPR dER dPX dEX dLin dAcc dTerm R okI qpow' (kL - 1#64) mI)
      · intro hI; wp_unfold; exact hBack okI qpow' (kL - 1#64) mI (by omega) hI
      have hStepExit := hJ
      fbranch hqp0 hqpNz
      · have hDA := sep_mono (P' := MemDom dAcc) (fun _ h => h.2) (by framecalc using hR2 :
          (WithDom (FmpzPolyAtCap st2 accPtr Acc Palg.length) dAcc ⋆ _) mM1)
        exact hStepExit 0#64 mM1 (q_add_rat_horner_fail_pack hwf2
          (PoolState.Extends.trans hExt1L hExtL2) (by omega) hdTerm (by framecalc using hDA))
      have hqpow'D : BigInt.Denotes st2 qpow'
          (polyIntPow (q.den : Int) (Palg.length - 1 - (kL - 1#64).toNat)) := by
        have h1 := hqpow'.resolve_left hqpNz
        rw [show Palg.length - 1 - (kL - 1#64).toNat = (Palg.length - 1 - kL.toNat) + 1 by omega,
          polyIntPow, Int.mul_comm]; exact h1
      obtain ⟨hMnorm, hMlen, hMge2, hMev⟩ :=
        q_add_rat_horner_mul_step hAccNorm hAccLen hkPos hkLt hAccEv
      wp_unfold; refine ⟨polyPtr, q_qqbarCtxPtrs_load_poly (by framecalc using hR2), ?_⟩
      have hMulNoRe : (if ("fmpz_poly_mul" : Sym) = "fmpz_poly_mul"
          then (zPolyMul Acc [-q.num, (q.den : Int)]).length
          else max Acc.length ([-q.num, (q.den : Int)] : FmpzPoly).length) ≤ Palg.length := by
        simp only [↓reduceIte]; omega
      refine q_fmpz_poly_bin_inplaceL_step (sym := "fmpz_poly_mul") (op := zPolyMul)
        hPolyMul hwf2 hwfAr3 hMulNoRe (by framecalc using hR2)
        (fun rcM st3 mM2 _ hwf3 hExt23 => ⟨fun h1M hmM2 => ?_, fun h0M hmM2 => ?_⟩)
      rotate_left
      · subst h0M; dsimp only; fbranch hm0 hmNz; rotate_left
        · exact absurd rfl hmNz
        have hR3 := q_add_rat_poly_mono (m := mM2) hExt23 (by framecalc using hmM2)
        have hDA := sep_mono (P' := MemDom dAcc) (fun _ h => h.2)
          (by framecalc using hR3 : (WithDom (FmpzPolySlotCap accPtr Palg.length) dAcc ⋆ _) mM2)
        exact hStepExit 0#64 mM2 (q_add_rat_horner_fail_pack hwf3
          (PoolState.Extends.trans hExt1L (PoolState.Extends.trans hExtL2 hExt23)) (by omega)
          hdTerm (by framecalc using hDA))
      subst h1M; dsimp only; fbranch hm0 hmNz
      · exact absurd hm0 (by decide)
      have hR3 := q_add_rat_poly_mono (m := mM2) hExt23 (by framecalc using hmM2)
      have hExt13 := PoolState.Extends.trans hExt1L (PoolState.Extends.trans hExtL2 hExt23)
      have hqpow3 := BigInt.Denotes.mono hExt23 hqpow'D
      obtain ⟨cX3, wCk, hldCX3, hldCk, hdenCk⟩ := q_poly_coeff_load (idx := kL - 1#64)
        (q_fmpzPolyUnaryCapPre_x_reads (m := mM2) (by framecalc using hR3)) (by rw [hkSub]; omega)
      rw [hkSub] at hdenCk
      have hDrop := q_add_rat_horner_drop_step (Palg := Palg)
        (M := zPolyMul Acc [-q.num, (q.den : Int)]) (q := q) (k := kL.toNat - 1) (by omega)
        (fun u => by rw [show kL.toNat - 1 + 1 = kL.toNat by omega]; exact hMev u)
      fjoin_vars (inv := fun okE2 mE2 => AddRatHornerInv ctxPtr polyPtr arbPtr poolPtr arenaPtr s0
        resPtr algPtr linPtr accPtr termPtr rPtr c0 allocR allocX st1 ar ar3 Palg q encX
        dPR dER dPX dEX dLin dAcc dTerm R okE2 qpow' (kL - 1#64) mE2)
      · intro hE2; wp_unfold; exact hStepExit okE2 mE2 hE2
      have hElseExit := hJ
      wp_unfold; refine ⟨cX3, hldCX3, wCk, hldCk, ?_⟩
      fbranch hckNz hck0; rotate_left
      · have hckZ : Palg.getD (kL.toNat - 1) 0 = 0 := (BigInt.Denotes.eq_one_iff hdenCk).mp hck0
        rw [hok1]
        exact hElseExit 1#64 mM2 ⟨st3, Or.inr rfl, hwf3, hExt13, by omega,
          fun _ => ⟨zPolyMul Acc [-q.num, (q.den : Int)], cTerm, ltW, wT, hMnorm, by omega, hdTerm,
            hqpow3, fun u => by rw [hkSub]; exact hDrop.2 hckZ u, by framecalc using hR3⟩,
          fun h => absurd h (by decide)⟩
      obtain ⟨_, _, _, hu3⟩ := qqbarCtxPtrs_unpack (by framecalc using hR3 :
        (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st3 ar3 s0 c0 ⋆ _) mM2)
      refine ⟨cX3, hldCX3, wCk, hldCk, ?_⟩
      refine q_bi_mul_step hBiMul hwf3 hdenCk (by rw [hkSub] at hqpow3; exact hqpow3)
        (by framecalc using hu3) (fun cH st4 mM3 hwf4 hExt34 hcH hmM3 => ?_)
      have hR4 := q_add_rat_bi_mono (m := mM3) hc0 hs0 hfit hExt34 (by framecalc using hmM3)
      obtain ⟨hokT0, hmT1⟩ := store_cell64 cH (by framecalc using hR4 : (cell64 cTerm wT ⋆ _) mM3)
      obtain ⟨hokTL, hmT2⟩ := store_cell64 1#64
        (by framecalc using hmT1 : (cell64 (termPtr + 8#64) ltW ⋆ _) (storeMem mM3 i64 cTerm cH))
      wp_unfold; rw [show (0 : BitVec 64) * 8 = 0#64 from by decide]
      refine ⟨cTerm, loadVal_cell64 (by framecalc using hR4),
        by rw [BitVec.add_zero]; exact hokT0, by rw [BitVec.add_zero]; exact hokTL, ?_⟩
      rw [BitVec.add_zero]
      generalize hmT : storeMem (storeMem mM3 i64 cTerm cH) i64 (termPtr + 8#64) 1#64 =
        mT at hmT2 ⊢
      fjoin_vars (inv := fun okA mA => AddRatHornerInv ctxPtr polyPtr arbPtr poolPtr arenaPtr s0
        resPtr algPtr linPtr accPtr termPtr rPtr c0 allocR allocX st1 ar ar3 Palg q encX
        dPR dER dPX dEX dLin dAcc dTerm R okA qpow' (kL - 1#64) mA)
      · intro hA; wp_unfold; exact hElseExit okA mA hA
      have hAddExit := hJ
      fbranch hc0 hcNz
      · have hDA := sep_mono (P' := MemDom dAcc) (fun _ h => h.2)
          (by framecalc using hmT2 : (WithDom (FmpzPolyAtCap st4 accPtr _ Palg.length) dAcc ⋆ _) mT)
        exact hAddExit 0#64 mT (q_add_rat_horner_fail_pack hwf4
          (PoolState.Extends.trans hExt13 hExt34) (by omega) hdTerm (by framecalc using hDA))
      obtain ⟨hAddNoRe, hTermAt⟩ := q_add_rat_term_pack (Acc := Acc) (mT := mT)
        (fun h0 => hckNz ((BigInt.Denotes.eq_one_iff hdenCk).mpr h0))
        (hcH.resolve_left hcNz) (by omega) hdTerm (by framecalc using hmT2)
      wp_unfold; refine ⟨polyPtr, q_qqbarCtxPtrs_load_poly (by framecalc using hTermAt), ?_⟩
      refine q_fmpz_poly_bin_inplaceL_step (sym := "fmpz_poly_add") (op := zPolyAdd)
        hPolyAdd hwf4 hwfAr3 hAddNoRe (by framecalc using hTermAt)
        (fun rcA st5 mA _ hwf5 hExt45 => ⟨fun h1A hmA => ?_, fun h0A hmA => ?_⟩)
      rotate_left
      · subst h0A; dsimp only; fbranch ha0 haNz; rotate_left
        · exact absurd rfl haNz
        exact hAddExit 0#64 mA (q_add_rat_term_add_fail_pack hwf5
          (PoolState.Extends.trans hExt13 (PoolState.Extends.trans hExt34 hExt45)) hExt45
          (by omega) (by framecalc using hmA))
      subst h1A; dsimp only; fbranch ha0 haNz
      · exact absurd ha0 (by decide)
      wp_unfold; rw [hok1]
      exact hAddExit 1#64 mA (q_add_rat_term_add_ok_pack
        (AccN := zPolyAdd (zPolyMul Acc [-q.num, (q.den : Int)]) [Palg.getD (kL.toNat - 1) 0 *
          polyIntPow (q.den : Int) (Palg.length - 1 - (kL.toNat - 1))]) hwf5
        (PoolState.Extends.trans hExt13 (PoolState.Extends.trans hExt34 hExt45)) hExt45
        (by omega) (zPolyNormalise_idemp _).symm
        (by rw [q_add_rat_const_add_len hMnorm hMge2]; omega)
        (BigInt.Denotes.mono (PoolState.Extends.trans hExt34 hExt45) hqpow3)
        (fun u => by rw [hkSub]; exact hDrop.1 u) (by framecalc using hmA))
    -- After Horner while: `if (ok != 0) ok = fmpz_poly_primitive_part(ctx->poly, acc, acc);`
    fjoin_vars (inv := fun okP2 mP2 => AddRatPrimPost ctxPtr polyPtr arbPtr poolPtr arenaPtr s0
      resPtr algPtr accPtr rPtr c0 allocR allocX st ar ar3 Palg zr q encX dPR dER dPX dEX dLin
      dAcc dTerm R okP2 mP2)
    · intro hP2; wp_unfold; exact hPrimExit okP2 mP2 hP2
    have hPrimExit2 := hJ
    fbranch hokANz hokA0; rotate_left
    · wp_unfold; rw [hokA0]
      exact hPrimExit2 0#64 mAfter ⟨stA, Or.inl rfl, hwfA, PoolState.Extends.trans hExt01 hExt1A,
        fun h => absurd h (by decide), fun _ => hA0 hokA0⟩
    have hokA1 : okL = 1#64 := hokL01.resolve_left hokANz
    obtain ⟨Acc, cTerm, ltW, wT, hAccNorm, hAccLen, hdTerm, _, hAccEv, hmA⟩ := hA1 hokA1
    have hk0 := hkZ hokA1; rw [hk0, Nat.sub_zero] at hAccLen
    have hD1 := sep_mono (P' := MemDom dLin) (fun _ h => h.2)
      (by framecalc using hmA : (WithDom (FmpzPolyAtCap stA linPtr _ 2) dLin ⋆ _) mAfter)
    have hD3 := q_term_cells_to_memDom (m := mAfter) hdTerm (by framecalc using hD1)
    obtain ⟨hAccPNe, hAccPRoot⟩ := q_add_rat_prim_root hAccNorm hAccLen hPxGe2 hPxEv
      (fun u => by simpa [hk0] using hAccEv u)
    wp_unfold; refine ⟨polyPtr, q_qqbarCtxPtrs_load_poly (by framecalc using hD3), ?_⟩
    refine q_mul_rat_prim_step hPrim hwfA hwfAr3 hAccLen (by framecalc using hD3)
      (fun rcP stP mP _ hwfP hExtAP => ⟨fun h1P hmP => ?_, fun h0P hmP => ?_⟩)
    · subst h1P; exact hPrimExit2 1#64 mP ⟨stP, Or.inr rfl, hwfP,
        PoolState.Extends.trans hExt01 (PoolState.Extends.trans hExt1A hExtAP),
        fun _ => ⟨zPolyPrimitivePart Acc, hAccPNe, hAccPRoot, by framecalc using hmP⟩,
        fun h => absurd h (by decide)⟩
    · subst h0P; exact hPrimExit2 0#64 mP ⟨stP, Or.inl rfl, hwfP,
        PoolState.Extends.trans hExt01 (PoolState.Extends.trans hExt1A hExtAP),
        fun h => absurd h (by decide), fun _ => by framecalc using hmP⟩
  rintro ⟨stP, hokP01, hwfP, hExt0P, hP1, hP0⟩
  fjoin_vars (inv := fun okF mF => FPost okF mF)
  · rintro ⟨stF, arF, hok01, hwfF, hExt0F, hwfArF, hExtArF, hOk1, hOk0⟩
    have hQEx := q_mul_rat_qex_wrap hQ
    fbranch hok0 hokNz
    · obtain ⟨dDead, hcov, hm0⟩ := hOk0 hok0
      obtain ⟨hokRel, hRet0⟩ := q_rat_frame_fail_release (zx := zalg) (zr := zr)
        hwfF hExt0F hwfAr hwfArF hExtArF hcov hPxNe hPxEv hConX hUniqX hdRes hdX hm0 hQEx
      wp_unfold; exact ⟨hokRel, hRet0⟩
    have hrc1 : okF = 1#64 := hok01.resolve_left hokNz
    obtain ⟨Pr, vRes, dSrc, dFrame, hPrNe, hPrEv, hConR, hUniqR, hcov, hm1⟩ := hOk1 hrc1
    fjoin_vars (inv := fun rc m' => Q (rc, ()) m')
    · intro hqf; wp_unfold; exact hqf
    wp_unfold
    refine q_unary_commit_step hCommit hwfF hwfArF hwfAr hExtArF hcov (by framecalc using hm1)
      (fun rcC arOut allocR' dPR' m1 _ => ⟨fun h1C hwfO hExtO hConsO hmC => ?_, fun h0C hmC => ?_⟩)
    · subst h1C; dsimp only; fbranch hcNz hc0; rotate_left; · exact absurd hc0 (by decide)
      wp_unfold
      exact q_rat_tail_refine (RExtra := REx) hRefine hwfF hExt0F hwfO hExtO hConsO
        hPxNe hPxEv hConX hUniqX hPrNe hPrEv hConR hUniqR hdRes hdX
        (fun hE h => sep_mono (P' := BigRat.AtRat _ rPtr q)
          (fun _ hr => q_bigRat_atRat_mono hE hr) h)
        (by dsimp only [REx]; framecalc using hmC)
        (fun rc m' h => by wp_unfold; exact hJ rc m' h) hQEx
    · subst h0C; dsimp only; fbranch hcNz hc0; · exact absurd hcNz (by decide)
      wp_unfold; exact hJ 0#64 m1 (q_rat_frame_commit0_fail (RExtra := REx) (zx := zalg) (zr := zr)
        hwfF hExt0F hwfAr hPxNe hPxEv hConX hUniqX hdRes hdX
        (by dsimp only [REx]; framecalc using hmC) hQEx)
  have hFinalExit := hJ
  fbranch hokPNz hokP0; rotate_left
  · wp_unfold; rw [hokP0]
    exact hFinalExit 0#64 mP (q_add_rat_okP0_to_frame hwfP hExt0P hwfAr3 hExt03 hcovAll (hP0 hokP0))
  obtain ⟨AccP, hAccPNe, hAccPRoot, hmP1⟩ := hP1 (hokP01.resolve_left hokPNz)
  wp_unfold; refine ⟨s0, q_qqbarCtxPtrs_load_scr (by framecalc using hmP1),
    BitVec.ofNat 64 c0, q_qqbarCtxPtrs_load_cap (by framecalc using hmP1), ?_⟩
  refine q_arbCtx_alloc_join_step hArbAlloc (al := 320) (Nat.zero_le c0) hc0 hs0 hfit
    (by decide) (q_add_rat_arb0_pack (by framecalc using hmP1 :
      (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stP ar3 s0 c0 ⋆ _) mP))
    (fun zwPtr u1 mS1 hu1 hmS1 hZwOk => ?_)
  fjoin_vars (inv := fun okS mS => AddRatScrPost ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr
    algPtr accPtr rPtr c0 u1 allocR allocX stP ar ar3 Palg AccP zr q encX dPR dER dPX dEX dLin
    dAcc dTerm R okS mS)
  · intro hS
    obtain ⟨hok1, hok2, hF⟩ := q_add_rat_scr_to_frame hu1 hc0 hs0 hfit hExt0P hwfAr3 hExt03
      hcovAll hAccPNe hAccPRoot hS
    wp_unfold; exact ⟨hok1, hok2, hFinalExit okS _ hF⟩
  have hScrExit := hJ
  fbranch hzwNz hzw0; rotate_left
  · exact hScrExit 0#64 mS1 (q_add_rat_scr_null_fail hwfP (by framecalc using hmS1))
  obtain ⟨hzwEq0, hu1Eq⟩ := hZwOk hzwNz
  have hzwEq : zwPtr = s0 := by
    rw [hzwEq0, show (BitVec.ofNat 64 0 : BitVec 64) = 0#64 from rfl, BitVec.add_zero]
  have hu1Val : u1 = 320 := by omega
  subst hu1Val
  have hCarve := q_carve_acb4 (p := zwPtr) (m := mS1) (by rw [hzwEq]; framecalc using hmS1)
  wp_unfold; refine q_unary_acb_set_zx hAcbSet hwfP (by framecalc using hCarve) (fun mB hmB => ?_)
  refine q_add_rat_max_bits_step hMaxBits hwfP (by framecalc using hmB) (fun _ hldLenAcc => ?_)
  wp_unfold; refine ⟨BitVec.ofNat 64 AccP.length, hldLenAcc, ?_⟩
  let LBase := AddRatLoopBase ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr algPtr accPtr
    rPtr c0 allocR allocX ar ar3 Palg AccP q encX dPR dER dPX dEX dLin dAcc dTerm R
  fjoin_vars (inv := fun okE precE mE => AddRatLoopExitPost ctxPtr polyPtr arbPtr poolPtr arenaPtr
    s0 resPtr algPtr accPtr rPtr zwPtr c0 allocR allocX stP ar ar3 Palg AccP zr q encX dPR dER
    dPX dEX dLin dAcc dTerm R okE mE)
  · intro hE; wp_unfold; exact hScrExit okE mE (q_add_rat_loop_exit_to_scr hzwEq hE)
  have hLoopExit := hJ
  fwhile_vars (μ := fun pr => 8192 - pr.toNat)
    (inv := fun pr mL => ∃ (stL : PoolState) (encL : AcbVal),
      stL.Wf ∧ stP.Extends stL ∧ 128 ≤ pr.toNat ∧ pr.toNat ≤ 8192 ∧
      encL.contains zalg ∧ (∀ w, encL.contains w → evalZPolyC Palg w = (0, 0) → w = zalg) ∧
      (AcbAt stL zwPtr encL ⋆ AcbSlot (zwPtr + 80#64) ⋆ AcbSlot (zwPtr + 160#64) ⋆
       AcbSlot (zwPtr + 240#64) ⋆ LBase stL) mL)
  rotate_left
  · exact hJ 128#64 mB ⟨stP, encX, hwfP, PoolState.Extends.refl stP, by decide, by decide,
      hConX, hUniqX, by dsimp only [LBase]; unfold AddRatLoopBase; framecalc using hmB⟩
  rintro ⟨stL, encL, hwfL, hExtPL, hpr128, hprLe, hConL, hUniqL, hmL⟩
  fbranch hprOk hprDone; rotate_left
  · have hZ0S := q_acbAt_to_slot_sep (by framecalc using hmL : (AcbAt stL zwPtr encL ⋆ _) mL)
    wp_unfold; exact hLoopExit 0#64 pr mL ⟨stL, Or.inl rfl, hwfL, hExtPL,
      fun h => absurd h (by decide), fun _ => by framecalc using hZ0S⟩
  have hpr4096 : pr.toNat ≤ 4096 := hprOk
  refine wp_join0 (fun mRef => ∃ (stR : PoolState), stR.Wf ∧ stL.Extends stR ∧
      (AcbAt stR zwPtr encL ⋆ AcbSlot (zwPtr + 80#64) ⋆ AcbSlot (zwPtr + 160#64) ⋆
       AcbSlot (zwPtr + 240#64) ⋆ LBase stR) mRef)
    (fun _ mRef ⟨stR, hwfR, hExtLR, hmRef⟩ => by
      dsimp only [LBase] at hmRef; unfold AddRatLoopBase at hmRef; wp_unfold
      refine q_unary_refine_zx_step hRefine hwfR hPxNe hPxEv hConL hUniqL (by framecalc using hmRef)
        (fun rcR stR2 encR2 mR2 _ hwfR2 hExtR2 => ⟨fun h1R hConR2 hUniqR2 hmR2 => ?_,
          fun h0R hmR2 => ?_⟩)
      · subst h1R; dsimp only; fbranch hrf0 hrfNz; · exact absurd hrf0 (by decide)
        have hM2 := q_add_rat_loop_ref_mono (m := mR2)
          (P := AcbAt stR2 zwPtr encR2 ⋆ AcbSlot (zwPtr + 80#64) ⋆ AcbSlot (zwPtr + 160#64) ⋆
            AcbSlot (zwPtr + 240#64)) hExtR2 (by framecalc using hmR2)
        have hpr2 : (pr * 2#64).toNat = pr.toNat * 2 := by
          rw [BitVec.toNat_mul, show (2#64 : BitVec 64).toNat = 2 from rfl,
            Nat.mod_eq_of_lt (by omega)]
        wp_unfold; exact hBack (pr * 2#64) mR2 (by omega) ⟨stR2, encR2, hwfR2,
          PoolState.Extends.trans hExtPL (PoolState.Extends.trans hExtLR hExtR2),
          by omega, by omega, hConR2, hUniqR2, by dsimp only [LBase]; framecalc using hM2⟩
      · subst h0R; dsimp only; fbranch hrf0 hrfNz; rotate_left; · exact absurd rfl hrfNz
        have hM2 := q_add_rat_loop_ref_mono (m := mR2)
          (P := AcbSlot zwPtr ⋆ AcbSlot (zwPtr + 80#64) ⋆ AcbSlot (zwPtr + 160#64) ⋆
            AcbSlot (zwPtr + 240#64)) hExtR2 (by framecalc using hmR2)
        wp_unfold; exact hLoopExit 0#64 pr mR2 ⟨stR2, Or.inl rfl, hwfR2,
          PoolState.Extends.trans hExtPL (PoolState.Extends.trans hExtLR hExtR2),
          fun h => absurd h (by decide), fun _ => by framecalc using hM2⟩)
    (fun _ hGoRef => ?_)
  dsimp only [LBase] at hmL; unfold AddRatLoopBase at hmL; wp_unfold
  rw [show BitVec.signExtend 64 (1 : BitVec 32) * (80 : BitVec 64) = 80#64 from by decide]
  refine q_acb_set_fmpq_step hAcbSetQ hwfL (by framecalc using hmL)
    (fun rcQ stQ vQ mQ _ hwfQ hExtLQ => ⟨fun h1Q hConQ hmQ => ?_, fun h0Q hmQ => ?_⟩)
  rotate_left
  · subst h0Q; dsimp only; fbranch hqNz hq0; · exact absurd hqNz (by decide)
    wp_unfold; exact hGoRef mQ ⟨stQ, hwfQ, hExtLQ,
      q_add_rat_loop_q0_pack (m := mQ) hExtLQ (by framecalc using hmQ)⟩
  subst h1Q; dsimp only; fbranch hqNz hq0; rotate_left; · exact absurd hq0 (by decide)
  have hZ1 := sep_mono (P' := AcbAt stQ zwPtr encL) (fun _ h => q_acbAt_mono hExtLQ h)
    (by framecalc using hmQ : (AcbAt stL zwPtr encL ⋆ _) mQ)
  wp_unfold
  rw [show BitVec.signExtend 64 (2 : BitVec 32) * (80 : BitVec 64) = 160#64 from by decide,
    show BitVec.signExtend 64 (1 : BitVec 32) * (80 : BitVec 64) = 80#64 from by decide]
  refine q_acb_bin_disj_step hAcbAdd hwfQ (by framecalc using hZ1)
    (fun rcA stA vAdd mA _ hwfA hExtQA => ⟨fun h1A hvAdd hmA => ?_, fun h0A hmA => ?_⟩)
  rotate_left
  · subst h0A; dsimp only; fbranch haNz ha0; · exact absurd haNz (by decide)
    wp_unfold; exact hGoRef mA ⟨stA, hwfA, PoolState.Extends.trans hExtLQ hExtQA,
      q_add_rat_loop_a0_pack (m := mA) hExtLQ hExtQA (by framecalc using hmA)⟩
  subst h1A; dsimp only; fbranch haNz ha0; rotate_left; · exact absurd ha0 (by decide)
  have hExtLA := PoolState.Extends.trans hExtLQ hExtQA
  have hAccA := sep_mono (P' := WithDom (FmpzPolyAtCap stA accPtr AccP Palg.length) dAcc)
    (fun _ h => q_fmpzPolyAtCap_withDom_mono hExtLA h)
    (by framecalc using hmA : (WithDom (FmpzPolyAtCap stL accPtr AccP Palg.length) dAcc ⋆ _) mA)
  wp_unfold; refine wp_call_spec hClamp ?_; dsimp only [vals, Arg.val]
  rw [show BitVec.signExtend 64 (3 : BitVec 32) * (80 : BitVec 64) = 240#64 from by decide,
    show BitVec.signExtend 64 (2 : BitVec 32) * (80 : BitVec 64) = 160#64 from by decide]
  refine q_eval_deriv_step hEvalD hwfA (by framecalc using hAccA)
    (fun rcD stD vD mD _ hwfD hExtAD => ⟨fun h1D hvD hmD => ?_, fun h0D hmD => ?_⟩)
  rotate_left
  · subst h0D; dsimp only; fbranch hdNz hd0; · exact absurd hdNz (by decide)
    wp_unfold; exact hGoRef mD ⟨stD, hwfD, PoolState.Extends.trans hExtLA hExtAD,
      q_add_rat_loop_d0_pack (m := mD) hExtLQ hExtQA hExtAD (by framecalc using hmD)⟩
  subst h1D; dsimp only; fbranch hdNz hd0; rotate_left; · exact absurd hd0 (by decide)
  have hExtLD := PoolState.Extends.trans hExtLA hExtAD; wp_unfold
  rw [show BitVec.signExtend 64 (3 : BitVec 32) * (80 : BitVec 64) = 240#64 from by decide]
  refine q_unary_acb_zero_step hAcbZero hwfD (by framecalc using hmD) (fun rcDZ hDZ0 hmDZ => ?_)
  have hZ3S := q_acbAt_to_slot_sep
    (by framecalc using hmDZ : (AcbAt stD (zwPtr + 240#64) vD ⋆ _) mD)
  fbranch hdz0 hdzNz
  · have hSlotE := q_add_rat_dz0_prep (m := mD) hExtLQ hExtQA hExtAD (by framecalc using hZ3S)
    wp_unfold
    rw [show BitVec.signExtend 64 (2 : BitVec 32) * (80 : BitVec 64) = 160#64 from by decide]
    refine q_unary_acb_set_res hAcbSet hwfD (by framecalc using hSlotE) (fun m2 hm2 => ?_)
    have hZ0S := q_acbAt_to_slot_sep (by framecalc using hm2 : (AcbAt stA zwPtr encL ⋆ _) m2)
    have hZ2S := q_acbAt_to_slot_sep
      (by framecalc using hZ0S : (AcbAt stD (zwPtr + 160#64) vAdd ⋆ _) m2)
    obtain ⟨hConR, hUniqR⟩ := q_add_rat_dz0_cert hConL hConQ hvAdd hvD (hDZ0 hdz0) hAccPRoot
    wp_unfold; exact hLoopExit 1#64 pr m2 ⟨stD, Or.inr rfl, hwfD,
      PoolState.Extends.trans hExtPL hExtLD, fun _ => ⟨vAdd, hConR, hUniqR,
        by framecalc using hZ2S⟩, fun h => absurd h (by decide)⟩
  · wp_unfold; exact hGoRef mD ⟨stD, hwfD, hExtLD,
      q_add_rat_loop_d0_pack (m := mD) hExtLQ hExtQA hExtAD (by framecalc using hZ3S)⟩

/-! ## Shared Binary `QqbarBinDom` Combinators (Fns 64–70) -/

theorem q_binDom_x_iso {st : PoolState} {resPtr xPtr yPtr : BitVec 64} {Px Py : FmpzPoly}
    {zx zy : CComplex} {dRes dX dY : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (QqbarBinDomPre st resPtr xPtr yPtr Px Py zx zy dRes dX dY ⋆ R) m) :
    ∃ R' : Mem 64 → Prop, (QqbarIsoAt st xPtr Px zx ⋆ R') m := by
  unfold QqbarBinDomPre at hm
  by_cases h1 : resPtr = xPtr
  · subst h1; simp only [↓reduceIte] at hm
    by_cases h2 : resPtr = yPtr
    · subst h2; simp only [↓reduceIte] at hm
      obtain ⟨m1, m2, hu, hd, ⟨_, _, hm1⟩, hm2⟩ := sep_iff.mp hm
      exact ⟨R, withDom_elim (sep_iff.mpr ⟨m1, m2, hu, hd, hm1, hm2⟩)⟩
    · simp only [h2, ↓reduceIte] at hm
      exact ⟨WithDom (QqbarIsoAt st yPtr Py zy) dY ⋆ R, withDom_elim (by framecalc using hm)⟩
  · simp only [h1, ↓reduceIte] at hm
    by_cases h2 : resPtr = yPtr
    · subst h2; simp only [↓reduceIte] at hm
      exact ⟨WithDom (QqbarIsoAt st resPtr Py zy) dRes ⋆ R,
        withDom_elim (by framecalc using hm : (WithDom (QqbarIsoAt st xPtr Px zx) dX ⋆ _) m)⟩
    · simp only [h2, ↓reduceIte] at hm
      by_cases h3 : xPtr = yPtr
      · subst h3; simp only [↓reduceIte] at hm
        obtain ⟨m1, m2, hu, hd, ⟨_, _, hm1⟩, hm2⟩ := sep_iff.mp hm
        have h0 : ((WithDom (QqbarSlot resPtr) dRes ⋆
            WithDom (QqbarIsoAt st xPtr Px zx) dX) ⋆ R) m :=
          sep_iff.mpr ⟨m1, m2, hu, hd, hm1, hm2⟩
        exact ⟨WithDom (QqbarSlot resPtr) dRes ⋆ R,
          withDom_elim (by framecalc using h0 : (WithDom (QqbarIsoAt st xPtr Px zx) dX ⋆ _) m)⟩
      · simp only [h3, ↓reduceIte] at hm
        exact ⟨WithDom (QqbarSlot resPtr) dRes ⋆ WithDom (QqbarIsoAt st yPtr Py zy) dY ⋆ R,
          withDom_elim (by framecalc using hm : (WithDom (QqbarIsoAt st xPtr Px zx) dX ⋆ _) m)⟩

theorem q_binDom_y_iso {st : PoolState} {resPtr xPtr yPtr : BitVec 64} {Px Py : FmpzPoly}
    {zx zy : CComplex} {dRes dX dY : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (QqbarBinDomPre st resPtr xPtr yPtr Px Py zx zy dRes dX dY ⋆ R) m) :
    ∃ R' : Mem 64 → Prop, (QqbarIsoAt st yPtr Py zy ⋆ R') m := by
  unfold QqbarBinDomPre at hm
  by_cases h1 : resPtr = xPtr
  · subst h1; simp only [↓reduceIte] at hm
    by_cases h2 : resPtr = yPtr
    · subst h2; simp only [↓reduceIte] at hm
      obtain ⟨m1, m2, hu, hd, ⟨rfl, rfl, hm1⟩, hm2⟩ := sep_iff.mp hm
      exact ⟨R, withDom_elim (sep_iff.mpr ⟨m1, m2, hu, hd, hm1, hm2⟩)⟩
    · simp only [h2, ↓reduceIte] at hm
      exact ⟨WithDom (QqbarIsoAt st resPtr Px zx) dRes ⋆ R,
        withDom_elim (by framecalc using hm : (WithDom (QqbarIsoAt st yPtr Py zy) dY ⋆ _) m)⟩
  · simp only [h1, ↓reduceIte] at hm
    by_cases h2 : resPtr = yPtr
    · subst h2; simp only [↓reduceIte] at hm
      exact ⟨WithDom (QqbarIsoAt st xPtr Px zx) dX ⋆ R, withDom_elim (by framecalc using hm)⟩
    · simp only [h2, ↓reduceIte] at hm
      by_cases h3 : xPtr = yPtr
      · subst h3; simp only [↓reduceIte] at hm
        obtain ⟨m1, m2, hu, hd, ⟨rfl, rfl, hm1⟩, hm2⟩ := sep_iff.mp hm
        have h0 : ((WithDom (QqbarSlot resPtr) dRes ⋆
            WithDom (QqbarIsoAt st xPtr Px zx) dX) ⋆ R) m :=
          sep_iff.mpr ⟨m1, m2, hu, hd, hm1, hm2⟩
        exact ⟨WithDom (QqbarSlot resPtr) dRes ⋆ R,
          withDom_elim (by framecalc using h0 : (WithDom (QqbarIsoAt st xPtr Px zx) dX ⋆ _) m)⟩
      · simp only [h3, ↓reduceIte] at hm
        exact ⟨WithDom (QqbarSlot resPtr) dRes ⋆ WithDom (QqbarIsoAt st xPtr Px zx) dX ⋆ R,
          withDom_elim (by framecalc using hm : (WithDom (QqbarIsoAt st yPtr Py zy) dY ⋆ _) m)⟩

theorem q_binDom_eq_xy {st : PoolState} {resPtr xPtr : BitVec 64} {Px Py : FmpzPoly}
    {zx zy : CComplex} {dRes dX dY : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (QqbarBinDomPre st resPtr xPtr xPtr Px Py zx zy dRes dX dY ⋆ R) m) :
    Px = Py ∧ zx = zy := by
  unfold QqbarBinDomPre at hm
  by_cases h1 : resPtr = xPtr
  · subst h1; simp only [↓reduceIte] at hm
    obtain ⟨_, _, _, _, ⟨hP, hz, _⟩, _⟩ := sep_iff.mp hm; exact ⟨hP, hz⟩
  · simp only [h1, ↓reduceIte] at hm
    obtain ⟨_, _, _, _, ⟨hP, hz, _⟩, _⟩ := sep_iff.mp hm; exact ⟨hP, hz⟩

theorem q_binDom_pre_to_fail {st : PoolState} {resPtr xPtr yPtr : BitVec 64} {Px Py : FmpzPoly}
    {zx zy : CComplex} {dRes dX dY : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (QqbarBinDomPre st resPtr xPtr yPtr Px Py zx zy dRes dX dY ⋆ R) m) :
    (QqbarBinDomFail st resPtr xPtr yPtr Px Py zx zy dRes dX dY ⋆ R) m := by
  unfold QqbarBinDomPre at hm; unfold QqbarBinDomFail QqbarBinDomRest
  by_cases h1 : resPtr = xPtr
  · subst h1; simp only [↓reduceIte] at hm ⊢
    by_cases h2 : resPtr = yPtr
    · subst h2; simp only [↓reduceIte] at hm ⊢
      obtain ⟨m1, m2, hu, hd, ⟨_, _, hm1⟩, hm2⟩ := sep_iff.mp hm
      have h0 : (WithDom (QqbarIsoAt st resPtr Px zx) dRes ⋆ R) m :=
        sep_iff.mpr ⟨m1, m2, hu, hd, hm1, hm2⟩
      have hS := withDom_mono_pred (P' := QqbarSlot resPtr) (fun _ h => qqbarIsoAt_to_slot h) h0
      framecalc using hS
    · simp only [h2, ↓reduceIte] at hm ⊢
      have hS := withDom_mono_pred (P' := QqbarSlot resPtr) (fun _ h => qqbarIsoAt_to_slot h)
        (by framecalc using hm : (WithDom (QqbarIsoAt st resPtr Px zx) dRes ⋆ _) m)
      framecalc using hS
  · simp only [h1, ↓reduceIte] at hm ⊢
    by_cases h2 : resPtr = yPtr
    · subst h2; simp only [↓reduceIte] at hm ⊢
      have hS := withDom_mono_pred (P' := QqbarSlot resPtr) (fun _ h => qqbarIsoAt_to_slot h)
        (by framecalc using hm : (WithDom (QqbarIsoAt st resPtr Py zy) dRes ⋆ _) m)
      framecalc using hS
    · simp only [h2, ↓reduceIte] at hm ⊢
      by_cases h3 : xPtr = yPtr
      · subst h3; simp only [↓reduceIte] at hm ⊢
        obtain ⟨m1, m2, hu, hd, ⟨_, _, hm1⟩, hm2⟩ := sep_iff.mp hm
        have h0 : ((WithDom (QqbarSlot resPtr) dRes ⋆
            WithDom (QqbarIsoAt st xPtr Px zx) dX) ⋆ R) m :=
          sep_iff.mpr ⟨m1, m2, hu, hd, hm1, hm2⟩
        framecalc using h0
      · simp only [h3, ↓reduceIte] at hm ⊢; framecalc using hm

theorem q_bin_const_call {Γ : Env} {sym : Sym} {zVal : CComplex}
    {ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr xPtr yPtr : BitVec 64} {c0 : Nat}
    {st : PoolState} {ar : ArenaState} {Px Py : FmpzPoly} {zx zy : CComplex}
    {dRes dX dY : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hCall : Γ.Has sym (qqbarConstFullSpec zVal)) (hwfSt : st.Wf) (hwfAr : ar.Wf)
    (hm : (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar s0 c0 ⋆
      QqbarBinDomPre st resPtr xPtr yPtr Px Py zx zy dRes dX dY ⋆ R) m)
    (hQ : ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (dRes' : BitVec 64 → Prop)
      (m' : Mem 64), (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' →
      ar.Conserves ar' dRes dRes' →
      (rc = 1#64 → ∀ Pr : FmpzPoly,
        (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar' s0 c0 ⋆
          QqbarBinDomPost st' resPtr xPtr yPtr Px Py Pr zx zy zVal dRes' dX dY ⋆ R) m' →
            Q (1#64, ()) m') ∧
      (rc = 0#64 →
        (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar' s0 c0 ⋆
          QqbarBinDomFail st' resPtr xPtr yPtr Px Py zx zy dRes' dX dY ⋆ R) m' →
            Q (0#64, ()) m')) :
    wp Γ Q X (Expr.call (as := [i64, i64]) (bs := [i64]) sym
      (Arg.var ctxPtr, Arg.var resPtr, ()) fun p => Expr.ret (Arg.var p.fst, ())) m := by
  have hmF := q_binDom_pre_to_fail (by framecalc using hm :
    (QqbarBinDomPre st resPtr xPtr yPtr Px Py zx zy dRes dX dY ⋆ _) m)
  unfold QqbarBinDomFail at hmF
  refine wp_call_spec hCall ?_; dsimp only [vals, Arg.val]
  refine ⟨polyPtr, arbPtr, poolPtr, arenaPtr, s0, c0, st, ar, dRes,
    QqbarBinDomRest st resPtr xPtr yPtr Px Py zx zy dX dY ⋆ R, hwfSt, hwfAr,
    by framecalc using hmF, fun rc st' ar' dRes' m' h01 hwf' hExt' hwfAr' hExtAr' hCons' =>
      ⟨fun h1 Pr hm' => ?_, fun h0 hm' => ?_⟩⟩
  · subst h1
    have hRest' := sep_mono (P' := QqbarBinDomRest st' resPtr xPtr yPtr Px Py zx zy dX dY)
      (fun _ h => QqbarBinDomRest.mono hExt' h)
      (by framecalc using hm' : (QqbarBinDomRest st resPtr xPtr yPtr Px Py zx zy dX dY ⋆ _) m')
    exact (hQ 1#64 st' ar' dRes' m' h01 hwf' hExt' hwfAr' hExtAr' hCons').1 rfl Pr
      (by unfold QqbarBinDomPost; framecalc using hRest')
  · subst h0
    have hRest' := sep_mono (P' := QqbarBinDomRest st' resPtr xPtr yPtr Px Py zx zy dX dY)
      (fun _ h => QqbarBinDomRest.mono hExt' h)
      (by framecalc using hm' : (QqbarBinDomRest st resPtr xPtr yPtr Px Py zx zy dX dY ⋆ _) m')
    exact (hQ 0#64 st' ar' dRes' m' h01 hwf' hExt' hwfAr' hExtAr' hCons').2 rfl
      (by unfold QqbarBinDomFail; framecalc using hRest')

theorem q_binDom_to_unary_x {st : PoolState} {resPtr xPtr yPtr : BitVec 64} {Px Py : FmpzPoly}
    {zx zy : CComplex} {dRes dX dY : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (QqbarBinDomPre st resPtr xPtr yPtr Px Py zx zy dRes dX dY ⋆ R) m) :
    ∃ (REx : PoolState → Mem 64 → Prop),
      (∀ {s1 s2 : PoolState} {m' : Mem 64}, s1.Extends s2 → REx s1 m' → REx s2 m') ∧
      (QqbarUnaryDomPre st resPtr xPtr Px zx dRes dX ⋆ REx st ⋆ R) m ∧
      (∀ (s : PoolState) (Pr : FmpzPoly) (zr : CComplex) (dR' : BitVec 64 → Prop)
        (R' : Mem 64 → Prop) (m' : Mem 64),
        (QqbarUnaryDomPost s resPtr xPtr Px Pr zx zr dR' dX ⋆ REx s ⋆ R') m' →
        (QqbarBinDomPost s resPtr xPtr yPtr Px Py Pr zx zy zr dR' dX dY ⋆ R') m') ∧
      (∀ (s : PoolState) (dR' : BitVec 64 → Prop) (R' : Mem 64 → Prop) (m' : Mem 64),
        (QqbarUnaryDomFail s resPtr xPtr Px zx dR' dX ⋆ REx s ⋆ R') m' →
        (QqbarBinDomFail s resPtr xPtr yPtr Px Py zx zy dR' dX dY ⋆ R') m') := by
  unfold QqbarBinDomPre at hm
  by_cases h1 : resPtr = xPtr
  · subst h1; simp only [↓reduceIte] at hm
    by_cases h2 : resPtr = yPtr
    · subst h2; simp only [↓reduceIte] at hm
      obtain ⟨m1, m2, hu, hd, ⟨_, _, hm1⟩, hm2⟩ := sep_iff.mp hm
      have h0 : (WithDom (QqbarIsoAt st resPtr Px zx) dRes ⋆ R) m :=
        sep_iff.mpr ⟨m1, m2, hu, hd, hm1, hm2⟩
      refine ⟨fun _ => emp, fun _ h => h,
        by unfold QqbarUnaryDomPre; simp only [↓reduceIte]; framecalc using h0,
        fun s Pr zr dR' R' m' h => ?_, fun s dR' R' m' h => ?_⟩
      · unfold QqbarUnaryDomPost QqbarUnaryDomRest at h; simp only [↓reduceIte] at h
        unfold QqbarBinDomPost QqbarBinDomRest; simp only [↓reduceIte]; framecalc using h
      · unfold QqbarUnaryDomFail QqbarUnaryDomRest at h; simp only [↓reduceIte] at h
        unfold QqbarBinDomFail QqbarBinDomRest; simp only [↓reduceIte]; framecalc using h
    · simp only [h2, ↓reduceIte] at hm
      refine ⟨fun s => WithDom (QqbarIsoAt s yPtr Py zy) dY,
        fun hE h => q_qqbarIsoAt_withDom_mono hE h,
        by unfold QqbarUnaryDomPre; simp only [↓reduceIte]; framecalc using hm,
        fun s Pr zr dR' R' m' h => ?_, fun s dR' R' m' h => ?_⟩
      · unfold QqbarUnaryDomPost QqbarUnaryDomRest at h; simp only [↓reduceIte] at h
        unfold QqbarBinDomPost QqbarBinDomRest; simp only [h2, ↓reduceIte]; framecalc using h
      · unfold QqbarUnaryDomFail QqbarUnaryDomRest at h; simp only [↓reduceIte] at h
        unfold QqbarBinDomFail QqbarBinDomRest; simp only [h2, ↓reduceIte]; framecalc using h
  · simp only [h1, ↓reduceIte] at hm
    by_cases h2 : resPtr = yPtr
    · subst h2; simp only [↓reduceIte] at hm
      have hS := withDom_mono_pred (P' := QqbarSlot resPtr) (fun _ h => qqbarIsoAt_to_slot h)
        (by framecalc using hm : (WithDom (QqbarIsoAt st resPtr Py zy) dRes ⋆ _) m)
      refine ⟨fun _ => emp, fun _ h => h,
        by unfold QqbarUnaryDomPre; simp only [h1, ↓reduceIte]; framecalc using hS,
        fun s Pr zr dR' R' m' h => ?_, fun s dR' R' m' h => ?_⟩
      · unfold QqbarUnaryDomPost QqbarUnaryDomRest at h; simp only [h1, ↓reduceIte] at h
        unfold QqbarBinDomPost QqbarBinDomRest; simp only [h1, ↓reduceIte]; framecalc using h
      · unfold QqbarUnaryDomFail QqbarUnaryDomRest at h; simp only [h1, ↓reduceIte] at h
        unfold QqbarBinDomFail QqbarBinDomRest; simp only [h1, ↓reduceIte]; framecalc using h
    · simp only [h2, ↓reduceIte] at hm
      by_cases h3 : xPtr = yPtr
      · subst h3; simp only [↓reduceIte] at hm
        obtain ⟨m1, m2, hu, hd, ⟨_, _, hm1⟩, hm2⟩ := sep_iff.mp hm
        have h0 : ((WithDom (QqbarSlot resPtr) dRes ⋆
            WithDom (QqbarIsoAt st xPtr Px zx) dX) ⋆ R) m :=
          sep_iff.mpr ⟨m1, m2, hu, hd, hm1, hm2⟩
        refine ⟨fun _ => emp, fun _ h => h,
          by unfold QqbarUnaryDomPre; simp only [h1, ↓reduceIte]; framecalc using h0,
          fun s Pr zr dR' R' m' h => ?_, fun s dR' R' m' h => ?_⟩
        · unfold QqbarUnaryDomPost QqbarUnaryDomRest at h; simp only [h1, ↓reduceIte] at h
          unfold QqbarBinDomPost QqbarBinDomRest; simp only [h1, ↓reduceIte]; framecalc using h
        · unfold QqbarUnaryDomFail QqbarUnaryDomRest at h; simp only [h1, ↓reduceIte] at h
          unfold QqbarBinDomFail QqbarBinDomRest; simp only [h1, ↓reduceIte]; framecalc using h
      · simp only [h3, ↓reduceIte] at hm
        refine ⟨fun s => WithDom (QqbarIsoAt s yPtr Py zy) dY,
          fun hE h => q_qqbarIsoAt_withDom_mono hE h,
          by unfold QqbarUnaryDomPre; simp only [h1, ↓reduceIte]; framecalc using hm,
          fun s Pr zr dR' R' m' h => ?_, fun s dR' R' m' h => ?_⟩
        · unfold QqbarUnaryDomPost QqbarUnaryDomRest at h; simp only [h1, ↓reduceIte] at h
          unfold QqbarBinDomPost QqbarBinDomRest; simp only [h1, h2, h3, ↓reduceIte]
          framecalc using h
        · unfold QqbarUnaryDomFail QqbarUnaryDomRest at h; simp only [h1, ↓reduceIte] at h
          unfold QqbarBinDomFail QqbarBinDomRest; simp only [h1, h2, h3, ↓reduceIte]
          framecalc using h

theorem q_binDom_to_unary_y {st : PoolState} {resPtr xPtr yPtr : BitVec 64} {Px Py : FmpzPoly}
    {zx zy : CComplex} {dRes dX dY : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (QqbarBinDomPre st resPtr xPtr yPtr Px Py zx zy dRes dX dY ⋆ R) m) :
    ∃ (dY' : BitVec 64 → Prop) (REx : PoolState → Mem 64 → Prop),
      (∀ {s1 s2 : PoolState} {m' : Mem 64}, s1.Extends s2 → REx s1 m' → REx s2 m') ∧
      (QqbarUnaryDomPre st resPtr yPtr Py zy dRes dY' ⋆ REx st ⋆ R) m ∧
      (∀ (s : PoolState) (Pr : FmpzPoly) (zr : CComplex) (dR' : BitVec 64 → Prop)
        (R' : Mem 64 → Prop) (m' : Mem 64),
        (QqbarUnaryDomPost s resPtr yPtr Py Pr zy zr dR' dY' ⋆ REx s ⋆ R') m' →
        (QqbarBinDomPost s resPtr xPtr yPtr Px Py Pr zx zy zr dR' dX dY ⋆ R') m') ∧
      (∀ (s : PoolState) (dR' : BitVec 64 → Prop) (R' : Mem 64 → Prop) (m' : Mem 64),
        (QqbarUnaryDomFail s resPtr yPtr Py zy dR' dY' ⋆ REx s ⋆ R') m' →
        (QqbarBinDomFail s resPtr xPtr yPtr Px Py zx zy dR' dX dY ⋆ R') m') := by
  unfold QqbarBinDomPre at hm
  by_cases h1 : resPtr = xPtr
  · subst h1; simp only [↓reduceIte] at hm
    by_cases h2 : resPtr = yPtr
    · subst h2; simp only [↓reduceIte] at hm
      obtain ⟨m1, m2, hu, hd, ⟨rfl, rfl, hm1⟩, hm2⟩ := sep_iff.mp hm
      have h0 : (WithDom (QqbarIsoAt st resPtr Px zx) dRes ⋆ R) m :=
        sep_iff.mpr ⟨m1, m2, hu, hd, hm1, hm2⟩
      refine ⟨dY, fun _ => emp, fun _ h => h,
        by unfold QqbarUnaryDomPre; simp only [↓reduceIte]; framecalc using h0,
        fun s Pr zr dR' R' m' h => ?_, fun s dR' R' m' h => ?_⟩
      · unfold QqbarUnaryDomPost QqbarUnaryDomRest at h; simp only [↓reduceIte] at h
        unfold QqbarBinDomPost QqbarBinDomRest; simp only [↓reduceIte]; framecalc using h
      · unfold QqbarUnaryDomFail QqbarUnaryDomRest at h; simp only [↓reduceIte] at h
        unfold QqbarBinDomFail QqbarBinDomRest; simp only [↓reduceIte]; framecalc using h
    · simp only [h2, ↓reduceIte] at hm
      have hS := withDom_mono_pred (P' := QqbarSlot resPtr) (fun _ h => qqbarIsoAt_to_slot h)
        (by framecalc using hm : (WithDom (QqbarIsoAt st resPtr Px zx) dRes ⋆ _) m)
      refine ⟨dY, fun _ => emp, fun _ h => h,
        by unfold QqbarUnaryDomPre; simp only [h2, ↓reduceIte]; framecalc using hS,
        fun s Pr zr dR' R' m' h => ?_, fun s dR' R' m' h => ?_⟩
      · unfold QqbarUnaryDomPost QqbarUnaryDomRest at h; simp only [h2, ↓reduceIte] at h
        unfold QqbarBinDomPost QqbarBinDomRest; simp only [h2, ↓reduceIte]; framecalc using h
      · unfold QqbarUnaryDomFail QqbarUnaryDomRest at h; simp only [h2, ↓reduceIte] at h
        unfold QqbarBinDomFail QqbarBinDomRest; simp only [h2, ↓reduceIte]; framecalc using h
  · simp only [h1, ↓reduceIte] at hm
    by_cases h2 : resPtr = yPtr
    · subst h2; simp only [↓reduceIte] at hm
      refine ⟨dY, fun s => WithDom (QqbarIsoAt s xPtr Px zx) dX,
        fun hE h => q_qqbarIsoAt_withDom_mono hE h,
        by unfold QqbarUnaryDomPre; simp only [↓reduceIte]; framecalc using hm,
        fun s Pr zr dR' R' m' h => ?_, fun s dR' R' m' h => ?_⟩
      · unfold QqbarUnaryDomPost QqbarUnaryDomRest at h; simp only [↓reduceIte] at h
        unfold QqbarBinDomPost QqbarBinDomRest; simp only [h1, ↓reduceIte]; framecalc using h
      · unfold QqbarUnaryDomFail QqbarUnaryDomRest at h; simp only [↓reduceIte] at h
        unfold QqbarBinDomFail QqbarBinDomRest; simp only [h1, ↓reduceIte]; framecalc using h
    · simp only [h2, ↓reduceIte] at hm
      by_cases h3 : xPtr = yPtr
      · subst h3; simp only [↓reduceIte] at hm
        obtain ⟨m1, m2, hu, hd, ⟨rfl, rfl, hm1⟩, hm2⟩ := sep_iff.mp hm
        have h0 : ((WithDom (QqbarSlot resPtr) dRes ⋆
            WithDom (QqbarIsoAt st xPtr Px zx) dX) ⋆ R) m :=
          sep_iff.mpr ⟨m1, m2, hu, hd, hm1, hm2⟩
        refine ⟨dX, fun _ => emp, fun _ h => h,
          by unfold QqbarUnaryDomPre; simp only [h1, ↓reduceIte]; framecalc using h0,
          fun s Pr zr dR' R' m' h => ?_, fun s dR' R' m' h => ?_⟩
        · unfold QqbarUnaryDomPost QqbarUnaryDomRest at h; simp only [h1, ↓reduceIte] at h
          unfold QqbarBinDomPost QqbarBinDomRest; simp only [h1, ↓reduceIte]; framecalc using h
        · unfold QqbarUnaryDomFail QqbarUnaryDomRest at h; simp only [h1, ↓reduceIte] at h
          unfold QqbarBinDomFail QqbarBinDomRest; simp only [h1, ↓reduceIte]; framecalc using h
      · simp only [h3, ↓reduceIte] at hm
        refine ⟨dY, fun s => WithDom (QqbarIsoAt s xPtr Px zx) dX,
          fun hE h => q_qqbarIsoAt_withDom_mono hE h,
          by unfold QqbarUnaryDomPre; simp only [h2, ↓reduceIte]; framecalc using hm,
          fun s Pr zr dR' R' m' h => ?_, fun s dR' R' m' h => ?_⟩
        · unfold QqbarUnaryDomPost QqbarUnaryDomRest at h; simp only [h2, ↓reduceIte] at h
          unfold QqbarBinDomPost QqbarBinDomRest; simp only [h1, h2, h3, ↓reduceIte]
          framecalc using h
        · unfold QqbarUnaryDomFail QqbarUnaryDomRest at h; simp only [h2, ↓reduceIte] at h
          unfold QqbarBinDomFail QqbarBinDomRest; simp only [h1, h2, h3, ↓reduceIte]
          framecalc using h

theorem q_bin_set_x_call {Γ : Env}
    {ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr xPtr yPtr : BitVec 64} {c0 : Nat}
    {st : PoolState} {ar : ArenaState} {Px Py : FmpzPoly} {zx zy : CComplex}
    {dRes dX dY : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hSet : Γ.Has "qqbar_set" qqbarSetFullSpec) (hwfSt : st.Wf) (hwfAr : ar.Wf)
    (hm : (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar s0 c0 ⋆
      QqbarBinDomPre st resPtr xPtr yPtr Px Py zx zy dRes dX dY ⋆ R) m)
    (hQ : ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (dRes' : BitVec 64 → Prop)
      (m' : Mem 64), (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' →
      ar.Conserves ar' dRes dRes' →
      (rc = 1#64 → ∀ Pr : FmpzPoly,
        (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar' s0 c0 ⋆
          QqbarBinDomPost st' resPtr xPtr yPtr Px Py Pr zx zy zx dRes' dX dY ⋆ R) m' →
            Q (1#64, ()) m') ∧
      (rc = 0#64 →
        (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar' s0 c0 ⋆
          QqbarBinDomFail st' resPtr xPtr yPtr Px Py zx zy dRes' dX dY ⋆ R) m' →
            Q (0#64, ()) m')) :
    wp Γ Q X (Expr.call (as := [i64, i64, i64]) (bs := [i64]) "qqbar_set"
      (Arg.var ctxPtr, Arg.var resPtr, Arg.var xPtr, ())
      fun p => Expr.ret (Arg.var p.fst, ())) m := by
  obtain ⟨REx, hMono, hmU, hPost, hFail⟩ := q_binDom_to_unary_x (by framecalc using hm :
    (QqbarBinDomPre st resPtr xPtr yPtr Px Py zx zy dRes dX dY ⋆ _) m)
  refine wp_call_spec hSet ?_; dsimp only [vals, Arg.val]
  refine ⟨polyPtr, arbPtr, poolPtr, arenaPtr, s0, c0, st, ar, Px, zx, dRes, dX, REx st ⋆ R,
    hwfSt, hwfAr, by framecalc using hmU,
    fun rc st' ar' dRes' m' h01 hwf' hExt' hwfAr' hExtAr' hCons' =>
      ⟨fun h1 hm' => ?_, fun h0 hm' => ?_⟩⟩
  · subst h1
    have hE := sep_mono (P' := REx st') (fun _ h => hMono hExt' h)
      (by framecalc using hm' : (REx st ⋆ _) m')
    exact (hQ 1#64 st' ar' dRes' m' h01 hwf' hExt' hwfAr' hExtAr' hCons').1 rfl Px (by
      have := hPost st' Px zx dRes'
        (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar' s0 c0 ⋆ R) m'
        (by framecalc using hE)
      framecalc using this)
  · subst h0
    have hE := sep_mono (P' := REx st') (fun _ h => hMono hExt' h)
      (by framecalc using hm' : (REx st ⋆ _) m')
    exact (hQ 0#64 st' ar' dRes' m' h01 hwf' hExt' hwfAr' hExtAr' hCons').2 rfl (by
      have := hFail st' dRes'
        (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar' s0 c0 ⋆ R) m'
        (by framecalc using hE)
      framecalc using this)

theorem q_bin_set_y_call {Γ : Env}
    {ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr xPtr yPtr : BitVec 64} {c0 : Nat}
    {st : PoolState} {ar : ArenaState} {Px Py : FmpzPoly} {zx zy : CComplex}
    {dRes dX dY : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hSet : Γ.Has "qqbar_set" qqbarSetFullSpec) (hwfSt : st.Wf) (hwfAr : ar.Wf)
    (hm : (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar s0 c0 ⋆
      QqbarBinDomPre st resPtr xPtr yPtr Px Py zx zy dRes dX dY ⋆ R) m)
    (hQ : ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (dRes' : BitVec 64 → Prop)
      (m' : Mem 64), (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' →
      ar.Conserves ar' dRes dRes' →
      (rc = 1#64 → ∀ Pr : FmpzPoly,
        (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar' s0 c0 ⋆
          QqbarBinDomPost st' resPtr xPtr yPtr Px Py Pr zx zy zy dRes' dX dY ⋆ R) m' →
            Q (1#64, ()) m') ∧
      (rc = 0#64 →
        (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar' s0 c0 ⋆
          QqbarBinDomFail st' resPtr xPtr yPtr Px Py zx zy dRes' dX dY ⋆ R) m' →
            Q (0#64, ()) m')) :
    wp Γ Q X (Expr.call (as := [i64, i64, i64]) (bs := [i64]) "qqbar_set"
      (Arg.var ctxPtr, Arg.var resPtr, Arg.var yPtr, ())
      fun p => Expr.ret (Arg.var p.fst, ())) m := by
  obtain ⟨dY', REx, hMono, hmU, hPost, hFail⟩ := q_binDom_to_unary_y (by framecalc using hm :
    (QqbarBinDomPre st resPtr xPtr yPtr Px Py zx zy dRes dX dY ⋆ _) m)
  refine wp_call_spec hSet ?_; dsimp only [vals, Arg.val]
  refine ⟨polyPtr, arbPtr, poolPtr, arenaPtr, s0, c0, st, ar, Py, zy, dRes, dY', REx st ⋆ R,
    hwfSt, hwfAr, by framecalc using hmU,
    fun rc st' ar' dRes' m' h01 hwf' hExt' hwfAr' hExtAr' hCons' =>
      ⟨fun h1 hm' => ?_, fun h0 hm' => ?_⟩⟩
  · subst h1
    have hE := sep_mono (P' := REx st') (fun _ h => hMono hExt' h)
      (by framecalc using hm' : (REx st ⋆ _) m')
    exact (hQ 1#64 st' ar' dRes' m' h01 hwf' hExt' hwfAr' hExtAr' hCons').1 rfl Py (by
      have := hPost st' Py zy dRes'
        (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar' s0 c0 ⋆ R) m'
        (by framecalc using hE)
      framecalc using this)
  · subst h0
    have hE := sep_mono (P' := REx st') (fun _ h => hMono hExt' h)
      (by framecalc using hm' : (REx st ⋆ _) m')
    exact (hQ 0#64 st' ar' dRes' m' h01 hwf' hExt' hwfAr' hExtAr' hCons').2 rfl (by
      have := hFail st' dRes'
        (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar' s0 c0 ⋆ R) m'
        (by framecalc using hE)
      framecalc using this)

theorem q_binDom_extract_x {st : PoolState} {resPtr xPtr yPtr : BitVec 64} {Px Py : FmpzPoly}
    {zx zy : CComplex} {dRes dX dY : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (QqbarBinDomPre st resPtr xPtr yPtr Px Py zx zy dRes dX dY ⋆ R) m) :
    ∃ (d0 : BitVec 64 → Prop) (RF : PoolState → Mem 64 → Prop),
      (∀ {s1 s2 : PoolState} {m' : Mem 64}, s1.Extends s2 → RF s1 m' → RF s2 m') ∧
      (WithDom (QqbarIsoAt st xPtr Px zx) d0 ⋆ RF st ⋆ R) m ∧
      (∀ (s : PoolState) (R' : Mem 64 → Prop) (m' : Mem 64),
        (WithDom (QqbarIsoAt s xPtr Px zx) d0 ⋆ RF s ⋆ R') m' →
        (QqbarBinDomPre s resPtr xPtr yPtr Px Py zx zy dRes dX dY ⋆ R') m') := by
  unfold QqbarBinDomPre at hm ⊢
  by_cases h1 : resPtr = xPtr
  · subst h1; simp only [↓reduceIte] at hm ⊢
    by_cases h2 : resPtr = yPtr
    · subst h2; simp only [↓reduceIte] at hm ⊢
      obtain ⟨m1, m2, hu, hd, ⟨hP, hz, hm1⟩, hm2⟩ := sep_iff.mp hm
      have h0 : (WithDom (QqbarIsoAt st resPtr Px zx) dRes ⋆ R) m :=
        sep_iff.mpr ⟨m1, m2, hu, hd, hm1, hm2⟩
      refine ⟨dRes, fun _ => emp, fun _ h => h, by dsimp only; framecalc using h0,
        fun s R' m' h' => ?_⟩
      dsimp only at h'
      obtain ⟨a, b, hua, hda, ha, hb⟩ := sep_iff.mp (by framecalc using h' :
        (WithDom (QqbarIsoAt s resPtr Px zx) dRes ⋆ R') m')
      exact sep_iff.mpr ⟨a, b, hua, hda, ⟨hP, hz, ha⟩, hb⟩
    · simp only [h2, ↓reduceIte] at hm ⊢
      exact ⟨dRes, fun s => WithDom (QqbarIsoAt s yPtr Py zy) dY,
        fun hE h => q_qqbarIsoAt_withDom_mono hE h,
        by dsimp only; framecalc using hm,
        fun s R' m' h' => by dsimp only at h'; framecalc using h'⟩
  · simp only [h1, ↓reduceIte] at hm ⊢
    by_cases h2 : resPtr = yPtr
    · subst h2; simp only [↓reduceIte] at hm ⊢
      exact ⟨dX, fun s => WithDom (QqbarIsoAt s resPtr Py zy) dRes,
        fun hE h => q_qqbarIsoAt_withDom_mono hE h,
        by dsimp only; framecalc using hm,
        fun s R' m' h' => by dsimp only at h'; framecalc using h'⟩
    · simp only [h2, ↓reduceIte] at hm ⊢
      by_cases h3 : xPtr = yPtr
      · subst h3; simp only [↓reduceIte] at hm ⊢
        obtain ⟨m1, m2, hu, hd, ⟨hP, hz, hm1⟩, hm2⟩ := sep_iff.mp hm
        have h0 : ((WithDom (QqbarSlot resPtr) dRes ⋆
            WithDom (QqbarIsoAt st xPtr Px zx) dX) ⋆ R) m :=
          sep_iff.mpr ⟨m1, m2, hu, hd, hm1, hm2⟩
        refine ⟨dX, fun _ => WithDom (QqbarSlot resPtr) dRes, fun _ h => h,
          by dsimp only; framecalc using h0, fun s R' m' h' => ?_⟩
        dsimp only at h'
        obtain ⟨a, b, hua, hda, ha, hb⟩ := sep_iff.mp (by framecalc using h' :
          ((WithDom (QqbarSlot resPtr) dRes ⋆ WithDom (QqbarIsoAt s xPtr Px zx) dX) ⋆ R') m')
        exact sep_iff.mpr ⟨a, b, hua, hda, ⟨hP, hz, ha⟩, hb⟩
      · simp only [h3, ↓reduceIte] at hm ⊢
        refine ⟨dX, fun s => WithDom (QqbarSlot resPtr) dRes ⋆
            WithDom (QqbarIsoAt s yPtr Py zy) dY, fun {s1 s2 m'} hE h => ?_,
          by dsimp only; framecalc using hm,
          fun s R' m' h' => by dsimp only at h'; framecalc using h'⟩
        dsimp only at h ⊢
        have h' := sep_mono (P' := WithDom (QqbarIsoAt s2 yPtr Py zy) dY)
          (fun _ hx => q_qqbarIsoAt_withDom_mono hE hx)
          (by framecalc using h : (WithDom (QqbarIsoAt s1 yPtr Py zy) dY ⋆ _) m')
        framecalc using h'

theorem q_binDom_extract_y {st : PoolState} {resPtr xPtr yPtr : BitVec 64} {Px Py : FmpzPoly}
    {zx zy : CComplex} {dRes dX dY : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (QqbarBinDomPre st resPtr xPtr yPtr Px Py zx zy dRes dX dY ⋆ R) m) :
    ∃ (d0 : BitVec 64 → Prop) (RF : PoolState → Mem 64 → Prop),
      (∀ {s1 s2 : PoolState} {m' : Mem 64}, s1.Extends s2 → RF s1 m' → RF s2 m') ∧
      (WithDom (QqbarIsoAt st yPtr Py zy) d0 ⋆ RF st ⋆ R) m ∧
      (∀ (s : PoolState) (R' : Mem 64 → Prop) (m' : Mem 64),
        (WithDom (QqbarIsoAt s yPtr Py zy) d0 ⋆ RF s ⋆ R') m' →
        (QqbarBinDomPre s resPtr xPtr yPtr Px Py zx zy dRes dX dY ⋆ R') m') := by
  unfold QqbarBinDomPre at hm ⊢
  by_cases h1 : resPtr = xPtr
  · subst h1; simp only [↓reduceIte] at hm ⊢
    by_cases h2 : resPtr = yPtr
    · subst h2; simp only [↓reduceIte] at hm ⊢
      obtain ⟨m1, m2, hu, hd, ⟨rfl, rfl, hm1⟩, hm2⟩ := sep_iff.mp hm
      have h0 : (WithDom (QqbarIsoAt st resPtr Px zx) dRes ⋆ R) m :=
        sep_iff.mpr ⟨m1, m2, hu, hd, hm1, hm2⟩
      refine ⟨dRes, fun _ => emp, fun _ h => h, by dsimp only; framecalc using h0,
        fun s R' m' h' => ?_⟩
      dsimp only at h'
      obtain ⟨a, b, hua, hda, ha, hb⟩ := sep_iff.mp (by framecalc using h' :
        (WithDom (QqbarIsoAt s resPtr Px zx) dRes ⋆ R') m')
      exact sep_iff.mpr ⟨a, b, hua, hda, ⟨rfl, rfl, ha⟩, hb⟩
    · simp only [h2, ↓reduceIte] at hm ⊢
      exact ⟨dY, fun s => WithDom (QqbarIsoAt s resPtr Px zx) dRes,
        fun hE h => q_qqbarIsoAt_withDom_mono hE h,
        by dsimp only; framecalc using hm,
        fun s R' m' h' => by dsimp only at h'; framecalc using h'⟩
  · simp only [h1, ↓reduceIte] at hm ⊢
    by_cases h2 : resPtr = yPtr
    · subst h2; simp only [↓reduceIte] at hm ⊢
      exact ⟨dRes, fun s => WithDom (QqbarIsoAt s xPtr Px zx) dX,
        fun hE h => q_qqbarIsoAt_withDom_mono hE h,
        by dsimp only; framecalc using hm,
        fun s R' m' h' => by dsimp only at h'; framecalc using h'⟩
    · simp only [h2, ↓reduceIte] at hm ⊢
      by_cases h3 : xPtr = yPtr
      · subst h3; simp only [↓reduceIte] at hm ⊢
        obtain ⟨m1, m2, hu, hd, ⟨rfl, rfl, hm1⟩, hm2⟩ := sep_iff.mp hm
        have h0 : ((WithDom (QqbarSlot resPtr) dRes ⋆
            WithDom (QqbarIsoAt st xPtr Px zx) dX) ⋆ R) m :=
          sep_iff.mpr ⟨m1, m2, hu, hd, hm1, hm2⟩
        refine ⟨dX, fun _ => WithDom (QqbarSlot resPtr) dRes, fun _ h => h,
          by dsimp only; framecalc using h0, fun s R' m' h' => ?_⟩
        dsimp only at h'
        obtain ⟨a, b, hua, hda, ha, hb⟩ := sep_iff.mp (by framecalc using h' :
          ((WithDom (QqbarSlot resPtr) dRes ⋆ WithDom (QqbarIsoAt s xPtr Px zx) dX) ⋆ R') m')
        exact sep_iff.mpr ⟨a, b, hua, hda, ⟨rfl, rfl, ha⟩, hb⟩
      · simp only [h3, ↓reduceIte] at hm ⊢
        refine ⟨dY, fun s => WithDom (QqbarSlot resPtr) dRes ⋆
            WithDom (QqbarIsoAt s xPtr Px zx) dX, fun {s1 s2 m'} hE h => ?_,
          by dsimp only; framecalc using hm,
          fun s R' m' h' => by dsimp only at h'; framecalc using h'⟩
        dsimp only at h ⊢
        have h' := sep_mono (P' := WithDom (QqbarIsoAt s2 xPtr Px zx) dX)
          (fun _ hx => q_qqbarIsoAt_withDom_mono hE hx)
          (by framecalc using h : (WithDom (QqbarIsoAt s1 xPtr Px zx) dX ⋆ _) m')
        framecalc using h'

theorem q_bin_get_fmpq_x {rs : List Ty} {Γ : Env}
    {ctxPtr polyPtr arbPtr poolPtr arenaPtr scrPtr resPtr xPtr yPtr rPtr : BitVec 64}
    {scrCap : Nat} {st : PoolState} {ar : ArenaState} {Px Py : FmpzPoly} {zx zy : CComplex}
    {dRes dX dY : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post rs} {X : XPost} {k : Tup Val [i64] → Expr Val Cont rs}
    (hGetQ : Γ.Has "qqbar_get_fmpq" qqbarGetFmpqFullSpec) (hwfSt : st.Wf) (hwfAr : ar.Wf)
    (hm : (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar scrPtr scrCap ⋆
      BigRat.Slot rPtr ⋆ QqbarBinDomPre st resPtr xPtr yPtr Px Py zx zy dRes dX dY ⋆ R) m)
    (hK : ∀ (rc : BitVec 64) (st' : PoolState) (m' : Mem 64), (rc = 0#64 ∨ rc = 1#64) →
      st'.Wf → st.Extends st' →
      (rc = 1#64 → ∀ qx : Rat, zx = (CReal.ofRat qx, 0) →
        (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar scrPtr scrCap ⋆
         BigRat.AtRat st' rPtr qx ⋆
         QqbarBinDomPre st' resPtr xPtr yPtr Px Py zx zy dRes dX dY ⋆ R) m' →
        wp Γ Q X (k (1#64, ())) m') ∧
      (rc = 0#64 →
        (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar scrPtr scrCap ⋆
         BigRat.Slot rPtr ⋆
         QqbarBinDomPre st' resPtr xPtr yPtr Px Py zx zy dRes dX dY ⋆ R) m' →
        wp Γ Q X (k (0#64, ())) m')) :
    wp Γ Q X (Expr.call (as := [i64, i64, i64]) (bs := [i64]) "qqbar_get_fmpq"
      (Arg.var ctxPtr, Arg.var rPtr, Arg.var xPtr, ()) k) m := by
  obtain ⟨d0, RF, hMono, hm0, hPack⟩ := q_binDom_extract_x (by framecalc using hm :
    (QqbarBinDomPre st resPtr xPtr yPtr Px Py zx zy dRes dX dY ⋆ _) m)
  refine wp_call_spec hGetQ ?_; dsimp only [vals, Arg.val]
  refine ⟨polyPtr, arbPtr, poolPtr, arenaPtr, scrPtr, scrCap, st, ar, Px, zx, d0, RF st ⋆ R,
    hwfSt, hwfAr, by framecalc using hm0, fun rc st' m' h01 hwf' hExt =>
      ⟨fun h1 qx hqx hm' => ?_, fun h0 hm' => ?_⟩⟩
  · subst h1
    have hE := sep_mono (P' := RF st') (fun _ h => hMono hExt h)
      (by framecalc using hm' : (RF st ⋆ _) m')
    exact (hK 1#64 st' m' h01 hwf' hExt).1 rfl qx hqx (by
      have := hPack st' (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar scrPtr scrCap ⋆
        BigRat.AtRat st' rPtr qx ⋆ R) m' (by framecalc using hE)
      framecalc using this)
  · subst h0
    have hE := sep_mono (P' := RF st') (fun _ h => hMono hExt h)
      (by framecalc using hm' : (RF st ⋆ _) m')
    exact (hK 0#64 st' m' h01 hwf' hExt).2 rfl (by
      have := hPack st' (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar scrPtr scrCap ⋆
        BigRat.Slot rPtr ⋆ R) m' (by framecalc using hE)
      framecalc using this)

theorem q_bin_get_fmpq_y {rs : List Ty} {Γ : Env}
    {ctxPtr polyPtr arbPtr poolPtr arenaPtr scrPtr resPtr xPtr yPtr rPtr : BitVec 64}
    {scrCap : Nat} {st : PoolState} {ar : ArenaState} {Px Py : FmpzPoly} {zx zy : CComplex}
    {dRes dX dY : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post rs} {X : XPost} {k : Tup Val [i64] → Expr Val Cont rs}
    (hGetQ : Γ.Has "qqbar_get_fmpq" qqbarGetFmpqFullSpec) (hwfSt : st.Wf) (hwfAr : ar.Wf)
    (hm : (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar scrPtr scrCap ⋆
      BigRat.Slot rPtr ⋆ QqbarBinDomPre st resPtr xPtr yPtr Px Py zx zy dRes dX dY ⋆ R) m)
    (hK : ∀ (rc : BitVec 64) (st' : PoolState) (m' : Mem 64), (rc = 0#64 ∨ rc = 1#64) →
      st'.Wf → st.Extends st' →
      (rc = 1#64 → ∀ qy : Rat, zy = (CReal.ofRat qy, 0) →
        (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar scrPtr scrCap ⋆
         BigRat.AtRat st' rPtr qy ⋆
         QqbarBinDomPre st' resPtr xPtr yPtr Px Py zx zy dRes dX dY ⋆ R) m' →
        wp Γ Q X (k (1#64, ())) m') ∧
      (rc = 0#64 →
        (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar scrPtr scrCap ⋆
         BigRat.Slot rPtr ⋆
         QqbarBinDomPre st' resPtr xPtr yPtr Px Py zx zy dRes dX dY ⋆ R) m' →
        wp Γ Q X (k (0#64, ())) m')) :
    wp Γ Q X (Expr.call (as := [i64, i64, i64]) (bs := [i64]) "qqbar_get_fmpq"
      (Arg.var ctxPtr, Arg.var rPtr, Arg.var yPtr, ()) k) m := by
  obtain ⟨d0, RF, hMono, hm0, hPack⟩ := q_binDom_extract_y (by framecalc using hm :
    (QqbarBinDomPre st resPtr xPtr yPtr Px Py zx zy dRes dX dY ⋆ _) m)
  refine wp_call_spec hGetQ ?_; dsimp only [vals, Arg.val]
  refine ⟨polyPtr, arbPtr, poolPtr, arenaPtr, scrPtr, scrCap, st, ar, Py, zy, d0, RF st ⋆ R,
    hwfSt, hwfAr, by framecalc using hm0, fun rc st' m' h01 hwf' hExt =>
      ⟨fun h1 qy hqy hm' => ?_, fun h0 hm' => ?_⟩⟩
  · subst h1
    have hE := sep_mono (P' := RF st') (fun _ h => hMono hExt h)
      (by framecalc using hm' : (RF st ⋆ _) m')
    exact (hK 1#64 st' m' h01 hwf' hExt).1 rfl qy hqy (by
      have := hPack st' (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar scrPtr scrCap ⋆
        BigRat.AtRat st' rPtr qy ⋆ R) m' (by framecalc using hE)
      framecalc using this)
  · subst h0
    have hE := sep_mono (P' := RF st') (fun _ h => hMono hExt h)
      (by framecalc using hm' : (RF st ⋆ _) m')
    exact (hK 0#64 st' m' h01 hwf' hExt).2 rfl (by
      have := hPack st' (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar scrPtr scrCap ⋆
        BigRat.Slot rPtr ⋆ R) m' (by framecalc using hE)
      framecalc using this)

/-! ## 65. `qqbar_add_wp` -/

theorem qqbar_add_wp (Γ : Env)
    (hIsZero : Γ.Has "qqbar_is_zero" qqbarIsZeroSpec)
    (hSet : Γ.Has "qqbar_set" qqbarSetFullSpec)
    (hBinop : Γ.Has "qqbar_binop" qqbarBinopTagSpec) :
    ∀ xs m Q X, qqbarAddFullSpec xs m Q X → Func.wp Γ qqbar_add.body xs m Q X := by
  rintro ⟨ctxPtr, resPtr, xPtr, yPtr, ⟨⟩⟩ m Q X
    ⟨polyPtr, arbPtr, poolPtr, arenaPtr, s0, c0, st, ar, Px, Py, zx, zy, dRes, dX, dY, R,
     hwfSt, hwfAr, _, hm, hQ⟩
  dsimp only [Func.wp, qqbar_add, qqbar_add_body]
  obtain ⟨Rx, hmIx⟩ := q_binDom_x_iso (by framecalc using hm :
    (QqbarBinDomPre st resPtr xPtr yPtr Px Py zx zy dRes dX dY ⋆ _) m)
  refine wp_call_spec hIsZero ?_; dsimp only [vals, Arg.val]
  refine ⟨st, Px, zx, Rx, hmIx, fun rcX h01X hX1 => ?_⟩
  dsimp only; fbranch hxNz hx0
  · have hzx0 : zx = (0, 0) := hX1 (h01X.resolve_left hxNz)
    have hadd : CComplex.cAdd zx zy = zy := by
      rw [hzx0]; unfold CComplex.cAdd; dsimp only; exact Prod.ext (by grind) (by grind)
    rw [hadd] at hQ; exact q_bin_set_y_call hSet hwfSt hwfAr hm hQ
  obtain ⟨Ry, hmIy⟩ := q_binDom_y_iso (by framecalc using hm :
    (QqbarBinDomPre st resPtr xPtr yPtr Px Py zx zy dRes dX dY ⋆ _) m)
  refine wp_call_spec hIsZero ?_; dsimp only [vals, Arg.val]
  refine ⟨st, Py, zy, Ry, hmIy, fun rcY h01Y hY1 => ?_⟩
  dsimp only; fbranch hyNz hy0
  · have hzy0 : zy = (0, 0) := hY1 (h01Y.resolve_left hyNz)
    have hadd : CComplex.cAdd zx zy = zx := by
      rw [hzy0]; unfold CComplex.cAdd; dsimp only; exact Prod.ext (by grind) (by grind)
    rw [hadd] at hQ; exact q_bin_set_x_call hSet hwfSt hwfAr hm hQ
  refine wp_call_spec hBinop ?_; dsimp only [vals, Arg.val]
  exact ⟨polyPtr, arbPtr, poolPtr, arenaPtr, s0, c0, st, ar, Px, Py, zx, zy, dRes, dX, dY, R,
    hwfSt, hwfAr, hm, fun rc st' ar' dRes' m' h01 hwf' hExt' hwfAr' hExtAr' hCons' =>
      ⟨fun h1 Pr hm' => (hQ rc st' ar' dRes' m' h01 hwf' hExt' hwfAr' hExtAr' hCons').1 h1 Pr
        (by simpa using hm'),
       fun h0 hm' => (hQ rc st' ar' dRes' m' h01 hwf' hExt' hwfAr' hExtAr' hCons').2 h0 hm'⟩⟩

/-! ## 66. `qqbar_mul_wp` -/

theorem qqbar_mul_wp (Γ : Env)
    (hIsZero : Γ.Has "qqbar_is_zero" qqbarIsZeroSpec)
    (hZero : Γ.Has "qqbar_zero" (qqbarConstFullSpec (0, 0)))
    (hIsOne : Γ.Has "qqbar_is_one" qqbarIsOneSpec)
    (hSet : Γ.Has "qqbar_set" qqbarSetFullSpec)
    (hPowUi : Γ.Has "qqbar_pow_ui" qqbarPowUiFullSpec)
    (hBinop : Γ.Has "qqbar_binop" qqbarBinopTagSpec) :
    ∀ xs m Q X, qqbarMulFullSpec xs m Q X → Func.wp Γ qqbar_mul.body xs m Q X := by
  rintro ⟨ctxPtr, resPtr, xPtr, yPtr, ⟨⟩⟩ m Q X
    ⟨polyPtr, arbPtr, poolPtr, arenaPtr, s0, c0, st, ar, Px, Py, zx, zy, dRes, dX, dY, R,
     hwfSt, hwfAr, _, hm, hQ⟩
  dsimp only [Func.wp, qqbar_mul, qqbar_mul_body]
  refine wp_join0 (fun mZ => m = mZ ∧ (zx = (0, 0) ∨ zy = (0, 0)))
    (fun _ mZ ⟨hmEq, hz0⟩ => by
      subst hmEq
      have hmul : CComplex.cMul zx zy = (0, 0) := by
        rcases hz0 with rfl | rfl <;>
          (unfold CComplex.cMul; dsimp only; exact Prod.ext (by grind) (by grind))
      rw [hmul] at hQ; exact q_bin_const_call hZero hwfSt hwfAr hm hQ)
    (fun _ hGoZero => ?_)
  obtain ⟨Rx, hmIx⟩ := q_binDom_x_iso (by framecalc using hm :
    (QqbarBinDomPre st resPtr xPtr yPtr Px Py zx zy dRes dX dY ⋆ _) m)
  refine wp_call_spec hIsZero ?_; dsimp only [vals, Arg.val]
  refine ⟨st, Px, zx, Rx, hmIx, fun rcX h01X hX1 => ?_⟩
  dsimp only; fbranch hxNz hx0
  · exact hGoZero m ⟨rfl, Or.inl (hX1 (h01X.resolve_left hxNz))⟩
  obtain ⟨Ry, hmIy⟩ := q_binDom_y_iso (by framecalc using hm :
    (QqbarBinDomPre st resPtr xPtr yPtr Px Py zx zy dRes dX dY ⋆ _) m)
  refine wp_call_spec hIsZero ?_; dsimp only [vals, Arg.val]
  refine ⟨st, Py, zy, Ry, hmIy, fun rcY h01Y hY1 => ?_⟩
  dsimp only; fbranch hyNz hy0
  · exact hGoZero m ⟨rfl, Or.inr (hY1 (h01Y.resolve_left hyNz))⟩
  refine wp_call_spec hIsOne ?_; dsimp only [vals, Arg.val]
  refine ⟨st, Px, zx, Rx, hmIx, fun rcX1 h01X1 hXOne => ?_⟩
  dsimp only; fbranch hx1Nz hx10
  · have hzx1 : zx = (1, 0) := hXOne (h01X1.resolve_left hx1Nz)
    have hmul : CComplex.cMul zx zy = zy := by
      rw [hzx1]; unfold CComplex.cMul; dsimp only; exact Prod.ext (by grind) (by grind)
    rw [hmul] at hQ; exact q_bin_set_y_call hSet hwfSt hwfAr hm hQ
  refine wp_call_spec hIsOne ?_; dsimp only [vals, Arg.val]
  refine ⟨st, Py, zy, Ry, hmIy, fun rcY1 h01Y1 hYOne => ?_⟩
  dsimp only; fbranch hy1Nz hy10
  · have hzy1 : zy = (1, 0) := hYOne (h01Y1.resolve_left hy1Nz)
    have hmul : CComplex.cMul zx zy = zx := by
      rw [hzy1]; unfold CComplex.cMul; dsimp only; exact Prod.ext (by grind) (by grind)
    rw [hmul] at hQ; exact q_bin_set_x_call hSet hwfSt hwfAr hm hQ
  fbranch hxyEq hxyNe
  · subst hxyEq
    obtain ⟨hPeq, hzeq⟩ := q_binDom_eq_xy (by framecalc using hm :
      (QqbarBinDomPre st resPtr xPtr xPtr Px Py zx zy dRes dX dY ⋆ _) m)
    have hpow2 : cComplexPow zx 2 = CComplex.cMul zx zy := by
      change CComplex.cMul (cComplexPow zx 1) zx = CComplex.cMul zx zy
      rw [q_cComplexPow_one, hzeq]
    obtain ⟨REx, hMono, hmU, hPost, hFail⟩ := q_binDom_to_unary_x (by framecalc using hm :
      (QqbarBinDomPre st resPtr xPtr xPtr Px Py zx zy dRes dX dY ⋆ _) m)
    refine wp_call_spec hPowUi ?_; dsimp only [vals, Arg.val]
    refine ⟨polyPtr, arbPtr, poolPtr, arenaPtr, s0, c0, st, ar, Px, zx, dRes, dX, REx st ⋆ R,
      hwfSt, hwfAr, by framecalc using hmU,
      fun rc st' ar' dRes' m' h01 hwf' hExt' hwfAr' hExtAr' hCons' =>
        ⟨fun h1 Pr hm' => ?_, fun h0 hm' => ?_⟩⟩
    · subst h1; rw [show BitVec.toNat (2 : BitVec 64) = 2 from rfl, hpow2] at hm'
      have hE := sep_mono (P' := REx st') (fun _ h => hMono hExt' h)
        (by framecalc using hm' : (REx st ⋆ _) m')
      exact (hQ 1#64 st' ar' dRes' m' h01 hwf' hExt' hwfAr' hExtAr' hCons').1 rfl Pr (by
        have := hPost st' Pr (CComplex.cMul zx zy) dRes'
          (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar' s0 c0 ⋆ R) m'
          (by framecalc using hE)
        framecalc using this)
    · subst h0
      have hE := sep_mono (P' := REx st') (fun _ h => hMono hExt' h)
        (by framecalc using hm' : (REx st ⋆ _) m')
      exact (hQ 0#64 st' ar' dRes' m' h01 hwf' hExt' hwfAr' hExtAr' hCons').2 rfl (by
        have := hFail st' dRes'
          (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar' s0 c0 ⋆ R) m'
          (by framecalc using hE)
        framecalc using this)
  refine wp_call_spec hBinop ?_; dsimp only [vals, Arg.val]
  exact ⟨polyPtr, arbPtr, poolPtr, arenaPtr, s0, c0, st, ar, Px, Py, zx, zy, dRes, dX, dY, R,
    hwfSt, hwfAr, hm, fun rc st' ar' dRes' m' h01 hwf' hExt' hwfAr' hExtAr' hCons' =>
      ⟨fun h1 Pr hm' => (hQ rc st' ar' dRes' m' h01 hwf' hExt' hwfAr' hExtAr' hCons').1 h1 Pr
        (by simpa [show (1#64 : BitVec 64) ≠ 0#64 by decide] using hm'),
       fun h0 hm' => (hQ rc st' ar' dRes' m' h01 hwf' hExt' hwfAr' hExtAr' hCons').2 h0 hm'⟩⟩

/-! ## 68. `qqbar_sub_wp` -/

theorem qqbar_sub_wp (Γ : Env)
    (hZero : Γ.Has "qqbar_zero" (qqbarConstFullSpec (0, 0)))
    (hIsZero : Γ.Has "qqbar_is_zero" qqbarIsZeroSpec)
    (hSet : Γ.Has "qqbar_set" qqbarSetFullSpec)
    (hNeg : Γ.Has "qqbar_neg" qqbarNegFullSpec)
    (hDerived : Γ.Has "qqbar_derived_binop" qqbarDerivedBinopSpec) :
    ∀ xs m Q X, qqbarSubFullSpec xs m Q X → Func.wp Γ qqbar_sub.body xs m Q X := by
  rintro ⟨ctxPtr, resPtr, xPtr, yPtr, ⟨⟩⟩ m Q X
    ⟨polyPtr, arbPtr, poolPtr, arenaPtr, s0, c0, st, ar, Px, Py, zx, zy, dRes, dX, dY, R,
     hwfSt, hwfAr, _, hm, hQ⟩
  dsimp only [Func.wp, qqbar_sub, qqbar_sub_body]
  fbranch hxyEq hxyNe
  · subst hxyEq
    obtain ⟨_, hzeq⟩ := q_binDom_eq_xy (by framecalc using hm :
      (QqbarBinDomPre st resPtr xPtr xPtr Px Py zx zy dRes dX dY ⋆ _) m)
    have hsub : CComplex.cSub zx zy = (0, 0) := by
      rw [hzeq]; unfold CComplex.cSub; exact Prod.ext (by grind) (by grind)
    rw [hsub] at hQ; exact q_bin_const_call hZero hwfSt hwfAr hm hQ
  obtain ⟨Ry, hmIy⟩ := q_binDom_y_iso (by framecalc using hm :
    (QqbarBinDomPre st resPtr xPtr yPtr Px Py zx zy dRes dX dY ⋆ _) m)
  refine wp_call_spec hIsZero ?_; dsimp only [vals, Arg.val]
  refine ⟨st, Py, zy, Ry, hmIy, fun rcY h01Y hY1 => ?_⟩
  dsimp only; fbranch hyNz hy0
  · have hzy0 : zy = (0, 0) := hY1 (h01Y.resolve_left hyNz)
    have hsub : CComplex.cSub zx zy = zx := by
      rw [hzy0]; unfold CComplex.cSub; dsimp only; exact Prod.ext (by grind) (by grind)
    rw [hsub] at hQ; exact q_bin_set_x_call hSet hwfSt hwfAr hm hQ
  obtain ⟨Rx, hmIx⟩ := q_binDom_x_iso (by framecalc using hm :
    (QqbarBinDomPre st resPtr xPtr yPtr Px Py zx zy dRes dX dY ⋆ _) m)
  refine wp_call_spec hIsZero ?_; dsimp only [vals, Arg.val]
  refine ⟨st, Px, zx, Rx, hmIx, fun rcX h01X hX1 => ?_⟩
  dsimp only; fbranch hxNz hx0
  · have hzx0 : zx = (0, 0) := hX1 (h01X.resolve_left hxNz)
    have hsub : CComplex.cSub zx zy = (-zy.1, -zy.2) := by
      rw [hzx0]; unfold CComplex.cSub; exact Prod.ext (by grind) (by grind)
    rw [hsub] at hQ
    obtain ⟨dY', REx, hMono, hmU, hPost, hFail⟩ := q_binDom_to_unary_y (by framecalc using hm :
      (QqbarBinDomPre st resPtr xPtr yPtr Px Py zx zy dRes dX dY ⋆ _) m)
    refine wp_call_spec hNeg ?_; dsimp only [vals, Arg.val]
    refine ⟨polyPtr, arbPtr, poolPtr, arenaPtr, s0, c0, st, ar, Py, zy, dRes, dY', REx st ⋆ R,
      hwfSt, hwfAr, trivial, by framecalc using hmU,
      fun rc st' ar' dRes' m' h01 hwf' hExt' hwfAr' hExtAr' hCons' =>
        ⟨fun h1 Pr hm' => ?_, fun h0 hm' => ?_⟩⟩
    · subst h1
      have hE := sep_mono (P' := REx st') (fun _ h => hMono hExt' h)
        (by framecalc using hm' : (REx st ⋆ _) m')
      exact (hQ 1#64 st' ar' dRes' m' h01 hwf' hExt' hwfAr' hExtAr' hCons').1 rfl Pr (by
        have := hPost st' Pr (-zy.1, -zy.2) dRes'
          (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar' s0 c0 ⋆ R) m'
          (by framecalc using hE)
        framecalc using this)
    · subst h0
      have hE := sep_mono (P' := REx st') (fun _ h => hMono hExt' h)
        (by framecalc using hm' : (REx st ⋆ _) m')
      exact (hQ 0#64 st' ar' dRes' m' h01 hwf' hExt' hwfAr' hExtAr' hCons').2 rfl (by
        have := hFail st' dRes'
          (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar' s0 c0 ⋆ R) m'
          (by framecalc using hE)
        framecalc using this)
  refine wp_call_spec hDerived ?_; dsimp only [vals, Arg.val]
  exact ⟨polyPtr, arbPtr, poolPtr, arenaPtr, s0, c0, st, ar, Px, Py, zx, zy, dRes, dX, dY, R,
    hwfSt, hwfAr, fun h => absurd h (by decide), hm,
    fun rc st' ar' dRes' m' h01 hwf' hExt' hwfAr' hExtAr' hCons' =>
      ⟨fun h1 Pr hm' => (hQ rc st' ar' dRes' m' h01 hwf' hExt' hwfAr' hExtAr' hCons').1 h1 Pr
        (by simpa using hm'),
       fun h0 hm' => (hQ rc st' ar' dRes' m' h01 hwf' hExt' hwfAr' hExtAr' hCons').2 h0 hm'⟩⟩

/-! ## 69. `qqbar_div_wp` -/

theorem qqbar_div_wp (Γ : Env)
    (hIsZero : Γ.Has "qqbar_is_zero" qqbarIsZeroSpec)
    (hZero : Γ.Has "qqbar_zero" (qqbarConstFullSpec (0, 0)))
    (hOne : Γ.Has "qqbar_one" (qqbarConstFullSpec (1, 0)))
    (hDerived : Γ.Has "qqbar_derived_binop" qqbarDerivedBinopSpec) :
    ∀ xs m Q X, qqbarDivFullSpec xs m Q X → Func.wp Γ qqbar_div.body xs m Q X := by
  rintro ⟨ctxPtr, resPtr, xPtr, yPtr, ⟨⟩⟩ m Q X
    ⟨polyPtr, arbPtr, poolPtr, arenaPtr, s0, c0, st, ar, Px, Py, zx, zy, dRes, dX, dY, R,
     hwfSt, hwfAr, hzyNe0, hm, hQ⟩
  dsimp only [Func.wp, qqbar_div, qqbar_div_body]
  obtain ⟨Ry, hmIy⟩ := q_binDom_y_iso (by framecalc using hm :
    (QqbarBinDomPre st resPtr xPtr yPtr Px Py zx zy dRes dX dY ⋆ _) m)
  refine wp_call_spec hIsZero ?_; dsimp only [vals, Arg.val]
  refine ⟨st, Py, zy, Ry, hmIy, fun rcY h01Y hY1 => ?_⟩
  dsimp only; fbranch hyNz hy0
  · exact absurd (hY1 (h01Y.resolve_left hyNz)) hzyNe0
  obtain ⟨Rx, hmIx⟩ := q_binDom_x_iso (by framecalc using hm :
    (QqbarBinDomPre st resPtr xPtr yPtr Px Py zx zy dRes dX dY ⋆ _) m)
  refine wp_call_spec hIsZero ?_; dsimp only [vals, Arg.val]
  refine ⟨st, Px, zx, Rx, hmIx, fun rcX h01X hX1 => ?_⟩
  dsimp only; fbranch hxNz hx0
  · have hzx0 : zx = (0, 0) := hX1 (h01X.resolve_left hxNz)
    have hdiv : caComplexDiv zx zy = (0, 0) := by
      rw [hzx0]; unfold caComplexDiv CComplex.cMul; dsimp only; exact Prod.ext (by grind) (by grind)
    rw [hdiv] at hQ; exact q_bin_const_call hZero hwfSt hwfAr hm hQ
  fbranch hxyEq hxyNe
  · subst hxyEq
    obtain ⟨_, hzeq⟩ := q_binDom_eq_xy (by framecalc using hm :
      (QqbarBinDomPre st resPtr xPtr xPtr Px Py zx zy dRes dX dY ⋆ _) m)
    have hdiv : caComplexDiv zx zy = (1, 0) := by
      rw [hzeq]; unfold caComplexDiv
      rw [caComplexInv_eq_cComplexInv, cComplexInv_eq_cInv, CComplex.cMul_comm]
      exact CComplex.cInv_cMul_cancel hzyNe0
    rw [hdiv] at hQ; exact q_bin_const_call hOne hwfSt hwfAr hm hQ
  refine wp_call_spec hDerived ?_; dsimp only [vals, Arg.val]
  exact ⟨polyPtr, arbPtr, poolPtr, arenaPtr, s0, c0, st, ar, Px, Py, zx, zy, dRes, dX, dY, R,
    hwfSt, hwfAr, fun _ => hzyNe0, hm,
    fun rc st' ar' dRes' m' h01 hwf' hExt' hwfAr' hExtAr' hCons' =>
      ⟨fun h1 Pr hm' => (hQ rc st' ar' dRes' m' h01 hwf' hExt' hwfAr' hExtAr' hCons').1 h1 Pr
        (by simpa [show (1#64 : BitVec 64) ≠ 0#64 by decide] using hm'),
       fun h0 hm' => (hQ rc st' ar' dRes' m' h01 hwf' hExt' hwfAr' hExtAr' hCons').2 h0 hm'⟩⟩

/-! ## 70. `qqbar_abs2_wp` -/

theorem qqbar_abs2_wp (Γ : Env)
    (hIsReal : Γ.Has "qqbar_is_real" qqbarIsRealFullSpec)
    (hPowUi : Γ.Has "qqbar_pow_ui" qqbarPowUiFullSpec)
    (hDerived : Γ.Has "qqbar_derived_binop" qqbarDerivedBinopSpec) :
    ∀ xs m Q X, qqbarAbs2FullSpec xs m Q X → Func.wp Γ qqbar_abs2.body xs m Q X := by
  rintro ⟨ctxPtr, resPtr, xPtr, ⟨⟩⟩ m Q X
    ⟨polyPtr, arbPtr, poolPtr, arenaPtr, s0, c0, st, ar, Px, zx, dRes, dX, R,
     hwfSt, hwfAr, _, hm, hQ⟩
  dsimp only [Func.wp, qqbar_abs2, qqbar_abs2_body]
  have hUnpR : ∃ (d0 : BitVec 64 → Prop) (RF : Mem 64 → Prop),
      (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar s0 c0 ⋆
        WithDom (QqbarIsoAt st xPtr Px zx) d0 ⋆ RF) m ∧
      (∀ (s : PoolState) (m' : Mem 64),
        (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr s ar s0 c0 ⋆
          WithDom (QqbarIsoAt s xPtr Px zx) d0 ⋆ RF) m' →
        (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr s ar s0 c0 ⋆
          QqbarUnaryDomPre s resPtr xPtr Px zx dRes dX ⋆ R) m') := by
    unfold QqbarUnaryDomPre at hm ⊢
    by_cases heq : resPtr = xPtr
    · subst heq; simp only [↓reduceIte] at hm ⊢
      exact ⟨dRes, R, by framecalc using hm, fun s m' h => by framecalc using h⟩
    · simp only [heq, ↓reduceIte] at hm ⊢
      exact ⟨dX, WithDom (QqbarSlot resPtr) dRes ⋆ R, by framecalc using hm,
        fun s m' h => by framecalc using h⟩
  obtain ⟨d0, RF, hmIso0, hRepack⟩ := hUnpR
  refine wp_call_spec hIsReal ?_; dsimp only [vals, Arg.val]
  refine ⟨polyPtr, arbPtr, poolPtr, arenaPtr, s0, c0, st, ar, Px, zx, d0, RF, hwfSt, hwfAr,
    hmIso0, fun rcR st1 m1 h01R hwf1 hExt01 hIm0 hm1 => ?_⟩
  have hm1U := hRepack st1 m1 hm1
  dsimp only; fbranch hrNz hr0
  · have hzxIm0 : zx.2 = 0 := hIm0 (h01R.resolve_left hrNz)
    have hpow2 : cComplexPow zx 2 = (zx.1 * zx.1 + zx.2 * zx.2, 0) := by
      change CComplex.cMul (cComplexPow zx 1) zx = _
      rw [q_cComplexPow_one, hzxIm0]; unfold CComplex.cMul
      exact Prod.ext (by grind) (by grind)
    refine wp_call_spec hPowUi ?_; dsimp only [vals, Arg.val]
    exact ⟨polyPtr, arbPtr, poolPtr, arenaPtr, s0, c0, st1, ar, Px, zx, dRes, dX, R, hwf1, hwfAr,
      hm1U, fun rc st' ar' dRes' m' h01 hwf' hExt1' hwfAr' hExtAr' hCons' =>
        ⟨fun h1 Pr hm' => (hQ rc st' ar' dRes' m' h01 hwf' (PoolState.Extends.trans hExt01 hExt1')
          hwfAr' hExtAr' hCons').1 h1 Pr
          (by rw [show BitVec.toNat (2 : BitVec 64) = 2 from rfl, hpow2] at hm'; exact hm'),
         fun h0 hm' => (hQ rc st' ar' dRes' m' h01 hwf' (PoolState.Extends.trans hExt01 hExt1')
          hwfAr' hExtAr' hCons').2 h0 hm'⟩⟩
  have hmBin : (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st1 ar s0 c0 ⋆
      QqbarBinDomPre st1 resPtr xPtr xPtr Px Px zx zx dRes dX dX ⋆ R) m1 := by
    unfold QqbarUnaryDomPre at hm1U; unfold QqbarBinDomPre
    by_cases heq : resPtr = xPtr
    · subst heq; simp only [↓reduceIte] at hm1U ⊢
      obtain ⟨mA, mB, hu, hd, hA, hB⟩ := sep_iff.mp (by framecalc using hm1U :
        (WithDom (QqbarIsoAt st1 resPtr Px zx) dRes ⋆ _) m1)
      let P : Mem 64 → Prop := fun m' => True ∧ True ∧ WithDom (QqbarIsoAt st1 resPtr Px zx) dRes m'
      have h0 : (P ⋆ (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st1 ar s0 c0 ⋆ R)) m1 :=
        sep_iff.mpr ⟨mA, mB, hu, hd, ⟨trivial, trivial, hA⟩, hB⟩
      change ((QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st1 ar s0 c0 ⋆ P) ⋆ R) m1
      framecalc using h0
    · simp only [heq, ↓reduceIte] at hm1U ⊢
      obtain ⟨mA, mB, hu, hd, hA, hB⟩ := sep_iff.mp (by framecalc using hm1U :
        ((WithDom (QqbarSlot resPtr) dRes ⋆ WithDom (QqbarIsoAt st1 xPtr Px zx) dX) ⋆ _) m1)
      let P : Mem 64 → Prop := fun m' => True ∧ True ∧
        (WithDom (QqbarSlot resPtr) dRes ⋆ WithDom (QqbarIsoAt st1 xPtr Px zx) dX) m'
      have h0 : (P ⋆ (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st1 ar s0 c0 ⋆ R)) m1 :=
        sep_iff.mpr ⟨mA, mB, hu, hd, ⟨trivial, trivial, hA⟩, hB⟩
      change ((QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st1 ar s0 c0 ⋆ P) ⋆ R) m1
      framecalc using h0
  refine wp_call_spec hDerived ?_; dsimp only [vals, Arg.val]
  refine ⟨polyPtr, arbPtr, poolPtr, arenaPtr, s0, c0, st1, ar, Px, Px, zx, zx, dRes, dX, dX, R,
    hwf1, hwfAr, fun h => absurd h (by decide), hmBin,
    fun rc st' ar' dRes' m' h01 hwf' hExt1' hwfAr' hExtAr' hCons' =>
      ⟨fun h1 Pr hm' => ?_, fun h0 hm' => ?_⟩⟩
  · subst h1
    have hU : (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar' s0 c0 ⋆
        QqbarUnaryDomPost st' resPtr xPtr Px Pr zx (zx.1 * zx.1 + zx.2 * zx.2, 0) dRes' dX ⋆ R)
        m' := by
      have h20 : (2 : BitVec 64) ≠ 0#64 := by decide
      have h21 : (2 : BitVec 64) ≠ 1#64 := by decide
      simp only [h20, h21, ↓reduceIte] at hm'
      unfold QqbarBinDomPost QqbarBinDomRest at hm'; unfold QqbarUnaryDomPost QqbarUnaryDomRest
      by_cases heq : resPtr = xPtr
      · subst heq; simp only [↓reduceIte] at hm' ⊢; framecalc using hm'
      · simp only [heq, ↓reduceIte] at hm' ⊢; framecalc using hm'
    exact (hQ 1#64 st' ar' dRes' m' h01 hwf' (PoolState.Extends.trans hExt01 hExt1')
      hwfAr' hExtAr' hCons').1 rfl Pr hU
  · subst h0
    have hU : (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar' s0 c0 ⋆
        QqbarUnaryDomFail st' resPtr xPtr Px zx dRes' dX ⋆ R) m' := by
      unfold QqbarBinDomFail QqbarBinDomRest at hm'; unfold QqbarUnaryDomFail QqbarUnaryDomRest
      by_cases heq : resPtr = xPtr
      · subst heq; simp only [↓reduceIte] at hm' ⊢; framecalc using hm'
      · simp only [heq, ↓reduceIte] at hm' ⊢; framecalc using hm'
    exact (hQ 0#64 st' ar' dRes' m' h01 hwf' (PoolState.Extends.trans hExt01 hExt1')
      hwfAr' hExtAr' hCons').2 rfl hU

end

#assert_std3 qqbar_add_rat_wp
#assert_std3 qqbar_add_wp
#assert_std3 qqbar_mul_wp
#assert_std3 qqbar_sub_wp
#assert_std3 qqbar_div_wp
#assert_std3 qqbar_abs2_wp

end LeanQbe.T.Examples.Flint.Proofs
