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
public import LeanQbe.T.Examples.Flint.Proofs.QqbarOps
public import LeanQbe.T.Examples.Flint.Proofs.QqbarBinop
public import LeanQbe.T.Examples.Flint.Proofs.FmpzPolyMath
import LeanQbe.T.Std.BigNum.Proofs.BigRatMath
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
# FrameCalc WP Proofs for FLINT `qqbar` Composed Op (`63`)

`Γ`-parametric FrameCalc WP soundness (`set_option framecalc.check true`, `<= std3`, `0` `sorry`)
for function `63` (`qqbar_composed_op`) of `Flint/Src/Qqbar.lean`.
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

/-! ## 63. `qqbar_composed_op_wp` -/

private def CompOpScalePost (ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr xPtr yPtr isMul :
    BitVec 64) (c0 : Nat) (st2 : PoolState) (ar0 : ArenaState) (Px Py : FmpzPoly)
    (zx zy : CComplex) (dRes dX dY : BitVec 64 → Prop) (R : Mem 64 → Prop)
    (scResH sxH syH : BitVec 64) (mS : Mem 64) : Prop :=
  ∃ stS : PoolState, stS.Wf ∧ st2.Extends stS ∧
    (scResH = 0#64 ∨ ∃ scRes sx sy : Int, scRes ≠ 0 ∧ sx ≠ 0 ∧ sy ≠ 0 ∧
      BigInt.Denotes stS scResH scRes ∧ BigInt.Denotes stS sxH sx ∧ BigInt.Denotes stS syH sy ∧
      (if isMul = 0#64 then sx = scRes ∧ sy = scRes else scRes = sx * sy) ∧
      (∀ j, 1 ≤ j → j ≤ Px.length - 1 →
        Px.getD (Px.length - 1) 0 ∣ Px.getD (Px.length - 1 - j) 0 * polyIntPow sx j) ∧
      (∀ j, 1 ≤ j → j ≤ Py.length - 1 →
        Py.getD (Py.length - 1) 0 ∣ Py.getD (Py.length - 1 - j) 0 * polyIntPow sy j)) ∧
    (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stS ar0.clearRetired s0 c0 ⋆
     MemDom ar0.retired ⋆ QqbarBinDomPre stS resPtr xPtr yPtr Px Py zx zy dRes dX dY ⋆ R) mS

private def CompOpPolyPost (ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr xPtr yPtr rzPtr
    radPtr ufPtr scResH : BitVec 64) (c0 nMN : Nat) (st2 : PoolState) (ar0 ar5 : ArenaState)
    (Px Py : FmpzPoly) (zx zy zr : CComplex) (dRes dX dY dPa dPb dRz dRad dUf : BitVec 64 → Prop)
    (R : Mem 64 → Prop) (okP : BitVec 64) (mP : Mem 64) : Prop :=
  ∃ stP : PoolState, (okP = 0#64 ∨ okP = 1#64) ∧ stP.Wf ∧ st2.Extends stP ∧
    (okP = 1#64 → ∃ (Rz Rad : FmpzPoly) (scZ : Int), scZ ≠ 0 ∧ BigInt.Denotes stP scResH scZ ∧
      Rz ≠ [] ∧ Rad ≠ [] ∧ evalZPolyC Rz (CComplex.cMul (CReal.ofRat (scZ : Rat), 0) zr) = (0, 0) ∧
      (∀ w, evalZPolyC Rad w = (0, 0) ↔ evalZPolyC Rz w = (0, 0)) ∧
      (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stP ar5 s0 c0 ⋆ MemDom ar0.retired ⋆
       MemDom dPa ⋆ MemDom dPb ⋆ WithDom (FmpzPolyAtCap stP rzPtr Rz nMN) dRz ⋆
       WithDom (FmpzPolyAtCap stP radPtr Rad nMN) dRad ⋆
       WithDom (FmpzPolySlotCap ufPtr nMN) dUf ⋆
       QqbarBinDomPre stP resPtr xPtr yPtr Px Py zx zy dRes dX dY ⋆ R) mP) ∧
    (okP = 0#64 →
      (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stP ar5 s0 c0 ⋆ MemDom ar0.retired ⋆
       MemDom dPa ⋆ MemDom dPb ⋆ MemDom dRz ⋆ MemDom dRad ⋆ MemDom dUf ⋆
       QqbarBinDomPre stP resPtr xPtr yPtr Px Py zx zy dRes dX dY ⋆ R) mP)

private def CompOpFramePost (ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr xPtr yPtr ufPtr :
    BitVec 64) (c0 : Nat) (st0 : PoolState) (ar0 : ArenaState) (Px Py : FmpzPoly)
    (zx zy zr : CComplex) (dRes dX dY : BitVec 64 → Prop) (R : Mem 64 → Prop)
    (ok : BitVec 64) (m : Mem 64) : Prop :=
  ∃ (stF : PoolState) (arF : ArenaState), (ok = 0#64 ∨ ok = 1#64) ∧ stF.Wf ∧ st0.Extends stF ∧
    arF.Wf ∧ ar0.clearRetired.Extends arF ∧
    (ok = 1#64 → ∃ (Uf' : FmpzPoly) (vRes : AcbVal) (allocR : Nat)
      (dPR dER dSrc dFrame : BitVec 64 → Prop), (∀ j, dRes j ↔ dPR j ∨ dER j) ∧
      Uf' ≠ [] ∧ evalZPolyC Uf' zr = (0, 0) ∧ vRes.contains zr ∧
      (∀ w, vRes.contains w → evalZPolyC Uf' w = (0, 0) → w = zr) ∧
      (∀ j, (dSrc j ∨ dFrame j ∨ arF.retired j) ↔
        inRange (ar0.bufPtr + BitVec.ofNat 64 ar0.top) (arF.top - ar0.top) j) ∧
      (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stF arF s0 c0 ⋆ MemDom ar0.retired ⋆
       WithDom (FmpzPolyAt stF ufPtr Uf') dSrc ⋆ MemDom dFrame ⋆
       WithDom (FmpzPolySlotCap resPtr allocR) dPR ⋆ WithDom (AcbAt stF (resPtr + 24#64) vRes) dER ⋆
       QqbarBinDomRest stF resPtr xPtr yPtr Px Py zx zy dX dY ⋆ R) m) ∧
    (ok = 0#64 → ∃ dDead : BitVec 64 → Prop,
      (∀ j, (dDead j ∨ arF.retired j) ↔
        inRange (ar0.bufPtr + BitVec.ofNat 64 ar0.top) (arF.top - ar0.top) j) ∧
      (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stF arF s0 c0 ⋆ MemDom ar0.retired ⋆
       MemDom dDead ⋆ QqbarBinDomPre stF resPtr xPtr yPtr Px Py zx zy dRes dX dY ⋆ R) m)

private def CompOpScrPost (ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr xPtr yPtr ufPtr :
    BitVec 64) (c0 u2 : Nat) (st0 : PoolState) (ar0 : ArenaState) (Px Py : FmpzPoly)
    (zx zy zr : CComplex) (dRes dX dY : BitVec 64 → Prop) (R : Mem 64 → Prop)
    (ok : BitVec 64) (m : Mem 64) : Prop :=
  ∃ (stF : PoolState) (arF : ArenaState), (ok = 0#64 ∨ ok = 1#64) ∧ stF.Wf ∧ st0.Extends stF ∧
    arF.Wf ∧ ar0.clearRetired.Extends arF ∧
    (ok = 1#64 → ∃ (Uf' : FmpzPoly) (vRes : AcbVal) (allocR : Nat)
      (dPR dER dSrc dFrame : BitVec 64 → Prop), (∀ j, dRes j ↔ dPR j ∨ dER j) ∧
      Uf' ≠ [] ∧ evalZPolyC Uf' zr = (0, 0) ∧ vRes.contains zr ∧
      (∀ w, vRes.contains w → evalZPolyC Uf' w = (0, 0) → w = zr) ∧
      (∀ j, (dSrc j ∨ dFrame j ∨ arF.retired j) ↔
        inRange (ar0.bufPtr + BitVec.ofNat 64 ar0.top) (arF.top - ar0.top) j) ∧
      (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stF arF
        (s0 + BitVec.ofNat 64 u2) (c0 - u2) ⋆ region s0 u2 ⋆ MemDom ar0.retired ⋆
       WithDom (FmpzPolyAt stF ufPtr Uf') dSrc ⋆ MemDom dFrame ⋆
       WithDom (FmpzPolySlotCap resPtr allocR) dPR ⋆ WithDom (AcbAt stF (resPtr + 24#64) vRes) dER ⋆
       QqbarBinDomRest stF resPtr xPtr yPtr Px Py zx zy dX dY ⋆ R) m) ∧
    (ok = 0#64 → ∃ dDead : BitVec 64 → Prop,
      (∀ j, (dDead j ∨ arF.retired j) ↔
        inRange (ar0.bufPtr + BitVec.ofNat 64 ar0.top) (arF.top - ar0.top) j) ∧
      (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stF arF
        (s0 + BitVec.ofNat 64 u2) (c0 - u2) ⋆ region s0 u2 ⋆ MemDom ar0.retired ⋆
       MemDom dDead ⋆ QqbarBinDomPre stF resPtr xPtr yPtr Px Py zx zy dRes dX dY ⋆ R) m)

private def CompOpLoopTail (ctxPtr polyPtr arbPtr poolPtr arenaPtr resPtr xPtr yPtr rzPtr radPtr
    ufPtr : BitVec 64) (nMN : Nat) (ar0 ar5 : ArenaState) (Px Py Rz Rad : FmpzPoly)
    (zx zy : CComplex) (dRes dX dY dPa dPb dRz dRad dUf : BitVec 64 → Prop)
    (R : Mem 64 → Prop) (st : PoolState) : Mem 64 → Prop :=
  cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
  cell64 (polyPtr + 8#64) arenaPtr ⋆ FlintArenaAt arenaPtr ar5 ⋆ MemDom ar0.retired ⋆
  MemDom dPa ⋆ MemDom dPb ⋆ WithDom (FmpzPolyAtCap st rzPtr Rz nMN) dRz ⋆
  WithDom (FmpzPolyAtCap st radPtr Rad nMN) dRad ⋆ WithDom (FmpzPolySlotCap ufPtr nMN) dUf ⋆
  QqbarBinDomPre st resPtr xPtr yPtr Px Py zx zy dRes dX dY ⋆ R

private def CompOpLoopInv (ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr xPtr yPtr rzPtr radPtr
    ufPtr zwPtr scPtr : BitVec 64) (c0 u2 nMN : Nat) (stP : PoolState) (ar0 ar5 : ArenaState)
    (Px Py Rz Rad : FmpzPoly) (zx zy : CComplex) (scZ : Int)
    (dRes dX dY dPa dPb dRz dRad dUf : BitVec 64 → Prop) (R : Mem 64 → Prop)
    (pr : BitVec 64) (mL : Mem 64) : Prop :=
  ∃ (stL : PoolState) (encX encY : AcbVal),
    stL.Wf ∧ stP.Extends stL ∧ 128 ≤ pr.toNat ∧ pr.toNat ≤ 8192 ∧
    encX.contains zx ∧ (∀ w, encX.contains w → evalZPolyC Px w = (0, 0) → w = zx) ∧
    encY.contains zy ∧ (∀ w, encY.contains w → evalZPolyC Py w = (0, 0) → w = zy) ∧
    (ArbCtxPtrs arbPtr poolPtr stL (s0 + BitVec.ofNat 64 u2) (c0 - u2) ⋆
     AcbAt stL zwPtr encX ⋆ AcbAt stL (zwPtr + 80#64) encY ⋆ AcbSlot (zwPtr + 160#64) ⋆
     AcbSlot (zwPtr + 240#64) ⋆ AcbSlot (zwPtr + 320#64) ⋆
     ArbAt stL scPtr (.ball (RatBall.point (scZ : Rat))) ⋆
     CompOpLoopTail ctxPtr polyPtr arbPtr poolPtr arenaPtr resPtr xPtr yPtr rzPtr radPtr ufPtr
       nMN ar0 ar5 Px Py Rz Rad zx zy dRes dX dY dPa dPb dRz dRad dUf R stL) mL

private def CompOpLoopExitPost (ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr xPtr yPtr rzPtr
    radPtr ufPtr zwPtr scPtr : BitVec 64) (c0 u2 nMN : Nat) (stP : PoolState)
    (ar0 ar5 : ArenaState) (Px Py Rz Rad : FmpzPoly) (zx zy zr : CComplex) (scZ : Int)
    (dRes dX dY dPa dPb dRz dRad dUf : BitVec 64 → Prop) (R : Mem 64 → Prop)
    (okL : BitVec 64) (mL : Mem 64) : Prop :=
  ∃ stL : PoolState, (okL = 0#64 ∨ okL = 1#64) ∧ stL.Wf ∧ stP.Extends stL ∧
    (okL = 1#64 → ∃ (vOp vSc : AcbVal), vOp.contains zr ∧
      (∀ u, vOp.contains u →
        vSc.contains (u.1 * CReal.ofRat (scZ : Rat), u.2 * CReal.ofRat (scZ : Rat))) ∧
      vSc.contains (CComplex.cMul (CReal.ofRat (scZ : Rat), 0) zr) ∧
      (∀ w, vSc.contains w → evalZPolyC Rz w = (0, 0) →
        w = CComplex.cMul (CReal.ofRat (scZ : Rat), 0) zr) ∧
      (ArbCtxPtrs arbPtr poolPtr stL (s0 + BitVec.ofNat 64 u2) (c0 - u2) ⋆
       AcbSlot zwPtr ⋆ AcbSlot (zwPtr + 80#64) ⋆ AcbAt stL (zwPtr + 160#64) vOp ⋆
       AcbAt stL (zwPtr + 240#64) vSc ⋆ AcbSlot (zwPtr + 320#64) ⋆
       ArbAt stL scPtr (.ball (RatBall.point (scZ : Rat))) ⋆
       CompOpLoopTail ctxPtr polyPtr arbPtr poolPtr arenaPtr resPtr xPtr yPtr rzPtr radPtr ufPtr
         nMN ar0 ar5 Px Py Rz Rad zx zy dRes dX dY dPa dPb dRz dRad dUf R stL) mL) ∧
    (okL = 0#64 →
      (ArbCtxPtrs arbPtr poolPtr stL (s0 + BitVec.ofNat 64 u2) (c0 - u2) ⋆
       AcbSlot zwPtr ⋆ AcbSlot (zwPtr + 80#64) ⋆ AcbSlot (zwPtr + 160#64) ⋆
       AcbSlot (zwPtr + 240#64) ⋆ AcbSlot (zwPtr + 320#64) ⋆
       ArbAt stL scPtr (.ball (RatBall.point (scZ : Rat))) ⋆
       CompOpLoopTail ctxPtr polyPtr arbPtr poolPtr arenaPtr resPtr xPtr yPtr rzPtr radPtr ufPtr
         nMN ar0 ar5 Px Py Rz Rad zx zy dRes dX dY dPa dPb dRz dRad dUf R stL) mL)

private def CompOpSelPost (ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr xPtr yPtr ufPtr zwPtr
    scPtr : BitVec 64) (c0 u2 : Nat) (st0 : PoolState) (ar0 : ArenaState) (Px Py : FmpzPoly)
    (zx zy zr : CComplex) (scZ : Int) (dRes dX dY dPa dPb dRz dRad : BitVec 64 → Prop)
    (R : Mem 64 → Prop) (okS : BitVec 64) (mS : Mem 64) : Prop :=
  ∃ (stS : PoolState) (arS : ArenaState) (dUfS : BitVec 64 → Prop),
    (okS = 0#64 ∨ okS = 1#64) ∧ stS.Wf ∧ st0.Extends stS ∧ arS.Wf ∧
    ar0.clearRetired.Extends arS ∧
    (∀ j, ((dPa j ∨ dPb j ∨ dRz j ∨ dRad j) ∨ dUfS j ∨ arS.retired j) ↔
      inRange (ar0.bufPtr + BitVec.ofNat 64 ar0.top) (arS.top - ar0.top) j) ∧
    (okS = 1#64 → ∃ (Uf' : FmpzPoly) (vOp : AcbVal),
      Uf' ≠ [] ∧ evalZPolyC Uf' zr = (0, 0) ∧ vOp.contains zr ∧
      (∀ w, vOp.contains w → evalZPolyC Uf' w = (0, 0) → w = zr) ∧
      (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stS arS
        (s0 + BitVec.ofNat 64 u2) (c0 - u2) ⋆ MemDom ar0.retired ⋆
       AcbSlot zwPtr ⋆ AcbSlot (zwPtr + 80#64) ⋆ AcbAt stS (zwPtr + 160#64) vOp ⋆
       AcbSlot (zwPtr + 240#64) ⋆ AcbSlot (zwPtr + 320#64) ⋆
       ArbAt stS scPtr (.ball (RatBall.point (scZ : Rat))) ⋆
       WithDom (FmpzPolyAt stS ufPtr Uf') dUfS ⋆ MemDom dPa ⋆ MemDom dPb ⋆
       MemDom dRz ⋆ MemDom dRad ⋆
       QqbarBinDomPre stS resPtr xPtr yPtr Px Py zx zy dRes dX dY ⋆ R) mS) ∧
    (okS = 0#64 →
      (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stS arS
        (s0 + BitVec.ofNat 64 u2) (c0 - u2) ⋆ region s0 u2 ⋆ MemDom ar0.retired ⋆
       MemDom dPa ⋆ MemDom dPb ⋆ MemDom dRz ⋆ MemDom dRad ⋆ MemDom dUfS ⋆
       QqbarBinDomPre stS resPtr xPtr yPtr Px Py zx zy dRes dX dY ⋆ R) mS)

private theorem q_comp_op_loopTail_mono {ctxPtr polyPtr arbPtr poolPtr arenaPtr resPtr xPtr yPtr
    rzPtr radPtr ufPtr : BitVec 64} {nMN : Nat} {ar0 ar5 : ArenaState} {Px Py Rz Rad : FmpzPoly}
    {zx zy : CComplex} {dRes dX dY dPa dPb dRz dRad dUf : BitVec 64 → Prop}
    {R P : Mem 64 → Prop} {st1 st2 : PoolState} {m : Mem 64} (hExt : st1.Extends st2)
    (hm : (P ⋆ CompOpLoopTail ctxPtr polyPtr arbPtr poolPtr arenaPtr resPtr xPtr yPtr rzPtr radPtr
      ufPtr nMN ar0 ar5 Px Py Rz Rad zx zy dRes dX dY dPa dPb dRz dRad dUf R st1) m) :
    (P ⋆ CompOpLoopTail ctxPtr polyPtr arbPtr poolPtr arenaPtr resPtr xPtr yPtr rzPtr radPtr
      ufPtr nMN ar0 ar5 Px Py Rz Rad zx zy dRes dX dY dPa dPb dRz dRad dUf R st2) m := by
  unfold CompOpLoopTail at hm ⊢
  have h1 := sep_mono (P' := WithDom (FmpzPolyAtCap st2 rzPtr Rz nMN) dRz)
    (fun _ h => q_fmpzPolyAtCap_withDom_mono hExt h)
    (by framecalc using hm : (WithDom (FmpzPolyAtCap st1 rzPtr Rz nMN) dRz ⋆ _) m)
  have h2 := sep_mono (P' := WithDom (FmpzPolyAtCap st2 radPtr Rad nMN) dRad)
    (fun _ h => q_fmpzPolyAtCap_withDom_mono hExt h)
    (by framecalc using h1 : (WithDom (FmpzPolyAtCap st1 radPtr Rad nMN) dRad ⋆ _) m)
  have h3 := sep_mono (P' := QqbarBinDomPre st2 resPtr xPtr yPtr Px Py zx zy dRes dX dY)
    (fun _ h => q_binDomPre_mono hExt h)
    (by framecalc using h2 : (QqbarBinDomPre st1 resPtr xPtr yPtr Px Py zx zy dRes dX dY ⋆ _) m)
  framecalc using h3

private theorem q_comp_op_eval_deriv_step {rs : List Ty} {Γ : Env}
    {ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr xPtr yPtr rzPtr radPtr ufPtr dstPtr zPtr
      scPtr : BitVec 64} {c0 u2 nMN : Nat} {ar0 ar5 : ArenaState} {Px Py Rz Rad : FmpzPoly}
    {zx zy : CComplex} {scZ : Int} {vz : AcbVal}
    {dRes dX dY dPa dPb dRz dRad dUf : BitVec 64 → Prop} {R P : Mem 64 → Prop} {st2 : PoolState}
    {m : Mem 64} {wpArg : Arg Val i64} {Q : Post rs} {X : XPost}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hEvalD : Γ.Has "qqbar_eval_poly_deriv_acb" qqbarEvalPolyDerivAcbFullSpec) (hwf2 : st2.Wf)
    (hm : (ArbCtxPtrs arbPtr poolPtr st2 (s0 + BitVec.ofNat 64 u2) (c0 - u2) ⋆ AcbSlot dstPtr ⋆
      AcbAt st2 zPtr vz ⋆ ArbAt st2 scPtr (.ball (RatBall.point (scZ : Rat))) ⋆
      CompOpLoopTail ctxPtr polyPtr arbPtr poolPtr arenaPtr resPtr xPtr yPtr rzPtr radPtr ufPtr
        nMN ar0 ar5 Px Py Rz Rad zx zy dRes dX dY dPa dPb dRz dRad dUf R st2 ⋆ P) m)
    (hK : ∀ (rc : BitVec 64) (st3 : PoolState) (vD : AcbVal) (m3 : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → st3.Wf → st2.Extends st3 →
      (rc = 1#64 → (∀ u, vz.contains u → vD.contains (evalZPolyC (zPolyDeriv Rad) u)) →
        (ArbCtxPtrs arbPtr poolPtr st3 (s0 + BitVec.ofNat 64 u2) (c0 - u2) ⋆ AcbAt st3 dstPtr vD ⋆
         AcbAt st3 zPtr vz ⋆ ArbAt st3 scPtr (.ball (RatBall.point (scZ : Rat))) ⋆
         CompOpLoopTail ctxPtr polyPtr arbPtr poolPtr arenaPtr resPtr xPtr yPtr rzPtr radPtr ufPtr
           nMN ar0 ar5 Px Py Rz Rad zx zy dRes dX dY dPa dPb dRz dRad dUf R st3 ⋆ P) m3 →
        wp Γ Q X (k (1#64, ())) m3) ∧
      (rc = 0#64 →
        (ArbCtxPtrs arbPtr poolPtr st3 (s0 + BitVec.ofNat 64 u2) (c0 - u2) ⋆ AcbSlot dstPtr ⋆
         AcbAt st3 zPtr vz ⋆ ArbAt st3 scPtr (.ball (RatBall.point (scZ : Rat))) ⋆
         CompOpLoopTail ctxPtr polyPtr arbPtr poolPtr arenaPtr resPtr xPtr yPtr rzPtr radPtr ufPtr
           nMN ar0 ar5 Px Py Rz Rad zx zy dRes dX dY dPa dPb dRz dRad dUf R st3 ⋆ P) m3 →
        wp Γ Q X (k (0#64, ())) m3)) :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64])
      "qqbar_eval_poly_deriv_acb"
      (Arg.var arbPtr, Arg.var dstPtr, Arg.var radPtr, Arg.var zPtr, wpArg, ()) k) m := by
  unfold CompOpLoopTail at hm
  refine q_eval_deriv_step hEvalD hwf2 (by framecalc using hm)
    (fun rc st3 vD m3 h01 hwf3 hExt => ⟨fun h1 hvD hm3 => ?_, fun h0 hm3 => ?_⟩)
  · subst h1
    have hSc := sep_mono (P' := ArbAt st3 scPtr (.ball (RatBall.point (scZ : Rat))))
      (fun _ h => q_arbAt_mono hExt h) (by framecalc using hm3 : (ArbAt st2 scPtr _ ⋆ _) m3)
    have hRz := sep_mono (P' := WithDom (FmpzPolyAtCap st3 rzPtr Rz nMN) dRz)
      (fun _ h => q_fmpzPolyAtCap_withDom_mono hExt h)
      (by framecalc using hSc : (WithDom (FmpzPolyAtCap st2 rzPtr Rz nMN) dRz ⋆ _) m3)
    have hB := sep_mono (P' := QqbarBinDomPre st3 resPtr xPtr yPtr Px Py zx zy dRes dX dY)
      (fun _ h => q_binDomPre_mono hExt h)
      (by framecalc using hRz : (QqbarBinDomPre st2 resPtr xPtr yPtr Px Py zx zy dRes dX dY ⋆ _) m3)
    exact (hK 1#64 st3 vD m3 h01 hwf3 hExt).1 rfl hvD (by unfold CompOpLoopTail; framecalc using hB)
  · subst h0
    have hSc := sep_mono (P' := ArbAt st3 scPtr (.ball (RatBall.point (scZ : Rat))))
      (fun _ h => q_arbAt_mono hExt h) (by framecalc using hm3 : (ArbAt st2 scPtr _ ⋆ _) m3)
    have hRz := sep_mono (P' := WithDom (FmpzPolyAtCap st3 rzPtr Rz nMN) dRz)
      (fun _ h => q_fmpzPolyAtCap_withDom_mono hExt h)
      (by framecalc using hSc : (WithDom (FmpzPolyAtCap st2 rzPtr Rz nMN) dRz ⋆ _) m3)
    have hB := sep_mono (P' := QqbarBinDomPre st3 resPtr xPtr yPtr Px Py zx zy dRes dX dY)
      (fun _ h => q_binDomPre_mono hExt h)
      (by framecalc using hRz : (QqbarBinDomPre st2 resPtr xPtr yPtr Px Py zx zy dRes dX dY ⋆ _) m3)
    exact (hK 0#64 st3 vD m3 h01 hwf3 hExt).2 rfl (by unfold CompOpLoopTail; framecalc using hB)

private theorem q_comp_op_refine_x_step {rs : List Ty} {Γ : Env}
    {ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr xPtr yPtr rzPtr radPtr ufPtr zPtr scPtr :
      BitVec 64} {c0 u2 nMN : Nat} {ar0 ar5 : ArenaState} {Px Py Rz Rad : FmpzPoly}
    {zx zy : CComplex} {scZ : Int} {enc : AcbVal}
    {dRes dX dY dPa dPb dRz dRad dUf : BitVec 64 → Prop} {R P : Mem 64 → Prop} {st : PoolState}
    {m : Mem 64} {precArg : Arg Val i64} {Q : Post rs} {X : XPost}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hRef : Γ.Has "qqbar_refine_enclosure" qqbarRefineEnclosureFullSpec)
    (hwf : st.Wf) (hPxNe : Px ≠ []) (hPxEv : evalZPolyC Px zx = (0, 0))
    (hCon : enc.contains zx) (hUniq : ∀ w, enc.contains w → evalZPolyC Px w = (0, 0) → w = zx)
    (hm : (ArbCtxPtrs arbPtr poolPtr st (s0 + BitVec.ofNat 64 u2) (c0 - u2) ⋆ AcbAt st zPtr enc ⋆
      ArbAt st scPtr (.ball (RatBall.point (scZ : Rat))) ⋆
      CompOpLoopTail ctxPtr polyPtr arbPtr poolPtr arenaPtr resPtr xPtr yPtr rzPtr radPtr ufPtr
        nMN ar0 ar5 Px Py Rz Rad zx zy dRes dX dY dPa dPb dRz dRad dUf R st ⋆ P) m)
    (hK : ∀ (rc : BitVec 64) (st' : PoolState) (enc' : AcbVal) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
      (rc = 1#64 → enc'.contains zx → (∀ w, enc'.contains w → evalZPolyC Px w = (0, 0) → w = zx) →
        (ArbCtxPtrs arbPtr poolPtr st' (s0 + BitVec.ofNat 64 u2) (c0 - u2) ⋆ AcbAt st' zPtr enc' ⋆
         ArbAt st' scPtr (.ball (RatBall.point (scZ : Rat))) ⋆
         CompOpLoopTail ctxPtr polyPtr arbPtr poolPtr arenaPtr resPtr xPtr yPtr rzPtr radPtr ufPtr
           nMN ar0 ar5 Px Py Rz Rad zx zy dRes dX dY dPa dPb dRz dRad dUf R st' ⋆ P) m' →
        wp Γ Q X (k (1#64, ())) m') ∧
      (rc = 0#64 →
        (ArbCtxPtrs arbPtr poolPtr st' (s0 + BitVec.ofNat 64 u2) (c0 - u2) ⋆ AcbSlot zPtr ⋆
         ArbAt st' scPtr (.ball (RatBall.point (scZ : Rat))) ⋆
         CompOpLoopTail ctxPtr polyPtr arbPtr poolPtr arenaPtr resPtr xPtr yPtr rzPtr radPtr ufPtr
           nMN ar0 ar5 Px Py Rz Rad zx zy dRes dX dY dPa dPb dRz dRad dUf R st' ⋆ P) m' →
        wp Γ Q X (k (0#64, ())) m')) :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "qqbar_refine_enclosure"
      (Arg.var arbPtr, Arg.var zPtr, Arg.var xPtr, precArg, ()) k) m := by
  unfold CompOpLoopTail at hm
  refine q_bin_refine_x hRef hwf hPxNe hPxEv hCon hUniq (by framecalc using hm)
    (fun rc st' enc' m' h01 hwf' hExt => ⟨fun h1 hCon' hUniq' hm' => ?_, fun h0 hm' => ?_⟩)
  · subst h1
    have hSc := sep_mono (P' := ArbAt st' scPtr (.ball (RatBall.point (scZ : Rat))))
      (fun _ h => q_arbAt_mono hExt h) (by framecalc using hm' : (ArbAt st scPtr _ ⋆ _) m')
    have hRz := sep_mono (P' := WithDom (FmpzPolyAtCap st' rzPtr Rz nMN) dRz)
      (fun _ h => q_fmpzPolyAtCap_withDom_mono hExt h)
      (by framecalc using hSc : (WithDom (FmpzPolyAtCap st rzPtr Rz nMN) dRz ⋆ _) m')
    have hRd := sep_mono (P' := WithDom (FmpzPolyAtCap st' radPtr Rad nMN) dRad)
      (fun _ h => q_fmpzPolyAtCap_withDom_mono hExt h)
      (by framecalc using hRz : (WithDom (FmpzPolyAtCap st radPtr Rad nMN) dRad ⋆ _) m')
    exact (hK 1#64 st' enc' m' h01 hwf' hExt).1 rfl hCon' hUniq'
      (by unfold CompOpLoopTail; framecalc using hRd)
  · subst h0
    have hSc := sep_mono (P' := ArbAt st' scPtr (.ball (RatBall.point (scZ : Rat))))
      (fun _ h => q_arbAt_mono hExt h) (by framecalc using hm' : (ArbAt st scPtr _ ⋆ _) m')
    have hRz := sep_mono (P' := WithDom (FmpzPolyAtCap st' rzPtr Rz nMN) dRz)
      (fun _ h => q_fmpzPolyAtCap_withDom_mono hExt h)
      (by framecalc using hSc : (WithDom (FmpzPolyAtCap st rzPtr Rz nMN) dRz ⋆ _) m')
    have hRd := sep_mono (P' := WithDom (FmpzPolyAtCap st' radPtr Rad nMN) dRad)
      (fun _ h => q_fmpzPolyAtCap_withDom_mono hExt h)
      (by framecalc using hRz : (WithDom (FmpzPolyAtCap st radPtr Rad nMN) dRad ⋆ _) m')
    exact (hK 0#64 st' enc' m' h01 hwf' hExt).2 rfl (by unfold CompOpLoopTail; framecalc using hRd)

private theorem q_comp_op_refine_y_step {rs : List Ty} {Γ : Env}
    {ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr xPtr yPtr rzPtr radPtr ufPtr zPtr scPtr :
      BitVec 64} {c0 u2 nMN : Nat} {ar0 ar5 : ArenaState} {Px Py Rz Rad : FmpzPoly}
    {zx zy : CComplex} {scZ : Int} {enc : AcbVal}
    {dRes dX dY dPa dPb dRz dRad dUf : BitVec 64 → Prop} {R P : Mem 64 → Prop} {st : PoolState}
    {m : Mem 64} {precArg : Arg Val i64} {Q : Post rs} {X : XPost}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hRef : Γ.Has "qqbar_refine_enclosure" qqbarRefineEnclosureFullSpec)
    (hwf : st.Wf) (hPyNe : Py ≠ []) (hPyEv : evalZPolyC Py zy = (0, 0))
    (hCon : enc.contains zy) (hUniq : ∀ w, enc.contains w → evalZPolyC Py w = (0, 0) → w = zy)
    (hm : (ArbCtxPtrs arbPtr poolPtr st (s0 + BitVec.ofNat 64 u2) (c0 - u2) ⋆ AcbAt st zPtr enc ⋆
      ArbAt st scPtr (.ball (RatBall.point (scZ : Rat))) ⋆
      CompOpLoopTail ctxPtr polyPtr arbPtr poolPtr arenaPtr resPtr xPtr yPtr rzPtr radPtr ufPtr
        nMN ar0 ar5 Px Py Rz Rad zx zy dRes dX dY dPa dPb dRz dRad dUf R st ⋆ P) m)
    (hK : ∀ (rc : BitVec 64) (st' : PoolState) (enc' : AcbVal) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
      (rc = 1#64 → enc'.contains zy → (∀ w, enc'.contains w → evalZPolyC Py w = (0, 0) → w = zy) →
        (ArbCtxPtrs arbPtr poolPtr st' (s0 + BitVec.ofNat 64 u2) (c0 - u2) ⋆ AcbAt st' zPtr enc' ⋆
         ArbAt st' scPtr (.ball (RatBall.point (scZ : Rat))) ⋆
         CompOpLoopTail ctxPtr polyPtr arbPtr poolPtr arenaPtr resPtr xPtr yPtr rzPtr radPtr ufPtr
           nMN ar0 ar5 Px Py Rz Rad zx zy dRes dX dY dPa dPb dRz dRad dUf R st' ⋆ P) m' →
        wp Γ Q X (k (1#64, ())) m') ∧
      (rc = 0#64 →
        (ArbCtxPtrs arbPtr poolPtr st' (s0 + BitVec.ofNat 64 u2) (c0 - u2) ⋆ AcbSlot zPtr ⋆
         ArbAt st' scPtr (.ball (RatBall.point (scZ : Rat))) ⋆
         CompOpLoopTail ctxPtr polyPtr arbPtr poolPtr arenaPtr resPtr xPtr yPtr rzPtr radPtr ufPtr
           nMN ar0 ar5 Px Py Rz Rad zx zy dRes dX dY dPa dPb dRz dRad dUf R st' ⋆ P) m' →
        wp Γ Q X (k (0#64, ())) m')) :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "qqbar_refine_enclosure"
      (Arg.var arbPtr, Arg.var zPtr, Arg.var yPtr, precArg, ()) k) m := by
  unfold CompOpLoopTail at hm
  refine q_bin_refine_y hRef hwf hPyNe hPyEv hCon hUniq (by framecalc using hm)
    (fun rc st' enc' m' h01 hwf' hExt => ⟨fun h1 hCon' hUniq' hm' => ?_, fun h0 hm' => ?_⟩)
  · subst h1
    have hSc := sep_mono (P' := ArbAt st' scPtr (.ball (RatBall.point (scZ : Rat))))
      (fun _ h => q_arbAt_mono hExt h) (by framecalc using hm' : (ArbAt st scPtr _ ⋆ _) m')
    have hRz := sep_mono (P' := WithDom (FmpzPolyAtCap st' rzPtr Rz nMN) dRz)
      (fun _ h => q_fmpzPolyAtCap_withDom_mono hExt h)
      (by framecalc using hSc : (WithDom (FmpzPolyAtCap st rzPtr Rz nMN) dRz ⋆ _) m')
    have hRd := sep_mono (P' := WithDom (FmpzPolyAtCap st' radPtr Rad nMN) dRad)
      (fun _ h => q_fmpzPolyAtCap_withDom_mono hExt h)
      (by framecalc using hRz : (WithDom (FmpzPolyAtCap st radPtr Rad nMN) dRad ⋆ _) m')
    exact (hK 1#64 st' enc' m' h01 hwf' hExt).1 rfl hCon' hUniq'
      (by unfold CompOpLoopTail; framecalc using hRd)
  · subst h0
    have hSc := sep_mono (P' := ArbAt st' scPtr (.ball (RatBall.point (scZ : Rat))))
      (fun _ h => q_arbAt_mono hExt h) (by framecalc using hm' : (ArbAt st scPtr _ ⋆ _) m')
    have hRz := sep_mono (P' := WithDom (FmpzPolyAtCap st' rzPtr Rz nMN) dRz)
      (fun _ h => q_fmpzPolyAtCap_withDom_mono hExt h)
      (by framecalc using hSc : (WithDom (FmpzPolyAtCap st rzPtr Rz nMN) dRz ⋆ _) m')
    have hRd := sep_mono (P' := WithDom (FmpzPolyAtCap st' radPtr Rad nMN) dRad)
      (fun _ h => q_fmpzPolyAtCap_withDom_mono hExt h)
      (by framecalc using hRz : (WithDom (FmpzPolyAtCap st radPtr Rad nMN) dRad ⋆ _) m')
    exact (hK 0#64 st' enc' m' h01 hwf' hExt).2 rfl (by unfold CompOpLoopTail; framecalc using hRd)

private theorem q_comp_op_scr_to_frame {ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr xPtr yPtr
    ufPtr okS : BitVec 64} {c0 u2 : Nat} {st0 : PoolState} {ar0 : ArenaState} {Px Py : FmpzPoly}
    {zx zy zr : CComplex} {dRes dX dY : BitVec 64 → Prop} {R : Mem 64 → Prop} {mS : Mem 64}
    (hu2 : u2 ≤ c0) (hc0 : c0 < 2 ^ 58) (hs0 : 0 < s0.toNat) (hfit : s0.toNat + c0 < 2 ^ 64)
    (hS : CompOpScrPost ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr xPtr yPtr ufPtr c0 u2
      st0 ar0 Px Py zx zy zr dRes dX dY R okS mS) :
    storeOk mS i64 (arbPtr + 8#64) ∧
    storeOk (storeMem mS i64 (arbPtr + 8#64) s0) i64 (arbPtr + 16#64) ∧
    CompOpFramePost ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr xPtr yPtr ufPtr c0 st0 ar0
      Px Py zx zy zr dRes dX dY R okS
      (storeMem (storeMem mS i64 (arbPtr + 8#64) s0) i64 (arbPtr + 16#64)
        (BitVec.ofNat 64 c0)) := by
  obtain ⟨stF, arF, h01, hwfF, hExt0F, hwfArF, hExtArF, h1, h0⟩ := hS
  rcases h01 with rfl | rfl
  · obtain ⟨dDead, hcov, hm0⟩ := h0 rfl
    have hAc := qqbarCtxPtrs_to_arbCtx (by framecalc using hm0 :
      (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stF arF
        (s0 + BitVec.ofNat 64 u2) (c0 - u2) ⋆ _) mS)
    obtain ⟨hok1, hok2, hmR⟩ := arbCtxPtrs_restore_region (m := mS) hc0 hs0 hfit hu2
      (by framecalc using hAc)
    refine ⟨hok1, hok2, ?_⟩
    generalize hmR0 : storeMem (storeMem mS i64 (arbPtr + 8#64) s0) i64
      (arbPtr + 16#64) (BitVec.ofNat 64 c0) = mR0 at hmR ⊢
    have hC := qqbarCtxPtrs_of_arbCtx (by framecalc using hmR :
      (ArbCtxPtrs arbPtr poolPtr stF s0 c0 ⋆ _) mR0)
    exact ⟨stF, arF, Or.inl rfl, hwfF, hExt0F, hwfArF, hExtArF,
      fun h => absurd h (by decide), fun _ => ⟨dDead, hcov, by framecalc using hC⟩⟩
  · obtain ⟨Uf', vRes, allocR, dPR, dER, dSrc, dFrame, hdRes, hUne, hUev, hCon, hUniq, hcov, hm1⟩ :=
      h1 rfl
    have hAc := qqbarCtxPtrs_to_arbCtx (by framecalc using hm1 :
      (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stF arF
        (s0 + BitVec.ofNat 64 u2) (c0 - u2) ⋆ _) mS)
    obtain ⟨hok1, hok2, hmR⟩ := arbCtxPtrs_restore_region (m := mS) hc0 hs0 hfit hu2
      (by framecalc using hAc)
    refine ⟨hok1, hok2, ?_⟩
    generalize hmR0 : storeMem (storeMem mS i64 (arbPtr + 8#64) s0) i64
      (arbPtr + 16#64) (BitVec.ofNat 64 c0) = mR0 at hmR ⊢
    have hC := qqbarCtxPtrs_of_arbCtx (by framecalc using hmR :
      (ArbCtxPtrs arbPtr poolPtr stF s0 c0 ⋆ _) mR0)
    exact ⟨stF, arF, Or.inr rfl, hwfF, hExt0F, hwfArF, hExtArF,
      fun _ => ⟨Uf', vRes, allocR, dPR, dER, dSrc, dFrame, hdRes, hUne, hUev, hCon, hUniq, hcov,
        by framecalc using hC⟩, fun h => absurd h (by decide)⟩

private theorem q_comp_op_poly_fail_pack {ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr xPtr yPtr
    rzPtr radPtr ufPtr scResH : BitVec 64} {c0 nMN : Nat} {st0 st1 st2 : PoolState}
    {ar0 ar5 : ArenaState} {Px Py : FmpzPoly} {zx zy zr : CComplex}
    {dRes dX dY dPa dPb dRz dRad dUf : BitVec 64 → Prop} {P1 P2 P3 P4 P5 R : Mem 64 → Prop}
    {m : Mem 64} (hwf2 : st2.Wf) (hExt02 : st0.Extends st2) (hExt12 : st1.Extends st2)
    (hm : (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st2 ar5 s0 c0 ⋆ MemDom ar0.retired ⋆
      WithDom P1 dPa ⋆ WithDom P2 dPb ⋆ WithDom P3 dRz ⋆ WithDom P4 dRad ⋆ WithDom P5 dUf ⋆
      QqbarBinDomPre st1 resPtr xPtr yPtr Px Py zx zy dRes dX dY ⋆ R) m) :
    CompOpPolyPost ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr xPtr yPtr rzPtr radPtr ufPtr
      scResH c0 nMN st0 ar0 ar5 Px Py zx zy zr dRes dX dY dPa dPb dRz dRad dUf R 0#64 m := by
  have h1 := sep_mono (P' := MemDom dPa) (fun _ h => h.2)
    (by framecalc using hm : (WithDom P1 dPa ⋆ _) m)
  have h2 := sep_mono (P' := MemDom dPb) (fun _ h => h.2)
    (by framecalc using h1 : (WithDom P2 dPb ⋆ _) m)
  have h3 := sep_mono (P' := MemDom dRz) (fun _ h => h.2)
    (by framecalc using h2 : (WithDom P3 dRz ⋆ _) m)
  have h4 := sep_mono (P' := MemDom dRad) (fun _ h => h.2)
    (by framecalc using h3 : (WithDom P4 dRad ⋆ _) m)
  have h5 := sep_mono (P' := MemDom dUf) (fun _ h => h.2)
    (by framecalc using h4 : (WithDom P5 dUf ⋆ _) m)
  have hB := sep_mono (P' := QqbarBinDomPre st2 resPtr xPtr yPtr Px Py zx zy dRes dX dY)
    (fun _ h => q_binDomPre_mono hExt12 h)
    (by framecalc using h5 : (QqbarBinDomPre st1 resPtr xPtr yPtr Px Py zx zy dRes dX dY ⋆ _) m)
  exact ⟨st2, Or.inl rfl, hwf2, hExt02, fun h => absurd h (by decide),
    fun _ => by framecalc using hB⟩

private theorem q_comp_op_sel_fail_pack {ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr xPtr yPtr
    ufPtr zwPtr scPtr : BitVec 64} {c0 u2 : Nat} {st0 st1 stS stA : PoolState}
    {ar0 arS : ArenaState} {Px Py : FmpzPoly} {zx zy zr : CComplex} {scZ : Int}
    {dRes dX dY dPa dPb dRz dRad dUfS : BitVec 64 → Prop} {P3 P4 P5 R : Mem 64 → Prop} {m : Mem 64}
    (hzwEq : zwPtr = s0) (hscEq : scPtr = s0 + 400#64) (hu2 : u2 = 440)
    (hwfS : stS.Wf) (hExt0S : st0.Extends stS) (hExt1S : st1.Extends stS)
    (hwfArS : arS.Wf) (hExtArS : ar0.clearRetired.Extends arS)
    (hcov : ∀ j, ((dPa j ∨ dPb j ∨ dRz j ∨ dRad j) ∨ dUfS j ∨ arS.retired j) ↔
      inRange (ar0.bufPtr + BitVec.ofNat 64 ar0.top) (arS.top - ar0.top) j)
    (hm : (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stS arS
      (s0 + BitVec.ofNat 64 u2) (c0 - u2) ⋆ MemDom ar0.retired ⋆ MemDom dPa ⋆ MemDom dPb ⋆
      AcbSlot zwPtr ⋆ AcbSlot (zwPtr + 80#64) ⋆ AcbSlot (zwPtr + 160#64) ⋆
      AcbSlot (zwPtr + 240#64) ⋆ AcbSlot (zwPtr + 320#64) ⋆
      ArbAt stA scPtr (.ball (RatBall.point (scZ : Rat))) ⋆
      WithDom P3 dRz ⋆ WithDom P4 dRad ⋆ WithDom P5 dUfS ⋆
      QqbarBinDomPre st1 resPtr xPtr yPtr Px Py zx zy dRes dX dY ⋆ R) m) :
    CompOpSelPost ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr xPtr yPtr ufPtr zwPtr scPtr
      c0 u2 st0 ar0 Px Py zx zy zr scZ dRes dX dY dPa dPb dRz dRad R 0#64 m := by
  have hAS := q_arbAt_to_slot_sep (by framecalc using hm : (ArbAt stA scPtr _ ⋆ _) m)
  have hRg := q_rejoin_acb5_arb1 (m := m) hzwEq hscEq hu2 (by framecalc using hAS)
  have hD3 := sep_mono (P' := MemDom dRz) (fun _ h => h.2)
    (by framecalc using hRg : (WithDom P3 dRz ⋆ _) m)
  have hD4 := sep_mono (P' := MemDom dRad) (fun _ h => h.2)
    (by framecalc using hD3 : (WithDom P4 dRad ⋆ _) m)
  have hD5 := sep_mono (P' := MemDom dUfS) (fun _ h => h.2)
    (by framecalc using hD4 : (WithDom P5 dUfS ⋆ _) m)
  have hB := sep_mono (P' := QqbarBinDomPre stS resPtr xPtr yPtr Px Py zx zy dRes dX dY)
    (fun _ h => q_binDomPre_mono hExt1S h)
    (by framecalc using hD5 : (QqbarBinDomPre st1 resPtr xPtr yPtr Px Py zx zy dRes dX dY ⋆ _) m)
  exact ⟨stS, arS, dUfS, Or.inl rfl, hwfS, hExt0S, hwfArS, hExtArS, hcov,
    fun h => absurd h (by decide), fun _ => by framecalc using hB⟩

private def CompOpLcmSubPost (ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr xPtr yPtr :
    BitVec 64) (c0 : Nat) (st2 stPrev : PoolState) (ar0 : ArenaState) (Px Py : FmpzPoly)
    (zx zy : CComplex) (dRes dX dY : BitVec 64 → Prop) (R : Mem 64 → Prop) (target : Int)
    (hRes : BitVec 64) (m : Mem 64) : Prop :=
  ∃ stM : PoolState, stM.Wf ∧ stPrev.Extends stM ∧
    (hRes = 0#64 ∨ BigInt.Denotes stM hRes target) ∧
    (BiPool.At poolPtr stM ⋆ cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆
     cell64 polyPtr poolPtr ⋆ cell64 (polyPtr + 8#64) arenaPtr ⋆ cell64 arbPtr poolPtr ⋆
     cell64 (arbPtr + 8#64) s0 ⋆ cell64 (arbPtr + 16#64) (BitVec.ofNat 64 c0) ⋆
     FlintArenaAt arenaPtr ar0.clearRetired ⋆ region s0 c0 ⋆ MemDom ar0.retired ⋆
     QqbarBinDomPre st2 resPtr xPtr yPtr Px Py zx zy dRes dX dY ⋆ R) m

private def CompOpStepOpPost (ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr xPtr yPtr rzPtr
    radPtr ufPtr zwPtr scPtr isMul : BitVec 64) (c0 u2 nMN : Nat) (stL : PoolState)
    (ar0 ar5 : ArenaState) (Px Py Rz Rad : FmpzPoly) (zx zy : CComplex) (scZ : Int)
    (encX encY : AcbVal) (dRes dX dY dPa dPb dRz dRad dUf : BitVec 64 → Prop)
    (R : Mem 64 → Prop) (opOk : BitVec 64) (mOp : Mem 64) : Prop :=
  ∃ (st1 : PoolState) (vOp : AcbVal), (opOk = 0#64 ∨ opOk = 1#64) ∧ st1.Wf ∧ stL.Extends st1 ∧
    (opOk = 1#64 → (∀ u v, encX.contains u → encY.contains v →
      vOp.contains (if isMul = 0#64 then CComplex.cAdd u v else CComplex.cMul u v)) ∧
      (ArbCtxPtrs arbPtr poolPtr st1 (s0 + BitVec.ofNat 64 u2) (c0 - u2) ⋆
       AcbAt st1 zwPtr encX ⋆ AcbAt st1 (zwPtr + 80#64) encY ⋆ AcbAt st1 (zwPtr + 160#64) vOp ⋆
       AcbSlot (zwPtr + 240#64) ⋆ AcbSlot (zwPtr + 320#64) ⋆
       ArbAt stL scPtr (.ball (RatBall.point (scZ : Rat))) ⋆
       CompOpLoopTail ctxPtr polyPtr arbPtr poolPtr arenaPtr resPtr xPtr yPtr rzPtr radPtr
         ufPtr nMN ar0 ar5 Px Py Rz Rad zx zy dRes dX dY dPa dPb dRz dRad dUf R stL) mOp) ∧
    (opOk = 0#64 →
      (ArbCtxPtrs arbPtr poolPtr st1 (s0 + BitVec.ofNat 64 u2) (c0 - u2) ⋆
       AcbSlot zwPtr ⋆ AcbSlot (zwPtr + 80#64) ⋆ AcbSlot (zwPtr + 160#64) ⋆
       AcbSlot (zwPtr + 240#64) ⋆ AcbSlot (zwPtr + 320#64) ⋆
       ArbAt st1 scPtr (.ball (RatBall.point (scZ : Rat))) ⋆
       CompOpLoopTail ctxPtr polyPtr arbPtr poolPtr arenaPtr resPtr xPtr yPtr rzPtr radPtr
         ufPtr nMN ar0 ar5 Px Py Rz Rad zx zy dRes dX dY dPa dPb dRz dRad dUf R st1) mOp)

private theorem q_comp_op_guard_bounds {nX nY : Nat} (hX2 : 2 ≤ nX) (hXLt : nX < 2 ^ 58)
    (hY2 : 2 ≤ nY) (hYLt : nY < 2 ^ 58)
    (hmLe : BitVec.ult 64 (BitVec.ofNat 64 nX - (1 : BitVec 64)) = false)
    (hnLe : BitVec.ult 64 (BitVec.ofNat 64 nY - (1 : BitVec 64)) = false)
    (hmnLe : BitVec.ult 256 ((BitVec.ofNat 64 nX - (1 : BitVec 64)) *
      (BitVec.ofNat 64 nY - (1 : BitVec 64))) = false) :
    (nX - 1) * (nY - 1) ≤ 256 ∧
    ((BitVec.ofNat 64 nX - (1 : BitVec 64)) * (BitVec.ofNat 64 nY - (1 : BitVec 64)) +
      (1 : BitVec 64)).toNat = (nX - 1) * (nY - 1) + 1 ∧
    BitVec.ofNat 64 nX - (1 : BitVec 64) + 1 = BitVec.ofNat 64 nX ∧
    BitVec.ofNat 64 nY - (1 : BitVec 64) + 1 = BitVec.ofNat 64 nY := by
  have hmNat : (BitVec.ofNat 64 nX - (1 : BitVec 64)).toNat = nX - 1 := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), show (1 : BitVec 64).toNat = 1 from rfl]
      omega)), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; rfl
  have hnNat : (BitVec.ofNat 64 nY - (1 : BitVec 64)).toNat = nY - 1 := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), show (1 : BitVec 64).toNat = 1 from rfl]
      omega)), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; rfl
  have hm64 : nX - 1 ≤ 64 := by
    simp only [BitVec.ult, decide_eq_false_iff_not] at hmLe
    rw [show (64 : BitVec 64).toNat = 64 from rfl, hmNat] at hmLe; omega
  have hn64 : nY - 1 ≤ 64 := by
    simp only [BitVec.ult, decide_eq_false_iff_not] at hnLe
    rw [show (64 : BitVec 64).toNat = 64 from rfl, hnNat] at hnLe; omega
  have hmnNat : ((BitVec.ofNat 64 nX - (1 : BitVec 64)) *
      (BitVec.ofNat 64 nY - (1 : BitVec 64))).toNat = (nX - 1) * (nY - 1) := by
    have h4096 : (nX - 1) * (nY - 1) ≤ 64 * 64 := Nat.mul_le_mul hm64 hn64
    rw [BitVec.toNat_mul, hmNat, hnNat, Nat.mod_eq_of_lt (by omega)]
  have hmn256 : (nX - 1) * (nY - 1) ≤ 256 := by
    simp only [BitVec.ult, decide_eq_false_iff_not] at hmnLe
    rw [show (256 : BitVec 64).toNat = 256 from rfl, hmnNat] at hmnLe; omega
  refine ⟨hmn256, ?_, by bv_omega, by bv_omega⟩
  rw [BitVec.toNat_add, hmnNat, show (1 : BitVec 64).toNat = 1 from rfl,
    Nat.mod_eq_of_lt (by omega)]

private theorem q_comp_op_poly_ok_pack {ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr xPtr yPtr
    paPtr pbPtr rzPtr radPtr ufPtr scResH : BitVec 64} {c0 nMN : Nat} {stS st4 st5 st6 : PoolState}
    {ar0 ar5 : ArenaState} {Px Py PA PB Rz Rad : FmpzPoly} {zx zy zr : CComplex} {scRes : Int}
    {dRes dX dY dPa dPb dRz dRad dUf : BitVec 64 → Prop} {R : Mem 64 → Prop} {m6 : Mem 64}
    (hwf6 : st6.Wf) (hExtS6 : stS.Extends st6) (hExt46 : st4.Extends st6)
    (hscRNe : scRes ≠ 0) (hscRD : BigInt.Denotes st6 scResH scRes) (hRzNe : Rz ≠ [])
    (hRadNe : Rad ≠ [])
    (hRzRt : evalZPolyC Rz (CComplex.cMul (CReal.ofRat (scRes : Rat), 0) zr) = (0, 0))
    (hRadIff : ∀ w, evalZPolyC Rad w = (0, 0) ↔ evalZPolyC Rz w = (0, 0))
    (hm6 : (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st6 ar5 s0 c0 ⋆ MemDom ar0.retired ⋆
      WithDom (FmpzPolyAtCap st5 paPtr PA Px.length) dPa ⋆
      WithDom (FmpzPolyAtCap st5 pbPtr PB Py.length) dPb ⋆
      WithDom (FmpzPolyAtCap st6 rzPtr Rz nMN) dRz ⋆
      WithDom (FmpzPolyAtCap st6 radPtr Rad nMN) dRad ⋆
      WithDom (FmpzPolySlotCap ufPtr nMN) dUf ⋆
      QqbarBinDomPre st4 resPtr xPtr yPtr Px Py zx zy dRes dX dY ⋆ R) m6) :
    CompOpPolyPost ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr xPtr yPtr rzPtr radPtr ufPtr
      scResH c0 nMN stS ar0 ar5 Px Py zx zy zr dRes dX dY dPa dPb dRz dRad dUf R 1#64 m6 := by
  have hD1 := sep_mono (P' := MemDom dPa) (fun _ h => h.2)
    (by framecalc using hm6 : (WithDom (FmpzPolyAtCap st5 paPtr PA Px.length) dPa ⋆ _) m6)
  have hD2 := sep_mono (P' := MemDom dPb) (fun _ h => h.2)
    (by framecalc using hD1 : (WithDom (FmpzPolyAtCap st5 pbPtr PB Py.length) dPb ⋆ _) m6)
  have hB6 := sep_mono (P' := QqbarBinDomPre st6 resPtr xPtr yPtr Px Py zx zy dRes dX dY)
    (fun _ h => q_binDomPre_mono hExt46 h)
    (by framecalc using hD2 : (QqbarBinDomPre st4 resPtr xPtr yPtr Px Py zx zy dRes dX dY ⋆ _) m6)
  exact ⟨st6, Or.inr rfl, hwf6, hExtS6,
    fun _ => ⟨Rz, Rad, scRes, hscRNe, hscRD, hRzNe, hRadNe, hRzRt, hRadIff, by framecalc using hB6⟩,
    fun h => absurd h (by decide)⟩

private theorem q_comp_op_ok0_to_frame {ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr xPtr yPtr
    ufPtr : BitVec 64} {c0 : Nat} {st0 stP : PoolState} {ar0 ar5 : ArenaState} {Px Py : FmpzPoly}
    {zx zy zr : CComplex} {dRes dX dY dPa dPb dRz dRad dUf : BitVec 64 → Prop} {R : Mem 64 → Prop}
    {mP : Mem 64} (hwfP : stP.Wf) (hExt0P : st0.Extends stP) (hwfAr5 : ar5.Wf)
    (hExt05 : ar0.clearRetired.Extends ar5)
    (hcov5 : ∀ j, ((dPa j ∨ dPb j ∨ dRz j ∨ dRad j) ∨ dUf j ∨ ar5.retired j) ↔
      inRange (ar0.bufPtr + BitVec.ofNat 64 ar0.top) (ar5.top - ar0.top) j)
    (hm : (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stP ar5 s0 c0 ⋆ MemDom ar0.retired ⋆
      MemDom dPa ⋆ MemDom dPb ⋆ MemDom dRz ⋆ MemDom dRad ⋆ MemDom dUf ⋆
      QqbarBinDomPre stP resPtr xPtr yPtr Px Py zx zy dRes dX dY ⋆ R) mP) :
    CompOpFramePost ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr xPtr yPtr ufPtr c0 st0 ar0
      Px Py zx zy zr dRes dX dY R 0#64 mP := by
  have hD5 := q_5dom_merge (by framecalc using hm :
    (MemDom dPa ⋆ MemDom dPb ⋆ MemDom dRz ⋆ MemDom dRad ⋆ MemDom dUf ⋆ _) mP)
  exact ⟨stP, ar5, Or.inl rfl, hwfP, hExt0P, hwfAr5, hExt05, fun h => absurd h (by decide),
    fun _ => ⟨fun j => dPa j ∨ dPb j ∨ dRz j ∨ dRad j ∨ dUf j,
      fun j => by simpa [or_assoc] using hcov5 j, by framecalc using hD5⟩⟩

private theorem q_comp_op_scr_null_pack {ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr xPtr yPtr
    rzPtr radPtr ufPtr : BitVec 64} {c0 u2 nMN : Nat} {st0 stP : PoolState} {ar0 ar5 : ArenaState}
    {Px Py Rz Rad : FmpzPoly} {zx zy zr : CComplex}
    {dRes dX dY dPa dPb dRz dRad dUf : BitVec 64 → Prop} {R : Mem 64 → Prop} {mS2 : Mem 64}
    (hwfP : stP.Wf) (hExt0P : st0.Extends stP) (hwfAr5 : ar5.Wf)
    (hExt05 : ar0.clearRetired.Extends ar5)
    (hcov5 : ∀ j, ((dPa j ∨ dPb j ∨ dRz j ∨ dRad j) ∨ dUf j ∨ ar5.retired j) ↔
      inRange (ar0.bufPtr + BitVec.ofNat 64 ar0.top) (ar5.top - ar0.top) j)
    (hmS2 : (ArbCtxPtrs arbPtr poolPtr stP (s0 + BitVec.ofNat 64 u2) (c0 - u2) ⋆ region s0 u2 ⋆
      CompOpLoopTail ctxPtr polyPtr arbPtr poolPtr arenaPtr resPtr xPtr yPtr rzPtr radPtr ufPtr
        nMN ar0 ar5 Px Py Rz Rad zx zy dRes dX dY dPa dPb dRz dRad dUf R stP) mS2) :
    CompOpScrPost ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr xPtr yPtr ufPtr c0 u2 st0 ar0
      Px Py zx zy zr dRes dX dY R 0#64 mS2 := by
  unfold CompOpLoopTail at hmS2
  have hC := qqbarCtxPtrs_of_arbCtx (by framecalc using hmS2 :
    (ArbCtxPtrs arbPtr poolPtr stP (s0 + BitVec.ofNat 64 u2) (c0 - u2) ⋆
      (cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
       cell64 (polyPtr + 8#64) arenaPtr ⋆ FlintArenaAt arenaPtr ar5 ⋆ _)) mS2)
  have hD1 := sep_mono (P' := MemDom dRz) (fun _ h => h.2)
    (by framecalc using hC : (WithDom (FmpzPolyAtCap stP rzPtr Rz nMN) dRz ⋆ _) mS2)
  have hD2 := sep_mono (P' := MemDom dRad) (fun _ h => h.2)
    (by framecalc using hD1 : (WithDom (FmpzPolyAtCap stP radPtr Rad nMN) dRad ⋆ _) mS2)
  have hD3 := sep_mono (P' := MemDom dUf) (fun _ h => h.2)
    (by framecalc using hD2 : (WithDom (FmpzPolySlotCap ufPtr nMN) dUf ⋆ _) mS2)
  have hDm := q_5dom_merge (by framecalc using hD3 :
    (MemDom dPa ⋆ MemDom dPb ⋆ MemDom dRz ⋆ MemDom dRad ⋆ MemDom dUf ⋆ _) mS2)
  exact ⟨stP, ar5, Or.inl rfl, hwfP, hExt0P, hwfAr5, hExt05, fun h => absurd h (by decide),
    fun _ => ⟨fun j => dPa j ∨ dPb j ∨ dRz j ∨ dRad j ∨ dUf j,
      fun j => by simpa [or_assoc] using hcov5 j, by framecalc using hDm⟩⟩

private theorem q_comp_op_op0_pack {ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr xPtr yPtr
    rzPtr radPtr ufPtr zwPtr scPtr isMul : BitVec 64} {c0 u2 nMN : Nat} {stL st1 : PoolState}
    {ar0 ar5 : ArenaState} {Px Py Rz Rad : FmpzPoly} {zx zy : CComplex} {scZ : Int}
    {encX encY vOp : AcbVal} {dRes dX dY dPa dPb dRz dRad dUf : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {m1 : Mem 64} (hwf1 : st1.Wf) (hExtL1 : stL.Extends st1)
    (hm1 : (ArbCtxPtrs arbPtr poolPtr st1 (s0 + BitVec.ofNat 64 u2) (c0 - u2) ⋆
      AcbAt st1 zwPtr encX ⋆ AcbAt st1 (zwPtr + 80#64) encY ⋆ AcbSlot (zwPtr + 160#64) ⋆
      AcbSlot (zwPtr + 240#64) ⋆ AcbSlot (zwPtr + 320#64) ⋆
      ArbAt stL scPtr (.ball (RatBall.point (scZ : Rat))) ⋆
      CompOpLoopTail ctxPtr polyPtr arbPtr poolPtr arenaPtr resPtr xPtr yPtr rzPtr radPtr ufPtr
        nMN ar0 ar5 Px Py Rz Rad zx zy dRes dX dY dPa dPb dRz dRad dUf R stL) m1) :
    CompOpStepOpPost ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr xPtr yPtr rzPtr radPtr
      ufPtr zwPtr scPtr isMul c0 u2 nMN stL ar0 ar5 Px Py Rz Rad zx zy scZ encX encY dRes dX dY
      dPa dPb dRz dRad dUf R 0#64 m1 := by
  have hS0 := q_acbAt_to_slot_sep (by framecalc using hm1 : (AcbAt st1 zwPtr encX ⋆ _) m1)
  have hS1 := q_acbAt_to_slot_sep (by framecalc using hS0 : (AcbAt st1 (zwPtr + 80#64) encY ⋆ _) m1)
  have hSc := sep_mono (P' := ArbAt st1 scPtr (.ball (RatBall.point (scZ : Rat))))
    (fun _ h => q_arbAt_mono hExtL1 h) (by framecalc using hS1 : (ArbAt stL scPtr _ ⋆ _) m1)
  have hT := q_comp_op_loopTail_mono (m := m1) hExtL1 (by framecalc using hSc)
  exact ⟨st1, vOp, Or.inl rfl, hwf1, hExtL1, fun h => absurd h (by decide),
    fun _ => by framecalc using hT⟩

private theorem q_comp_op_mul0_pack {ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr xPtr yPtr
    rzPtr radPtr ufPtr zwPtr scPtr : BitVec 64} {c0 u2 nMN : Nat} {stP stL st1 st2 : PoolState}
    {ar0 ar5 : ArenaState} {Px Py Rz Rad : FmpzPoly} {zx zy zr : CComplex} {scZ : Int}
    {encX encY vOp : AcbVal} {dRes dX dY dPa dPb dRz dRad dUf : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {m2 : Mem 64} (hwf2 : st2.Wf) (hExtPL : stP.Extends stL)
    (hExtL1 : stL.Extends st1) (hExt12 : st1.Extends st2)
    (hm2 : (ArbCtxPtrs arbPtr poolPtr st2 (s0 + BitVec.ofNat 64 u2) (c0 - u2) ⋆
      AcbAt st1 zwPtr encX ⋆ AcbAt st1 (zwPtr + 80#64) encY ⋆ AcbAt st2 (zwPtr + 160#64) vOp ⋆
      AcbSlot (zwPtr + 240#64) ⋆ AcbSlot (zwPtr + 320#64) ⋆
      ArbAt st2 scPtr (.ball (RatBall.point (scZ : Rat))) ⋆
      CompOpLoopTail ctxPtr polyPtr arbPtr poolPtr arenaPtr resPtr xPtr yPtr rzPtr radPtr ufPtr
        nMN ar0 ar5 Px Py Rz Rad zx zy dRes dX dY dPa dPb dRz dRad dUf R stL) m2) :
    CompOpLoopExitPost ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr xPtr yPtr rzPtr radPtr
      ufPtr zwPtr scPtr c0 u2 nMN stP ar0 ar5 Px Py Rz Rad zx zy zr scZ dRes dX dY dPa dPb dRz
      dRad dUf R 0#64 m2 := by
  have hS0 := q_acbAt_to_slot_sep (by framecalc using hm2 : (AcbAt st1 zwPtr encX ⋆ _) m2)
  have hS1 := q_acbAt_to_slot_sep (by framecalc using hS0 : (AcbAt st1 (zwPtr + 80#64) encY ⋆ _) m2)
  have hS2 := q_acbAt_to_slot_sep
    (by framecalc using hS1 : (AcbAt st2 (zwPtr + 160#64) vOp ⋆ _) m2)
  have hT := q_comp_op_loopTail_mono (m := m2) (PoolState.Extends.trans hExtL1 hExt12)
    (by framecalc using hS2)
  exact ⟨st2, Or.inl rfl, hwf2,
    PoolState.Extends.trans hExtPL (PoolState.Extends.trans hExtL1 hExt12),
    fun h => absurd h (by decide), fun _ => by framecalc using hT⟩

private theorem q_comp_op_ref_drop {ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr xPtr yPtr
    rzPtr radPtr ufPtr zwPtr scPtr : BitVec 64} {c0 u2 nMN : Nat} {st1 st2 st3 : PoolState}
    {ar0 ar5 : ArenaState} {Px Py Rz Rad : FmpzPoly} {zx zy : CComplex} {scZ : Int}
    {encX encY vOp vSc : AcbVal} {dRes dX dY dPa dPb dRz dRad dUf : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {m3 : Mem 64} (hExt12 : st1.Extends st2) (hExt23 : st2.Extends st3)
    (hm3 : (ArbCtxPtrs arbPtr poolPtr st3 (s0 + BitVec.ofNat 64 u2) (c0 - u2) ⋆
      AcbAt st1 zwPtr encX ⋆ AcbAt st1 (zwPtr + 80#64) encY ⋆ AcbAt st2 (zwPtr + 160#64) vOp ⋆
      AcbAt st3 (zwPtr + 240#64) vSc ⋆ AcbSlot (zwPtr + 320#64) ⋆
      ArbAt st3 scPtr (.ball (RatBall.point (scZ : Rat))) ⋆
      CompOpLoopTail ctxPtr polyPtr arbPtr poolPtr arenaPtr resPtr xPtr yPtr rzPtr radPtr ufPtr
        nMN ar0 ar5 Px Py Rz Rad zx zy dRes dX dY dPa dPb dRz dRad dUf R st3) m3) :
    (ArbCtxPtrs arbPtr poolPtr st3 (s0 + BitVec.ofNat 64 u2) (c0 - u2) ⋆
      AcbAt st3 zwPtr encX ⋆ AcbAt st3 (zwPtr + 80#64) encY ⋆ AcbSlot (zwPtr + 160#64) ⋆
      AcbSlot (zwPtr + 240#64) ⋆ AcbSlot (zwPtr + 320#64) ⋆
      ArbAt st3 scPtr (.ball (RatBall.point (scZ : Rat))) ⋆
      CompOpLoopTail ctxPtr polyPtr arbPtr poolPtr arenaPtr resPtr xPtr yPtr rzPtr radPtr ufPtr
        nMN ar0 ar5 Px Py Rz Rad zx zy dRes dX dY dPa dPb dRz dRad dUf R st3) m3 := by
  have hS2 := q_acbAt_to_slot_sep (by framecalc using hm3 : (AcbAt st2 (zwPtr + 160#64) vOp ⋆ _) m3)
  have hS3 := q_acbAt_to_slot_sep (by framecalc using hS2 : (AcbAt st3 (zwPtr + 240#64) vSc ⋆ _) m3)
  have hX3 := sep_mono (P' := AcbAt st3 zwPtr encX)
    (fun _ h => q_acbAt_mono (PoolState.Extends.trans hExt12 hExt23) h)
    (by framecalc using hS3 : (AcbAt st1 zwPtr encX ⋆ _) m3)
  have hY3 := sep_mono (P' := AcbAt st3 (zwPtr + 80#64) encY)
    (fun _ h => q_acbAt_mono (PoolState.Extends.trans hExt12 hExt23) h)
    (by framecalc using hX3 : (AcbAt st1 (zwPtr + 80#64) encY ⋆ _) m3)
  framecalc using hY3

private theorem q_comp_op_tail_to_ctx {ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr xPtr yPtr
    rzPtr radPtr ufPtr : BitVec 64} {c0 u2 nMN : Nat} {st : PoolState} {ar0 ar5 : ArenaState}
    {Px Py Rz Rad : FmpzPoly} {zx zy : CComplex}
    {dRes dX dY dPa dPb dRz dRad dUf : BitVec 64 → Prop} {R P : Mem 64 → Prop} {m : Mem 64}
    (hm : (ArbCtxPtrs arbPtr poolPtr st (s0 + BitVec.ofNat 64 u2) (c0 - u2) ⋆
      CompOpLoopTail ctxPtr polyPtr arbPtr poolPtr arenaPtr resPtr xPtr yPtr rzPtr radPtr ufPtr
        nMN ar0 ar5 Px Py Rz Rad zx zy dRes dX dY dPa dPb dRz dRad dUf R st ⋆ P) m) :
    (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar5
      (s0 + BitVec.ofNat 64 u2) (c0 - u2) ⋆ MemDom ar0.retired ⋆ MemDom dPa ⋆ MemDom dPb ⋆
      WithDom (FmpzPolyAtCap st rzPtr Rz nMN) dRz ⋆ WithDom (FmpzPolyAtCap st radPtr Rad nMN) dRad ⋆
      WithDom (FmpzPolySlotCap ufPtr nMN) dUf ⋆
      QqbarBinDomPre st resPtr xPtr yPtr Px Py zx zy dRes dX dY ⋆ P ⋆ R) m := by
  unfold CompOpLoopTail at hm
  have hC := qqbarCtxPtrs_of_arbCtx (by framecalc using hm :
    (ArbCtxPtrs arbPtr poolPtr st (s0 + BitVec.ofNat 64 u2) (c0 - u2) ⋆
      (cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
       cell64 (polyPtr + 8#64) arenaPtr ⋆ FlintArenaAt arenaPtr ar5 ⋆ _)) m)
  framecalc using hC

private theorem q_comp_op_sel0_to_scr {ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr xPtr yPtr
    ufPtr : BitVec 64} {c0 u2 : Nat} {st0 stSel : PoolState} {ar0 arSel : ArenaState}
    {Px Py : FmpzPoly} {zx zy zr : CComplex} {dRes dX dY dPa dPb dRz dRad dUfSel : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {mSel : Mem 64} (hwfSel : stSel.Wf) (hExt0Sel : st0.Extends stSel)
    (hwfArSel : arSel.Wf) (hExtArSel : ar0.clearRetired.Extends arSel)
    (hcovSel : ∀ j, ((dPa j ∨ dPb j ∨ dRz j ∨ dRad j) ∨ dUfSel j ∨ arSel.retired j) ↔
      inRange (ar0.bufPtr + BitVec.ofNat 64 ar0.top) (arSel.top - ar0.top) j)
    (hm : (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stSel arSel
      (s0 + BitVec.ofNat 64 u2) (c0 - u2) ⋆ region s0 u2 ⋆ MemDom ar0.retired ⋆
      MemDom dPa ⋆ MemDom dPb ⋆ MemDom dRz ⋆ MemDom dRad ⋆ MemDom dUfSel ⋆
      QqbarBinDomPre stSel resPtr xPtr yPtr Px Py zx zy dRes dX dY ⋆ R) mSel) :
    CompOpScrPost ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr xPtr yPtr ufPtr c0 u2 st0 ar0
      Px Py zx zy zr dRes dX dY R 0#64 mSel := by
  have hD5 := q_5dom_merge (by framecalc using hm :
    (MemDom dPa ⋆ MemDom dPb ⋆ MemDom dRz ⋆ MemDom dRad ⋆ MemDom dUfSel ⋆ _) mSel)
  exact ⟨stSel, arSel, Or.inl rfl, hwfSel, hExt0Sel, hwfArSel, hExtArSel,
    fun h => absurd h (by decide),
    fun _ => ⟨fun j => dPa j ∨ dPb j ∨ dRz j ∨ dRad j ∨ dUfSel j,
      fun j => by simpa [or_assoc] using hcovSel j, by framecalc using hD5⟩⟩

private theorem q_comp_op_sel_set_to_scr {ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr xPtr yPtr
    ufPtr zwPtr scPtr : BitVec 64} {c0 u2 allocR : Nat} {st0 stSel : PoolState}
    {ar0 arSel : ArenaState} {Px Py Uf' : FmpzPoly} {zx zy zr : CComplex} {scZ : Int} {vOp : AcbVal}
    {dRes dPR dER dX dY dPa dPb dRz dRad dUfSel : BitVec 64 → Prop} {R : Mem 64 → Prop}
    {mSet : Mem 64} (hzwEq : zwPtr = s0) (hscEq : scPtr = s0 + 400#64) (hu2 : u2 = 440)
    (hwfSel : stSel.Wf) (hExt0Sel : st0.Extends stSel) (hwfArSel : arSel.Wf)
    (hExtArSel : ar0.clearRetired.Extends arSel)
    (hcovSel : ∀ j, ((dPa j ∨ dPb j ∨ dRz j ∨ dRad j) ∨ dUfSel j ∨ arSel.retired j) ↔
      inRange (ar0.bufPtr + BitVec.ofNat 64 ar0.top) (arSel.top - ar0.top) j)
    (hdRes : ∀ j, dRes j ↔ dPR j ∨ dER j) (hUne : Uf' ≠ []) (hUev : evalZPolyC Uf' zr = (0, 0))
    (hCon : vOp.contains zr) (hUniq : ∀ w, vOp.contains w → evalZPolyC Uf' w = (0, 0) → w = zr)
    (hmSet : (WithDom (FmpzPolySlotCap resPtr allocR) dPR ⋆
      WithDom (AcbAt stSel (resPtr + 24#64) vOp) dER ⋆ AcbAt stSel (zwPtr + 160#64) vOp ⋆
      QqbarBinDomRest stSel resPtr xPtr yPtr Px Py zx zy dX dY ⋆
      QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stSel arSel
        (s0 + BitVec.ofNat 64 u2) (c0 - u2) ⋆ MemDom ar0.retired ⋆ AcbSlot zwPtr ⋆
      AcbSlot (zwPtr + 80#64) ⋆ AcbSlot (zwPtr + 240#64) ⋆ AcbSlot (zwPtr + 320#64) ⋆
      ArbAt stSel scPtr (.ball (RatBall.point (scZ : Rat))) ⋆
      WithDom (FmpzPolyAt stSel ufPtr Uf') dUfSel ⋆ MemDom dPa ⋆ MemDom dPb ⋆
      MemDom dRz ⋆ MemDom dRad ⋆ R) mSet) :
    CompOpScrPost ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr xPtr yPtr ufPtr c0 u2 st0 ar0
      Px Py zx zy zr dRes dX dY R 1#64 mSet := by
  have hP2S := q_acbAt_to_slot_sep
    (by framecalc using hmSet : (AcbAt stSel (zwPtr + 160#64) vOp ⋆ _) mSet)
  have hAS := q_arbAt_to_slot_sep (by framecalc using hP2S : (ArbAt stSel scPtr _ ⋆ _) mSet)
  have hRg := q_rejoin_acb5_arb1 (m := mSet) hzwEq hscEq hu2 (by framecalc using hAS)
  have hD4 := q_4dom_merge (by framecalc using hRg :
    (MemDom dPa ⋆ MemDom dPb ⋆ MemDom dRz ⋆ MemDom dRad ⋆ _) mSet)
  exact ⟨stSel, arSel, Or.inr rfl, hwfSel, hExt0Sel, hwfArSel, hExtArSel,
    fun _ => ⟨Uf', vOp, allocR, dPR, dER, dUfSel, fun j => dPa j ∨ dPb j ∨ dRz j ∨ dRad j,
      hdRes, hUne, hUev, hCon, hUniq,
      fun j => by simpa [or_left_comm, or_comm, or_assoc] using hcovSel j,
      by framecalc using hD4⟩, fun h => absurd h (by decide)⟩

private theorem q_comp_op_sel_ok_pack {ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr xPtr yPtr
    rzPtr radPtr ufPtr zwPtr scPtr : BitVec 64} {c0 u2 nMN allocU7 : Nat}
    {st0 stL st5 st6 : PoolState} {ar0 ar7 : ArenaState} {Px Py Rz Rad Uf' : FmpzPoly}
    {zx zy zr : CComplex} {scZ : Int} {vOp : AcbVal}
    {dRes dX dY dPa dPb dRz dRad dUf7 : BitVec 64 → Prop} {R : Mem 64 → Prop} {m6 : Mem 64}
    (hwf6 : st6.Wf) (hExt06 : st0.Extends st6) (hExtL6 : stL.Extends st6)
    (hwfAr7 : ar7.Wf) (hExt07 : ar0.clearRetired.Extends ar7)
    (hcov7 : ∀ j, ((dPa j ∨ dPb j ∨ dRz j ∨ dRad j) ∨ dUf7 j ∨ ar7.retired j) ↔
      inRange (ar0.bufPtr + BitVec.ofNat 64 ar0.top) (ar7.top - ar0.top) j)
    (hUne : Uf' ≠ []) (hUev : evalZPolyC Uf' zr = (0, 0)) (hCon : vOp.contains zr)
    (hUniq : ∀ w, vOp.contains w → evalZPolyC Uf' w = (0, 0) → w = zr)
    (hm6 : (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st6 ar7
      (s0 + BitVec.ofNat 64 u2) (c0 - u2) ⋆ MemDom ar0.retired ⋆ MemDom dPa ⋆ MemDom dPb ⋆
      AcbSlot zwPtr ⋆ AcbSlot (zwPtr + 80#64) ⋆ AcbAt stL (zwPtr + 160#64) vOp ⋆
      AcbSlot (zwPtr + 240#64) ⋆ AcbSlot (zwPtr + 320#64) ⋆
      ArbAt stL scPtr (.ball (RatBall.point (scZ : Rat))) ⋆
      WithDom (FmpzPolyAtCap st5 rzPtr Rz nMN) dRz ⋆
      WithDom (FmpzPolyAtCap stL radPtr Rad nMN) dRad ⋆
      WithDom (FmpzPolyAtCap st6 ufPtr Uf' allocU7) dUf7 ⋆
      QqbarBinDomPre stL resPtr xPtr yPtr Px Py zx zy dRes dX dY ⋆ R) m6) :
    CompOpSelPost ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr xPtr yPtr ufPtr zwPtr scPtr
      c0 u2 st0 ar0 Px Py zx zy zr scZ dRes dX dY dPa dPb dRz dRad R 1#64 m6 := by
  have hP6 := sep_mono (P' := AcbAt st6 (zwPtr + 160#64) vOp) (fun _ h => q_acbAt_mono hExtL6 h)
    (by framecalc using hm6 : (AcbAt stL (zwPtr + 160#64) vOp ⋆ _) m6)
  have hSc6 := sep_mono (P' := ArbAt st6 scPtr (.ball (RatBall.point (scZ : Rat))))
    (fun _ h => q_arbAt_mono hExtL6 h) (by framecalc using hP6 : (ArbAt stL scPtr _ ⋆ _) m6)
  have hB6 := sep_mono (P' := QqbarBinDomPre st6 resPtr xPtr yPtr Px Py zx zy dRes dX dY)
    (fun _ h => q_binDomPre_mono hExtL6 h)
    (by framecalc using hSc6 : (QqbarBinDomPre stL resPtr xPtr yPtr Px Py zx zy dRes dX dY ⋆ _) m6)
  have hD1 := sep_mono (P' := MemDom dRz) (fun _ h => h.2)
    (by framecalc using hB6 : (WithDom (FmpzPolyAtCap st5 rzPtr Rz nMN) dRz ⋆ _) m6)
  have hD2 := sep_mono (P' := MemDom dRad) (fun _ h => h.2)
    (by framecalc using hD1 : (WithDom (FmpzPolyAtCap stL radPtr Rad nMN) dRad ⋆ _) m6)
  have hUfAt := withDom_mono_pred (P' := FmpzPolyAt st6 ufPtr Uf')
    (fun _ h => fmpzPolyAtCap_to_at h)
    (by framecalc using hD2 : (WithDom (FmpzPolyAtCap st6 ufPtr Uf' allocU7) dUf7 ⋆ _) m6)
  exact ⟨st6, ar7, dUf7, Or.inr rfl, hwf6, hExt06, hwfAr7, hExt07, hcov7,
    fun _ => ⟨Uf', vOp, hUne, hUev, hCon, hUniq, by framecalc using hUfAt⟩,
    fun h => absurd h (by decide)⟩

private theorem q_comp_op_sel_op0_pack {ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr xPtr yPtr
    ufPtr zwPtr scPtr : BitVec 64} {c0 u2 : Nat} {st0 stL stS : PoolState} {ar0 arS : ArenaState}
    {Px Py : FmpzPoly} {zx zy zr : CComplex} {scZ : Int} {vOp : AcbVal}
    {dRes dX dY dPa dPb dRz dRad dUfS : BitVec 64 → Prop} {P3 P4 P5 R : Mem 64 → Prop} {m : Mem 64}
    (hzwEq : zwPtr = s0) (hscEq : scPtr = s0 + 400#64) (hu2 : u2 = 440)
    (hwfS : stS.Wf) (hExt0S : st0.Extends stS) (hExtLS : stL.Extends stS)
    (hwfArS : arS.Wf) (hExt0S_A : ar0.clearRetired.Extends arS)
    (hcovS : ∀ j, ((dPa j ∨ dPb j ∨ dRz j ∨ dRad j) ∨ dUfS j ∨ arS.retired j) ↔
      inRange (ar0.bufPtr + BitVec.ofNat 64 ar0.top) (arS.top - ar0.top) j)
    (hm : (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stS arS
      (s0 + BitVec.ofNat 64 u2) (c0 - u2) ⋆ MemDom ar0.retired ⋆ MemDom dPa ⋆ MemDom dPb ⋆
      AcbSlot zwPtr ⋆ AcbSlot (zwPtr + 80#64) ⋆ AcbAt stL (zwPtr + 160#64) vOp ⋆
      AcbSlot (zwPtr + 240#64) ⋆ AcbSlot (zwPtr + 320#64) ⋆
      ArbAt stL scPtr (.ball (RatBall.point (scZ : Rat))) ⋆
      WithDom P3 dRz ⋆ WithDom P4 dRad ⋆ WithDom P5 dUfS ⋆
      QqbarBinDomPre stL resPtr xPtr yPtr Px Py zx zy dRes dX dY ⋆ R) m) :
    CompOpSelPost ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr xPtr yPtr ufPtr zwPtr scPtr
      c0 u2 st0 ar0 Px Py zx zy zr scZ dRes dX dY dPa dPb dRz dRad R 0#64 m := by
  have hS2 := q_acbAt_to_slot_sep (by framecalc using hm : (AcbAt stL (zwPtr + 160#64) vOp ⋆ _) m)
  exact q_comp_op_sel_fail_pack hzwEq hscEq hu2 hwfS hExt0S hExtLS hwfArS hExt0S_A hcovS
    (by framecalc using hS2)

private theorem q_comp_op_mul_scale_pack {ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr xPtr
    yPtr isMul cxH cyH scResH : BitVec 64} {c0 : Nat} {st2 st3 : PoolState} {ar0 : ArenaState}
    {Px Py : FmpzPoly} {zx zy : CComplex} {cxZ cyZ : Int} {dRes dX dY : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {m3 : Mem 64} (hc0 : c0 < 2 ^ 58) (hs0 : 0 < s0.toNat)
    (hfit : s0.toNat + c0 < 2 ^ 64) (hmulNz : isMul ≠ 0#64) (hwf3 : st3.Wf)
    (hExt23 : st2.Extends st3) (hcxNe : cxZ ≠ 0) (hcyNe : cyZ ≠ 0)
    (hcxD : BigInt.Denotes st2 cxH cxZ) (hcyD : BigInt.Denotes st2 cyH cyZ)
    (hcxDvd : ∀ j, 1 ≤ j → j ≤ Px.length - 1 →
      Px.getD (Px.length - 1) 0 ∣ Px.getD (Px.length - 1 - j) 0 * polyIntPow cxZ j)
    (hcyDvd : ∀ j, 1 ≤ j → j ≤ Py.length - 1 →
      Py.getD (Py.length - 1) 0 ∣ Py.getD (Py.length - 1 - j) 0 * polyIntPow cyZ j)
    (hscM : scResH = 0#64 ∨ BigInt.Denotes st3 scResH (cxZ * cyZ))
    (hm3 : (BiPool.At poolPtr st3 ⋆ cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆
      cell64 polyPtr poolPtr ⋆ cell64 (polyPtr + 8#64) arenaPtr ⋆ cell64 arbPtr poolPtr ⋆
      cell64 (arbPtr + 8#64) s0 ⋆ cell64 (arbPtr + 16#64) (BitVec.ofNat 64 c0) ⋆
      FlintArenaAt arenaPtr ar0.clearRetired ⋆ region s0 c0 ⋆ MemDom ar0.retired ⋆
      QqbarBinDomPre st2 resPtr xPtr yPtr Px Py zx zy dRes dX dY ⋆ R) m3) :
    CompOpScalePost ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr xPtr yPtr isMul c0 st2 ar0
      Px Py zx zy dRes dX dY R scResH cxH cyH m3 := by
  have hC3 := qqbarCtxPtrs_pack (m := m3) hc0 hs0 hfit (by framecalc using hm3)
  have hB3 := sep_mono (P' := QqbarBinDomPre st3 resPtr xPtr yPtr Px Py zx zy dRes dX dY)
    (fun _ h => q_binDomPre_mono hExt23 h)
    (by framecalc using hC3 : (QqbarBinDomPre st2 resPtr xPtr yPtr Px Py zx zy dRes dX dY ⋆ _) m3)
  exact ⟨st3, hwf3, hExt23, hscM.imp_right fun hD =>
    ⟨cxZ * cyZ, cxZ, cyZ, Int.mul_ne_zero hcxNe hcyNe, hcxNe, hcyNe, hD,
     BigInt.Denotes.mono hExt23 hcxD, BigInt.Denotes.mono hExt23 hcyD,
     by simp only [hmulNz, ↓reduceIte], hcxDvd, hcyDvd⟩, by framecalc using hB3⟩

private theorem q_comp_op_lcm_scale_pack {ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr xPtr
    yPtr isMul scH : BitVec 64} {c0 : Nat} {st2 st5 : PoolState} {ar0 : ArenaState}
    {Px Py : FmpzPoly} {zx zy : CComplex} {cxZ cyZ : Int} {dRes dX dY : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {mM : Mem 64} (hc0 : c0 < 2 ^ 58) (hs0 : 0 < s0.toNat)
    (hfit : s0.toNat + c0 < 2 ^ 64) (hmul0 : isMul = 0#64) (hwf5 : st5.Wf)
    (hExt25 : st2.Extends st5) (hcxNe : cxZ ≠ 0) (hcyNe : cyZ ≠ 0)
    (hcxDvd : ∀ j, 1 ≤ j → j ≤ Px.length - 1 →
      Px.getD (Px.length - 1) 0 ∣ Px.getD (Px.length - 1 - j) 0 * polyIntPow cxZ j)
    (hcyDvd : ∀ j, 1 ≤ j → j ≤ Py.length - 1 →
      Py.getD (Py.length - 1) 0 ∣ Py.getD (Py.length - 1 - j) 0 * polyIntPow cyZ j)
    (hscM : scH = 0#64 ∨ BigInt.Denotes st5 scH
      (cxZ.ediv (Nat.gcd cxZ.natAbs cyZ.natAbs : Int) * cyZ))
    (hm5 : (BiPool.At poolPtr st5 ⋆ cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆
      cell64 polyPtr poolPtr ⋆ cell64 (polyPtr + 8#64) arenaPtr ⋆ cell64 arbPtr poolPtr ⋆
      cell64 (arbPtr + 8#64) s0 ⋆ cell64 (arbPtr + 16#64) (BitVec.ofNat 64 c0) ⋆
      FlintArenaAt arenaPtr ar0.clearRetired ⋆ region s0 c0 ⋆ MemDom ar0.retired ⋆
      QqbarBinDomPre st2 resPtr xPtr yPtr Px Py zx zy dRes dX dY ⋆ R) mM) :
    CompOpScalePost ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr xPtr yPtr isMul c0 st2 ar0
      Px Py zx zy dRes dX dY R scH scH scH mM := by
  obtain ⟨_, hscNe, hcxDvdSc, hcyDvdSc⟩ := q_lcm_scale_div hcxNe hcyNe
  have hC5 := qqbarCtxPtrs_pack (m := mM) hc0 hs0 hfit (by framecalc using hm5)
  have hB5 := sep_mono (P' := QqbarBinDomPre st5 resPtr xPtr yPtr Px Py zx zy dRes dX dY)
    (fun _ h => q_binDomPre_mono hExt25 h)
    (by framecalc using hC5 : (QqbarBinDomPre st2 resPtr xPtr yPtr Px Py zx zy dRes dX dY ⋆ _) mM)
  exact ⟨st5, hwf5, hExt25, hscM.imp_right fun hD =>
    ⟨_, _, _, hscNe, hscNe, hscNe, hD, hD, hD, by simp only [hmul0, ↓reduceIte, and_self],
     fun j hj1 hj2 => q_dvd_scale_lift (hcxDvd j hj1 hj2) hcxDvdSc,
     fun j hj1 hj2 => q_dvd_scale_lift (hcyDvd j hj1 hj2) hcyDvdSc⟩, by framecalc using hB5⟩

private theorem q_comp_op_alloc5_fail_pack {ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr xPtr
    yPtr rzPtr radPtr ufPtr scResH : BitVec 64} {c0 nMN : Nat} {stS : PoolState}
    {ar0 ar5 : ArenaState} {Px Py : FmpzPoly} {zx zy zr : CComplex}
    {dRes dX dY dPa dPb dRz dRad dUf : BitVec 64 → Prop} {PPa PPb PRz PRad PUf R : Mem 64 → Prop}
    {m : Mem 64} (hwfS : stS.Wf)
    (hPaDom : ∀ m', PPa m' → MemDom dPa m') (hPbDom : ∀ m', PPb m' → MemDom dPb m')
    (hRzDom : ∀ m', PRz m' → MemDom dRz m') (hRadDom : ∀ m', PRad m' → MemDom dRad m')
    (hUfDom : ∀ m', PUf m' → MemDom dUf m')
    (hm : (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stS ar5 s0 c0 ⋆ MemDom ar0.retired ⋆
      PPa ⋆ PPb ⋆ PRz ⋆ PRad ⋆ PUf ⋆
      QqbarBinDomPre stS resPtr xPtr yPtr Px Py zx zy dRes dX dY ⋆ R) m) :
    CompOpPolyPost ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr xPtr yPtr rzPtr radPtr ufPtr
      scResH c0 nMN stS ar0 ar5 Px Py zx zy zr dRes dX dY dPa dPb dRz dRad dUf R 0#64 m := by
  have h1 := sep_mono (P' := MemDom dPa) hPaDom (by framecalc using hm : (PPa ⋆ _) m)
  have h2 := sep_mono (P' := MemDom dPb) hPbDom (by framecalc using h1 : (PPb ⋆ _) m)
  have h3 := sep_mono (P' := MemDom dRz) hRzDom (by framecalc using h2 : (PRz ⋆ _) m)
  have h4 := sep_mono (P' := MemDom dRad) hRadDom (by framecalc using h3 : (PRad ⋆ _) m)
  have h5 := sep_mono (P' := MemDom dUf) hUfDom (by framecalc using h4 : (PUf ⋆ _) m)
  exact ⟨stS, Or.inl rfl, hwfS, PoolState.Extends.refl _, fun h => absurd h (by decide),
    fun _ => by framecalc using h5⟩

private theorem q_comp_op_loop_cert_pack {ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr xPtr yPtr
    rzPtr radPtr ufPtr zwPtr scPtr isMul : BitVec 64} {c0 u2 nMN : Nat}
    {stP stL st1 st2 st3 : PoolState} {ar0 ar5 : ArenaState} {Px Py Rz Rad : FmpzPoly}
    {zx zy zr : CComplex} {scZ : Int} {encX encY vOp vSc vD : AcbVal}
    {dRes dX dY dPa dPb dRz dRad dUf : BitVec 64 → Prop} {R : Mem 64 → Prop} {m3 : Mem 64}
    (hwf3 : st3.Wf) (hExtPL : stP.Extends stL) (hExtL3 : stL.Extends st3) (hExt23 : st2.Extends st3)
    (hzr : zr = if isMul = 0#64 then CComplex.cAdd zx zy else CComplex.cMul zx zy)
    (hConX : encX.contains zx) (hConY : encY.contains zy)
    (hvOp : ∀ u v, encX.contains u → encY.contains v →
      vOp.contains (if isMul = 0#64 then CComplex.cAdd u v else CComplex.cMul u v))
    (hvSc : ∀ u y, vOp.contains u → ArbVal.contains y (.ball (RatBall.point (scZ : Rat))) →
      vSc.contains (u.1 * y, u.2 * y))
    (hvD : ∀ u, vSc.contains u → vD.contains (evalZPolyC (zPolyDeriv Rad) u))
    (hDNe0 : ¬ vD.contains (0, 0))
    (hRadIff : ∀ z, evalZPolyC Rad z = (0, 0) ↔ evalZPolyC Rz z = (0, 0))
    (hRzRoot : evalZPolyC Rz (CComplex.cMul (CReal.ofRat (scZ : Rat), 0) zr) = (0, 0))
    (hm3 : (ArbCtxPtrs arbPtr poolPtr st3 (s0 + BitVec.ofNat 64 u2) (c0 - u2) ⋆
      AcbAt st1 zwPtr encX ⋆ AcbAt st1 (zwPtr + 80#64) encY ⋆ AcbAt st2 (zwPtr + 160#64) vOp ⋆
      AcbAt st3 (zwPtr + 240#64) vSc ⋆ AcbAt st3 (zwPtr + 320#64) vD ⋆
      ArbAt st3 scPtr (.ball (RatBall.point (scZ : Rat))) ⋆
      CompOpLoopTail ctxPtr polyPtr arbPtr poolPtr arenaPtr resPtr xPtr yPtr rzPtr radPtr ufPtr
        nMN ar0 ar5 Px Py Rz Rad zx zy dRes dX dY dPa dPb dRz dRad dUf R st3) m3) :
    CompOpLoopExitPost ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr xPtr yPtr rzPtr radPtr
      ufPtr zwPtr scPtr c0 u2 nMN stP ar0 ar5 Px Py Rz Rad zx zy zr scZ dRes dX dY dPa dPb dRz
      dRad dUf R 1#64 m3 := by
  obtain ⟨hConOp, hMulBox, hConSc, hIsoRz⟩ :=
    q_comp_op_loop_cert hzr hConX hConY hvOp hvSc hvD hDNe0 hRadIff hRzRoot
  have hS4 := q_acbAt_to_slot_sep (by framecalc using hm3 : (AcbAt st3 (zwPtr + 320#64) vD ⋆ _) m3)
  have hS0 := q_acbAt_to_slot_sep (by framecalc using hS4 : (AcbAt st1 zwPtr encX ⋆ _) m3)
  have hS1 := q_acbAt_to_slot_sep (by framecalc using hS0 : (AcbAt st1 (zwPtr + 80#64) encY ⋆ _) m3)
  have hP3 := sep_mono (P' := AcbAt st3 (zwPtr + 160#64) vOp) (fun _ h => q_acbAt_mono hExt23 h)
    (by framecalc using hS1 : (AcbAt st2 (zwPtr + 160#64) vOp ⋆ _) m3)
  exact ⟨st3, Or.inr rfl, hwf3, PoolState.Extends.trans hExtPL hExtL3,
    fun _ => ⟨vOp, vSc, hConOp, hMulBox, hConSc, hIsoRz, by framecalc using hP3⟩,
    fun h => absurd h (by decide)⟩

private def CompOpRefJoin (ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr xPtr yPtr rzPtr radPtr
    ufPtr zwPtr scPtr : BitVec 64) (c0 u2 nMN : Nat) (stL : PoolState) (ar0 ar5 : ArenaState)
    (Px Py Rz Rad : FmpzPoly) (zx zy : CComplex) (scZ : Int) (encX encY : AcbVal)
    (dRes dX dY dPa dPb dRz dRad dUf : BitVec 64 → Prop) (R : Mem 64 → Prop) (mRef : Mem 64) :
    Prop :=
  ∃ stR : PoolState, stR.Wf ∧ stL.Extends stR ∧
    (ArbCtxPtrs arbPtr poolPtr stR (s0 + BitVec.ofNat 64 u2) (c0 - u2) ⋆
     AcbAt stR zwPtr encX ⋆ AcbAt stR (zwPtr + 80#64) encY ⋆ AcbSlot (zwPtr + 160#64) ⋆
     AcbSlot (zwPtr + 240#64) ⋆ AcbSlot (zwPtr + 320#64) ⋆
     ArbAt stR scPtr (.ball (RatBall.point (scZ : Rat))) ⋆
     CompOpLoopTail ctxPtr polyPtr arbPtr poolPtr arenaPtr resPtr xPtr yPtr rzPtr radPtr ufPtr
       nMN ar0 ar5 Px Py Rz Rad zx zy dRes dX dY dPa dPb dRz dRad dUf R stR) mRef

private theorem q_comp_op_ref_drop_vD {ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr xPtr yPtr
    rzPtr radPtr ufPtr zwPtr scPtr : BitVec 64} {c0 u2 nMN : Nat} {stL st1 st2 st3 : PoolState}
    {ar0 ar5 : ArenaState} {Px Py Rz Rad : FmpzPoly} {zx zy : CComplex} {scZ : Int}
    {encX encY vOp vSc vD : AcbVal} {dRes dX dY dPa dPb dRz dRad dUf : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {m3 : Mem 64} (hwf3 : st3.Wf) (hExtL3 : stL.Extends st3)
    (hExt12 : st1.Extends st2) (hExt23 : st2.Extends st3)
    (hm3 : (ArbCtxPtrs arbPtr poolPtr st3 (s0 + BitVec.ofNat 64 u2) (c0 - u2) ⋆
      AcbAt st1 zwPtr encX ⋆ AcbAt st1 (zwPtr + 80#64) encY ⋆ AcbAt st2 (zwPtr + 160#64) vOp ⋆
      AcbAt st3 (zwPtr + 240#64) vSc ⋆ AcbAt st3 (zwPtr + 320#64) vD ⋆
      ArbAt st3 scPtr (.ball (RatBall.point (scZ : Rat))) ⋆
      CompOpLoopTail ctxPtr polyPtr arbPtr poolPtr arenaPtr resPtr xPtr yPtr rzPtr radPtr ufPtr
        nMN ar0 ar5 Px Py Rz Rad zx zy dRes dX dY dPa dPb dRz dRad dUf R st3) m3) :
    CompOpRefJoin ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr xPtr yPtr rzPtr radPtr ufPtr
      zwPtr scPtr c0 u2 nMN stL ar0 ar5 Px Py Rz Rad zx zy scZ encX encY dRes dX dY dPa dPb dRz
      dRad dUf R m3 := by
  have hS4 := q_acbAt_to_slot_sep (by framecalc using hm3 : (AcbAt st3 (zwPtr + 320#64) vD ⋆ _) m3)
  exact ⟨st3, hwf3, hExtL3, q_comp_op_ref_drop hExt12 hExt23 (by framecalc using hS4)⟩

private theorem q_comp_op_ref_x0_pack {ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr xPtr yPtr
    rzPtr radPtr ufPtr zwPtr scPtr : BitVec 64} {c0 u2 nMN : Nat} {stP stL stR stR2 : PoolState}
    {ar0 ar5 : ArenaState} {Px Py Rz Rad : FmpzPoly} {zx zy zr : CComplex} {scZ : Int}
    {encY : AcbVal} {dRes dX dY dPa dPb dRz dRad dUf : BitVec 64 → Prop} {R : Mem 64 → Prop}
    {mR2 : Mem 64} (hwfR2 : stR2.Wf) (hExtPL : stP.Extends stL) (hExtLR : stL.Extends stR)
    (hExtR2 : stR.Extends stR2)
    (hmR2 : (ArbCtxPtrs arbPtr poolPtr stR2 (s0 + BitVec.ofNat 64 u2) (c0 - u2) ⋆ AcbSlot zwPtr ⋆
      AcbAt stR (zwPtr + 80#64) encY ⋆ AcbSlot (zwPtr + 160#64) ⋆ AcbSlot (zwPtr + 240#64) ⋆
      AcbSlot (zwPtr + 320#64) ⋆ ArbAt stR2 scPtr (.ball (RatBall.point (scZ : Rat))) ⋆
      CompOpLoopTail ctxPtr polyPtr arbPtr poolPtr arenaPtr resPtr xPtr yPtr rzPtr radPtr ufPtr
        nMN ar0 ar5 Px Py Rz Rad zx zy dRes dX dY dPa dPb dRz dRad dUf R stR2) mR2) :
    CompOpLoopExitPost ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr xPtr yPtr rzPtr radPtr
      ufPtr zwPtr scPtr c0 u2 nMN stP ar0 ar5 Px Py Rz Rad zx zy zr scZ dRes dX dY dPa dPb dRz
      dRad dUf R 0#64 mR2 := by
  have hS1 := q_acbAt_to_slot_sep
    (by framecalc using hmR2 : (AcbAt stR (zwPtr + 80#64) encY ⋆ _) mR2)
  exact ⟨stR2, Or.inl rfl, hwfR2,
    PoolState.Extends.trans hExtPL (PoolState.Extends.trans hExtLR hExtR2),
    fun h => absurd h (by decide), fun _ => by framecalc using hS1⟩

private theorem q_comp_op_ref_y0_pack {ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr xPtr yPtr
    rzPtr radPtr ufPtr zwPtr scPtr : BitVec 64} {c0 u2 nMN : Nat}
    {stP stL stR stR2 stR3 : PoolState} {ar0 ar5 : ArenaState} {Px Py Rz Rad : FmpzPoly}
    {zx zy zr : CComplex} {scZ : Int} {encX2 : AcbVal}
    {dRes dX dY dPa dPb dRz dRad dUf : BitVec 64 → Prop} {R : Mem 64 → Prop} {mR3 : Mem 64}
    (hwfR3 : stR3.Wf) (hExtPL : stP.Extends stL) (hExtLR : stL.Extends stR)
    (hExtR2 : stR.Extends stR2) (hExtR3 : stR2.Extends stR3)
    (hmR3 : (ArbCtxPtrs arbPtr poolPtr stR3 (s0 + BitVec.ofNat 64 u2) (c0 - u2) ⋆
      AcbAt stR2 zwPtr encX2 ⋆ AcbSlot (zwPtr + 80#64) ⋆ AcbSlot (zwPtr + 160#64) ⋆
      AcbSlot (zwPtr + 240#64) ⋆ AcbSlot (zwPtr + 320#64) ⋆
      ArbAt stR3 scPtr (.ball (RatBall.point (scZ : Rat))) ⋆
      CompOpLoopTail ctxPtr polyPtr arbPtr poolPtr arenaPtr resPtr xPtr yPtr rzPtr radPtr ufPtr
        nMN ar0 ar5 Px Py Rz Rad zx zy dRes dX dY dPa dPb dRz dRad dUf R stR3) mR3) :
    CompOpLoopExitPost ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr xPtr yPtr rzPtr radPtr
      ufPtr zwPtr scPtr c0 u2 nMN stP ar0 ar5 Px Py Rz Rad zx zy zr scZ dRes dX dY dPa dPb dRz
      dRad dUf R 0#64 mR3 := by
  have hS0 := q_acbAt_to_slot_sep (by framecalc using hmR3 : (AcbAt stR2 zwPtr encX2 ⋆ _) mR3)
  exact ⟨stR3, Or.inl rfl, hwfR3, PoolState.Extends.trans hExtPL
    (PoolState.Extends.trans hExtLR (PoolState.Extends.trans hExtR2 hExtR3)),
    fun h => absurd h (by decide), fun _ => by framecalc using hS0⟩

private theorem q_comp_op_ref_y1_pack {ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr xPtr yPtr
    rzPtr radPtr ufPtr zwPtr scPtr pr : BitVec 64} {c0 u2 nMN : Nat}
    {stP stL stR stR2 stR3 : PoolState} {ar0 ar5 : ArenaState} {Px Py Rz Rad : FmpzPoly}
    {zx zy : CComplex} {scZ : Int} {encX2 encY2 : AcbVal}
    {dRes dX dY dPa dPb dRz dRad dUf : BitVec 64 → Prop} {R : Mem 64 → Prop} {mR3 : Mem 64}
    (hwfR3 : stR3.Wf) (hExtPL : stP.Extends stL) (hExtLR : stL.Extends stR)
    (hExtR2 : stR.Extends stR2) (hExtR3 : stR2.Extends stR3)
    (hpr128 : 128 ≤ pr.toNat) (hpr4096 : pr.toNat ≤ 4096) (hConX2 : encX2.contains zx)
    (hUniqX2 : ∀ w, encX2.contains w → evalZPolyC Px w = (0, 0) → w = zx)
    (hConY2 : encY2.contains zy)
    (hUniqY2 : ∀ w, encY2.contains w → evalZPolyC Py w = (0, 0) → w = zy)
    (hmR3 : (ArbCtxPtrs arbPtr poolPtr stR3 (s0 + BitVec.ofNat 64 u2) (c0 - u2) ⋆
      AcbAt stR2 zwPtr encX2 ⋆ AcbAt stR3 (zwPtr + 80#64) encY2 ⋆ AcbSlot (zwPtr + 160#64) ⋆
      AcbSlot (zwPtr + 240#64) ⋆ AcbSlot (zwPtr + 320#64) ⋆
      ArbAt stR3 scPtr (.ball (RatBall.point (scZ : Rat))) ⋆
      CompOpLoopTail ctxPtr polyPtr arbPtr poolPtr arenaPtr resPtr xPtr yPtr rzPtr radPtr ufPtr
        nMN ar0 ar5 Px Py Rz Rad zx zy dRes dX dY dPa dPb dRz dRad dUf R stR3) mR3) :
    8192 - (pr * 2#64).toNat < 8192 - pr.toNat ∧
    CompOpLoopInv ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr xPtr yPtr rzPtr radPtr ufPtr
      zwPtr scPtr c0 u2 nMN stP ar0 ar5 Px Py Rz Rad zx zy scZ dRes dX dY dPa dPb dRz dRad dUf R
      (pr * 2#64) mR3 := by
  have hX3 := sep_mono (P' := AcbAt stR3 zwPtr encX2) (fun _ h => q_acbAt_mono hExtR3 h)
    (by framecalc using hmR3 : (AcbAt stR2 zwPtr encX2 ⋆ _) mR3)
  have hpr2 : (pr * 2#64).toNat = pr.toNat * 2 := by
    rw [BitVec.toNat_mul, show (2#64 : BitVec 64).toNat = 2 from rfl, Nat.mod_eq_of_lt (by omega)]
  exact ⟨by omega, stR3, encX2, encY2, hwfR3, PoolState.Extends.trans hExtPL
    (PoolState.Extends.trans hExtLR (PoolState.Extends.trans hExtR2 hExtR3)),
    by omega, by omega, hConX2, hUniqX2, hConY2, hUniqY2, by framecalc using hX3⟩

private theorem q_comp_op_loop_break0 {ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr xPtr yPtr
    rzPtr radPtr ufPtr zwPtr scPtr : BitVec 64} {c0 u2 nMN : Nat} {stP stL : PoolState}
    {ar0 ar5 : ArenaState} {Px Py Rz Rad : FmpzPoly} {zx zy zr : CComplex} {scZ : Int}
    {encX encY : AcbVal} {dRes dX dY dPa dPb dRz dRad dUf : BitVec 64 → Prop} {R : Mem 64 → Prop}
    {mL : Mem 64} (hwfL : stL.Wf) (hExtPL : stP.Extends stL)
    (hmL : (ArbCtxPtrs arbPtr poolPtr stL (s0 + BitVec.ofNat 64 u2) (c0 - u2) ⋆
      AcbAt stL zwPtr encX ⋆ AcbAt stL (zwPtr + 80#64) encY ⋆ AcbSlot (zwPtr + 160#64) ⋆
      AcbSlot (zwPtr + 240#64) ⋆ AcbSlot (zwPtr + 320#64) ⋆
      ArbAt stL scPtr (.ball (RatBall.point (scZ : Rat))) ⋆
      CompOpLoopTail ctxPtr polyPtr arbPtr poolPtr arenaPtr resPtr xPtr yPtr rzPtr radPtr ufPtr
        nMN ar0 ar5 Px Py Rz Rad zx zy dRes dX dY dPa dPb dRz dRad dUf R stL) mL) :
    CompOpLoopExitPost ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr xPtr yPtr rzPtr radPtr
      ufPtr zwPtr scPtr c0 u2 nMN stP ar0 ar5 Px Py Rz Rad zx zy zr scZ dRes dX dY dPa dPb dRz
      dRad dUf R 0#64 mL := by
  have hS0 := q_acbAt_to_slot_sep (by framecalc using hmL : (AcbAt stL zwPtr encX ⋆ _) mL)
  have hS1 := q_acbAt_to_slot_sep (by framecalc using hS0 : (AcbAt stL (zwPtr + 80#64) encY ⋆ _) mL)
  exact ⟨stL, Or.inl rfl, hwfL, hExtPL, fun h => absurd h (by decide),
    fun _ => by framecalc using hS1⟩

private theorem q_comp_op_bufs5_prep {paPtr pbPtr rzPtr radPtr ufPtr : BitVec 64}
    {nX nY nMN : Nat} {aX aY aMN : Arg Val i64} {wsA wsB wsZ wsR wsU : List (BitVec 64)}
    {dPa dPb dRz dRad dUf : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (haX : aX.val.toNat = nX) (haY : aY.val.toNat = nY) (haMN : aMN.val.toNat = nMN)
    (hnX : nX ≠ 0) (hnY : nY ≠ 0) (hnMN : nMN ≠ 0)
    (hwsAL : wsA.length = if aX.val.toNat = 0 then 1 else aX.val.toNat)
    (hwsBL : wsB.length = if aY.val.toNat = 0 then 1 else aY.val.toNat)
    (hwsZL : wsZ.length = if aMN.val.toNat = 0 then 1 else aMN.val.toNat)
    (hwsRL : wsR.length = if aMN.val.toNat = 0 then 1 else aMN.val.toNat)
    (hwsUL : wsU.length = if aMN.val.toNat = 0 then 1 else aMN.val.toNat)
    (hm : (WithDom (FmpzPolyBufAt paPtr 0 wsA) dPa ⋆ WithDom (FmpzPolyBufAt pbPtr 0 wsB) dPb ⋆
      WithDom (FmpzPolyBufAt rzPtr 0 wsZ) dRz ⋆ WithDom (FmpzPolyBufAt radPtr 0 wsR) dRad ⋆
      WithDom (FmpzPolyBufAt ufPtr 0 wsU) dUf ⋆ R) m) :
    (WithDom (FmpzPolySlotCap paPtr nX) dPa ⋆ WithDom (FmpzPolySlotCap pbPtr nY) dPb ⋆
      WithDom (FmpzPolySlotCap rzPtr nMN) dRz ⋆ WithDom (FmpzPolySlotCap radPtr nMN) dRad ⋆
      WithDom (FmpzPolySlotCap ufPtr nMN) dUf ⋆ R) m :=
  q_bufs5_to_slots
    (by rw [hwsAL, haX]; simp [hnX]) (by rw [hwsBL, haY]; simp [hnY])
    (by rw [hwsZL, haMN]; simp [hnMN]) (by rw [hwsRL, haMN]; simp [hnMN])
    (by rw [hwsUL, haMN]; simp [hnMN]) hm

private theorem q_comp_op_scr_enter {ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr xPtr yPtr
    rzPtr radPtr ufPtr : BitVec 64} {c0 nMN : Nat} {stP : PoolState} {ar0 ar5 : ArenaState}
    {Px Py Rz Rad : FmpzPoly} {zx zy : CComplex}
    {dRes dX dY dPa dPb dRz dRad dUf : BitVec 64 → Prop} {R : Mem 64 → Prop} {mP : Mem 64}
    (hmP1 : (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stP ar5 s0 c0 ⋆
      MemDom ar0.retired ⋆ MemDom dPa ⋆ MemDom dPb ⋆ WithDom (FmpzPolyAtCap stP rzPtr Rz nMN) dRz ⋆
      WithDom (FmpzPolyAtCap stP radPtr Rad nMN) dRad ⋆ WithDom (FmpzPolySlotCap ufPtr nMN) dUf ⋆
      QqbarBinDomPre stP resPtr xPtr yPtr Px Py zx zy dRes dX dY ⋆ R) mP) :
    loadVal mP i64 (arbPtr + 8#64) = some s0 ∧
    loadVal mP i64 (arbPtr + 16#64) = some (BitVec.ofNat 64 c0) ∧
    (ArbCtxPtrs arbPtr poolPtr stP s0 c0 ⋆
     CompOpLoopTail ctxPtr polyPtr arbPtr poolPtr arenaPtr resPtr xPtr yPtr rzPtr radPtr ufPtr
       nMN ar0 ar5 Px Py Rz Rad zx zy dRes dX dY dPa dPb dRz dRad dUf R stP) mP := by
  have hAcP := qqbarCtxPtrs_to_arbCtx (by framecalc using hmP1 :
    (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stP ar5 s0 c0 ⋆ _) mP)
  refine ⟨arbCtxPtrs_load_scr hAcP, arbCtxPtrs_load_cap hAcP, ?_⟩
  unfold CompOpLoopTail; framecalc using hAcP

private theorem q_comp_op_rad_len_load {radPtr : BitVec 64} {nMN : Nat} {stP : PoolState}
    {Rad : FmpzPoly} {dRad : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (WithDom (FmpzPolyAtCap stP radPtr Rad nMN) dRad ⋆ R) m) :
    loadVal m i64 (radPtr + 8#64) = some (BitVec.ofNat 64 Rad.length) := by
  obtain ⟨_, _, _, _, _, _, _, _, hu⟩ := fmpzPolyAtCap_unpack (withDom_elim hm)
  exact loadVal_cell64 (by framecalc using hu)

private theorem q_comp_op_sel_l0_pack {ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr xPtr yPtr
    rzPtr radPtr ufPtr zwPtr scPtr : BitVec 64} {c0 u2 nMN : Nat} {st0 stL : PoolState}
    {ar0 ar5 : ArenaState} {Px Py Rz Rad : FmpzPoly} {zx zy zr : CComplex} {scZ : Int}
    {dRes dX dY dPa dPb dRz dRad dUf : BitVec 64 → Prop} {R : Mem 64 → Prop} {mL : Mem 64}
    (hzwEq : zwPtr = s0) (hscEq : scPtr = s0 + 400#64) (hu2 : u2 = 440)
    (hwfL : stL.Wf) (hExt0L : st0.Extends stL) (hwfAr5 : ar5.Wf)
    (hExt05 : ar0.clearRetired.Extends ar5)
    (hcov5 : ∀ j, ((dPa j ∨ dPb j ∨ dRz j ∨ dRad j) ∨ dUf j ∨ ar5.retired j) ↔
      inRange (ar0.bufPtr + BitVec.ofNat 64 ar0.top) (ar5.top - ar0.top) j)
    (hmL0 : (ArbCtxPtrs arbPtr poolPtr stL (s0 + BitVec.ofNat 64 u2) (c0 - u2) ⋆
      AcbSlot zwPtr ⋆ AcbSlot (zwPtr + 80#64) ⋆ AcbSlot (zwPtr + 160#64) ⋆
      AcbSlot (zwPtr + 240#64) ⋆ AcbSlot (zwPtr + 320#64) ⋆
      ArbAt stL scPtr (.ball (RatBall.point (scZ : Rat))) ⋆
      CompOpLoopTail ctxPtr polyPtr arbPtr poolPtr arenaPtr resPtr xPtr yPtr rzPtr radPtr ufPtr
        nMN ar0 ar5 Px Py Rz Rad zx zy dRes dX dY dPa dPb dRz dRad dUf R stL) mL) :
    CompOpSelPost ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr xPtr yPtr ufPtr zwPtr scPtr
      c0 u2 st0 ar0 Px Py zx zy zr scZ dRes dX dY dPa dPb dRz dRad R 0#64 mL := by
  have hC0 := q_comp_op_tail_to_ctx (m := mL) (by framecalc using hmL0)
  exact q_comp_op_sel_fail_pack hzwEq hscEq hu2 hwfL hExt0L (PoolState.Extends.refl _) hwfAr5
    hExt05 hcov5 (by framecalc using hC0)

private theorem q_comp_op_sel_unsc0_pack {ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr xPtr
    yPtr rzPtr radPtr ufPtr zwPtr scPtr : BitVec 64} {c0 u2 nMN allocU7 : Nat}
    {st0 stL st5 st6 : PoolState} {ar0 ar5 ar6 ar7 : ArenaState} {Px Py Rz Rad : FmpzPoly}
    {zx zy zr : CComplex} {scZ : Int} {vOp : AcbVal}
    {dRes dX dY dPa dPb dRz dRad dUf6 dUf7 : BitVec 64 → Prop} {R : Mem 64 → Prop} {m6 : Mem 64}
    (hzwEq : zwPtr = s0) (hscEq : scPtr = s0 + 400#64) (hu2 : u2 = 440)
    (hwfAr : ar0.Wf) (hwf6 : st6.Wf) (hExt05 : st0.Extends st5) (hExtL5 : stL.Extends st5)
    (hExt56S : st5.Extends st6) (hwfAr7 : ar7.Wf) (hExt05A : ar0.clearRetired.Extends ar5)
    (hExt56 : ar5.Extends ar6) (hExt67 : ar6.Extends ar7) (hCons67 : ar6.Conserves ar7 dUf6 dUf7)
    (hcov6 : ∀ j, ((dPa j ∨ dPb j ∨ dRz j ∨ dRad j) ∨ dUf6 j ∨ ar6.retired j) ↔
      inRange (ar0.bufPtr + BitVec.ofNat 64 ar0.top) (ar6.top - ar0.top) j)
    (hm6 : (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st6 ar7
      (s0 + BitVec.ofNat 64 u2) (c0 - u2) ⋆ MemDom ar0.retired ⋆ MemDom dPa ⋆ MemDom dPb ⋆
      AcbSlot zwPtr ⋆ AcbSlot (zwPtr + 80#64) ⋆ AcbAt stL (zwPtr + 160#64) vOp ⋆
      AcbSlot (zwPtr + 240#64) ⋆ AcbSlot (zwPtr + 320#64) ⋆
      ArbAt stL scPtr (.ball (RatBall.point (scZ : Rat))) ⋆
      WithDom (FmpzPolyAtCap st5 rzPtr Rz nMN) dRz ⋆
      WithDom (FmpzPolyAtCap stL radPtr Rad nMN) dRad ⋆
      WithDom (FmpzPolySlotCap ufPtr allocU7) dUf7 ⋆
      QqbarBinDomPre stL resPtr xPtr yPtr Px Py zx zy dRes dX dY ⋆ R) m6) :
    CompOpSelPost ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr xPtr yPtr ufPtr zwPtr scPtr
      c0 u2 st0 ar0 Px Py zx zy zr scZ dRes dX dY dPa dPb dRz dRad R 0#64 m6 :=
  q_comp_op_sel_op0_pack hzwEq hscEq hu2 hwf6 (PoolState.Extends.trans hExt05 hExt56S)
    (PoolState.Extends.trans hExtL5 hExt56S) hwfAr7
    (ArenaState.Extends.trans (ArenaState.Extends.trans hExt05A hExt56) hExt67)
    (q_arena_frame_conserve hwfAr (ArenaState.Extends.trans hExt05A hExt56) hExt67 hwfAr7
      hCons67 hcov6) (by framecalc using hm6)

private theorem q_comp_op_sel_sqf0_pack {ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr xPtr
    yPtr rzPtr radPtr ufPtr zwPtr scPtr : BitVec 64} {c0 u2 nMN allocU6 : Nat}
    {st0 stL st5 : PoolState} {ar0 ar5 ar6 : ArenaState} {Px Py Rz Rad : FmpzPoly}
    {zx zy zr : CComplex} {scZ : Int} {vOp : AcbVal}
    {dRes dX dY dPa dPb dRz dRad dUf dUf6 : BitVec 64 → Prop} {R : Mem 64 → Prop} {m5 : Mem 64}
    (hzwEq : zwPtr = s0) (hscEq : scPtr = s0 + 400#64) (hu2 : u2 = 440)
    (hwfAr : ar0.Wf) (hwf5 : st5.Wf) (hExt0L : st0.Extends stL) (hExtL5 : stL.Extends st5)
    (hwfAr6 : ar6.Wf) (hExt05A : ar0.clearRetired.Extends ar5) (hExt56 : ar5.Extends ar6)
    (hCons56 : ar5.Conserves ar6 dUf dUf6)
    (hcov5 : ∀ j, ((dPa j ∨ dPb j ∨ dRz j ∨ dRad j) ∨ dUf j ∨ ar5.retired j) ↔
      inRange (ar0.bufPtr + BitVec.ofNat 64 ar0.top) (ar5.top - ar0.top) j)
    (hm5 : (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st5 ar6
      (s0 + BitVec.ofNat 64 u2) (c0 - u2) ⋆ MemDom ar0.retired ⋆ MemDom dPa ⋆ MemDom dPb ⋆
      AcbSlot zwPtr ⋆ AcbSlot (zwPtr + 80#64) ⋆ AcbAt stL (zwPtr + 160#64) vOp ⋆
      AcbSlot (zwPtr + 240#64) ⋆ AcbSlot (zwPtr + 320#64) ⋆
      ArbAt stL scPtr (.ball (RatBall.point (scZ : Rat))) ⋆
      WithDom (FmpzPolyAtCap st5 rzPtr Rz nMN) dRz ⋆
      WithDom (FmpzPolyAtCap stL radPtr Rad nMN) dRad ⋆
      WithDom (FmpzPolySlotCap ufPtr allocU6) dUf6 ⋆
      QqbarBinDomPre stL resPtr xPtr yPtr Px Py zx zy dRes dX dY ⋆ R) m5) :
    CompOpSelPost ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr xPtr yPtr ufPtr zwPtr scPtr
      c0 u2 st0 ar0 Px Py zx zy zr scZ dRes dX dY dPa dPb dRz dRad R 0#64 m5 :=
  q_comp_op_sel_op0_pack hzwEq hscEq hu2 hwf5 (PoolState.Extends.trans hExt0L hExtL5) hExtL5
    hwfAr6 (ArenaState.Extends.trans hExt05A hExt56)
    (q_arena_frame_conserve hwfAr hExt05A hExt56 hwfAr6 hCons56 hcov5) (by framecalc using hm5)

private theorem q_comp_op_entry_loads {ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr xPtr
    yPtr : BitVec 64} {c0 : Nat} {st : PoolState} {ar : ArenaState} {Px Py : FmpzPoly}
    {zx zy : CComplex} {dRes dX dY : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar s0 c0 ⋆
      QqbarBinDomPre st resPtr xPtr yPtr Px Py zx zy dRes dX dY ⋆ R) m) :
    c0 < 2 ^ 58 ∧ 0 < s0.toNat ∧ s0.toNat + c0 < 2 ^ 64 ∧
    loadVal m i64 ctxPtr = some polyPtr ∧ loadVal m i64 (polyPtr + 8#64) = some arenaPtr ∧
    loadVal m i64 polyPtr = some poolPtr ∧ loadVal m i64 (ctxPtr + 8#64) = some arbPtr ∧
    loadVal m i64 (arenaPtr + 8#64) = some (BitVec.ofNat 64 ar.top) ∧
    (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar.clearRetired s0 c0 ⋆
      QqbarBinDomPre st resPtr xPtr yPtr Px Py zx zy dRes dX dY ⋆ (MemDom ar.retired ⋆ R)) m := by
  have hm0 : (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar s0 c0 ⋆
      (QqbarBinDomPre st resPtr xPtr yPtr Px Py zx zy dRes dX dY ⋆ R)) m := by framecalc using hm
  obtain ⟨hc0, hs0, hfit, _⟩ := qqbarCtxPtrs_unpack hm0
  have hP := q_qqbarCtxPtrs_load_poly hm0; have hA := q_qqbarCtxPtrs_load_arena hm0
  have hPl := q_qqbarCtxPtrs_load_pool hm0; have hArb := q_qqbarCtxPtrs_load_arb hm0
  have hmEnt := qqbarCtxPtrs_enter_frame hm0
  obtain ⟨_, _, _, huEnt⟩ := qqbarCtxPtrs_unpack (by framecalc using hmEnt :
    (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar.clearRetired s0 c0 ⋆ _) m)
  have hldTop : loadVal m i64 (arenaPtr + 8#64) = some (BitVec.ofNat 64 ar.top) := by
    unfold FlintArenaAt at huEnt; dsimp only [ArenaState.clearRetired] at huEnt
    exact loadVal_cell64 (by framecalc using huEnt)
  exact ⟨hc0, hs0, hfit, hP, hA, hPl, hArb, hldTop, by framecalc using hmEnt⟩

private theorem q_comp_op_unsc_prep {ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr xPtr yPtr
    rzPtr radPtr ufPtr zwPtr scPtr : BitVec 64} {c0 u2 nMN allocU6 : Nat}
    {stL st5 : PoolState} {ar0 ar6 : ArenaState} {Px Py Rz Rad Uf : FmpzPoly} {zx zy : CComplex}
    {scZ : Int} {vOp vSc' : AcbVal} {dRes dX dY dPa dPb dRz dRad dUf6 : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {m5 : Mem 64}
    (hm5 : (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st5 ar6
      (s0 + BitVec.ofNat 64 u2) (c0 - u2) ⋆ WithDom (FmpzPolyAtCap st5 ufPtr Uf allocU6) dUf6 ⋆
      WithDom (FmpzPolyAtCap st5 rzPtr Rz nMN) dRz ⋆ AcbAt st5 (zwPtr + 240#64) vSc' ⋆
      MemDom ar0.retired ⋆ MemDom dPa ⋆ MemDom dPb ⋆
      WithDom (FmpzPolyAtCap stL radPtr Rad nMN) dRad ⋆
      QqbarBinDomPre stL resPtr xPtr yPtr Px Py zx zy dRes dX dY ⋆ AcbSlot zwPtr ⋆
      AcbSlot (zwPtr + 80#64) ⋆ AcbAt stL (zwPtr + 160#64) vOp ⋆ AcbSlot (zwPtr + 320#64) ⋆
      ArbAt stL scPtr (.ball (RatBall.point (scZ : Rat))) ⋆ R) m5) :
    loadVal m5 i64 ctxPtr = some polyPtr ∧
    (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st5 ar6
      (s0 + BitVec.ofNat 64 u2) (c0 - u2) ⋆ WithDom (FmpzPolyAtCap st5 ufPtr Uf allocU6) dUf6 ⋆
      (WithDom (FmpzPolyAtCap st5 rzPtr Rz nMN) dRz ⋆ AcbSlot (zwPtr + 240#64) ⋆
       MemDom ar0.retired ⋆ MemDom dPa ⋆ MemDom dPb ⋆
       WithDom (FmpzPolyAtCap stL radPtr Rad nMN) dRad ⋆
       QqbarBinDomPre stL resPtr xPtr yPtr Px Py zx zy dRes dX dY ⋆ AcbSlot zwPtr ⋆
       AcbSlot (zwPtr + 80#64) ⋆ AcbAt stL (zwPtr + 160#64) vOp ⋆ AcbSlot (zwPtr + 320#64) ⋆
       ArbAt stL scPtr (.ball (RatBall.point (scZ : Rat))) ⋆ R)) m5 := by
  have hP := q_qqbarCtxPtrs_load_poly (m := m5) (by framecalc using hm5 :
    (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st5 ar6
      (s0 + BitVec.ofNat 64 u2) (c0 - u2) ⋆ _) m5)
  have hS := q_acbAt_to_slot_sep (by framecalc using hm5 : (AcbAt st5 (zwPtr + 240#64) vSc' ⋆ _) m5)
  exact ⟨hP, by framecalc using hS⟩

private theorem q_comp_op_mul_arb_step {rs : List Ty} {Γ : Env}
    {ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr xPtr yPtr rzPtr radPtr ufPtr zwPtr scPtr :
      BitVec 64} {c0 u2 nMN : Nat} {stP stL st1 : PoolState} {ar0 ar5 : ArenaState}
    {Px Py Rz Rad : FmpzPoly} {zx zy zr : CComplex} {scZ : Int} {encX encY vOp : AcbVal}
    {dRes dX dY dPa dPb dRz dRad dUf : BitVec 64 → Prop} {R : Mem 64 → Prop} {mOp : Mem 64}
    {wpArg : Arg Val i64} {Q : Post rs} {X : XPost} {k : Tup Val [i64] → Expr Val Cont rs}
    (hAcbMulArb : Γ.Has "acb_mul_arb" acbMulArbFullSpec)
    (hwf1 : st1.Wf) (hExtPL : stP.Extends stL) (hExtL1 : stL.Extends st1)
    (hm1 : (ArbCtxPtrs arbPtr poolPtr st1 (s0 + BitVec.ofNat 64 u2) (c0 - u2) ⋆
      AcbAt st1 zwPtr encX ⋆ AcbAt st1 (zwPtr + 80#64) encY ⋆ AcbAt st1 (zwPtr + 160#64) vOp ⋆
      AcbSlot (zwPtr + 240#64) ⋆ AcbSlot (zwPtr + 320#64) ⋆
      ArbAt stL scPtr (.ball (RatBall.point (scZ : Rat))) ⋆
      CompOpLoopTail ctxPtr polyPtr arbPtr poolPtr arenaPtr resPtr xPtr yPtr rzPtr radPtr ufPtr
        nMN ar0 ar5 Px Py Rz Rad zx zy dRes dX dY dPa dPb dRz dRad dUf R stL) mOp)
    (hK : ∀ (rc : BitVec 64) (st2 : PoolState) (vSc : AcbVal) (m2 : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → st2.Wf → st1.Extends st2 →
      (rc = 1#64 → (∀ u y, vOp.contains u →
          ArbVal.contains y (.ball (RatBall.point (scZ : Rat))) → vSc.contains (u.1 * y, u.2 * y)) →
        (ArbCtxPtrs arbPtr poolPtr st2 (s0 + BitVec.ofNat 64 u2) (c0 - u2) ⋆
         AcbSlot (zwPtr + 320#64) ⋆ AcbAt st2 (zwPtr + 240#64) vSc ⋆
         ArbAt st2 scPtr (.ball (RatBall.point (scZ : Rat))) ⋆
         CompOpLoopTail ctxPtr polyPtr arbPtr poolPtr arenaPtr resPtr xPtr yPtr rzPtr radPtr ufPtr
           nMN ar0 ar5 Px Py Rz Rad zx zy dRes dX dY dPa dPb dRz dRad dUf R st2 ⋆
         (AcbAt st1 zwPtr encX ⋆ AcbAt st1 (zwPtr + 80#64) encY ⋆
          AcbAt st2 (zwPtr + 160#64) vOp)) m2 →
        wp Γ Q X (k (1#64, ())) m2) ∧
      (rc = 0#64 →
        CompOpLoopExitPost ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr xPtr yPtr rzPtr radPtr
          ufPtr zwPtr scPtr c0 u2 nMN stP ar0 ar5 Px Py Rz Rad zx zy zr scZ dRes dX dY dPa dPb
          dRz dRad dUf R 0#64 m2 → wp Γ Q X (k (0#64, ())) m2)) :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "acb_mul_arb"
      (Arg.var arbPtr, Arg.var (zwPtr + 240#64), Arg.var (zwPtr + 160#64),
       Arg.var scPtr, wpArg, ()) k) mOp := by
  have hSc1 := sep_mono (P' := ArbAt st1 scPtr (.ball (RatBall.point (scZ : Rat))))
    (fun _ h => q_arbAt_mono hExtL1 h) (by framecalc using hm1 : (ArbAt stL scPtr _ ⋆ _) mOp)
  refine q_acb_mul_arb_disj_step hAcbMulArb hwf1 (by framecalc using hSc1)
    (fun rcM st2 vSc m2 h01 hwf2 hExt12 => ⟨fun h1M hvSc hm2 => ?_, fun h0M hm2 => ?_⟩)
  · subst h1M
    have hT2 := q_comp_op_loopTail_mono (m := m2) (PoolState.Extends.trans hExtL1 hExt12)
      (by framecalc using hm2)
    exact (hK 1#64 st2 vSc m2 h01 hwf2 hExt12).1 rfl hvSc (by framecalc using hT2)
  · subst h0M
    exact (hK 0#64 st2 vSc m2 h01 hwf2 hExt12).2 rfl
      (q_comp_op_mul0_pack hwf2 hExtPL hExtL1 hExt12 (by framecalc using hm2))

private theorem q_comp_op_select_sqfree_step {rs : List Ty} {Γ : Env}
    {ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr xPtr yPtr rzPtr radPtr ufPtr zwPtr scPtr :
      BitVec 64} {c0 u2 nMN : Nat} {st0 stL : PoolState} {ar0 ar5 : ArenaState}
    {Px Py Rz Rad : FmpzPoly} {zx zy zr : CComplex} {scZ : Int} {vOp vSc : AcbVal}
    {dRes dX dY dPa dPb dRz dRad dUf : BitVec 64 → Prop} {R : Mem 64 → Prop} {mL : Mem 64}
    {Q : Post rs} {X : XPost} {k : Tup Val [i64] → Expr Val Cont rs}
    (hSelSqf : Γ.Has "qqbar_select_sqfree_factor" qqbarSelectSqfreeFactorSpec)
    (hzwEq : zwPtr = s0) (hscEq : scPtr = s0 + 400#64) (hu2 : u2 = 440)
    (hwfAr : ar0.Wf) (hwfL : stL.Wf) (hExt0L : st0.Extends stL) (hwfAr5 : ar5.Wf)
    (hExt05 : ar0.clearRetired.Extends ar5)
    (hcov5 : ∀ j, ((dPa j ∨ dPb j ∨ dRz j ∨ dRad j) ∨ dUf j ∨ ar5.retired j) ↔
      inRange (ar0.bufPtr + BitVec.ofNat 64 ar0.top) (ar5.top - ar0.top) j)
    (hRzNe : Rz ≠ [])
    (hRzRoot : evalZPolyC Rz (CComplex.cMul (CReal.ofRat (scZ : Rat), 0) zr) = (0, 0))
    (hConSc : vSc.contains (CComplex.cMul (CReal.ofRat (scZ : Rat), 0) zr))
    (hIsoRz : ∀ w, vSc.contains w → evalZPolyC Rz w = (0, 0) →
      w = CComplex.cMul (CReal.ofRat (scZ : Rat), 0) zr)
    (hmL1 : (ArbCtxPtrs arbPtr poolPtr stL (s0 + BitVec.ofNat 64 u2) (c0 - u2) ⋆ AcbSlot zwPtr ⋆
      AcbSlot (zwPtr + 80#64) ⋆ AcbAt stL (zwPtr + 160#64) vOp ⋆ AcbAt stL (zwPtr + 240#64) vSc ⋆
      AcbSlot (zwPtr + 320#64) ⋆ ArbAt stL scPtr (.ball (RatBall.point (scZ : Rat))) ⋆
      CompOpLoopTail ctxPtr polyPtr arbPtr poolPtr arenaPtr resPtr xPtr yPtr rzPtr radPtr ufPtr
        nMN ar0 ar5 Px Py Rz Rad zx zy dRes dX dY dPa dPb dRz dRad dUf R stL) mL)
    (hK : ∀ (rc : BitVec 64) (st5 : PoolState) (ar6 : ArenaState) (allocU6 : Nat)
      (dUf6 : BitVec 64 → Prop) (m5 : Mem 64), (rc = 0#64 ∨ rc = 1#64) → st5.Wf → stL.Extends st5 →
      ar6.Wf → ar5.Extends ar6 → ar5.Conserves ar6 dUf dUf6 →
      (rc = 1#64 → ∀ Uf : FmpzPoly, Uf ≠ [] →
        evalZPolyC Uf (CComplex.cMul (CReal.ofRat (scZ : Rat), 0) zr) = (0, 0) →
        (∀ w, evalZPolyC Uf w = (0, 0) → evalZPolyC Rz w = (0, 0)) →
        loadVal m5 i64 ctxPtr = some polyPtr →
        (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st5 ar6
          (s0 + BitVec.ofNat 64 u2) (c0 - u2) ⋆ WithDom (FmpzPolyAtCap st5 ufPtr Uf allocU6) dUf6 ⋆
          (WithDom (FmpzPolyAtCap st5 rzPtr Rz nMN) dRz ⋆ AcbSlot (zwPtr + 240#64) ⋆
           MemDom ar0.retired ⋆ MemDom dPa ⋆ MemDom dPb ⋆
           WithDom (FmpzPolyAtCap stL radPtr Rad nMN) dRad ⋆
           QqbarBinDomPre stL resPtr xPtr yPtr Px Py zx zy dRes dX dY ⋆ AcbSlot zwPtr ⋆
           AcbSlot (zwPtr + 80#64) ⋆ AcbAt stL (zwPtr + 160#64) vOp ⋆ AcbSlot (zwPtr + 320#64) ⋆
           ArbAt stL scPtr (.ball (RatBall.point (scZ : Rat))) ⋆ R)) m5 →
        wp Γ Q X (k (1#64, ())) m5) ∧
      (rc = 0#64 →
        CompOpSelPost ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr xPtr yPtr ufPtr zwPtr scPtr
          c0 u2 st0 ar0 Px Py zx zy zr scZ dRes dX dY dPa dPb dRz dRad R 0#64 m5 →
        wp Γ Q X (k (0#64, ())) m5)) :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "qqbar_select_sqfree_factor"
      (Arg.var ctxPtr, Arg.var ufPtr, Arg.var (zwPtr + 240#64), Arg.var rzPtr, ()) k) mL := by
  have hC1 := q_comp_op_tail_to_ctx (m := mL) (by framecalc using hmL1)
  refine q_select_sqfree_disj_step hSelSqf hwfL hwfAr5 hRzNe hRzRoot hConSc hIsoRz
    (by framecalc using hC1)
    (fun rcS st5 ar6 allocU6 dUf6 vSc' m5 h01 hwf5 hExtL5 hwfAr6 hExt56 hCons56 =>
      ⟨fun h1S Uf hUfNe hUfRt hUfSub hm5 => ?_, fun h0S hm5 => ?_⟩)
  · subst h1S
    obtain ⟨hldP5, hS3⟩ := q_comp_op_unsc_prep (m5 := m5) (by framecalc using hm5)
    exact (hK 1#64 st5 ar6 allocU6 dUf6 m5 h01 hwf5 hExtL5 hwfAr6 hExt56 hCons56).1
      rfl Uf hUfNe hUfRt hUfSub hldP5 hS3
  · subst h0S
    exact (hK 0#64 st5 ar6 allocU6 dUf6 m5 h01 hwf5 hExtL5 hwfAr6 hExt56 hCons56).2 rfl
      (q_comp_op_sel_sqf0_pack (m5 := m5) hzwEq hscEq hu2 hwfAr hwf5 hExt0L hExtL5 hwfAr6 hExt05
        hExt56 hCons56 hcov5 (by framecalc using hm5))

private theorem q_comp_op_unscale_step {rs : List Ty} {Γ : Env}
    {ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr xPtr yPtr rzPtr radPtr ufPtr zwPtr scPtr
      scResH : BitVec 64} {c0 u2 nMN allocU6 : Nat} {st0 stL st5 : PoolState}
    {ar0 ar5 ar6 : ArenaState} {Px Py Rz Rad Uf : FmpzPoly} {zx zy zr : CComplex} {scZ : Int}
    {vOp vSc : AcbVal} {dRes dX dY dPa dPb dRz dRad dUf6 : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {m5 : Mem 64} {Q : Post rs} {X : XPost}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hUnscale : Γ.Has "qqbar_poly_unscale" qqbarPolyUnscaleSpec)
    (hzwEq : zwPtr = s0) (hscEq : scPtr = s0 + 400#64) (hu2 : u2 = 440)
    (hwfAr : ar0.Wf) (hwf5 : st5.Wf) (hExt05 : st0.Extends st5) (hExtL5 : stL.Extends st5)
    (hwfAr6 : ar6.Wf) (hExt05A : ar0.clearRetired.Extends ar5) (hExt56 : ar5.Extends ar6)
    (hcov6 : ∀ j, ((dPa j ∨ dPb j ∨ dRz j ∨ dRad j) ∨ dUf6 j ∨ ar6.retired j) ↔
      inRange (ar0.bufPtr + BitVec.ofNat 64 ar0.top) (ar6.top - ar0.top) j)
    (hscZNe : scZ ≠ 0) (hscZD : BigInt.Denotes st5 scResH scZ)
    (hConOp : vOp.contains zr)
    (hMulBox : ∀ u, vOp.contains u →
      vSc.contains (u.1 * CReal.ofRat (scZ : Rat), u.2 * CReal.ofRat (scZ : Rat)))
    (hIsoRz : ∀ w, vSc.contains w → evalZPolyC Rz w = (0, 0) →
      w = CComplex.cMul (CReal.ofRat (scZ : Rat), 0) zr)
    (hUfNe : Uf ≠ [])
    (hUfRt : evalZPolyC Uf (CComplex.cMul (CReal.ofRat (scZ : Rat), 0) zr) = (0, 0))
    (hUfSub : ∀ w, evalZPolyC Uf w = (0, 0) → evalZPolyC Rz w = (0, 0))
    (hm5 : (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st5 ar6
      (s0 + BitVec.ofNat 64 u2) (c0 - u2) ⋆ WithDom (FmpzPolyAtCap st5 ufPtr Uf allocU6) dUf6 ⋆
      (WithDom (FmpzPolyAtCap st5 rzPtr Rz nMN) dRz ⋆ AcbSlot (zwPtr + 240#64) ⋆
       MemDom ar0.retired ⋆ MemDom dPa ⋆ MemDom dPb ⋆
       WithDom (FmpzPolyAtCap stL radPtr Rad nMN) dRad ⋆
       QqbarBinDomPre stL resPtr xPtr yPtr Px Py zx zy dRes dX dY ⋆ AcbSlot zwPtr ⋆
       AcbSlot (zwPtr + 80#64) ⋆ AcbAt stL (zwPtr + 160#64) vOp ⋆ AcbSlot (zwPtr + 320#64) ⋆
       ArbAt stL scPtr (.ball (RatBall.point (scZ : Rat))) ⋆ R)) m5)
    (hK : ∀ (rc : BitVec 64) (m6 : Mem 64), (rc = 0#64 ∨ rc = 1#64) →
      CompOpSelPost ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr xPtr yPtr ufPtr zwPtr scPtr
        c0 u2 st0 ar0 Px Py zx zy zr scZ dRes dX dY dPa dPb dRz dRad R rc m6 →
      wp Γ Q X (k (rc, ())) m6) :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "qqbar_poly_unscale"
      (Arg.var polyPtr, Arg.var ufPtr, Arg.var ufPtr, Arg.var scResH, ()) k) m5 := by
  refine q_poly_unscale_inplace_step hUnscale hwf5 hwfAr6 hscZNe hscZD hm5
    (fun rcU st6 ar7 allocU7 dUf7 m6 h01 hwf6 hExt56S hwfAr7 hExt67 hCons67 =>
      ⟨fun h1U Uf' hUf'Ne hUf'Iff hm6 => ?_, fun h0U hm6 => ?_⟩)
  · subst h1U
    have hcov7 := q_arena_frame_conserve hwfAr (ArenaState.Extends.trans hExt05A hExt56) hExt67
      hwfAr7 hCons67 hcov6
    obtain ⟨hEv', hUniq'⟩ :=
      q_scaled_box_isolates_unscaled hscZNe hMulBox hIsoRz hUfRt hUfSub hUf'Iff
    exact hK 1#64 m6 h01 (q_comp_op_sel_ok_pack (m6 := m6) hwf6
      (PoolState.Extends.trans hExt05 hExt56S) (PoolState.Extends.trans hExtL5 hExt56S) hwfAr7
      (ArenaState.Extends.trans (ArenaState.Extends.trans hExt05A hExt56) hExt67) hcov7
      (hUf'Ne hUfNe) hEv' hConOp hUniq' (by framecalc using hm6))
  · subst h0U
    exact hK 0#64 m6 h01 (q_comp_op_sel_unsc0_pack (m6 := m6) hzwEq hscEq hu2 hwfAr hwf6 hExt05
      hExtL5 hExt56S hwfAr7 hExt05A hExt56 hExt67 hCons67 hcov6 (by framecalc using hm6))

theorem qqbar_composed_op_wp (Γ : Env)
    (hSmartScale : Γ.Has "qqbar_poly_smart_scale" qqbarPolySmartScaleSpec)
    (hBiMul : Γ.Has "bi_mul" biMulOomSpec) (hBiGcd : Γ.Has "bi_gcd" biGcdOomSpec)
    (hBiDiv : Γ.Has "bi_divmod" biDivModOomSpec)
    (hAllocZp : Γ.Has "qqbar_alloc_zp" qqbarAllocZpWideSpec)
    (hMakeMonic : Γ.Has "qqbar_poly_make_monic_scaled" qqbarPolyMakeMonicScaledSpec)
    (hCompOp : Γ.Has "fmpz_poly_composed_op_monic" fmpzPolyComposedOpMonicPtrsSpec)
    (hRzRad : Γ.Has "qqbar_rz_to_rad" qqbarRzToRadSpec)
    (hArbAlloc : Γ.Has "arb_ctx_alloc" arbCtxAllocSpec)
    (hArbSetZ : Γ.Has "arb_set_fmpz" arbSetFmpzFullSpec)
    (hAcbSet : Γ.Has "acb_set" acbSetFullSpec)
    (hMaxBits : Γ.Has "qqbar_poly_max_bits" qqbarPolyMaxBitsSpec)
    (hClamp : Γ.Has "qqbar_clamp_prec" qqbarClampPrecSpec)
    (hAcbMul : Γ.Has "acb_mul" acbMulFullSpec) (hAcbAdd : Γ.Has "acb_add" acbAddFullSpec)
    (hAcbMulArb : Γ.Has "acb_mul_arb" acbMulArbFullSpec)
    (hEvalD : Γ.Has "qqbar_eval_poly_deriv_acb" qqbarEvalPolyDerivAcbFullSpec)
    (hAcbZero : Γ.Has "acb_contains_zero" acbContainsZeroFullSpec)
    (hRefine : Γ.Has "qqbar_refine_enclosure" qqbarRefineEnclosureFullSpec)
    (hSelSqf : Γ.Has "qqbar_select_sqfree_factor" qqbarSelectSqfreeFactorSpec)
    (hUnscale : Γ.Has "qqbar_poly_unscale" qqbarPolyUnscaleSpec)
    (hCommit : Γ.Has "qqbar_poly_commit" qqbarPolyCommitFullSpec)
    (hSimp : Γ.Has "qqbar_simplify_poly" qqbarSimplifyPolyFullSpec) :
    ∀ xs m Q X, qqbarBinopTagSpec xs m Q X → Func.wp Γ qqbar_composed_op.body xs m Q X := by
  rintro ⟨ctxPtr, resPtr, xPtr, yPtr, isMul, ⟨⟩⟩ m Q X
    ⟨polyPtr, arbPtr, poolPtr, arenaPtr, s0, c0, st, ar, Px, Py, zx, zy, dRes, dX, dY, R,
     hwfSt, hwfAr, hm, hQ⟩
  dsimp only [Func.wp, qqbar_composed_op, qqbar_composed_op_body]
  obtain ⟨hldX, hldY, hPxGe2, hPxLt, hPyGe2, hPyLt⟩ := q_binDom_load_lens (by framecalc using hm :
    (QqbarBinDomPre st resPtr xPtr yPtr Px Py zx zy dRes dX dY ⋆ _) m)
  obtain ⟨hc0, hs0, hfit, hldP, hldA, hldPl, hldArb, hldTop, hmEnt⟩ := q_comp_op_entry_loads hm
  have hGuardFail : Q (0#64, ()) m := by
    have hF := q_binDom_pre_to_fail (by framecalc using hm :
      (QqbarBinDomPre st resPtr xPtr yPtr Px Py zx zy dRes dX dY ⋆ _) m)
    exact (hQ 0#64 st ar dRes m (Or.inl rfl) hwfSt (PoolState.Extends.refl _) hwfAr
      (ArenaState.Extends.refl _) (ArenaState.Conserves.refl _ _)).2 rfl (by framecalc using hF)
  wp_unfold; refine ⟨BitVec.ofNat 64 Px.length, hldX, BitVec.ofNat 64 Py.length, hldY, ?_⟩
  refine ⟨fun _ => hGuardFail, fun _ => ⟨fun _ => hGuardFail, fun _ =>
    ⟨fun _ => hGuardFail, fun hmLe => ⟨fun _ => hGuardFail, fun hnLe =>
    ⟨fun _ => hGuardFail, fun hmnLe => ?_⟩⟩⟩⟩⟩
  obtain ⟨hmn256, hmn1Nat, hm1Eq, hn1Eq⟩ :=
    q_comp_op_guard_bounds hPxGe2 hPxLt hPyGe2 hPyLt hmLe hnLe hmnLe
  refine ⟨polyPtr, hldP, arenaPtr, hldA, polyPtr, hldP, poolPtr, hldPl, arbPtr, hldArb,
    BitVec.ofNat 64 ar.top, hldTop, polyPtr, hldP, ?_⟩
  refine q_bin_smart_scale_x hSmartScale hwfSt (ArenaState.Wf.clearRetired hwfAr) hPxGe2 hmEnt
    (fun cxH st1 m1 hwf1 hExt01 hcx hm1 => ?_)
  wp_unfold; refine ⟨polyPtr, q_qqbarCtxPtrs_load_poly (by framecalc using hm1), ?_⟩
  refine q_bin_smart_scale_y hSmartScale hwf1 (ArenaState.Wf.clearRetired hwfAr) hPyGe2
    (by framecalc using hm1) (fun cyH st2 m2 hwf2 hExt12 hcy hm2 => ?_)
  have hExt02 := PoolState.Extends.trans hExt01 hExt12
  let ScP := CompOpScalePost ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr xPtr yPtr isMul
    c0 st2 ar Px Py zx zy dRes dX dY R
  fjoin_vars (inv := fun scResH sxH syH mS => ScP scResH sxH syH mS); rotate_left
  · have hScOut := hJ
    fbranch hcxNz hcx0; rotate_left
    · exact hScOut 0#64 cxH cyH m2
        ⟨st2, hwf2, PoolState.Extends.refl _, Or.inl rfl, by framecalc using hm2⟩
    fbranch hcyNz hcy0; rotate_left
    · exact hScOut 0#64 cxH cyH m2
        ⟨st2, hwf2, PoolState.Extends.refl _, Or.inl rfl, by framecalc using hm2⟩
    obtain ⟨cxZ, hcxNe, hcxD1, hcxDvd⟩ := hcx.resolve_left hcxNz
    obtain ⟨cyZ, hcyNe, hcyD, hcyDvd⟩ := hcy.resolve_left hcyNz
    have hcxD := BigInt.Denotes.mono hExt12 hcxD1
    obtain ⟨_, _, _, hu2⟩ := qqbarCtxPtrs_unpack (by framecalc using hm2 :
      (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st2 ar.clearRetired s0 c0 ⋆ _) m2)
    fjoin_vars (inv := fun scResI sxI syI mI => ScP scResI sxI syI mI)
    · exact fun h => hScOut scResI sxI syI mI h
    have hScIn := hJ; fbranch hmulNz hmul0
    · refine q_bi_mul_step hBiMul hwf2 hcxD hcyD (by framecalc using hu2)
        (fun scResH st3 m3 hwf3 hExt23 hscM hm3 => hScIn scResH cxH cyH m3
          (q_comp_op_mul_scale_pack hc0 hs0 hfit hmulNz hwf3 hExt23 hcxNe hcyNe hcxD hcyD
            hcxDvd hcyDvd hscM (by framecalc using hm3)))
    · refine q_bi_gcd_step hBiGcd hwf2 hcxD hcyD (by framecalc using hu2)
        (fun gH st3 m3 hwf3 hExt23 hg hm3 => ?_)
      let gZ : Int := (Nat.gcd cxZ.natAbs cyZ.natAbs : Int)
      let LSub := CompOpLcmSubPost ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr xPtr yPtr
        c0 st2
      fjoin_vars (inv := fun qxH mQ => LSub st3 ar Px Py zx zy dRes dX dY R (cxZ.ediv gZ) qxH mQ)
      rotate_left
      · fbranch hg0 hgNz
        · exact hJ 0#64 m3 ⟨st3, hwf3, PoolState.Extends.refl _, Or.inl rfl, by framecalc using hm3⟩
        exact q_bi_divmod_null_step hBiDiv hwf3 (BigInt.Denotes.mono hExt23 hcxD)
          (hg.resolve_left hgNz) (by framecalc using hm3)
          (fun qxH st4 m4 hwf4 hExt34 hqx hm4 => hJ qxH m4 ⟨st4, hwf4, hExt34,
            hqx.imp_right fun ⟨_, h⟩ => h, by framecalc using hm4⟩)
      rintro ⟨st4, hwf4, hExt34, hqx, hm4⟩
      have hExt24 := PoolState.Extends.trans hExt23 hExt34
      fjoin_vars (inv := fun scH mM =>
        LSub st4 ar Px Py zx zy dRes dX dY R (cxZ.ediv gZ * cyZ) scH mM); rotate_left
      · fbranch hqx0 hqxNz
        · exact hJ 0#64 mQ ⟨st4, hwf4, PoolState.Extends.refl _, Or.inl rfl, by framecalc using hm4⟩
        exact q_bi_mul_step hBiMul hwf4 (hqx.resolve_left hqxNz)
          (BigInt.Denotes.mono hExt24 hcyD) (by framecalc using hm4)
          (fun scH st5 m5 hwf5 hExt45 hscM hm5 =>
            hJ scH m5 ⟨st5, hwf5, hExt45, hscM, by framecalc using hm5⟩)
      rintro ⟨st5, hwf5, hExt45, hscM, hm5⟩
      exact hScIn scH scH scH mM (q_comp_op_lcm_scale_pack hc0 hs0 hfit hmul0 hwf5
        (PoolState.Extends.trans hExt24 hExt45) hcxNe hcyNe hcxDvd hcyDvd hscM
        (by framecalc using hm5))
  rintro ⟨stS, hwfS, hExt2S, hScRes, hmS⟩
  have hExt0S := PoolState.Extends.trans hExt02 hExt2S
  obtain ⟨_, _, _, huS⟩ := qqbarCtxPtrs_unpack (by framecalc using hmS :
    (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stS ar.clearRetired s0 c0 ⋆ _) mS)
  let nMN := (Px.length - 1) * (Py.length - 1) + 1
  wp_unfold; rw [hm1Eq]
  refine q_unary_alloc_zp_step hAllocZp (ArenaState.Wf.clearRetired hwfAr)
    (by dsimp only [Arg.val]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)
    (by framecalc using huS) (fun paPtr ar1 dPa PPa mA1 hwfAr1 hE1 hC1 hPaNz hPaDom hmA1 => ?_)
  wp_unfold; rw [hn1Eq]
  refine q_unary_alloc_zp_step hAllocZp hwfAr1
    (by dsimp only [Arg.val]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)
    (by framecalc using hmA1) (fun pbPtr ar2 dPb PPb mA2 hwfAr2 hE2 hC2 hPbNz hPbDom hmA2 => ?_)
  wp_unfold
  refine q_unary_alloc_zp_step hAllocZp hwfAr2 (by dsimp only [Arg.val]; rw [hmn1Nat]; omega)
    (by framecalc using hmA2) (fun rzPtr ar3 dRz PRz mA3 hwfAr3 hE3 hC3 hRzNz hRzDom hmA3 => ?_)
  wp_unfold
  refine q_unary_alloc_zp_step hAllocZp hwfAr3 (by dsimp only [Arg.val]; rw [hmn1Nat]; omega)
    (by framecalc using hmA3)
    (fun radPtr ar4 dRad PRad mA4 hwfAr4 hE4 hC4 hRadNz hRadDom hmA4 => ?_)
  wp_unfold
  refine q_unary_alloc_zp_step hAllocZp hwfAr4 (by dsimp only [Arg.val]; rw [hmn1Nat]; omega)
    (by framecalc using hmA4) (fun ufPtr ar5 dUf PUf mA5 hwfAr5 hE5 hC5 hUfNz hUfDom hmA5 => ?_)
  have hExt05 := ArenaState.Extends.trans (ArenaState.Extends.trans (ArenaState.Extends.trans
    (ArenaState.Extends.trans hE1 hE2) hE3) hE4) hE5
  have hcov5 := q_cov5 hwfAr hE1 hE2 hE3 hE4 hE5 hwfAr2 hwfAr3 hwfAr4 hwfAr5 hC1 hC2 hC3 hC4 hC5
  have hCA5 := qqbarCtxPtrs_pack (m := mA5) hc0 hs0 hfit (by framecalc using hmA5)
  let zr := if isMul = 0#64 then CComplex.cAdd zx zy else CComplex.cMul zx zy
  let PPost := CompOpPolyPost ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr xPtr yPtr rzPtr
    radPtr ufPtr scResH c0 nMN stS ar ar5 Px Py zx zy zr dRes dX dY dPa dPb dRz dRad dUf R
  let FPost := CompOpFramePost ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr xPtr yPtr ufPtr
    c0 st ar Px Py zx zy zr dRes dX dY R
  fjoin_vars (inv := fun okP mP => PPost okP mP); rotate_left
  · have hPExit := hJ
    have hmA5D : PPost 0#64 mA5 := q_comp_op_alloc5_fail_pack hwfS hPaDom hPbDom hRzDom hRadDom
      hUfDom (by framecalc using hCA5)
    fbranch hscRNz hscR0; rotate_left; · exact hPExit 0#64 mA5 hmA5D
    fbranch hpaNz hpa0; rotate_left; · exact hPExit 0#64 mA5 hmA5D
    fbranch hpbNz hpb0; rotate_left; · exact hPExit 0#64 mA5 hmA5D
    fbranch hrzNz hrz0; rotate_left; · exact hPExit 0#64 mA5 hmA5D
    fbranch hradNz hrad0; rotate_left; · exact hPExit 0#64 mA5 hmA5D
    fbranch hufNz huf0; rotate_left; · exact hPExit 0#64 mA5 hmA5D
    obtain ⟨scRes, sxZ, syZ, hscRNe, hsxNe, hsyNe, hscRD, hsxD, hsyD, hScRel, hsxDvd, hsyDvd⟩ :=
      hScRes.resolve_left hscRNz
    obtain ⟨wsA, hwsAL, rfl⟩ := hPaNz hpaNz; obtain ⟨wsB, hwsBL, rfl⟩ := hPbNz hpbNz
    obtain ⟨wsZ, hwsZL, rfl⟩ := hRzNz hrzNz; obtain ⟨wsR, hwsRL, rfl⟩ := hRadNz hradNz
    obtain ⟨wsU, hwsUL, rfl⟩ := hUfNz hufNz
    have hSl5 := q_comp_op_bufs5_prep (nX := Px.length) (nY := Py.length) (nMN := nMN) (m := mA5)
      (by dsimp only [Arg.val]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
      (by dsimp only [Arg.val]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
      (by dsimp only [Arg.val]; exact hmn1Nat) (by omega) (by omega) (by dsimp [nMN]; omega)
      hwsAL hwsBL hwsZL hwsRL hwsUL (by framecalc using hCA5)
    wp_unfold; refine ⟨polyPtr, q_qqbarCtxPtrs_load_poly (by framecalc using hSl5), ?_⟩
    refine q_bin_make_monic_x hMakeMonic hwfS hwfAr5 hPxGe2 (Nat.le_refl _) hsxNe hsxD hsxDvd
      (by framecalc using hSl5) (fun rcA st3 m3 _ hwf3 hExtS3 =>
        ⟨fun h1A PA hPAN hPAL hPALd hPARt hm3 => ?_, fun h0A hm3 => ?_⟩)
    · subst h1A; dsimp only; fbranch haNz ha0; rotate_left; · exact absurd ha0 (by decide)
      wp_unfold; refine ⟨polyPtr, q_qqbarCtxPtrs_load_poly (by framecalc using hm3), ?_⟩
      refine q_bin_make_monic_y hMakeMonic hwf3 hwfAr5 hPyGe2 (Nat.le_refl _) hsyNe
        (BigInt.Denotes.mono hExtS3 hsyD) hsyDvd (by framecalc using hm3)
        (fun rcB st4 m4 _ hwf4 hExt34 =>
          ⟨fun h1B PB hPBN hPBL hPBLd hPBRt hm4 => ?_, fun h0B hm4 => ?_⟩)
      · subst h1B; dsimp only; fbranch hbNz hb0; rotate_left; · exact absurd hb0 (by decide)
        have hPA4 := sep_mono (P' := WithDom (FmpzPolyAtCap st4 paPtr PA Px.length) dPa)
          (fun _ h => q_fmpzPolyAtCap_withDom_mono hExt34 h)
          (by framecalc using hm4 : (WithDom (FmpzPolyAtCap st3 paPtr PA Px.length) dPa ⋆ _) m4)
        wp_unfold; refine ⟨polyPtr, q_qqbarCtxPtrs_load_poly (by framecalc using hPA4), ?_⟩
        refine q_composed_op_monic_step hCompOp hwf4 hwfAr5 (by omega) (by omega) hPALd hPBLd
          (by rw [hPAL, hPBL]; omega) (by framecalc using hPA4) (fun rcC st5 m5 _ hwf5 hExt45 =>
            ⟨fun h1C Rz hRzL _ hRzCh hm5 => ?_, fun h0C hm5 => ?_⟩)
        · subst h1C; dsimp only; fbranch hcNz hc0; rotate_left; · exact absurd hc0 (by decide)
          have hRzNe : Rz ≠ [] := fun h => by rw [h] at hRzL; simp at hRzL
          wp_unfold; refine ⟨polyPtr, q_qqbarCtxPtrs_load_poly (by framecalc using hm5), ?_⟩
          refine q_rz_to_rad_step (allocRad := nMN) hRzRad hwf5 hwfAr5 hRzNe
            (by dsimp [nMN]; rw [hRzL, hPAL, hPBL]; exact Nat.le_refl _)
            (by framecalc using hm5) (fun rcR st6 m6 _ hwf6 hExt56 =>
              ⟨fun h1R Rad hRadNe hRadIff hm6 => ?_, fun h0R hm6 => ?_⟩)
          · subst h1R; dsimp only; fbranch hrNz hr0; rotate_left; · exact absurd hr0 (by decide)
            have hExt46 := PoolState.Extends.trans hExt45 hExt56
            have hExtS6 := PoolState.Extends.trans hExtS3 (PoolState.Extends.trans hExt34 hExt46)
            exact hPExit 1#64 m6 (q_comp_op_poly_ok_pack hwf6 hExtS6 hExt46 hscRNe
              (BigInt.Denotes.mono hExtS6 hscRD) hRzNe hRadNe
              (q_composed_op_root hPAN (by omega) hPALd hPBN (by omega) hPBLd hPARt hPBRt
                hScRel hRzCh) hRadIff (by framecalc using hm6))
          · subst h0R; dsimp only; fbranch hrNz hr0; · exact absurd rfl hrNz
            exact hPExit 0#64 m6 (q_comp_op_poly_fail_pack (m := m6) hwf6
              (PoolState.Extends.trans hExtS3 (PoolState.Extends.trans hExt34
                (PoolState.Extends.trans hExt45 hExt56)))
              (PoolState.Extends.trans hExt45 hExt56) (by framecalc using hm6))
        · subst h0C; dsimp only; fbranch hcNz hc0; · exact absurd rfl hcNz
          exact hPExit 0#64 m5 (q_comp_op_poly_fail_pack (m := m5) hwf5
            (PoolState.Extends.trans hExtS3 (PoolState.Extends.trans hExt34 hExt45)) hExt45
            (by framecalc using hm5))
      · subst h0B; dsimp only; fbranch hbNz hb0; · exact absurd rfl hbNz
        exact hPExit 0#64 m4 (q_comp_op_poly_fail_pack (m := m4) hwf4
          (PoolState.Extends.trans hExtS3 hExt34) (PoolState.Extends.refl _)
          (by framecalc using hm4))
    · subst h0A; dsimp only; fbranch haNz ha0; · exact absurd rfl haNz
      exact hPExit 0#64 m3 (q_comp_op_poly_fail_pack (m := m3) hwf3 hExtS3
        (PoolState.Extends.refl _) (by framecalc using hm3))
  rintro ⟨stP, hokP01, hwfP, hExtSP, hP1, hP0⟩
  have hExt0P := PoolState.Extends.trans hExt0S hExtSP
  fjoin_vars (inv := fun okF mF => FPost okF mF)
  · rintro ⟨stF, arF, hokF01, hwfF, hExt0F, hwfArF, hExtArF, hF1, hF0⟩
    fbranch hokF0 hokFNz
    · obtain ⟨dDead, hcovD, hmF0⟩ := hF0 hokF0; wp_unfold
      exact q_bin_frame_fail_release hwfF hExt0F hwfAr hwfArF hExtArF hcovD
        (by framecalc using hmF0) hQ
    obtain ⟨Uf', vRes, allocR, dPR, dER, dSrc, dFrame, hdRes, hUne, hUev, hConR, hUniqR, hcovS,
      hmF1⟩ := hF1 (hokF01.resolve_left hokFNz)
    fjoin_vars (inv := fun rc mR => Q (rc, ()) mR); · exact fun h => h
    have hRet := hJ
    refine q_bin_commit_step hCommit hwfF hwfArF hwfAr hExtArF hcovS (by framecalc using hmF1)
      (fun rc arOut allocR' dPR' mC _ => ⟨fun h1C hwfO hExtO hConsO hmC => ?_, fun h0C hmC => ?_⟩)
    · subst h1C; dsimp only at hmC ⊢; fbranch hcNz hc0; rotate_left; · exact absurd hc0 (by decide)
      exact q_bin_tail_simplify hSimp hwfF hExt0F hwfO hExtO hConsO hUne hUev hConR hUniqR hdRes
        (by framecalc using hmC) (fun rc m' h => hRet rc m' h) hQ
    · subst h0C; dsimp only at hmC ⊢; fbranch hcNz hc0; · exact absurd rfl hcNz
      exact hRet 0#64 mC (q_bin_commit0_fail hwfF hExt0F hwfAr hdRes (by framecalc using hmC) hQ)
  have hFinalExit := hJ; fbranch hokPNz hokP0; rotate_left
  · rw [hokP0]
    exact hFinalExit 0#64 mP (q_comp_op_ok0_to_frame hwfP hExt0P hwfAr5 hExt05 hcov5 (hP0 hokP0))
  obtain ⟨Rz, Rad, scZ, hscZNe, hscZD, hRzNe, hRadNe, hRzRoot, hRadIff, hmP1⟩ :=
    hP1 (hokP01.resolve_left hokPNz)
  obtain ⟨hldS, hldC, hAcPT⟩ := q_comp_op_scr_enter hmP1
  wp_unfold; refine ⟨s0, hldS, BitVec.ofNat 64 c0, hldC, ?_⟩
  refine q_arbCtx_alloc_join_step hArbAlloc (al := 400) (Nat.zero_le c0) hc0 hs0 hfit (by decide)
    (by rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, Nat.sub_zero, region_zero]
        framecalc using hAcPT) (fun zwPtr u1 mS1 hu1 hmS1 hZwOk => ?_)
  refine q_arbCtx_alloc_join_step hArbAlloc (al := 40) hu1 hc0 hs0 hfit (by decide)
    (by framecalc using hmS1) (fun scPtr u2 mS2 hu2 hmS2 hScOk => ?_)
  let SPost := CompOpScrPost ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr xPtr yPtr ufPtr
    c0 u2 st ar Px Py zx zy zr dRes dX dY R
  fjoin_vars (inv := fun okS mS => SPost okS mS)
  · exact fun hS => by
      obtain ⟨hok1, hok2, hF⟩ := q_comp_op_scr_to_frame hu2 hc0 hs0 hfit hS
      wp_unfold; exact ⟨hok1, hok2, hFinalExit okS _ hF⟩
  have hScrExit := hJ
  have hScrNull : SPost 0#64 mS2 :=
    q_comp_op_scr_null_pack hwfP hExt0P hwfAr5 hExt05 hcov5 (by framecalc using hmS2)
  fbranch hzwNz hzw0; rotate_left; · exact hScrExit 0#64 mS2 hScrNull
  fbranch hscNz hsc0; rotate_left; · exact hScrExit 0#64 mS2 hScrNull
  obtain ⟨hzwEq0, hu1Eq⟩ := hZwOk hzwNz; obtain ⟨hscEq0, hu2Eq⟩ := hScOk hscNz
  have hzwEq : zwPtr = s0 := by
    rw [hzwEq0, show (BitVec.ofNat 64 0 : BitVec 64) = 0#64 from rfl, BitVec.add_zero]
  have hu2V : u2 = 440 := by omega
  have hscEq : scPtr = s0 + 400#64 := by rw [hscEq0, show u1 = 400 by omega]
  have hCarve := q_carve_acb5_arb1 (m := mS2) hzwEq hscEq hu2V (by framecalc using hmS2)
  refine wp_call_spec hArbSetZ ?_; dsimp only [vals, Arg.val]
  refine ⟨stP, scZ, _, hwfP, hscZD, by framecalc using hCarve, fun mS3 hmS3 => ?_⟩
  dsimp only; fbranch hszNz hsz0; rotate_left; · exact absurd hsz0 (by decide)
  unfold CompOpLoopTail at hmS3; wp_unfold
  refine q_bin_acb_set_x hAcbSet hwfP (by framecalc using hmS3)
    (fun encX0 mS4 hPxNe hPxEv hConX0 hUniqX0 hmS4 => ?_)
  wp_unfold
  rw [show BitVec.signExtend 64 (1 : BitVec 32) * (80 : BitVec 64) = 80#64 from by decide]
  refine q_bin_acb_set_y hAcbSet hwfP (by framecalc using hmS4)
    (fun encY0 mS5 hPyNe hPyEv hConY0 hUniqY0 hmS5 => ?_)
  obtain ⟨_, _, _, hAcb5⟩ := arbCtxPtrs_to_acbCtx (by framecalc using hmS5 :
    (ArbCtxPtrs arbPtr poolPtr stP (s0 + BitVec.ofNat 64 u2) (c0 - u2) ⋆ _) mS5)
  unfold AcbCtxPtrs at hAcb5; refine wp_call_spec hMaxBits ?_; dsimp only [vals, Arg.val]
  refine ⟨stP, Rad, nMN, dRad, _, hwfP, by framecalc using hAcb5, fun mbits => ?_⟩
  dsimp only; wp_unfold
  refine ⟨BitVec.ofNat 64 Rad.length, q_comp_op_rad_len_load (by framecalc using hmS5), ?_⟩
  let LInv := CompOpLoopInv ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr xPtr yPtr rzPtr
    radPtr ufPtr zwPtr scPtr c0 u2 nMN stP ar ar5 Px Py Rz Rad zx zy scZ dRes dX dY dPa dPb dRz
    dRad dUf R
  let LExit := CompOpLoopExitPost ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr xPtr yPtr rzPtr
    radPtr ufPtr zwPtr scPtr c0 u2 nMN stP ar ar5 Px Py Rz Rad zx zy zr scZ dRes dX dY dPa dPb dRz
    dRad dUf R
  fjoin_vars (inv := fun okL prL mL => let _ := prL; LExit okL mL); rotate_left
  · have hLoopExit := hJ
    fwhile_vars (μ := fun pr => 8192 - pr.toNat) (inv := fun pr mL => LInv pr mL); rotate_left
    · exact hJ 128#64 mS5 ⟨stP, encX0, encY0, hwfP, PoolState.Extends.refl _, by decide, by decide,
        hConX0, hUniqX0, hConY0, hUniqY0, by unfold CompOpLoopTail; framecalc using hmS5⟩
    rintro ⟨stL, encX, encY, hwfL, hExtPL, hpr128, hprLe, hConX, hUniqX, hConY, hUniqY, hmL⟩
    fbranch hprOk hprGt; rotate_left
    · exact hLoopExit 0#64 pr mL (q_comp_op_loop_break0 hwfL hExtPL (by framecalc using hmL))
    have hpr4096 : pr.toNat ≤ 4096 := hprOk
    wp_unfold; refine wp_call_spec hClamp ?_; dsimp only [qqbarClampPrecSpec, vals, Arg.val]
    let StepOp := CompOpStepOpPost ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr xPtr yPtr
      rzPtr radPtr ufPtr zwPtr scPtr isMul c0 u2 nMN stL ar ar5 Px Py Rz Rad zx zy scZ encX encY
      dRes dX dY dPa dPb dRz dRad dUf R
    fjoin_vars (inv := fun opOk mOp => StepOp opOk mOp); rotate_left
    · fbranch hmulNz hmul0
      · wp_unfold
        rw [show BitVec.signExtend 64 (2 : BitVec 32) * (80 : BitVec 64) = 160#64 from by decide,
          show BitVec.signExtend 64 (1 : BitVec 32) * (80 : BitVec 64) = 80#64 from by decide]
        refine q_acb_bin_disj_step hAcbMul hwfL (by framecalc using hmL)
          (fun rc st1 vOp m1 _ hwf1 hExtL1 => ⟨fun h1 hv hm1 => ?_, fun h0 hm1 => ?_⟩)
        · subst h1; exact hJ 1#64 m1 ⟨st1, vOp, Or.inr rfl, hwf1, hExtL1,
            fun _ => ⟨fun u v hu hv' => by
              simp only [show isMul ≠ 0#64 from hmulNz, ↓reduceIte]; exact hv u v hu hv' trivial,
              by framecalc using hm1⟩, fun h => absurd h (by decide)⟩
        · subst h0; exact hJ 0#64 m1
            (q_comp_op_op0_pack (vOp := vOp) hwf1 hExtL1 (by framecalc using hm1))
      · wp_unfold
        rw [show BitVec.signExtend 64 (2 : BitVec 32) * (80 : BitVec 64) = 160#64 from by decide,
          show BitVec.signExtend 64 (1 : BitVec 32) * (80 : BitVec 64) = 80#64 from by decide]
        refine q_acb_bin_disj_step hAcbAdd hwfL (by framecalc using hmL)
          (fun rc st1 vOp m1 _ hwf1 hExtL1 => ⟨fun h1 hv hm1 => ?_, fun h0 hm1 => ?_⟩)
        · subst h1; exact hJ 1#64 m1 ⟨st1, vOp, Or.inr rfl, hwf1, hExtL1,
            fun _ => ⟨fun u v hu hv' => by
              simp only [show isMul = 0#64 from hmul0, ↓reduceIte]; exact hv u v hu hv' trivial,
              by framecalc using hm1⟩, fun h => absurd h (by decide)⟩
        · subst h0; exact hJ 0#64 m1
            (q_comp_op_op0_pack (vOp := vOp) hwf1 hExtL1 (by framecalc using hm1))
    rintro ⟨st1, vOp, hop01, hwf1, hExtL1, hOp1, hOp0⟩
    fbranch hop0 hopNz
    · exact hLoopExit 0#64 pr mOp ⟨st1, Or.inl rfl, hwf1, PoolState.Extends.trans hExtPL hExtL1,
        fun h => absurd h (by decide), fun _ => hOp0 hop0⟩
    obtain ⟨hvOp, hm1⟩ := hOp1 (hop01.resolve_left hopNz); wp_unfold
    rw [show BitVec.signExtend 64 (3 : BitVec 32) * (80 : BitVec 64) = 240#64 from by decide,
      show BitVec.signExtend 64 (2 : BitVec 32) * (80 : BitVec 64) = 160#64 from by decide]
    refine q_comp_op_mul_arb_step (zr := zr) hAcbMulArb hwf1 hExtPL hExtL1 hm1
      (fun rcM st2 vSc m2 _ hwf2 hExt12 => ⟨fun h1M hvSc hT2 => ?_, fun h0M hExit0 => ?_⟩)
    rotate_left
    · subst h0M; dsimp only; fbranch hm0 hmNz; rotate_left; · exact absurd rfl hmNz
      exact hLoopExit 0#64 pr m2 hExit0
    subst h1M; dsimp only; fbranch hm0 hmNz; · exact absurd hm0 (by decide)
    have hExtL2 := PoolState.Extends.trans hExtL1 hExt12
    let RefJ := CompOpRefJoin ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr xPtr yPtr rzPtr
      radPtr ufPtr zwPtr scPtr c0 u2 nMN stL ar ar5 Px Py Rz Rad zx zy scZ encX encY dRes dX dY
      dPa dPb dRz dRad dUf R
    refine wp_join0 RefJ (fun _ mRef ⟨stR, hwfR, hExtLR, hmRef⟩ => by
        refine q_comp_op_refine_x_step hRefine hwfR hPxNe hPxEv hConX hUniqX
          (by framecalc using hmRef) (fun rcX stR2 encX2 mR2 _ hwfR2 hExtR2 =>
            ⟨fun h1X hConX2 hUniqX2 hmR2 => ?_, fun h0X hmR2 => ?_⟩)
        · subst h1X; dsimp only; fbranch hrx0 hrxNz; · exact absurd hrx0 (by decide)
          have hY2 := sep_mono (P' := AcbAt stR2 (zwPtr + 80#64) encY)
            (fun _ h => q_acbAt_mono hExtR2 h)
            (by framecalc using hmR2 : (AcbAt stR (zwPtr + 80#64) encY ⋆ _) mR2)
          wp_unfold
          rw [show BitVec.signExtend 64 (1 : BitVec 32) * (80 : BitVec 64) = 80#64 from by decide]
          refine q_comp_op_refine_y_step hRefine hwfR2 hPyNe hPyEv hConY hUniqY
            (by framecalc using hY2) (fun rcY stR3 encY2 mR3 _ hwfR3 hExtR3 =>
              ⟨fun h1Y hConY2 hUniqY2 hmR3 => ?_, fun h0Y hmR3 => ?_⟩)
          · subst h1Y; dsimp only; fbranch hry0 hryNz; · exact absurd hry0 (by decide)
            obtain ⟨hDec, hInv⟩ := q_comp_op_ref_y1_pack (mR3 := mR3) hwfR3 hExtPL hExtLR hExtR2
              hExtR3 hpr128 hpr4096 hConX2 hUniqX2 hConY2 hUniqY2 (by framecalc using hmR3)
            wp_unfold; exact hBack (pr * 2#64) mR3 hDec hInv
          · subst h0Y; dsimp only; fbranch hry0 hryNz; rotate_left; · exact absurd rfl hryNz
            exact hLoopExit 0#64 pr mR3
              (q_comp_op_ref_y0_pack hwfR3 hExtPL hExtLR hExtR2 hExtR3 (by framecalc using hmR3))
        · subst h0X; dsimp only; fbranch hrx0 hrxNz; rotate_left; · exact absurd rfl hrxNz
          exact hLoopExit 0#64 pr mR2
            (q_comp_op_ref_x0_pack hwfR2 hExtPL hExtLR hExtR2 (by framecalc using hmR2)))
      (fun _ hGoRef => ?_)
    wp_unfold
    rw [show BitVec.signExtend 64 (4 : BitVec 32) * (80 : BitVec 64) = 320#64 from by decide,
      show BitVec.signExtend 64 (3 : BitVec 32) * (80 : BitVec 64) = 240#64 from by decide]
    refine q_comp_op_eval_deriv_step hEvalD hwf2 (by framecalc using hT2)
      (fun rcD st3 vD m3 _ hwf3 hExt23 => ⟨fun h1D hvD hm3 => ?_, fun h0D hm3 => ?_⟩)
    rotate_left
    · subst h0D; dsimp only; fbranch hdNz hd0; · exact absurd hdNz (by decide)
      exact hGoRef m3 ⟨st3, hwf3, PoolState.Extends.trans hExtL2 hExt23,
        q_comp_op_ref_drop hExt12 hExt23 (by framecalc using hm3)⟩
    subst h1D; dsimp only; fbranch hdNz hd0; rotate_left; · exact absurd hd0 (by decide)
    have hExtL3 := PoolState.Extends.trans hExtL2 hExt23; wp_unfold
    rw [show BitVec.signExtend 64 (4 : BitVec 32) * (80 : BitVec 64) = 320#64 from by decide]
    refine q_unary_acb_zero_step hAcbZero hwf3 (by framecalc using hm3) (fun rcDZ hDZ0 hmDZ => ?_)
    fbranch hdz0 hdzNz
    · exact hLoopExit 1#64 pr m3 (q_comp_op_loop_cert_pack hwf3 hExtPL hExtL3 hExt23 rfl hConX
        hConY hvOp hvSc hvD (hDZ0 hdz0) hRadIff hRzRoot (by framecalc using hmDZ))
    · exact hGoRef m3 (q_comp_op_ref_drop_vD hwf3 hExtL3 hExt12 hExt23 (by framecalc using hmDZ))
  rintro ⟨stL, hokL01, hwfL, hExtPL, hL1, hL0⟩
  have hExt0L := PoolState.Extends.trans hExt0P hExtPL
  let SelP := CompOpSelPost ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr xPtr yPtr ufPtr zwPtr
    scPtr c0 u2 st ar Px Py zx zy zr scZ dRes dX dY dPa dPb dRz dRad R
  fjoin_vars (inv := fun okSel mSel => SelP okSel mSel)
  · rintro ⟨stSel, arSel, dUfSel, hokS01, hwfSel, hExt0Sel, hwfArSel, hExtArSel, hcovSel, hS1, hS0⟩
    refine wp_join0 (fun mOut => SPost okSel mOut) (fun _ mOut hOut => hScrExit okSel mOut hOut)
      (fun _ hGoOut => ?_)
    fbranch hsNz hs0; rotate_left
    · rw [show okSel = 0#64 from hs0] at hGoOut
      exact hGoOut mSel
        (q_comp_op_sel0_to_scr hwfSel hExt0Sel hwfArSel hExtArSel hcovSel (hS0 hs0))
    have hokS1 : okSel = 1#64 := hokS01.resolve_left hsNz
    obtain ⟨Uf', vOp, hUne, hUev, hCon, hUniq, hmS1⟩ := hS1 hokS1; wp_unfold
    rw [show BitVec.signExtend 64 (2 : BitVec 32) * (80 : BitVec 64) = 160#64 from by decide]
    refine q_bin_acb_set_res hAcbSet hwfSel (by framecalc using hmS1)
      (fun allocR dPR dER mSet hdRes hmSet => ?_)
    rw [hokS1] at hGoOut; exact hGoOut mSet (q_comp_op_sel_set_to_scr hzwEq hscEq hu2V hwfSel
      hExt0Sel hwfArSel hExtArSel hcovSel hdRes hUne hUev hCon hUniq (by framecalc using hmSet))
  have hSelOut := hJ; fbranch hokLNz hokL0; rotate_left
  · rw [hokL0]; exact hSelOut 0#64 mL (q_comp_op_sel_l0_pack hzwEq hscEq hu2V hwfL hExt0L hwfAr5
      hExt05 hcov5 (hL0 hokL0))
  obtain ⟨vOp, vSc, hConOp, hMulBox, hConSc, hIsoRz, hmL1⟩ := hL1 (hokL01.resolve_left hokLNz)
  fjoin_vars (inv := fun okT mT => SelP okT mT); · exact fun h => hSelOut okT mT h
  have hSelIn := hJ; wp_unfold
  rw [show BitVec.signExtend 64 (3 : BitVec 32) * (80 : BitVec 64) = 240#64 from by decide]
  refine q_comp_op_select_sqfree_step hSelSqf hzwEq hscEq hu2V hwfAr hwfL hExt0L hwfAr5 hExt05
    hcov5 hRzNe hRzRoot hConSc hIsoRz hmL1
    (fun rcS st5 ar6 allocU6 dUf6 m5 _ hwf5 hExtL5 hwfAr6 hExt56 hCons56 =>
      ⟨fun h1S Uf hUfNe hUfRt hUfSub hldP5 hS3 => ?_, fun h0S hSel0 => ?_⟩)
  · subst h1S; dsimp only; fbranch hsNz hs0; rotate_left; · exact absurd hs0 (by decide)
    have hcov6 := q_arena_frame_conserve hwfAr hExt05 hExt56 hwfAr6 hCons56 hcov5
    wp_unfold; refine ⟨polyPtr, hldP5, ?_⟩
    refine q_comp_op_unscale_step hUnscale hzwEq hscEq hu2V hwfAr hwf5
      (PoolState.Extends.trans hExt0L hExtL5) hExtL5 hwfAr6 hExt05 hExt56 hcov6 hscZNe
      (BigInt.Denotes.mono (PoolState.Extends.trans hExtPL hExtL5) hscZD) hConOp hMulBox hIsoRz
      hUfNe hUfRt hUfSub hS3 (fun rcU m6 h01U hSelU => by
        dsimp only; fbranch huNz hu0
        · rw [h01U.resolve_left huNz] at hSelU; exact hSelIn 1#64 m6 hSelU
        · rw [hu0] at hSelU; exact hSelIn 0#64 m6 hSelU)
  · subst h0S; dsimp only; fbranch hsNz hs0; · exact absurd rfl hsNz
    exact hSelIn 0#64 m5 hSel0

end

#assert_std3 qqbar_composed_op_wp

end LeanQbe.T.Examples.Flint.Proofs
