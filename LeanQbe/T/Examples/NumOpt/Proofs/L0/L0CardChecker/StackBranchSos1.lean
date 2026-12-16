/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.Specs
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.FrameHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.MathHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.StepHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.StackBranch
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.CheckerHelpers
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.L0CardChecker.StackBranchSos1`: WP Proofs for Functions 14–15 (`<= std3`)

Verifies `l0c1_step_branch` (`OP_BRANCH`) and `l0c1_step_sos1` (`OP_SOS1_BRANCH`, `OP_SOS1_SPLIT`,
`OP_SOS1_SINGLETON`) using `StepHelpers.{l0c1_poolInv_branch, l0c1_poolInv_sos1_branch,
l0c1_poolInv_sos1_split, l0c1_poolInv_sos1_singleton}`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true
set_option framecalc.normIdx true

namespace LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.StackBranchSos1

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext FC.Head LeanQbe.T.Frontend.C0
open Spec Src.L0CardChecker Proofs CheckerHelpers L0CardSpecs
open Specs FrameHelpers MathHelpers StepHelpers StackBranch LeanQbe.T.Examples.GrindCheckers.Common
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind

private theorem n_sub_lt {a b : Nat} (h : a < b) : b - (a + 1) < b - a := by
  rw [Nat.sub_succ']; exact Nat.sub_lt (Nat.sub_pos_of_lt h) Nat.zero_lt_one
private theorem n_lt_ne {k a : Nat} (h : k < a + 1) (hne : k ≠ a) : k < a :=
  Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp h) hne
private theorem n_lt_succ_iff_ne {k a : Nat} (hne : k ≠ a) : (k < a + 1) ↔ (k < a) :=
  ⟨fun h => n_lt_ne h hne, fun h => Nat.lt_succ_of_lt h⟩
private theorem n_sub1_lt {a : Nat} (h : 0 < a) : a - 1 < a := Nat.sub_lt h Nat.zero_lt_one
private theorem n_sub1_add1 {a : Nat} (h : 0 < a) : a = (a - 1) + 1 := (Nat.sub_add_cancel h).symm
private theorem n_sub1_ne {a : Nat} (h : 0 < a) : a - 1 ≠ a := Nat.ne_of_lt (n_sub1_lt h)
private theorem bv_pos_of_ne0 {x : BitVec 64} (h : x ≠ 0#64) : 0 < x.toNat :=
  Nat.pos_of_ne_zero fun hz => h (BitVec.eq_of_toNat_eq hz)
private theorem bv_sub1_toNat {x : BitVec 64} (h : 0 < x.toNat) : (x - 1#64).toNat = x.toNat - 1 :=
  BitVec.toNat_sub_of_le (BitVec.le_def.mpr h)
private theorem n_cur2_eq (c r : Nat) : r + c + 2 = c + 2 + r := by
  rw [Nat.add_comm r c, Nat.add_right_comm]
private theorem n_cur2_lt {c r cnt n : Nat} (hr : r < cnt) (hf : c + 2 + cnt ≤ n) :
    r + c + 2 < n := n_cur2_eq c r ▸ Nat.lt_of_lt_of_le (Nat.add_lt_add_left hr _) hf
private theorem bv8_3_add_ne255 (g : Fin 64) : BitVec.ofNat 8 (3 + g.val) ≠ 255#8 := fun h => by
  have h1 := congrArg BitVec.toNat h
  simp only [BitVec.toNat_ofNat] at h1
  rw [Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.add_lt_add_left g.isLt 3) (by decide))] at h1
  exact Nat.not_lt_of_ge (Nat.le_of_eq h1.symm)
    (Nat.lt_of_lt_of_le (Nat.add_lt_add_left g.isLt 3) (by decide))
private theorem n_align8_ge (x : Nat) : x ≤ bwenAlign8 x := by
  have h1 := Nat.div_add_mod (x + 7) 8
  have h2 : (x + 7) % 8 ≤ 7 := Nat.le_of_lt_succ (Nat.mod_lt (x + 7) (by decide : 0 < 8))
  rw [bwenAlign8, Nat.mul_comm]
  exact Nat.le_of_add_le_add_right (h1 ▸ Nat.add_le_add_left h2 _)
private theorem n_align8_le (x : Nat) : bwenAlign8 x ≤ x + 7 := by
  rw [bwenAlign8, Nat.mul_comm]
  exact Nat.le_trans (Nat.le_add_right _ ((x + 7) % 8)) (Nat.le_of_eq (Nat.div_add_mod (x + 7) 8))
private theorem sos1_prod_lt {p md : Nat} (hp : p ≤ 16384) (hmd : md ≤ p + 2) :
    md * bwenAlign8 p < 2 ^ 40 :=
  Nat.lt_of_le_of_lt (Nat.mul_le_mul (Nat.le_trans hmd (Nat.add_le_add_right hp 2))
    (Nat.le_trans (n_align8_le p) (Nat.add_le_add_right hp 7))) (by decide)
private def sos1BufsSh (st0 : BwenL0C1StateStruct) (sb0 : L0C1Bufs) : Mem 64 → Prop :=
  Shield (array64 st0.pPoolPHi sb0.poolPHiWs ⋆ array64 st0.pPoolBeta sb0.poolBetaWs ⋆
    array64 st0.pWork2n sb0.w2nWs ⋆ array64 st0.pColNormHi sb0.colNormHiWs ⋆
    array (t := i8) st0.pColNormOk sb0.colNormOkBs ⋆
    array (t := i8) st0.pTileAssign sb0.tileAssignBs ⋆ array64 st0.pTileTheta sb0.tileThetaWs ⋆
    array64 st0.pTileF64 sb0.tileF64Ws ⋆ array64 st0.pTileU64 sb0.tileU64Ws ⋆
    array64 st0.pTileClG sb0.tileClGWs ⋆ array64 st0.pTileMpMax sb0.tileMpMaxWs ⋆
    array64 st0.pTileMpCnt sb0.tileMpCntWs ⋆ array64 st0.pCjBuf sb0.cjWs ⋆
    array64 st0.pTmpBeta sb0.tmpBetaWs)
private theorem sos1_unpack_st {stPtr : BitVec 64} {st0 : BwenL0C1StateStruct} {sb0 : L0C1Bufs}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (L0C1StateMem stPtr st0 sb0 ⋆ R) m) :
    (stackStCells stPtr st0 ⋆ array (t := i8) st0.pStackAssign sb0.stackAssignBs ⋆
      array64 st0.pStackMm sb0.stackMmWs ⋆ sos1BufsSh st0 sb0 ⋆ R) m := by
  unfold L0C1StateMem at hm; rw [l0c1StMem_split_stack] at hm; unfold sos1BufsSh Shield; fperm hm
private theorem sos1_pack_st {stPtr errC sp' curPos' : BitVec 64} {st0 : BwenL0C1StateStruct}
    {sb0 : L0C1Bufs} {sa' : List (BitVec 8)} {mm' : List (BitVec 64)}
    {R : Mem 64 → Prop} {m' : Mem 64}
    (hm' : (cell64 (stPtr + 32#64) errC ⋆ cell64 (stPtr + 96#64) st0.pStackAssign ⋆
      cell64 (stPtr + 104#64) st0.pStackMm ⋆ cell64 (stPtr + 184#64) st0.flags ⋆
      cell64 (stPtr + 208#64) st0.maxDepth ⋆ cell64 (stPtr + 232#64) st0.stride ⋆
      cell64 (stPtr + 248#64) sp' ⋆ cell64 (stPtr + 264#64) curPos' ⋆ stackStShield stPtr st0 ⋆
      array (t := i8) st0.pStackAssign sa' ⋆ array64 st0.pStackMm mm' ⋆
      sos1BufsSh st0 sb0 ⋆ R) m') :
    (L0C1StateMem stPtr
      { st0 with cert := { st0.cert with err_code := errC }, sp := sp', curPos := curPos' }
      { sb0 with stackAssignBs := sa', stackMmWs := mm' } ⋆ R) m' := by
  unfold L0C1StateMem; rw [← l0c1StMem_join_stack stPtr st0 errC sp' curPos']
  unfold sos1BufsSh Shield at hm'; fperm hm'
private theorem sos1_mk_wf {n p M maxD : Nat} {sb0 : L0C1Bufs} (hwf : L0C1BufsWf n p M maxD sb0)
    (sa' : List (BitVec 8)) (mm' : List (BitVec 64))
    (hsa : sa'.length = maxD * bwenAlign8 p) (hmm : mm'.length = maxD) :
    L0C1BufsWf n p M maxD { sb0 with stackAssignBs := sa', stackMmWs := mm' } :=
  ⟨hwf.1, hwf.2.1, hwf.2.2.1, hwf.2.2.2.1, hwf.2.2.2.2.1, hsa, hmm, hwf.2.2.2.2.2.2.2.1,
   hwf.2.2.2.2.2.2.2.2.1, hwf.2.2.2.2.2.2.2.2.2.1, hwf.2.2.2.2.2.2.2.2.2.2.1,
   hwf.2.2.2.2.2.2.2.2.2.2.2.1, hwf.2.2.2.2.2.2.2.2.2.2.2.2.1, hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
   hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩


/-! ## 1. Pure Stack-Row & Compact State-Cell Helpers -/

public section

private c0_subexpr! sos1PostCopySub from l0c1_step_sos1_body at
  [to_jnz 1, jnzF,
   to_group 1, entry, to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF,
   to_group 1, entry, to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF,
   to_loop 1, body 0, to_jnz 1, jnzF, to_group 1]

private def sos1LoopSh (stPtr : BitVec 64) (st0 : BwenL0C1StateStruct)
    (sb0 : L0C1Bufs) (RsaRest Rbufs : Mem 64 → Prop) : Mem 64 → Prop :=
  Shield (cell64 (stPtr + 96#64) st0.pStackAssign ⋆ cell64 (stPtr + 104#64) st0.pStackMm ⋆
    cell64 (stPtr + 184#64) st0.flags ⋆ cell64 (stPtr + 208#64) st0.maxDepth ⋆
    cell64 (stPtr + 232#64) st0.stride ⋆ cell64 (stPtr + 248#64) st0.sp ⋆
    stackStShield stPtr st0 ⋆ RsaRest ⋆ array64 st0.pStackMm sb0.stackMmWs ⋆ Rbufs)

private theorem sos1_tag3_post_copy_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {pBV compPtr certWPtr clenW stPtr gBV cntBV c0Ptr c1Ptr jFin : BitVec 64}
    {compDB : Bool}
    {P : UnifiedProb} {lam0 : RVec P.p} {compWs certWs : List (BitVec 64)}
    {st0 : BwenL0C1StateStruct} {sb0 : L0C1Bufs} {tileLeaves : List (L0C1TileLeaf P.p)}
    {tol : Rat} {extra : RVec P.p → Prop} {R Rbufs RsaRest : Mem 64 → Prop} {m1 : Mem 64}
    {r0Init r1 : List (BitVec 8)}
    (hRo : L0C1StepRo st0.flags compPtr certWPtr compWs certWs R)
    (hpEq : pBV.toNat = P.p) (_hpM : P.p ≤ l0c1MaxP) (_hp16k : P.p ≤ 16384)
    (hcompL : l0c1HasCompDist st0.flags = true → compWs.length = P.p)
    (hclenEq : clenW.toNat = certWs.length) (hclen58 : certWs.length < 2 ^ 58)
    (hcur2 : (st0.curPos + 2#64).toNat = st0.curPos.toNat + 2)
    (hStrEq : st0.stride.toNat = bwenAlign8 P.p) (hStrGeP : P.p ≤
      bwenAlign8 P.p) (_hmdLe : st0.maxDepth.toNat ≤ P.p + 2)
    (hSaL : sb0.stackAssignBs.length = st0.maxDepth.toNat * bwenAlign8 P.p)
    (hMmL : sb0.stackMmWs.length = st0.maxDepth.toNat)
    (hspPos : 0 < st0.sp.toNat) (hspLt : st0.sp.toNat < st0.maxDepth.toNat)
    (hsp1 : (st0.sp + 1#64).toNat = st0.sp.toNat + 1)
    (hProdLt : st0.maxDepth.toNat * bwenAlign8 P.p < 2 ^ 40)
    (hPtSelf : L0C1PtEq st0 st0) (_h0BV : ((0 : BitVec 64)).toNat = 0)
    (hCompD : compDB = l0c1HasCompDist st0.flags)
    (hgLt : gBV.toNat < 64) (hcntPos : 0 < cntBV.toNat) (_hcntLeP : cntBV.toNat ≤ P.p)
    (hcntFit : st0.curPos.toNat + 2 + cntBV.toNat ≤ clenW.toNat)
    (hc0Eq' : st0.pStackAssign + (st0.sp - 1#64) * st0.stride = c0Ptr)
    (hc1Eq : st0.pStackAssign + st0.sp * st0.stride = c1Ptr)
    (hr0L : r0Init.length = bwenAlign8 P.p) (hr1L' : r1.length = bwenAlign8 P.p)
    (hr0InitDef : r0Init = (sb0.stackAssignBs.drop ((st0.sp.toNat - 1) *
      bwenAlign8 P.p)).take (bwenAlign8 P.p))
    (hCopyAll : ∀ k : Fin P.p, r1.getD k.val 0#8 =
      (decodeL0C1Node P.p (bwenAlign8 P.p) sb0.stackAssignBs sb0.stackMmWs (st0.sp.toNat -
        1)).raw k)
    (hInv0 : let compId : Fin P.p → Nat := fun j =>
      if l0c1HasCompDist st0.flags then (compWs.getD j.val 0#64).toNat else 0
      L0C1PoolInv P lam0 st0.flags st0.cardK.toNat (f64ValRat st0.deltaMin) compId
        st0.poolM.toNat (decodePool P.p sb0.poolPHiWs sb0.poolBetaWs st0.poolLen.toNat) tol
        (decodeL0C1Node P.p (bwenAlign8 P.p) sb0.stackAssignBs sb0.stackMmWs (st0.sp.toNat - 1) ::
          decodeL0C1Stack P.p (bwenAlign8 P.p) sb0.stackAssignBs sb0.stackMmWs (st0.sp.toNat -
            1)) tileLeaves extra)
    (hRsaRest : RsaRest = Shield (array (t :=
      i8) st0.pStackAssign (sb0.stackAssignBs.take ((st0.sp.toNat - 1) * bwenAlign8 P.p)) ⋆
      array (t := i8) (st0.pStackAssign + BitVec.ofNat 64 (st0.sp.toNat * bwenAlign8 P.p +
        bwenAlign8 P.p))
        (sb0.stackAssignBs.drop (st0.sp.toNat * bwenAlign8 P.p + bwenAlign8 P.p))))
    (hm1 : (cell64 (stPtr + 32#64) st0.cert.err_code ⋆
      cell64 (stPtr + 96#64) st0.pStackAssign ⋆ cell64 (stPtr + 104#64) st0.pStackMm ⋆
      cell64 (stPtr + 184#64) st0.flags ⋆ cell64 (stPtr + 208#64) st0.maxDepth ⋆
      cell64 (stPtr + 232#64) st0.stride ⋆ cell64 (stPtr + 248#64) st0.sp ⋆
      cell64 (stPtr + 264#64) (st0.curPos + 2#64) ⋆ stackStShield stPtr st0 ⋆
      array (t := i8) c0Ptr r0Init ⋆ array (t := i8) c1Ptr r1 ⋆ RsaRest ⋆
      array64 st0.pStackMm sb0.stackMmWs ⋆ Rbufs ⋆ R) m1)
    (hPack : ∀ (errC sp' curPos' : BitVec 64) (sa' : List (BitVec 8)) (mm' : List (BitVec 64)) (m' :
      Mem 64),
      (cell64 (stPtr + 32#64) errC ⋆
        cell64 (stPtr + 96#64) st0.pStackAssign ⋆ cell64 (stPtr + 104#64) st0.pStackMm ⋆
        cell64 (stPtr + 184#64) st0.flags ⋆ cell64 (stPtr + 208#64) st0.maxDepth ⋆
        cell64 (stPtr + 232#64) st0.stride ⋆ cell64 (stPtr + 248#64) sp' ⋆
        cell64 (stPtr + 264#64) curPos' ⋆ stackStShield stPtr st0 ⋆
        array (t := i8) st0.pStackAssign sa' ⋆ array64 st0.pStackMm mm' ⋆ Rbufs ⋆ R) m' →
      (L0C1StateMem stPtr { st0 with cert :=
        { st0.cert with err_code := errC }, sp := sp', curPos := curPos' }
        { sb0 with stackAssignBs := sa', stackMmWs := mm' } ⋆ R) m')
    (hMkWf : ∀ (sa' : List (BitVec 8)) (mm' : List (BitVec 64)),
      sa'.length = st0.maxDepth.toNat * bwenAlign8 P.p → mm'.length = st0.maxDepth.toNat →
      L0C1BufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat
        { sb0 with stackAssignBs := sa', stackMmWs := mm' })
    (hErrAdj : ∀ (curP' : BitVec 64) (r0 r1 : List (BitVec 8)) (mm' : List (BitVec 64)) (m' :
      Mem 64),
      r0.length = bwenAlign8 P.p → r1.length = bwenAlign8 P.p → mm'.length = st0.maxDepth.toNat →
      (cell64 (stPtr + 32#64) 8#64 ⋆
        cell64 (stPtr + 96#64) st0.pStackAssign ⋆ cell64 (stPtr + 104#64) st0.pStackMm ⋆
        cell64 (stPtr + 184#64) st0.flags ⋆ cell64 (stPtr + 208#64) st0.maxDepth ⋆
        cell64 (stPtr + 232#64) st0.stride ⋆ cell64 (stPtr + 248#64) st0.sp ⋆
        cell64 (stPtr + 264#64) curP' ⋆ stackStShield stPtr st0 ⋆
        array (t := i8) (st0.pStackAssign + (st0.sp - 1#64) * st0.stride) r0 ⋆
        array (t := i8) (st0.pStackAssign + st0.sp * st0.stride) r1 ⋆ RsaRest ⋆
        array64 st0.pStackMm mm' ⋆ Rbufs ⋆ R) m' →
      Q (false, ()) m')
    (hQ : ∀ (ok : Bool) (st' : BwenL0C1StateStruct) (sb' : L0C1Bufs) (m' : Mem 64),
      L0C1PtEq st' st0 → st'.poolLen = st0.poolLen → st'.tileCnt = st0.tileCnt →
      st'.leavesChecked = st0.leavesChecked → st'.minDLo = st0.minDLo →
      st'.sp.toNat ≤ st0.maxDepth.toNat →
      sb'.poolPHiWs = sb0.poolPHiWs → sb'.poolBetaWs = sb0.poolBetaWs →
      sb'.colNormHiWs = sb0.colNormHiWs → sb'.colNormOkBs = sb0.colNormOkBs →
      sb'.tileAssignBs = sb0.tileAssignBs → sb'.tileThetaWs = sb0.tileThetaWs →
      sb'.tileF64Ws = sb0.tileF64Ws → sb'.tileU64Ws = sb0.tileU64Ws →
      L0C1BufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sb' →
      (L0C1StateMem stPtr st' sb' ⋆ R) m' →
      (ok = true →
        st0.curPos.toNat ≤ st'.curPos.toNat ∧ st'.curPos.toNat ≤ clenW.toNat ∧
        st'.curPos.toNat = st0.curPos.toNat + 2 + cntBV.toNat ∧
        let compId : Fin P.p → Nat := fun j =>
          if l0c1HasCompDist st0.flags then (compWs.getD j.val 0#64).toNat else 0
        L0C1PoolInv P lam0 st0.flags st0.cardK.toNat (f64ValRat st0.deltaMin) compId
          st0.poolM.toNat (decodePool P.p sb'.poolPHiWs sb'.poolBetaWs st'.poolLen.toNat) tol
          (decodeL0C1Stack P.p st'.stride.toNat sb'.stackAssignBs sb'.stackMmWs st'.sp.toNat)
            tileLeaves extra) →
      Q (ok, ()) m') :
    wp Γ Q X (sos1PostCopySub pBV compPtr certWPtr 3#64 stPtr compDB gBV cntBV
      (sb0.stackMmWs.getD (st0.sp.toNat - 1) 0#64) c0Ptr c1Ptr (BitVec.ofNat 8 (3 +
        gBV.toNat)) jFin) m1 := by
  unfold sos1PostCopySub
  let compId : Fin P.p → Nat := fun j => if l0c1HasCompDist st0.flags then
    (compWs.getD j.val 0#64).toNat else 0
  let ndTop : L0C1Node P.p := decodeL0C1Node P.p (bwenAlign8 P.p) sb0.stackAssignBs sb0.stackMmWs
    (st0.sp.toNat - 1)
  let restStack : List (L0C1Node P.p) := decodeL0C1Stack P.p (bwenAlign8 P.p) sb0.stackAssignBs
    sb0.stackMmWs (st0.sp.toNat - 1)
  let gF : Fin 64 := ⟨gBV.toNat, hgLt⟩
  have hspM1Mm : st0.sp.toNat - 1 < sb0.stackMmWs.length :=
    hMmL ▸ Nat.lt_trans (n_sub1_lt hspPos) hspLt
  have hmm0Eq : sb0.stackMmWs[st0.sp.toNat - 1]'hspM1Mm =
      sb0.stackMmWs.getD (st0.sp.toNat - 1) 0#64 :=
    getElem_eq_getD sb0.stackMmWs 0#64 hspM1Mm rfl
  have hModG : gBV.toNat % 64 = gBV.toNat := Nat.mod_eq_of_lt hgLt
  sym =>
    fsteps
    · tactic =>
        exact hErrAdj (st0.curPos + 2#64) r0Init r1 sb0.stackMmWs _ hr0L hr1L' hMmL
          (by rw [hc0Eq', hc1Eq]; framecalc)
    · ftactic =>
        have hgFree : ((ndTop.mm >>> gF.val) &&& 1#64) = 0#64 := by
          dsimp only [ndTop, decodeL0C1Node, gF]; assumption
        have hNoMtag : ∀ k : Fin P.p, ndTop.raw k ≠ BitVec.ofNat 8 (3 + gF.val) := by
          intro k heq
          have hwf := hInv0.2.1 ndTop (List.mem_cons_self ..)
          rcases hwf.1 k with h0 | h1 | h2 | ⟨g', hge, hbt⟩
          · exact (bv8_3_add_ne gF).1 (heq.symm.trans h0)
          · exact (bv8_3_add_ne gF).2.1 (heq.symm.trans h1)
          · exact (bv8_3_add_ne gF).2.2 (heq.symm.trans h2)
          · have hgEq : g' = gF := bv8_3_add_inj (hge.symm.trans heq)
            subst hgEq; rw [hgFree] at hbt; cases hbt
        let mtag8 : BitVec 8 := BitVec.ofNat 8 (3 + gF.val)
        have hm1Sh : (cell64 (stPtr + 32#64) st0.cert.err_code ⋆
            cell64 (stPtr + 264#64) (st0.curPos + 2#64) ⋆
            array (t := i8) c0Ptr r0Init ⋆ array (t := i8) c1Ptr r1 ⋆
            sos1LoopSh stPtr st0 sb0 RsaRest Rbufs ⋆ R) m1 := by
          unfold sos1LoopSh Shield; fperm hm1
        have hErrSh : ∀ (r0S r1S : List (BitVec 8)) (m' : Mem 64),
            r0S.length = bwenAlign8 P.p → r1S.length = bwenAlign8 P.p →
            (cell64 (stPtr + 32#64) 8#64 ⋆ cell64 (stPtr + 264#64) (st0.curPos + 2#64) ⋆
              array (t := i8) c0Ptr r0S ⋆ array (t := i8) c1Ptr r1S ⋆
              sos1LoopSh stPtr st0 sb0 RsaRest Rbufs ⋆ R) m' →
            Q (false, ()) m' := fun r0S r1S m' h1 h2 hm' =>
          hErrAdj (st0.curPos + 2#64) r0S r1S sb0.stackMmWs m' h1 h2 hMmL (by
            unfold sos1LoopSh Shield at hm'; rw [hc0Eq', hc1Eq]; fperm hm')
        clear hm1
        refine wp_loop_inv (ts := [i64, i64])
          (fun (cid0, rBV, ()) m2 =>
            ∃ r0S r1S : List (BitVec 8),
              (cell64 (stPtr + 32#64) st0.cert.err_code ⋆
                cell64 (stPtr + 264#64) (st0.curPos + 2#64) ⋆
                array (t := i8) c0Ptr r0S ⋆ array (t := i8) c1Ptr r1S ⋆
                sos1LoopSh stPtr st0 sb0 RsaRest Rbufs ⋆ R) m2 ∧
              r0S.length = bwenAlign8 P.p ∧ r1S.length = bwenAlign8 P.p ∧ rBV.toNat ≤ cntBV.toNat ∧
              (∀ k : Fin P.p, r1S.getD k.val 0#8 = mtag8 → ndTop.raw k = 0#8) ∧
              (∀ k : Fin P.p, r0S.getD k.val 0#8 = if r1S.getD k.val 0#8 =
                mtag8 then 1#8 else ndTop.raw k) ∧
              (∀ k : Fin P.p, r1S.getD k.val 0#8 ≠ mtag8 → r1S.getD k.val 0#8 = ndTop.raw k) ∧
              (rBV.toNat = 0 → ∀ k : Fin P.p, r1S.getD k.val 0#8 ≠ mtag8) ∧
              (l0c1HasCompDist st0.flags = true → 0 < rBV.toNat →
                ∀ k : Fin P.p, r1S.getD k.val 0#8 = mtag8 → compId k = cid0.toNat))
          (fun (_, rBV, ()) _ => cntBV.toNat - rBV.toNat)
          (fun J2 hJ2 => by
            sym => fsteps; tactic =>
              refine ⟨r0Init, r1, hm1Sh, hr0L, hr1L', Nat.zero_le _,
                fun k h => absurd (hCopyAll k ▸ h) (hNoMtag k),
                fun k => by rw [hCopyAll k, ite_eq_right (hNoMtag k)]; rw [hr0InitDef]; exact
                  i8_row_take_getD (j := k.val) (Nat.lt_of_lt_of_le k.isLt hStrGeP),
                fun k _ => hCopyAll k, fun _ k => by rw [hCopyAll k]; exact hNoMtag k,
                fun _ h0 => absurd h0 (Nat.not_lt_zero _)⟩)
          (fun J2 (cid0, rBV, ()) m2 ⟨r0S, r1S, hm2, hr0SL, hr1SL, hrLe, hSUnd, hr0Eq, hr1Oth,
            hr0Empty, hSComp⟩ ih2 => ?_)
        have hRo2 := stepRo_lift (m := m2)
          (P := cell64 (stPtr + 32#64) st0.cert.err_code ⋆
            cell64 (stPtr + 264#64) (st0.curPos + 2#64) ⋆
            array (t := i8) c0Ptr r0S ⋆ array (t := i8) c1Ptr r1S ⋆
            sos1LoopSh stPtr st0 sb0 RsaRest Rbufs)
          (by fperm hm2) hRo
        obtain ⟨hComp2, ⟨Rw2, hRw2⟩⟩ := hRo2
        by_cases hrDone : cntBV.toNat ≤ rBV.toNat
        ·
          -- Exit `r < cnt` loop: `stack_mm[sp] = mm0 | (1 << g)`, `sp++`, `cur_pos += cnt`, `return
          -- true`!
          have hm2Full : (cell64 (stPtr + 32#64) st0.cert.err_code ⋆
              cell64 (stPtr + 96#64) st0.pStackAssign ⋆ cell64 (stPtr + 104#64) st0.pStackMm ⋆
              cell64 (stPtr + 184#64) st0.flags ⋆ cell64 (stPtr + 208#64) st0.maxDepth ⋆
              cell64 (stPtr + 232#64) st0.stride ⋆ cell64 (stPtr + 248#64) st0.sp ⋆
              cell64 (stPtr + 264#64) (st0.curPos + 2#64) ⋆ stackStShield stPtr st0 ⋆
              array (t := i8) c0Ptr r0S ⋆ array (t := i8) c1Ptr r1S ⋆ RsaRest ⋆
              array64 st0.pStackMm sb0.stackMmWs ⋆ Rbufs ⋆ R) m2 := by
            unfold sos1LoopSh Shield at hm2; fperm hm2
          clear hm2 hRw2 hComp2
          have hrEq : rBV.toNat = cntBV.toNat := Nat.le_antisymm hrLe hrDone
          let mmFin := sb0.stackMmWs.set st0.sp.toNat (ndTop.mm ||| (1#64 <<< gF.val))
          let saFin := sb0.stackAssignBs.take ((st0.sp.toNat - 1) * bwenAlign8 P.p) ++
            r0S ++ r1S ++ sb0.stackAssignBs.drop (st0.sp.toNat * bwenAlign8 P.p + bwenAlign8 P.p)
          have hRej := array_i8_adj_rows_rejoin (base := st0.pStackAssign)
            hSaL hr0SL hr1SL hspPos hspLt hStrEq hProdLt
          have hcurFin : (st0.curPos + 2#64 + cntBV).toNat =
              st0.curPos.toNat + 2 + cntBV.toNat := by
            rw [BitVec.toNat_add, hcur2]
            exact Nat.mod_eq_of_lt (Nat.lt_trans (Nat.lt_of_le_of_lt (hclenEq ▸ hcntFit) hclen58)
              (by decide))
          sym =>
            fsteps_nogrp
            tactic =>
              let stFin : BwenL0C1StateStruct :=
                { st0 with sp := st0.sp + 1#64, curPos := st0.curPos + 2#64 + cntBV }
              have hPackT3 : ∀ m', (cell64 (stPtr + 32#64) st0.cert.err_code ⋆
                  cell64 (stPtr + 96#64) st0.pStackAssign ⋆ cell64 (stPtr + 104#64) st0.pStackMm ⋆
                  cell64 (stPtr + 184#64) st0.flags ⋆ cell64 (stPtr + 208#64) st0.maxDepth ⋆
                  cell64 (stPtr + 232#64) st0.stride ⋆ cell64 (stPtr + 248#64) (st0.sp + 1#64) ⋆
                  cell64 (stPtr + 264#64) (st0.curPos + 2#64 + cntBV) ⋆ stackStShield stPtr st0 ⋆
                  array (t := i8) c0Ptr r0S ⋆
                  array (t := i8) c1Ptr r1S ⋆ RsaRest ⋆
                  array64 st0.pStackMm mmFin ⋆ Rbufs ⋆ R) m' →
                (L0C1StateMem stPtr stFin
                  { sb0 with stackAssignBs := saFin, stackMmWs := mmFin } ⋆ R) m' := by
                intro m' hm'
                refine hPack st0.cert.err_code (st0.sp + 1#64) (st0.curPos + 2#64 +
                  cntBV) saFin mmFin m' ?_
                rw [hRsaRest] at hm'; unfold Shield at hm'; dsimp only [saFin]
                rw [← hRej.2.2, hc0Eq', hc1Eq]; fperm hm'
              have hMmTop' : sb0.stackMmWs[st0.sp.toNat - 1]'hspM1Mm =
                  sb0.stackMmWs.getD (st0.sp.toNat - 1) 0#64 := hmm0Eq
              refine hQ true stFin { sb0 with stackAssignBs := saFin, stackMmWs := mmFin } _
                hPtSelf rfl rfl rfl rfl (by dsimp only [stFin]; exact hsp1 ▸ hspLt)
                rfl rfl rfl rfl rfl rfl rfl rfl (hMkWf saFin mmFin hRej.1 (by simp [mmFin, hMmL]))
                (hPackT3 _ (by dsimp only [mmFin, ndTop, decodeL0C1Node, gF]; framecalc))
                fun _ => ⟨by dsimp only [stFin]; rw [hcurFin]
                             exact Nat.le_trans (Nat.le_add_right _ 2) (Nat.le_add_right _ _),
                  by dsimp only [stFin]; rw [hcurFin]; exact hcntFit,
                  by dsimp only [stFin]; rw [hcurFin], ?_⟩
              have hStFin : decodeL0C1Stack P.p stFin.stride.toNat saFin mmFin stFin.sp.toNat =
                  decodeL0C1Node P.p (bwenAlign8 P.p) saFin mmFin st0.sp.toNat ::
                  decodeL0C1Node P.p (bwenAlign8 P.p) saFin mmFin (st0.sp.toNat - 1) :: restStack :=
                    by
                dsimp only [stFin]; rw [hStrEq, hsp1]
                simp only [decodeL0C1Stack]; congr 1
                rw [n_sub1_add1 hspPos]
                simp only [decodeL0C1Stack]; congr 1
                refine decodeL0C1Stack_congr (st0.sp.toNat - 1) (fun r hr j => ?_) (fun r hr => ?_)
                · rw [hRej.2.1 r (Nat.lt_trans hr (Nat.lt_trans (n_sub1_lt hspPos) hspLt)) j.val
                    (Nat.lt_of_lt_of_le j.isLt hStrGeP)]
                  simp [Nat.ne_of_lt hr, Nat.ne_of_lt (Nat.lt_trans hr (n_sub1_lt hspPos))]
                · dsimp only [mmFin]; rw [list_set_getD_eq _ _ _ _ _ (hMmL ▸ hspLt)]
                  simp [Nat.ne_of_lt (Nat.lt_trans hr (n_sub1_lt hspPos))]
              rw [hStFin]
              let S : Fin P.p → Bool := fun k => decide (r1S.getD k.val 0#8 = mtag8)
              refine l0c1_poolInv_sos1_branch (g := gF) (S := S) hInv0 hgFree
                (fun k hk => hSUnd k (of_decide_eq_true hk))
                (fun hcd k₁ k₂ h1 h2 => by
                  change compId k₁ = compId k₂
                  rw [hSComp hcd (hrEq ▸ hcntPos) k₁ (of_decide_eq_true h1),
                    hSComp hcd (hrEq ▸ hcntPos) k₂ (of_decide_eq_true h2)])
                (by
                  dsimp only [decodeL0C1Node, mmFin]; rw [list_set_getD_eq _ _ _ _ _ (hMmL ▸ hspLt)]
                  simp [n_sub1_ne hspPos])
                (by
                  dsimp only [decodeL0C1Node, mmFin]; rw [list_set_getD_eq _ _ _ _ _ (hMmL ▸ hspLt)]
                  simp only [↓reduceIte]; rfl)
                (fun k => by
                  dsimp only [decodeL0C1Node, S]
                  rw [hRej.2.1 (st0.sp.toNat - 1) (Nat.lt_trans (n_sub1_lt hspPos) hspLt) k.val
                    (Nat.lt_of_lt_of_le k.isLt hStrGeP)]
                  simp only [↓reduceIte, decide_eq_true_eq]; exact hr0Eq k)
                (fun k => by
                  dsimp only [decodeL0C1Node, S]
                  rw [hRej.2.1 st0.sp.toNat hspLt k.val (Nat.lt_of_lt_of_le k.isLt hStrGeP)]
                  simp only [(n_sub1_ne hspPos).symm, ↓reduceIte, decide_eq_true_eq]
                  by_cases hm : r1S.getD k.val 0#8 = mtag8
                  · rw [ite_eq_left hm, hm]
                  · rw [ite_eq_right hm]; exact hr1Oth k hm)
        · -- Body of `r < cnt` loop
          have hrLt : rBV.toNat < cntBV.toNat := Nat.lt_of_not_ge hrDone
          have hr1 := bv64_add1_toNat rBV
            (Nat.lt_of_le_of_lt hrLt (Nat.lt_of_le_of_lt (Nat.le_trans _hcntLeP _hpM) (by decide)))
          have hrFitCw : rBV.toNat + st0.curPos.toNat + 2 < certWs.length :=
            n_cur2_lt hrLt (hclenEq ▸ hcntFit)
          sym =>
            fsteps_nogrp; fstep; fsteps_nogrp
            all_goals ftactic => try exact hErrSh r0S r1S _ hr0SL hr1SL (by framecalc)
            ftactic =>
              let idxBV := certWs.getD (st0.curPos.toNat + 2 + rBV.toNat) 0#64
              have hcwR : certWs[rBV.toNat + st0.curPos.toNat + 2]'hrFitCw = idxBV :=
                getElem_eq_getD certWs 0#64 hrFitCw (n_cur2_eq _ _)
              have hidxLt : idxBV.toNat < P.p := by
                have h : (certWs[rBV.toNat + st0.curPos.toNat + 2]'hrFitCw).toNat < pBV.toNat := by
                  first | assumption | exact Nat.lt_of_not_ge (by assumption)
                rwa [hcwR, hpEq] at h
              let idxF : Fin P.p := ⟨idxBV.toNat, hidxLt⟩
              have hidxR0 : idxBV.toNat < r0S.length := hr0SL ▸ Nat.lt_of_lt_of_le hidxLt hStrGeP
              have hidxR1 : idxBV.toNat < r1S.length := hr1SL ▸ Nat.lt_of_lt_of_le hidxLt hStrGeP
              have hr1Idx0 : r1S.getD idxBV.toNat 0#8 = 0#8 := by
                have h1 : BitVec.setWidth 32 (r1S[(certWs[rBV.toNat + st0.curPos.toNat +
                  2]'hrFitCw).toNat]'(by rw [hcwR]; exact hidxR1)) = 0#32 := by assumption
                have h2 := bv8_eq_of_setWidth32_eq (b := 0#8) h1
                have h3 : r1S[(certWs[rBV.toNat + st0.curPos.toNat + 2]'hrFitCw).toNat]'(by
                    rw [hcwR]; exact hidxR1) = r1S.getD idxBV.toNat 0#8 :=
                  getElem_eq_getD r1S 0#8 (by rw [hcwR]; exact hidxR1) (congrArg BitVec.toNat hcwR)
                rwa [h3] at h2
              have hndIdx0 : ndTop.raw idxF = 0#8 := by
                have hne : r1S.getD idxBV.toNat 0#8 ≠ mtag8 := by
                  rw [hr1Idx0]; exact (bv8_3_add_ne gF).1.symm
                rw [← hr1Oth idxF hne]; exact hr1Idx0
              -- Join `cid0'` after `if (comp_d)`!
              refine wp_join_same_eb (ts := [i64])
                (fun (cidN, ()) =>
                  l0c1HasCompDist st0.flags = true →
                    compId idxF = cidN.toNat ∧ (0 < rBV.toNat → cidN = cid0))
                (fun Jc hJc => ?_)
                (fun _ (cidN, ()) hCidN => by
                  sym =>
                    fsteps_nogrp
                    · tactic => rw [hr1]; exact n_sub_lt hrLt
                    · tactic =>
                        let r0N := r0S.set idxBV.toNat 1#8
                        let r1N := r1S.set idxBV.toNat mtag8
                        refine ⟨r0N, r1N, (by
                            dsimp only [r0N, r1N, mtag8, gF]; rw [← hcwR]; framecalc),
                          by simp [r0N, hr0SL], by simp [r1N, hr1SL], hr1 ▸ hrLt,
                          fun k hk => by
                            dsimp only [r1N] at hk; rw [list_set_getD_eq _ _ _ _ _ hidxR1] at hk
                            by_cases hki : k.val = idxBV.toNat
                            · have hkf : k = idxF := Fin.ext hki; subst hkf; exact hndIdx0
                            · simp only [hki, ↓reduceIte] at hk; exact hSUnd k hk,
                          fun k => by
                            dsimp only [r0N, r1N]
                            rw [list_set_getD_eq _ _ _ _ _ hidxR0,
                              list_set_getD_eq _ _ _ _ _ hidxR1]
                            by_cases hki : k.val = idxBV.toNat
                            · simp [hki]
                            · simp only [hki, ↓reduceIte]; exact hr0Eq k,
                          fun k hne => by
                            dsimp only [r1N] at hne ⊢
                            rw [list_set_getD_eq _ _ _ _ _ hidxR1] at hne ⊢
                            by_cases hki : k.val = idxBV.toNat
                            · simp [hki] at hne
                            · simp only [hki, ↓reduceIte] at hne ⊢; exact hr1Oth k hne,
                          fun h0 => absurd (hr1 ▸ h0) (Nat.succ_ne_zero _),
                          fun hcd _ k hk => by
                            dsimp only [r1N] at hk; rw [list_set_getD_eq _ _ _ _ _ hidxR1] at hk
                            obtain ⟨hcIdx, hcSame⟩ := hCidN hcd
                            by_cases hki : k.val = idxBV.toNat
                            · have hkf : k = idxF := Fin.ext hki; subst hkf; exact hcIdx
                            · simp only [hki, ↓reduceIte] at hk
                              have hrPos : 0 < rBV.toNat :=
                                Nat.pos_of_ne_zero fun hr0 => absurd hk (hr0Empty hr0 k)
                              rw [hcSame hrPos]; exact hSComp hcd hrPos k hk⟩)
              by_cases hcdB : l0c1HasCompDist st0.flags = true
              · have hcompL' := hcompL hcdB
                obtain ⟨Rc2, hRc2⟩ := hComp2 hcdB
                have hcdBT : compDB = true := by rw [hCompD, hcdB]
                have hidxComp : (certWs[rBV.toNat + st0.curPos.toNat + 2]'hrFitCw).toNat <
                    compWs.length := by rw [hcwR, hcompL']; exact hidxLt
                sym =>
                  fsteps
                  all_goals ftactic => try exact hErrSh r0S r1S _ hr0SL hr1SL (by framecalc)
                  · -- `comp_d == true, r == 0`: `cid0 = comp_id[idx]`!
                    tactic =>
                      intro _
                      have hr0 : rBV.toNat = 0 := by
                        have h : rBV = 0 := by assumption
                        rw [h]; rfl
                      refine ⟨?_, fun hpos => absurd (hr0 ▸ hpos) (Nat.not_lt_zero _)⟩
                      dsimp only [compId]; rw [ite_eq_left hcdB]
                      rw [getElem_eq_getD compWs 0#64 hidxComp (congrArg BitVec.toNat hcwR)]
                  · -- `comp_d == true, r > 0`: `comp_id[idx] == cid0`!
                    tactic =>
                      intro _
                      refine ⟨?_, fun _ => rfl⟩
                      dsimp only [compId]; rw [ite_eq_left hcdB]
                      have h : compWs[(certWs[rBV.toNat + st0.curPos.toNat +
                        2]'hrFitCw).toNat]'hidxComp = cid0 := by assumption
                      have h' := congrArg BitVec.toNat h
                      rw [getElem_eq_getD compWs 0#64 hidxComp (congrArg BitVec.toNat hcwR)] at h'
                      exact h'
              · have hcdBF : compDB = false := by rw [hCompD]; exact Bool.eq_false_iff.mpr hcdB
                sym =>
                  fsteps
                  tactic => intro hcd; exact absurd hcd hcdB

private theorem sos1_tag4_post_copy_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {pBV compPtr certWPtr clenW stPtr gBV cntBV c0Ptr c1Ptr jFin : BitVec 64}
    {compDB : Bool}
    {P : UnifiedProb} {lam0 : RVec P.p} {compWs certWs : List (BitVec 64)}
    {st0 : BwenL0C1StateStruct} {sb0 : L0C1Bufs} {tileLeaves : List (L0C1TileLeaf P.p)}
    {tol : Rat} {extra : RVec P.p → Prop} {R Rbufs RsaRest : Mem 64 → Prop} {m1 : Mem 64}
    {r0Init r1 : List (BitVec 8)}
    (hRo : L0C1StepRo st0.flags compPtr certWPtr compWs certWs R)
    (hpEq : pBV.toNat = P.p) (_hpM : P.p ≤ l0c1MaxP) (hp16k : P.p ≤ 16384)
    (hclenEq : clenW.toNat = certWs.length) (hclen58 : certWs.length < 2 ^ 58)
    (hcur2 : (st0.curPos + 2#64).toNat = st0.curPos.toNat + 2)
    (hStrEq : st0.stride.toNat = bwenAlign8 P.p) (hStrGeP : P.p ≤
      bwenAlign8 P.p) (_hmdLe : st0.maxDepth.toNat ≤ P.p + 2)
    (hSaL : sb0.stackAssignBs.length = st0.maxDepth.toNat * bwenAlign8 P.p)
    (hMmL : sb0.stackMmWs.length = st0.maxDepth.toNat)
    (hspPos : 0 < st0.sp.toNat) (hspLt : st0.sp.toNat < st0.maxDepth.toNat)
    (hsp1 : (st0.sp + 1#64).toNat = st0.sp.toNat + 1)
    (hProdLt : st0.maxDepth.toNat * bwenAlign8 P.p < 2 ^ 40)
    (hPtSelf : L0C1PtEq st0 st0) (_h0BV : ((0 : BitVec 64)).toNat = 0)
    (hCompD : compDB = l0c1HasCompDist st0.flags)
    (hgLt : gBV.toNat < 64) (_hcntPos : 0 < cntBV.toNat) (_hcntLeP : cntBV.toNat ≤ P.p)
    (hcntFit : st0.curPos.toNat + 2 + cntBV.toNat ≤ clenW.toNat)
    (hc0Eq' : st0.pStackAssign + (st0.sp - 1#64) * st0.stride = c0Ptr)
    (hc1Eq : st0.pStackAssign + st0.sp * st0.stride = c1Ptr)
    (hr0L : r0Init.length = bwenAlign8 P.p) (hr1L' : r1.length = bwenAlign8 P.p)
    (hr0InitDef : r0Init = (sb0.stackAssignBs.drop ((st0.sp.toNat - 1) *
      bwenAlign8 P.p)).take (bwenAlign8 P.p))
    (hCopyAll : ∀ k : Fin P.p, r1.getD k.val 0#8 =
      (decodeL0C1Node P.p (bwenAlign8 P.p) sb0.stackAssignBs sb0.stackMmWs (st0.sp.toNat -
        1)).raw k)
    (hInv0 : let compId : Fin P.p → Nat := fun j =>
      if l0c1HasCompDist st0.flags then (compWs.getD j.val 0#64).toNat else 0
      L0C1PoolInv P lam0 st0.flags st0.cardK.toNat (f64ValRat st0.deltaMin) compId
        st0.poolM.toNat (decodePool P.p sb0.poolPHiWs sb0.poolBetaWs st0.poolLen.toNat) tol
        (decodeL0C1Node P.p (bwenAlign8 P.p) sb0.stackAssignBs sb0.stackMmWs (st0.sp.toNat - 1) ::
          decodeL0C1Stack P.p (bwenAlign8 P.p) sb0.stackAssignBs sb0.stackMmWs (st0.sp.toNat -
            1)) tileLeaves extra)
    (hRsaRest : RsaRest = Shield (array (t :=
      i8) st0.pStackAssign (sb0.stackAssignBs.take ((st0.sp.toNat - 1) * bwenAlign8 P.p)) ⋆
      array (t := i8) (st0.pStackAssign + BitVec.ofNat 64 (st0.sp.toNat * bwenAlign8 P.p +
        bwenAlign8 P.p))
        (sb0.stackAssignBs.drop (st0.sp.toNat * bwenAlign8 P.p + bwenAlign8 P.p))))
    (hm1 : (cell64 (stPtr + 32#64) st0.cert.err_code ⋆
      cell64 (stPtr + 96#64) st0.pStackAssign ⋆ cell64 (stPtr + 104#64) st0.pStackMm ⋆
      cell64 (stPtr + 184#64) st0.flags ⋆ cell64 (stPtr + 208#64) st0.maxDepth ⋆
      cell64 (stPtr + 232#64) st0.stride ⋆ cell64 (stPtr + 248#64) st0.sp ⋆
      cell64 (stPtr + 264#64) (st0.curPos + 2#64) ⋆ stackStShield stPtr st0 ⋆
      array (t := i8) c0Ptr r0Init ⋆ array (t := i8) c1Ptr r1 ⋆ RsaRest ⋆
      array64 st0.pStackMm sb0.stackMmWs ⋆ Rbufs ⋆ R) m1)
    (hPack : ∀ (errC sp' curPos' : BitVec 64) (sa' : List (BitVec 8)) (mm' : List (BitVec 64)) (m' :
      Mem 64),
      (cell64 (stPtr + 32#64) errC ⋆
        cell64 (stPtr + 96#64) st0.pStackAssign ⋆ cell64 (stPtr + 104#64) st0.pStackMm ⋆
        cell64 (stPtr + 184#64) st0.flags ⋆ cell64 (stPtr + 208#64) st0.maxDepth ⋆
        cell64 (stPtr + 232#64) st0.stride ⋆ cell64 (stPtr + 248#64) sp' ⋆
        cell64 (stPtr + 264#64) curPos' ⋆ stackStShield stPtr st0 ⋆
        array (t := i8) st0.pStackAssign sa' ⋆ array64 st0.pStackMm mm' ⋆ Rbufs ⋆ R) m' →
      (L0C1StateMem stPtr { st0 with cert :=
        { st0.cert with err_code := errC }, sp := sp', curPos := curPos' }
        { sb0 with stackAssignBs := sa', stackMmWs := mm' } ⋆ R) m')
    (hMkWf : ∀ (sa' : List (BitVec 8)) (mm' : List (BitVec 64)),
      sa'.length = st0.maxDepth.toNat * bwenAlign8 P.p → mm'.length = st0.maxDepth.toNat →
      L0C1BufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat
        { sb0 with stackAssignBs := sa', stackMmWs := mm' })
    (hErrAdj : ∀ (curP' : BitVec 64) (r0 r1 : List (BitVec 8)) (mm' : List (BitVec 64)) (m' :
      Mem 64),
      r0.length = bwenAlign8 P.p → r1.length = bwenAlign8 P.p → mm'.length = st0.maxDepth.toNat →
      (cell64 (stPtr + 32#64) 8#64 ⋆
        cell64 (stPtr + 96#64) st0.pStackAssign ⋆ cell64 (stPtr + 104#64) st0.pStackMm ⋆
        cell64 (stPtr + 184#64) st0.flags ⋆ cell64 (stPtr + 208#64) st0.maxDepth ⋆
        cell64 (stPtr + 232#64) st0.stride ⋆ cell64 (stPtr + 248#64) st0.sp ⋆
        cell64 (stPtr + 264#64) curP' ⋆ stackStShield stPtr st0 ⋆
        array (t := i8) (st0.pStackAssign + (st0.sp - 1#64) * st0.stride) r0 ⋆
        array (t := i8) (st0.pStackAssign + st0.sp * st0.stride) r1 ⋆ RsaRest ⋆
        array64 st0.pStackMm mm' ⋆ Rbufs ⋆ R) m' →
      Q (false, ()) m')
    (hQ : ∀ (ok : Bool) (st' : BwenL0C1StateStruct) (sb' : L0C1Bufs) (m' : Mem 64),
      L0C1PtEq st' st0 → st'.poolLen = st0.poolLen → st'.tileCnt = st0.tileCnt →
      st'.leavesChecked = st0.leavesChecked → st'.minDLo = st0.minDLo →
      st'.sp.toNat ≤ st0.maxDepth.toNat →
      sb'.poolPHiWs = sb0.poolPHiWs → sb'.poolBetaWs = sb0.poolBetaWs →
      sb'.colNormHiWs = sb0.colNormHiWs → sb'.colNormOkBs = sb0.colNormOkBs →
      sb'.tileAssignBs = sb0.tileAssignBs → sb'.tileThetaWs = sb0.tileThetaWs →
      sb'.tileF64Ws = sb0.tileF64Ws → sb'.tileU64Ws = sb0.tileU64Ws →
      L0C1BufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sb' →
      (L0C1StateMem stPtr st' sb' ⋆ R) m' →
      (ok = true →
        st0.curPos.toNat ≤ st'.curPos.toNat ∧ st'.curPos.toNat ≤ clenW.toNat ∧
        st'.curPos.toNat = st0.curPos.toNat + 2 + cntBV.toNat ∧
        let compId : Fin P.p → Nat := fun j =>
          if l0c1HasCompDist st0.flags then (compWs.getD j.val 0#64).toNat else 0
        L0C1PoolInv P lam0 st0.flags st0.cardK.toNat (f64ValRat st0.deltaMin) compId
          st0.poolM.toNat (decodePool P.p sb'.poolPHiWs sb'.poolBetaWs st'.poolLen.toNat) tol
          (decodeL0C1Stack P.p st'.stride.toNat sb'.stackAssignBs sb'.stackMmWs st'.sp.toNat)
            tileLeaves extra) →
      Q (ok, ()) m') :
    wp Γ Q X (sos1PostCopySub pBV compPtr certWPtr 4#64 stPtr compDB gBV cntBV
      (sb0.stackMmWs.getD (st0.sp.toNat - 1) 0#64) c0Ptr c1Ptr (BitVec.ofNat 8 (3 +
        gBV.toNat)) jFin) m1 := by
  unfold sos1PostCopySub
  let compId : Fin P.p → Nat := fun j => if l0c1HasCompDist st0.flags then
    (compWs.getD j.val 0#64).toNat else 0
  let ndTop : L0C1Node P.p := decodeL0C1Node P.p (bwenAlign8 P.p) sb0.stackAssignBs sb0.stackMmWs
    (st0.sp.toNat - 1)
  let restStack : List (L0C1Node P.p) := decodeL0C1Stack P.p (bwenAlign8 P.p) sb0.stackAssignBs
    sb0.stackMmWs (st0.sp.toNat - 1)
  let gF : Fin 64 := ⟨gBV.toNat, hgLt⟩
  have hspM1Mm : st0.sp.toNat - 1 < sb0.stackMmWs.length :=
    hMmL ▸ Nat.lt_trans (n_sub1_lt hspPos) hspLt
  have hmm0Eq : sb0.stackMmWs[st0.sp.toNat - 1]'hspM1Mm =
      sb0.stackMmWs.getD (st0.sp.toNat - 1) 0#64 :=
    getElem_eq_getD sb0.stackMmWs 0#64 hspM1Mm rfl
  have hNo255 : ∀ k : Fin P.p, ndTop.raw k ≠ 255#8 := by
    intro k heq
    have hwf := hInv0.2.1 ndTop (List.mem_cons_self ..)
    rcases hwf.1 k with h0 | h1 | h2 | ⟨g', hge, _⟩
    · exact absurd (heq.symm.trans h0) (by decide)
    · exact absurd (heq.symm.trans h1) (by decide)
    · exact absurd (heq.symm.trans h2) (by decide)
    · exact bv8_3_add_ne255 g' (hge.symm.trans heq)
  let mtag8 : BitVec 8 := BitVec.ofNat 8 (3 + gF.val)
  have hmtagNe255 : mtag8 ≠ 255#8 := bv8_3_add_ne255 gF
  sym =>
    fsteps
    · tactic =>
        exact hErrAdj (st0.curPos + 2#64) r0Init r1 sb0.stackMmWs _ hr0L hr1L' hMmL
          (by rw [hc0Eq', hc1Eq]; framecalc)
    · ftactic =>
        have hgAct : ((ndTop.mm >>> gF.val) &&& 1#64) = 1#64 := by
          have hne : ((ndTop.mm >>> gF.val) &&& 1#64) ≠ 0#64 := by
            dsimp only [ndTop, decodeL0C1Node, gF]; assumption
          exact bit_test_ne_zero_iff'.mp hne
        -- Loop `r < cnt`: mark `S` with `c0[idx] = 1, c1[idx] = 255`!
        have hm1Sh : (cell64 (stPtr + 32#64) st0.cert.err_code ⋆
            cell64 (stPtr + 264#64) (st0.curPos + 2#64) ⋆
            array (t := i8) c0Ptr r0Init ⋆ array (t := i8) c1Ptr r1 ⋆
            sos1LoopSh stPtr st0 sb0 RsaRest Rbufs ⋆ R) m1 := by
          unfold sos1LoopSh Shield; fperm hm1
        have hErrSh : ∀ (r0S r1S : List (BitVec 8)) (m' : Mem 64),
            r0S.length = bwenAlign8 P.p → r1S.length = bwenAlign8 P.p →
            (cell64 (stPtr + 32#64) 8#64 ⋆ cell64 (stPtr + 264#64) (st0.curPos + 2#64) ⋆
              array (t := i8) c0Ptr r0S ⋆ array (t := i8) c1Ptr r1S ⋆
              sos1LoopSh stPtr st0 sb0 RsaRest Rbufs ⋆ R) m' →
            Q (false, ()) m' := fun r0S r1S m' h1 h2 hm' =>
          hErrAdj (st0.curPos + 2#64) r0S r1S sb0.stackMmWs m' h1 h2 hMmL (by
            unfold sos1LoopSh Shield at hm'; rw [hc0Eq', hc1Eq]; fperm hm')
        clear hm1
        refine wp_loop_inv (ts := [i64])
          (fun (rBV, ()) m2 =>
            ∃ r0S r1S : List (BitVec 8),
              (cell64 (stPtr + 32#64) st0.cert.err_code ⋆
                cell64 (stPtr + 264#64) (st0.curPos + 2#64) ⋆
                array (t := i8) c0Ptr r0S ⋆ array (t := i8) c1Ptr r1S ⋆
                sos1LoopSh stPtr st0 sb0 RsaRest Rbufs ⋆ R) m2 ∧
              r0S.length = bwenAlign8 P.p ∧ r1S.length = bwenAlign8 P.p ∧ rBV.toNat ≤ cntBV.toNat ∧
              (∀ k : Fin P.p, r1S.getD k.val 0#8 = 255#8 → ndTop.raw k = mtag8) ∧
              (∀ k : Fin P.p, r0S.getD k.val 0#8 = if r1S.getD k.val 0#8 =
                255#8 then 1#8 else ndTop.raw k) ∧
              (∀ k : Fin P.p, r1S.getD k.val 0#8 ≠ 255#8 → r1S.getD k.val 0#8 = ndTop.raw k))
          (fun (rBV, ()) _ => cntBV.toNat - rBV.toNat)
          (fun J2 hJ2 => by
            sym => fsteps; tactic =>
              refine ⟨r0Init, r1, hm1Sh, hr0L, hr1L', Nat.zero_le _,
                fun k h => absurd (hCopyAll k ▸ h) (hNo255 k),
                fun k => by rw [hCopyAll k, ite_eq_right (hNo255 k)]; rw [hr0InitDef]; exact
                  i8_row_take_getD (j := k.val) (Nat.lt_of_lt_of_le k.isLt hStrGeP),
                fun k _ => hCopyAll k⟩)
          (fun J2 (rBV, ()) m2 ⟨r0S, r1S, hm2, hr0SL, hr1SL, hrLe, hSInG, hr0Eq, hr1Oth⟩ ih2 => ?_)
        have hRo2 := stepRo_lift (m := m2)
          (P := cell64 (stPtr + 32#64) st0.cert.err_code ⋆
            cell64 (stPtr + 264#64) (st0.curPos + 2#64) ⋆
            array (t := i8) c0Ptr r0S ⋆ array (t := i8) c1Ptr r1S ⋆
            sos1LoopSh stPtr st0 sb0 RsaRest Rbufs)
          (by fperm hm2) hRo
        obtain ⟨_, ⟨Rw2, hRw2⟩⟩ := hRo2
        by_cases hrDone : cntBV.toNat ≤ rBV.toNat
        · -- Exit `r < cnt`: loop `j < p` replacing `mtag → repl` and `255 → mtag`!
          clear hRw2
          let S : Fin P.p → Bool := fun k => decide (r1S.getD k.val 0#8 = 255#8)
          let repl8 : BitVec 8 := if l0c1HasCompDist st0.flags then 1#8 else 0#8
          sym =>
            fsteps_nogrp
            ftactic =>
              refine wp_join_same_eb (ts := [i32]) (fun (repl32, ()) =>
                BitVec.setWidth 8 repl32 = repl8)
                (fun Jr hJr => by
                  sym =>
                    fsteps_nogrp
                    · tactic =>
                        have hT : l0c1HasCompDist st0.flags = true := by rw [← hCompD]; assumption
                        dsimp only [repl8]; rw [ite_eq_left hT]; rfl
                    · tactic =>
                        have hF : l0c1HasCompDist st0.flags = false := by rw [← hCompD]; assumption
                        dsimp only [repl8]; rw [ite_eq_right (by rw [hF]; decide)]; rfl)
                (fun _ (repl32, ()) hReplEq => ?_)
              sym =>
                fsteps_nogrp
                ftactic =>
                  rw [hReplEq]
                  refine wp_loop_inv (ts := [i64])
                    (fun (jBV, ()) m3 =>
                      ∃ r1F : List (BitVec 8),
                        (cell64 (stPtr + 32#64) st0.cert.err_code ⋆
                          cell64 (stPtr + 264#64) (st0.curPos + 2#64) ⋆
                          array (t := i8) c0Ptr r0S ⋆ array (t := i8) c1Ptr r1F ⋆
                          sos1LoopSh stPtr st0 sb0 RsaRest Rbufs ⋆ R) m3 ∧
                        r1F.length = bwenAlign8 P.p ∧ jBV.toNat ≤ P.p ∧
                        ∀ k : Fin P.p, r1F.getD k.val 0#8 =
                          if k.val < jBV.toNat then
                            if S k then mtag8 else if ndTop.raw k =
                              mtag8 then repl8 else ndTop.raw k
                          else r1S.getD k.val 0#8)
                    (fun (jBV, ()) _ => P.p - jBV.toNat)
                    (fun J3 hJ3 => by sym => fsteps; tactic =>
                      exact ⟨r1S, hm2, hr1SL, Nat.zero_le _, fun k => by simp⟩)
                    (fun J3 (jBV, ()) m3 ⟨r1F, hm3, hr1FL, hjLe3, hr1FEq⟩ ih3 => ?_)
                  by_cases hjDone : P.p ≤ jBV.toNat
                  · -- Exit `j < p`: `stack_mm[sp] = mm0`, `sp++`, `cur_pos += cnt`, `return true`!
                    have hm3Full : (cell64 (stPtr + 32#64) st0.cert.err_code ⋆
                        cell64 (stPtr + 96#64) st0.pStackAssign ⋆
                          cell64 (stPtr + 104#64) st0.pStackMm ⋆
                        cell64 (stPtr + 184#64) st0.flags ⋆ cell64 (stPtr + 208#64) st0.maxDepth ⋆
                        cell64 (stPtr + 232#64) st0.stride ⋆ cell64 (stPtr + 248#64) st0.sp ⋆
                        cell64 (stPtr + 264#64) (st0.curPos + 2#64) ⋆ stackStShield stPtr st0 ⋆
                        array (t := i8) c0Ptr r0S ⋆ array (t := i8) c1Ptr r1F ⋆ RsaRest ⋆
                        array64 st0.pStackMm sb0.stackMmWs ⋆ Rbufs ⋆ R) m3 := by
                      unfold sos1LoopSh Shield at hm3; fperm hm3
                    clear hm3
                    let mmFin := sb0.stackMmWs.set st0.sp.toNat ndTop.mm
                    let saFin := sb0.stackAssignBs.take ((st0.sp.toNat - 1) * bwenAlign8 P.p) ++
                      r0S ++ r1F ++ sb0.stackAssignBs.drop (st0.sp.toNat * bwenAlign8 P.p +
                        bwenAlign8 P.p)
                    have hRej := array_i8_adj_rows_rejoin (base := st0.pStackAssign)
                      hSaL hr0SL hr1FL hspPos hspLt hStrEq hProdLt
                    have hcurFin : (st0.curPos + 2#64 + cntBV).toNat = st0.curPos.toNat + 2 +
                      cntBV.toNat := by
                      rw [BitVec.toNat_add, hcur2]
                      exact Nat.mod_eq_of_lt (Nat.lt_trans
                        (Nat.lt_of_le_of_lt (hclenEq ▸ hcntFit) hclen58) (by decide))
                    sym =>
                      fsteps_nogrp
                      tactic =>
                        let stFin : BwenL0C1StateStruct :=
                          { st0 with sp := st0.sp + 1#64, curPos := st0.curPos + 2#64 + cntBV }
                        refine hQ true stFin
                          { sb0 with stackAssignBs := saFin, stackMmWs := mmFin } _
                          hPtSelf rfl rfl rfl rfl (by dsimp only [stFin]; exact hsp1 ▸ hspLt)
                          rfl rfl rfl rfl rfl rfl rfl rfl (hMkWf saFin mmFin hRej.1 (by
                            simp [mmFin, hMmL]))
                          (hPack _ _ _ _ _ _ (by
                            dsimp only [saFin, mmFin, ndTop, decodeL0C1Node]
                            rw [hRsaRest] at *; unfold Shield at *; rw [← hRej.2.2, hc0Eq', hc1Eq]
                            framecalc))
                          fun _ => ⟨by dsimp only [stFin]; rw [hcurFin]
                                       exact Nat.le_trans (Nat.le_add_right _ 2)
                                         (Nat.le_add_right _ _),
                            by dsimp only [stFin]; rw [hcurFin]; exact hcntFit,
                            by dsimp only [stFin]; rw [hcurFin], ?_⟩
                        have hStFin : decodeL0C1Stack P.p stFin.stride.toNat saFin mmFin
                          stFin.sp.toNat =
                            decodeL0C1Node P.p (bwenAlign8 P.p) saFin mmFin st0.sp.toNat ::
                            decodeL0C1Node P.p (bwenAlign8 P.p) saFin mmFin (st0.sp.toNat -
                              1) :: restStack := by
                          dsimp only [stFin]; rw [hStrEq, hsp1]
                          simp only [decodeL0C1Stack]; congr 1
                          rw [n_sub1_add1 hspPos]
                          simp only [decodeL0C1Stack]; congr 1
                          refine decodeL0C1Stack_congr (st0.sp.toNat - 1) (fun r hr j =>
                            ?_) (fun r hr => ?_)
                          · rw [hRej.2.1 r (Nat.lt_trans hr (Nat.lt_trans (n_sub1_lt hspPos) hspLt))
                              j.val (Nat.lt_of_lt_of_le j.isLt hStrGeP)]
                            simp [Nat.ne_of_lt hr,
                              Nat.ne_of_lt (Nat.lt_trans hr (n_sub1_lt hspPos))]
                          · dsimp only [mmFin]; rw [list_set_getD_eq _ _ _ _ _ (hMmL ▸ hspLt)]
                            simp [Nat.ne_of_lt (Nat.lt_trans hr (n_sub1_lt hspPos))]
                        rw [hStFin]
                        refine l0c1_poolInv_sos1_split (g := gF) (S := S) hInv0 hgAct
                          (fun k hk => hSInG k (of_decide_eq_true hk))
                          (by
                            dsimp only [decodeL0C1Node, mmFin]
                            rw [list_set_getD_eq _ _ _ _ _ (hMmL ▸ hspLt)]; simp [n_sub1_ne hspPos])
                          (by
                            dsimp only [decodeL0C1Node, mmFin]
                            rw [list_set_getD_eq _ _ _ _ _ (hMmL ▸ hspLt)]
                            simp only [↓reduceIte]; rfl)
                          (fun k => by
                            dsimp only [decodeL0C1Node, S]
                            rw [hRej.2.1 (st0.sp.toNat - 1) (Nat.lt_trans (n_sub1_lt hspPos) hspLt)
                              k.val (Nat.lt_of_lt_of_le k.isLt hStrGeP)]
                            simp only [↓reduceIte, decide_eq_true_eq]; exact hr0Eq k)
                          (fun k => by
                            dsimp only [decodeL0C1Node]
                            rw [hRej.2.1 st0.sp.toNat hspLt k.val
                              (Nat.lt_of_lt_of_le k.isLt hStrGeP)]
                            simp only [(n_sub1_ne hspPos).symm, ↓reduceIte]
                            rw [hr1FEq k]; simp only [Nat.lt_of_lt_of_le k.isLt hjDone,
                              ↓reduceIte]; rfl)
                  · -- Body of `j < p` loop
                    have hjLt3 : jBV.toNat < P.p := Nat.lt_of_not_ge hjDone
                    have hj1 := bv64_add1_toNat jBV
                      (Nat.lt_of_le_of_lt hjLt3 (Nat.lt_of_le_of_lt hp16k (by decide)))
                    let jF3 : Fin P.p := ⟨jBV.toNat, hjLt3⟩
                    have hjR1F : jBV.toNat < r1F.length :=
                      hr1FL ▸ Nat.lt_of_lt_of_le hjLt3 hStrGeP
                    have hr1FJ : r1F.getD jBV.toNat 0#8 = r1S.getD jBV.toNat 0#8 := by
                      have h := hr1FEq jF3; simp only [jF3, Nat.lt_irrefl, ↓reduceIte] at h; exact h
                    sym =>
                      fsteps
                      all_goals tactic =>
                        first
                        | (rw [hj1]; exact n_sub_lt hjLt3)
                        | (-- `c1[j] == mtag`: store `repl8`!
                           have hEqM : r1S.getD jBV.toNat 0#8 = mtag8 := by
                             have h1 : BitVec.setWidth 32 (r1F[jBV.toNat]'hjR1F) =
                               BitVec.setWidth 32 mtag8 := by assumption
                             have h2 := bv8_eq_of_setWidth32_eq h1
                             rwa [getElem_eq_getD r1F 0#8 hjR1F rfl, hr1FJ] at h2
                           have hNotS : S jF3 = false := by
                             dsimp only [S]; rw [hEqM]; exact decide_eq_false hmtagNe255
                           have hRawM : ndTop.raw jF3 = mtag8 := by
                             rw [← hr1Oth jF3 (by rw [hEqM]; exact hmtagNe255)]; exact hEqM
                           refine ⟨r1F.set jBV.toNat repl8, by framecalc,
                             by simp [hr1FL], hj1 ▸ hjLt3, fun k => by
                               rw [hj1, list_set_getD_eq _ _ _ _ _ hjR1F]
                               by_cases hkj : k.val = jBV.toNat
                               · have hkf : k = jF3 := Fin.ext hkj; subst hkf
                                 rw [hkj]; simp [hNotS, hRawM]
                               · simp only [hkj, ↓reduceIte, hr1FEq k, n_lt_succ_iff_ne hkj]⟩)
                        | (-- `c1[j] == 255`: store `mtag8`!
                           have hEq255 : r1S.getD jBV.toNat 0#8 = 255#8 := by
                             have h1 : BitVec.setWidth 32 (r1F[jBV.toNat]'hjR1F) = 255#32 := by
                               assumption
                             have h2 := bv8_eq_of_setWidth32_eq (b := 255#8) h1
                             rwa [getElem_eq_getD r1F 0#8 hjR1F rfl, hr1FJ] at h2
                           have hIsS : S jF3 = true := by
                             dsimp only [S]; exact decide_eq_true hEq255
                           refine ⟨r1F.set jBV.toNat mtag8, by dsimp only [mtag8, gF]; framecalc,
                             by simp [hr1FL], hj1 ▸ hjLt3, fun k => by
                               rw [hj1, list_set_getD_eq _ _ _ _ _ hjR1F]
                               by_cases hkj : k.val = jBV.toNat
                               · have hkf : k = jF3 := Fin.ext hkj; subst hkf
                                 rw [hkj]; simp [hIsS]
                               · simp only [hkj, ↓reduceIte, hr1FEq k, n_lt_succ_iff_ne hkj]⟩)
                        | (-- Neither: keep `r1F`!
                           have hNeM : r1S.getD jBV.toNat 0#8 ≠ mtag8 := by
                             have h1 : BitVec.setWidth 32 (r1F[jBV.toNat]'hjR1F) ≠
                               BitVec.setWidth 32 mtag8 := by assumption
                             have h2 := bv8_ne_of_setWidth32_ne h1
                             rwa [getElem_eq_getD r1F 0#8 hjR1F rfl, hr1FJ] at h2
                           have hNe255 : r1S.getD jBV.toNat 0#8 ≠ 255#8 := by
                             have h1 : BitVec.setWidth 32 (r1F[jBV.toNat]'hjR1F) ≠ 255#32 := by
                               assumption
                             have h2 := bv8_ne_of_setWidth32_ne (b := 255#8) h1
                             rwa [getElem_eq_getD r1F 0#8 hjR1F rfl, hr1FJ] at h2
                           have hNotS : S jF3 = false := by
                             dsimp only [S]; exact decide_eq_false hNe255
                           have hRawEq : ndTop.raw jF3 = r1S.getD jBV.toNat 0#8 :=
                             (hr1Oth jF3 hNe255).symm
                           refine ⟨r1F, hm3, hr1FL, hj1 ▸ hjLt3, fun k => by
                             rw [hj1, hr1FEq k]
                             by_cases hkj : k.val = jBV.toNat
                             · have hkf : k = jF3 := Fin.ext hkj; subst hkf
                               rw [hkj]; simp only [Nat.lt_irrefl, Nat.lt_succ_self, hNotS, hRawEq,
                                 hNeM, Bool.false_eq_true, ↓reduceIte]
                             · simp [n_lt_succ_iff_ne hkj]⟩)
        · -- Body of `r < cnt` loop for `SOS1_SPLIT`
          have hrLt : rBV.toNat < cntBV.toNat := Nat.lt_of_not_ge hrDone
          have hr1 := bv64_add1_toNat rBV
            (Nat.lt_of_le_of_lt hrLt (Nat.lt_of_le_of_lt (Nat.le_trans _hcntLeP hp16k) (by decide)))
          have hrFitCw : rBV.toNat + st0.curPos.toNat + 2 < certWs.length :=
            n_cur2_lt hrLt (hclenEq ▸ hcntFit)
          sym =>
            fsteps
            · tactic => exact hErrSh r0S r1S _ hr0SL hr1SL (by framecalc)
            · tactic => exact hErrSh r0S r1S _ hr0SL hr1SL (by framecalc)
            · tactic => rw [hr1]; exact n_sub_lt hrLt
            · tactic =>
                let idxBV := certWs.getD (st0.curPos.toNat + 2 + rBV.toNat) 0#64
                have hcwR : certWs[rBV.toNat + st0.curPos.toNat + 2]'hrFitCw = idxBV :=
                  getElem_eq_getD certWs 0#64 hrFitCw (n_cur2_eq _ _)
                have hidxLt : idxBV.toNat < P.p := by
                  have h : (certWs[rBV.toNat + st0.curPos.toNat + 2]'hrFitCw).toNat <
                    pBV.toNat := by first | assumption | exact Nat.lt_of_not_ge (by assumption)
                  rwa [hcwR, hpEq] at h
                let idxF : Fin P.p := ⟨idxBV.toNat, hidxLt⟩
                have hidxR0 : idxBV.toNat < r0S.length := hr0SL ▸ Nat.lt_of_lt_of_le hidxLt hStrGeP
                have hidxR1 : idxBV.toNat < r1S.length := hr1SL ▸ Nat.lt_of_lt_of_le hidxLt hStrGeP
                have hr0IdxM : r0S.getD idxBV.toNat 0#8 = mtag8 := by
                  have h1 : BitVec.setWidth 32 (r0S[(certWs[rBV.toNat + st0.curPos.toNat +
                    2]'hrFitCw).toNat]'(by rw [hcwR]; exact hidxR0)) =
                    BitVec.setWidth 32 mtag8 := by assumption
                  have h2 := bv8_eq_of_setWidth32_eq h1
                  have h3 : r0S[(certWs[rBV.toNat + st0.curPos.toNat + 2]'hrFitCw).toNat]'(by
                      rw [hcwR]; exact hidxR0) = r0S.getD idxBV.toNat 0#8 :=
                    getElem_eq_getD r0S 0#8 (by rw [hcwR]; exact hidxR0)
                      (congrArg BitVec.toNat hcwR)
                  rwa [h3] at h2
                have hndIdxM : ndTop.raw idxF = mtag8 := by
                  have h0 := hr0Eq idxF; rw [hr0IdxM] at h0
                  by_cases h255 : r1S.getD idxBV.toNat 0#8 = 255#8
                  · exact hSInG idxF h255
                  · rw [ite_eq_right h255] at h0; exact h0.symm
                let r0N := r0S.set idxBV.toNat 1#8
                let r1N := r1S.set idxBV.toNat 255#8
                refine ⟨r0N, r1N, by dsimp only [r0N, r1N]; rw [← hcwR]; framecalc,
                  by simp [r0N, hr0SL], by simp [r1N, hr1SL], hr1 ▸ hrLt,
                  fun k hk => by
                    dsimp only [r1N] at hk; rw [list_set_getD_eq _ _ _ _ _ hidxR1] at hk
                    by_cases hki : k.val = idxBV.toNat
                    · have hkf : k = idxF := Fin.ext hki; subst hkf; exact hndIdxM
                    · simp only [hki, ↓reduceIte] at hk; exact hSInG k hk,
                  fun k => by
                    dsimp only [r0N, r1N]
                    rw [list_set_getD_eq _ _ _ _ _ hidxR0, list_set_getD_eq _ _ _ _ _ hidxR1]
                    by_cases hki : k.val = idxBV.toNat
                    · simp [hki]
                    · simp only [hki, ↓reduceIte]; exact hr0Eq k,
                  fun k hne => by
                    dsimp only [r1N] at hne ⊢; rw [list_set_getD_eq _ _ _ _ _ hidxR1] at hne ⊢
                    by_cases hki : k.val = idxBV.toNat
                    · simp [hki] at hne
                    · simp only [hki, ↓reduceIte] at hne ⊢; exact hr1Oth k hne⟩

private theorem opBodyWords_tag3 (n p : Nat) (cws : List (BitVec 64)) (pos : Nat) :
    l0c1OpBodyWords n p cws 3#64 pos = 2 + (cws.getD (pos + 1) 0#64).toNat := by
  simp [l0c1OpBodyWords]

private theorem opBodyWords_tag4 (n p : Nat) (cws : List (BitVec 64)) (pos : Nat) :
    l0c1OpBodyWords n p cws 4#64 pos = 2 + (cws.getD (pos + 1) 0#64).toNat := by
  simp [l0c1OpBodyWords]

private theorem l0c1_step_sos1_tag3_wp (Γ : Env)
    (pBV compPtr certWPtr clenW stPtr : BitVec 64) (mem : Mem 64) (Q : Bool × PUnit → Mem 64 →
      Prop) (X : _)
    (hpre : l0c1StepSos1Spec (pBV, compPtr, certWPtr, clenW, 3#64, stPtr, ()) mem Q X) :
    Func.wp Γ l0c1_step_sos1_body (pBV, compPtr, certWPtr, clenW, 3#64, stPtr, ()) mem Q X := by
  rcases hpre with
    ⟨P, lam0, compWs, certWs, st0, sb0, tileLeaves, tol, extra, R, hm, hRo, _hTag, hpEq, hp1, hpM,
     hcompL, hclenEq, hclen58, hcurLe, hsbWf, hStrEq, hspLe, hmdLe, hTileM, hInv0, hQ⟩
  have hp16k : P.p ≤ 16384 := by unfold l0c1MaxP at hpM; exact hpM
  let compId : Fin P.p → Nat := fun k =>
    if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0
  let pool := decodePool P.p sb0.poolPHiWs sb0.poolBetaWs st0.poolLen.toNat
  have hPtSelf := l0c1PtEq_refl st0
  have hStrGe : P.p ≤ bwenAlign8 P.p := n_align8_ge P.p
  have hProdLt : st0.maxDepth.toNat * bwenAlign8 P.p < 2 ^ 40 := sos1_prod_lt hp16k hmdLe
  have hSaL : sb0.stackAssignBs.length = st0.maxDepth.toNat * bwenAlign8 P.p := hsbWf.2.2.2.2.2.1
  have hMmL : sb0.stackMmWs.length = st0.maxDepth.toNat := hsbWf.2.2.2.2.2.2.1
  let Rbufs := sos1BufsSh st0 sb0
  have hmU : (stackStCells stPtr st0 ⋆ array (t := i8) st0.pStackAssign sb0.stackAssignBs ⋆
      array64 st0.pStackMm sb0.stackMmWs ⋆ Rbufs ⋆ R) mem := sos1_unpack_st hm
  have hRoM := stepRo_lift (P := L0C1StateMem stPtr st0 sb0) hm hRo
  obtain ⟨hCompM, ⟨Rw, hRw⟩⟩ := hRoM
  have hPack := fun errC sp' curPos' sa' mm' m' hm' =>
    sos1_pack_st (stPtr := stPtr) (errC := errC) (sp' := sp') (curPos' := curPos')
      (st0 := st0) (sb0 := sb0) (sa' := sa') (mm' := mm') (R := R) (m' := m') hm'
  have hMkWf := sos1_mk_wf hsbWf
  have hErrRet : ∀ (curPos' : BitVec 64) (sa' : List (BitVec 8)) (mm' : List (BitVec 64)) (m' :
    Mem 64),
      sa'.length = st0.maxDepth.toNat * bwenAlign8 P.p → mm'.length = st0.maxDepth.toNat →
      (cell64 (stPtr + 32#64) 8#64 ⋆
        cell64 (stPtr + 96#64) st0.pStackAssign ⋆ cell64 (stPtr + 104#64) st0.pStackMm ⋆
        cell64 (stPtr + 184#64) st0.flags ⋆ cell64 (stPtr + 208#64) st0.maxDepth ⋆
        cell64 (stPtr + 232#64) st0.stride ⋆ cell64 (stPtr + 248#64) st0.sp ⋆
        cell64 (stPtr + 264#64) curPos' ⋆ stackStShield stPtr st0 ⋆
        array (t := i8) st0.pStackAssign sa' ⋆ array64 st0.pStackMm mm' ⋆ Rbufs ⋆ R) m' →
      Q (false, ()) m' := by
    intro curPos' sa' mm' m' hsaL hmmL hm'
    exact hQ false { st0 with cert := { st0.cert with err_code := 8#64 }, curPos := curPos' }
      { sb0 with stackAssignBs := sa', stackMmWs := mm' } m'
      hPtSelf rfl rfl rfl rfl hspLe rfl rfl rfl rfl rfl rfl rfl rfl (hMkWf sa' mm' hsaL hmmL)
      (hPack _ _ _ _ _ _ hm') (fun h => nomatch h)
  clear hm
  unfold stackStCells at hmU
  have h0BV : ((0 : BitVec 64)).toNat = 0 := rfl
  -- Split by `tag == 5` (`SOS1_SINGLETON`) vs `tag == 3` (`SOS1_BRANCH`) / `tag == 4`
  -- (`SOS1_SPLIT`)!
  by_cases hG : st0.sp.toNat = 0 ∨ st0.maxDepth.toNat ≤ st0.sp.toNat ∨
    clenW.toNat < st0.curPos.toNat + 2
  · sym =>
      fsteps_nogrp; fstep
      ftactic =>
        have hJe : J () mem := by
          apply hJ () mem; sym => fsteps_nogrp; tactic =>
            exact hErrRet st0.curPos sb0.stackAssignBs sb0.stackMmWs _ hSaL hMmL (by framecalc)
        clear hJ; sym => fsteps_nogrp
  have hspPos : 0 < st0.sp.toNat := Nat.pos_of_ne_zero fun h => hG (Or.inl h)
  have hspLt : st0.sp.toNat < st0.maxDepth.toNat := Nat.lt_of_not_ge fun h => hG (Or.inr (Or.inl h))
  have hcur2Le : st0.curPos.toNat + 2 ≤ certWs.length :=
    hclenEq ▸ Nat.le_of_not_lt fun h => hG (Or.inr (Or.inr h))
  have hsp1 : (st0.sp + 1#64).toNat = st0.sp.toNat + 1 :=
    bv64_add1_toNat st0.sp (Nat.lt_of_le_of_lt (Nat.le_trans hspLt hmdLe)
      (Nat.lt_of_le_of_lt (Nat.add_le_add_right hp16k 2) (by decide)))
  have hcur2 : (st0.curPos + 2#64).toNat = st0.curPos.toNat + 2 := by
    rw [BitVec.toNat_add]
    exact Nat.mod_eq_of_lt (Nat.lt_trans (Nat.lt_of_le_of_lt hcur2Le hclen58) (by decide))
  have hAdjSplit := array_i8_adj_rows_split (base :=
    st0.pStackAssign) hSaL hspPos hspLt hStrEq hProdLt
  let r0Init := (sb0.stackAssignBs.drop ((st0.sp.toNat - 1) * bwenAlign8 P.p)).take (bwenAlign8 P.p)
  let r1Init := (sb0.stackAssignBs.drop (st0.sp.toNat * bwenAlign8 P.p)).take (bwenAlign8 P.p)
  have hr0L : r0Init.length = bwenAlign8 P.p :=
    i8_row_take_len hSaL (Nat.lt_trans (n_sub1_lt hspPos) hspLt)
  have hr1L : r1Init.length = bwenAlign8 P.p := i8_row_take_len hSaL hspLt
  let RsaRest : Mem 64 → Prop :=
    Shield (array (t := i8) st0.pStackAssign (sb0.stackAssignBs.take ((st0.sp.toNat - 1) *
      bwenAlign8 P.p)) ⋆
      array (t := i8) (st0.pStackAssign + BitVec.ofNat 64 (st0.sp.toNat * bwenAlign8 P.p +
        bwenAlign8 P.p))
        (sb0.stackAssignBs.drop (st0.sp.toNat * bwenAlign8 P.p + bwenAlign8 P.p)))
  have hmAdj : (cell64 (stPtr + 32#64) st0.cert.err_code ⋆
      cell64 (stPtr + 96#64) st0.pStackAssign ⋆ cell64 (stPtr + 104#64) st0.pStackMm ⋆
      cell64 (stPtr + 184#64) st0.flags ⋆ cell64 (stPtr + 208#64) st0.maxDepth ⋆
      cell64 (stPtr + 232#64) st0.stride ⋆ cell64 (stPtr + 248#64) st0.sp ⋆
      cell64 (stPtr + 264#64) st0.curPos ⋆ stackStShield stPtr st0 ⋆
      array (t := i8) (st0.pStackAssign + (st0.sp - 1#64) * st0.stride) r0Init ⋆
      array (t := i8) (st0.pStackAssign + st0.sp * st0.stride) r1Init ⋆ RsaRest ⋆
      array64 st0.pStackMm sb0.stackMmWs ⋆ Rbufs ⋆ R) mem := by
    rw [hAdjSplit] at hmU; dsimp only [r0Init, r1Init, RsaRest]; unfold Shield; fperm hmU
  clear hmU
  have hErrAdj : ∀ (curP' : BitVec 64) (r0 r1 : List (BitVec 8)) (mm' : List (BitVec 64)) (m' :
    Mem 64),
      r0.length = bwenAlign8 P.p → r1.length = bwenAlign8 P.p → mm'.length = st0.maxDepth.toNat →
      (cell64 (stPtr + 32#64) 8#64 ⋆
        cell64 (stPtr + 96#64) st0.pStackAssign ⋆ cell64 (stPtr + 104#64) st0.pStackMm ⋆
        cell64 (stPtr + 184#64) st0.flags ⋆ cell64 (stPtr + 208#64) st0.maxDepth ⋆
        cell64 (stPtr + 232#64) st0.stride ⋆ cell64 (stPtr + 248#64) st0.sp ⋆
        cell64 (stPtr + 264#64) curP' ⋆ stackStShield stPtr st0 ⋆
        array (t := i8) (st0.pStackAssign + (st0.sp - 1#64) * st0.stride) r0 ⋆
        array (t := i8) (st0.pStackAssign + st0.sp * st0.stride) r1 ⋆ RsaRest ⋆
        array64 st0.pStackMm mm' ⋆ Rbufs ⋆ R) m' →
      Q (false, ()) m' := by
    intro curP' r0 r1 mm' m' h0L h1L hmmL hm'
    have hRej := array_i8_adj_rows_rejoin (base :=
      st0.pStackAssign) hSaL h0L h1L hspPos hspLt hStrEq hProdLt
    refine hErrRet curP' _ mm' m' hRej.1 hmmL ?_
    dsimp only [RsaRest] at hm'; unfold Shield at hm'; rw [← hRej.2.2]; fperm hm'
  let ndTop : L0C1Node P.p := decodeL0C1Node P.p (bwenAlign8 P.p) sb0.stackAssignBs sb0.stackMmWs
    (st0.sp.toNat - 1)
  let restStack : List (L0C1Node P.p) := decodeL0C1Stack P.p (bwenAlign8 P.p) sb0.stackAssignBs
    sb0.stackMmWs (st0.sp.toNat - 1)
  have hStackDecomp : decodeL0C1Stack P.p st0.stride.toNat sb0.stackAssignBs sb0.stackMmWs
    st0.sp.toNat =
      ndTop :: restStack := by
    rw [hStrEq, n_sub1_add1 hspPos]; rfl
  rw [hStackDecomp] at hInv0
  sym => fsteps_nogrp; fstep; ftactic =>
    have hJe1 : J () mem := by
      apply hJ () mem; sym => fsteps_nogrp; tactic =>
        exact hErrAdj st0.curPos r0Init r1Init sb0.stackMmWs _ hr0L hr1L hMmL (by framecalc)
    clear hJ
    sym => fsteps_nogrp; fstep; ftactic =>
      have hJe2 : ∀ m', (cell64 (stPtr + 32#64) st0.cert.err_code ⋆
          cell64 (stPtr + 96#64) st0.pStackAssign ⋆ cell64 (stPtr + 104#64) st0.pStackMm ⋆
          cell64 (stPtr + 184#64) st0.flags ⋆ cell64 (stPtr + 208#64) st0.maxDepth ⋆
          cell64 (stPtr + 232#64) st0.stride ⋆ cell64 (stPtr + 248#64) st0.sp ⋆
          cell64 (stPtr + 264#64) (st0.curPos + 2#64) ⋆ stackStShield stPtr st0 ⋆
          array (t := i8) (st0.pStackAssign + (st0.sp - 1#64) * st0.stride) r0Init ⋆
          array (t := i8) (st0.pStackAssign + st0.sp * st0.stride) r1Init ⋆ RsaRest ⋆
          array64 st0.pStackMm sb0.stackMmWs ⋆ Rbufs ⋆ R) m' → J () m' := by
        intro m' hm'
        apply hJ () m'; sym => fsteps_nogrp; tactic =>
          exact hErrAdj (st0.curPos + 2#64) r0Init r1Init sb0.stackMmWs _ hr0L hr1L hMmL
            (by framecalc)
      clear hJ
      sym =>
       fsteps_nogrp
       all_goals ftactic => try framecalc
       ftactic =>
        have hcurLt0 : st0.curPos.toNat < certWs.length :=
          Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide)) hcur2Le
        have hcurLt1 : st0.curPos.toNat + 1 < certWs.length :=
          Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hcur2Le
        let gBV := certWs.getD st0.curPos.toNat 0#64
        let cntBV := certWs.getD (st0.curPos.toNat + 1) 0#64
        have hcw0 : certWs[st0.curPos.toNat]'hcurLt0 = gBV :=
          getElem_eq_getD certWs 0#64 hcurLt0 rfl
        have hcw1 : certWs[st0.curPos.toNat + 1]'hcurLt1 = cntBV :=
          getElem_eq_getD certWs 0#64 hcurLt1 rfl
        have hgLt : gBV.toNat < 64 := by
          have h : (certWs[st0.curPos.toNat]'hcurLt0).toNat < 64 := by
            first | assumption | exact Nat.lt_of_not_ge (by assumption)
          rwa [hcw0] at h
        let gF : Fin 64 := ⟨gBV.toNat, hgLt⟩
        have hcntPos : 0 < cntBV.toNat := by
          have hne : certWs[st0.curPos.toNat + 1]'hcurLt1 ≠ 0#64 := by assumption
          rw [hcw1] at hne; exact bv_pos_of_ne0 hne
        have hcntLeP : cntBV.toNat ≤ P.p := by
          have h : (certWs[st0.curPos.toNat + 1]'hcurLt1).toNat ≤ pBV.toNat := by
            first | assumption | exact Nat.le_of_not_lt (by assumption)
          rwa [hcw1, hpEq] at h
        have hcntFit' : st0.curPos.toNat + 2 + cntBV.toNat ≤ clenW.toNat := by
          rw [← hcw1]; assumption
        -- Copy loop `j < p`: `c1[j] = c0[j]`!
        have h1eq_c : (1#64 : BitVec 64) = 1 := rfl
        try rw [h1eq_c]
        generalize hc0Eq : st0.pStackAssign + (st0.sp - 1) * st0.stride = c0Ptr
        generalize hc1Eq : st0.pStackAssign + st0.sp * st0.stride = c1Ptr
        have hc0Eq' : st0.pStackAssign + (st0.sp - 1#64) * st0.stride = c0Ptr := hc0Eq
        refine wp_loop_inv (ts := [i64])
          (fun (jBV, ()) m1 =>
            ∃ r1 : List (BitVec 8),
              (cell64 (stPtr + 32#64) st0.cert.err_code ⋆
                cell64 (stPtr + 96#64) st0.pStackAssign ⋆ cell64 (stPtr + 104#64) st0.pStackMm ⋆
                cell64 (stPtr + 184#64) st0.flags ⋆ cell64 (stPtr + 208#64) st0.maxDepth ⋆
                cell64 (stPtr + 232#64) st0.stride ⋆ cell64 (stPtr + 248#64) st0.sp ⋆
                cell64 (stPtr + 264#64) (st0.curPos + 2#64) ⋆ stackStShield stPtr st0 ⋆
                array (t := i8) c0Ptr r0Init ⋆
                array (t := i8) c1Ptr r1 ⋆ RsaRest ⋆
                array64 st0.pStackMm sb0.stackMmWs ⋆ Rbufs ⋆ R) m1 ∧
              r1.length = bwenAlign8 P.p ∧ jBV.toNat ≤ P.p ∧
              ∀ k : Fin P.p, k.val < jBV.toNat → r1.getD k.val 0#8 = ndTop.raw k)
          (fun (jBV, ()) _ => P.p - jBV.toNat)
          (fun J1 hJ1 => by
            sym => fsteps; tactic =>
              exact ⟨r1Init, (by rw [← hc0Eq', ← hc1Eq]; framecalc),
                hr1L, Nat.zero_le _, fun _ hk => absurd hk (Nat.not_lt_zero _)⟩)
          (fun J1 (jBV, ()) m1 ⟨r1, hm1, hr1L', hjLe, hCopy⟩ ih1 => ?_)
        sym =>
          fsteps_nogrp
          · tactic =>
              have hjLt : jBV.toNat < P.p := hpEq ▸ (by assumption)
              have hj1 := bv64_add1_toNat jBV
                (Nat.lt_of_le_of_lt hjLt (Nat.lt_of_le_of_lt hp16k (by decide)))
              rw [hj1]; exact n_sub_lt hjLt
          · tactic =>
              have hjLt : jBV.toNat < P.p := hpEq ▸ (by assumption)
              have hj1 := bv64_add1_toNat jBV
                (Nat.lt_of_le_of_lt hjLt (Nat.lt_of_le_of_lt hp16k (by decide)))
              have hjR0 : jBV.toNat < r0Init.length := hr0L ▸ Nat.lt_of_lt_of_le hjLt hStrGe
              let v := r0Init[jBV.toNat]'hjR0
              refine ⟨r1.set jBV.toNat v, by framecalc, by simp [hr1L'], hj1 ▸ hjLt,
                fun k hk => ?_⟩
              rw [hj1] at hk
              rw [list_set_getD_eq _ _ _ _ _ (hr1L' ▸ Nat.lt_of_lt_of_le hjLt hStrGe)]
              by_cases hkj : k.val = jBV.toNat
              · simp only [hkj, ↓reduceIte]; dsimp only [v]
                rw [getElem_eq_getD r0Init 0#8 hjR0 hkj.symm]
                dsimp only [r0Init]; exact i8_row_take_getD (Nat.lt_of_lt_of_le k.isLt hStrGe)
              · simp only [hkj, ↓reduceIte]; exact hCopy k (n_lt_ne hk hkj)
          · -- Exit copy loop: check `((mm0 >> g) & 1) == 0`, then loop `r < cnt`!
            ftactic =>
              have hjDone : P.p ≤ jBV.toNat := hpEq ▸ Nat.le_of_not_lt (by assumption)
              have hCopyAll : ∀ k : Fin P.p, r1.getD k.val 0#8 = ndTop.raw k := fun k =>
                hCopy k (Nat.lt_of_lt_of_le k.isLt hjDone)
              have hspM1Mm : st0.sp.toNat - 1 < sb0.stackMmWs.length :=
                hMmL ▸ Nat.lt_trans (n_sub1_lt hspPos) hspLt
              have hmm0Get : sb0.stackMmWs[st0.sp.toNat - 1]'hspM1Mm =
                sb0.stackMmWs.getD (st0.sp.toNat - 1) 0#64 :=
                getElem_eq_getD sb0.stackMmWs 0#64 hspM1Mm rfl
              have hStrGeP : P.p ≤ bwenAlign8 P.p := hStrGe
              have hCompDEq : (st0.flags &&& 2#64 != 0#64) = l0c1HasCompDist st0.flags := rfl
              have hmtagEq : BitVec.setWidth 8 (3#64 + gBV) = BitVec.ofNat 8 (3 + gBV.toNat) :=
                bv8_setWidth8_3_add gBV hgLt
              rw [hcw0, hcw1, hmm0Get, hmtagEq]
              have hQ3 : ∀ (ok : Bool) (st' : BwenL0C1StateStruct) (sb' : L0C1Bufs) (m' : Mem 64),
                  L0C1PtEq st' st0 →
                  st'.poolLen = st0.poolLen → st'.tileCnt = st0.tileCnt →
                  st'.leavesChecked = st0.leavesChecked → st'.minDLo = st0.minDLo →
                  st'.sp.toNat ≤ st0.maxDepth.toNat →
                  sb'.poolPHiWs = sb0.poolPHiWs → sb'.poolBetaWs = sb0.poolBetaWs →
                  sb'.colNormHiWs = sb0.colNormHiWs → sb'.colNormOkBs = sb0.colNormOkBs →
                  sb'.tileAssignBs = sb0.tileAssignBs → sb'.tileThetaWs = sb0.tileThetaWs →
                  sb'.tileF64Ws = sb0.tileF64Ws → sb'.tileU64Ws = sb0.tileU64Ws →
                  L0C1BufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sb' →
                  (L0C1StateMem stPtr st' sb' ⋆ R) m' →
                  (ok = true →
                    st0.curPos.toNat ≤ st'.curPos.toNat ∧ st'.curPos.toNat ≤ clenW.toNat ∧
                    st'.curPos.toNat = st0.curPos.toNat + 2 + cntBV.toNat ∧
                    let compId : Fin P.p → Nat := fun j =>
                      if l0c1HasCompDist st0.flags then (compWs.getD j.val 0#64).toNat else 0
                    L0C1PoolInv P lam0 st0.flags st0.cardK.toNat (f64ValRat st0.deltaMin) compId
                      st0.poolM.toNat
                      (decodePool P.p sb'.poolPHiWs sb'.poolBetaWs st'.poolLen.toNat) tol
                      (decodeL0C1Stack P.p st'.stride.toNat sb'.stackAssignBs sb'.stackMmWs
                        st'.sp.toNat) tileLeaves extra) →
                  Q (ok, ()) m' := by
                intro ok st' sb' m' h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 hwf hm' hok
                refine hQ ok st' sb' m' h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 hwf hm'
                  fun ht => ?_
                obtain ⟨c1, c2, cEq, c3⟩ := hok ht
                refine ⟨c1, c2, ?_, c3⟩
                rw [opBodyWords_tag3]; dsimp only [cntBV] at cEq; rwa [Nat.add_assoc] at cEq
              fsplit_wp (sos1_tag3_post_copy_wp hRo hpEq hpM hp16k hcompL hclenEq hclen58 hcur2
                hStrEq hStrGeP hmdLe
                hSaL hMmL hspPos hspLt hsp1 hProdLt hPtSelf h0BV hCompDEq hgLt hcntPos hcntLeP
                  hcntFit'
                hc0Eq' hc1Eq hr0L hr1L' rfl hCopyAll hInv0 rfl hm1 hPack hMkWf hErrAdj hQ3)

private theorem l0c1_step_sos1_tag4_wp (Γ : Env)
    (pBV compPtr certWPtr clenW stPtr : BitVec 64) (mem : Mem 64) (Q : Bool × PUnit → Mem 64 →
      Prop) (X : _)
    (hpre : l0c1StepSos1Spec (pBV, compPtr, certWPtr, clenW, 4#64, stPtr, ()) mem Q X) :
    Func.wp Γ l0c1_step_sos1_body (pBV, compPtr, certWPtr, clenW, 4#64, stPtr, ()) mem Q X := by
  rcases hpre with
    ⟨P, lam0, compWs, certWs, st0, sb0, tileLeaves, tol, extra, R, hm, hRo, _hTag, hpEq, hp1, hpM,
     hcompL, hclenEq, hclen58, hcurLe, hsbWf, hStrEq, hspLe, hmdLe, hTileM, hInv0, hQ⟩
  have hp16k : P.p ≤ 16384 := by unfold l0c1MaxP at hpM; exact hpM
  let compId : Fin P.p → Nat := fun k =>
    if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0
  let pool := decodePool P.p sb0.poolPHiWs sb0.poolBetaWs st0.poolLen.toNat
  have hPtSelf := l0c1PtEq_refl st0
  have hStrGe : P.p ≤ bwenAlign8 P.p := n_align8_ge P.p
  have hProdLt : st0.maxDepth.toNat * bwenAlign8 P.p < 2 ^ 40 := sos1_prod_lt hp16k hmdLe
  have hSaL : sb0.stackAssignBs.length = st0.maxDepth.toNat * bwenAlign8 P.p := hsbWf.2.2.2.2.2.1
  have hMmL : sb0.stackMmWs.length = st0.maxDepth.toNat := hsbWf.2.2.2.2.2.2.1
  let Rbufs := sos1BufsSh st0 sb0
  have hmU : (stackStCells stPtr st0 ⋆ array (t := i8) st0.pStackAssign sb0.stackAssignBs ⋆
      array64 st0.pStackMm sb0.stackMmWs ⋆ Rbufs ⋆ R) mem := sos1_unpack_st hm
  have hRoM := stepRo_lift (P := L0C1StateMem stPtr st0 sb0) hm hRo
  obtain ⟨hCompM, ⟨Rw, hRw⟩⟩ := hRoM
  have hPack := fun errC sp' curPos' sa' mm' m' hm' =>
    sos1_pack_st (stPtr := stPtr) (errC := errC) (sp' := sp') (curPos' := curPos')
      (st0 := st0) (sb0 := sb0) (sa' := sa') (mm' := mm') (R := R) (m' := m') hm'
  have hMkWf := sos1_mk_wf hsbWf
  have hErrRet : ∀ (curPos' : BitVec 64) (sa' : List (BitVec 8)) (mm' : List (BitVec 64)) (m' :
    Mem 64),
      sa'.length = st0.maxDepth.toNat * bwenAlign8 P.p → mm'.length = st0.maxDepth.toNat →
      (cell64 (stPtr + 32#64) 8#64 ⋆
        cell64 (stPtr + 96#64) st0.pStackAssign ⋆ cell64 (stPtr + 104#64) st0.pStackMm ⋆
        cell64 (stPtr + 184#64) st0.flags ⋆ cell64 (stPtr + 208#64) st0.maxDepth ⋆
        cell64 (stPtr + 232#64) st0.stride ⋆ cell64 (stPtr + 248#64) st0.sp ⋆
        cell64 (stPtr + 264#64) curPos' ⋆ stackStShield stPtr st0 ⋆
        array (t := i8) st0.pStackAssign sa' ⋆ array64 st0.pStackMm mm' ⋆ Rbufs ⋆ R) m' →
      Q (false, ()) m' := by
    intro curPos' sa' mm' m' hsaL hmmL hm'
    exact hQ false { st0 with cert := { st0.cert with err_code := 8#64 }, curPos := curPos' }
      { sb0 with stackAssignBs := sa', stackMmWs := mm' } m'
      hPtSelf rfl rfl rfl rfl hspLe rfl rfl rfl rfl rfl rfl rfl rfl (hMkWf sa' mm' hsaL hmmL)
      (hPack _ _ _ _ _ _ hm') (fun h => nomatch h)
  clear hm
  unfold stackStCells at hmU
  have h0BV : ((0 : BitVec 64)).toNat = 0 := rfl
  -- Split by `tag == 5` (`SOS1_SINGLETON`) vs `tag == 3` (`SOS1_BRANCH`) / `tag == 4`
  -- (`SOS1_SPLIT`)!
  by_cases hG : st0.sp.toNat = 0 ∨ st0.maxDepth.toNat ≤ st0.sp.toNat ∨
    clenW.toNat < st0.curPos.toNat + 2
  · sym =>
      fsteps_nogrp; fstep
      ftactic =>
        have hJe : J () mem := by
          apply hJ () mem; sym => fsteps_nogrp; tactic =>
            exact hErrRet st0.curPos sb0.stackAssignBs sb0.stackMmWs _ hSaL hMmL (by framecalc)
        clear hJ; sym => fsteps_nogrp
  have hspPos : 0 < st0.sp.toNat := Nat.pos_of_ne_zero fun h => hG (Or.inl h)
  have hspLt : st0.sp.toNat < st0.maxDepth.toNat := Nat.lt_of_not_ge fun h => hG (Or.inr (Or.inl h))
  have hcur2Le : st0.curPos.toNat + 2 ≤ certWs.length :=
    hclenEq ▸ Nat.le_of_not_lt fun h => hG (Or.inr (Or.inr h))
  have hsp1 : (st0.sp + 1#64).toNat = st0.sp.toNat + 1 :=
    bv64_add1_toNat st0.sp (Nat.lt_of_le_of_lt (Nat.le_trans hspLt hmdLe)
      (Nat.lt_of_le_of_lt (Nat.add_le_add_right hp16k 2) (by decide)))
  have hcur2 : (st0.curPos + 2#64).toNat = st0.curPos.toNat + 2 := by
    rw [BitVec.toNat_add]
    exact Nat.mod_eq_of_lt (Nat.lt_trans (Nat.lt_of_le_of_lt hcur2Le hclen58) (by decide))
  have hAdjSplit := array_i8_adj_rows_split (base :=
    st0.pStackAssign) hSaL hspPos hspLt hStrEq hProdLt
  let r0Init := (sb0.stackAssignBs.drop ((st0.sp.toNat - 1) * bwenAlign8 P.p)).take (bwenAlign8 P.p)
  let r1Init := (sb0.stackAssignBs.drop (st0.sp.toNat * bwenAlign8 P.p)).take (bwenAlign8 P.p)
  have hr0L : r0Init.length = bwenAlign8 P.p :=
    i8_row_take_len hSaL (Nat.lt_trans (n_sub1_lt hspPos) hspLt)
  have hr1L : r1Init.length = bwenAlign8 P.p := i8_row_take_len hSaL hspLt
  let RsaRest : Mem 64 → Prop :=
    Shield (array (t := i8) st0.pStackAssign (sb0.stackAssignBs.take ((st0.sp.toNat - 1) *
      bwenAlign8 P.p)) ⋆
      array (t := i8) (st0.pStackAssign + BitVec.ofNat 64 (st0.sp.toNat * bwenAlign8 P.p +
        bwenAlign8 P.p))
        (sb0.stackAssignBs.drop (st0.sp.toNat * bwenAlign8 P.p + bwenAlign8 P.p)))
  have hmAdj : (cell64 (stPtr + 32#64) st0.cert.err_code ⋆
      cell64 (stPtr + 96#64) st0.pStackAssign ⋆ cell64 (stPtr + 104#64) st0.pStackMm ⋆
      cell64 (stPtr + 184#64) st0.flags ⋆ cell64 (stPtr + 208#64) st0.maxDepth ⋆
      cell64 (stPtr + 232#64) st0.stride ⋆ cell64 (stPtr + 248#64) st0.sp ⋆
      cell64 (stPtr + 264#64) st0.curPos ⋆ stackStShield stPtr st0 ⋆
      array (t := i8) (st0.pStackAssign + (st0.sp - 1#64) * st0.stride) r0Init ⋆
      array (t := i8) (st0.pStackAssign + st0.sp * st0.stride) r1Init ⋆ RsaRest ⋆
      array64 st0.pStackMm sb0.stackMmWs ⋆ Rbufs ⋆ R) mem := by
    rw [hAdjSplit] at hmU; dsimp only [r0Init, r1Init, RsaRest]; unfold Shield; fperm hmU
  clear hmU
  have hErrAdj : ∀ (curP' : BitVec 64) (r0 r1 : List (BitVec 8)) (mm' : List (BitVec 64)) (m' :
    Mem 64),
      r0.length = bwenAlign8 P.p → r1.length = bwenAlign8 P.p → mm'.length = st0.maxDepth.toNat →
      (cell64 (stPtr + 32#64) 8#64 ⋆
        cell64 (stPtr + 96#64) st0.pStackAssign ⋆ cell64 (stPtr + 104#64) st0.pStackMm ⋆
        cell64 (stPtr + 184#64) st0.flags ⋆ cell64 (stPtr + 208#64) st0.maxDepth ⋆
        cell64 (stPtr + 232#64) st0.stride ⋆ cell64 (stPtr + 248#64) st0.sp ⋆
        cell64 (stPtr + 264#64) curP' ⋆ stackStShield stPtr st0 ⋆
        array (t := i8) (st0.pStackAssign + (st0.sp - 1#64) * st0.stride) r0 ⋆
        array (t := i8) (st0.pStackAssign + st0.sp * st0.stride) r1 ⋆ RsaRest ⋆
        array64 st0.pStackMm mm' ⋆ Rbufs ⋆ R) m' →
      Q (false, ()) m' := by
    intro curP' r0 r1 mm' m' h0L h1L hmmL hm'
    have hRej := array_i8_adj_rows_rejoin (base :=
      st0.pStackAssign) hSaL h0L h1L hspPos hspLt hStrEq hProdLt
    refine hErrRet curP' _ mm' m' hRej.1 hmmL ?_
    dsimp only [RsaRest] at hm'; unfold Shield at hm'; rw [← hRej.2.2]; fperm hm'
  let ndTop : L0C1Node P.p := decodeL0C1Node P.p (bwenAlign8 P.p) sb0.stackAssignBs sb0.stackMmWs
    (st0.sp.toNat - 1)
  let restStack : List (L0C1Node P.p) := decodeL0C1Stack P.p (bwenAlign8 P.p) sb0.stackAssignBs
    sb0.stackMmWs (st0.sp.toNat - 1)
  have hStackDecomp : decodeL0C1Stack P.p st0.stride.toNat sb0.stackAssignBs sb0.stackMmWs
    st0.sp.toNat =
      ndTop :: restStack := by
    rw [hStrEq, n_sub1_add1 hspPos]; rfl
  rw [hStackDecomp] at hInv0
  sym => fsteps_nogrp; fstep; ftactic =>
    have hJe1 : J () mem := by
      apply hJ () mem; sym => fsteps_nogrp; tactic =>
        exact hErrAdj st0.curPos r0Init r1Init sb0.stackMmWs _ hr0L hr1L hMmL (by framecalc)
    clear hJ
    sym => fsteps_nogrp; fstep; ftactic =>
      have hJe2 : ∀ m', (cell64 (stPtr + 32#64) st0.cert.err_code ⋆
          cell64 (stPtr + 96#64) st0.pStackAssign ⋆ cell64 (stPtr + 104#64) st0.pStackMm ⋆
          cell64 (stPtr + 184#64) st0.flags ⋆ cell64 (stPtr + 208#64) st0.maxDepth ⋆
          cell64 (stPtr + 232#64) st0.stride ⋆ cell64 (stPtr + 248#64) st0.sp ⋆
          cell64 (stPtr + 264#64) (st0.curPos + 2#64) ⋆ stackStShield stPtr st0 ⋆
          array (t := i8) (st0.pStackAssign + (st0.sp - 1#64) * st0.stride) r0Init ⋆
          array (t := i8) (st0.pStackAssign + st0.sp * st0.stride) r1Init ⋆ RsaRest ⋆
          array64 st0.pStackMm sb0.stackMmWs ⋆ Rbufs ⋆ R) m' → J () m' := by
        intro m' hm'
        apply hJ () m'; sym => fsteps_nogrp; tactic =>
          exact hErrAdj (st0.curPos + 2#64) r0Init r1Init sb0.stackMmWs _ hr0L hr1L hMmL
            (by framecalc)
      clear hJ
      sym =>
       fsteps_nogrp
       all_goals ftactic => try framecalc
       ftactic =>
        have hcurLt0 : st0.curPos.toNat < certWs.length :=
          Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide)) hcur2Le
        have hcurLt1 : st0.curPos.toNat + 1 < certWs.length :=
          Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hcur2Le
        let gBV := certWs.getD st0.curPos.toNat 0#64
        let cntBV := certWs.getD (st0.curPos.toNat + 1) 0#64
        have hcw0 : certWs[st0.curPos.toNat]'hcurLt0 = gBV :=
          getElem_eq_getD certWs 0#64 hcurLt0 rfl
        have hcw1 : certWs[st0.curPos.toNat + 1]'hcurLt1 = cntBV :=
          getElem_eq_getD certWs 0#64 hcurLt1 rfl
        have hgLt : gBV.toNat < 64 := by
          have h : (certWs[st0.curPos.toNat]'hcurLt0).toNat < 64 := by
            first | assumption | exact Nat.lt_of_not_ge (by assumption)
          rwa [hcw0] at h
        let gF : Fin 64 := ⟨gBV.toNat, hgLt⟩
        have hcntLeP : cntBV.toNat ≤ P.p := by
          have h : (certWs[st0.curPos.toNat + 1]'hcurLt1).toNat ≤ pBV.toNat := by
            first | assumption | exact Nat.le_of_not_lt (by assumption)
          rwa [hcw1, hpEq] at h
        have hcntFit' : st0.curPos.toNat + 2 + cntBV.toNat ≤ clenW.toNat := by
          rw [← hcw1]; assumption
        have h1eq_c : (1#64 : BitVec 64) = 1 := rfl
        try rw [h1eq_c]
        generalize hc0Eq : st0.pStackAssign + (st0.sp - 1) * st0.stride = c0Ptr
        generalize hc1Eq : st0.pStackAssign + st0.sp * st0.stride = c1Ptr
        have hc0Eq' : st0.pStackAssign + (st0.sp - 1#64) * st0.stride = c0Ptr := hc0Eq
        refine wp_loop_inv (ts := [i64])
          (fun (jBV, ()) m1 =>
            ∃ r1 : List (BitVec 8),
              (cell64 (stPtr + 32#64) st0.cert.err_code ⋆
                cell64 (stPtr + 96#64) st0.pStackAssign ⋆ cell64 (stPtr + 104#64) st0.pStackMm ⋆
                cell64 (stPtr + 184#64) st0.flags ⋆ cell64 (stPtr + 208#64) st0.maxDepth ⋆
                cell64 (stPtr + 232#64) st0.stride ⋆ cell64 (stPtr + 248#64) st0.sp ⋆
                cell64 (stPtr + 264#64) (st0.curPos + 2#64) ⋆ stackStShield stPtr st0 ⋆
                array (t := i8) c0Ptr r0Init ⋆
                array (t := i8) c1Ptr r1 ⋆ RsaRest ⋆
                array64 st0.pStackMm sb0.stackMmWs ⋆ Rbufs ⋆ R) m1 ∧
              r1.length = bwenAlign8 P.p ∧ jBV.toNat ≤ P.p ∧
              ∀ k : Fin P.p, k.val < jBV.toNat → r1.getD k.val 0#8 = ndTop.raw k)
          (fun (jBV, ()) _ => P.p - jBV.toNat)
          (fun J1 hJ1 => by
            sym => fsteps; tactic =>
              exact ⟨r1Init, (by rw [← hc0Eq', ← hc1Eq]; framecalc),
                hr1L, Nat.zero_le _, fun _ hk => absurd hk (Nat.not_lt_zero _)⟩)
          (fun J1 (jBV, ()) m1 ⟨r1, hm1, hr1L', hjLe, hCopy⟩ ih1 => ?_)
        sym =>
          fsteps_nogrp
          · tactic =>
              have hjLt : jBV.toNat < P.p := hpEq ▸ (by assumption)
              have hj1 := bv64_add1_toNat jBV
                (Nat.lt_of_le_of_lt hjLt (Nat.lt_of_le_of_lt hp16k (by decide)))
              rw [hj1]; exact n_sub_lt hjLt
          · tactic =>
              have hjLt : jBV.toNat < P.p := hpEq ▸ (by assumption)
              have hj1 := bv64_add1_toNat jBV
                (Nat.lt_of_le_of_lt hjLt (Nat.lt_of_le_of_lt hp16k (by decide)))
              have hjR0 : jBV.toNat < r0Init.length := hr0L ▸ Nat.lt_of_lt_of_le hjLt hStrGe
              let v := r0Init[jBV.toNat]'hjR0
              refine ⟨r1.set jBV.toNat v, by framecalc, by simp [hr1L'], hj1 ▸ hjLt,
                fun k hk => ?_⟩
              rw [hj1] at hk
              rw [list_set_getD_eq _ _ _ _ _ (hr1L' ▸ Nat.lt_of_lt_of_le hjLt hStrGe)]
              by_cases hkj : k.val = jBV.toNat
              · simp only [hkj, ↓reduceIte]; dsimp only [v]
                rw [getElem_eq_getD r0Init 0#8 hjR0 hkj.symm]
                dsimp only [r0Init]; exact i8_row_take_getD (Nat.lt_of_lt_of_le k.isLt hStrGe)
              · simp only [hkj, ↓reduceIte]; exact hCopy k (n_lt_ne hk hkj)
          · ftactic =>
              have hjDone : P.p ≤ jBV.toNat := hpEq ▸ Nat.le_of_not_lt (by assumption)
              have hCopyAll : ∀ k : Fin P.p, r1.getD k.val 0#8 = ndTop.raw k := fun k =>
                hCopy k (Nat.lt_of_lt_of_le k.isLt hjDone)
              have hspM1Mm : st0.sp.toNat - 1 < sb0.stackMmWs.length :=
                hMmL ▸ Nat.lt_trans (n_sub1_lt hspPos) hspLt
              have hmm0Get : sb0.stackMmWs[st0.sp.toNat - 1]'hspM1Mm =
                sb0.stackMmWs.getD (st0.sp.toNat - 1) 0#64 :=
                getElem_eq_getD sb0.stackMmWs 0#64 hspM1Mm rfl
              have hStrGeP : P.p ≤ bwenAlign8 P.p := hStrGe
              have hcntPos : 0 < cntBV.toNat :=
                bv_pos_of_ne0 (by rw [← hcw1]; assumption)
              have hCompDEq : (st0.flags &&& 2#64 != 0#64) = l0c1HasCompDist st0.flags := rfl
              have hmtagEq : BitVec.setWidth 8 (3#64 + gBV) = BitVec.ofNat 8 (3 + gBV.toNat) :=
                bv8_setWidth8_3_add gBV hgLt
              rw [hcw0, hcw1, hmm0Get, hmtagEq]
              have hQ4 : ∀ (ok : Bool) (st' : BwenL0C1StateStruct) (sb' : L0C1Bufs) (m' : Mem 64),
                  L0C1PtEq st' st0 →
                  st'.poolLen = st0.poolLen → st'.tileCnt = st0.tileCnt →
                  st'.leavesChecked = st0.leavesChecked → st'.minDLo = st0.minDLo →
                  st'.sp.toNat ≤ st0.maxDepth.toNat →
                  sb'.poolPHiWs = sb0.poolPHiWs → sb'.poolBetaWs = sb0.poolBetaWs →
                  sb'.colNormHiWs = sb0.colNormHiWs → sb'.colNormOkBs = sb0.colNormOkBs →
                  sb'.tileAssignBs = sb0.tileAssignBs → sb'.tileThetaWs = sb0.tileThetaWs →
                  sb'.tileF64Ws = sb0.tileF64Ws → sb'.tileU64Ws = sb0.tileU64Ws →
                  L0C1BufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sb' →
                  (L0C1StateMem stPtr st' sb' ⋆ R) m' →
                  (ok = true →
                    st0.curPos.toNat ≤ st'.curPos.toNat ∧ st'.curPos.toNat ≤ clenW.toNat ∧
                    st'.curPos.toNat = st0.curPos.toNat + 2 + cntBV.toNat ∧
                    let compId : Fin P.p → Nat := fun j =>
                      if l0c1HasCompDist st0.flags then (compWs.getD j.val 0#64).toNat else 0
                    L0C1PoolInv P lam0 st0.flags st0.cardK.toNat (f64ValRat st0.deltaMin) compId
                      st0.poolM.toNat
                      (decodePool P.p sb'.poolPHiWs sb'.poolBetaWs st'.poolLen.toNat) tol
                      (decodeL0C1Stack P.p st'.stride.toNat sb'.stackAssignBs sb'.stackMmWs
                        st'.sp.toNat) tileLeaves extra) →
                  Q (ok, ()) m' := by
                intro ok st' sb' m' h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 hwf hm' hok
                refine hQ ok st' sb' m' h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 hwf hm'
                  fun ht => ?_
                obtain ⟨c1, c2, cEq, c3⟩ := hok ht
                refine ⟨c1, c2, ?_, c3⟩
                rw [opBodyWords_tag4]; dsimp only [cntBV] at cEq; rwa [Nat.add_assoc] at cEq
              fsplit_wp (sos1_tag4_post_copy_wp hRo hpEq hpM hp16k hclenEq hclen58 hcur2 hStrEq
                hStrGeP hmdLe
                hSaL hMmL hspPos hspLt hsp1 hProdLt hPtSelf h0BV hCompDEq hgLt hcntPos hcntLeP
                  hcntFit'
                hc0Eq' hc1Eq hr0L hr1L' rfl hCopyAll hInv0 rfl hm1 hPack hMkWf hErrAdj hQ4)

private theorem l0c1_step_sos1_tag5_wp (Γ : Env)
    (pBV compPtr certWPtr clenW stPtr : BitVec 64) (mem : Mem 64) (Q : Bool × PUnit → Mem 64 →
      Prop) (X : _)
    (hpre : l0c1StepSos1Spec (pBV, compPtr, certWPtr, clenW, 5#64, stPtr, ()) mem Q X) :
    Func.wp Γ l0c1_step_sos1_body (pBV, compPtr, certWPtr, clenW, 5#64, stPtr, ()) mem Q X := by
  rcases hpre with
    ⟨P, lam0, compWs, certWs, st0, sb0, tileLeaves, tol, extra, R, hm, hRo, _hTag, hpEq, hp1, hpM,
     hcompL, hclenEq, hclen58, hcurLe, hsbWf, hStrEq, hspLe, hmdLe, hTileM, hInv0, hQ⟩
  have hp16k : P.p ≤ 16384 := by unfold l0c1MaxP at hpM; exact hpM
  let compId : Fin P.p → Nat := fun k =>
    if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0
  let pool := decodePool P.p sb0.poolPHiWs sb0.poolBetaWs st0.poolLen.toNat
  have hPtSelf := l0c1PtEq_refl st0
  have hStrGe : P.p ≤ bwenAlign8 P.p := n_align8_ge P.p
  have hProdLt : st0.maxDepth.toNat * bwenAlign8 P.p < 2 ^ 40 := sos1_prod_lt hp16k hmdLe
  have hSaL : sb0.stackAssignBs.length = st0.maxDepth.toNat * bwenAlign8 P.p := hsbWf.2.2.2.2.2.1
  have hMmL : sb0.stackMmWs.length = st0.maxDepth.toNat := hsbWf.2.2.2.2.2.2.1
  let Rbufs := sos1BufsSh st0 sb0
  have hmU : (stackStCells stPtr st0 ⋆ array (t := i8) st0.pStackAssign sb0.stackAssignBs ⋆
      array64 st0.pStackMm sb0.stackMmWs ⋆ Rbufs ⋆ R) mem := sos1_unpack_st hm
  have hRoM := stepRo_lift (P := L0C1StateMem stPtr st0 sb0) hm hRo
  obtain ⟨hCompM, ⟨Rw, hRw⟩⟩ := hRoM
  have hPack := fun errC sp' curPos' sa' mm' m' hm' =>
    sos1_pack_st (stPtr := stPtr) (errC := errC) (sp' := sp') (curPos' := curPos')
      (st0 := st0) (sb0 := sb0) (sa' := sa') (mm' := mm') (R := R) (m' := m') hm'
  have hMkWf := sos1_mk_wf hsbWf
  have hErrRet : ∀ (curPos' : BitVec 64) (sa' : List (BitVec 8)) (mm' : List (BitVec 64)) (m' :
    Mem 64),
      sa'.length = st0.maxDepth.toNat * bwenAlign8 P.p → mm'.length = st0.maxDepth.toNat →
      (cell64 (stPtr + 32#64) 8#64 ⋆
        cell64 (stPtr + 96#64) st0.pStackAssign ⋆ cell64 (stPtr + 104#64) st0.pStackMm ⋆
        cell64 (stPtr + 184#64) st0.flags ⋆ cell64 (stPtr + 208#64) st0.maxDepth ⋆
        cell64 (stPtr + 232#64) st0.stride ⋆ cell64 (stPtr + 248#64) st0.sp ⋆
        cell64 (stPtr + 264#64) curPos' ⋆ stackStShield stPtr st0 ⋆
        array (t := i8) st0.pStackAssign sa' ⋆ array64 st0.pStackMm mm' ⋆ Rbufs ⋆ R) m' →
      Q (false, ()) m' := by
    intro curPos' sa' mm' m' hsaL hmmL hm'
    exact hQ false { st0 with cert := { st0.cert with err_code := 8#64 }, curPos := curPos' }
      { sb0 with stackAssignBs := sa', stackMmWs := mm' } m'
      hPtSelf rfl rfl rfl rfl hspLe rfl rfl rfl rfl rfl rfl rfl rfl (hMkWf sa' mm' hsaL hmmL)
      (hPack _ _ _ _ _ _ hm') (fun h => nomatch h)
  clear hm
  unfold stackStCells at hmU
  have h0BV : ((0 : BitVec 64)).toNat = 0 := rfl
  -- Split by `tag == 5` (`SOS1_SINGLETON`) vs `tag == 3` (`SOS1_BRANCH`) / `tag == 4`
  -- (`SOS1_SPLIT`)!
  by_cases hG : st0.sp.toNat = 0 ∨ clenW.toNat < st0.curPos.toNat + 2
  · sym =>
      fsteps_nogrp; fstep
      ftactic =>
        have hJe : J () mem := by
          apply hJ () mem; sym => fsteps_nogrp; tactic =>
            exact hErrRet st0.curPos sb0.stackAssignBs sb0.stackMmWs _ hSaL hMmL (by framecalc)
        clear hJ; sym => fsteps_nogrp
  have hspPos : 0 < st0.sp.toNat := Nat.pos_of_ne_zero fun h => hG (Or.inl h)
  have hcur2Le : st0.curPos.toNat + 2 ≤ certWs.length :=
    hclenEq ▸ Nat.le_of_not_lt fun h => hG (Or.inr h)
  have hcur2 : (st0.curPos + 2#64).toNat = st0.curPos.toNat + 2 := by
    rw [BitVec.toNat_add]
    exact Nat.mod_eq_of_lt (Nat.lt_trans (Nat.lt_of_le_of_lt hcur2Le hclen58) (by decide))
  have hspm1 : (st0.sp - 1#64).toNat = st0.sp.toNat - 1 := bv_sub1_toNat hspPos
  have hspM1Lt : st0.sp.toNat - 1 < st0.maxDepth.toNat :=
    Nat.lt_of_lt_of_le (n_sub1_lt hspPos) hspLe
  have hRowSplit := array_i8_row_split (base := st0.pStackAssign) (rBV := st0.sp - 1#64) (sBV :=
    st0.stride) hSaL (hspm1.symm ▸ hspM1Lt) hStrEq hProdLt
  let topInit := (sb0.stackAssignBs.drop ((st0.sp.toNat - 1) *
    bwenAlign8 P.p)).take (bwenAlign8 P.p)
  have htopL : topInit.length = bwenAlign8 P.p := i8_row_take_len hSaL hspM1Lt
  let RsaRest : Mem 64 → Prop :=
    Shield (array (t := i8) st0.pStackAssign (sb0.stackAssignBs.take ((st0.sp.toNat - 1) *
      bwenAlign8 P.p)) ⋆
      array (t := i8) (st0.pStackAssign + BitVec.ofNat 64 ((st0.sp.toNat - 1) * bwenAlign8 P.p +
        bwenAlign8 P.p))
        (sb0.stackAssignBs.drop ((st0.sp.toNat - 1) * bwenAlign8 P.p + bwenAlign8 P.p)))
  have hmRow : (cell64 (stPtr + 32#64) st0.cert.err_code ⋆
      cell64 (stPtr + 96#64) st0.pStackAssign ⋆ cell64 (stPtr + 104#64) st0.pStackMm ⋆
      cell64 (stPtr + 184#64) st0.flags ⋆ cell64 (stPtr + 208#64) st0.maxDepth ⋆
      cell64 (stPtr + 232#64) st0.stride ⋆ cell64 (stPtr + 248#64) st0.sp ⋆
      cell64 (stPtr + 264#64) st0.curPos ⋆ stackStShield stPtr st0 ⋆
      array (t := i8) (st0.pStackAssign + (st0.sp - 1#64) * st0.stride) topInit ⋆ RsaRest ⋆
      array64 st0.pStackMm sb0.stackMmWs ⋆ Rbufs ⋆ R) mem := by
    rw [hRowSplit] at hmU; rw [hspm1] at hmU; dsimp only [topInit, RsaRest]; unfold Shield
    fperm hmU
  clear hmU
  have hErrRow : ∀ (curP' : BitVec 64) (top' : List (BitVec 8)) (m' : Mem 64),
      top'.length = bwenAlign8 P.p →
      (cell64 (stPtr + 32#64) 8#64 ⋆
        cell64 (stPtr + 96#64) st0.pStackAssign ⋆ cell64 (stPtr + 104#64) st0.pStackMm ⋆
        cell64 (stPtr + 184#64) st0.flags ⋆ cell64 (stPtr + 208#64) st0.maxDepth ⋆
        cell64 (stPtr + 232#64) st0.stride ⋆ cell64 (stPtr + 248#64) st0.sp ⋆
        cell64 (stPtr + 264#64) curP' ⋆ stackStShield stPtr st0 ⋆
        array (t := i8) (st0.pStackAssign + (st0.sp - 1#64) * st0.stride) top' ⋆ RsaRest ⋆
        array64 st0.pStackMm sb0.stackMmWs ⋆ Rbufs ⋆ R) m' →
      Q (false, ()) m' := by
    intro curP' top' m' hL hm'
    have hRej := array_i8_row_rejoin (base := st0.pStackAssign) (rBV := st0.sp - 1#64) (sBV :=
      st0.stride) hSaL hL (hspm1.symm ▸ hspM1Lt) hStrEq hProdLt
    refine hErrRet curP' _ sb0.stackMmWs m' hRej.1 hMmL ?_
    dsimp only [RsaRest] at hm'; unfold Shield at hm'; rw [← hspm1] at hm'
    rw [← hRej.2.2]; fperm hm'
  let ndTop : L0C1Node P.p := decodeL0C1Node P.p (bwenAlign8 P.p) sb0.stackAssignBs sb0.stackMmWs
    (st0.sp.toNat - 1)
  let restStack : List (L0C1Node P.p) := decodeL0C1Stack P.p (bwenAlign8 P.p) sb0.stackAssignBs
    sb0.stackMmWs (st0.sp.toNat - 1)
  have hStackDecomp : decodeL0C1Stack P.p st0.stride.toNat sb0.stackAssignBs sb0.stackMmWs
    st0.sp.toNat =
      ndTop :: restStack := by
    rw [hStrEq, n_sub1_add1 hspPos]; rfl
  rw [hStackDecomp] at hInv0
  sym => fsteps_nogrp; fstep; ftactic =>
    have hJe1 : J () mem := by
      apply hJ () mem; sym => fsteps_nogrp; tactic =>
        exact hErrRow st0.curPos topInit _ htopL (by framecalc)
    clear hJ
    sym => fsteps_nogrp; fstep; ftactic =>
      have hJe2 : ∀ m', (cell64 (stPtr + 32#64) st0.cert.err_code ⋆
          cell64 (stPtr + 96#64) st0.pStackAssign ⋆ cell64 (stPtr + 104#64) st0.pStackMm ⋆
          cell64 (stPtr + 184#64) st0.flags ⋆ cell64 (stPtr + 208#64) st0.maxDepth ⋆
          cell64 (stPtr + 232#64) st0.stride ⋆ cell64 (stPtr + 248#64) st0.sp ⋆
          cell64 (stPtr + 264#64) (st0.curPos + 2#64) ⋆ stackStShield stPtr st0 ⋆
          array (t := i8) (st0.pStackAssign + (st0.sp - 1#64) * st0.stride) topInit ⋆ RsaRest ⋆
          array64 st0.pStackMm sb0.stackMmWs ⋆ Rbufs ⋆ R) m' → J () m' := by
        intro m' hm'
        apply hJ () m'; sym => fsteps_nogrp; tactic =>
          exact hErrRow (st0.curPos + 2#64) topInit _ htopL (by framecalc)
      clear hJ
      sym =>
       fsteps_nogrp
       all_goals ftactic => try framecalc
       ftactic =>
        have hcurLt0 : st0.curPos.toNat < certWs.length :=
          Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide)) hcur2Le
        have hcurLt1 : st0.curPos.toNat + 1 < certWs.length :=
          Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hcur2Le
        let gBV := certWs.getD st0.curPos.toNat 0#64
        let idxBV := certWs.getD (st0.curPos.toNat + 1) 0#64
        have hcw0 : certWs[st0.curPos.toNat]'hcurLt0 = gBV :=
          getElem_eq_getD certWs 0#64 hcurLt0 rfl
        have hcw1 : certWs[st0.curPos.toNat + 1]'hcurLt1 = idxBV :=
          getElem_eq_getD certWs 0#64 hcurLt1 rfl
        have hgLt : gBV.toNat < 64 := by
          have h : (certWs[st0.curPos.toNat]'hcurLt0).toNat < 64 := by
            first | assumption | exact Nat.lt_of_not_ge (by assumption)
          rwa [hcw0] at h
        let gF : Fin 64 := ⟨gBV.toNat, hgLt⟩
        have hidxLt : idxBV.toNat < P.p := by
          have h : (certWs[st0.curPos.toNat + 1]'hcurLt1).toNat < pBV.toNat := by
            first | assumption | exact Nat.lt_of_not_ge (by assumption)
          rwa [hcw1, hpEq] at h
        let idxF : Fin P.p := ⟨idxBV.toNat, hidxLt⟩
        let mtag8 : BitVec 8 := BitVec.ofNat 8 (3 + gF.val)
        have hspM1Mm : st0.sp.toNat - 1 < sb0.stackMmWs.length := hMmL ▸ hspM1Lt
        have hgAct : ((ndTop.mm >>> gF.val) &&& 1#64) = 1#64 := by
          have hne : ((ndTop.mm >>> gF.val) &&& 1#64) ≠ 0#64 := by
            dsimp only [ndTop, decodeL0C1Node, gF]
            rw [← getElem_eq_getD sb0.stackMmWs 0#64 hspM1Mm rfl, ← hcw0]; assumption
          exact bit_test_ne_zero_iff'.mp hne
        have hidxTop : idxBV.toNat < topInit.length := htopL ▸ Nat.lt_of_lt_of_le hidxLt hStrGe
        have hIdxTag : ndTop.raw idxF = mtag8 := by
          have h : topInit[idxBV.toNat]'hidxTop = mtag8 := by
            have h1 : BitVec.setWidth 32 (topInit[(certWs[st0.curPos.toNat +
              1]'hcurLt1).toNat]'(by rw [hcw1]; exact hidxTop)) =
              BitVec.setWidth 32 (BitVec.setWidth 8 (3#64 + certWs[st0.curPos.toNat]'hcurLt0)) :=
                by assumption
            have h2 := bv8_eq_of_setWidth32_eq h1
            rw [bv8_setWidth8_3_add _ (by rw [hcw0]; exact hgLt), hcw0] at h2
            have hidxEq : (certWs[st0.curPos.toNat + 1]'hcurLt1).toNat = idxBV.toNat :=
              congrArg BitVec.toNat hcw1
            simp only [hidxEq] at h2; exact h2
          rw [getElem_eq_getD topInit 0#8 hidxTop rfl] at h
          dsimp only [topInit] at h
          rwa [i8_row_take_getD (j := idxF.val) (Nat.lt_of_lt_of_le hidxLt hStrGe)] at h
        -- Scan `j < p` confirming no other `j != idx` has `top[j] == mtag`!
        refine wp_loop_inv_same (ts := [i64])
          (fun (jBV, ()) => jBV.toNat ≤ P.p ∧
            ∀ k : Fin P.p, k.val < jBV.toNat → k ≠ idxF → ndTop.raw k ≠ mtag8)
          (fun (jBV, ()) => P.p - jBV.toNat)
          (fun J1 hJ1 => by sym => fsteps; tactic =>
            exact ⟨Nat.zero_le _, fun _ hk => absurd hk (Nat.not_lt_zero _)⟩)
          (fun J1 (jBV, ()) ⟨hjLe, hUniq⟩ ih1 => ?_)
        by_cases hjDone : P.p ≤ jBV.toNat
        ·
          -- Exit loop (`j == p`): `top[idx] = 2`, `stack_mm[sp - 1] = mm0 & ~(1 << g)`, `return
          -- true`!
          sym =>
            fsteps_nogrp
            tactic =>
              let topFin := topInit.set idxBV.toNat 2#8
              let mmFin := sb0.stackMmWs.set (st0.sp.toNat - 1) (ndTop.mm &&& ~~~(1#64 <<< gF.val))
              have hRej := array_i8_row_rejoin (base := st0.pStackAssign) (rowNew := topFin) (rBV :=
                st0.sp - 1#64) (sBV := st0.stride)
                hSaL (by rw [List.length_set, htopL]) (hspm1.symm ▸ hspM1Lt) hStrEq hProdLt
              let saFin := sb0.stackAssignBs.take ((st0.sp - 1#64).toNat * bwenAlign8 P.p) ++
                topFin ++ sb0.stackAssignBs.drop ((st0.sp - 1#64).toNat * bwenAlign8 P.p +
                  bwenAlign8 P.p)
              let stFin : BwenL0C1StateStruct := { st0 with curPos := st0.curPos + 2#64 }
              refine hQ true stFin { sb0 with stackAssignBs := saFin, stackMmWs := mmFin } _
                hPtSelf rfl rfl rfl rfl hspLe rfl rfl rfl rfl rfl rfl rfl rfl
                (hMkWf saFin mmFin hRej.1 (by simp [mmFin, hMmL]))
                (hPack _ _ _ _ _ _ (by
                  have hRejS : (array (t := i8) (st0.pStackAssign + (st0.sp - 1#64) *
                    st0.stride) topFin ⋆ RsaRest) =
                      array (t := i8) st0.pStackAssign saFin := by
                    dsimp only [RsaRest, saFin]; unfold Shield; rw [← hspm1]; exact hRej.2.2
                  rw [← hRejS]
                  have hmmGet : sb0.stackMmWs[st0.sp.toNat - 1]'hspM1Mm =
                    sb0.stackMmWs.getD (st0.sp.toNat - 1) 0#64 :=
                    getElem_eq_getD sb0.stackMmWs 0#64 hspM1Mm rfl
                  have hTopFinEq : topFin = topInit.set (certWs[st0.curPos.toNat +
                    1]'hcurLt1).toNat 2#8 := by dsimp only [topFin]; rw [hcw1]
                  rename_i pkT hpkT _hpkTL _hmT _mM pkM hpkM _hpkML hmPost
                  have hMmFinEq : mmFin = sb0.stackMmWs.set (st0.sp.toNat - 1)
                      (sb0.stackMmWs[st0.sp.toNat - 1]'hspM1Mm &&&
                        ~~~(1#64 <<< ((certWs[st0.curPos.toNat]'hcurLt0).toNat % 64))) := by
                    dsimp only [mmFin, ndTop, decodeL0C1Node, gF]
                    rw [hmmGet, hcw0, Nat.mod_eq_of_lt hgLt]
                  rw [hTopFinEq, ← hpkT, hMmFinEq, ← hpkM]
                  clear hmRow; fperm hmPost))
                fun _ => ⟨by dsimp only [stFin]; rw [hcur2]; exact Nat.le_add_right _ 2,
                  by dsimp only [stFin]; rw [hcur2, hclenEq]; exact hcur2Le,
                  by dsimp only [stFin]; rw [hcur2]; simp [l0c1OpBodyWords], ?_⟩
              have hStFin : decodeL0C1Stack P.p stFin.stride.toNat saFin mmFin stFin.sp.toNat =
                  decodeL0C1Node P.p (bwenAlign8 P.p) saFin mmFin (st0.sp.toNat - 1) :: restStack :=
                    by
                dsimp only [stFin]; rw [hStrEq, n_sub1_add1 hspPos]
                simp only [decodeL0C1Stack]; congr 1
                refine decodeL0C1Stack_congr (st0.sp.toNat - 1) (fun r hr j => ?_) (fun r hr => ?_)
                · rw [hRej.2.1 r (Nat.lt_trans hr hspM1Lt) j.val
                    (Nat.lt_of_lt_of_le j.isLt hStrGe), hspm1]
                  simp [Nat.ne_of_lt hr]
                · dsimp only [mmFin]; rw [list_set_getD_eq _ _ _ _ _ hspM1Mm]
                  simp [Nat.ne_of_lt hr]
              rw [hStFin]
              refine l0c1_poolInv_sos1_singleton (g := gF) (idx := idxF) hInv0 hgAct hIdxTag
                (fun k hne => hUniq k (Nat.lt_of_lt_of_le k.isLt hjDone) hne)
                (by
                  dsimp only [decodeL0C1Node, mmFin]; rw [list_set_getD_eq _ _ _ _ _ hspM1Mm]
                  simp only [↓reduceIte])
                (fun k => by
                  dsimp only [decodeL0C1Node]
                  rw [hRej.2.1 (st0.sp.toNat - 1) hspM1Lt k.val
                    (Nat.lt_of_lt_of_le k.isLt hStrGe), hspm1]
                  simp only [↓reduceIte]; dsimp only [topFin]
                  rw [list_set_getD_eq _ _ _ _ _ hidxTop]
                  by_cases hki : k = idxF
                  · subst hki; simp [idxF]
                  · have hne : k.val ≠ idxBV.toNat := fun h => hki (Fin.ext h)
                    simp only [hki, hne, ↓reduceIte]; dsimp only [topInit]
                    exact i8_row_take_getD (j := k.val) (Nat.lt_of_lt_of_le k.isLt hStrGe))
        · -- Body (`j < p`): either `j == idx` or `top[j] != mtag`!
          have hjLt : jBV.toNat < P.p := Nat.lt_of_not_ge hjDone
          have hj1 := bv64_add1_toNat jBV
            (Nat.lt_of_le_of_lt hjLt (Nat.lt_of_le_of_lt hp16k (by decide)))
          have hjTop : jBV.toNat < topInit.length := htopL ▸ Nat.lt_of_lt_of_le hjLt hStrGe
          sym =>
            fsteps
            all_goals ftactic =>
              first
              | exact hErrRow (st0.curPos + 2#64) topInit _ htopL (by framecalc)
              | (rw [hj1]; exact n_sub_lt hjLt)
              | (refine ⟨hj1 ▸ hjLt, fun k hk hne => ?_⟩
                 rw [hj1] at hk
                 by_cases hkj : k.val = jBV.toNat
                 · have hkf : k = ⟨jBV.toNat, hjLt⟩ := Fin.ext hkj; subst hkf
                   have hneT : topInit[jBV.toNat]'hjTop ≠ mtag8 := by
                     first
                     | (have h1 : BitVec.setWidth 32 (topInit[jBV.toNat]'hjTop) ≠
                          BitVec.setWidth 32 (BitVec.setWidth 8 (3#64 +
                            certWs[st0.curPos.toNat]'hcurLt0)) := by assumption
                        have h2 := bv8_ne_of_setWidth32_ne h1
                        rw [bv8_setWidth8_3_add _ (by rw [hcw0]; exact hgLt), hcw0] at h2; exact h2)
                     | (exfalso; have heq : jBV = certWs[st0.curPos.toNat + 1]'hcurLt1 := by
                         assumption
                        apply hne; apply Fin.ext; dsimp only [idxF]; rw [← hcw1];
                        exact congrArg BitVec.toNat heq)
                   rw [getElem_eq_getD topInit 0#8 hjTop rfl] at hneT
                   dsimp only [topInit] at hneT
                   rwa [i8_row_take_getD (j := jBV.toNat) (Nat.lt_of_lt_of_le hjLt hStrGe)] at hneT
                 · exact hUniq k (n_lt_ne hk hkj) hne)


theorem l0c1_step_sos1_wp (Γ : Env) :
    ∀ xs m Q X, l0c1StepSos1Spec xs m Q X →
      Func.wp Γ l0c1_step_sos1_body xs m Q X := by
  rintro ⟨pBV, compPtr, certWPtr, clenW, tag, stPtr, ⟨⟩⟩ mem Q X hpre
  have hTag : tag = 3#64 ∨ tag = 4#64 ∨ tag = 5#64 := by
    rcases hpre with ⟨_, _, _, _, _, _, _, _, _, _, _, _, hT, _⟩; exact hT
  rcases hTag with rfl | rfl | rfl
  · exact l0c1_step_sos1_tag3_wp Γ pBV compPtr certWPtr clenW stPtr mem Q X hpre
  · exact l0c1_step_sos1_tag4_wp Γ pBV compPtr certWPtr clenW stPtr mem Q X hpre
  · exact l0c1_step_sos1_tag5_wp Γ pBV compPtr certWPtr clenW stPtr mem Q X hpre

end

#assert_std3 l0c1_step_sos1_wp

end LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.StackBranchSos1
