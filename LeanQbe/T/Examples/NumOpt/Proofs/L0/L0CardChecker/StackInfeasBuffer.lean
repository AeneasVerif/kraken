/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.Specs
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.FrameHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.MathHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.StepHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.TileColStepHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.CheckerHelpers
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.L0CardChecker.StackInfeasBuffer`: WP Proofs for Functions 16–17 (`<= std3`)

Verifies:
1. `l0c1_step_infeas_collapse` (`OP_INFEAS`, `OP_COLLAPSE0`, `OP_COLLAPSE1`) via
   `StepHelpers.{l0c1_poolInv_infeas, l0c1_poolInv_collapse0, l0c1_poolInv_collapse1}`.
2. `l0c1_step_buffer_leaf` (`OP_DUAL_PRUNE`, `OP_CLOSE_LEAF`) via
   `StepHelpers.l0c1_poolInv_buffer_leaf`, appending to the `B_tile = 16` tile buffer.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true
set_option framecalc.normIdx true

namespace LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.StackInfeasBuffer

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
open LeanQbe.T.Examples.GrindCheckers.Common
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind

/-! ## 1. Pure Helpers: Support Lower Bound, Box Infeasibility, Row Splits, & State Splits -/

private theorem wp_with_mem {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {e : Expr Val Cont rs} {m : Mem 64} (h : ∀ m' : Mem 64, m' = m → wp Γ Q X e m') :
    wp Γ Q X e m := h m rfl

private theorem decodeL0C1Stack_congr {p stride : Nat}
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

private theorem finCount_fin64_step {g : Nat} (hg : g < 64) (q : Fin 64 → Bool) :
    finCount (fun k : Fin 64 => decide (k.val < g + 1) && q k) =
      finCount (fun k : Fin 64 => decide (k.val < g) && q k) + (if q ⟨g, hg⟩ then 1 else 0) :=
  finCount_lt_step_eq hg q

private theorem finCount_lt_zero' {n : Nat} (q : Fin n → Bool) :
    finCount (fun k : Fin n => decide (k.val < 0) && q k) = 0 := by
  have h : (finCount (fun k : Fin n => decide (k.val < 0) && q k) : Rat) = 0 := by
    rw [finCount_cast_rat]
    have hz : (fun k : Fin n => if (decide (k.val < 0) && q k) = true then (1 : Rat) else 0) =
      fun _ => 0 :=
      funext fun _ => by simp
    rw [hz]; exact finSum_zero
  exact Rat.natCast_inj.mp h

private theorem finCount_lt_full {n : Nat} (q : Fin n → Bool) :
    finCount (fun k : Fin n => decide (k.val < n) && q k) = finCount q := by
  congr 1; funext k; simp [k.isLt]

/-- Lower bound on `supportCount β`: every `FIXED1` coordinate and every active SOS1 group
contributes a distinct nonzero entry of `β`! -/
private theorem bv8_eq_of_setWidth32_eq {a b : BitVec 8}
    (h : BitVec.setWidth 32 a = BitVec.setWidth 32 b) : a = b := by
  have h' := congrArg BitVec.toNat h
  simp only [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans a.isLt (by decide : 2 ^ 8 <
    2 ^ 32)),
    Nat.mod_eq_of_lt (Nat.lt_trans b.isLt (by decide : 2 ^ 8 < 2 ^ 32))] at h'
  exact BitVec.eq_of_toNat_eq h'

private theorem bv8_ne_of_setWidth32_ne {a b : BitVec 8}
    (h : BitVec.setWidth 32 a ≠ BitVec.setWidth 32 b) : a ≠ b :=
  fun heq => h (congrArg (BitVec.setWidth 32) heq)

private theorem wp_join_group_eb {Γ : Env} {rs ts : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {bodies : Tup Cont [ts] → Blocks Val Cont rs [ts]}
    {entry : Tup Cont [ts] → Expr Val Cont rs} (Inv : Tup Val ts → Mem 64 → Prop)
    (hentry : ∀ (J : Cont ts), (∀ xs m', Inv xs m' → J xs m') → wp Γ Q X (entry (J, ())) m)
    (hbody : ∀ (J : Cont ts) xs m', Inv xs m' → wp Γ Q X ((bodies (J, ())).get Member.here xs) m') :
    wp Γ Q X (Expr.group bodies entry) m :=
  wp_join_group Inv hbody hentry

private def bufStShield (stPtr : BitVec 64) (st : BwenL0C1StateStruct) : Mem 64 → Prop :=
  Shield (array64 stPtr [st.cert.certified, st.cert.D_lo, st.cert.P_hi, st.cert.gap_hi] ⋆
    array64 (stPtr + 40#64) [st.cert.tmp_lo, st.cert.tmp_hi] ⋆
    array64 (stPtr + 72#64) [st.pWork2n, st.pColNormHi, st.pColNormOk] ⋆
    array64 (stPtr + 144#64) [st.pTileClG, st.pTileMpMax, st.pTileMpCnt, st.pCjBuf, st.pTmpBeta,
      st.flags] ⋆
    array64 (stPtr + 208#64) [st.maxDepth, st.nComps, st.nEvents] ⋆
    array64 (stPtr + 272#64) [st.leavesChecked, st.deltaMin, st.nCoeffHi, st.etaN, st.minDLo])

private abbrev bufStCells (stPtr : BitVec 64) (st : BwenL0C1StateStruct)
    (errC sp' tileCnt' curPos' : BitVec 64) : Mem 64 → Prop :=
  cell64 (stPtr + 32#64) errC ⋆
  cell64 (stPtr + 56#64) st.pPoolPHi ⋆ cell64 (stPtr + 64#64) st.pPoolBeta ⋆
  cell64 (stPtr + 96#64) st.pStackAssign ⋆ cell64 (stPtr + 104#64) st.pStackMm ⋆
  cell64 (stPtr + 112#64) st.pTileAssign ⋆ cell64 (stPtr + 120#64) st.pTileTheta ⋆
  cell64 (stPtr + 128#64) st.pTileF64 ⋆ cell64 (stPtr + 136#64) st.pTileU64 ⋆
  cell64 (stPtr + 192#64) st.cardK ⋆ cell64 (stPtr + 200#64) st.poolM ⋆
  cell64 (stPtr + 232#64) st.stride ⋆ cell64 (stPtr + 240#64) st.poolLen ⋆
  cell64 (stPtr + 248#64) sp' ⋆ cell64 (stPtr + 256#64) tileCnt' ⋆
  cell64 (stPtr + 264#64) curPos' ⋆ bufStShield stPtr st

fc_unfold bufStCells

private def bufCopySh (probPtr stPtr : BitVec 64) (ps : BwenL0C1ProbStruct)
    (st0 : BwenL0C1StateStruct) (sb0 : L0C1Bufs)
    (RprobSh RtopRest RdaRest RdthRest RsbSh : Mem 64 → Prop) : Mem 64 → Prop :=
  Shield (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
      ps.pRho, ps.pLo, ps.pHi] ⋆ RprobSh ⋆
    cell64 (stPtr + 32#64) st0.cert.err_code ⋆ cell64 (stPtr + 56#64) st0.pPoolPHi ⋆
    cell64 (stPtr + 64#64) st0.pPoolBeta ⋆ cell64 (stPtr + 96#64) st0.pStackAssign ⋆
    cell64 (stPtr + 104#64) st0.pStackMm ⋆ cell64 (stPtr + 112#64) st0.pTileAssign ⋆
    cell64 (stPtr + 128#64) st0.pTileF64 ⋆ cell64 (stPtr + 136#64) st0.pTileU64 ⋆
    cell64 (stPtr + 192#64) st0.cardK ⋆ cell64 (stPtr + 200#64) st0.poolM ⋆
    cell64 (stPtr + 232#64) st0.stride ⋆ cell64 (stPtr + 240#64) st0.poolLen ⋆
    cell64 (stPtr + 248#64) st0.sp ⋆ cell64 (stPtr + 256#64) st0.tileCnt ⋆
    bufStShield stPtr st0 ⋆
    array64 st0.pPoolPHi sb0.poolPHiWs ⋆ array64 st0.pPoolBeta sb0.poolBetaWs ⋆
    RtopRest ⋆ array64 st0.pStackMm sb0.stackMmWs ⋆ RdaRest ⋆ RdthRest ⋆
    array64 st0.pTileF64 sb0.tileF64Ws ⋆ array64 st0.pTileU64 sb0.tileU64Ws ⋆ RsbSh)

private def bufTag9Sh (probPtr stPtr : BitVec 64) (ps : BwenL0C1ProbStruct)
    (st0 : BwenL0C1StateStruct) (sb0 : L0C1Bufs)
    (RprobSh RtopRest RsbSh R : Mem 64 → Prop) : Mem 64 → Prop :=
  Shield (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
      ps.pRho, ps.pLo, ps.pHi] ⋆ RprobSh ⋆
    bufStCells stPtr st0 st0.cert.err_code st0.sp st0.tileCnt (st0.curPos + 1#64) ⋆
    array64 st0.pPoolPHi sb0.poolPHiWs ⋆ array64 st0.pPoolBeta sb0.poolBetaWs ⋆ RtopRest ⋆
    array64 st0.pStackMm sb0.stackMmWs ⋆
    array (t := i8) st0.pTileAssign sb0.tileAssignBs ⋆ array64 st0.pTileTheta sb0.tileThetaWs ⋆
    array64 st0.pTileF64 sb0.tileF64Ws ⋆ array64 st0.pTileU64 sb0.tileU64Ws ⋆ RsbSh ⋆ R)

private def bufTag10Sh (probPtr stPtr : BitVec 64) (ps : BwenL0C1ProbStruct)
    (st0 : BwenL0C1StateStruct) (sb0 : L0C1Bufs)
    (RprobSh RtopRest RsbSh R : Mem 64 → Prop) : Mem 64 → Prop :=
  Shield (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
      ps.pRho, ps.pLo, ps.pHi] ⋆ RprobSh ⋆
    cell64 (stPtr + 96#64) st0.pStackAssign ⋆ cell64 (stPtr + 104#64) st0.pStackMm ⋆
    cell64 (stPtr + 112#64) st0.pTileAssign ⋆ cell64 (stPtr + 120#64) st0.pTileTheta ⋆
    cell64 (stPtr + 128#64) st0.pTileF64 ⋆ cell64 (stPtr + 136#64) st0.pTileU64 ⋆
    cell64 (stPtr + 192#64) st0.cardK ⋆
    cell64 (stPtr + 232#64) st0.stride ⋆ cell64 (stPtr + 248#64) st0.sp ⋆
    cell64 (stPtr + 256#64) st0.tileCnt ⋆ cell64 (stPtr + 264#64) (st0.curPos + 1#64) ⋆
    bufStShield stPtr st0 ⋆
    RtopRest ⋆ array64 st0.pStackMm sb0.stackMmWs ⋆
    array (t := i8) st0.pTileAssign sb0.tileAssignBs ⋆ array64 st0.pTileTheta sb0.tileThetaWs ⋆
    array64 st0.pTileF64 sb0.tileF64Ws ⋆ array64 st0.pTileU64 sb0.tileU64Ws ⋆ RsbSh ⋆ R)

private theorem l0c1StMem_split_buf (stPtr : BitVec 64) (st : BwenL0C1StateStruct) :
    BwenL0C1StateMem stPtr st =
      bufStCells stPtr st st.cert.err_code st.sp st.tileCnt st.curPos := by
  unfold BwenL0C1StateMem bufStCells bufStShield Shield
  rw [l0c1StList_eq]; unfold l0c1StList
  let a0 := [st.cert.certified, st.cert.D_lo, st.cert.P_hi, st.cert.gap_hi]
  let a1 := [st.cert.err_code]
  let a2 := [st.cert.tmp_lo, st.cert.tmp_hi]
  let a3 := [st.pPoolPHi, st.pPoolBeta]
  let a4 := [st.pWork2n, st.pColNormHi, st.pColNormOk]
  let a5 := [st.pStackAssign, st.pStackMm, st.pTileAssign, st.pTileTheta, st.pTileF64, st.pTileU64]
  let a6 := [st.pTileClG, st.pTileMpMax, st.pTileMpCnt, st.pCjBuf, st.pTmpBeta, st.flags]
  let a7 := [st.cardK, st.poolM]
  let a8 := [st.maxDepth, st.nComps, st.nEvents]
  let a9 := [st.stride, st.poolLen, st.sp, st.tileCnt, st.curPos]
  let a10 := [st.leavesChecked, st.deltaMin, st.nCoeffHi, st.etaN, st.minDLo]
  change array64 stPtr (a0 ++ a1 ++ a2 ++ a3 ++ a4 ++ a5 ++ a6 ++ a7 ++ a8 ++ a9 ++ a10) = _
  repeat rw [array64_append]
  have hl : a0.length = 4 ∧ a1.length = 1 ∧ a2.length = 2 ∧ a3.length = 2 ∧ a4.length = 3 ∧
      a5.length = 6 ∧ a6.length = 6 ∧ a7.length = 2 ∧ a8.length = 3 ∧ a9.length = 5 :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  simp only [List.length_append, hl]
  have hc1 : array64 (stPtr + BitVec.ofNat 64 (8 * 4)) a1 = cell64 (stPtr +
    32#64) st.cert.err_code := by
    change (cell64 (stPtr + 32#64) st.cert.err_code ⋆ emp) = _; rw [sep_emp]
  have hc3 : array64 (stPtr + BitVec.ofNat 64 (8 * (4 + 1 + 2))) a3 =
      (cell64 (stPtr + 56#64) st.pPoolPHi ⋆ cell64 (stPtr + 64#64) st.pPoolBeta) := by
    change (cell64 (stPtr + 56#64) st.pPoolPHi ⋆ (cell64 (stPtr + 56#64 + 8#64) st.pPoolBeta ⋆
      emp)) = _
    rw [sep_emp, show stPtr + 56#64 + 8#64 = stPtr + 64#64 by rw [BitVec.add_assoc]; rfl]
  have hc5 : array64 (stPtr + BitVec.ofNat 64 (8 * (4 + 1 + 2 + 2 + 3))) a5 =
      (cell64 (stPtr + 96#64) st.pStackAssign ⋆ cell64 (stPtr + 104#64) st.pStackMm ⋆
        cell64 (stPtr + 112#64) st.pTileAssign ⋆ cell64 (stPtr + 120#64) st.pTileTheta ⋆
        cell64 (stPtr + 128#64) st.pTileF64 ⋆ cell64 (stPtr + 136#64) st.pTileU64) := by
    change (cell64 (stPtr + 96#64) st.pStackAssign ⋆
      (cell64 (stPtr + 96#64 + 8#64) st.pStackMm ⋆
        (cell64 (stPtr + 96#64 + 8#64 + 8#64) st.pTileAssign ⋆
          (cell64 (stPtr + 96#64 + 8#64 + 8#64 + 8#64) st.pTileTheta ⋆
            (cell64 (stPtr + 96#64 + 8#64 + 8#64 + 8#64 + 8#64) st.pTileF64 ⋆
              (cell64 (stPtr + 96#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64) st.pTileU64 ⋆ emp)))))) = _
    rw [sep_emp, show stPtr + 96#64 + 8#64 = stPtr + 104#64 by rw [BitVec.add_assoc]; rfl,
      show stPtr + 104#64 + 8#64 = stPtr + 112#64 by rw [BitVec.add_assoc]; rfl,
      show stPtr + 112#64 + 8#64 = stPtr + 120#64 by rw [BitVec.add_assoc]; rfl,
      show stPtr + 120#64 + 8#64 = stPtr + 128#64 by rw [BitVec.add_assoc]; rfl,
      show stPtr + 128#64 + 8#64 = stPtr + 136#64 by rw [BitVec.add_assoc]; rfl]; ac_rfl
  have hc7 : array64 (stPtr + BitVec.ofNat 64 (8 * (4 + 1 + 2 + 2 + 3 + 6 + 6))) a7 =
      (cell64 (stPtr + 192#64) st.cardK ⋆ cell64 (stPtr + 200#64) st.poolM) := by
    change (cell64 (stPtr + 192#64) st.cardK ⋆ (cell64 (stPtr + 192#64 + 8#64) st.poolM ⋆ emp)) = _
    rw [sep_emp, show stPtr + 192#64 + 8#64 = stPtr + 200#64 by rw [BitVec.add_assoc]; rfl]
  have hc9 : array64 (stPtr + BitVec.ofNat 64 (8 * (4 + 1 + 2 + 2 + 3 + 6 + 6 + 2 + 3))) a9 =
      (cell64 (stPtr + 232#64) st.stride ⋆ cell64 (stPtr + 240#64) st.poolLen ⋆
        cell64 (stPtr + 248#64) st.sp ⋆ cell64 (stPtr + 256#64) st.tileCnt ⋆
        cell64 (stPtr + 264#64) st.curPos) := by
    change (cell64 (stPtr + 232#64) st.stride ⋆
      (cell64 (stPtr + 232#64 + 8#64) st.poolLen ⋆
        (cell64 (stPtr + 232#64 + 8#64 + 8#64) st.sp ⋆
          (cell64 (stPtr + 232#64 + 8#64 + 8#64 + 8#64) st.tileCnt ⋆
            (cell64 (stPtr + 232#64 + 8#64 + 8#64 + 8#64 + 8#64) st.curPos ⋆ emp))))) = _
    rw [sep_emp, show stPtr + 232#64 + 8#64 = stPtr + 240#64 by rw [BitVec.add_assoc]; rfl,
      show stPtr + 240#64 + 8#64 = stPtr + 248#64 by rw [BitVec.add_assoc]; rfl,
      show stPtr + 248#64 + 8#64 = stPtr + 256#64 by rw [BitVec.add_assoc]; rfl,
      show stPtr + 256#64 + 8#64 = stPtr + 264#64 by rw [BitVec.add_assoc]; rfl]; ac_rfl
  rw [hc1, hc3, hc5, hc7, hc9]
  change (array64 stPtr a0 ⋆ _ ⋆ array64 (stPtr + 40#64) a2 ⋆ _ ⋆ array64 (stPtr + 72#64) a4 ⋆ _ ⋆
    array64 (stPtr + 144#64) a6 ⋆ _ ⋆ array64 (stPtr + 208#64) a8 ⋆ _ ⋆
    array64 (stPtr + 272#64) a10) = _
  ac_rfl

private theorem l0c1StMem_join_buf (stPtr : BitVec 64) (st : BwenL0C1StateStruct)
    (errC sp' tileCnt' curPos' : BitVec 64) :
    bufStCells stPtr st errC sp' tileCnt' curPos' =
      BwenL0C1StateMem stPtr
        { st with cert := { st.cert with err_code := errC },
                  sp := sp', tileCnt := tileCnt', curPos := curPos' } :=
  (l0c1StMem_split_buf stPtr
    { st with cert := { st.cert with err_code := errC },
              sp := sp', tileCnt := tileCnt', curPos := curPos' }).symm

public section

/-! ## 3. `l0c1_step_buffer_leaf_wp` (Function 17) -/

private c0_subexpr! bufLeafPostJoinSub from l0c1_step_buffer_leaf_body at
  [to_group 1, entry, to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF, to_group 1, body 0]

private theorem tileBufMatches_append_leaf
    {P : UnifiedProb} {st0 : BwenL0C1StateStruct} {sb0 : L0C1Bufs}
    {tileLeaves : List (L0C1TileLeaf P.p)} {lfNew : L0C1TileLeaf P.p}
    {taFin : List (BitVec 8)} {thFin : List (BitVec 64)}
    {da1 : List (BitVec 8)} {muB cutB k1B : BitVec 64}
    (hStrEq : st0.stride.toNat = bwenAlign8 P.p)
    (htcLt : st0.tileCnt.toNat < l0c1TileB)
    (htc1 : (st0.tileCnt + 1#64).toNat = st0.tileCnt.toNat + 1)
    (hTfL : sb0.tileF64Ws.length = 128) (hTuL : sb0.tileU64Ws.length = 32)
    (hTileM : TileBufMatches P.n P.p st0.stride.toNat sb0 st0.tileCnt.toNat tileLeaves)
    (hRejGet : ∀ r < l0c1TileB, ∀ j < bwenAlign8 P.p,
      taFin.getD (r * bwenAlign8 P.p + j) 0#8 =
        if r = st0.tileCnt.toNat then da1.getD j 0#8
        else sb0.tileAssignBs.getD (r * bwenAlign8 P.p + j) 0#8)
    (hdaAll : ∀ k : Fin P.p, da1.getD k.val 0#8 = lfNew.nd.raw k)
    (hmuF : f64IsFinite muB = true) (hmuEq : lfNew.mu = f64ValRat muB)
    (hcutF : f64IsFinite cutB = true) (hcutEq : lfNew.cut = f64ValRat cutB)
    (hk1Eq : lfNew.k1 = k1B.toNat) :
    let tfFin := (sb0.tileF64Ws.set st0.tileCnt.toNat muB).set (16 + st0.tileCnt.toNat) cutB
    let tuFin := (sb0.tileU64Ws.set st0.tileCnt.toNat k1B).set (16 + st0.tileCnt.toNat) lfNew.nd.mm
    let stFin : BwenL0C1StateStruct :=
      { st0 with sp := st0.sp - 1#64, tileCnt := st0.tileCnt + 1#64,
                 curPos := st0.curPos + 1#64 + BitVec.ofNat 64 P.n }
    let sbFin : L0C1Bufs :=
      { sb0 with tileAssignBs := taFin, tileThetaWs := thFin,
                 tileF64Ws := tfFin, tileU64Ws := tuFin }
    TileBufMatches P.n P.p stFin.stride.toNat sbFin stFin.tileCnt.toNat
      (tileLeaves ++ [lfNew]) := by
  intro tfFin tuFin stFin sbFin
  refine ⟨by dsimp only [stFin]; rw [htc1]; omega,
    by dsimp only [stFin]; rw [List.length_append, List.length_singleton, hTileM.2.1, htc1],
    fun t ht => ?_⟩
  have htlL : tileLeaves.length = st0.tileCnt.toNat := hTileM.2.1
  by_cases hlt : t < st0.tileCnt.toNat
  · have htOld : t < tileLeaves.length := by omega
    rw [List.getElem_append_left htOld]
    have hmOld := hTileM.2.2 t htOld
    have hndPres : decodeL0C1Node P.p stFin.stride.toNat taFin (tuFin.drop 16) t =
        decodeL0C1Node P.p st0.stride.toNat sb0.tileAssignBs (sb0.tileU64Ws.drop 16) t := by
      unfold decodeL0C1Node; congr 1
      · funext k; dsimp only [stFin]
        rw [hStrEq, hRejGet t (by unfold l0c1TileB at *; omega) k.val (by unfold bwenAlign8; omega),
          ite_eq_right (by omega)]
      · rw [list_getD_drop_eq, list_getD_drop_eq]; dsimp only [tuFin]
        rw [list_set_getD_eq _ _ _ _ _ (by simp [hTuL]; unfold l0c1TileB at *; omega),
          ite_eq_right (by omega),
          list_set_getD_eq _ _ _ _ _ (by rw [hTuL]; unfold l0c1TileB at *; omega),
          ite_eq_right (by unfold l0c1TileB at *; omega)]
    have htfT : tfFin.getD t 0#64 = sb0.tileF64Ws.getD t 0#64 := by
      dsimp only [tfFin]
      rw [list_set_getD_eq _ _ _ _ _ (by simp [hTfL]; unfold l0c1TileB at *; omega),
        ite_eq_right (by omega),
        list_set_getD_eq _ _ _ _ _ (by rw [hTfL]; unfold l0c1TileB at *; omega),
        ite_eq_right (by omega)]
    have htf16T : tfFin.getD (16 + t) 0#64 = sb0.tileF64Ws.getD (16 + t) 0#64 := by
      dsimp only [tfFin]
      rw [list_set_getD_eq _ _ _ _ _ (by simp [hTfL]; unfold l0c1TileB at *; omega),
        ite_eq_right (by omega),
        list_set_getD_eq _ _ _ _ _ (by rw [hTfL]; unfold l0c1TileB at *; omega),
        ite_eq_right (by unfold l0c1TileB at *; omega)]
    have htuT : tuFin.getD t 0#64 = sb0.tileU64Ws.getD t 0#64 := by
      dsimp only [tuFin]
      rw [list_set_getD_eq _ _ _ _ _ (by simp [hTuL]; unfold l0c1TileB at *; omega),
        ite_eq_right (by omega),
        list_set_getD_eq _ _ _ _ _ (by rw [hTuL]; unfold l0c1TileB at *; omega),
        ite_eq_right (by omega)]
    have htu16T : tuFin.getD (16 + t) 0#64 = sb0.tileU64Ws.getD (16 + t) 0#64 := by
      dsimp only [tuFin]
      rw [list_set_getD_eq _ _ _ _ _ (by simp [hTuL]; unfold l0c1TileB at *; omega),
        ite_eq_right (by omega),
        list_set_getD_eq _ _ _ _ _ (by rw [hTuL]; unfold l0c1TileB at *; omega),
        ite_eq_right (by unfold l0c1TileB at *; omega)]
    dsimp only [sbFin]; rw [hndPres, htfT, htf16T, htuT, htu16T]; exact hmOld
  · have hteq : t = tileLeaves.length := by
      rw [List.length_append, List.length_singleton] at ht; omega
    have hteqC : t = st0.tileCnt.toNat := by omega
    rw [List.getElem_append_right (by omega)];
    simp only [hteq, Nat.sub_self, List.getElem_singleton]
    have hndN : lfNew.nd = decodeL0C1Node P.p stFin.stride.toNat taFin (tuFin.drop 16) t := by
      unfold decodeL0C1Node; cases hnd : lfNew.nd with
      | mk raw mm =>
        congr 1
        · funext k; dsimp only [stFin]
          rw [hStrEq, hteqC, hRejGet st0.tileCnt.toNat htcLt k.val (by unfold bwenAlign8; omega),
            ite_eq_left rfl]; have h := (hdaAll k).symm; rwa [hnd] at h
        · rw [list_getD_drop_eq, hteqC]; dsimp only [tuFin]
          rw [list_set_getD_eq _ _ _ _ _ (by simp [hTuL]; unfold l0c1TileB at *; omega),
            ite_eq_left (by omega), hnd]
    have htfT : tfFin.getD t 0#64 = muB := by
      dsimp only [tfFin]; rw [hteqC]
      rw [list_set_getD_eq _ _ _ _ _ (by simp [hTfL]; unfold l0c1TileB at *; omega),
        ite_eq_right (by omega),
        list_set_getD_eq _ _ _ _ _ (by rw [hTfL]; unfold l0c1TileB at *; omega), ite_eq_left rfl]
    have htf16T : tfFin.getD (16 + t) 0#64 = cutB := by
      dsimp only [tfFin]; rw [hteqC]
      rw [list_set_getD_eq _ _ _ _ _ (by simp [hTfL]; unfold l0c1TileB at *; omega),
        ite_eq_left rfl]
    have htuT : tuFin.getD t 0#64 = k1B := by
      dsimp only [tuFin]; rw [hteqC]
      rw [list_set_getD_eq _ _ _ _ _ (by simp [hTuL]; unfold l0c1TileB at *; omega),
        ite_eq_right (by omega),
        list_set_getD_eq _ _ _ _ _ (by rw [hTuL]; unfold l0c1TileB at *; omega), ite_eq_left rfl]
    have htu16T : tuFin.getD (16 + t) 0#64 = lfNew.nd.mm := by
      dsimp only [tuFin]; rw [hteqC]
      rw [list_set_getD_eq _ _ _ _ _ (by simp [hTuL]; unfold l0c1TileB at *; omega),
        ite_eq_left rfl]
    dsimp only [sbFin]; rw [← hteq, htfT, htf16T, htuT]
    exact ⟨hndN, hmuF, hmuEq, hcutF, hcutEq, hk1Eq, htu16T, fun _ => trivial⟩

private theorem buf_leaf_post_join_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {probPtr certWPtr clenW stPtr topPtr muB cutB k1B : BitVec 64}
    {ps : BwenL0C1ProbStruct} {pb : L0C1ProbBufs} {P : UnifiedProb}
    {lam0 : RVec P.p} {compId : Fin P.p → Nat} {certWs : List (BitVec 64)}
    {st0 : BwenL0C1StateStruct} {sb0 : L0C1Bufs}
    {tileLeaves : List (L0C1TileLeaf P.p)} {tolR : Rat} {extra : RVec P.p → Prop}
    {topRow daInit : List (BitVec 8)} {dthInit : List (BitVec 64)}
    {R RprobSh RsbSh : Mem 64 → Prop} {mJ : Mem 64}
    (hCertRo : ∀ mR, R mR → ∃ Rw, (array64 certWPtr certWs ⋆ Rw) mR)
    (hPn : ps.n.toNat = P.n) (hPp : ps.p.toNat = P.p)
    (hnM : P.n ≤ bwenMaxDim) (hpM : P.p ≤ l0c1MaxP)
    (hStrEq : st0.stride.toNat = bwenAlign8 P.p)
    (_hSaL : sb0.stackAssignBs.length = st0.maxDepth.toNat * bwenAlign8 P.p)
    (_hMmL : sb0.stackMmWs.length = st0.maxDepth.toNat)
    (hTaL : sb0.tileAssignBs.length = l0c1TileB * bwenAlign8 P.p)
    (hThL : sb0.tileThetaWs.length = l0c1TileB * P.n)
    (hTfL : sb0.tileF64Ws.length = 128) (hTuL : sb0.tileU64Ws.length = 32)
    (_hsbWf : L0C1BufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sb0)
    (hclenEq : clenW.toNat = certWs.length)
    (hM1 : 1 ≤ st0.poolM.toNat) (hspPos : 0 < st0.sp.toNat) (hspLe : st0.sp.toNat ≤
      st0.maxDepth.toNat)
    (hspm1 : (st0.sp - 1#64).toNat = st0.sp.toNat - 1)
    (htcLt : st0.tileCnt.toNat < l0c1TileB) (htcLt16 : st0.tileCnt.toNat < 16)
    (htc1 : (st0.tileCnt + 1#64).toNat = st0.tileCnt.toNat + 1)
    (hcur1 : (st0.curPos + 1#64).toNat = st0.curPos.toNat + 1)
    (hcurN : (st0.curPos + 1#64 + ps.n).toNat = st0.curPos.toNat + 1 + P.n)
    (hcurFit : st0.curPos.toNat + 1 + P.n ≤ certWs.length)
    (hProdTile : l0c1TileB * bwenAlign8 P.p < 2 ^ 40)
    (h0BV : ((0 : BitVec 64)).toNat = 0)
    (hPtSelf : L0C1PtEq st0 st0)
    (htopPtr' : st0.pStackAssign + (st0.sp - 1#64) * st0.stride = topPtr)
    (_htopDef : topRow = (sb0.stackAssignBs.drop ((st0.sp.toNat - 1) *
      bwenAlign8 P.p)).take (bwenAlign8 P.p))
    (_hdaDef : daInit = (sb0.tileAssignBs.drop (st0.tileCnt.toNat *
      bwenAlign8 P.p)).take (bwenAlign8 P.p))
    (_hdthDef : dthInit = (sb0.tileThetaWs.drop (st0.tileCnt.toNat * P.n)).take P.n)
    (htopL : topRow.length = bwenAlign8 P.p) (hdaL : daInit.length =
      bwenAlign8 P.p) (hdthL : dthInit.length = P.n)
    (hTopSplit : array (t := i8) st0.pStackAssign sb0.stackAssignBs =
      (array (t := i8) (st0.pStackAssign + (st0.sp - 1#64) * st0.stride) topRow ⋆
       array (t := i8) st0.pStackAssign (sb0.stackAssignBs.take ((st0.sp.toNat - 1) *
         bwenAlign8 P.p)) ⋆
       array (t := i8) (st0.pStackAssign + BitVec.ofNat 64 ((st0.sp.toNat - 1) * bwenAlign8 P.p +
         bwenAlign8 P.p))
         (sb0.stackAssignBs.drop ((st0.sp.toNat - 1) * bwenAlign8 P.p + bwenAlign8 P.p))))
    (hDaSplit : array (t := i8) st0.pTileAssign sb0.tileAssignBs =
      (array (t := i8) (st0.pTileAssign + st0.tileCnt * st0.stride) daInit ⋆
       array (t := i8) st0.pTileAssign (sb0.tileAssignBs.take (st0.tileCnt.toNat *
         bwenAlign8 P.p)) ⋆
       array (t := i8) (st0.pTileAssign + BitVec.ofNat 64 (st0.tileCnt.toNat * bwenAlign8 P.p +
         bwenAlign8 P.p))
         (sb0.tileAssignBs.drop (st0.tileCnt.toNat * bwenAlign8 P.p + bwenAlign8 P.p))))
    (hDthSplit : array64 st0.pTileTheta sb0.tileThetaWs =
      (array64 (st0.pTileTheta + st0.tileCnt * ps.n * 8#64) dthInit ⋆
       array64 st0.pTileTheta (sb0.tileThetaWs.take (st0.tileCnt.toNat * P.n)) ⋆
       array64 (st0.pTileTheta + BitVec.ofNat 64 (8 * (st0.tileCnt.toNat * P.n + P.n)))
         (sb0.tileThetaWs.drop (st0.tileCnt.toNat * P.n + P.n))))
    (hTopEq : ∀ k : Fin P.p, topRow.getD k.val 0#8 =
      (decodeL0C1Node P.p (bwenAlign8 P.p) sb0.stackAssignBs sb0.stackMmWs (st0.sp.toNat -
        1)).raw k)
    (hTileM : TileBufMatches P.n P.p st0.stride.toNat sb0 st0.tileCnt.toNat tileLeaves)
    (hInv0 : L0C1PoolInv P lam0 st0.flags st0.cardK.toNat (f64ValRat st0.deltaMin) compId
      st0.poolM.toNat
      (decodePool P.p sb0.poolPHiWs sb0.poolBetaWs st0.poolLen.toNat) tolR
      (decodeL0C1Node P.p (bwenAlign8 P.p) sb0.stackAssignBs sb0.stackMmWs (st0.sp.toNat - 1) ::
        decodeL0C1Stack P.p (bwenAlign8 P.p) sb0.stackAssignBs sb0.stackMmWs (st0.sp.toNat -
          1)) tileLeaves extra)
    (hmJ : (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
        ps.pRho, ps.pLo, ps.pHi] ⋆ RprobSh ⋆
      bufStCells stPtr st0 st0.cert.err_code st0.sp st0.tileCnt (st0.curPos + 1#64) ⋆
      array64 st0.pPoolPHi sb0.poolPHiWs ⋆ array64 st0.pPoolBeta sb0.poolBetaWs ⋆
      array (t := i8) st0.pStackAssign sb0.stackAssignBs ⋆ array64 st0.pStackMm sb0.stackMmWs ⋆
      array (t := i8) st0.pTileAssign sb0.tileAssignBs ⋆ array64 st0.pTileTheta sb0.tileThetaWs ⋆
      array64 st0.pTileF64 sb0.tileF64Ws ⋆ array64 st0.pTileU64 sb0.tileU64Ws ⋆ RsbSh ⋆ R) mJ)
    (hk1Eq : k1B.toNat = finCount (fun k : Fin P.p =>
      (decodeL0C1Node P.p (bwenAlign8 P.p) sb0.stackAssignBs sb0.stackMmWs (st0.sp.toNat -
        1)).raw k == 2#8))
    (hCutOk : let pool := decodePool P.p sb0.poolPHiWs sb0.poolBetaWs st0.poolLen.toNat
      let ndTop := decodeL0C1Node P.p (bwenAlign8 P.p) sb0.stackAssignBs sb0.stackMmWs
        (st0.sp.toNat - 1)
      (pool.len = st0.poolM.toNat ∧ f64ValRat cutB = pool.pHi (st0.poolM.toNat - 1)) ∨
      (ndTop.mm = 0#64 ∧ (∀ k : Fin P.p, ndTop.raw k = 1#8 ∨ ndTop.raw k = 2#8) ∧
        ∃ a < pool.len, f64ValRat cutB = pool.pHi a ∧ L0C1NodeConsistent ndTop (pool.beta a)))
    (hPack : ∀ (errC sp' tc' curP' : BitVec 64) (ta' : List (BitVec 8)) (th' tf' tu' :
      List (BitVec 64)) (m' : Mem 64),
      (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
          ps.pRho, ps.pLo, ps.pHi] ⋆ RprobSh ⋆
        bufStCells stPtr st0 errC sp' tc' curP' ⋆
        array64 st0.pPoolPHi sb0.poolPHiWs ⋆ array64 st0.pPoolBeta sb0.poolBetaWs ⋆
        array (t := i8) st0.pStackAssign sb0.stackAssignBs ⋆ array64 st0.pStackMm sb0.stackMmWs ⋆
        array (t := i8) st0.pTileAssign ta' ⋆ array64 st0.pTileTheta th' ⋆
        array64 st0.pTileF64 tf' ⋆ array64 st0.pTileU64 tu' ⋆ RsbSh ⋆ R) m' →
      (L0C1ProbMem probPtr ps pb ⋆
        L0C1StateMem stPtr
          { st0 with cert :=
            { st0.cert with err_code := errC }, sp := sp', tileCnt := tc', curPos := curP' }
          { sb0 with tileAssignBs := ta', tileThetaWs := th', tileF64Ws := tf', tileU64Ws := tu' } ⋆
            R) m')
    (hMkWf : ∀ (ta' : List (BitVec 8)) (th' tf' tu' : List (BitVec 64)),
      ta'.length = l0c1TileB * bwenAlign8 P.p → th'.length = l0c1TileB * P.n →
      tf'.length = 128 → tu'.length = 32 →
      L0C1BufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat
        { sb0 with tileAssignBs := ta', tileThetaWs := th', tileF64Ws := tf', tileU64Ws := tu' })
    (hErrRet : ∀ (curP' : BitVec 64) (m' : Mem 64),
      (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
          ps.pRho, ps.pLo, ps.pHi] ⋆ RprobSh ⋆
        bufStCells stPtr st0 8#64 st0.sp st0.tileCnt curP' ⋆
        array64 st0.pPoolPHi sb0.poolPHiWs ⋆ array64 st0.pPoolBeta sb0.poolBetaWs ⋆
        array (t := i8) st0.pStackAssign sb0.stackAssignBs ⋆ array64 st0.pStackMm sb0.stackMmWs ⋆
        array (t := i8) st0.pTileAssign sb0.tileAssignBs ⋆ array64 st0.pTileTheta sb0.tileThetaWs ⋆
        array64 st0.pTileF64 sb0.tileF64Ws ⋆ array64 st0.pTileU64 sb0.tileU64Ws ⋆ RsbSh ⋆ R) m' →
      Q (false, ()) m')
    (hQ : ∀ (ok : Bool) (st' : BwenL0C1StateStruct) (sb' : L0C1Bufs) (m' : Mem 64),
      L0C1PtEq st' st0 →
      st'.poolLen = st0.poolLen → st'.leavesChecked = st0.leavesChecked → st'.minDLo = st0.minDLo →
      st'.sp.toNat ≤ st0.maxDepth.toNat →
      sb'.poolPHiWs = sb0.poolPHiWs → sb'.poolBetaWs = sb0.poolBetaWs →
      sb'.stackAssignBs = sb0.stackAssignBs → sb'.stackMmWs = sb0.stackMmWs →
      sb'.colNormHiWs = sb0.colNormHiWs → sb'.colNormOkBs = sb0.colNormOkBs →
      L0C1BufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sb' →
      (L0C1ProbMem probPtr ps pb ⋆ L0C1StateMem stPtr st' sb' ⋆ R) m' →
      (ok = true →
        st0.curPos.toNat ≤ st'.curPos.toNat ∧ st'.curPos.toNat ≤ clenW.toNat ∧
        st'.curPos.toNat = st0.curPos.toNat + 1 + P.n ∧
        st'.tileCnt.toNat = st0.tileCnt.toNat + 1 ∧
        ∃ tileLeaves' : List (L0C1TileLeaf P.p),
          TileBufMatches P.n P.p st'.stride.toNat sb' st'.tileCnt.toNat tileLeaves' ∧
          L0C1PoolInv P lam0 st0.flags st0.cardK.toNat (f64ValRat st0.deltaMin) compId
            st0.poolM.toNat
            (decodePool P.p sb0.poolPHiWs sb0.poolBetaWs st0.poolLen.toNat) tolR
            (decodeL0C1Stack P.p st'.stride.toNat sb0.stackAssignBs sb0.stackMmWs st'.sp.toNat)
              tileLeaves' extra) →
      Q (ok, ()) m') :
    wp Γ Q X (bufLeafPostJoinSub certWPtr stPtr ps.n ps.p st0.cardK st0.stride topPtr
      (sb0.stackMmWs.getD (st0.sp.toNat - 1) 0#64) muB cutB k1B) mJ := by
  unfold bufLeafPostJoinSub
  have hStrGe : P.p ≤ bwenAlign8 P.p := by unfold bwenAlign8; omega
  let ndTop : L0C1Node P.p := decodeL0C1Node P.p (bwenAlign8 P.p) sb0.stackAssignBs sb0.stackMmWs
    (st0.sp.toNat - 1)
  -- Join after `(muB, cutB, k1B)`: check finite/bounds, copy `top` → `tile_assign[slot]` & `cert_w`
  -- → `tile_theta[slot]`, store scalars!
  sym => fsteps_nogrp; fstep; ftactic =>
    have hJeJoin : J () mJ := by
      apply hJ () mJ; sym => fsteps_nogrp; tactic =>
        exact hErrRet (st0.curPos + 1#64) _ (by framecalc)
    clear hJ
    sym => fsteps_nogrp; ftactic =>
      have hk1LeK : k1B.toNat ≤ st0.cardK.toNat := by omega
      have hmuF : f64IsFinite muB = true := (f64IsFinite_iff_expMask muB).mpr (by assumption)
      have hmuNN : 0 ≤ f64ValRat muB := (fcmpLeaf_ge_zero_iff hmuF).mp (by assumption)
      have hcutF : f64IsFinite cutB = true := (f64IsFinite_iff_expMask cutB).mpr (by assumption)
      let RtopRest : Mem 64 → Prop :=
        Shield (array (t := i8) st0.pStackAssign (sb0.stackAssignBs.take ((st0.sp.toNat - 1) *
          bwenAlign8 P.p)) ⋆
          array (t := i8) (st0.pStackAssign + BitVec.ofNat 64 ((st0.sp.toNat - 1) * bwenAlign8 P.p +
            bwenAlign8 P.p))
            (sb0.stackAssignBs.drop ((st0.sp.toNat - 1) * bwenAlign8 P.p + bwenAlign8 P.p)))
      let RdaRest : Mem 64 → Prop :=
        Shield (array (t := i8) st0.pTileAssign (sb0.tileAssignBs.take (st0.tileCnt.toNat *
          bwenAlign8 P.p)) ⋆
          array (t := i8) (st0.pTileAssign + BitVec.ofNat 64 (st0.tileCnt.toNat * bwenAlign8 P.p +
            bwenAlign8 P.p))
            (sb0.tileAssignBs.drop (st0.tileCnt.toNat * bwenAlign8 P.p + bwenAlign8 P.p)))
      let RdthRest : Mem 64 → Prop :=
        Shield (array64 st0.pTileTheta (sb0.tileThetaWs.take (st0.tileCnt.toNat * P.n)) ⋆
          array64 (st0.pTileTheta + BitVec.ofNat 64 (8 * (st0.tileCnt.toNat * P.n + P.n)))
            (sb0.tileThetaWs.drop (st0.tileCnt.toNat * P.n + P.n)))
      have hmSpl : (cell64 (stPtr + 120#64) st0.pTileTheta ⋆
        cell64 (stPtr + 264#64) (st0.curPos + 1#64) ⋆
          array (t := i8) (st0.pStackAssign + (st0.sp - 1#64) * st0.stride) topRow ⋆
          array (t := i8) (st0.pTileAssign + st0.tileCnt * st0.stride) daInit ⋆
          array64 (st0.pTileTheta + st0.tileCnt * ps.n * 8#64) dthInit ⋆
          bufCopySh probPtr stPtr ps st0 sb0 RprobSh RtopRest RdaRest RdthRest RsbSh ⋆ R) mJ := by
        have hmJ' := hmJ
        rw [hTopSplit, hDaSplit, hDthSplit] at hmJ'
        unfold bufCopySh; dsimp only [RtopRest, RdaRest, RdthRest]; unfold Shield
        exact sep_cast hmJ' (by ac_rfl)
      clear hmJ
      -- Copy `j < p`: `da[j] = top[j]`!
      have h8eq_b : (8#64 : BitVec 64) = 8 := rfl
      try rw [h8eq_b]
      generalize hdaPtr : st0.pTileAssign + st0.tileCnt * st0.stride = daPtr
      generalize hdthPtr : st0.pTileTheta + st0.tileCnt * ps.n * 8 = dthPtr
      have hdthPtr' : st0.pTileTheta + st0.tileCnt * ps.n * 8#64 = dthPtr := hdthPtr
      rw [htopPtr', hdaPtr, hdthPtr'] at hmSpl
      refine wp_loop_inv (ts := [i64])
        (fun (jBV, ()) m1 =>
          ∃ da1 : List (BitVec 8),
            (cell64 (stPtr + 120#64) st0.pTileTheta ⋆ cell64 (stPtr + 264#64) (st0.curPos + 1#64) ⋆
              array (t := i8) topPtr topRow ⋆ array (t := i8) daPtr da1 ⋆
              array64 dthPtr dthInit ⋆
              bufCopySh probPtr stPtr ps st0 sb0 RprobSh RtopRest RdaRest RdthRest RsbSh ⋆ R) m1 ∧
            da1.length = bwenAlign8 P.p ∧ jBV.toNat ≤ P.p ∧
            ∀ k : Fin P.p, k.val < jBV.toNat → da1.getD k.val 0#8 = ndTop.raw k)
        (fun (jBV, ()) _ => P.p - jBV.toNat)
        (fun J1 hJ1 => by sym => fsteps; tactic => exact ⟨daInit, hmSpl, hdaL, by omega, fun _ h =>
          by omega⟩)
        (fun J1 (jBV, ()) m1 ⟨da1, hm1, hda1L, hjLe1, hdaCopy⟩ ih1 => ?_)
      by_cases hjDone1 : P.p ≤ jBV.toNat
      · -- Exit `da` copy → copy `i < n`: `dth[i] = cert_w[cur_pos + i]`!
        have hdaAll : ∀ k : Fin P.p, da1.getD k.val 0#8 = ndTop.raw k := fun k =>
          hdaCopy k (by omega)
        sym =>
          fsteps_nogrp
          ftactic =>
            refine wp_loop_inv (ts := [i64])
              (fun (iBV, ()) m2 =>
                ∃ dth2 : List (BitVec 64),
                  (cell64 (stPtr + 120#64) st0.pTileTheta ⋆
                    cell64 (stPtr + 264#64) (st0.curPos + 1#64) ⋆
                    array (t := i8) topPtr topRow ⋆ array (t := i8) daPtr da1 ⋆
                    array64 dthPtr dth2 ⋆
                    bufCopySh probPtr stPtr ps st0 sb0 RprobSh RtopRest RdaRest RdthRest RsbSh ⋆
                      R) m2 ∧
                  dth2.length = P.n ∧ iBV.toNat ≤ P.n)
              (fun (iBV, ()) _ => P.n - iBV.toNat)
              (fun J2 hJ2 => by sym => fsteps; tactic => exact ⟨dthInit, hm1, hdthL, by omega⟩)
              (fun J2 (iBV, ()) m2 ⟨dth2, hm2, hdth2L, hiLe2⟩ ih2 => ?_)
            have hCert2 : ∃ Rw, (array64 certWPtr certWs ⋆ Rw) m2 := by
              let P2 : Mem 64 → Prop :=
                cell64 (stPtr + 120#64) st0.pTileTheta ⋆
                  cell64 (stPtr + 264#64) (st0.curPos + 1#64) ⋆
                array (t := i8) topPtr topRow ⋆ array (t := i8) daPtr da1 ⋆ array64 dthPtr dth2 ⋆
                bufCopySh probPtr stPtr ps st0 sb0 RprobSh RtopRest RdaRest RdthRest RsbSh
              have h : (R ⋆ P2) m2 := by dsimp only [P2]; exact sep_cast hm2 (by ac_rfl)
              rcases sep_iff.mp h with ⟨mA, mB, rfl, hdisj, hR, hP⟩
              obtain ⟨Rw, hRw⟩ := hCertRo mA hR
              exact ⟨Rw ⋆ P2, (by
                have h' := sep_iff.mpr ⟨mA, mB, rfl, hdisj, hRw, hP⟩
                exact sep_cast h' (by ac_rfl))⟩
            obtain ⟨Rw2, hRw2⟩ := hCert2
            by_cases hiDone2 : P.n ≤ iBV.toNat
            · have hm2Full : (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos,
                ps.pLamNeg,
                    ps.pRho, ps.pLo, ps.pHi] ⋆ RprobSh ⋆
                  bufStCells stPtr st0 st0.cert.err_code st0.sp st0.tileCnt (st0.curPos + 1#64) ⋆
                  array64 st0.pPoolPHi sb0.poolPHiWs ⋆ array64 st0.pPoolBeta sb0.poolBetaWs ⋆
                  array (t := i8) topPtr topRow ⋆ RtopRest ⋆
                  array64 st0.pStackMm sb0.stackMmWs ⋆
                  array (t := i8) daPtr da1 ⋆ RdaRest ⋆
                  array64 dthPtr dth2 ⋆ RdthRest ⋆
                  array64 st0.pTileF64 sb0.tileF64Ws ⋆ array64 st0.pTileU64 sb0.tileU64Ws ⋆ RsbSh ⋆
                    R) m2 := by
                unfold bufCopySh Shield at hm2; dsimp only [bufStCells];
                exact sep_cast hm2 (by ac_rfl)
              clear hm2 hRw2
              sym =>
                fsteps_nogrp
                tactic =>
                  have hRejDa := array_i8_row_rejoin (base := st0.pTileAssign) (rBV :=
                    st0.tileCnt) (sBV := st0.stride)
                    hTaL hda1L htcLt hStrEq hProdTile
                  let taFin := sb0.tileAssignBs.take (st0.tileCnt.toNat * bwenAlign8 P.p) ++
                    da1 ++ sb0.tileAssignBs.drop (st0.tileCnt.toNat * bwenAlign8 P.p +
                      bwenAlign8 P.p)
                  let thFin := sb0.tileThetaWs.take (st0.tileCnt.toNat * P.n) ++
                    dth2 ++ sb0.tileThetaWs.drop (st0.tileCnt.toNat * P.n + P.n)
                  have hthFinL : thFin.length = l0c1TileB * P.n := by
                    simp only [thFin, List.length_append, List.length_take, List.length_drop,
                      hdth2L, hThL]
                    have h1 : st0.tileCnt.toNat * P.n + P.n = (st0.tileCnt.toNat + 1) * P.n :=
                      (Nat.succ_mul _ _).symm
                    have h2 : (st0.tileCnt.toNat + 1) * P.n ≤ l0c1TileB * P.n :=
                      Nat.mul_le_mul_right P.n htcLt
                    omega
                  have hThRej : (array64 (st0.pTileTheta + st0.tileCnt * ps.n * 8#64) dth2 ⋆
                      (array64 st0.pTileTheta (sb0.tileThetaWs.take (st0.tileCnt.toNat * P.n)) ⋆
                       array64 (st0.pTileTheta + BitVec.ofNat 64 (8 * (st0.tileCnt.toNat * P.n +
                         P.n)))
                         (sb0.tileThetaWs.drop (st0.tileCnt.toNat * P.n + P.n)))) =
                      array64 st0.pTileTheta thFin := by
                    symm
                    have hsp := array64_row_split_16 (base := st0.pTileTheta) hthFinL htcLt hPn hnM
                    have h1 : (sb0.tileThetaWs.take (st0.tileCnt.toNat * P.n)).length =
                      st0.tileCnt.toNat * P.n := by
                      rw [List.length_take, hThL];
                      exact Nat.min_eq_left (Nat.mul_le_mul_right P.n (Nat.le_of_lt htcLt))
                    have htk : thFin.take (st0.tileCnt.toNat * P.n) =
                      sb0.tileThetaWs.take (st0.tileCnt.toNat * P.n) := by
                      dsimp only [thFin]; rw [List.append_assoc,
                        List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
                    have hmd : (thFin.drop (st0.tileCnt.toNat * P.n)).take P.n = dth2 := by
                      dsimp only [thFin]; rw [List.append_assoc,
                        List.drop_append_of_le_length (by omega), List.drop_of_length_le (by omega),
                        List.nil_append, List.take_append_of_le_length (by omega),
                          List.take_of_length_le (by omega)]
                    have hdr : thFin.drop (st0.tileCnt.toNat * P.n + P.n) =
                      sb0.tileThetaWs.drop (st0.tileCnt.toNat * P.n + P.n) := by
                      dsimp only [thFin]; rw [List.drop_append_of_le_length (by simp [h1, hdth2L]),
                        List.drop_of_length_le (by simp [h1, hdth2L]), List.nil_append]
                    rw [htk, hmd, hdr] at hsp; exact hsp
                  let tfFin := (sb0.tileF64Ws.set st0.tileCnt.toNat muB).set (16 +
                    st0.tileCnt.toNat) cutB
                  let tuFin := (sb0.tileU64Ws.set st0.tileCnt.toNat k1B).set (16 +
                    st0.tileCnt.toNat) ndTop.mm
                  let stFin : BwenL0C1StateStruct :=
                    { st0 with sp := st0.sp - 1#64, tileCnt := st0.tileCnt + 1#64,
                               curPos := st0.curPos + 1#64 + ps.n }
                  let sbFin : L0C1Bufs :=
                    { sb0 with tileAssignBs := taFin, tileThetaWs := thFin,
                               tileF64Ws := tfFin, tileU64Ws := tuFin }
                  have hLeafEx : ∃ kind : L0C1TileKind,
                      L0C1TileLeafValid st0.poolM.toNat st0.cardK.toNat
                        (decodePool P.p sb0.poolPHiWs sb0.poolBetaWs st0.poolLen.toNat)
                        ⟨ndTop, kind, f64ValRat cutB, f64ValRat muB, k1B.toNat⟩ := by
                    rcases hCutOk with ⟨hPF, hCE⟩ | ⟨hmm0, hDec, a, haLt, hCE, hCons⟩
                    · exact ⟨.dualPrune, hmuNN, hk1Eq, hk1LeK, hPF, by omega, hCE⟩
                    · exact ⟨.closeLeaf a, hmuNN, hk1Eq, hk1LeK, haLt, hmm0, hCE, hDec, hCons⟩
                  obtain ⟨kindNew, hLfValid⟩ := hLeafEx
                  let lfNew : L0C1TileLeaf P.p :=
                    ⟨ndTop, kindNew, f64ValRat cutB, f64ValRat muB, k1B.toNat⟩
                  refine hQ true stFin sbFin _ hPtSelf rfl rfl rfl
                    (by dsimp only [stFin]; rw [hspm1]; omega)
                    rfl rfl rfl rfl rfl rfl
                    (hMkWf taFin thFin tfFin tuFin hRejDa.1 hthFinL (by
                      simp [tfFin,
                      hTfL]) (by simp [tuFin, hTuL]))
                    (hPack _ _ _ _ _ _ _ _ _ (by
                      have hTopS : (array (t := i8) topPtr topRow ⋆ RtopRest) =
                          array (t := i8) st0.pStackAssign sb0.stackAssignBs := by
                        dsimp only [RtopRest]; unfold Shield; rw [← htopPtr', hTopSplit, sep_assoc]
                      have hDaS : (array (t := i8) daPtr da1 ⋆ RdaRest) =
                          array (t := i8) st0.pTileAssign taFin := by
                        dsimp only [RdaRest, taFin]; unfold Shield; rw [← hdaPtr, ← hRejDa.2.2]
                      have hDthS : (array64 dthPtr dth2 ⋆ RdthRest) =
                          array64 st0.pTileTheta thFin := by
                        dsimp only [RdthRest, thFin]; unfold Shield; rw [← hdthPtr', ← hThRej]
                      rw [← hTopS, ← hDaS, ← hDthS]
                      dsimp only [tfFin, tuFin, ndTop, decodeL0C1Node]
                      clear hm2Full; framecalc))
                    fun _ => ?_
                  refine ⟨by dsimp only [stFin]; rw [hcurN]; omega,
                    by dsimp only [stFin]; rw [hcurN]; omega,
                    by dsimp only [stFin]; exact hcurN,
                    by dsimp only [stFin]; exact htc1,
                    tileLeaves ++ [lfNew], ?_, ?_⟩
                  · -- `TileBufMatches` for `tileLeaves ++ [lfNew]`!
                    exact tileBufMatches_append_leaf (lfNew := lfNew) (thFin := thFin)
                      hStrEq htcLt htc1 hTfL hTuL hTileM hRejDa.2.1 hdaAll hmuF rfl hcutF rfl rfl
                  · -- `L0C1PoolInv` via `l0c1_poolInv_buffer_leaf`!
                    dsimp only [stFin, sbFin]; rw [hStrEq, hspm1]
                    exact l0c1_poolInv_buffer_leaf (lf := lfNew) hInv0 rfl hLfValid
            · have hiLt : iBV.toNat < P.n := by omega
              have hi1 := bv64_add1_toNat iBV (by unfold bwenMaxDim at hnM; omega)
              sym =>
                fsteps_nogrp
                · tactic => rw [hi1]; omega
                · tactic =>
                    rename_i pk hpk _ hmPost
                    exact ⟨pk, sep_cast hmPost (by ac_rfl),
                      (by rw [hpk, List.length_set, hdth2L]), (by rw [hi1]; omega)⟩
      · have hjLt : jBV.toNat < P.p := by omega
        have hj1 := bv64_add1_toNat jBV (by unfold l0c1MaxP at hpM; omega)
        sym =>
          fsteps_nogrp
          · tactic => rw [hj1]; omega
          · tactic =>
              rename_i pk hpk _ hmPost
              let v := topRow[jBV.toNat]'(by omega)
              refine ⟨pk, by exact sep_cast hmPost (by ac_rfl), by rw [hpk, List.length_set, hda1L],
                by rw [hj1]; omega, fun k hk => ?_⟩
              rw [hj1] at hk; rw [hpk]; rw [list_set_getD_eq _ _ _ _ _ (by omega)]
              by_cases hkj : k.val = jBV.toNat
              · simp only [hkj, ↓reduceIte]
                rw [getElem_eq_getD topRow 0#8 (by omega) hkj.symm]; exact hTopEq k
              · simp only [hkj, ↓reduceIte]; exact hdaCopy k (by omega)

private theorem buf_tag9_pack {A B C D E F G H I J K L M N : Mem 64 → Prop} :
    (A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ (F ⋆ G) ⋆ H ⋆ I ⋆ J ⋆ K ⋆ L ⋆ M ⋆ N) =
    (F ⋆ (A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ G ⋆ H ⋆ I ⋆ J ⋆ K ⋆ L ⋆ M ⋆ N)) := by ac_rfl

private theorem l0c1_step_buffer_tag9_wp (Γ : Env)
    (probPtr certWPtr clenW stPtr : BitVec 64) (mem : Mem 64) (Q : Post [.bool]) (X : XPost)
    (hpre : l0c1StepBufferLeafSpec (probPtr, certWPtr, clenW, 9#64, stPtr, ()) mem Q X) :
    Func.wp Γ l0c1_step_buffer_leaf_body (probPtr, certWPtr, clenW, 9#64, stPtr, ()) mem Q X := by
  rcases hpre with
    ⟨ps, pb, P, lam0, compId, certWs, st0, sb0, tileLeaves, tol, extra, R, hm, hCertRo, _hTag, hVal,
     hclenEq, hclen58, hcurLe, hsbWf, hStrEq, hspLe, hmdLe, hKLe, hM1, hMM, hplenLe, hPoolFin,
     hTileM, hInv0, hQ⟩
  unfold Func.wp l0c1_step_buffer_leaf_body
  let pool := decodePool P.p sb0.poolPHiWs sb0.poolBetaWs st0.poolLen.toNat
  have hPn := hVal.hn; have hPp := hVal.hp; have hnM := hVal.hnM; have hpM := hVal.hpM
  have hn1M : P.n ≤ 1048576 := by unfold bwenMaxDim at hnM; exact hnM
  have hp16k : P.p ≤ 16384 := by unfold l0c1MaxP at hpM; exact hpM
  have hM64 : st0.poolM.toNat ≤ 64 := by unfold l0c1MaxM at hMM; exact hMM
  have hPtSelf : L0C1PtEq st0 st0 := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hStrGe : P.p ≤ bwenAlign8 P.p := by unfold bwenAlign8; omega
  have hProdStack : st0.maxDepth.toNat * bwenAlign8 P.p < 2 ^ 40 := by
    have h1 : bwenAlign8 P.p ≤ 16392 := by unfold bwenAlign8 l0c1MaxP at *; omega
    have h2 : st0.maxDepth.toNat ≤ 16386 := by unfold l0c1MaxP at hpM; omega
    have := Nat.mul_le_mul h2 h1; omega
  have hProdTile : l0c1TileB * bwenAlign8 P.p < 2 ^ 40 := by
    unfold l0c1TileB bwenAlign8 l0c1MaxP at *; omega
  have hSaL : sb0.stackAssignBs.length = st0.maxDepth.toNat * bwenAlign8 P.p := hsbWf.2.2.2.2.2.1
  have hTaL : sb0.tileAssignBs.length = l0c1TileB * bwenAlign8 P.p := hsbWf.2.2.2.2.2.2.2.1
  have hThL : sb0.tileThetaWs.length = l0c1TileB * P.n := hsbWf.2.2.2.2.2.2.2.2.1
  have hTfL : sb0.tileF64Ws.length = 128 := hsbWf.2.2.2.2.2.2.2.2.2.1
  have hTuL : sb0.tileU64Ws.length = 32 := hsbWf.2.2.2.2.2.2.2.2.2.2.1
  have hMmL : sb0.stackMmWs.length = st0.maxDepth.toNat := hsbWf.2.2.2.2.2.2.1
  have hPhiL : sb0.poolPHiWs.length = st0.poolM.toNat := hsbWf.1
  have hBetaL : sb0.poolBetaWs.length = st0.poolM.toNat * P.p := hsbWf.2.1
  let RprobSh : Mem 64 → Prop :=
    Shield (array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆ array64 ps.pLamPos pb.lpWs ⋆
      array64 ps.pLamNeg pb.lnWs ⋆ array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆
      array64 ps.pHi pb.hiWs)
  let RsbSh : Mem 64 → Prop :=
    Shield (array64 st0.pWork2n sb0.w2nWs ⋆ array64 st0.pColNormHi sb0.colNormHiWs ⋆
      array (t := i8) st0.pColNormOk sb0.colNormOkBs ⋆
      array64 st0.pTileClG sb0.tileClGWs ⋆ array64 st0.pTileMpMax sb0.tileMpMaxWs ⋆
      array64 st0.pTileMpCnt sb0.tileMpCntWs ⋆ array64 st0.pCjBuf sb0.cjWs ⋆
      array64 st0.pTmpBeta sb0.tmpBetaWs)
  have hPack : ∀ (errC sp' tc' curP' : BitVec 64) (ta' : List (BitVec 8))
      (th' tf' tu' : List (BitVec 64)) (m' : Mem 64),
      (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
          ps.pRho, ps.pLo, ps.pHi] ⋆ RprobSh ⋆
        bufStCells stPtr st0 errC sp' tc' curP' ⋆
        array64 st0.pPoolPHi sb0.poolPHiWs ⋆ array64 st0.pPoolBeta sb0.poolBetaWs ⋆
        array (t := i8) st0.pStackAssign sb0.stackAssignBs ⋆ array64 st0.pStackMm sb0.stackMmWs ⋆
        array (t := i8) st0.pTileAssign ta' ⋆ array64 st0.pTileTheta th' ⋆
        array64 st0.pTileF64 tf' ⋆ array64 st0.pTileU64 tu' ⋆ RsbSh ⋆ R) m' →
      (L0C1ProbMem probPtr ps pb ⋆
        L0C1StateMem stPtr
          { st0 with cert :=
            { st0.cert with err_code := errC }, sp := sp', tileCnt := tc', curPos := curP' }
          { sb0 with tileAssignBs := ta', tileThetaWs := th', tileF64Ws := tf', tileU64Ws := tu' } ⋆
            R) m' := by
    intro errC sp' tc' curP' ta' th' tf' tu' m' hm'
    unfold L0C1ProbMem BwenL0C1ProbMem BwenL0C1ProbStruct.toWords L0C1StateMem
    rw [← l0c1StMem_join_buf stPtr st0 errC sp' tc' curP']
    dsimp only [RprobSh, RsbSh] at hm'; unfold Shield at hm'; exact sep_cast hm' (by ac_rfl)
  have hMkWf : ∀ (ta' : List (BitVec 8)) (th' tf' tu' : List (BitVec 64)),
      ta'.length = l0c1TileB * bwenAlign8 P.p → th'.length = l0c1TileB * P.n →
      tf'.length = 128 → tu'.length = 32 →
      L0C1BufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat
        { sb0 with tileAssignBs := ta', tileThetaWs := th', tileF64Ws := tf', tileU64Ws := tu' } :=
    fun ta' th' tf' tu' h1 h2 h3 h4 =>
      ⟨hsbWf.1, hsbWf.2.1, hsbWf.2.2.1, hsbWf.2.2.2.1, hsbWf.2.2.2.2.1,
       hsbWf.2.2.2.2.2.1, hsbWf.2.2.2.2.2.2.1, h1, h2, h3, h4,
       hsbWf.2.2.2.2.2.2.2.2.2.2.2.1, hsbWf.2.2.2.2.2.2.2.2.2.2.2.2.1,
       hsbWf.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hsbWf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
       hsbWf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
  have hErrRet : ∀ (curP' : BitVec 64) (m' : Mem 64),
      (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
          ps.pRho, ps.pLo, ps.pHi] ⋆ RprobSh ⋆
        bufStCells stPtr st0 8#64 st0.sp st0.tileCnt curP' ⋆
        array64 st0.pPoolPHi sb0.poolPHiWs ⋆ array64 st0.pPoolBeta sb0.poolBetaWs ⋆
        array (t := i8) st0.pStackAssign sb0.stackAssignBs ⋆ array64 st0.pStackMm sb0.stackMmWs ⋆
        array (t := i8) st0.pTileAssign sb0.tileAssignBs ⋆ array64 st0.pTileTheta sb0.tileThetaWs ⋆
        array64 st0.pTileF64 sb0.tileF64Ws ⋆ array64 st0.pTileU64 sb0.tileU64Ws ⋆ RsbSh ⋆ R) m' →
      Q (false, ()) m' := by
    intro curP' m' hm'
    exact hQ false { st0 with cert := { st0.cert with err_code := 8#64 }, curPos := curP' } sb0 m'
      hPtSelf rfl rfl rfl hspLe rfl rfl rfl rfl rfl rfl hsbWf
      (hPack 8#64 st0.sp st0.tileCnt curP' sb0.tileAssignBs sb0.tileThetaWs sb0.tileF64Ws
        sb0.tileU64Ws m' hm')
      (fun h => nomatch h)
  have hCertM : ∃ Rw, (array64 certWPtr certWs ⋆ Rw) mem := by
    have h : (R ⋆ (L0C1ProbMem probPtr ps pb ⋆ L0C1StateMem stPtr st0 sb0)) mem :=
      sep_cast hm (by ac_rfl)
    rcases sep_iff.mp h with ⟨m1, m2, rfl, hdisj, hR, hP⟩
    obtain ⟨Rw, hRw⟩ := hCertRo m1 hR
    exact ⟨Rw ⋆ (L0C1ProbMem probPtr ps pb ⋆ L0C1StateMem stPtr st0 sb0),
      sep_cast (sep_iff.mpr ⟨m1, m2, rfl, hdisj, hRw, hP⟩) (by ac_rfl)⟩
  obtain ⟨Rw0, hRw0⟩ := hCertM
  have hmU : (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
        ps.pRho, ps.pLo, ps.pHi] ⋆ RprobSh ⋆
      bufStCells stPtr st0 st0.cert.err_code st0.sp st0.tileCnt st0.curPos ⋆
      array64 st0.pPoolPHi sb0.poolPHiWs ⋆ array64 st0.pPoolBeta sb0.poolBetaWs ⋆
      array (t := i8) st0.pStackAssign sb0.stackAssignBs ⋆ array64 st0.pStackMm sb0.stackMmWs ⋆
      array (t := i8) st0.pTileAssign sb0.tileAssignBs ⋆ array64 st0.pTileTheta sb0.tileThetaWs ⋆
      array64 st0.pTileF64 sb0.tileF64Ws ⋆ array64 st0.pTileU64 sb0.tileU64Ws ⋆ RsbSh ⋆ R) mem := by
    unfold L0C1ProbMem BwenL0C1ProbMem BwenL0C1ProbStruct.toWords L0C1StateMem at hm
    rw [l0c1StMem_split_buf] at hm; dsimp only [RprobSh, RsbSh]; unfold Shield;
    exact sep_cast hm (by ac_rfl)
  clear hm
  have h0BV : ((0 : BitVec 64)).toNat = 0 := rfl
  have h16BV : ((16 : BitVec 64)).toNat = 16 := rfl
  have hcur1 : (st0.curPos + 1#64).toNat = st0.curPos.toNat + 1 :=
    bv64_add1_toNat st0.curPos (by omega)
  have hcurN : (st0.curPos + 1#64 + ps.n).toNat = st0.curPos.toNat + 1 + P.n := by
    rw [BitVec.toNat_add, hcur1, hPn]; exact Nat.mod_eq_of_lt (by unfold bwenMaxDim at hnM; omega)
  by_cases hG : st0.sp.toNat = 0 ∨ 16 ≤ st0.tileCnt.toNat ∨ clenW.toNat < st0.curPos.toNat + 1 + P.n
  · sym => fsteps_nogrp; fstep; ftactic =>
      have hJe : J () mem := by
        apply hJ () mem; sym => fsteps_nogrp; tactic =>
          exact hErrRet st0.curPos _ (by exact sep_cast (by assumption) (by ac_rfl))
      clear hJ; sym => fsteps_nogrp
  have hspPos : 0 < st0.sp.toNat := by omega
  have htcLt16 : st0.tileCnt.toNat < 16 := by omega
  have htcLt : st0.tileCnt.toNat < l0c1TileB := htcLt16
  have hcurFit : st0.curPos.toNat + 1 + P.n ≤ certWs.length := by omega
  have hspm1 : (st0.sp - 1#64).toNat = st0.sp.toNat - 1 := by
    rw [BitVec.toNat_sub]; have : (1#64 : BitVec 64).toNat = 1 := rfl; omega
  have htc1 : (st0.tileCnt + 1#64).toNat = st0.tileCnt.toNat + 1 :=
    bv64_add1_toNat st0.tileCnt (by unfold l0c1TileB at *; omega)
  let ndTop : L0C1Node P.p := decodeL0C1Node P.p (bwenAlign8 P.p) sb0.stackAssignBs sb0.stackMmWs
    (st0.sp.toNat - 1)
  let restStack : List (L0C1Node P.p) := decodeL0C1Stack P.p (bwenAlign8 P.p) sb0.stackAssignBs
    sb0.stackMmWs (st0.sp.toNat - 1)
  have hStackDecomp : decodeL0C1Stack P.p st0.stride.toNat sb0.stackAssignBs sb0.stackMmWs
    st0.sp.toNat =
      ndTop :: restStack := by
    rw [hStrEq, show st0.sp.toNat = (st0.sp.toNat - 1) + 1 by omega]; rfl
  rw [hStackDecomp] at hInv0
  -- Split `top` from `stack_assign`, `da` from `tile_assign`, `dth` from `tile_theta`!
  have hTopSplit := array_i8_row_split (base := st0.pStackAssign) (rBV := st0.sp - 1#64) (sBV :=
    st0.stride)
    hSaL (by rw [hspm1]; omega) hStrEq hProdStack
  let topRow := (sb0.stackAssignBs.drop ((st0.sp.toNat - 1) * bwenAlign8 P.p)).take (bwenAlign8 P.p)
  have htopRowL : topRow.length = bwenAlign8 P.p := i8_row_take_len hSaL (by omega)
  have hTopEq : ∀ k : Fin P.p, topRow.getD k.val 0#8 = ndTop.raw k := fun k => by
    dsimp only [topRow]; exact i8_row_take_getD (by omega)
  have hDaSplit := array_i8_row_split (base := st0.pTileAssign) (rBV := st0.tileCnt) (sBV :=
    st0.stride)
    hTaL htcLt hStrEq hProdTile
  let daInit := (sb0.tileAssignBs.drop (st0.tileCnt.toNat * bwenAlign8 P.p)).take (bwenAlign8 P.p)
  have hdaL : daInit.length = bwenAlign8 P.p := i8_row_take_len hTaL htcLt
  have hDthSplit := array64_row_split_16 (base := st0.pTileTheta) hThL htcLt hPn hnM
  let dthInit := (sb0.tileThetaWs.drop (st0.tileCnt.toNat * P.n)).take P.n
  have hdthL : dthInit.length = P.n := by
    simp only [dthInit, List.length_take, List.length_drop, hThL]
    have h1 : st0.tileCnt.toNat * P.n + P.n = (st0.tileCnt.toNat + 1) * P.n :=
      (Nat.succ_mul _ _).symm
    have h2 : (st0.tileCnt.toNat + 1) * P.n ≤ l0c1TileB * P.n := Nat.mul_le_mul_right P.n htcLt
    omega
  -- Step past guard, load `top, mm, w_arg`, advance `cur_pos += 1`, join `(mu, cut, k1)`!
  sym => fsteps_nogrp; fstep; ftactic =>
    have hJe : J () mem := by
      apply hJ () mem; sym => fsteps_nogrp; tactic =>
        exact hErrRet st0.curPos _ (by exact sep_cast (by assumption) (by ac_rfl))
    clear hJ
    sym => fsteps_nogrp; ftactic =>
      refine wp_join_group_eb (ts := [f64, f64, i64])
        (fun (muB, cutB, k1B, ()) mJ =>
          (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
              ps.pRho, ps.pLo, ps.pHi] ⋆ RprobSh ⋆
            bufStCells stPtr st0 st0.cert.err_code st0.sp st0.tileCnt (st0.curPos + 1#64) ⋆
            array64 st0.pPoolPHi sb0.poolPHiWs ⋆ array64 st0.pPoolBeta sb0.poolBetaWs ⋆
            array (t := i8) st0.pStackAssign sb0.stackAssignBs ⋆
              array64 st0.pStackMm sb0.stackMmWs ⋆
            array (t := i8) st0.pTileAssign sb0.tileAssignBs ⋆
              array64 st0.pTileTheta sb0.tileThetaWs ⋆
            array64 st0.pTileF64 sb0.tileF64Ws ⋆ array64 st0.pTileU64 sb0.tileU64Ws ⋆ RsbSh ⋆
              R) mJ ∧
          k1B.toNat = finCount (fun j : Fin P.p => ndTop.raw j == 2#8) ∧
          ((pool.len = st0.poolM.toNat ∧ f64ValRat cutB = pool.pHi (st0.poolM.toNat - 1)) ∨
           (ndTop.mm = 0#64 ∧ (∀ j : Fin P.p, ndTop.raw j = 1#8 ∨ ndTop.raw j = 2#8) ∧
            ∃ a < pool.len, f64ValRat cutB = pool.pHi a ∧ L0C1NodeConsistent ndTop (pool.beta a))))
        (fun Jb hJb => ?_)
        (fun _ (muB, cutB, k1B, ()) mJ ⟨hmJ, hk1Eq, hCutOk⟩ => ?_)
      · -- Branches `tag == 9` (`DUAL_PRUNE`) vs `tag == 10` (`CLOSE_LEAF`)!
        sym =>
          fsteps_nogrp
          · tactic =>
              exact hErrRet (st0.curPos +
                1#64) _ (by exact sep_cast (by assumption) (by ac_rfl))
          · ftactic =>
              have hPoolFull : pool.len = st0.poolM.toNat := by
                have h : st0.poolLen = st0.poolM := by assumption
                simp only [pool, decodePool, TopMPool.len, List.length_map, List.length_range]
                exact congrArg BitVec.toNat h
              let RtopRest : Mem 64 → Prop :=
                Shield (array (t := i8) st0.pStackAssign (sb0.stackAssignBs.take ((st0.sp.toNat -
                  1) * bwenAlign8 P.p)) ⋆
                  array (t := i8) (st0.pStackAssign + BitVec.ofNat 64 ((st0.sp.toNat - 1) *
                    bwenAlign8 P.p + bwenAlign8 P.p))
                    (sb0.stackAssignBs.drop ((st0.sp.toNat - 1) * bwenAlign8 P.p + bwenAlign8 P.p)))
              refine wp_with_mem fun m9 hm9 => ?_
              have hm9Full : (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos,
                ps.pLamNeg,
                    ps.pRho, ps.pLo, ps.pHi] ⋆ RprobSh ⋆
                  bufStCells stPtr st0 st0.cert.err_code st0.sp st0.tileCnt (st0.curPos + 1#64) ⋆
                  array64 st0.pPoolPHi sb0.poolPHiWs ⋆ array64 st0.pPoolBeta sb0.poolBetaWs ⋆
                  array (t := i8) st0.pStackAssign sb0.stackAssignBs ⋆
                  array64 st0.pStackMm sb0.stackMmWs ⋆
                  array (t := i8) st0.pTileAssign sb0.tileAssignBs ⋆
                    array64 st0.pTileTheta sb0.tileThetaWs ⋆
                  array64 st0.pTileF64 sb0.tileF64Ws ⋆ array64 st0.pTileU64 sb0.tileU64Ws ⋆ RsbSh ⋆
                    R) m9 := by
                rw [hm9]; clear hm9; dsimp only [bufStCells];
                exact sep_cast (by assumption) (by ac_rfl)
              have hmTopOnly : (array (t := i8) (st0.pStackAssign + (st0.sp - 1#64) *
                st0.stride) topRow ⋆
                  bufTag9Sh probPtr stPtr ps st0 sb0 RprobSh RtopRest RsbSh R) m9 := by
                have h := hm9Full; rw [hTopSplit, hspm1] at h
                unfold bufTag9Sh; dsimp only [RtopRest, topRow] at h ⊢; unfold Shield
                exact buf_tag9_pack ▸ h
              have hRej9 : Unit → (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY,
                ps.pLamPos, ps.pLamNeg,
                    ps.pRho, ps.pLo, ps.pHi] ⋆ RprobSh ⋆
                  bufStCells stPtr st0 st0.cert.err_code st0.sp st0.tileCnt (st0.curPos + 1#64) ⋆
                  array64 st0.pPoolPHi sb0.poolPHiWs ⋆ array64 st0.pPoolBeta sb0.poolBetaWs ⋆
                  array (t := i8) st0.pStackAssign sb0.stackAssignBs ⋆
                  array64 st0.pStackMm sb0.stackMmWs ⋆
                  array (t := i8) st0.pTileAssign sb0.tileAssignBs ⋆
                    array64 st0.pTileTheta sb0.tileThetaWs ⋆
                  array64 st0.pTileF64 sb0.tileF64Ws ⋆ array64 st0.pTileU64 sb0.tileU64Ws ⋆ RsbSh ⋆
                    R) m9 := fun _ => hm9Full
              clear hm9Full hm9 hTopSplit hDaSplit hDthSplit
              refine wp_loop_inv_same (m := m9) (ts := [i64, i64])
                (fun (k1, jBV, ()) => jBV.toNat ≤ P.p ∧
                  k1.toNat = finCount (fun k : Fin P.p =>
                    decide (k.val < jBV.toNat) && (ndTop.raw k == 2#8)))
                (fun (_, jBV, ()) => P.p - jBV.toNat)
                (fun J1 hJ1 => by sym => fsteps; all_goals tactic =>
                  first | exact ⟨by rw [h0BV]; omega, by rw [h0BV,
                    finCount_lt_zero']⟩ | (rw [h0BV]; omega) | rw [h0BV, finCount_lt_zero'])
                (fun J1 (k1, jBV, ()) ⟨hjLe, hk1E⟩ ih1 => ?_)
              by_cases hjDone : P.p ≤ jBV.toNat
              · have hm9Exit := hRej9 ()
                clear hmTopOnly
                sym =>
                  fsteps_nogrp
                  tactic =>
                    refine ⟨hm9Exit,
                      by rw [show jBV.toNat = P.p by omega, finCount_lt_full] at hk1E; exact hk1E,
                      Or.inl ⟨hPoolFull, ?_⟩⟩
                    have hge : sb0.poolPHiWs[st0.poolM.toNat - 1]'(by rw [hsbWf.1]; omega) =
                        sb0.poolPHiWs.getD (st0.poolM.toNat - 1) 0#64 :=
                      getElem_eq_getD sb0.poolPHiWs 0#64 (by rw [hsbWf.1]; omega) rfl
                    have hplEqM : st0.poolLen.toNat = st0.poolM.toNat := by
                      dsimp only [pool, decodePool, TopMPool.len] at hPoolFull; simp at hPoolFull;
                      exact hPoolFull
                    rw [hge]; unfold pool decodePool TopMPool.pHi
                    simp [List.getD_eq_getElem?_getD, hplEqM,
                      show st0.poolM.toNat - 1 < st0.poolM.toNat by omega, decodePoolEntry]
              · clear hRej9 hPack hMkWf hErrRet hQ hInv0 hTileM hVal hCertRo hRw0 hStackDecomp
                have hjLt : jBV.toNat < P.p := by omega
                have hj1 := bv64_add1_toNat jBV (by omega)
                let jF : Fin P.p := ⟨jBV.toNat, hjLt⟩
                have hk1B : k1.toNat ≤ P.p := by rw [hk1E]; exact finCount_le_card _
                have hk1Inc : (k1 + 1).toNat = k1.toNat + 1 := bv64_add1_toNat k1 (by omega)
                sym =>
                  fsteps
                  all_goals tactic =>
                    first
                    | (rw [hj1]; omega)
                    | (have hs2 : ndTop.raw jF = 2#8 := by
                         rw [← hTopEq jF, ← getElem_eq_getD topRow 0#8 (by omega) rfl]
                         have h1 : BitVec.setWidth 32 (topRow[jBV.toNat]'(by omega)) = 2 := by
                           assumption
                         exact bv8_eq_of_setWidth32_eq (b := 2#8) h1
                       exact ⟨by rw [hj1]; omega, (by
                         rw [hj1, hk1Inc, finCount_lt_step_eq hjLt, hk1E]; simp [jF, hs2])⟩)
                    | (have hne2 : ndTop.raw jF ≠ 2#8 := by
                         rw [← hTopEq jF, ← getElem_eq_getD topRow 0#8 (by omega) rfl]
                         have h1 : BitVec.setWidth 32 (topRow[jBV.toNat]'(by omega)) ≠ 2 := by
                           assumption
                         exact bv8_ne_of_setWidth32_ne (b := 2#8) h1
                       exact ⟨by rw [hj1]; omega, (by
                         rw [hj1, finCount_lt_step_eq hjLt, hk1E]; simp [jF, hne2])⟩)
      have hmmGet : sb0.stackMmWs[st0.sp.toNat -
        1]'(hMmL ▸ Nat.lt_of_lt_of_le (Nat.sub_lt hspPos Nat.one_pos) hspLe) =
          sb0.stackMmWs.getD (st0.sp.toNat - 1) 0#64 :=
        getElem_eq_getD sb0.stackMmWs 0#64 (hMmL ▸ Nat.lt_of_lt_of_le (Nat.sub_lt hspPos
          Nat.one_pos) hspLe) rfl
      rw [hmmGet]
      have hQPost : ∀ (ok : Bool) (st' : BwenL0C1StateStruct) (sb' : L0C1Bufs) (m' : Mem 64),
          L0C1PtEq st' st0 →
          st'.poolLen = st0.poolLen → st'.leavesChecked = st0.leavesChecked →
            st'.minDLo = st0.minDLo →
          st'.sp.toNat ≤ st0.maxDepth.toNat →
          sb'.poolPHiWs = sb0.poolPHiWs → sb'.poolBetaWs = sb0.poolBetaWs →
          sb'.stackAssignBs = sb0.stackAssignBs → sb'.stackMmWs = sb0.stackMmWs →
          sb'.colNormHiWs = sb0.colNormHiWs → sb'.colNormOkBs = sb0.colNormOkBs →
          L0C1BufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sb' →
          (L0C1ProbMem probPtr ps pb ⋆ L0C1StateMem stPtr st' sb' ⋆ R) m' →
          (ok = true →
            st0.curPos.toNat ≤ st'.curPos.toNat ∧ st'.curPos.toNat ≤ clenW.toNat ∧
            st'.curPos.toNat = st0.curPos.toNat + 1 + P.n ∧
            st'.tileCnt.toNat = st0.tileCnt.toNat + 1 ∧
            ∃ tileLeaves' : List (L0C1TileLeaf P.p),
              TileBufMatches P.n P.p st'.stride.toNat sb' st'.tileCnt.toNat tileLeaves' ∧
              L0C1PoolInv P lam0 st0.flags st0.cardK.toNat (f64ValRat st0.deltaMin) compId
                st0.poolM.toNat
                (decodePool P.p sb0.poolPHiWs sb0.poolBetaWs st0.poolLen.toNat) tol
                (decodeL0C1Stack P.p st'.stride.toNat sb0.stackAssignBs sb0.stackMmWs st'.sp.toNat)
                  tileLeaves' extra) →
          Q (ok, ()) m' := by
        intro ok st' sb' m' hpt h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 hwf hm' hok
        refine hQ ok st' sb' m' hpt h1 h2 h3 h4 h5 h6 h9 h10 h7 h8 hwf hm' fun ht => ?_
        obtain ⟨c1, c2, cEq, c3, tl', htm, hinv⟩ := hok ht
        refine ⟨c1, c2, by simp [l0c1OpBodyWords, cEq]; omega, c3, tl', htm, ?_⟩
        dsimp only; rw [h1, h5, h6, h7, h8]; exact hinv
      have hPost9 := buf_leaf_post_join_wp (Γ := Γ) (X := X) (muB := muB)
        (topPtr := st0.pStackAssign + (st0.sp - 1) * st0.stride)
        hCertRo hPn hPp hnM hpM hStrEq hSaL hMmL hTaL hThL hTfL hTuL
        hsbWf hclenEq hM1 hspPos hspLe hspm1 htcLt htcLt16 htc1 hcur1 hcurN (by omega) hProdTile
          h0BV
        hPtSelf rfl rfl rfl rfl htopRowL hdaL hdthL (by rw [hTopSplit, hspm1]; ac_rfl)
        (by rw [hDaSplit]; ac_rfl) (by rw [hDthSplit]; ac_rfl) hTopEq hTileM hInv0
        hmJ hk1Eq hCutOk hPack hMkWf hErrRet hQPost
      exact hPost9


private c0_subexpr! bufTag10Loop1Sub from l0c1_step_buffer_leaf_body at
  [to_group 1, entry, to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF,
   to_group 1, entry, to_jnz 1, jnzF,
   to_group 1, entry, to_jnz 1, jnzF, to_jnz 1, jnzF,
   to_loop 1]

private c0_subexpr! bufTag10Loop2Sub from l0c1_step_buffer_leaf_body at
  [to_group 1, entry, to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF,
   to_group 1, entry, to_jnz 1, jnzF,
   to_group 1, entry, to_jnz 1, jnzF, to_jnz 1, jnzF,
   to_loop 2]

private theorem buf_tag10_loop2_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {Jb : Cont [f64, f64, i64]}
    {probPtr stPtr topPtr k1 jCarry : BitVec 64}
    {ps : BwenL0C1ProbStruct} {P : UnifiedProb}
    {st0 : BwenL0C1StateStruct} {sb0 : L0C1Bufs}
    {topRow : List (BitVec 8)}
    {R RprobSh RtopRest RsbSh : Mem 64 → Prop} {m10 : Mem 64}
    (hPp : ps.p.toNat = P.p) (hpM : P.p ≤ l0c1MaxP)
    (hM1 : 1 ≤ st0.poolM.toNat) (hMM : st0.poolM.toNat ≤ l0c1MaxM)
    (hplLeM : st0.poolLen.toNat ≤ st0.poolM.toNat)
    (_hStrEq : st0.stride.toNat = bwenAlign8 P.p)
    (hsbWf : L0C1BufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sb0)
    (hPoolFin : PoolWordsFinite P.p st0.poolLen.toNat sb0.poolPHiWs sb0.poolBetaWs)
    (h0BV : ((0 : BitVec 64)).toNat = 0)
    (htopPtr : st0.pStackAssign + (st0.sp - 1#64) * st0.stride = topPtr)
    (htopRowL : topRow.length = bwenAlign8 P.p)
    (hTopEq : ∀ k : Fin P.p, topRow.getD k.val 0#8 =
      (decodeL0C1Node P.p (bwenAlign8 P.p) sb0.stackAssignBs sb0.stackMmWs (st0.sp.toNat -
        1)).raw k)
    (hmm0 : (decodeL0C1Node P.p (bwenAlign8 P.p) sb0.stackAssignBs sb0.stackMmWs (st0.sp.toNat -
      1)).mm = 0#64)
    (_hAllDec : ∀ k : Fin P.p,
      (decodeL0C1Node P.p (bwenAlign8 P.p) sb0.stackAssignBs sb0.stackMmWs (st0.sp.toNat -
        1)).raw k = 1#8 ∨
      (decodeL0C1Node P.p (bwenAlign8 P.p) sb0.stackAssignBs sb0.stackMmWs (st0.sp.toNat -
        1)).raw k = 2#8)
    (hk1E : k1.toNat = finCount (fun k : Fin P.p =>
      (decodeL0C1Node P.p (bwenAlign8 P.p) sb0.stackAssignBs sb0.stackMmWs (st0.sp.toNat -
        1)).raw k == 2#8))
    (hmTop : (cell64 (stPtr + 32#64) st0.cert.err_code ⋆
        cell64 (stPtr + 56#64) st0.pPoolPHi ⋆ cell64 (stPtr + 64#64) st0.pPoolBeta ⋆
        cell64 (stPtr + 200#64) st0.poolM ⋆ cell64 (stPtr + 240#64) st0.poolLen ⋆
        array64 st0.pPoolPHi sb0.poolPHiWs ⋆ array64 st0.pPoolBeta sb0.poolBetaWs ⋆
        array (t := i8) (st0.pStackAssign + (st0.sp - 1#64) * st0.stride) topRow ⋆
        bufTag10Sh probPtr stPtr ps st0 sb0 RprobSh RtopRest RsbSh R) m10)
    (hErr10 : ∀ m', (cell64 (stPtr + 32#64) 8#64 ⋆
        cell64 (stPtr + 56#64) st0.pPoolPHi ⋆ cell64 (stPtr + 64#64) st0.pPoolBeta ⋆
        cell64 (stPtr + 200#64) st0.poolM ⋆ cell64 (stPtr + 240#64) st0.poolLen ⋆
        array64 st0.pPoolPHi sb0.poolPHiWs ⋆ array64 st0.pPoolBeta sb0.poolBetaWs ⋆
        array (t := i8) (st0.pStackAssign + (st0.sp - 1#64) * st0.stride) topRow ⋆
        bufTag10Sh probPtr stPtr ps st0 sb0 RprobSh RtopRest RsbSh R) m' →
        Q (false, ()) m')
    (hJb : ∀ (cutB : BitVec 64),
      k1.toNat = finCount (fun k : Fin P.p =>
        (decodeL0C1Node P.p (bwenAlign8 P.p) sb0.stackAssignBs sb0.stackMmWs (st0.sp.toNat -
          1)).raw k == 2#8) →
      (((decodePool P.p sb0.poolPHiWs sb0.poolBetaWs st0.poolLen.toNat).len = st0.poolM.toNat ∧
        f64ValRat cutB = (decodePool P.p sb0.poolPHiWs sb0.poolBetaWs st0.poolLen.toNat).pHi
          (st0.poolM.toNat - 1)) ∨
       (∃ a < st0.poolLen.toNat,
        f64ValRat cutB = (decodePool P.p sb0.poolPHiWs sb0.poolBetaWs st0.poolLen.toNat).pHi a ∧
        L0C1NodeConsistent (decodeL0C1Node P.p (bwenAlign8 P.p) sb0.stackAssignBs sb0.stackMmWs
          (st0.sp.toNat - 1))
          ((decodePool P.p sb0.poolPHiWs sb0.poolBetaWs st0.poolLen.toNat).beta a))) →
      Jb (0#64, cutB, k1, ()) m10) :
    wp Γ Q X (bufTag10Loop2Sub stPtr ps.p topPtr (Jb, ()) k1 jCarry st0.poolLen) m10 := by
  unfold bufTag10Loop2Sub
  subst htopPtr
  have hStrGe : P.p ≤ bwenAlign8 P.p := by unfold bwenAlign8; omega
  let ndTop : L0C1Node P.p := decodeL0C1Node P.p (bwenAlign8 P.p) sb0.stackAssignBs sb0.stackMmWs
    (st0.sp.toNat - 1)
  let pool := decodePool P.p sb0.poolPHiWs sb0.poolBetaWs st0.poolLen.toNat
  refine wp_loop_inv_same (m := m10) (ts := [i64, i64, i64])
    (fun (_, hitA, aBV, ()) => aBV.toNat ≤ st0.poolLen.toNat ∧
      (hitA.toNat < st0.poolLen.toNat → L0C1NodeConsistent ndTop (pool.beta hitA.toNat)))
    (fun (_, _, aBV, ()) => st0.poolLen.toNat - aBV.toNat)
    (fun J2 hJ2 => by sym => fsteps; tactic => exact ⟨by omega, fun h => by omega⟩)
    (fun J2 (_jc, hitA, aBV, ()) ⟨haLe, hHitOk⟩ ih2 => ?_)
  have hPhiL : sb0.poolPHiWs.length = st0.poolM.toNat := hsbWf.1
  by_cases haDone : st0.poolLen.toNat ≤ aBV.toNat
  · have hm1Nat : (st0.poolM - 1#64).toNat = st0.poolM.toNat - 1 := by
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr
        (by change 1 ≤ st0.poolM.toNat; omega))]; rfl
    sym =>
      fsteps_nogrp
      ftactic =>
        refine wp_join_same (ts := [f64])
          (fun (cutB, ()) =>
            ((pool.len = st0.poolM.toNat ∧ f64ValRat cutB = pool.pHi (st0.poolM.toNat - 1)) ∨
             (∃ a < st0.poolLen.toNat, f64ValRat cutB = pool.pHi a ∧
               L0C1NodeConsistent ndTop (pool.beta a))))
          (fun _ (cutB, ()) hCut => by
            sym =>
              fsteps_nogrp
              · tactic => exact hk1E
              · tactic => exact hCut)
          (fun Js hJs => ?_)
        sym =>
          fsteps_nogrp
          · -- `hit_a < st->pool_len`: direct pool hit (`closeLeaf`)
            tactic =>
              have hHitLt : hitA.toNat < st0.poolLen.toNat := by omega
              refine Or.inr ⟨hitA.toNat, hHitLt, ?_, hHitOk hHitLt⟩
              rw [getElem_eq_getD sb0.poolPHiWs 0#64 (by rw [hsbWf.1]; omega) rfl]
              unfold pool decodePool TopMPool.pHi
              simp [List.getD_eq_getElem?_getD, hHitLt, decodePoolEntry]
          · -- `hit_a >= st->pool_len`: check `st->pool_len == st->pool_M` (eviction fallback!)
            tactic =>
              have hEqM : st0.poolLen = st0.poolM := by assumption
              refine Or.inl ⟨by simp [pool, decodePool, TopMPool.len, hEqM], ?_⟩
              rw [getElem_eq_getD sb0.poolPHiWs 0#64 (by rw [hsbWf.1]; omega) rfl]
              unfold pool decodePool TopMPool.pHi
              simp [List.getD_eq_getElem?_getD, hEqM,
                show st0.poolM.toNat - 1 < st0.poolM.toNat by omega, decodePoolEntry]
          · tactic => framecalc
  · have haLt : aBV.toNat < st0.poolLen.toNat := by omega
    have ha1 : (aBV + 1).toNat = aBV.toNat + 1 :=
      bv64_add1_toNat aBV (by unfold l0c1MaxM at hMM; omega)
    have hPbSplit := array64_col_split (base := st0.pPoolBeta) (xs := sb0.poolBetaWs)
      (n := P.p) (p := st0.poolM.toNat) (jBV := aBV) (nBV := ps.p)
      (by rw [hsbWf.2.1, Nat.mul_comm]) (by omega) hPp
      (by unfold bwenMaxDim l0c1MaxP at *; omega) (by unfold l0c1MaxM l0c1MaxP at *; omega)
    let pbRow := (sb0.poolBetaWs.drop (aBV.toNat * P.p)).take P.p
    have hpbRowL : pbRow.length = P.p := col_take_len (by rw [hsbWf.2.1, Nat.mul_comm]) (by omega)
    let RpbRest : Mem 64 → Prop :=
      Shield (cell64 (stPtr + 32#64) st0.cert.err_code ⋆
        cell64 (stPtr + 56#64) st0.pPoolPHi ⋆ cell64 (stPtr + 64#64) st0.pPoolBeta ⋆
        cell64 (stPtr + 200#64) st0.poolM ⋆
        array64 st0.pPoolPHi sb0.poolPHiWs ⋆
        array64 st0.pPoolBeta (sb0.poolBetaWs.take (aBV.toNat * P.p)) ⋆
        array64 (st0.pPoolBeta + BitVec.ofNat 64 (8 * (aBV.toNat * P.p + P.p)))
          (sb0.poolBetaWs.drop (aBV.toNat * P.p + P.p)) ⋆
        bufTag10Sh probPtr stPtr ps st0 sb0 RprobSh RtopRest RsbSh R)
    sym =>
      fsteps_nogrp
      ftactic =>
        have hmInner : (cell64 (stPtr + 240#64) st0.poolLen ⋆
            array (t := i8) (st0.pStackAssign + (st0.sp - 1#64) * st0.stride) topRow ⋆
            array64 (st0.pPoolBeta + aBV * ps.p * 8#64) pbRow ⋆ RpbRest) m10 := by
          have h := hmTop; rw [hPbSplit] at h
          dsimp only [pbRow, RpbRest]; unfold Shield; exact sep_cast h (by ac_rfl)
        clear hmTop
        have h8eq10 : (8#64 : BitVec 64) = 8 := rfl
        try rw [h8eq10] at hmInner ⊢
        generalize hpbPtr : st0.pPoolBeta + aBV * ps.p * 8 = pbPtr at hmInner ⊢
        refine wp_loop_inv_same (m := m10) (ts := [i64, .bool])
          (fun (jBV, cons, ()) => jBV.toNat ≤ P.p ∧
            (cons = true → ∀ k : Fin P.p, k.val < jBV.toNat →
              (ndTop.raw k = 1#8 → pool.beta aBV.toNat k = 0) ∧
              (ndTop.raw k = 2#8 → pool.beta aBV.toNat k ≠ 0)))
          (fun (jBV, _, ()) => P.p - jBV.toNat)
          (fun J3 hJ3 => by sym => fsteps; tactic => exact ⟨by omega, fun _ _ h => by omega⟩)
          (fun J3 (jBV, cons, ()) ⟨hjLe3, hConsSo⟩ ih3 => ?_)
        by_cases hjDone3 : P.p ≤ jBV.toNat
        · have hConsFull : cons = true → L0C1NodeConsistent ndTop (pool.beta aBV.toNat) := by
            intro hc
            refine ⟨fun k hk => (hConsSo hc k (by omega)).1 hk,
              fun k hk => (hConsSo hc k (by omega)).2 hk,
              fun g hbt => by rw [hmm0] at hbt; simp at hbt⟩
          sym =>
            fsteps
            all_goals tactic =>
              first
              | ((try dsimp only); rw [ha1]; omega)
              | (have hcT : cons = true := by assumption
                 exact ⟨by rw [ha1]; omega, fun _ => hConsFull hcT⟩)
              | exact ⟨by rw [ha1]; omega, hHitOk⟩
        · have hjLt3 : jBV.toNat < P.p := by omega
          have hj1 : (jBV + 1).toNat = jBV.toNat + 1 :=
            bv64_add1_toNat jBV (by unfold l0c1MaxP at hpM; omega)
          let jF : Fin P.p := ⟨jBV.toNat, hjLt3⟩
          have hpbFin : f64IsFinite (sb0.poolBetaWs.getD (aBV.toNat * P.p + jBV.toNat) 0#64) =
            true :=
            (hPoolFin aBV.toNat haLt).2 jF
          have hpbRowGet : pbRow[jBV.toNat]'(by omega) = sb0.poolBetaWs.getD (aBV.toNat * P.p +
            jBV.toNat) 0#64 := by
            rw [getElem_eq_getD pbRow 0#64 (by omega) rfl]
            dsimp only [pbRow]; exact col_take_getD hjLt3
          have hTopRaw : topRow[jBV.toNat]'(by omega) = ndTop.raw jF := by
            rw [getElem_eq_getD topRow 0#8 (by omega) rfl]; exact hTopEq jF
          sym =>
            fsteps
            all_goals tactic =>
              first
              | ((try dsimp only); rw [hj1]; omega)
              | exact ⟨by rw [hj1]; omega, fun (h : false = true) => nomatch h⟩
              | exact ⟨by rw [hj1]; omega, fun hc k hk => by
                  rw [hj1] at hk
                  by_cases hkj : k.val = jBV.toNat
                  · have hkf : k = jF := Fin.ext hkj; subst hkf
                    have hpbEq : pool.beta aBV.toNat jF =
                      f64ValRat (sb0.poolBetaWs.getD (aBV.toNat * P.p + jBV.toNat) 0#64) := by
                      unfold pool decodePool TopMPool.beta;
                      simp [List.getD_eq_getElem?_getD, haLt, decodePoolEntry, jF]
                    refine ⟨fun hs1 => ?_, fun hs2 => ?_⟩
                    · first
                      | (have hne1 : BitVec.setWidth 32 (topRow[jBV.toNat]'(by omega)) ≠ 1 := by
                          assumption
                         exact absurd hs1 (by
                           rw [← hTopRaw]; exact bv8_ne_of_setWidth32_ne (b :=
                           1#8) hne1))
                      | (have hne0F : fcmpLeaf .ne .d (sb0.poolBetaWs.getD (aBV.toNat * P.p +
                          jBV.toNat) 0#64) 0#64 = false := by
                           rw [← hpbRowGet]; assumption
                         refine Classical.byContradiction fun hnz => ?_
                         rw [hpbEq] at hnz
                         have h1 := (fcmpLeaf_ne_zero_iff hpbFin).mpr hnz
                         rw [h1] at hne0F; cases hne0F)
                    · first
                      | (have hne2 : BitVec.setWidth 32 (topRow[jBV.toNat]'(by omega)) ≠ 2 := by
                          assumption
                         exact absurd hs2 (by
                           rw [← hTopRaw]; exact bv8_ne_of_setWidth32_ne (b :=
                           2#8) hne2))
                      | (have heq0F : fcmpLeaf .eq .d (sb0.poolBetaWs.getD (aBV.toNat * P.p +
                          jBV.toNat) 0#64) 0#64 = false := by
                           rw [← hpbRowGet]; assumption
                         intro hz; rw [hpbEq] at hz
                         have h1 := (fcmpLeaf_eq_rat_eq hpbFin f64IsFinite_zero).mpr
                           (by rwa [f64ValRat_zero])
                         rw [h1] at heq0F; cases heq0F)
                  · exact hConsSo hc k (by omega)⟩

private theorem buf_tag10_loop1_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {Jb : Cont [f64, f64, i64]}
    {probPtr stPtr topPtr : BitVec 64}
    {ps : BwenL0C1ProbStruct} {P : UnifiedProb}
    {st0 : BwenL0C1StateStruct} {sb0 : L0C1Bufs}
    {topRow : List (BitVec 8)}
    {R RprobSh RtopRest RsbSh : Mem 64 → Prop} {m10 : Mem 64}
    (hPp : ps.p.toNat = P.p) (hpM : P.p ≤ l0c1MaxP)
    (hM1 : 1 ≤ st0.poolM.toNat) (hMM : st0.poolM.toNat ≤ l0c1MaxM)
    (hplLeM : st0.poolLen.toNat ≤ st0.poolM.toNat)
    (hStrEq : st0.stride.toNat = bwenAlign8 P.p)
    (hsbWf : L0C1BufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sb0)
    (hPoolFin : PoolWordsFinite P.p st0.poolLen.toNat sb0.poolPHiWs sb0.poolBetaWs)
    (h0BV : ((0 : BitVec 64)).toNat = 0)
    (htopPtr : st0.pStackAssign + (st0.sp - 1#64) * st0.stride = topPtr)
    (htopRowL : topRow.length = bwenAlign8 P.p)
    (hTopEq : ∀ k : Fin P.p, topRow.getD k.val 0#8 =
      (decodeL0C1Node P.p (bwenAlign8 P.p) sb0.stackAssignBs sb0.stackMmWs (st0.sp.toNat -
        1)).raw k)
    (hmm0 : (decodeL0C1Node P.p (bwenAlign8 P.p) sb0.stackAssignBs sb0.stackMmWs (st0.sp.toNat -
      1)).mm = 0#64)
    (hmTop : (cell64 (stPtr + 32#64) st0.cert.err_code ⋆
        cell64 (stPtr + 56#64) st0.pPoolPHi ⋆ cell64 (stPtr + 64#64) st0.pPoolBeta ⋆
        cell64 (stPtr + 200#64) st0.poolM ⋆ cell64 (stPtr + 240#64) st0.poolLen ⋆
        array64 st0.pPoolPHi sb0.poolPHiWs ⋆ array64 st0.pPoolBeta sb0.poolBetaWs ⋆
        array (t := i8) (st0.pStackAssign + (st0.sp - 1#64) * st0.stride) topRow ⋆
        bufTag10Sh probPtr stPtr ps st0 sb0 RprobSh RtopRest RsbSh R) m10)
    (hErr10 : ∀ m', (cell64 (stPtr + 32#64) 8#64 ⋆
        cell64 (stPtr + 56#64) st0.pPoolPHi ⋆ cell64 (stPtr + 64#64) st0.pPoolBeta ⋆
        cell64 (stPtr + 200#64) st0.poolM ⋆ cell64 (stPtr + 240#64) st0.poolLen ⋆
        array64 st0.pPoolPHi sb0.poolPHiWs ⋆ array64 st0.pPoolBeta sb0.poolBetaWs ⋆
        array (t := i8) (st0.pStackAssign + (st0.sp - 1#64) * st0.stride) topRow ⋆
        bufTag10Sh probPtr stPtr ps st0 sb0 RprobSh RtopRest RsbSh R) m' →
        Q (false, ()) m')
    (hJb : ∀ (cutB k1 : BitVec 64),
      k1.toNat = finCount (fun k : Fin P.p =>
        (decodeL0C1Node P.p (bwenAlign8 P.p) sb0.stackAssignBs sb0.stackMmWs (st0.sp.toNat -
          1)).raw k == 2#8) →
      (∀ k : Fin P.p,
        (decodeL0C1Node P.p (bwenAlign8 P.p) sb0.stackAssignBs sb0.stackMmWs (st0.sp.toNat -
          1)).raw k = 1#8 ∨
        (decodeL0C1Node P.p (bwenAlign8 P.p) sb0.stackAssignBs sb0.stackMmWs (st0.sp.toNat -
          1)).raw k = 2#8) →
      (((decodePool P.p sb0.poolPHiWs sb0.poolBetaWs st0.poolLen.toNat).len = st0.poolM.toNat ∧
        f64ValRat cutB = (decodePool P.p sb0.poolPHiWs sb0.poolBetaWs st0.poolLen.toNat).pHi
          (st0.poolM.toNat - 1)) ∨
       (∃ a < st0.poolLen.toNat,
        f64ValRat cutB = (decodePool P.p sb0.poolPHiWs sb0.poolBetaWs st0.poolLen.toNat).pHi a ∧
        L0C1NodeConsistent (decodeL0C1Node P.p (bwenAlign8 P.p) sb0.stackAssignBs sb0.stackMmWs
          (st0.sp.toNat - 1))
          ((decodePool P.p sb0.poolPHiWs sb0.poolBetaWs st0.poolLen.toNat).beta a))) →
      Jb (0#64, cutB, k1, ()) m10) :
    wp Γ Q X (bufTag10Loop1Sub stPtr ps.p topPtr (Jb, ())) m10 := by
  unfold bufTag10Loop1Sub
  subst htopPtr
  have hStrGe : P.p ≤ bwenAlign8 P.p := by unfold bwenAlign8; omega
  let ndTop : L0C1Node P.p := decodeL0C1Node P.p (bwenAlign8 P.p) sb0.stackAssignBs sb0.stackMmWs
    (st0.sp.toNat - 1)
  refine wp_loop_inv_same (m := m10) (ts := [i64, i64])
    (fun (k1, jBV, ()) => jBV.toNat ≤ P.p ∧
      k1.toNat = finCount (fun k : Fin P.p => decide (k.val < jBV.toNat) && (ndTop.raw k == 2#8)) ∧
      ∀ k : Fin P.p, k.val < jBV.toNat → ndTop.raw k = 1#8 ∨ ndTop.raw k = 2#8)
    (fun (_, jBV, ()) => P.p - jBV.toNat)
    (fun J1 hJ1 => by sym => fsteps; tactic =>
      exact ⟨by omega, by rw [h0BV, finCount_lt_zero'], fun _ h => by omega⟩)
    (fun J1 (k1, jBV, ()) ⟨hjLe, hk1E, hDec⟩ ih1 => ?_)
  by_cases hjDone : P.p ≤ jBV.toNat
  · have hjEq : jBV.toNat = P.p := by omega
    rw [hjEq, finCount_lt_full] at hk1E
    have hAllDec : ∀ k : Fin P.p, ndTop.raw k = 1#8 ∨ ndTop.raw k = 2#8 := fun k =>
      hDec k (by omega)
    sym =>
      fsteps_nogrp
      ftactic =>
        have hLoop2 := buf_tag10_loop2_wp (Γ := Γ) (X := X) (Jb := Jb)
          (topPtr := st0.pStackAssign + (st0.sp - 1#64) * st0.stride) (jCarry := jBV)
          hPp hpM hM1 hMM hplLeM hStrEq hsbWf hPoolFin h0BV
          rfl htopRowL hTopEq hmm0 hAllDec hk1E hmTop hErr10
          (fun cutB hk1B hEx => hJb cutB k1 hk1B hAllDec hEx)
        exact hLoop2
  · have hjLt : jBV.toNat < P.p := by omega
    have hj1 : (jBV + 1).toNat = jBV.toNat + 1 :=
      bv64_add1_toNat jBV (by unfold l0c1MaxP at hpM; omega)
    let jF : Fin P.p := ⟨jBV.toNat, hjLt⟩
    have hk1B : k1.toNat ≤ P.p := by rw [hk1E]; exact finCount_le_card _
    have hk1Inc : (k1 + 1).toNat = k1.toNat + 1 :=
      bv64_add1_toNat k1 (by unfold l0c1MaxP at hpM; omega)
    sym =>
      fsteps
      all_goals tactic =>
        first
        | ((try dsimp only); rw [hj1]; omega)
        | (have hs2 : ndTop.raw jF = 2#8 := by
             rw [← hTopEq jF, ← getElem_eq_getD topRow 0#8 (by omega) rfl]
             have h1 : BitVec.setWidth 32 (topRow[jBV.toNat]'(by omega)) = 2 := by assumption
             exact bv8_eq_of_setWidth32_eq (b := 2#8) h1
           have hDecStep : ∀ k : Fin P.p, k.val < (jBV + 1).toNat → ndTop.raw k = 1#8 ∨
             ndTop.raw k = 2#8 := by
             intro k hk; rw [hj1] at hk
             by_cases hkj : k.val = jBV.toNat
             · exact Or.inr (by rw [show k = jF from Fin.ext hkj]; exact hs2)
             · exact hDec k (by omega)
           first
           | exact ⟨by rw [hj1]; omega, (by
               rw [hj1, hk1Inc, finCount_lt_step_eq hjLt, hk1E]; simp [jF, hs2]), hDecStep⟩
           | exact hDecStep
           | (rw [hj1, hk1Inc, finCount_lt_step_eq hjLt, hk1E]; simp [jF, hs2]; done))
        | (have hs1 : ndTop.raw jF = 1#8 := by
             rw [← hTopEq jF, ← getElem_eq_getD topRow 0#8 (by omega) rfl]
             have h1 : BitVec.setWidth 32 (topRow[jBV.toNat]'(by omega)) = 1 := by assumption
             exact bv8_eq_of_setWidth32_eq (b := 1#8) h1
           have hDecStep : ∀ k : Fin P.p, k.val < (jBV + 1).toNat → ndTop.raw k = 1#8 ∨
             ndTop.raw k = 2#8 := by
             intro k hk; rw [hj1] at hk
             by_cases hkj : k.val = jBV.toNat
             · exact Or.inl (by rw [show k = jF from Fin.ext hkj]; exact hs1)
             · exact hDec k (by omega)
           first
           | exact ⟨by rw [hj1]; omega, by rw [hj1, finCount_lt_step_eq hjLt, hk1E]; simp [jF, hs1],
               hDecStep⟩
           | exact hDecStep
           | (rw [hj1, finCount_lt_step_eq hjLt, hk1E]; simp [jF, hs1]; done))
        | (framecalc; done)

private theorem l0c1_step_buffer_tag10_wp (Γ : Env)
    (probPtr certWPtr clenW stPtr : BitVec 64) (mem : Mem 64) (Q : Post [.bool]) (X : XPost)
    (hpre : l0c1StepBufferLeafSpec (probPtr, certWPtr, clenW, 10#64, stPtr, ()) mem Q X) :
    Func.wp Γ l0c1_step_buffer_leaf_body (probPtr, certWPtr, clenW, 10#64, stPtr, ()) mem Q X := by
  rcases hpre with
    ⟨ps, pb, P, lam0, compId, certWs, st0, sb0, tileLeaves, tol, extra, R, hm, hCertRo, _hTag, hVal,
     hclenEq, hclen58, hcurLe, hsbWf, hStrEq, hspLe, hmdLe, hKLe, hM1, hMM, hplenLe, hPoolFin,
     hTileM, hInv0, hQ⟩
  unfold Func.wp l0c1_step_buffer_leaf_body
  let pool := decodePool P.p sb0.poolPHiWs sb0.poolBetaWs st0.poolLen.toNat
  have hPn := hVal.hn; have hPp := hVal.hp; have hnM := hVal.hnM; have hpM := hVal.hpM
  have hn1M : P.n ≤ 1048576 := by unfold bwenMaxDim at hnM; exact hnM
  have hp16k : P.p ≤ 16384 := by unfold l0c1MaxP at hpM; exact hpM
  have hM64 : st0.poolM.toNat ≤ 64 := by unfold l0c1MaxM at hMM; exact hMM
  have hPtSelf : L0C1PtEq st0 st0 := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hStrGe : P.p ≤ bwenAlign8 P.p := by unfold bwenAlign8; omega
  have hProdStack : st0.maxDepth.toNat * bwenAlign8 P.p < 2 ^ 40 := by
    have h1 : bwenAlign8 P.p ≤ 16392 := by unfold bwenAlign8 l0c1MaxP at *; omega
    have h2 : st0.maxDepth.toNat ≤ 16386 := by unfold l0c1MaxP at hpM; omega
    have := Nat.mul_le_mul h2 h1; omega
  have hProdTile : l0c1TileB * bwenAlign8 P.p < 2 ^ 40 := by
    unfold l0c1TileB bwenAlign8 l0c1MaxP at *; omega
  have hSaL : sb0.stackAssignBs.length = st0.maxDepth.toNat * bwenAlign8 P.p := hsbWf.2.2.2.2.2.1
  have hTaL : sb0.tileAssignBs.length = l0c1TileB * bwenAlign8 P.p := hsbWf.2.2.2.2.2.2.2.1
  have hThL : sb0.tileThetaWs.length = l0c1TileB * P.n := hsbWf.2.2.2.2.2.2.2.2.1
  have hTfL : sb0.tileF64Ws.length = 128 := hsbWf.2.2.2.2.2.2.2.2.2.1
  have hTuL : sb0.tileU64Ws.length = 32 := hsbWf.2.2.2.2.2.2.2.2.2.2.1
  have hMmL : sb0.stackMmWs.length = st0.maxDepth.toNat := hsbWf.2.2.2.2.2.2.1
  have hPhiL : sb0.poolPHiWs.length = st0.poolM.toNat := hsbWf.1
  have hBetaL : sb0.poolBetaWs.length = st0.poolM.toNat * P.p := hsbWf.2.1
  let RprobSh : Mem 64 → Prop :=
    Shield (array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆ array64 ps.pLamPos pb.lpWs ⋆
      array64 ps.pLamNeg pb.lnWs ⋆ array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆
      array64 ps.pHi pb.hiWs)
  let RsbSh : Mem 64 → Prop :=
    Shield (array64 st0.pWork2n sb0.w2nWs ⋆ array64 st0.pColNormHi sb0.colNormHiWs ⋆
      array (t := i8) st0.pColNormOk sb0.colNormOkBs ⋆
      array64 st0.pTileClG sb0.tileClGWs ⋆ array64 st0.pTileMpMax sb0.tileMpMaxWs ⋆
      array64 st0.pTileMpCnt sb0.tileMpCntWs ⋆ array64 st0.pCjBuf sb0.cjWs ⋆
      array64 st0.pTmpBeta sb0.tmpBetaWs)
  have hPack : ∀ (errC sp' tc' curP' : BitVec 64) (ta' : List (BitVec 8))
      (th' tf' tu' : List (BitVec 64)) (m' : Mem 64),
      (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
          ps.pRho, ps.pLo, ps.pHi] ⋆ RprobSh ⋆
        bufStCells stPtr st0 errC sp' tc' curP' ⋆
        array64 st0.pPoolPHi sb0.poolPHiWs ⋆ array64 st0.pPoolBeta sb0.poolBetaWs ⋆
        array (t := i8) st0.pStackAssign sb0.stackAssignBs ⋆ array64 st0.pStackMm sb0.stackMmWs ⋆
        array (t := i8) st0.pTileAssign ta' ⋆ array64 st0.pTileTheta th' ⋆
        array64 st0.pTileF64 tf' ⋆ array64 st0.pTileU64 tu' ⋆ RsbSh ⋆ R) m' →
      (L0C1ProbMem probPtr ps pb ⋆
        L0C1StateMem stPtr
          { st0 with cert :=
            { st0.cert with err_code := errC }, sp := sp', tileCnt := tc', curPos := curP' }
          { sb0 with tileAssignBs := ta', tileThetaWs := th', tileF64Ws := tf', tileU64Ws := tu' } ⋆
            R) m' := by
    intro errC sp' tc' curP' ta' th' tf' tu' m' hm'
    unfold L0C1ProbMem BwenL0C1ProbMem BwenL0C1ProbStruct.toWords L0C1StateMem
    rw [← l0c1StMem_join_buf stPtr st0 errC sp' tc' curP']
    dsimp only [RprobSh, RsbSh] at hm'; unfold Shield at hm'; exact sep_cast hm' (by ac_rfl)
  have hMkWf : ∀ (ta' : List (BitVec 8)) (th' tf' tu' : List (BitVec 64)),
      ta'.length = l0c1TileB * bwenAlign8 P.p → th'.length = l0c1TileB * P.n →
      tf'.length = 128 → tu'.length = 32 →
      L0C1BufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat
        { sb0 with tileAssignBs := ta', tileThetaWs := th', tileF64Ws := tf', tileU64Ws := tu' } :=
    fun ta' th' tf' tu' h1 h2 h3 h4 =>
      ⟨hsbWf.1, hsbWf.2.1, hsbWf.2.2.1, hsbWf.2.2.2.1, hsbWf.2.2.2.2.1,
       hsbWf.2.2.2.2.2.1, hsbWf.2.2.2.2.2.2.1, h1, h2, h3, h4,
       hsbWf.2.2.2.2.2.2.2.2.2.2.2.1, hsbWf.2.2.2.2.2.2.2.2.2.2.2.2.1,
       hsbWf.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hsbWf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
       hsbWf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
  have hErrRet : ∀ (curP' : BitVec 64) (m' : Mem 64),
      (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
          ps.pRho, ps.pLo, ps.pHi] ⋆ RprobSh ⋆
        bufStCells stPtr st0 8#64 st0.sp st0.tileCnt curP' ⋆
        array64 st0.pPoolPHi sb0.poolPHiWs ⋆ array64 st0.pPoolBeta sb0.poolBetaWs ⋆
        array (t := i8) st0.pStackAssign sb0.stackAssignBs ⋆ array64 st0.pStackMm sb0.stackMmWs ⋆
        array (t := i8) st0.pTileAssign sb0.tileAssignBs ⋆ array64 st0.pTileTheta sb0.tileThetaWs ⋆
        array64 st0.pTileF64 sb0.tileF64Ws ⋆ array64 st0.pTileU64 sb0.tileU64Ws ⋆ RsbSh ⋆ R) m' →
      Q (false, ()) m' := by
    intro curP' m' hm'
    exact hQ false { st0 with cert := { st0.cert with err_code := 8#64 }, curPos := curP' } sb0 m'
      hPtSelf rfl rfl rfl hspLe rfl rfl rfl rfl rfl rfl hsbWf
      (hPack 8#64 st0.sp st0.tileCnt curP' sb0.tileAssignBs sb0.tileThetaWs sb0.tileF64Ws
        sb0.tileU64Ws m' hm')
      (fun h => nomatch h)
  have hCertM : ∃ Rw, (array64 certWPtr certWs ⋆ Rw) mem := by
    have h : (R ⋆ (L0C1ProbMem probPtr ps pb ⋆ L0C1StateMem stPtr st0 sb0)) mem :=
      sep_cast hm (by ac_rfl)
    rcases sep_iff.mp h with ⟨m1, m2, rfl, hdisj, hR, hP⟩
    obtain ⟨Rw, hRw⟩ := hCertRo m1 hR
    exact ⟨Rw ⋆ (L0C1ProbMem probPtr ps pb ⋆ L0C1StateMem stPtr st0 sb0),
      sep_cast (sep_iff.mpr ⟨m1, m2, rfl, hdisj, hRw, hP⟩) (by ac_rfl)⟩
  obtain ⟨Rw0, hRw0⟩ := hCertM
  have hmU : (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
        ps.pRho, ps.pLo, ps.pHi] ⋆ RprobSh ⋆
      bufStCells stPtr st0 st0.cert.err_code st0.sp st0.tileCnt st0.curPos ⋆
      array64 st0.pPoolPHi sb0.poolPHiWs ⋆ array64 st0.pPoolBeta sb0.poolBetaWs ⋆
      array (t := i8) st0.pStackAssign sb0.stackAssignBs ⋆ array64 st0.pStackMm sb0.stackMmWs ⋆
      array (t := i8) st0.pTileAssign sb0.tileAssignBs ⋆ array64 st0.pTileTheta sb0.tileThetaWs ⋆
      array64 st0.pTileF64 sb0.tileF64Ws ⋆ array64 st0.pTileU64 sb0.tileU64Ws ⋆ RsbSh ⋆ R) mem := by
    unfold L0C1ProbMem BwenL0C1ProbMem BwenL0C1ProbStruct.toWords L0C1StateMem at hm
    rw [l0c1StMem_split_buf] at hm; dsimp only [RprobSh, RsbSh]; unfold Shield;
    exact sep_cast hm (by ac_rfl)
  clear hm
  have h0BV : ((0 : BitVec 64)).toNat = 0 := rfl
  have h16BV : ((16 : BitVec 64)).toNat = 16 := rfl
  have hcur1 : (st0.curPos + 1#64).toNat = st0.curPos.toNat + 1 :=
    bv64_add1_toNat st0.curPos (by omega)
  have hcurN : (st0.curPos + 1#64 + ps.n).toNat = st0.curPos.toNat + 1 + P.n := by
    rw [BitVec.toNat_add, hcur1, hPn]; exact Nat.mod_eq_of_lt (by unfold bwenMaxDim at hnM; omega)
  by_cases hG : st0.sp.toNat = 0 ∨ 16 ≤ st0.tileCnt.toNat ∨ clenW.toNat < st0.curPos.toNat + 1 + P.n
  · sym => fsteps_nogrp; fstep; ftactic =>
      have hJe : J () mem := by
        apply hJ () mem; sym => fsteps_nogrp; tactic =>
          exact hErrRet st0.curPos _ (by exact sep_cast (by assumption) (by ac_rfl))
      clear hJ; sym => fsteps_nogrp
  have hspPos : 0 < st0.sp.toNat := by omega
  have htcLt16 : st0.tileCnt.toNat < 16 := by omega
  have htcLt : st0.tileCnt.toNat < l0c1TileB := htcLt16
  have hcurFit : st0.curPos.toNat + 1 + P.n ≤ certWs.length := by omega
  have hspm1 : (st0.sp - 1#64).toNat = st0.sp.toNat - 1 := by
    rw [BitVec.toNat_sub]; have : (1#64 : BitVec 64).toNat = 1 := rfl; omega
  have htc1 : (st0.tileCnt + 1#64).toNat = st0.tileCnt.toNat + 1 :=
    bv64_add1_toNat st0.tileCnt (by unfold l0c1TileB at *; omega)
  let ndTop : L0C1Node P.p := decodeL0C1Node P.p (bwenAlign8 P.p) sb0.stackAssignBs sb0.stackMmWs
    (st0.sp.toNat - 1)
  let restStack : List (L0C1Node P.p) := decodeL0C1Stack P.p (bwenAlign8 P.p) sb0.stackAssignBs
    sb0.stackMmWs (st0.sp.toNat - 1)
  have hStackDecomp : decodeL0C1Stack P.p st0.stride.toNat sb0.stackAssignBs sb0.stackMmWs
    st0.sp.toNat =
      ndTop :: restStack := by
    rw [hStrEq, show st0.sp.toNat = (st0.sp.toNat - 1) + 1 by omega]; rfl
  rw [hStackDecomp] at hInv0
  -- Split `top` from `stack_assign`, `da` from `tile_assign`, `dth` from `tile_theta`!
  have hTopSplit := array_i8_row_split (base := st0.pStackAssign) (rBV := st0.sp - 1#64) (sBV :=
    st0.stride)
    hSaL (by rw [hspm1]; omega) hStrEq hProdStack
  let topRow := (sb0.stackAssignBs.drop ((st0.sp.toNat - 1) * bwenAlign8 P.p)).take (bwenAlign8 P.p)
  have htopRowL : topRow.length = bwenAlign8 P.p := i8_row_take_len hSaL (by omega)
  have hTopEq : ∀ k : Fin P.p, topRow.getD k.val 0#8 = ndTop.raw k := fun k => by
    dsimp only [topRow]; exact i8_row_take_getD (by omega)
  have hDaSplit := array_i8_row_split (base := st0.pTileAssign) (rBV := st0.tileCnt) (sBV :=
    st0.stride)
    hTaL htcLt hStrEq hProdTile
  let daInit := (sb0.tileAssignBs.drop (st0.tileCnt.toNat * bwenAlign8 P.p)).take (bwenAlign8 P.p)
  have hdaL : daInit.length = bwenAlign8 P.p := i8_row_take_len hTaL htcLt
  have hDthSplit := array64_row_split_16 (base := st0.pTileTheta) hThL htcLt hPn hnM
  let dthInit := (sb0.tileThetaWs.drop (st0.tileCnt.toNat * P.n)).take P.n
  have hdthL : dthInit.length = P.n := by
    simp only [dthInit, List.length_take, List.length_drop, hThL]
    have h1 : st0.tileCnt.toNat * P.n + P.n = (st0.tileCnt.toNat + 1) * P.n :=
      (Nat.succ_mul _ _).symm
    have h2 : (st0.tileCnt.toNat + 1) * P.n ≤ l0c1TileB * P.n := Nat.mul_le_mul_right P.n htcLt
    omega
  -- Step past guard, load `top, mm, w_arg`, advance `cur_pos += 1`, join `(mu, cut, k1)`!
  sym => fsteps_nogrp; fstep; ftactic =>
    have hJe : J () mem := by
      apply hJ () mem; sym => fsteps_nogrp; tactic =>
        exact hErrRet st0.curPos _ (by exact sep_cast (by assumption) (by ac_rfl))
    clear hJ
    sym => fsteps_nogrp; ftactic =>
      refine wp_join_group_eb (ts := [f64, f64, i64])
        (fun (muB, cutB, k1B, ()) mJ =>
          (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
              ps.pRho, ps.pLo, ps.pHi] ⋆ RprobSh ⋆
            bufStCells stPtr st0 st0.cert.err_code st0.sp st0.tileCnt (st0.curPos + 1#64) ⋆
            array64 st0.pPoolPHi sb0.poolPHiWs ⋆ array64 st0.pPoolBeta sb0.poolBetaWs ⋆
            array (t := i8) st0.pStackAssign sb0.stackAssignBs ⋆
              array64 st0.pStackMm sb0.stackMmWs ⋆
            array (t := i8) st0.pTileAssign sb0.tileAssignBs ⋆
              array64 st0.pTileTheta sb0.tileThetaWs ⋆
            array64 st0.pTileF64 sb0.tileF64Ws ⋆ array64 st0.pTileU64 sb0.tileU64Ws ⋆ RsbSh ⋆
              R) mJ ∧
          k1B.toNat = finCount (fun j : Fin P.p => ndTop.raw j == 2#8) ∧
          ((pool.len = st0.poolM.toNat ∧ f64ValRat cutB = pool.pHi (st0.poolM.toNat - 1)) ∨
           (ndTop.mm = 0#64 ∧ (∀ j : Fin P.p, ndTop.raw j = 1#8 ∨ ndTop.raw j = 2#8) ∧
            ∃ a < pool.len, f64ValRat cutB = pool.pHi a ∧ L0C1NodeConsistent ndTop (pool.beta a))))
        (fun Jb hJb => ?_)
        (fun _ (muB, cutB, k1B, ()) mJ ⟨hmJ, hk1Eq, hCutOk⟩ => ?_)
      · -- Branches `tag == 9` (`DUAL_PRUNE`) vs `tag == 10` (`CLOSE_LEAF`)!
        sym => fsteps_nogrp; fstep; ftactic =>
          refine wp_with_mem fun m10 hm10 => ?_
          have hm10Full : (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos,
            ps.pLamNeg,
                ps.pRho, ps.pLo, ps.pHi] ⋆ RprobSh ⋆
              bufStCells stPtr st0 st0.cert.err_code st0.sp st0.tileCnt (st0.curPos + 1#64) ⋆
              array64 st0.pPoolPHi sb0.poolPHiWs ⋆ array64 st0.pPoolBeta sb0.poolBetaWs ⋆
              array (t := i8) st0.pStackAssign sb0.stackAssignBs ⋆
              array64 st0.pStackMm sb0.stackMmWs ⋆
              array (t := i8) st0.pTileAssign sb0.tileAssignBs ⋆
                array64 st0.pTileTheta sb0.tileThetaWs ⋆
              array64 st0.pTileF64 sb0.tileF64Ws ⋆ array64 st0.pTileU64 sb0.tileU64Ws ⋆ RsbSh ⋆
                R) m10 := by
            rw [hm10]; clear hm10; dsimp only [bufStCells];
            exact sep_cast (by assumption) (by ac_rfl)
          have hJe10 : J () m10 := by
            apply hJ () m10; sym => fsteps_nogrp; tactic =>
              exact hErrRet (st0.curPos + 1#64) _ (by exact sep_cast (by assumption) (by ac_rfl))
          clear hJ hm10
          sym => fsteps_nogrp; ftactic =>
            have hmm0 : ndTop.mm = 0#64 := by
              dsimp only [ndTop, decodeL0C1Node]
              rw [← getElem_eq_getD sb0.stackMmWs 0#64 (by omega) rfl]; assumption
            have hplPos : 0 < st0.poolLen.toNat := by
              have hne : ¬ st0.poolLen = 0 := by assumption
              have : st0.poolLen.toNat ≠ 0 := fun h => hne (BitVec.eq_of_toNat_eq h); omega
            let RtopRest : Mem 64 → Prop :=
              Shield (array (t := i8) st0.pStackAssign (sb0.stackAssignBs.take ((st0.sp.toNat - 1) *
                bwenAlign8 P.p)) ⋆
                array (t := i8) (st0.pStackAssign + BitVec.ofNat 64 ((st0.sp.toNat - 1) *
                  bwenAlign8 P.p + bwenAlign8 P.p))
                  (sb0.stackAssignBs.drop ((st0.sp.toNat - 1) * bwenAlign8 P.p + bwenAlign8 P.p)))
            have hmTop : (cell64 (stPtr + 32#64) st0.cert.err_code ⋆
                cell64 (stPtr + 56#64) st0.pPoolPHi ⋆ cell64 (stPtr + 64#64) st0.pPoolBeta ⋆
                cell64 (stPtr + 200#64) st0.poolM ⋆ cell64 (stPtr + 240#64) st0.poolLen ⋆
                array64 st0.pPoolPHi sb0.poolPHiWs ⋆ array64 st0.pPoolBeta sb0.poolBetaWs ⋆
                array (t := i8) (st0.pStackAssign + (st0.sp - 1#64) * st0.stride) topRow ⋆
                bufTag10Sh probPtr stPtr ps st0 sb0 RprobSh RtopRest RsbSh R) m10 := by
              have h := hm10Full; rw [hTopSplit, hspm1] at h
              unfold bufTag10Sh; dsimp only [bufStCells, RtopRest, topRow] at h ⊢; unfold Shield;
              exact sep_cast h (by ac_rfl)
            have hErr10 : ∀ m', (cell64 (stPtr + 32#64) 8#64 ⋆
                cell64 (stPtr + 56#64) st0.pPoolPHi ⋆ cell64 (stPtr + 64#64) st0.pPoolBeta ⋆
                cell64 (stPtr + 200#64) st0.poolM ⋆ cell64 (stPtr + 240#64) st0.poolLen ⋆
                array64 st0.pPoolPHi sb0.poolPHiWs ⋆ array64 st0.pPoolBeta sb0.poolBetaWs ⋆
                array (t := i8) (st0.pStackAssign + (st0.sp - 1#64) * st0.stride) topRow ⋆
                bufTag10Sh probPtr stPtr ps st0 sb0 RprobSh RtopRest RsbSh R) m' →
                Q (false, ()) m' := fun m' hm' => hErrRet (st0.curPos + 1#64) m' (by
                  unfold bufTag10Sh at hm'; dsimp only [bufStCells, RtopRest, topRow] at hm' ⊢;
                  unfold Shield at hm'
                  rw [hTopSplit, hspm1]; exact sep_cast hm' (by ac_rfl))
            have hRej10 : Unit → _ := fun _ => hm10Full
            clear hm10Full hTopSplit hDaSplit hDthSplit
            -- Delegate Loop 1 (`j < p`) + Loop 2 (`a < pool_len`) + Loop 3 (`j < p`) to
            -- `buf_tag10_loop1_wp`!
            have hLoop1 := buf_tag10_loop1_wp (Γ := Γ) (X := X) (Jb := Jb)
              (topPtr := st0.pStackAssign + (st0.sp - 1) * st0.stride)
              hPp hpM hM1 hMM hplenLe hStrEq hsbWf hPoolFin h0BV
              rfl htopRowL hTopEq hmm0 hmTop hErr10
              (fun cutB k1 hk1B hAllDec hEx =>
                hJb (0#64, cutB, k1, ()) m10 ⟨hRej10 (), hk1B, by
                  rcases hEx with hEvict | ⟨a, ha, h1, h2⟩
                  · exact Or.inl hEvict
                  · exact Or.inr ⟨hmm0, hAllDec, a,
                      by simp [pool, decodePool, TopMPool.len]; exact ha, h1, h2⟩⟩)
            exact hLoop1
      have hmmGet : sb0.stackMmWs[st0.sp.toNat -
        1]'(hMmL ▸ Nat.lt_of_lt_of_le (Nat.sub_lt hspPos Nat.one_pos) hspLe) =
          sb0.stackMmWs.getD (st0.sp.toNat - 1) 0#64 :=
        getElem_eq_getD sb0.stackMmWs 0#64 (hMmL ▸ Nat.lt_of_lt_of_le (Nat.sub_lt hspPos
          Nat.one_pos) hspLe) rfl
      rw [hmmGet]
      have hQPost : ∀ (ok : Bool) (st' : BwenL0C1StateStruct) (sb' : L0C1Bufs) (m' : Mem 64),
          L0C1PtEq st' st0 →
          st'.poolLen = st0.poolLen → st'.leavesChecked = st0.leavesChecked →
            st'.minDLo = st0.minDLo →
          st'.sp.toNat ≤ st0.maxDepth.toNat →
          sb'.poolPHiWs = sb0.poolPHiWs → sb'.poolBetaWs = sb0.poolBetaWs →
          sb'.stackAssignBs = sb0.stackAssignBs → sb'.stackMmWs = sb0.stackMmWs →
          sb'.colNormHiWs = sb0.colNormHiWs → sb'.colNormOkBs = sb0.colNormOkBs →
          L0C1BufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sb' →
          (L0C1ProbMem probPtr ps pb ⋆ L0C1StateMem stPtr st' sb' ⋆ R) m' →
          (ok = true →
            st0.curPos.toNat ≤ st'.curPos.toNat ∧ st'.curPos.toNat ≤ clenW.toNat ∧
            st'.curPos.toNat = st0.curPos.toNat + 1 + P.n ∧
            st'.tileCnt.toNat = st0.tileCnt.toNat + 1 ∧
            ∃ tileLeaves' : List (L0C1TileLeaf P.p),
              TileBufMatches P.n P.p st'.stride.toNat sb' st'.tileCnt.toNat tileLeaves' ∧
              L0C1PoolInv P lam0 st0.flags st0.cardK.toNat (f64ValRat st0.deltaMin) compId
                st0.poolM.toNat
                (decodePool P.p sb0.poolPHiWs sb0.poolBetaWs st0.poolLen.toNat) tol
                (decodeL0C1Stack P.p st'.stride.toNat sb0.stackAssignBs sb0.stackMmWs st'.sp.toNat)
                  tileLeaves' extra) →
          Q (ok, ()) m' := by
        intro ok st' sb' m' hpt h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 hwf hm' hok
        refine hQ ok st' sb' m' hpt h1 h2 h3 h4 h5 h6 h9 h10 h7 h8 hwf hm' fun ht => ?_
        obtain ⟨c1, c2, cEq, c3, tl', htm, hinv⟩ := hok ht
        refine ⟨c1, c2, by simp [l0c1OpBodyWords, cEq]; omega, c3, tl', htm, ?_⟩
        dsimp only; rw [h1, h5, h6, h7, h8]; exact hinv
      have hPost10 := buf_leaf_post_join_wp (Γ := Γ) (X := X) (muB := muB)
        (topPtr := st0.pStackAssign + (st0.sp - 1) * st0.stride)
        hCertRo hPn hPp hnM hpM hStrEq hSaL hMmL hTaL hThL hTfL hTuL
        hsbWf hclenEq hM1 hspPos hspLe hspm1 htcLt htcLt16 htc1 hcur1 hcurN (by omega) hProdTile
          h0BV
        hPtSelf rfl rfl rfl rfl htopRowL hdaL hdthL (by rw [hTopSplit, hspm1]; ac_rfl)
        (by rw [hDaSplit]; ac_rfl) (by rw [hDthSplit]; ac_rfl) hTopEq hTileM hInv0
        hmJ hk1Eq hCutOk hPack hMkWf hErrRet hQPost
      exact hPost10


theorem l0c1_step_buffer_leaf_wp (Γ : Env) :
    ∀ xs m Q X, l0c1StepBufferLeafSpec xs m Q X →
      Func.wp Γ l0c1_step_buffer_leaf_body xs m Q X := by
  rintro ⟨probPtr, certWPtr, clenW, tag, stPtr, ⟨⟩⟩ mem Q X hpre
  have hTag : tag = 9#64 ∨ tag = 10#64 := by
    rcases hpre with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hT, _⟩; exact hT
  rcases hTag with rfl | rfl
  · exact l0c1_step_buffer_tag9_wp Γ probPtr certWPtr clenW stPtr mem Q X hpre
  · exact l0c1_step_buffer_tag10_wp Γ probPtr certWPtr clenW stPtr mem Q X hpre

end

#assert_std3 l0c1_step_buffer_leaf_wp

end LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.StackInfeasBuffer
