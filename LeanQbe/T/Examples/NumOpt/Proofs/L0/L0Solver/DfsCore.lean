/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0VerifiedSolverSpecs
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Solver.MathHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.CheckerHelpers
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalcExt.SubExpr
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.L0Solver.DfsCore`: Verified In-Place DFS BnB Core (`bwen_l0_vsolv_dfs_core_wp`)

Proves global exact `ℓ₀`-optimality directly on the in-place C0 DFS Branch-and-Bound loop
`bwen_l0_vsolv_dfs_core` (`<= std3`, zero `sorry`) via `c0_subexpr!`-sliced phases sharing
`UnifiedL0OpenStackInv`:
1. `dfs_branch_wp`: `if (!pruned)` best-coordinate selection & two-child push.
2. `dfs_dual_wp`: verified `bwen_l0_vsolv_node_dual_lower` pruning & simultaneous screening.
3. `dfs_inc_wp`: verified `bwen_l0_vsolv_primal_upper` incumbent update.
4. `dfs_loop_wp`: outer `wp_loop_group` over `sp > 0 && nodes_explored < max_nodes`.
5. `bwen_l0_vsolv_dfs_core_wp`: zero-init, root push, initial primal upper bound, and loop entry.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.NumOpt.Proofs.L0Solver.DfsCore

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext FC.Head LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Src.L0VerifiedSolver
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0VerifiedSolverSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.L0Solver.MathHelpers
open LeanQbe.T.Examples.GrindCheckers.Common
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind

/-! ## 1. Pure Stack-Slot & `BwenL0VsolvState` Splitting Helpers -/

private def DfsPtEq (st st0 : BwenL0VsolvStateStruct) : Prop :=
  st.pBetaBest = st0.pBetaBest ∧ st.pBetaCand = st0.pBetaCand ∧
  st.pThetaCand = st0.pThetaCand ∧ st.pRCand = st0.pRCand ∧
  st.pWork2n = st0.pWork2n ∧ st.pCurAssign = st0.pCurAssign ∧
  st.pStackBuf = st0.pStackBuf

private theorem dfsPtEq_refl (st0 : BwenL0VsolvStateStruct) : DfsPtEq st0 st0 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private def DfsProbTail (lam0Ptr : BitVec 64) (ps : BwenProbStruct) (pb : ProbBufs)
    (lam0Ws : List (BitVec 64)) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
  array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
  array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
  (if ps.nGroups = 0#64 then emp
   else array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆
        array (t := i32) ps.pGroupKind pb.gKindWs ⋆
        array64 ps.pGroupW pb.gWws) ⋆
  array64 lam0Ptr lam0Ws ⋆ R

private def DfsExpMem (probPtr lam0Ptr stPtr : BitVec 64)
    (ps : BwenProbStruct) (pb : ProbBufs) (lam0Ws : List (BitVec 64))
    (st0 st : BwenL0VsolvStateStruct) (sb : L0VsolvBufs) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
      ps.pRho, ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆
    array64 stPtr [st.cert.D_lo, st.cert.P_hi, st.cert.gap_hi, st.cert.rad_hi,
      st.cert.tmp_lo, st.cert.tmp_hi, st.cert.certified, st.cert.screenedCount,
      st.cert.errCode, st0.pBetaBest, st0.pBetaCand, st0.pThetaCand, st0.pRCand,
      st0.pWork2n, st0.pCurAssign, st0.pStackBuf, st.bestPHi, st.minDLo,
      st.maxGapHi, st.nodesExplored] ⋆
    array64 st0.pBetaBest sb.betaBestWs ⋆
    array64 st0.pBetaCand sb.betaCandWs ⋆
    array64 st0.pThetaCand sb.thetaCandWs ⋆
    array64 st0.pRCand sb.rCandWs ⋆
    array64 st0.pWork2n sb.w2nWs ⋆
    array (t := i8) st0.pCurAssign sb.curAssignBs ⋆
    array (t := i8) st0.pStackBuf sb.stackBs ⋆
    DfsProbTail lam0Ptr ps pb lam0Ws R

private theorem dfsFullMem_iff_expMem {probPtr lam0Ptr stPtr : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {lam0Ws : List (BitVec 64)}
    {st0 : BwenL0VsolvStateStruct} (st : BwenL0VsolvStateStruct) (hPt : DfsPtEq st st0)
    (sb : L0VsolvBufs) {R : Mem 64 → Prop} (m0 : Mem 64) :
    (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆ L0VsolvStateMem stPtr st sb ⋆ R) m0 ↔
    DfsExpMem probPtr lam0Ptr stPtr ps pb lam0Ws st0 st sb R m0 := by
  unfold ProbMem BwenProbMem BwenProbStruct.toWords
    L0VsolvStateMem BwenL0VsolvStateMem BwenL0VsolvStateStruct.toWords BwenCertOutStruct.toWords
    DfsExpMem DfsProbTail
  rw [hPt.1, hPt.2.1, hPt.2.2.1, hPt.2.2.2.1, hPt.2.2.2.2.1, hPt.2.2.2.2.2.1, hPt.2.2.2.2.2.2]
  constructor <;> intro h <;> exact sep_cast h (by ac_rfl)

private theorem l0StateMem_split_cert (stPtr : BitVec 64) (st : BwenL0VsolvStateStruct) :
    BwenL0VsolvStateMem stPtr st =
      (BwenCertOutMem stPtr st.cert ⋆
        array64 (stPtr + 72#64)
          [st.pBetaBest, st.pBetaCand, st.pThetaCand, st.pRCand, st.pWork2n,
           st.pCurAssign, st.pStackBuf, st.bestPHi, st.minDLo, st.maxGapHi,
           st.nodesExplored]) := by
  unfold BwenL0VsolvStateMem BwenL0VsolvStateStruct.toWords BwenCertOutMem
  rw [array64_split_at stPtr _ 9 (by simp)]
  have h1 : (st.cert.toWords ++ [st.pBetaBest, st.pBetaCand, st.pThetaCand, st.pRCand,
      st.pWork2n, st.pCurAssign, st.pStackBuf, st.bestPHi, st.minDLo, st.maxGapHi,
      st.nodesExplored]).take 9 = st.cert.toWords := by
    rw [List.take_left' (by rfl)]
  have h2 : (st.cert.toWords ++ [st.pBetaBest, st.pBetaCand, st.pThetaCand, st.pRCand,
      st.pWork2n, st.pCurAssign, st.pStackBuf, st.bestPHi, st.minDLo, st.maxGapHi,
      st.nodesExplored]).drop 9 = [st.pBetaBest, st.pBetaCand, st.pThetaCand, st.pRCand,
      st.pWork2n, st.pCurAssign, st.pStackBuf, st.bestPHi, st.minDLo, st.maxGapHi,
      st.nodesExplored] := by
    rw [List.drop_left' (by rfl)]
  rw [h1, h2]

private theorem array_i8_split_at (a : BitVec 64) (xs : List (BitVec 8)) (k : Nat)
    (hk : k ≤ xs.length) :
    array (t := i8) a xs =
      (array (t := i8) a (xs.take k) ⋆
        array (t := i8) (a + BitVec.ofNat 64 k) (xs.drop k)) := by
  have hlen : (xs.take k).length = k := List.length_take_of_le hk
  have happ : xs = xs.take k ++ xs.drop k := (List.take_append_drop k xs).symm
  conv => lhs; rw [happ]
  rw [array_append, hlen]
  have h1 : i8.bytes = 1 := rfl
  simp only [h1, Nat.one_mul]

private theorem decodeStack_congr {p stride : Nat} (hp : p ≤ stride) {s1 s2 : List (BitVec 8)} :
    ∀ sp : Nat,
      (∀ idx < sp * stride, s1.getD idx 0#8 = s2.getD idx 0#8) →
      decodeStack p stride s1 sp = decodeStack p stride s2 sp
  | 0, _ => rfl
  | sp + 1, h => by
    unfold decodeStack
    have hsp : sp * stride ≤ (sp + 1) * stride := Nat.mul_le_mul_right stride (Nat.le_succ sp)
    have htail := decodeStack_congr hp sp (fun idx hlt => h idx (by omega))
    have hhead : decodeStackSlot p stride s1 sp = decodeStackSlot p stride s2 sp := by
      funext j; unfold decodeStackSlot
      have hsucc : (sp + 1) * stride = sp * stride + stride := Nat.succ_mul sp stride
      rw [h (sp * stride + j.val) (by omega)]
    rw [hhead, htail]

private theorem decodeStack_root {p stride : Nat} (sbs : List (BitVec 8))
    (h0 : ∀ j : Fin p, sbs.getD j.val 0#8 = 0#8) :
    decodeStack p stride sbs 1 = [fun _ => .undec] := by
  unfold decodeStack decodeStackSlot
  congr 1; funext j; simp only [Nat.zero_mul, Nat.zero_add, h0 j]; rfl

private theorem array_i8_slot_split {base : BitVec 64} {sbs : List (BitVec 8)}
    {p stride sp : Nat} (hlen : sbs.length = (p + 2) * stride)
    (hsp : sp < p + 2) (hstr : stride = bwenAlign8 p) (hpMax : p ≤ l0VsolvMaxP)
    {spBV strBV : BitVec 64} (hspBV : spBV.toNat = sp) (hstrBV : strBV.toNat = stride) :
    array (t := i8) base sbs =
      (array (t := i8) (base + spBV * strBV) ((sbs.drop (sp * stride)).take stride) ⋆
        (array (t := i8) base (sbs.take (sp * stride)) ⋆
          array (t := i8) (base + spBV * strBV + BitVec.ofNat 64 stride)
            ((sbs.drop (sp * stride)).drop stride))) := by
  have h1 : sp * stride ≤ sbs.length := by
    rw [hlen]; exact Nat.mul_le_mul_right stride (Nat.le_of_lt hsp)
  have h2 : sp * stride + stride ≤ sbs.length := by
    rw [hlen, ← Nat.succ_mul]; exact Nat.mul_le_mul_right stride hsp
  have haddr : base + BitVec.ofNat 64 (sp * stride) = base + spBV * strBV := by
    congr 1; apply BitVec.eq_of_toNat_eq
    unfold l0VsolvMaxP at hpMax; unfold bwenAlign8 at hstr
    have hlt : sp * stride < 2 ^ 30 := by
      have : sp * stride ≤ 4098 * 4104 := Nat.mul_le_mul (by omega) (by omega)
      omega
    simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, hspBV, hstrBV]
  rw [array_i8_split_at base sbs (sp * stride) h1,
    array_i8_split_at (base + BitVec.ofNat 64 (sp * stride))
      (sbs.drop (sp * stride)) stride (by simp; omega), haddr]
  ac_rfl

private theorem array_i8_two_slots_split {base : BitVec 64} {sbs : List (BitVec 8)}
    {p stride sp : Nat} (hlen : sbs.length = (p + 2) * stride)
    (hsp2 : sp + 2 ≤ p + 2) (hstr : stride = bwenAlign8 p) (hpMax : p ≤ l0VsolvMaxP)
    {spBV strBV : BitVec 64} (hspBV : spBV.toNat = sp) (hstrBV : strBV.toNat = stride) :
    array (t := i8) base sbs =
      (array (t := i8) (base + spBV * strBV) ((sbs.drop (sp * stride)).take stride) ⋆
        array (t := i8) (base + (spBV + 1#64) * strBV)
          ((sbs.drop ((sp + 1) * stride)).take stride) ⋆
        (array (t := i8) base (sbs.take (sp * stride)) ⋆
          array (t := i8) (base + (spBV + 1#64) * strBV + BitVec.ofNat 64 stride)
            (sbs.drop ((sp + 2) * stride)))) := by
  have h1 : sp * stride ≤ sbs.length := by
    rw [hlen]; exact Nat.mul_le_mul_right stride (by omega)
  have h2 : (sp + 1) * stride ≤ sbs.length := by
    rw [hlen]; exact Nat.mul_le_mul_right stride (by omega)
  have h3 : (sp + 2) * stride ≤ sbs.length := by
    rw [hlen]; exact Nat.mul_le_mul_right stride hsp2
  have hsucc1 : sp * stride + stride = (sp + 1) * stride := (Nat.succ_mul sp stride).symm
  have hsucc2 : (sp + 1) * stride + stride = (sp + 2) * stride :=
    (Nat.succ_mul (sp + 1) stride).symm
  have hlt1 : (sp + 2) * stride < 2 ^ 30 := by
    unfold l0VsolvMaxP at hpMax; unfold bwenAlign8 at hstr
    have : (sp + 2) * stride ≤ 4098 * 4104 := Nat.mul_le_mul (by omega) (by omega)
    omega
  have haddr0 : base + BitVec.ofNat 64 (sp * stride) = base + spBV * strBV := by
    congr 1; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, hspBV, hstrBV]
  have haddr1 : base + BitVec.ofNat 64 (sp * stride) + BitVec.ofNat 64 stride =
      base + (spBV + 1#64) * strBV := by
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
    have hsp1 : (spBV + 1#64).toNat = sp + 1 := by
      unfold l0VsolvMaxP at hpMax; bv_omega
    simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, hsp1, hstrBV]
    omega
  rw [array_i8_split_at base sbs (sp * stride) h1,
    array_i8_split_at (base + BitVec.ofNat 64 (sp * stride))
      (sbs.drop (sp * stride)) stride (by simp; omega),
    array_i8_split_at (base + BitVec.ofNat 64 (sp * stride) + BitVec.ofNat 64 stride)
      ((sbs.drop (sp * stride)).drop stride) stride (by simp [List.drop_drop]; omega)]
  simp only [List.drop_drop, hsucc1, hsucc2]
  rw [haddr1, haddr0]; ac_rfl

private theorem array_i8_two_slots_rejoin {base : BitVec 64} {sbs c1 c0 : List (BitVec 8)}
    {p stride sp : Nat} (hlen : sbs.length = (p + 2) * stride)
    (hc1 : c1.length = stride) (hc0 : c0.length = stride)
    (hsp2 : sp + 2 ≤ p + 2) (hstr : stride = bwenAlign8 p) (hpMax : p ≤ l0VsolvMaxP)
    {spBV strBV : BitVec 64} (hspBV : spBV.toNat = sp) (hstrBV : strBV.toNat = stride) :
    let sbs' := sbs.take (sp * stride) ++ c1 ++ c0 ++ sbs.drop ((sp + 2) * stride)
    sbs'.length = (p + 2) * stride ∧
    (∀ idx < sp * stride, sbs'.getD idx 0#8 = sbs.getD idx 0#8) ∧
    (∀ j : Fin p, sbs'.getD (sp * stride + j.val) 0#8 = c1.getD j.val 0#8) ∧
    (∀ j : Fin p, sbs'.getD ((sp + 1) * stride + j.val) 0#8 = c0.getD j.val 0#8) ∧
    array (t := i8) base sbs' =
      (array (t := i8) (base + spBV * strBV) c1 ⋆
        array (t := i8) (base + (spBV + 1#64) * strBV) c0 ⋆
        (array (t := i8) base (sbs.take (sp * stride)) ⋆
          array (t := i8) (base + (spBV + 1#64) * strBV + BitVec.ofNat 64 stride)
            (sbs.drop ((sp + 2) * stride)))) := by
  intro sbs'
  have hpLeStr : p ≤ stride := by rw [hstr]; unfold bwenAlign8; omega
  have h1 : sp * stride ≤ sbs.length := by
    rw [hlen]; exact Nat.mul_le_mul_right stride (by omega)
  have h3 : (sp + 2) * stride ≤ sbs.length := by
    rw [hlen]; exact Nat.mul_le_mul_right stride hsp2
  have hsucc1 : sp * stride + stride = (sp + 1) * stride := (Nat.succ_mul sp stride).symm
  have hsucc2 : (sp + 1) * stride + stride = (sp + 2) * stride :=
    (Nat.succ_mul (sp + 1) stride).symm
  have htakeL : (sbs.take (sp * stride)).length = sp * stride := List.length_take_of_le h1
  have hlen' : sbs'.length = (p + 2) * stride := by
    dsimp only [sbs']
    simp only [List.length_append, htakeL, hc1, hc0, List.length_drop, hlen]; omega
  refine ⟨hlen', ?_, ?_, ?_, ?_⟩
  · intro idx hlt; dsimp only [sbs']
    simp only [List.getD_eq_getElem?_getD, List.append_assoc]
    rw [List.getElem?_append_left (by omega), List.getElem?_take_of_lt hlt]
  · intro j; dsimp only [sbs']
    simp only [List.getD_eq_getElem?_getD, List.append_assoc]
    rw [List.getElem?_append_right (by omega), htakeL, Nat.add_sub_cancel_left,
      List.getElem?_append_left (by omega)]
  · intro j; dsimp only [sbs']
    simp only [List.getD_eq_getElem?_getD, List.append_assoc]
    rw [List.getElem?_append_right (by omega), htakeL,
      show (sp + 1) * stride + j.val - sp * stride = stride + j.val by omega,
      List.getElem?_append_right (by omega), hc1, Nat.add_sub_cancel_left,
      List.getElem?_append_left (by omega)]
  · have hsp1 : (spBV + 1#64).toNat = sp + 1 := by
      unfold l0VsolvMaxP at hpMax; bv_omega
    have hlt1 : (sp + 2) * stride < 2 ^ 30 := by
      unfold l0VsolvMaxP at hpMax; unfold bwenAlign8 at hstr
      have : (sp + 2) * stride ≤ 4098 * 4104 := Nat.mul_le_mul (by omega) (by omega)
      omega
    have haddr0 : base + BitVec.ofNat 64 (sp * stride) = base + spBV * strBV := by
      congr 1; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, hspBV, hstrBV]
    have haddr1 : base + BitVec.ofNat 64 (sp * stride) + BitVec.ofNat 64 stride =
        base + (spBV + 1#64) * strBV := by
      rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, hsp1, hstrBV]; omega
    dsimp only [sbs']
    rw [array_append, array_append, array_append]
    have hs0 : i8.bytes = 1 := rfl
    simp only [htakeL, hc1, hc0, List.length_append, hs0, Nat.one_mul]
    have h1a : base + BitVec.ofNat 64 (sp * stride + stride) =
        base + (spBV + 1#64) * strBV := by
      rw [← haddr1, BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have h2a : base + BitVec.ofNat 64 (sp * stride + stride + stride) =
        base + (spBV + 1#64) * strBV + BitVec.ofNat 64 stride := by
      rw [← h1a, BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    rw [haddr0, h1a, h2a]; ac_rfl

private theorem decodeStack_push2 {p stride sp : Nat} (hp : p ≤ stride)
    {sbs sbs' c1 c0 : List (BitVec 8)} {a : Fin p → NodeState} {jB : Fin p}
    (hpre : ∀ idx < sp * stride, sbs'.getD idx 0#8 = sbs.getD idx 0#8)
    (hc1s : ∀ k : Fin p, sbs'.getD (sp * stride + k.val) 0#8 = c1.getD k.val 0#8)
    (hc0s : ∀ k : Fin p, sbs'.getD ((sp + 1) * stride + k.val) 0#8 = c0.getD k.val 0#8)
    (hc1 : ∀ k : Fin p, decodeNodeState (c1.getD k.val 0#8) = setAssign a jB .fixed1 k)
    (hc0 : ∀ k : Fin p, decodeNodeState (c0.getD k.val 0#8) = setAssign a jB .fixed0 k) :
    decodeStack p stride sbs' (sp + 2) =
      setAssign a jB .fixed0 :: setAssign a jB .fixed1 :: decodeStack p stride sbs sp := by
  change decodeStackSlot p stride sbs' (sp + 1) ::
    decodeStackSlot p stride sbs' sp :: decodeStack p stride sbs' sp = _
  rw [decodeStack_congr hp sp hpre]
  congr 1
  · funext k; unfold decodeStackSlot; rw [hc0s k, hc0 k]
  · congr 1; funext k; unfold decodeStackSlot; rw [hc1s k, hc1 k]

private def DfsCompPre (P : UnifiedProb) (lam0 : RVec P.p)
    (tol maxNodes leafIters : BitVec 64) : Prop :=
  ∃ (loVal hiVal : RVec P.p)
    (hlo : ∀ j, P.lo j = some (loVal j)) (hhi : ∀ j, P.hi j = some (hiVal j))
    (hcurv : ∀ j : Fin P.p, 0 < finSum (fun i => ratSq (P.X i j)) + P.rho j)
    (Rg : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv)) (M_lam0 : Rat),
    L0CompleteRegime P lam0 loVal hiVal hlo hhi hcurv Rg M_lam0 ∧
    2 ^ (P.p + 1) - 1 ≤ maxNodes.toNat ∧
    l0LeafFpFloor Rg M_lam0 < f64ValRat tol ∧
    l0LeafIterBound Rg M_lam0 (f64ValRat tol) ≤ leafIters.toNat

private def ValidNodeByte (b : BitVec 8) : Prop := b = 0#8 ∨ b = 1#8 ∨ b = 2#8

private def AssignBytesValid (p : Nat) (bs : List (BitVec 8)) : Prop :=
  ∀ j : Fin p, ValidNodeByte (bs.getD j.val 0#8)

private def StackBytesValid (p stride : Nat) (sbs : List (BitVec 8)) (sp : Nat) : Prop :=
  ∀ k, k < sp → ∀ j : Fin p, ValidNodeByte (sbs.getD (k * stride + j.val) 0#8)

private theorem validNodeByte_eq_zero_iff {b : BitVec 8} (hv : ValidNodeByte b) :
    b = 0#8 ↔ decodeNodeState b = .undec := by
  rcases hv with rfl | rfl | rfl <;> decide

private theorem decodeStack_ne_nil_of_pos {p stride : Nat} (sbs : List (BitVec 8))
    {sp : Nat} (h : 0 < sp) : decodeStack p stride sbs sp ≠ [] := by
  cases sp with
  | zero => omega
  | succ k => simp [decodeStack]

private theorem decodeStackSlot_root {p stride : Nat} (sbs : List (BitVec 8))
    (h0 : ∀ j : Fin p, sbs.getD j.val 0#8 = 0#8) :
    decodeStackSlot p stride sbs 0 = fun _ => .undec := by
  funext j; unfold decodeStackSlot; simp only [Nat.zero_mul, Nat.zero_add, h0 j]; rfl

private theorem stackBytesValid_init {p stride : Nat} (sbs : List (BitVec 8))
    (h0 : ∀ j : Fin p, sbs.getD j.val 0#8 = 0#8) : StackBytesValid p stride sbs 1 := by
  intro k hk j
  have hk0 : k = 0 := by omega
  subst hk0; simp only [Nat.zero_mul, Nat.zero_add, h0 j]; exact Or.inl rfl

private theorem stackBytesValid_pop {p stride : Nat} {sbs : List (BitVec 8)} {sp : Nat}
    (h : StackBytesValid p stride sbs sp) : StackBytesValid p stride sbs (sp - 1) :=
  fun k hk => h k (by omega)

private theorem stackBytesValid_push2 {p stride sp : Nat}
    {sbs sbs' c1 c0 : List (BitVec 8)}
    (hPrev : StackBytesValid p stride sbs sp)
    (hpre : ∀ idx < sp * stride, sbs'.getD idx 0#8 = sbs.getD idx 0#8)
    (hpLe : p ≤ stride)
    (hc1s : ∀ k : Fin p, sbs'.getD (sp * stride + k.val) 0#8 = c1.getD k.val 0#8)
    (hc0s : ∀ k : Fin p, sbs'.getD ((sp + 1) * stride + k.val) 0#8 = c0.getD k.val 0#8)
    (hc1V : AssignBytesValid p c1) (hc0V : AssignBytesValid p c0) :
    StackBytesValid p stride sbs' (sp + 2) := by
  intro k hk j
  by_cases hk1 : k < sp
  · have hlt : k * stride + j.val < sp * stride := by
      have h1 : (k + 1) * stride ≤ sp * stride := Nat.mul_le_mul_right stride hk1
      rw [Nat.succ_mul] at h1; omega
    rw [hpre _ hlt]; exact hPrev k hk1 j
  · by_cases hk2 : k = sp
    · subst hk2; rw [hc1s j]; exact hc1V j
    · have hk3 : k = sp + 1 := by omega
      subst hk3; rw [hc0s j]; exact hc0V j

private theorem dfs_leaf_iters_eq (flags : BitVec 64) :
    let li1 : BitVec 64 := if (flags >>> 16#64) = 0#64 then 256#64 else flags >>> 16#64
    (if (4096#64 : BitVec 64).ult li1 then 4096#64 else li1).toNat =
      l0VsolvEffLeafIters flags := by
  unfold l0VsolvEffLeafIters l0VsolvDefLeafIters l0VsolvMaxLeafIters
  have hsh : (flags >>> 16#64) = (flags >>> 16) := rfl
  dsimp only
  rw [hsh]
  by_cases h0 : (flags >>> 16) = 0#64
  · simp [h0]
  · simp only [h0, ↓reduceIte]
    by_cases hgt : (4096#64 : BitVec 64).ult (flags >>> 16)
    · simp only [hgt, ↓reduceIte]
      have hlt : 4096 < (flags >>> 16).toNat := by simpa [BitVec.ult] using hgt
      change 4096 = min (flags >>> 16).toNat 4096
      omega
    · simp only [hgt, Bool.false_eq_true, ↓reduceIte]
      have hle : (flags >>> 16).toNat ≤ 4096 := by
        have : ¬(4096 < (flags >>> 16).toNat) := by simpa [BitVec.ult] using hgt
        omega
      omega

/-! ## 2. Structural Sub-ASTs (`c0_subexpr!`) for the DFS Phases -/

private c0_subexpr! dfsLoopSub from bwen_l0_vsolv_dfs_core_body at
  [to_group 1, body 0, to_group 1, body 0, to_group 1, body 0, to_jnz 1, jnzF,
   to_call "bwen_l0_vsolv_leaf_primal_upper", callSkip 1, to_jnz 1, jnzT]

private c0_subexpr! dfsIncSub from dfsLoopSub at
  [to_group 1, body 0, to_group 1, entry, to_jnz 1, jnzT, to_jnz 1, jnzT,
   to_group 1, body 0, to_jnz 1, jnzF, to_call "bwen_l0_vsolv_node_propose", callSkip 1]

private c0_subexpr! dfsDualSub from dfsIncSub at
  [to_group 1, body 0]

private c0_subexpr! dfsBranchSub from dfsDualSub at
  [to_group 1, body 0]

private c0_subexpr! dfsPushSub from dfsBranchSub at
  [to_group 1, entry, to_jnz 1, jnzF, to_group 1, body 0, to_jnz 1, jnzF,
   to_group 1, entry, to_jnz 1, jnzF, to_jnz 1, jnzF, to_group 1]

/-! ## 3. Phase 4b: `dfs_push_wp` (Copy `cur_assign` to Two Child Slots & Push) -/

set_option maxHeartbeats 400000 in
private theorem dfs_push_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {probPtr lam0Ptr stPtr tol pBV sp sp1 bestJ child1Ptr child0Ptr : BitVec 64}
    {Jif : Cont [i64, i64]}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb} {lam0 : RVec P.p}
    {lam0Ws : List (BitVec 64)} {st0 stA : BwenL0VsolvStateStruct}
    {sbL sbA : L0VsolvBufs} {R : Mem 64 → Prop} {mA : Mem 64}
    (hVal : ValidatedProb ps pb P) (hL0Val : L0ValidProb P lam0)
    (hpBV : pBV = ps.p) (hsp1Def : sp1 = sp - 1#64)
    (hc1Def : child1Ptr = st0.pStackBuf + sp1 * ((ps.p + 7#64) &&& ~~~7#64))
    (hc0Def : child0Ptr = st0.pStackBuf + (sp1 + 1#64) * ((ps.p + 7#64) &&& ~~~7#64))
    (hspPos : 0 < sp.toNat) (hspLe : sp.toNat ≤ P.p + 2)
    (hbjLt : bestJ.toNat < P.p) (hsp2Le : sp1.toNat + 2 ≤ P.p + 2)
    (hWfA : L0VsolvBufsWf P.n P.p sbA) (hPtA : DfsPtEq stA st0)
    (hStkA : sbA.stackBs = sbL.stackBs)
    (hCurV : AssignBytesValid P.p sbA.curAssignBs)
    (hStkV : StackBytesValid P.p (bwenAlign8 P.p) sbL.stackBs sp.toNat)
    (hDepth : StackDepthInv (decodeStackSlot P.p (bwenAlign8 P.p) sbL.stackBs) sp.toNat)
    (hNodPos : 1 ≤ stA.nodesExplored.toNat)
    (hPot : stA.nodesExplored.toNat - 1 +
      stackPotential (decodeStackSlot P.p (bwenAlign8 P.p) sbL.stackBs sp1.toNat ::
        decodeStack P.p (bwenAlign8 P.p) sbL.stackBs sp1.toNat) ≤ 2 ^ (P.p + 1) - 1)
    (hScr : ∀ k : Fin P.p, decodeAssign P.p sbA.curAssignBs k = .undec →
      decodeStackSlot P.p (bwenAlign8 P.p) sbL.stackBs sp1.toNat k = .undec)
    (hBjUndec : decodeAssign P.p sbA.curAssignBs ⟨bestJ.toNat, hbjLt⟩ = .undec)
    (hBestFA : f64IsFinite stA.bestPHi = true)
    (hBetaFA : ∀ q : Fin P.p, f64IsFinite (sbA.betaBestWs.getD q.val 0#64) = true)
    (hInvOpen : UnifiedL0OpenStackInv P lam0 (fun q => f64ValRat (sbA.betaBestWs.getD q.val 0#64))
      (f64ValRat stA.bestPHi) (f64ValRat tol)
      (decodeAssign P.p sbA.curAssignBs ::
        decodeStack P.p (bwenAlign8 P.p) sbL.stackBs sp1.toNat))
    (hmAExp : DfsExpMem probPtr lam0Ptr stPtr ps pb lam0Ws st0 stA sbA R mA)
    (hJback : ∀ (jN spN : BitVec 64) (stN' : BwenL0VsolvStateStruct)
      (sbN' : L0VsolvBufs) (mN' : Mem 64),
      spN.toNat ≤ P.p + 2 → L0VsolvBufsWf P.n P.p sbN' →
      stN'.nodesExplored = stA.nodesExplored → DfsPtEq stN' st0 →
      StackBytesValid P.p (bwenAlign8 P.p) sbN'.stackBs spN.toNat →
      StackDepthInv (decodeStackSlot P.p (bwenAlign8 P.p) sbN'.stackBs) spN.toNat →
      stN'.nodesExplored.toNat +
        stackPotential (decodeStack P.p (bwenAlign8 P.p) sbN'.stackBs spN.toNat) ≤
        2 ^ (P.p + 1) - 1 →
      f64IsFinite stN'.bestPHi = true →
      (∀ q : Fin P.p, f64IsFinite (sbN'.betaBestWs.getD q.val 0#64) = true) →
      UnifiedL0OpenStackInv P lam0 (fun q => f64ValRat (sbN'.betaBestWs.getD q.val 0#64))
        (f64ValRat stN'.bestPHi) (f64ValRat tol)
        (decodeStack P.p (bwenAlign8 P.p) sbN'.stackBs spN.toNat) →
      (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
        L0VsolvStateMem stPtr stN' sbN' ⋆ R) mN' →
      Jif (jN, spN, ()) mN') :
    wp Γ Q X (dfsPushSub stPtr pBV sp1 bestJ (Jif, ()) child1Ptr child0Ptr) mA := by
  subst hpBV hsp1Def hc1Def hc0Def
  have hPp : ps.p.toNat = P.p := hVal.2.1
  have hPpMax : P.p ≤ l0VsolvMaxP := hL0Val.2.2.1
  let stride := bwenAlign8 P.p
  have hpLeStr : P.p ≤ stride := by dsimp only [stride]; unfold bwenAlign8; omega
  let strideBV : BitVec 64 := (ps.p + 7#64) &&& ~~~7#64
  have hStrBv : strideBV.toNat = stride := by
    dsimp only [strideBV, stride]
    rw [bwenAlign8_bv_eq ps.p (by unfold l0VsolvMaxP at hPpMax; omega), hPp]
  let sp1 : BitVec 64 := sp - 1#64
  have hsp1ToNat : sp1.toNat = sp.toNat - 1 := by dsimp only [sp1]; bv_omega
  have hcurLA : sbA.curAssignBs.length = stride := hWfA.2.2.2.2.2.1
  have hTwo := array_i8_two_slots_split (base := st0.pStackBuf)
    hWfA.2.2.2.2.2.2 hsp2Le rfl hPpMax rfl hStrBv
  let c1Init := (sbA.stackBs.drop (sp1.toNat * stride)).take stride
  let c0Init := (sbA.stackBs.drop ((sp1.toNat + 1) * stride)).take stride
  have hc1L0 : c1Init.length = stride := by
    dsimp only [c1Init]
    simp only [List.length_take, List.length_drop, hWfA.2.2.2.2.2.2]
    have h1 : (sp1.toNat + 1) * stride = sp1.toNat * stride + stride :=
      Nat.succ_mul sp1.toNat stride
    have h2 : (sp1.toNat + 1) * stride ≤ (P.p + 2) * stride :=
      Nat.mul_le_mul_right stride (by omega)
    have h3 : (P.p + 2) * bwenAlign8 P.p = (P.p + 2) * stride := rfl
    omega
  have hc0L0 : c0Init.length = stride := by
    dsimp only [c0Init]
    simp only [List.length_take, List.length_drop, hWfA.2.2.2.2.2.2]
    have h1 : (sp1.toNat + 2) * stride = (sp1.toNat + 1) * stride + stride :=
      Nat.succ_mul (sp1.toNat + 1) stride
    have h2 : (sp1.toNat + 2) * stride ≤ (P.p + 2) * stride :=
      Nat.mul_le_mul_right stride hsp2Le
    have h3 : (P.p + 2) * bwenAlign8 P.p = (P.p + 2) * stride := rfl
    omega
  unfold DfsExpMem at hmAExp
  have hmATwo :
      (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
          ps.pRho, ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆
        array64 stPtr [stA.cert.D_lo, stA.cert.P_hi, stA.cert.gap_hi, stA.cert.rad_hi,
          stA.cert.tmp_lo, stA.cert.tmp_hi, stA.cert.certified, stA.cert.screenedCount,
          stA.cert.errCode, st0.pBetaBest, st0.pBetaCand, st0.pThetaCand, st0.pRCand,
          st0.pWork2n, st0.pCurAssign, st0.pStackBuf, stA.bestPHi, stA.minDLo,
          stA.maxGapHi, stA.nodesExplored] ⋆
        array64 st0.pBetaBest sbA.betaBestWs ⋆ array64 st0.pBetaCand sbA.betaCandWs ⋆
        array64 st0.pThetaCand sbA.thetaCandWs ⋆ array64 st0.pRCand sbA.rCandWs ⋆
        array64 st0.pWork2n sbA.w2nWs ⋆ array (t := i8) st0.pCurAssign sbA.curAssignBs ⋆
        array (t := i8) (st0.pStackBuf + sp1 * strideBV) c1Init ⋆
        array (t := i8) (st0.pStackBuf + (sp1 + 1#64) * strideBV) c0Init ⋆
        ((array (t := i8) st0.pStackBuf (sbA.stackBs.take (sp1.toNat * stride)) ⋆
          array (t := i8) (st0.pStackBuf + (sp1 + 1#64) * strideBV + BitVec.ofNat 64 stride)
            (sbA.stackBs.drop ((sp1.toNat + 2) * stride))) ⋆
         DfsProbTail lam0Ptr ps pb lam0Ws R)) mA := by
    dsimp only [c1Init, c0Init, stride, strideBV, sp1] at hTwo hmAExp ⊢
    rw [hTwo] at hmAExp; framecalc
  clear hmAExp
  unfold dfsPushSub
  refine wp_loop_inv (ts := [i64])
    (fun (j2, ()) mP2 =>
      j2.toNat ≤ P.p ∧
      ∃ (c1 c0 : List (BitVec 8)),
        c1.length = stride ∧ c0.length = stride ∧
        (∀ q : Fin P.p, q.val < j2.toNat →
          c1.getD q.val 0#8 = sbA.curAssignBs.getD q.val 0#8 ∧
          c0.getD q.val 0#8 = sbA.curAssignBs.getD q.val 0#8) ∧
        (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
            ps.pRho, ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆
          array64 stPtr [stA.cert.D_lo, stA.cert.P_hi, stA.cert.gap_hi, stA.cert.rad_hi,
            stA.cert.tmp_lo, stA.cert.tmp_hi, stA.cert.certified, stA.cert.screenedCount,
            stA.cert.errCode, st0.pBetaBest, st0.pBetaCand, st0.pThetaCand, st0.pRCand,
            st0.pWork2n, st0.pCurAssign, st0.pStackBuf, stA.bestPHi, stA.minDLo,
            stA.maxGapHi, stA.nodesExplored] ⋆
          array64 st0.pBetaBest sbA.betaBestWs ⋆ array64 st0.pBetaCand sbA.betaCandWs ⋆
          array64 st0.pThetaCand sbA.thetaCandWs ⋆ array64 st0.pRCand sbA.rCandWs ⋆
          array64 st0.pWork2n sbA.w2nWs ⋆ array (t := i8) st0.pCurAssign sbA.curAssignBs ⋆
          array (t := i8) (st0.pStackBuf + sp1 * strideBV) c1 ⋆
          array (t := i8) (st0.pStackBuf + (sp1 + 1#64) * strideBV) c0 ⋆
          ((array (t := i8) st0.pStackBuf (sbA.stackBs.take (sp1.toNat * stride)) ⋆
            array (t := i8) (st0.pStackBuf + (sp1 + 1#64) * strideBV + BitVec.ofNat 64 stride)
              (sbA.stackBs.drop ((sp1.toNat + 2) * stride))) ⋆
           DfsProbTail lam0Ptr ps pb lam0Ws R)) mP2)
    (fun (j2, ()) _ => P.p - j2.toNat)
    (fun Jp hJp => ?_) (fun Jp (j2, ()) mP2 hinvP2 ihP2 => ?_)
  · sym =>
      fsteps_nogrp
      tactic =>
        exact ⟨Nat.zero_le _, c1Init, c0Init, hc1L0, hc0L0, fun _ h => by simp at h, hmATwo⟩
  · rcases hinvP2 with ⟨hjLe2, c1, c0, hc1L, hc0L, hcEq, hmP2⟩
    sym =>
      fsteps_nogrp
      · tactic =>
          have hjLt : j2.toNat < P.p := by omega
          have hj1 := bv64_add1_toNat j2 (by unfold l0VsolvMaxP at hPpMax; omega)
          rw [hj1]; omega
      · tactic =>
          have hjLt : j2.toNat < P.p := by omega
          have hj1 := bv64_add1_toNat j2 (by unfold l0VsolvMaxP at hPpMax; omega)
          let v := sbA.curAssignBs[j2.toNat]'(by omega)
          refine ⟨by rw [hj1]; omega, c1.set j2.toNat v, c0.set j2.toNat v,
            by simp [hc1L], by simp [hc0L], fun q hq => ?_, by framecalc⟩
          rw [hj1] at hq
          by_cases hqj : q.val = j2.toNat
          · have hvE : v = sbA.curAssignBs.getD q.val 0#8 :=
              getElem_eq_getD sbA.curAssignBs 0#8 (by omega) hqj.symm
            rw [← hvE]
            simp [List.getD_eq_getElem?_getD, hqj,
              show j2.toNat < c1.length by omega, show j2.toNat < c0.length by omega]
          · have hne : j2.toNat ≠ q.val := by omega
            simp only [List.getD_eq_getElem?_getD, List.getElem?_set_ne hne]
            exact hcEq q (by omega)
      · tactic =>
          let c1' := c1.set bestJ.toNat 2#8
          let c0' := c0.set bestJ.toNat 1#8
          have hc1'L : c1'.length = stride := by simp [c1', hc1L]
          have hc0'L : c0'.length = stride := by simp [c0', hc0L]
          obtain ⟨hStk'L, hPre, hc1s, hc0s, hRej⟩ :=
            array_i8_two_slots_rejoin (base := st0.pStackBuf)
              hWfA.2.2.2.2.2.2 hc1'L hc0'L hsp2Le rfl hPpMax rfl hStrBv
          let sbs' := sbA.stackBs.take (sp1.toNat * stride) ++ c1' ++ c0' ++
            sbA.stackBs.drop ((sp1.toNat + 2) * stride)
          let sbNext : L0VsolvBufs := { sbA with stackBs := sbs' }
          have hspNext : (sp1 + 2#64).toNat = sp1.toNat + 2 := by
            have := bv64_add_toNat sp1 2#64
              (by simp only [BitVec.toNat_ofNat]; unfold l0VsolvMaxP at hPpMax; omega)
            simp only [BitVec.toNat_ofNat] at this; omega
          have hDecPush :
              decodeStack P.p stride sbs' (sp1 + 2#64).toNat =
                setAssign (decodeAssign P.p sbA.curAssignBs) ⟨bestJ.toNat, hbjLt⟩ .fixed0 ::
                setAssign (decodeAssign P.p sbA.curAssignBs) ⟨bestJ.toNat, hbjLt⟩ .fixed1 ::
                decodeStack P.p stride sbL.stackBs sp1.toNat := by
            rw [hspNext, ← hStkA]
            refine decodeStack_push2 hpLeStr hPre hc1s hc0s (fun q => ?_) (fun q => ?_)
            · unfold setAssign
              by_cases hq : q = ⟨bestJ.toNat, hbjLt⟩
              · subst hq
                have hg : c1'.getD bestJ.toNat 0#8 = 2#8 := by
                  simp [c1', List.getD_eq_getElem?_getD, show bestJ.toNat < c1.length by omega]
                rw [hg]; simp [decodeNodeState]
              · have hne : bestJ.toNat ≠ q.val := fun h => hq (Fin.ext h.symm)
                have hg : c1'.getD q.val 0#8 = c1.getD q.val 0#8 := by
                  simp [c1', List.getD_eq_getElem?_getD, List.getElem?_set_ne hne]
                rw [hg, (hcEq q (by omega)).1]; simp [hq, decodeAssign]
            · unfold setAssign
              by_cases hq : q = ⟨bestJ.toNat, hbjLt⟩
              · subst hq
                have hg : c0'.getD bestJ.toNat 0#8 = 1#8 := by
                  simp [c0', List.getD_eq_getElem?_getD, show bestJ.toNat < c0.length by omega]
                rw [hg]; simp [decodeNodeState]
              · have hne : bestJ.toNat ≠ q.val := fun h => hq (Fin.ext h.symm)
                have hg : c0'.getD q.val 0#8 = c0.getD q.val 0#8 := by
                  simp [c0', List.getD_eq_getElem?_getD, List.getElem?_set_ne hne]
                rw [hg, (hcEq q (by omega)).2]; simp [hq, decodeAssign]
          have hInvNext : UnifiedL0OpenStackInv P lam0
              (fun q => f64ValRat (sbNext.betaBestWs.getD q.val 0#64))
              (f64ValRat stA.bestPHi) (f64ValRat tol)
              (decodeStack P.p stride sbNext.stackBs (sp1 + 2#64).toNat) := by
            dsimp only [sbNext]; rw [hDecPush]
            exact unifiedL0_stack_branch hInvOpen ⟨bestJ.toNat, hbjLt⟩
          have hc1V : AssignBytesValid P.p c1' := fun q => by
            by_cases hq : q.val = bestJ.toNat
            · rw [hq]; simp only [c1', List.getD_eq_getElem?_getD,
                List.getElem?_set_self (by omega : bestJ.toNat < c1.length)]
              exact Or.inr (Or.inr rfl)
            · have hne : bestJ.toNat ≠ q.val := by omega
              simp only [c1', List.getD_eq_getElem?_getD, List.getElem?_set_ne hne]
              rw [← List.getD_eq_getElem?_getD, (hcEq q (by omega)).1]; exact hCurV q
          have hc0V : AssignBytesValid P.p c0' := fun q => by
            by_cases hq : q.val = bestJ.toNat
            · rw [hq]; simp only [c0', List.getD_eq_getElem?_getD,
                List.getElem?_set_self (by omega : bestJ.toNat < c0.length)]
              exact Or.inr (Or.inl rfl)
            · have hne : bestJ.toNat ≠ q.val := by omega
              simp only [c0', List.getD_eq_getElem?_getD, List.getElem?_set_ne hne]
              rw [← List.getD_eq_getElem?_getD, (hcEq q (by omega)).2]; exact hCurV q
          have hStkVNext : StackBytesValid P.p stride sbNext.stackBs (sp1 + 2#64).toNat := by
            dsimp only [sbNext]; rw [hspNext]
            exact stackBytesValid_push2 (hStkA ▸ hsp1ToNat ▸ stackBytesValid_pop hStkV)
              hPre hpLeStr hc1s hc0s hc1V hc0V
          have hDepthNext :
              StackDepthInv (decodeStackSlot P.p stride sbNext.stackBs) (sp1 + 2#64).toNat := by
            dsimp only [sbNext]; rw [hspNext, hsp1ToNat]
            refine stackDepthInv_push2 hDepth hspPos (hsp1ToNat ▸ hScr) hBjUndec
              (fun k hk => by
                funext q; unfold decodeStackSlot
                have hlt : k * stride + q.val < sp1.toNat * stride := by
                  have h1 : (k + 1) * stride ≤ sp1.toNat * stride :=
                    Nat.mul_le_mul_right stride (by omega)
                  rw [Nat.succ_mul] at h1; omega
                rw [hPre _ hlt, hStkA])
              (by funext q; unfold decodeStackSlot; rw [← hsp1ToNat, hc1s q]
                  unfold setAssign
                  by_cases hq : q = ⟨bestJ.toNat, hbjLt⟩
                  · subst hq
                    have hg : c1'.getD bestJ.toNat 0#8 = 2#8 := by
                      simp [c1', List.getD_eq_getElem?_getD, show bestJ.toNat < c1.length by omega]
                    rw [hg]; simp [decodeNodeState]
                  · have hne : bestJ.toNat ≠ q.val := fun h => hq (Fin.ext h.symm)
                    have hg : c1'.getD q.val 0#8 = c1.getD q.val 0#8 := by
                      simp [c1', List.getD_eq_getElem?_getD, List.getElem?_set_ne hne]
                    rw [hg, (hcEq q (by omega)).1]; simp [hq, decodeAssign])
              (by funext q; unfold decodeStackSlot
                  have hspEq : sp.toNat = sp1.toNat + 1 := by omega
                  rw [hspEq, hc0s q]; unfold setAssign
                  by_cases hq : q = ⟨bestJ.toNat, hbjLt⟩
                  · subst hq
                    have hg : c0'.getD bestJ.toNat 0#8 = 1#8 := by
                      simp [c0', List.getD_eq_getElem?_getD, show bestJ.toNat < c0.length by omega]
                    rw [hg]; simp [decodeNodeState]
                  · have hne : bestJ.toNat ≠ q.val := fun h => hq (Fin.ext h.symm)
                    have hg : c0'.getD q.val 0#8 = c0.getD q.val 0#8 := by
                      simp [c0', List.getD_eq_getElem?_getD, List.getElem?_set_ne hne]
                    rw [hg, (hcEq q (by omega)).2]; simp [hq, decodeAssign])
          have hPotNext : stA.nodesExplored.toNat +
              stackPotential (decodeStack P.p stride sbNext.stackBs (sp1 + 2#64).toNat) ≤
              2 ^ (P.p + 1) - 1 := by
            dsimp only [sbNext]; rw [hDecPush]
            have hstep := stackPotential_screen_branch_le
              (decodeStack P.p stride sbL.stackBs sp1.toNat) hScr hBjUndec
            dsimp only [sp1, stride] at hPot hstep ⊢; omega
          refine hJback j2 (sp1 + 2#64) stA sbNext _ (by rw [hspNext]; exact hsp2Le)
            ⟨hWfA.1, hWfA.2.1, hWfA.2.2.1, hWfA.2.2.2.1, hWfA.2.2.2.2.1,
              hWfA.2.2.2.2.2.1, hStk'L⟩
            rfl hPtA hStkVNext hDepthNext hPotNext hBestFA hBetaFA hInvNext ?_
          refine (dfsFullMem_iff_expMem stA hPtA sbNext _).mpr ?_
          unfold DfsExpMem; dsimp only [sbNext]; rw [hRej]; framecalc

/-! ## 4. Phase 4a: `dfs_branch_wp` (`if (!pruned) { find best_j; push 2 children; }`) -/

set_option maxHeartbeats 500000 in
private theorem dfs_branch_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {probPtr lam0Ptr stPtr tol pBV strideBV stackCap leafIters maxNodes jVal sp sp1 : BitVec 64}
    {pruned : Bool} {Jtop : Cont [i64, i64]}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb} {lam0 : RVec P.p}
    {lam0Ws : List (BitVec 64)} {st0 stA : BwenL0VsolvStateStruct}
    {sbL sbA : L0VsolvBufs} {R : Mem 64 → Prop} {mA : Mem 64}
    (hLeafCert : Γ.Has "bwen_l0_vsolv_leaf_certify" bwenL0VsolvLeafCertifySpec)
    (hVal : ValidatedProb ps pb P) (hL0Val : L0ValidProb P lam0)
    (hlamLen : lam0Ws.length = P.p)
    (hlamVal : ∀ j : Fin P.p,
      f64IsFinite (lam0Ws.getD j.val 0#64) = true ∧ f64ValRat (lam0Ws.getD j.val 0#64) = lam0 j)
    (htolF : f64IsFinite tol = true) (htolNN : 0 ≤ f64ValRat tol)
    (hpBV : pBV = ps.p) (hStrDef : strideBV = (ps.p + 7#64) &&& ~~~7#64)
    (hCapDef : stackCap = ps.p + 2#64)
    (hsp1Def : sp1 = sp - 1#64) (hspPos : 0 < sp.toNat) (hspLe : sp.toNat ≤ P.p + 2)
    (hWfA : L0VsolvBufsWf P.n P.p sbA) (hPtA : DfsPtEq stA st0)
    (hStkA : sbA.stackBs = sbL.stackBs)
    (hCurV : AssignBytesValid P.p sbA.curAssignBs)
    (hStkV : StackBytesValid P.p (bwenAlign8 P.p) sbL.stackBs sp.toNat)
    (hDepth : StackDepthInv (decodeStackSlot P.p (bwenAlign8 P.p) sbL.stackBs) sp.toNat)
    (hNodPos : 1 ≤ stA.nodesExplored.toNat)
    (hPot : stA.nodesExplored.toNat - 1 +
      stackPotential (decodeStackSlot P.p (bwenAlign8 P.p) sbL.stackBs sp1.toNat ::
        decodeStack P.p (bwenAlign8 P.p) sbL.stackBs sp1.toNat) ≤ 2 ^ (P.p + 1) - 1)
    (hScr : ∀ k : Fin P.p, decodeAssign P.p sbA.curAssignBs k = .undec →
      decodeStackSlot P.p (bwenAlign8 P.p) sbL.stackBs sp1.toNat k = .undec)
    (hBestFA : f64IsFinite stA.bestPHi = true)
    (hBetaFA : ∀ q : Fin P.p, f64IsFinite (sbA.betaBestWs.getD q.val 0#64) = true)
    (hInvPr : pruned = true →
      UnifiedL0OpenStackInv P lam0 (fun q => f64ValRat (sbA.betaBestWs.getD q.val 0#64))
        (f64ValRat stA.bestPHi) (f64ValRat tol)
        (decodeStack P.p (bwenAlign8 P.p) sbL.stackBs sp1.toNat))
    (hInvUn : pruned = false →
      UnifiedL0OpenStackInv P lam0 (fun q => f64ValRat (sbA.betaBestWs.getD q.val 0#64))
        (f64ValRat stA.bestPHi) (f64ValRat tol)
        (decodeAssign P.p sbA.curAssignBs ::
          decodeStack P.p (bwenAlign8 P.p) sbL.stackBs sp1.toNat))
    (hmAFull : (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
      L0VsolvStateMem stPtr stA sbA ⋆ R) mA)
    (hQfail : ∀ (stE : BwenL0VsolvStateStruct) (sbE : L0VsolvBufs) (mE : Mem 64),
      L0VsolvBufsWf P.n P.p sbE → DfsPtEq stE st0 →
      (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
        L0VsolvStateMem stPtr stE sbE ⋆ R) mE →
      ¬DfsCompPre P lam0 tol maxNodes leafIters → Q (false, ()) mE)
    (hLoopBack : ∀ (jN spN : BitVec 64) (stN' : BwenL0VsolvStateStruct)
      (sbN' : L0VsolvBufs) (mN' : Mem 64),
      spN.toNat ≤ P.p + 2 → L0VsolvBufsWf P.n P.p sbN' →
      stN'.nodesExplored = stA.nodesExplored → DfsPtEq stN' st0 →
      StackBytesValid P.p (bwenAlign8 P.p) sbN'.stackBs spN.toNat →
      StackDepthInv (decodeStackSlot P.p (bwenAlign8 P.p) sbN'.stackBs) spN.toNat →
      stN'.nodesExplored.toNat +
        stackPotential (decodeStack P.p (bwenAlign8 P.p) sbN'.stackBs spN.toNat) ≤
        2 ^ (P.p + 1) - 1 →
      f64IsFinite stN'.bestPHi = true →
      (∀ q : Fin P.p, f64IsFinite (sbN'.betaBestWs.getD q.val 0#64) = true) →
      UnifiedL0OpenStackInv P lam0 (fun q => f64ValRat (sbN'.betaBestWs.getD q.val 0#64))
        (f64ValRat stN'.bestPHi) (f64ValRat tol)
        (decodeStack P.p (bwenAlign8 P.p) sbN'.stackBs spN.toNat) →
      (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
        L0VsolvStateMem stPtr stN' sbN' ⋆ R) mN' →
      Jtop (jN, spN, ()) mN') :
    wp Γ Q X (dfsBranchSub probPtr lam0Ptr stPtr tol pBV strideBV stackCap leafIters
      (Jtop, ()) sp1 jVal pruned) mA := by
  subst hpBV hStrDef hCapDef
  have hPp : ps.p.toNat = P.p := hVal.2.1
  have hPpMax : P.p ≤ l0VsolvMaxP := hL0Val.2.2.1
  let stride := bwenAlign8 P.p
  have hpLeStr : P.p ≤ stride := by dsimp only [stride]; unfold bwenAlign8; omega
  let strideBV : BitVec 64 := (ps.p + 7#64) &&& ~~~7#64
  have hStrBv : strideBV.toNat = stride := by
    dsimp only [strideBV, stride]
    rw [bwenAlign8_bv_eq ps.p (by unfold l0VsolvMaxP at hPpMax; omega), hPp]
  have hsp1ToNat : sp1.toNat = sp.toNat - 1 := by rw [hsp1Def]; bv_omega
  have hPotPrune : stA.nodesExplored.toNat +
      stackPotential (decodeStack P.p stride sbL.stackBs sp1.toNat) ≤ 2 ^ (P.p + 1) - 1 := by
    have hstep := stackPotential_prune_le (decodeStackSlot P.p stride sbL.stackBs sp1.toNat)
      (decodeStack P.p stride sbL.stackBs sp1.toNat)
    dsimp only [stride] at hPot hstep ⊢; omega
  unfold dfsBranchSub
  sym =>
    fstep
    ftactic =>
      have hJback : ∀ (jN spN : BitVec 64) (stN' : BwenL0VsolvStateStruct)
          (sbN' : L0VsolvBufs) (mN' : Mem 64),
          spN.toNat ≤ P.p + 2 → L0VsolvBufsWf P.n P.p sbN' →
          stN'.nodesExplored = stA.nodesExplored → DfsPtEq stN' st0 →
          StackBytesValid P.p stride sbN'.stackBs spN.toNat →
          StackDepthInv (decodeStackSlot P.p stride sbN'.stackBs) spN.toNat →
          stN'.nodesExplored.toNat +
            stackPotential (decodeStack P.p stride sbN'.stackBs spN.toNat) ≤
            2 ^ (P.p + 1) - 1 →
          f64IsFinite stN'.bestPHi = true →
          (∀ q : Fin P.p, f64IsFinite (sbN'.betaBestWs.getD q.val 0#64) = true) →
          UnifiedL0OpenStackInv P lam0 (fun q => f64ValRat (sbN'.betaBestWs.getD q.val 0#64))
            (f64ValRat stN'.bestPHi) (f64ValRat tol)
            (decodeStack P.p stride sbN'.stackBs spN.toNat) →
          (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
            L0VsolvStateMem stPtr stN' sbN' ⋆ R) mN' →
          J (jN, spN, ()) mN' := by
        intro jN spN stN' sbN' mN' hspN hWfN' hNodN' hPtN' hStkVN' hDepN' hPotN'
          hBestN' hBetaN' hInvN' hmN'
        apply hJ (jN, spN, ()) mN'
        sym =>
          fsteps_nogrp
          tactic =>
            exact hLoopBack jN spN stN' sbN' mN' hspN hWfN' hNodN' hPtN' hStkVN' hDepN' hPotN'
              hBestN' hBetaN' hInvN' hmN'
      clear hJ
      cases pruned
      · have hmAExp := (dfsFullMem_iff_expMem stA hPtA sbA mA).mp hmAFull
        have hmASaved := hmAFull
        clear hmAFull
        unfold DfsExpMem at hmAExp
        have hInvOpen := hInvUn rfl
        have hcurLA : sbA.curAssignBs.length = stride := hWfA.2.2.2.2.2.1
        have hbCL : sbA.betaCandWs.length = ps.p.toNat := by have := hWfA.2.1; omega
        sym =>
          fsteps_nogrp
          ftactic =>
            refine wp_loop_inv_same (ts := [i64, i64, f64])
              (fun (j, bestJ, _, ()) => j.toNat ≤ P.p ∧
                ((bestJ.toNat = P.p ∧ ∀ k : Fin P.p, k.val < j.toNat →
                    decodeAssign P.p sbA.curAssignBs k ≠ .undec) ∨
                 (∃ hbj : bestJ.toNat < P.p,
                    decodeAssign P.p sbA.curAssignBs ⟨bestJ.toNat, hbj⟩ = .undec)))
              (fun (j, _, _, ()) => P.p - j.toNat)
              (fun Jb hJb => ?_) (fun Jb (j, bestJ, bestMag, ()) hinvB ihB => ?_)
            · sym =>
                fsteps
                tactic => exact ⟨Nat.zero_le _, Or.inl ⟨hPp, fun _ h => by simp at h⟩⟩
            · rcases hinvB with ⟨hjB, hBestInv⟩
              sym =>
                fsteps_nogrp
                · fstep
                  ftactic =>
                    have hjLt : j.toNat < P.p := by omega
                    have hj1 := bv64_add1_toNat j (by unfold l0VsolvMaxP at hPpMax; omega)
                    have hJbNext : ∀ (bJn bMn : BitVec 64),
                        ((bJn.toNat = P.p ∧ ∀ k : Fin P.p, k.val < j.toNat + 1 →
                            decodeAssign P.p sbA.curAssignBs k ≠ .undec) ∨
                         (∃ hbj : bJn.toNat < P.p,
                            decodeAssign P.p sbA.curAssignBs ⟨bJn.toNat, hbj⟩ = .undec)) →
                        J (bJn, bMn, ()) mA := by
                      intro bJn bMn hBInv'
                      apply hJ (bJn, bMn, ()) mA
                      sym =>
                        fsteps_nogrp
                        · tactic => rw [hj1]; omega
                        · tactic => rw [hj1]; exact ⟨by omega, hBInv'⟩
                    clear hJ
                    sym =>
                      fsteps_nogrp
                      · -- `cur_assign[j] == 0#8` (`undec`)
                        fsteps
                        all_goals
                          tactic =>
                            have h032 : BitVec.setWidth 32 (sbA.curAssignBs[j.toNat]'(by omega)) =
                                0#32 := by assumption
                            have h08 : sbA.curAssignBs[j.toNat]'(by omega) = 0#8 := by bv_omega
                            have hUndecJ :
                                decodeAssign P.p sbA.curAssignBs ⟨j.toNat, hjLt⟩ = .undec := by
                              unfold decodeAssign decodeNodeState
                              rw [← getElem_eq_getD sbA.curAssignBs 0#8 (by omega) rfl, h08]; rfl
                            first
                            | exact Or.inr ⟨hjLt, hUndecJ⟩
                            | (have hneP : bestJ ≠ ps.p := (by assumption)
                               rcases hBestInv with ⟨hEqP, _⟩ | hEx
                               · exact False.elim
                                   (hneP (BitVec.eq_of_toNat_eq (by rw [hEqP, hPp])))
                               · exact Or.inr hEx)
                      · -- `cur_assign[j] != 0#8` (not `undec` by `AssignBytesValid`)
                        tactic =>
                          have hne32 : BitVec.setWidth 32 (sbA.curAssignBs[j.toNat]'(by omega)) ≠
                              0#32 := by assumption
                          have hne0 : sbA.curAssignBs.getD j.toNat 0#8 ≠ 0#8 := by
                            rw [← getElem_eq_getD sbA.curAssignBs 0#8 (by omega) rfl]
                            intro h; apply hne32; rw [h]; decide
                          have hNotU :
                              decodeAssign P.p sbA.curAssignBs ⟨j.toNat, hjLt⟩ ≠ .undec := by
                            unfold decodeAssign
                            intro hU
                            exact hne0 ((validNodeByte_eq_zero_iff (hCurV ⟨j.toNat, hjLt⟩)).mpr hU)
                          rcases hBestInv with ⟨hEqP, hAll⟩ | hEx
                          · refine Or.inl ⟨hEqP, fun k hk => ?_⟩
                            by_cases hkj : k.val = j.toNat
                            · have : k = ⟨j.toNat, hjLt⟩ := Fin.ext hkj; subst this; exact hNotU
                            · exact hAll k (by omega)
                          · exact Or.inr hEx
                · -- Exit `best_j` loop (`j = P.p`): `if (best_j >= p) leaf_certify else push2`
                  fstep
                  ftactic =>
                    have hJleaf : ∀ (jN spN : BitVec 64) (stN' : BwenL0VsolvStateStruct)
                        (sbN' : L0VsolvBufs) (mN' : Mem 64),
                        spN.toNat ≤ P.p + 2 → L0VsolvBufsWf P.n P.p sbN' →
                        stN'.nodesExplored = stA.nodesExplored → DfsPtEq stN' st0 →
                        StackBytesValid P.p stride sbN'.stackBs spN.toNat →
                        StackDepthInv (decodeStackSlot P.p stride sbN'.stackBs) spN.toNat →
                        stN'.nodesExplored.toNat +
                          stackPotential (decodeStack P.p stride sbN'.stackBs spN.toNat) ≤
                          2 ^ (P.p + 1) - 1 →
                        f64IsFinite stN'.bestPHi = true →
                        (∀ q : Fin P.p, f64IsFinite (sbN'.betaBestWs.getD q.val 0#64) = true) →
                        UnifiedL0OpenStackInv P lam0
                          (fun q => f64ValRat (sbN'.betaBestWs.getD q.val 0#64))
                          (f64ValRat stN'.bestPHi) (f64ValRat tol)
                          (decodeStack P.p stride sbN'.stackBs spN.toNat) →
                        (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
                          L0VsolvStateMem stPtr stN' sbN' ⋆ R) mN' →
                        J (jN, spN, ()) mN' := by
                      intro jN spN stN' sbN' mN' hspN hWfN' hNodN' hPtN' hStkVN' hDepN' hPotN'
                        hBestN' hBetaN' hInvN' hmN'
                      apply hJ (jN, spN, ()) mN'
                      sym =>
                        fsteps_nogrp
                        tactic =>
                          exact hJback jN spN stN' sbN' mN' hspN hWfN' hNodN' hPtN' hStkVN' hDepN'
                            hPotN' hBestN' hBetaN' hInvN' hmN'
                    clear hJ
                    have hjEq : j.toNat = P.p := by omega
                    sym =>
                      fsteps_nogrp
                      · -- `best_j >= p`: LEAF! Call `bwen_l0_vsolv_leaf_certify`!
                        ftactic =>
                          have hLeafAll :
                              ∀ k : Fin P.p, decodeAssign P.p sbA.curAssignBs k ≠ .undec := by
                            have hge : ps.p.toNat ≤ bestJ.toNat := by assumption
                            rcases hBestInv with ⟨_, hAll⟩ | ⟨hbj, _⟩
                            · exact fun k => hAll k (by omega)
                            · omega
                          refine head_wp_call
                            (vs := (probPtr, lam0Ptr, stPtr, tol, leafIters, ())) rfl
                            (hLeafCert (probPtr, lam0Ptr, stPtr, tol, leafIters, ()) mA _ X
                              ⟨ps, pb, P, lam0, lam0Ws, stA, sbA, R, hmASaved, hVal, hL0Val,
                                hWfA, hlamLen, hlamVal, htolF, htolNN, hBestFA, hBetaFA,
                                hInvOpen.1, hInvOpen.2.1,
                                fun okL stL' sbL' mL' hWfL' hPtNodL' hArrEqL' hmL' hBestFL'
                                  hBestLeL' hBetaFL' hIncL' hLeafSound hLeafComp => ?_⟩)
                          have hPtL' : DfsPtEq stL' st0 :=
                            ⟨hPtNodL'.1.trans hPtA.1, hPtNodL'.2.1.trans hPtA.2.1,
                             hPtNodL'.2.2.1.trans hPtA.2.2.1, hPtNodL'.2.2.2.1.trans hPtA.2.2.2.1,
                             hPtNodL'.2.2.2.2.1.trans hPtA.2.2.2.2.1,
                             hPtNodL'.2.2.2.2.2.1.trans hPtA.2.2.2.2.2.1,
                             hPtNodL'.2.2.2.2.2.2.1.trans hPtA.2.2.2.2.2.2⟩
                          have hNodL' : stL'.nodesExplored = stA.nodesExplored :=
                            hPtNodL'.2.2.2.2.2.2.2
                          have hStkL' : sbL'.stackBs = sbL.stackBs := hArrEqL'.2.trans hStkA
                          cases okL
                          · -- `okL = false`: write `errCode = bwenErrGapAboveTol`, return `false`
                            have hmL'Exp := (dfsFullMem_iff_expMem stL' hPtL' sbL' mL').mp hmL'
                            unfold DfsExpMem at hmL'Exp
                            sym =>
                              fsteps_nogrp
                              tactic =>
                                let stE : BwenL0VsolvStateStruct :=
                                  { stL' with cert :=
                                      { stL'.cert with errCode := bwenErrGapAboveTol } }
                                refine hQfail stE sbL' _ hWfL' hPtL'
                                  ((dfsFullMem_iff_expMem stE hPtL' sbL' _).mpr
                                    (by unfold DfsExpMem; dsimp only [stE, bwenErrGapAboveTol]
                                        framecalc)) ?_
                                rintro ⟨loVal, hiVal, hlo, hhi, hcurv, Rg, M_lam0, hReg, _,
                                  hFl, hIt⟩
                                exact Bool.noConfusion
                                  (hLeafComp loVal hiVal hlo hhi hcurv Rg M_lam0 hReg hLeafAll
                                    hFl hIt)
                          · -- `okL = true`: update incumbent + prune leaf!
                            obtain ⟨θ, D_lo, hDualCert, hGapLe⟩ := hLeafSound rfl
                            have hInvUp := unifiedL0_stack_incumbent_update hInvOpen hIncL'.1
                              hIncL'.2 hBestLeL'
                            have hInvPruned := unifiedL0_stack_prune hInvUp θ hDualCert hGapLe
                            sym =>
                              fsteps_nogrp
                              tactic =>
                                exact hJleaf j sp1 stL' sbL' mL' (by omega) hWfL' hNodL' hPtL'
                                  (by rw [hStkL', hsp1ToNat]; exact stackBytesValid_pop hStkV)
                                  (by rw [hStkL', hsp1ToNat]; exact stackDepthInv_pop hDepth)
                                  (by rw [hNodL', hStkL']; exact hPotPrune)
                                  hBestFL' hBetaFL' (by rw [hStkL']; exact hInvPruned) hmL'
                      · -- `best_j < p` AND `sp1 + 2 > stack_cap`: IMPOSSIBLE by `StackDepthInv`!
                        tactic =>
                          have hbjLt : bestJ.toNat < P.p := by
                            have : ¬(ps.p.toNat ≤ bestJ.toNat) := by assumption
                            omega
                          have hBjUndec :
                              decodeAssign P.p sbA.curAssignBs ⟨bestJ.toNat, hbjLt⟩ = .undec := by
                            rcases hBestInv with ⟨hEqP, _⟩ | ⟨hbj', hU⟩
                            · omega
                            · exact hU
                          have hSpLe := (stackDepthInv_branch_sp_le hDepth hspPos
                            (hsp1ToNat ▸ hScr) hBjUndec).2
                          first
                          | (have hGt : ps.p.toNat + 2 < sp1.toNat + 2 := (by assumption); omega)
                          | (have hGt : ¬(sp1.toNat + 2 ≤ ps.p.toNat + 2) := (by assumption)
                             omega)
                      · -- `best_j < p` AND `sp1 + 2 <= stack_cap`: push 2 children!
                        ftactic =>
                          have hbjLt : bestJ.toNat < P.p := by
                            have : ¬(ps.p.toNat ≤ bestJ.toNat) := by assumption
                            omega
                          have hBjUndec :
                              decodeAssign P.p sbA.curAssignBs ⟨bestJ.toNat, hbjLt⟩ = .undec := by
                            rcases hBestInv with ⟨hEqP, _⟩ | ⟨hbj', hU⟩
                            · omega
                            · exact hU
                          have hsp2Le : sp1.toNat + 2 ≤ P.p + 2 := by
                            have : sp1.toNat + 2 ≤ ps.p.toNat + 2 := by assumption
                            omega
                          fsplit_wp (dfs_push_wp hVal hL0Val rfl hsp1Def rfl rfl hspPos hspLe hbjLt
                            hsp2Le hWfA hPtA hStkA hCurV hStkV hDepth hNodPos hPot hScr hBjUndec
                            hBestFA hBetaFA hInvOpen hmAExp hJleaf)
      · sym =>
          fsteps_nogrp
          tactic =>
            exact hJback jVal sp1 stA sbA mA (by omega) hWfA rfl hPtA
              (by rw [hStkA, hsp1ToNat]; exact stackBytesValid_pop hStkV)
              (by rw [hStkA, hsp1ToNat]; exact stackDepthInv_pop hDepth)
              (by rw [hStkA]; exact hPotPrune)
              hBestFA hBetaFA (by rw [hStkA]; exact hInvPr rfl) hmAFull

/-! ## 4. Phase 3: `dfs_dual_wp` (Verified Node Dual Pruning & Screening) -/

set_option maxHeartbeats 400000 in
private theorem dfs_dual_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {probPtr lam0Ptr stPtr tol flags pBV strideBV stackCap leafIters maxNodes
      jVal sp sp1 : BitVec 64}
    {Jtop : Cont [i64, i64]}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb} {lam0 : RVec P.p}
    {lam0Ws : List (BitVec 64)} {curBs : List (BitVec 8)}
    {st0 stI : BwenL0VsolvStateStruct} {sbL sbI : L0VsolvBufs} {R : Mem 64 → Prop} {mI : Mem 64}
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec)
    (hDualL0 : Γ.Has "bwen_l0_vsolv_node_dual_lower" bwenL0VsolvNodeDualLowerSpec)
    (hScreenL0 : Γ.Has "bwen_l0_vsolv_screen_node" bwenL0VsolvScreenNodeSpec)
    (hLeafCert : Γ.Has "bwen_l0_vsolv_leaf_certify" bwenL0VsolvLeafCertifySpec)
    (hVal : ValidatedProb ps pb P) (hL0Val : L0ValidProb P lam0)
    (hlamLen : lam0Ws.length = P.p)
    (hlamVal : ∀ j : Fin P.p,
      f64IsFinite (lam0Ws.getD j.val 0#64) = true ∧ f64ValRat (lam0Ws.getD j.val 0#64) = lam0 j)
    (htolF : f64IsFinite tol = true) (htolNN : 0 ≤ f64ValRat tol)
    (hpBV : pBV = ps.p) (hStrDef : strideBV = (ps.p + 7#64) &&& ~~~7#64)
    (hCapDef : stackCap = ps.p + 2#64)
    (hsp1Def : sp1 = sp - 1#64) (hspPos : 0 < sp.toNat) (hspLe : sp.toNat ≤ P.p + 2)
    (hWfI : L0VsolvBufsWf P.n P.p sbI) (hPtI : DfsPtEq stI st0)
    (hCurI : sbI.curAssignBs = curBs) (hStkI : sbI.stackBs = sbL.stackBs)
    (hCurVI : AssignBytesValid P.p curBs)
    (hStkV : StackBytesValid P.p (bwenAlign8 P.p) sbL.stackBs sp.toNat)
    (hDepth : StackDepthInv (decodeStackSlot P.p (bwenAlign8 P.p) sbL.stackBs) sp.toNat)
    (hNodPos : 1 ≤ stI.nodesExplored.toNat)
    (hPot : stI.nodesExplored.toNat - 1 +
      stackPotential (decodeStackSlot P.p (bwenAlign8 P.p) sbL.stackBs sp1.toNat ::
        decodeStack P.p (bwenAlign8 P.p) sbL.stackBs sp1.toNat) ≤ 2 ^ (P.p + 1) - 1)
    (hScrI : ∀ k : Fin P.p, decodeAssign P.p curBs k = .undec →
      decodeStackSlot P.p (bwenAlign8 P.p) sbL.stackBs sp1.toNat k = .undec)
    (hBestFI : f64IsFinite stI.bestPHi = true)
    (hBetaFI : ∀ q : Fin P.p, f64IsFinite (sbI.betaBestWs.getD q.val 0#64) = true)
    (hInvI : UnifiedL0OpenStackInv P lam0 (fun q => f64ValRat (sbI.betaBestWs.getD q.val 0#64))
      (f64ValRat stI.bestPHi) (f64ValRat tol)
      (decodeAssign P.p curBs :: decodeStack P.p (bwenAlign8 P.p) sbL.stackBs sp1.toNat))
    (hmIFull : (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
      L0VsolvStateMem stPtr stI sbI ⋆ R) mI)
    (hQfail : ∀ (stE : BwenL0VsolvStateStruct) (sbE : L0VsolvBufs) (mE : Mem 64),
      L0VsolvBufsWf P.n P.p sbE → DfsPtEq stE st0 →
      (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
        L0VsolvStateMem stPtr stE sbE ⋆ R) mE →
      ¬DfsCompPre P lam0 tol maxNodes leafIters → Q (false, ()) mE)
    (hLoopBack : ∀ (jN spN : BitVec 64) (stN' : BwenL0VsolvStateStruct)
      (sbN' : L0VsolvBufs) (mN' : Mem 64),
      spN.toNat ≤ P.p + 2 → L0VsolvBufsWf P.n P.p sbN' →
      stN'.nodesExplored = stI.nodesExplored → DfsPtEq stN' st0 →
      StackBytesValid P.p (bwenAlign8 P.p) sbN'.stackBs spN.toNat →
      StackDepthInv (decodeStackSlot P.p (bwenAlign8 P.p) sbN'.stackBs) spN.toNat →
      stN'.nodesExplored.toNat +
        stackPotential (decodeStack P.p (bwenAlign8 P.p) sbN'.stackBs spN.toNat) ≤
        2 ^ (P.p + 1) - 1 →
      f64IsFinite stN'.bestPHi = true →
      (∀ q : Fin P.p, f64IsFinite (sbN'.betaBestWs.getD q.val 0#64) = true) →
      UnifiedL0OpenStackInv P lam0 (fun q => f64ValRat (sbN'.betaBestWs.getD q.val 0#64))
        (f64ValRat stN'.bestPHi) (f64ValRat tol)
        (decodeStack P.p (bwenAlign8 P.p) sbN'.stackBs spN.toNat) →
      (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
        L0VsolvStateMem stPtr stN' sbN' ⋆ R) mN' →
      Jtop (jN, spN, ()) mN') :
    wp Γ Q X (dfsDualSub probPtr lam0Ptr stPtr tol flags
      pBV strideBV stackCap leafIters (Jtop, ()) sp1 jVal) mI := by
  subst hpBV hStrDef hCapDef hsp1Def
  have hPpMax : P.p ≤ l0VsolvMaxP := hL0Val.2.2.1
  let stride := bwenAlign8 P.p
  have hpLeStr : P.p ≤ stride := by dsimp only [stride]; unfold bwenAlign8; omega
  have hmIExp := (dfsFullMem_iff_expMem stI hPtI sbI mI).mp hmIFull
  clear hmIFull
  unfold DfsExpMem at hmIExp
  unfold dfsDualSub
  sym =>
    fsteps_nogrp
    fstep
    fsteps_nogrp
    ftactic =>
      have hJdual : ∀ (pruned : Bool) (stA : BwenL0VsolvStateStruct) (sbA : L0VsolvBufs)
          (mA : Mem 64),
          L0VsolvBufsWf P.n P.p sbA → stA.nodesExplored = stI.nodesExplored → DfsPtEq stA st0 →
          sbA.stackBs = sbL.stackBs → AssignBytesValid P.p sbA.curAssignBs →
          (∀ k : Fin P.p, decodeAssign P.p sbA.curAssignBs k = .undec →
            decodeStackSlot P.p stride sbL.stackBs (sp - 1#64).toNat k = .undec) →
          f64IsFinite stA.bestPHi = true →
          (∀ q : Fin P.p, f64IsFinite (sbA.betaBestWs.getD q.val 0#64) = true) →
          (pruned = true →
            UnifiedL0OpenStackInv P lam0 (fun q => f64ValRat (sbA.betaBestWs.getD q.val 0#64))
              (f64ValRat stA.bestPHi) (f64ValRat tol)
              (decodeStack P.p stride sbL.stackBs (sp - 1#64).toNat)) →
          (pruned = false →
            UnifiedL0OpenStackInv P lam0 (fun q => f64ValRat (sbA.betaBestWs.getD q.val 0#64))
              (f64ValRat stA.bestPHi) (f64ValRat tol)
              (decodeAssign P.p sbA.curAssignBs ::
                decodeStack P.p stride sbL.stackBs (sp - 1#64).toNat)) →
          (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
            L0VsolvStateMem stPtr stA sbA ⋆ R) mA →
          J (pruned, ()) mA := by
        intro pruned stA sbA mA hWfA hNodA hPtA hStkA hCurVA hScrA hBestFA hBetaFA hInvPr
          hInvUn hmAFull
        apply hJ (pruned, ()) mA
        fsplit_wp (dfs_branch_wp (maxNodes := maxNodes) hLeafCert hVal hL0Val hlamLen hlamVal
          htolF htolNN rfl rfl rfl rfl hspPos hspLe hWfA hPtA hStkA hCurVA hStkV hDepth
          (hNodA ▸ hNodPos) (hNodA ▸ hPot) hScrA hBestFA hBetaFA hInvPr hInvUn hmAFull
          hQfail
          (fun jN spN stN' sbN' mN' hspN hWfN' hNodN' hPtN' hStkVN' hDepN' hPotN' hBestN'
            hBetaN' hInvN' hmN' =>
            hLoopBack jN spN stN' sbN' mN' hspN hWfN' (hNodN'.trans hNodA) hPtN' hStkVN' hDepN'
              hPotN' hBestN' hBetaN' hInvN' hmN'))
      clear hJ
      have hmDualCall :
          (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
            array (t := i8) st0.pCurAssign sbI.curAssignBs ⋆
            array64 st0.pThetaCand sbI.thetaCandWs ⋆
            BwenCertOutMem stPtr stI.cert ⋆
            (array64 (stPtr + 72#64)
                [st0.pBetaBest, st0.pBetaCand, st0.pThetaCand, st0.pRCand, st0.pWork2n,
                 st0.pCurAssign, st0.pStackBuf, stI.bestPHi, stI.minDLo, stI.maxGapHi,
                 stI.nodesExplored] ⋆
              array64 st0.pBetaBest sbI.betaBestWs ⋆ array64 st0.pBetaCand sbI.betaCandWs ⋆
              array64 st0.pRCand sbI.rCandWs ⋆ array64 st0.pWork2n sbI.w2nWs ⋆
              array (t := i8) st0.pStackBuf sbI.stackBs ⋆ R)) mI := by
        have h1 := (dfsFullMem_iff_expMem stI hPtI sbI mI).mpr hmIExp
        unfold L0VsolvStateMem at h1; rw [l0StateMem_split_cert] at h1
        rw [hPtI.1, hPtI.2.1, hPtI.2.2.1, hPtI.2.2.2.1, hPtI.2.2.2.2.1,
          hPtI.2.2.2.2.2.1, hPtI.2.2.2.2.2.2] at h1
        exact sep_cast h1 (by ac_rfl)
      refine head_wp_call
        (vs := (probPtr, lam0Ptr, st0.pCurAssign, st0.pThetaCand, stPtr, ())) rfl
        (hDualL0 (probPtr, lam0Ptr, st0.pCurAssign, st0.pThetaCand, stPtr, ()) mI _ X
          ⟨ps, pb, P, lam0, lam0Ws, sbI.thetaCandWs, sbI.curAssignBs, stI.cert, _,
            hmDualCall, hVal, hL0Val, hlamLen,
            by rw [hWfI.2.2.2.2.2.1]; exact hpLeStr,
            by rw [hWfI.2.2.2.2.2.1]; unfold l0VsolvMaxP at hPpMax; unfold bwenAlign8; omega,
            hWfI.2.2.1, hlamVal, fun okD certD mD1 hmD1 hokD => ?_⟩)
      let stD : BwenL0VsolvStateStruct := { stI with cert := certD }
      have hmD1Full : (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
          L0VsolvStateMem stPtr stD sbI ⋆ R) mD1 := by
        unfold L0VsolvStateMem; rw [l0StateMem_split_cert]
        rw [hPtI.1, hPtI.2.1, hPtI.2.2.1, hPtI.2.2.2.1, hPtI.2.2.2.2.1,
          hPtI.2.2.2.2.2.1, hPtI.2.2.2.2.2.2]
        exact sep_cast hmD1 (by ac_rfl)
      have hmD1Exp := (dfsFullMem_iff_expMem stD hPtI sbI mD1).mp hmD1Full
      clear hmD1 hmD1Full
      cases okD
      · sym =>
          fsteps_nogrp
          tactic =>
            exact hJdual false stD sbI mD1 hWfI rfl hPtI hStkI (hCurI ▸ hCurVI) (hCurI ▸ hScrI)
              hBestFI hBetaFI (fun h => nomatch h) (fun _ => by rw [hCurI]; exact hInvI)
              ((dfsFullMem_iff_expMem stD hPtI sbI mD1).mpr hmD1Exp)
      obtain ⟨hDloF, hThetaF, hDualCert⟩ := hokD rfl
      unfold DfsExpMem at hmD1Exp
      sym =>
        fsteps_nogrp
        fcall hSubHi; rename_i gapHi hGapSub
        fstep
        ftactic =>
          have hJpr : ∀ (stA : BwenL0VsolvStateStruct) (sbA : L0VsolvBufs) (mA : Mem 64)
              (pr : Bool),
              L0VsolvBufsWf P.n P.p sbA → stA.nodesExplored = stI.nodesExplored → DfsPtEq stA st0 →
              sbA.stackBs = sbL.stackBs → AssignBytesValid P.p sbA.curAssignBs →
              (∀ k : Fin P.p, decodeAssign P.p sbA.curAssignBs k = .undec →
                decodeStackSlot P.p stride sbL.stackBs (sp - 1#64).toNat k = .undec) →
              f64IsFinite stA.bestPHi = true →
              (∀ q : Fin P.p, f64IsFinite (sbA.betaBestWs.getD q.val 0#64) = true) →
              (pr = true →
                UnifiedL0OpenStackInv P lam0 (fun q => f64ValRat (sbA.betaBestWs.getD q.val 0#64))
                  (f64ValRat stA.bestPHi) (f64ValRat tol)
                  (decodeStack P.p stride sbL.stackBs (sp - 1#64).toNat)) →
              (pr = false →
                UnifiedL0OpenStackInv P lam0 (fun q => f64ValRat (sbA.betaBestWs.getD q.val 0#64))
                  (f64ValRat stA.bestPHi) (f64ValRat tol)
                  (decodeAssign P.p sbA.curAssignBs ::
                    decodeStack P.p stride sbL.stackBs (sp - 1#64).toNat)) →
              (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
                L0VsolvStateMem stPtr stA sbA ⋆ R) mA →
              J (pr, ()) mA := by
            intro stA sbA mA pr hWfA hNodA hPtA hStkA hCurVA hScrA hBestFA hBetaFA hInvPr
              hInvUn hmAFull
            apply hJ (pr, ()) mA
            sym =>
              fsteps_nogrp
              tactic =>
                exact hJdual pr stA sbA mA hWfA hNodA hPtA hStkA hCurVA hScrA hBestFA hBetaFA
                  hInvPr hInvUn hmAFull
          clear hJ
          let Jpr := J
          sym =>
            fstep
            ftactic =>
              have hJscr : J () mD1 := by
                apply hJ () mD1
                sym =>
                  fstep
                  ftactic =>
                    have hJskip : ∀ (stA : BwenL0VsolvStateStruct) (sbA : L0VsolvBufs)
                        (mA : Mem 64),
                        L0VsolvBufsWf P.n P.p sbA → stA.nodesExplored = stI.nodesExplored →
                        DfsPtEq stA st0 → sbA.stackBs = sbL.stackBs →
                        AssignBytesValid P.p sbA.curAssignBs →
                        (∀ k : Fin P.p, decodeAssign P.p sbA.curAssignBs k = .undec →
                          decodeStackSlot P.p stride sbL.stackBs (sp - 1#64).toNat k = .undec) →
                        f64IsFinite stA.bestPHi = true →
                        (∀ q : Fin P.p, f64IsFinite (sbA.betaBestWs.getD q.val 0#64) = true) →
                        UnifiedL0OpenStackInv P lam0
                          (fun q => f64ValRat (sbA.betaBestWs.getD q.val 0#64))
                          (f64ValRat stA.bestPHi) (f64ValRat tol)
                          (decodeAssign P.p sbA.curAssignBs ::
                            decodeStack P.p stride sbL.stackBs (sp - 1#64).toNat) →
                        (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
                          L0VsolvStateMem stPtr stA sbA ⋆ R) mA →
                        J () mA := by
                      intro stA sbA mA hWfA hNodA hPtA hStkA hCurVA hScrA hBestFA hBetaFA hInvA
                        hmAFull
                      apply hJ () mA
                      sym =>
                        fsteps_nogrp
                        tactic =>
                          exact hJpr stA sbA mA false hWfA hNodA hPtA hStkA hCurVA hScrA hBestFA
                            hBetaFA (fun h => nomatch h) (fun _ => hInvA) hmAFull
                    have hJskip0 : J () mD1 :=
                      hJskip stD sbI mD1 hWfI rfl hPtI hStkI (hCurI ▸ hCurVI) (hCurI ▸ hScrI)
                        hBestFI hBetaFI (by rw [hCurI]; exact hInvI)
                        ((dfsFullMem_iff_expMem stD hPtI sbI mD1).mpr hmD1Exp)
                    clear hJ
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          have hGapF : f64IsFinite gapHi = true :=
                            (f64IsFinite_iff_expMask _).mpr (by assumption)
                          obtain ⟨_, _, hGapLe⟩ := hGapSub hGapF
                          have hmScrCall :
                              (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
                                array (t := i8) st0.pCurAssign sbI.curAssignBs ⋆
                                array64 st0.pThetaCand sbI.thetaCandWs ⋆
                                BwenCertOutMem stPtr stD.cert ⋆
                                (array64 (stPtr + 72#64)
                                    [st0.pBetaBest, st0.pBetaCand, st0.pThetaCand, st0.pRCand,
                                     st0.pWork2n, st0.pCurAssign, st0.pStackBuf, stD.bestPHi,
                                     stD.minDLo, stD.maxGapHi, stD.nodesExplored] ⋆
                                  array64 st0.pBetaBest sbI.betaBestWs ⋆
                                  array64 st0.pBetaCand sbI.betaCandWs ⋆
                                  array64 st0.pRCand sbI.rCandWs ⋆
                                  array64 st0.pWork2n sbI.w2nWs ⋆
                                  array (t := i8) st0.pStackBuf sbI.stackBs ⋆ R)) mD1 := by
                            have h1 := (dfsFullMem_iff_expMem stD hPtI sbI mD1).mpr hmD1Exp
                            unfold L0VsolvStateMem at h1; rw [l0StateMem_split_cert] at h1
                            rw [hPtI.1, hPtI.2.1, hPtI.2.2.1, hPtI.2.2.2.1, hPtI.2.2.2.2.1,
                              hPtI.2.2.2.2.2.1, hPtI.2.2.2.2.2.2] at h1
                            exact sep_cast h1 (by ac_rfl)
                          refine head_wp_call
                            (vs := (probPtr, lam0Ptr, st0.pCurAssign, st0.pThetaCand,
                              gapHi, stPtr, ())) rfl
                            (hScreenL0 (probPtr, lam0Ptr, st0.pCurAssign, st0.pThetaCand,
                              gapHi, stPtr, ()) mD1 _ X
                              ⟨ps, pb, P, lam0, lam0Ws, sbI.thetaCandWs, sbI.curAssignBs,
                                stD.cert, _, hmScrCall, hVal, hL0Val, hlamLen,
                                by rw [hWfI.2.2.2.2.2.1]; exact hpLeStr,
                                by rw [hWfI.2.2.2.2.2.1]; unfold l0VsolvMaxP at hPpMax
                                   unfold bwenAlign8; omega,
                                hWfI.2.2.1, hlamVal,
                                fun _ curBsS certS mS hcurSL hmS hScrSound => ?_⟩)
                          let stS : BwenL0VsolvStateStruct := { stD with cert := certS }
                          let sbS : L0VsolvBufs := { sbI with curAssignBs := curBsS }
                          have hInvS := unifiedL0_stack_screen_fix0
                            (by rw [hCurI]; exact hInvI) htolNN _ hDualCert hGapLe (fun q => by
                              rcases hScrSound.2 q with h1 | ⟨hu, hf0, _, _, cj, hcj, hlt⟩
                              · exact Or.inl h1
                              · exact Or.inr ⟨hu, hf0, cj, hcj, hlt⟩)
                          have hCurVS : AssignBytesValid P.p curBsS := fun q => by
                            rcases hScrSound.1 q with heq | h1
                            · rw [heq, hCurI]; exact hCurVI q
                            · rw [h1]; exact Or.inr (Or.inl rfl)
                          have hScrS : ∀ k : Fin P.p, decodeAssign P.p curBsS k = .undec →
                              decodeStackSlot P.p stride sbL.stackBs (sp - 1#64).toNat k =
                                .undec := fun k hk => by
                            rcases hScrSound.2 k with heq | ⟨_, hf0, _⟩
                            · rw [heq, hCurI] at hk; exact hScrI k hk
                            · rw [hf0] at hk; cases hk
                          sym =>
                            fsteps_nogrp
                            tactic =>
                              exact hJskip stS sbS mS
                                ⟨hWfI.1, hWfI.2.1, hWfI.2.2.1, hWfI.2.2.2.1, hWfI.2.2.2.2.1,
                                  by rw [hcurSL]; exact hWfI.2.2.2.2.2.1, hWfI.2.2.2.2.2.2⟩
                                rfl hPtI hStkI hCurVS hScrS hBestFI hBetaFI hInvS
                                (by unfold L0VsolvStateMem; rw [l0StateMem_split_cert]
                                    rw [hPtI.1, hPtI.2.1, hPtI.2.2.1, hPtI.2.2.2.1,
                                      hPtI.2.2.2.2.1, hPtI.2.2.2.2.2.1, hPtI.2.2.2.2.2.2]
                                    exact sep_cast hmS (by ac_rfl))
                      all_goals (tactic => exact hJskip0)
              clear hJ
              sym =>
                fsteps_nogrp
                ftactic =>
                  have hGapF : f64IsFinite gapHi = true :=
                    (f64IsFinite_iff_expMask _).mpr (by assumption)
                  obtain ⟨_, _, hGapLe⟩ := hGapSub hGapF
                  have hLeTol : f64ValRat gapHi ≤ f64ValRat tol :=
                    (fcmpLeaf_eq_rat_le hGapF htolF).mp (by assumption)
                  have hPruned := unifiedL0_stack_prune (by rw [hCurI]; exact hInvI) _ hDualCert
                    (Rat.le_trans hGapLe hLeTol)
                  have hFinishPrune : ∀ (minD maxG : BitVec 64) (mPr : Mem 64),
                      DfsExpMem probPtr lam0Ptr stPtr ps pb lam0Ws st0
                        { stD with minDLo := minD, maxGapHi := maxG } sbI R mPr →
                      Jpr (true, ()) mPr := by
                    intro minD maxG mPr hmPr
                    let stPr : BwenL0VsolvStateStruct :=
                      { stD with minDLo := minD, maxGapHi := maxG }
                    exact hJpr stPr sbI mPr true hWfI rfl hPtI hStkI (hCurI ▸ hCurVI)
                      (hCurI ▸ hScrI) hBestFI hBetaFI
                      (fun _ => hPruned) (fun h => nomatch h)
                      ((dfsFullMem_iff_expMem stPr hPtI sbI mPr).mpr hmPr)
                  sym =>
                    fstep
                    ftactic =>
                      have hJminD : ∀ (minD : BitVec 64) (m1 : Mem 64),
                          DfsExpMem probPtr lam0Ptr stPtr ps pb lam0Ws st0
                            { stD with minDLo := minD } sbI R m1 → J () m1 := by
                        intro minD m1 hm1; unfold DfsExpMem at hm1
                        apply hJ () m1
                        sym =>
                          fstep
                          ftactic =>
                            have hJmaxG : ∀ (maxG : BitVec 64) (m2 : Mem 64),
                                DfsExpMem probPtr lam0Ptr stPtr ps pb lam0Ws st0
                                  { stD with minDLo := minD, maxGapHi := maxG } sbI R m2 →
                                J () m2 := by
                              intro maxG m2 hm2
                              apply hJ () m2
                              sym =>
                                fsteps_nogrp
                                tactic => exact hFinishPrune minD maxG m2 hm2
                            clear hJ
                            sym =>
                              fsteps_nogrp
                              all_goals (tactic =>
                                exact hJmaxG _ _ (by unfold DfsExpMem; dsimp only; framecalc))
                      clear hJ
                      sym =>
                        fsteps_nogrp
                        all_goals (tactic =>
                          exact hJminD _ _ (by unfold DfsExpMem; dsimp only; framecalc))

/-! ## 5. Phase 2: `dfs_inc_wp` (Verified Incumbent Update + Dual/Branch Dispatch) -/

set_option maxHeartbeats 400000 in
private theorem dfs_inc_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {probPtr lam0Ptr stPtr tol flags pBV strideBV stackCap leafIters maxNodes
      sp sp1 jVal : BitVec 64}
    {Jtop : Cont [i64, i64]}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb} {lam0 : RVec P.p}
    {lam0Ws : List (BitVec 64)} {curBs : List (BitVec 8)}
    {st0 stN : BwenL0VsolvStateStruct} {sbL sbP : L0VsolvBufs} {R : Mem 64 → Prop} {mP : Mem 64}
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec)
    (hPrimalL0 : Γ.Has "bwen_l0_vsolv_primal_upper" bwenL0VsolvPrimalUpperSpec)
    (hDualL0 : Γ.Has "bwen_l0_vsolv_node_dual_lower" bwenL0VsolvNodeDualLowerSpec)
    (hScreenL0 : Γ.Has "bwen_l0_vsolv_screen_node" bwenL0VsolvScreenNodeSpec)
    (hLeafCert : Γ.Has "bwen_l0_vsolv_leaf_certify" bwenL0VsolvLeafCertifySpec)
    (hVal : ValidatedProb ps pb P) (hL0Val : L0ValidProb P lam0)
    (hlamLen : lam0Ws.length = P.p)
    (hlamVal : ∀ j : Fin P.p,
      f64IsFinite (lam0Ws.getD j.val 0#64) = true ∧ f64ValRat (lam0Ws.getD j.val 0#64) = lam0 j)
    (htolF : f64IsFinite tol = true) (htolNN : 0 ≤ f64ValRat tol)
    (hpBV : pBV = ps.p) (hStrDef : strideBV = (ps.p + 7#64) &&& ~~~7#64)
    (hCapDef : stackCap = ps.p + 2#64)
    (hsp1Def : sp1 = sp - 1#64) (hspPos : 0 < sp.toNat) (hspLe : sp.toNat ≤ P.p + 2)
    (hWfP : L0VsolvBufsWf P.n P.p sbP) (hPtN : DfsPtEq stN st0)
    (hCurP : sbP.curAssignBs = curBs) (hStkP : sbP.stackBs = sbL.stackBs)
    (hCurVP : AssignBytesValid P.p curBs)
    (hStkV : StackBytesValid P.p (bwenAlign8 P.p) sbL.stackBs sp.toNat)
    (hDepth : StackDepthInv (decodeStackSlot P.p (bwenAlign8 P.p) sbL.stackBs) sp.toNat)
    (hNodPos : 1 ≤ stN.nodesExplored.toNat)
    (hPot : stN.nodesExplored.toNat - 1 +
      stackPotential (decodeStackSlot P.p (bwenAlign8 P.p) sbL.stackBs sp1.toNat ::
        decodeStack P.p (bwenAlign8 P.p) sbL.stackBs sp1.toNat) ≤ 2 ^ (P.p + 1) - 1)
    (hScrP : ∀ k : Fin P.p, decodeAssign P.p curBs k = .undec →
      decodeStackSlot P.p (bwenAlign8 P.p) sbL.stackBs sp1.toNat k = .undec)
    (hBestF : f64IsFinite stN.bestPHi = true)
    (hBetaBestF : ∀ q : Fin P.p, f64IsFinite (sbP.betaBestWs.getD q.val 0#64) = true)
    (hStkInv : UnifiedL0OpenStackInv P lam0 (fun q => f64ValRat (sbP.betaBestWs.getD q.val 0#64))
      (f64ValRat stN.bestPHi) (f64ValRat tol)
      (decodeAssign P.p curBs :: decodeStack P.p (bwenAlign8 P.p) sbL.stackBs sp1.toNat))
    (hmPFull : (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
      L0VsolvStateMem stPtr stN sbP ⋆ R) mP)
    (hQfail : ∀ (stE : BwenL0VsolvStateStruct) (sbE : L0VsolvBufs) (mE : Mem 64),
      L0VsolvBufsWf P.n P.p sbE → DfsPtEq stE st0 →
      (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
        L0VsolvStateMem stPtr stE sbE ⋆ R) mE →
      ¬DfsCompPre P lam0 tol maxNodes leafIters → Q (false, ()) mE)
    (hLoopBack : ∀ (jN spN : BitVec 64) (stN' : BwenL0VsolvStateStruct)
      (sbN' : L0VsolvBufs) (mN' : Mem 64),
      spN.toNat ≤ P.p + 2 → L0VsolvBufsWf P.n P.p sbN' →
      stN'.nodesExplored = stN.nodesExplored → DfsPtEq stN' st0 →
      StackBytesValid P.p (bwenAlign8 P.p) sbN'.stackBs spN.toNat →
      StackDepthInv (decodeStackSlot P.p (bwenAlign8 P.p) sbN'.stackBs) spN.toNat →
      stN'.nodesExplored.toNat +
        stackPotential (decodeStack P.p (bwenAlign8 P.p) sbN'.stackBs spN.toNat) ≤
        2 ^ (P.p + 1) - 1 →
      f64IsFinite stN'.bestPHi = true →
      (∀ q : Fin P.p, f64IsFinite (sbN'.betaBestWs.getD q.val 0#64) = true) →
      UnifiedL0OpenStackInv P lam0 (fun q => f64ValRat (sbN'.betaBestWs.getD q.val 0#64))
        (f64ValRat stN'.bestPHi) (f64ValRat tol)
        (decodeStack P.p (bwenAlign8 P.p) sbN'.stackBs spN.toNat) →
      (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
        L0VsolvStateMem stPtr stN' sbN' ⋆ R) mN' →
      Jtop (jN, spN, ()) mN') :
    wp Γ Q X (dfsIncSub probPtr lam0Ptr stPtr tol flags
      pBV strideBV stackCap leafIters (Jtop, ()) sp1 jVal) mP := by
  subst hpBV hStrDef hCapDef hsp1Def
  have hPp : ps.p.toNat = P.p := hVal.2.1
  have hPpMax : P.p ≤ l0VsolvMaxP := hL0Val.2.2.1
  have hmPExp := (dfsFullMem_iff_expMem stN hPtN sbP mP).mp hmPFull
  clear hmPFull
  unfold DfsExpMem at hmPExp
  unfold dfsIncSub
  sym =>
    fsteps_nogrp
    fstep
    fsteps_nogrp
    ftactic =>
      have hJinc : ∀ (jVal : BitVec 64) (stI : BwenL0VsolvStateStruct) (sbI : L0VsolvBufs)
          (mI : Mem 64),
          L0VsolvBufsWf P.n P.p sbI → stI.nodesExplored = stN.nodesExplored → DfsPtEq stI st0 →
          sbI.curAssignBs = curBs → sbI.stackBs = sbL.stackBs → f64IsFinite stI.bestPHi = true →
          (∀ q : Fin P.p, f64IsFinite (sbI.betaBestWs.getD q.val 0#64) = true) →
          UnifiedL0OpenStackInv P lam0 (fun q => f64ValRat (sbI.betaBestWs.getD q.val 0#64))
            (f64ValRat stI.bestPHi) (f64ValRat tol)
            (decodeAssign P.p curBs ::
              decodeStack P.p (bwenAlign8 P.p) sbL.stackBs (sp - 1#64).toNat) →
          (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
            L0VsolvStateMem stPtr stI sbI ⋆ R) mI →
          J (jVal, ()) mI := by
        intro jVal stI sbI mI hWfI hNodI hPtI hCurI hStkI hBestFI hBetaFI hInvI hmIFull
        apply hJ (jVal, ()) mI
        fsplit_wp (dfs_dual_wp (maxNodes := maxNodes) hSubHi hDualL0 hScreenL0 hLeafCert
          hVal hL0Val hlamLen hlamVal htolF htolNN rfl rfl rfl rfl hspPos hspLe hWfI hPtI
          hCurI hStkI hCurVP hStkV hDepth (hNodI ▸ hNodPos) (hNodI ▸ hPot) hScrP
          hBestFI hBetaFI hInvI hmIFull hQfail
          (fun jN spN stN' sbN' mN' hspN hWfN' hNodN' hPtN' hStkVN' hDepN' hPotN' hBestN'
            hBetaN' hInvN' hmN' =>
            hLoopBack jN spN stN' sbN' mN' hspN hWfN' (hNodN'.trans hNodI) hPtN' hStkVN' hDepN'
              hPotN' hBestN' hBetaN' hInvN' hmN'))
      clear hJ
      have hmCandCall :
          (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
            array64 st0.pBetaCand sbP.betaCandWs ⋆ array64 st0.pWork2n sbP.w2nWs ⋆
            BwenCertOutMem stPtr stN.cert ⋆
            (array64 (stPtr + 72#64)
                [st0.pBetaBest, st0.pBetaCand, st0.pThetaCand, st0.pRCand, st0.pWork2n,
                 st0.pCurAssign, st0.pStackBuf, stN.bestPHi, stN.minDLo, stN.maxGapHi,
                 stN.nodesExplored] ⋆
              array64 st0.pBetaBest sbP.betaBestWs ⋆ array64 st0.pThetaCand sbP.thetaCandWs ⋆
              array64 st0.pRCand sbP.rCandWs ⋆ array (t := i8) st0.pCurAssign sbP.curAssignBs ⋆
              array (t := i8) st0.pStackBuf sbP.stackBs ⋆ R)) mP := by
        have h1 := (dfsFullMem_iff_expMem stN hPtN sbP mP).mpr hmPExp
        unfold L0VsolvStateMem at h1; rw [l0StateMem_split_cert] at h1
        rw [hPtN.1, hPtN.2.1, hPtN.2.2.1, hPtN.2.2.2.1, hPtN.2.2.2.2.1,
          hPtN.2.2.2.2.2.1, hPtN.2.2.2.2.2.2] at h1
        exact sep_cast h1 (by ac_rfl)
      refine head_wp_call
        (vs := (probPtr, lam0Ptr, st0.pBetaCand, st0.pWork2n, stPtr, ())) rfl
        (hPrimalL0 (probPtr, lam0Ptr, st0.pBetaCand, st0.pWork2n, stPtr, ()) mP _ X
          ⟨ps, pb, P, lam0, lam0Ws, sbP.betaCandWs, sbP.w2nWs, stN.cert, _, hmCandCall,
            hVal, hL0Val, hlamLen, hWfP.2.1, hWfP.2.2.2.2.1, hlamVal,
            fun okC w2nC certC mC2 hw2nLC hmC2 hokC => ?_⟩)
      let stC : BwenL0VsolvStateStruct := { stN with cert := certC }
      let sbC2 : L0VsolvBufs := { sbP with w2nWs := w2nC }
      have hWfC2 : L0VsolvBufsWf P.n P.p sbC2 :=
        ⟨hWfP.1, hWfP.2.1, hWfP.2.2.1, hWfP.2.2.2.1, hw2nLC,
          hWfP.2.2.2.2.2.1, hWfP.2.2.2.2.2.2⟩
      have hmC2Full : (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
          L0VsolvStateMem stPtr stC sbC2 ⋆ R) mC2 := by
        unfold L0VsolvStateMem; rw [l0StateMem_split_cert]
        rw [hPtN.1, hPtN.2.1, hPtN.2.2.1, hPtN.2.2.2.1, hPtN.2.2.2.2.1,
          hPtN.2.2.2.2.2.1, hPtN.2.2.2.2.2.2]
        exact sep_cast hmC2 (by ac_rfl)
      have hmC2Exp := (dfsFullMem_iff_expMem stC hPtN sbC2 mC2).mp hmC2Full
      clear hmC2 hmC2Full
      cases okC
      · sym =>
          fsteps_nogrp
          tactic =>
            exact hJinc _ stC sbC2 mC2 hWfC2 rfl hPtN hCurP hStkP hBestF hBetaBestF hStkInv
              ((dfsFullMem_iff_expMem stC hPtN sbC2 mC2).mpr hmC2Exp)
      obtain ⟨hCandPHiF, hCandBetaF, hCandBox, hCandObj⟩ := hokC rfl
      unfold DfsExpMem at hmC2Exp
      sym =>
        fsteps_nogrp
        fstep
        ftactic =>
          have hJinc2 : ∀ (jA : BitVec 64) (stA : BwenL0VsolvStateStruct) (sbA : L0VsolvBufs)
              (mA : Mem 64),
              L0VsolvBufsWf P.n P.p sbA → stA.nodesExplored = stN.nodesExplored → DfsPtEq stA st0 →
              sbA.curAssignBs = curBs → sbA.stackBs = sbL.stackBs → f64IsFinite stA.bestPHi = true →
              (∀ q : Fin P.p, f64IsFinite (sbA.betaBestWs.getD q.val 0#64) = true) →
              UnifiedL0OpenStackInv P lam0 (fun q => f64ValRat (sbA.betaBestWs.getD q.val 0#64))
                (f64ValRat stA.bestPHi) (f64ValRat tol)
                (decodeAssign P.p curBs ::
                  decodeStack P.p (bwenAlign8 P.p) sbL.stackBs (sp - 1#64).toNat) →
              (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
                L0VsolvStateMem stPtr stA sbA ⋆ R) mA →
              J (jA, ()) mA := by
            intro jA stA sbA mA hWfA hNodA hPtA hCurA hStkA hBestFA hBetaFA hInvA hmAFull
            apply hJ (jA, ()) mA
            sym =>
              fsteps_nogrp
              tactic =>
                exact hJinc jA stA sbA mA hWfA hNodA hPtA hCurA hStkA hBestFA hBetaFA hInvA hmAFull
          clear hJ
          sym =>
            fsteps_nogrp
            · ftactic =>
                have hLtBest : f64ValRat certC.P_hi < f64ValRat stC.bestPHi :=
                  (fcmpLeaf_eq_rat_lt hCandPHiF hBestF).mp (by assumption)
                let stU : BwenL0VsolvStateStruct := { stC with bestPHi := certC.P_hi }
                have hbBL : sbC2.betaBestWs.length = ps.p.toNat := by have := hWfC2.1; omega
                have hbCL : sbC2.betaCandWs.length = ps.p.toNat := by have := hWfC2.2.1; omega
                refine wp_loop_inv (ts := [i64])
                  (fun (jU, ()) mU =>
                    jU.toNat ≤ P.p ∧
                    ∃ bBW : List (BitVec 64),
                      bBW.length = ps.p.toNat ∧
                      (∀ q : Fin P.p, q.val < jU.toNat →
                        bBW.getD q.val 0#64 = sbC2.betaCandWs.getD q.val 0#64) ∧
                      (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
                        L0VsolvStateMem stPtr stU { sbC2 with betaBestWs := bBW } ⋆ R) mU)
                  (fun (jU, ()) _ => P.p - jU.toNat)
                  (fun Ju hJu => ?_) (fun Ju (jU, ()) mU hinvU ihU => ?_)
                · sym =>
                    fsteps_nogrp
                    tactic =>
                      exact ⟨Nat.zero_le _, sbC2.betaBestWs, hbBL, fun _ h => by simp at h,
                        (dfsFullMem_iff_expMem stU hPtN sbC2 _).mpr
                          (by unfold DfsExpMem; framecalc)⟩
                · rcases hinvU with ⟨hjLeU, bBW, hbBWL, hbEqU, hmUP⟩
                  have hmU :=
                    (dfsFullMem_iff_expMem stU hPtN { sbC2 with betaBestWs := bBW } mU).mp hmUP
                  clear hmUP; unfold DfsExpMem at hmU
                  sym =>
                    fsteps_nogrp
                    · tactic =>
                        have hjLt : jU.toNat < P.p := by omega
                        have hj1 := bv64_add1_toNat jU (by unfold l0VsolvMaxP at hPpMax; omega)
                        rw [hj1]; omega
                    · tactic =>
                        have hjLt : jU.toNat < P.p := by omega
                        have hj1 := bv64_add1_toNat jU (by unfold l0VsolvMaxP at hPpMax; omega)
                        let v := sbC2.betaCandWs[jU.toNat]'(by omega)
                        refine ⟨by rw [hj1]; omega, bBW.set jU.toNat v, by simp [hbBWL],
                          fun q hq => ?_,
                          (dfsFullMem_iff_expMem stU hPtN _ _).mpr (by unfold DfsExpMem; framecalc)⟩
                        rw [hj1] at hq
                        by_cases hqj : q.val = jU.toNat
                        · have hvE : v = sbC2.betaCandWs.getD q.val 0#64 :=
                            getElem_eq_getD sbC2.betaCandWs 0#64 (by omega) hqj.symm
                          rw [← hvE]
                          simp [List.getD_eq_getElem?_getD, hqj,
                            show jU.toNat < bBW.length by omega]
                        · have hne : jU.toNat ≠ q.val := by omega
                          simp only [List.getD_eq_getElem?_getD, List.getElem?_set_ne hne]
                          exact hbEqU q (by omega)
                    · tactic =>
                        have hEqAll : ∀ q : Fin P.p,
                            bBW.getD q.val 0#64 = sbC2.betaCandWs.getD q.val 0#64 :=
                          fun q => hbEqU q (by omega)
                        have hFunEq :
                            (fun q : Fin P.p => f64ValRat (bBW.getD q.val 0#64)) =
                            (fun q : Fin P.p => f64ValRat (sbC2.betaCandWs.getD q.val 0#64)) := by
                          funext q; rw [hEqAll q]
                        have hInvUp := unifiedL0_stack_incumbent_update hStkInv hCandBox hCandObj
                          (Rat.le_of_lt hLtBest)
                        rw [← hFunEq] at hInvUp
                        exact hJinc2 _ stU { sbC2 with betaBestWs := bBW } mU
                          ⟨by dsimp; omega, hWfC2.2.1, hWfC2.2.2.1, hWfC2.2.2.2.1, hWfC2.2.2.2.2.1,
                            hWfC2.2.2.2.2.2.1, hWfC2.2.2.2.2.2.2⟩
                          rfl hPtN hCurP hStkP hCandPHiF
                          (fun q => by rw [hEqAll q]; exact hCandBetaF q) hInvUp
                          ((dfsFullMem_iff_expMem stU hPtN _ mU).mpr hmU)
            · tactic =>
                exact hJinc2 _ stC sbC2 mC2 hWfC2 rfl hPtN hCurP hStkP hBestF hBetaBestF hStkInv
                  ((dfsFullMem_iff_expMem stC hPtN sbC2 mC2).mpr hmC2Exp)

/-! ## 6. Phase 1: `dfs_loop_wp` (Main Open-Stack DFS Loop) -/

set_option maxHeartbeats 500000 in
private theorem dfs_loop_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {probPtr lam0Ptr stPtr tol maxNodes flags pBV strideBV stackCap leafIters jInit : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb} {lam0 : RVec P.p}
    {lam0Ws : List (BitVec 64)} {st0 st1 : BwenL0VsolvStateStruct}
    {sb1 : L0VsolvBufs} {R : Mem 64 → Prop} {m1 : Mem 64}
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec)
    (hPrimalL0 : Γ.Has "bwen_l0_vsolv_primal_upper" bwenL0VsolvPrimalUpperSpec)
    (hDualL0 : Γ.Has "bwen_l0_vsolv_node_dual_lower" bwenL0VsolvNodeDualLowerSpec)
    (hScreenL0 : Γ.Has "bwen_l0_vsolv_screen_node" bwenL0VsolvScreenNodeSpec)
    (hPropose : Γ.Has "bwen_l0_vsolv_node_propose" bwenL0VsolvNodeProposeSpec)
    (hLeafCert : Γ.Has "bwen_l0_vsolv_leaf_certify" bwenL0VsolvLeafCertifySpec)
    (hVal : ValidatedProb ps pb P) (hL0Val : L0ValidProb P lam0)
    (hlamLen : lam0Ws.length = P.p)
    (hlamVal : ∀ j : Fin P.p,
      f64IsFinite (lam0Ws.getD j.val 0#64) = true ∧ f64ValRat (lam0Ws.getD j.val 0#64) = lam0 j)
    (htolF : f64IsFinite tol = true) (htolNN : 0 ≤ f64ValRat tol)
    (hpBV : pBV = ps.p) (hStrDef : strideBV = (ps.p + 7#64) &&& ~~~7#64)
    (hCapDef : stackCap = ps.p + 2#64)
    (hWf1 : L0VsolvBufsWf P.n P.p sb1) (hPt1 : DfsPtEq st1 st0)
    (hStkV1 : StackBytesValid P.p (bwenAlign8 P.p) sb1.stackBs 1)
    (hDepth1 : StackDepthInv (decodeStackSlot P.p (bwenAlign8 P.p) sb1.stackBs) 1)
    (hPot1 : stackPotential (decodeStack P.p (bwenAlign8 P.p) sb1.stackBs 1) ≤ 2 ^ (P.p + 1) - 1)
    (hBestPHiF : f64IsFinite st1.cert.P_hi = true)
    (hBeta0F : ∀ q : Fin P.p, f64IsFinite (sb1.betaBestWs.getD q.val 0#64) = true)
    (hInitInv : UnifiedL0OpenStackInv P lam0 (fun q => f64ValRat (sb1.betaBestWs.getD q.val 0#64))
      (f64ValRat st1.cert.P_hi) (f64ValRat tol)
      (decodeStack P.p (bwenAlign8 P.p) sb1.stackBs 1))
    (hm1Full : (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
      L0VsolvStateMem stPtr st1 sb1 ⋆ R) m1)
    (hQ : ∀ (ok : Bool) (st' : BwenL0VsolvStateStruct) (sb' : L0VsolvBufs) (m' : Mem 64),
      L0VsolvBufsWf P.n P.p sb' → DfsPtEq st' st0 →
      (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
        L0VsolvStateMem stPtr st' sb' ⋆ R) m' →
      (ok = true →
        f64IsFinite st'.bestPHi = true ∧
        (∀ j : Fin P.p, f64IsFinite (sb'.betaBestWs.getD j.val 0#64) = true) ∧
        let β_best : RVec P.p := fun j => f64ValRat (sb'.betaBestWs.getD j.val 0#64)
        P.BoxFeas β_best ∧ unifiedL0Obj P lam0 β_best ≤ f64ValRat st'.bestPHi ∧
        ∀ β : RVec P.p, P.BoxFeas β →
          unifiedL0Obj P lam0 β_best - unifiedL0Obj P lam0 β ≤ f64ValRat tol) →
      (DfsCompPre P lam0 tol maxNodes leafIters → ok = true) →
      Q (ok, ()) m') :
    wp Γ Q X (dfsLoopSub probPtr lam0Ptr stPtr tol maxNodes flags
      pBV strideBV stackCap leafIters jInit) m1 := by
  subst hpBV hStrDef hCapDef
  have hPp : ps.p.toNat = P.p := hVal.2.1
  have hPpMax : P.p ≤ l0VsolvMaxP := hL0Val.2.2.1
  let stride := bwenAlign8 P.p
  have hpLeStr : P.p ≤ stride := by dsimp only [stride]; unfold bwenAlign8; omega
  let strideBV : BitVec 64 := (ps.p + 7#64) &&& ~~~7#64
  have hStrBv : strideBV.toNat = stride := by
    dsimp only [strideBV, stride]
    rw [bwenAlign8_bv_eq ps.p (by unfold l0VsolvMaxP at hPpMax; omega), hPp]
  let st2 : BwenL0VsolvStateStruct :=
    { st1 with bestPHi := st1.cert.P_hi, minDLo := ivPInfBits,
               maxGapHi := 0#64, nodesExplored := 0#64 }
  have hm1Exp := (dfsFullMem_iff_expMem st1 hPt1 sb1 m1).mp hm1Full
  clear hm1Full; unfold DfsExpMem at hm1Exp
  unfold dfsLoopSub
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_loop_group (ts := [i64, i64])
        (fun k (_, sp, ()) mD =>
          sp.toNat ≤ P.p + 2 ∧
          ∃ (stL : BwenL0VsolvStateStruct) (sbL : L0VsolvBufs),
            L0VsolvBufsWf P.n P.p sbL ∧
            stL.nodesExplored.toNat ≤ maxNodes.toNat ∧
            maxNodes.toNat - stL.nodesExplored.toNat = k ∧
            DfsPtEq stL st0 ∧
            StackBytesValid P.p stride sbL.stackBs sp.toNat ∧
            StackDepthInv (decodeStackSlot P.p stride sbL.stackBs) sp.toNat ∧
            stL.nodesExplored.toNat +
              stackPotential (decodeStack P.p stride sbL.stackBs sp.toNat) ≤ 2 ^ (P.p + 1) - 1 ∧
            f64IsFinite stL.bestPHi = true ∧
            (∀ q : Fin P.p, f64IsFinite (sbL.betaBestWs.getD q.val 0#64) = true) ∧
            UnifiedL0OpenStackInv P lam0 (fun q => f64ValRat (sbL.betaBestWs.getD q.val 0#64))
              (f64ValRat stL.bestPHi) (f64ValRat tol)
              (decodeStack P.p stride sbL.stackBs sp.toNat) ∧
            (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
              L0VsolvStateMem stPtr stL sbL ⋆ R) mD)
        (fun Jt k (_, sp, ()) mD ihD hinvD => ?_) (fun Jt hJt => ?_)
      · rcases hinvD with ⟨hspLe, stL, sbL, hWfL, hNodesLe, hkEq, hPtL, hStkVL, hDepthL, hPotL,
          hBestF, hBetaBestF, hStkInv, hmDP⟩
        have hmD := (dfsFullMem_iff_expMem stL hPtL sbL mD).mp hmDP
        clear hmDP; unfold DfsExpMem at hmD
        sym =>
          fstep
          ftactic =>
            have hJexit : (sp = 0#64 ∨ maxNodes.toNat ≤ stL.nodesExplored.toNat) → J () mD := by
              intro hExitCond
              apply hJ () mD
              sym =>
                fsteps_nogrp
                · tactic =>
                    have hsp0 : sp.toNat = 0 := by
                      rw [show sp = 0#64 from by assumption]; rfl
                    rw [hsp0] at hStkInv
                    have hGlob := unifiedL0_stack_empty_global_opt hStkInv
                    let stOk : BwenL0VsolvStateStruct :=
                      { stL with cert := { stL.cert with certified := 1#64, errCode := 0#64 } }
                    exact hQ true stOk sbL _ hWfL hPtL
                      ((dfsFullMem_iff_expMem stOk hPtL sbL _).mpr (by unfold DfsExpMem; framecalc))
                      (fun _ => ⟨hBestF, hBetaBestF, hGlob⟩) (fun _ => rfl)
                · tactic =>
                    let stFail : BwenL0VsolvStateStruct :=
                      { stL with cert := { stL.cert with errCode := bwenErrGapAboveTol } }
                    refine hQ false stFail sbL _ hWfL hPtL
                      ((dfsFullMem_iff_expMem stFail hPtL sbL _).mpr
                        (by unfold DfsExpMem; dsimp only [stFail, bwenErrGapAboveTol]; framecalc))
                      (fun h => nomatch h) ?_
                    rintro ⟨_, _, _, _, _, _, _, _, hBud, _, _⟩
                    have hne0 : sp ≠ 0#64 := by assumption
                    have hspPos : 0 < sp.toNat := by
                      by_cases h0 : sp.toNat = 0
                      · exact absurd (BitVec.eq_of_toNat_eq h0) hne0
                      · omega
                    have hGe : maxNodes.toNat ≤ stL.nodesExplored.toNat :=
                      hExitCond.resolve_left hne0
                    have hLt := bnb_nodes_lt_budget_of_open hPotL
                      (decodeStack_ne_nil_of_pos sbL.stackBs hspPos) hBud
                    omega
            clear hJ
            sym =>
              fsteps_nogrp
              · ftactic =>
                have hspPos : 0 < sp.toNat := by
                  have : (0 : BitVec 64).toNat < sp.toNat := by assumption
                  exact this
                have hNodesLt : stL.nodesExplored.toNat < maxNodes.toNat := by assumption
                let sp1 : BitVec 64 := sp - 1#64
                have hsp1ToNat : sp1.toNat = sp.toNat - 1 := by dsimp only [sp1]; bv_omega
                have hsp1Lt : sp1.toNat < P.p + 2 := by omega
                have hStkSplit := array_i8_slot_split (base := st0.pStackBuf)
                  hWfL.2.2.2.2.2.2 hsp1Lt rfl hPpMax rfl hStrBv
                let slotBs := (sbL.stackBs.drop (sp1.toNat * stride)).take stride
                have hslotLen : slotBs.length = stride := by
                  dsimp only [slotBs, stride]
                  simp only [List.length_take, List.length_drop, hWfL.2.2.2.2.2.2]
                  have h1 : (sp1.toNat + 1) * bwenAlign8 P.p ≤ (P.p + 2) * bwenAlign8 P.p :=
                    Nat.mul_le_mul_right (bwenAlign8 P.p) hsp1Lt
                  have h2 : sp1.toNat * bwenAlign8 P.p + bwenAlign8 P.p =
                      (sp1.toNat + 1) * bwenAlign8 P.p := (Nat.succ_mul _ _).symm
                  omega
                have hslotGeP : ps.p.toNat ≤ slotBs.length := by omega
                have hcurLen : sbL.curAssignBs.length = stride := hWfL.2.2.2.2.2.1
                have hmDSlot :
                    (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos,
                        ps.pLamNeg, ps.pRho, ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind,
                        ps.pGroupW] ⋆
                      array64 stPtr [stL.cert.D_lo, stL.cert.P_hi, stL.cert.gap_hi, stL.cert.rad_hi,
                        stL.cert.tmp_lo, stL.cert.tmp_hi, stL.cert.certified,
                        stL.cert.screenedCount,
                        stL.cert.errCode, st0.pBetaBest, st0.pBetaCand, st0.pThetaCand, st0.pRCand,
                        st0.pWork2n, st0.pCurAssign, st0.pStackBuf, stL.bestPHi, stL.minDLo,
                        stL.maxGapHi, stL.nodesExplored] ⋆
                      array64 st0.pBetaBest sbL.betaBestWs ⋆
                      array64 st0.pBetaCand sbL.betaCandWs ⋆
                      array64 st0.pThetaCand sbL.thetaCandWs ⋆
                      array64 st0.pRCand sbL.rCandWs ⋆ array64 st0.pWork2n sbL.w2nWs ⋆
                      array (t := i8) st0.pCurAssign sbL.curAssignBs ⋆
                      array (t := i8) (st0.pStackBuf + sp1 * strideBV) slotBs ⋆
                      ((array (t := i8) st0.pStackBuf (sbL.stackBs.take (sp1.toNat * stride)) ⋆
                        array (t := i8) (st0.pStackBuf + sp1 * strideBV + BitVec.ofNat 64 stride)
                          ((sbL.stackBs.drop (sp1.toNat * stride)).drop stride)) ⋆
                       DfsProbTail lam0Ptr ps pb lam0Ws R)) mD := by
                  have hStkSplit' : array (t := i8) st0.pStackBuf sbL.stackBs =
                      (array (t := i8) (st0.pStackBuf + sp1 * strideBV) slotBs ⋆
                        (array (t := i8) st0.pStackBuf (sbL.stackBs.take (sp1.toNat * stride)) ⋆
                          array (t := i8) (st0.pStackBuf + sp1 * strideBV + BitVec.ofNat 64 stride)
                            ((sbL.stackBs.drop (sp1.toNat * stride)).drop stride))) := hStkSplit
                  rw [hStkSplit'] at hmD; framecalc
                clear hmD
                refine wp_loop_inv (ts := [i64])
                  (fun (j, ()) mC =>
                    j.toNat ≤ P.p ∧
                    ∃ curBs : List (BitVec 8),
                      curBs.length = stride ∧
                      (∀ q : Fin P.p, q.val < j.toNat →
                        curBs.getD q.val 0#8 =
                          sbL.stackBs.getD (sp1.toNat * stride + q.val) 0#8) ∧
                      (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos,
                          ps.pLamNeg, ps.pRho, ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind,
                          ps.pGroupW] ⋆
                        array64 stPtr [stL.cert.D_lo, stL.cert.P_hi, stL.cert.gap_hi,
                          stL.cert.rad_hi, stL.cert.tmp_lo, stL.cert.tmp_hi, stL.cert.certified,
                          stL.cert.screenedCount, stL.cert.errCode, st0.pBetaBest, st0.pBetaCand,
                          st0.pThetaCand, st0.pRCand, st0.pWork2n, st0.pCurAssign, st0.pStackBuf,
                          stL.bestPHi, stL.minDLo, stL.maxGapHi, stL.nodesExplored] ⋆
                        array64 st0.pBetaBest sbL.betaBestWs ⋆
                        array64 st0.pBetaCand sbL.betaCandWs ⋆
                        array64 st0.pThetaCand sbL.thetaCandWs ⋆
                        array64 st0.pRCand sbL.rCandWs ⋆ array64 st0.pWork2n sbL.w2nWs ⋆
                        array (t := i8) st0.pCurAssign curBs ⋆
                        array (t := i8) (st0.pStackBuf + sp1 * strideBV) slotBs ⋆
                        ((array (t := i8) st0.pStackBuf (sbL.stackBs.take (sp1.toNat * stride)) ⋆
                          array (t := i8) (st0.pStackBuf + sp1 * strideBV + BitVec.ofNat 64 stride)
                            ((sbL.stackBs.drop (sp1.toNat * stride)).drop stride)) ⋆
                         DfsProbTail lam0Ptr ps pb lam0Ws R)) mC)
                  (fun (j, ()) _ => P.p - j.toNat)
                  (fun Jc hJc => ?_) (fun Jc (j, ()) mC hinvC ihC => ?_)
                · sym =>
                    fsteps_nogrp
                    tactic =>
                      exact ⟨Nat.zero_le _, sbL.curAssignBs, hcurLen,
                        fun _ h => by simp at h, hmDSlot⟩
                · rcases hinvC with ⟨hjLeC, curBs, hcurLC, hcurEq, hmC⟩
                  have hcurGeP : ps.p.toNat ≤ curBs.length := by omega
                  sym =>
                    fsteps_nogrp
                    · tactic =>
                        have hjLt : j.toNat < P.p := by omega
                        have hj1 := bv64_add1_toNat j (by unfold l0VsolvMaxP at hPpMax; omega)
                        rw [hj1]; omega
                    · tactic =>
                        have hjLt : j.toNat < P.p := by omega
                        have hj1 := bv64_add1_toNat j (by unfold l0VsolvMaxP at hPpMax; omega)
                        rename_i pk hpkEq hpkLen hm'
                        refine ⟨by rw [hj1]; omega, pk, by omega, fun q hq => ?_,
                          sep_cast hm' (by ac_rfl)⟩
                        rw [hpkEq]; rw [hj1] at hq
                        by_cases hqj : q.val = j.toNat
                        · have hidx :
                              j.toNat + (ps.p.toNat + 7 &&& 18446744073709551608) +
                                sp.toNat * (ps.p.toNat + 7 &&& 18446744073709551608) -
                              ((ps.p.toNat + 7 &&& 18446744073709551608) +
                                sp.toNat * (ps.p.toNat + 7 &&& 18446744073709551608)) =
                              j.toNat := by omega
                          simp only [hidx]
                          have h1 : (curBs.set j.toNat (slotBs[j.toNat]'(by omega))).getD
                              q.val 0#8 = slotBs[j.toNat]'(by omega) := by
                            simp [List.getD_eq_getElem?_getD, hqj,
                              show j.toNat < curBs.length by omega]
                          rw [h1, hqj, getElem_eq_getD slotBs 0#8 (by omega) rfl]
                          dsimp only [slotBs]
                          simp only [List.getD_eq_getElem?_getD, List.getElem?_take,
                            List.getElem?_drop, show j.toNat < stride by omega, ↓reduceIte]
                        · have hne : j.toNat ≠ q.val := by omega
                          simp only [List.getD_eq_getElem?_getD, List.getElem?_set_ne hne]
                          exact hcurEq q (by omega)
                    · ftactic =>
                        have hCurEqSlot : decodeAssign P.p curBs =
                            decodeStackSlot P.p stride sbL.stackBs sp1.toNat := by
                          funext q; unfold decodeAssign decodeStackSlot; rw [hcurEq q (by omega)]
                        have hStkCons : decodeStack P.p stride sbL.stackBs sp.toNat =
                            decodeAssign P.p curBs ::
                              decodeStack P.p stride sbL.stackBs sp1.toNat := by
                          have hspEq : sp.toNat = sp1.toNat + 1 := by omega
                          rw [hspEq, hCurEqSlot]; rfl
                        rw [hStkCons] at hStkInv
                        let sbC : L0VsolvBufs := { sbL with curAssignBs := curBs }
                        have hWfC : L0VsolvBufsWf P.n P.p sbC :=
                          ⟨hWfL.1, hWfL.2.1, hWfL.2.2.1, hWfL.2.2.2.1,
                            hWfL.2.2.2.2.1, hcurLC, hWfL.2.2.2.2.2.2⟩
                        have hmCRejoin :
                            DfsExpMem probPtr lam0Ptr stPtr ps pb lam0Ws st0 stL sbC R mC := by
                          unfold DfsExpMem
                          dsimp only [sbC, slotBs, stride, strideBV] at hmC hStkSplit ⊢
                          rw [hStkSplit]; exact sep_cast hmC (by ac_rfl)
                        clear hmC; unfold DfsExpMem at hmCRejoin
                        sym =>
                          fsteps_nogrp
                          ftactic =>
                            let stN : BwenL0VsolvStateStruct :=
                              { stL with nodesExplored := stL.nodesExplored + 1#64 }
                            have hNodesN : stN.nodesExplored.toNat =
                                stL.nodesExplored.toNat + 1 := by
                              dsimp only [stN]
                              have hlt64 : stL.nodesExplored.toNat + 1 < 2 ^ 64 := by
                                have := maxNodes.isLt; omega
                              exact bv64_add1_toNat stL.nodesExplored hlt64
                            refine head_wp_call
                              (vs := (probPtr, lam0Ptr, st0.pCurAssign, st0.pBetaCand,
                                st0.pThetaCand, st0.pRCand, ())) rfl
                              (hPropose (probPtr, lam0Ptr, st0.pCurAssign, st0.pBetaCand,
                                st0.pThetaCand, st0.pRCand, ()) _ _ X
                                ⟨ps, pb, P, lam0, lam0Ws, sbC.betaCandWs, sbC.thetaCandWs,
                                  sbC.rCandWs, sbC.curAssignBs,
                                  BwenL0VsolvStateMem stPtr stN ⋆
                                    array64 st0.pBetaBest sbC.betaBestWs ⋆
                                    array64 st0.pWork2n sbC.w2nWs ⋆
                                    array (t := i8) st0.pStackBuf sbC.stackBs ⋆ R,
                                  by
                                    suffices h1 : DfsExpMem probPtr lam0Ptr stPtr ps pb lam0Ws st0
                                        stN sbC R _ by
                                      have h2 := (dfsFullMem_iff_expMem stN hPtL sbC _).mpr h1
                                      unfold L0VsolvStateMem at h2
                                      rw [hPtL.1, hPtL.2.1, hPtL.2.2.1, hPtL.2.2.2.1,
                                        hPtL.2.2.2.2.1, hPtL.2.2.2.2.2.1, hPtL.2.2.2.2.2.2] at h2
                                      exact sep_cast h2 (by ac_rfl)
                                    unfold DfsExpMem; dsimp only [stN, sbC]; framecalc,
                                  hVal, hL0Val, hlamLen, by rw [hcurLC]; exact hpLeStr,
                                  by rw [hcurLC]; dsimp only [stride]; unfold l0VsolvMaxP at hPpMax
                                     unfold bwenAlign8; omega,
                                  hWfC.2.1, hWfC.2.2.1, hWfC.2.2.2.1,
                                  fun bC1 tC1 rC1 mP hbC1L htC1L hrC1L hmP => ?_⟩)
                            let sbP : L0VsolvBufs :=
                              { sbC with betaCandWs := bC1, thetaCandWs := tC1, rCandWs := rC1 }
                            have hWfP : L0VsolvBufsWf P.n P.p sbP :=
                              ⟨hWfC.1, hbC1L, htC1L, hrC1L, hWfC.2.2.2.2.1,
                                hWfC.2.2.2.2.2.1, hWfC.2.2.2.2.2.2⟩
                            have hmPFull : (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
                                L0VsolvStateMem stPtr stN sbP ⋆ R) mP := by
                              unfold L0VsolvStateMem
                              rw [hPtL.1, hPtL.2.1, hPtL.2.2.1, hPtL.2.2.2.1, hPtL.2.2.2.2.1,
                                hPtL.2.2.2.2.2.1, hPtL.2.2.2.2.2.2]
                              exact sep_cast hmP (by ac_rfl)
                            have hCurVC : AssignBytesValid P.p curBs := fun q => by
                              rw [hcurEq q (by omega)]
                              exact hStkVL sp1.toNat (by omega) q
                            have hPotN : stN.nodesExplored.toNat - 1 +
                                stackPotential (decodeStackSlot P.p stride sbL.stackBs sp1.toNat ::
                                  decodeStack P.p stride sbL.stackBs sp1.toNat) ≤
                                2 ^ (P.p + 1) - 1 := by
                              have hspEq : sp.toNat = sp1.toNat + 1 := by omega
                              have hDecEq : decodeStack P.p stride sbL.stackBs sp.toNat =
                                  decodeStackSlot P.p stride sbL.stackBs sp1.toNat ::
                                    decodeStack P.p stride sbL.stackBs sp1.toNat := by
                                rw [hspEq]; rfl
                              rw [hNodesN, ← hDecEq]; omega
                            have hScrC : ∀ k : Fin P.p, decodeAssign P.p curBs k = .undec →
                                decodeStackSlot P.p stride sbL.stackBs sp1.toNat k = .undec :=
                              fun k hk => by rw [← hCurEqSlot]; exact hk
                            have hLoopBack : ∀ (jN spN : BitVec 64)
                                (stN' : BwenL0VsolvStateStruct) (sbN' : L0VsolvBufs) (mN' : Mem 64),
                                spN.toNat ≤ P.p + 2 → L0VsolvBufsWf P.n P.p sbN' →
                                stN'.nodesExplored = stN.nodesExplored → DfsPtEq stN' st0 →
                                StackBytesValid P.p (bwenAlign8 P.p) sbN'.stackBs spN.toNat →
                                StackDepthInv (decodeStackSlot P.p (bwenAlign8 P.p) sbN'.stackBs)
                                  spN.toNat →
                                stN'.nodesExplored.toNat +
                                  stackPotential (decodeStack P.p (bwenAlign8 P.p) sbN'.stackBs
                                    spN.toNat) ≤ 2 ^ (P.p + 1) - 1 →
                                f64IsFinite stN'.bestPHi = true →
                                (∀ q : Fin P.p,
                                  f64IsFinite (sbN'.betaBestWs.getD q.val 0#64) = true) →
                                UnifiedL0OpenStackInv P lam0
                                  (fun q => f64ValRat (sbN'.betaBestWs.getD q.val 0#64))
                                  (f64ValRat stN'.bestPHi) (f64ValRat tol)
                                  (decodeStack P.p (bwenAlign8 P.p) sbN'.stackBs spN.toNat) →
                                (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
                                  L0VsolvStateMem stPtr stN' sbN' ⋆ R) mN' →
                                Jt (jN, spN, ()) mN' := by
                              intro jN spN stN' sbN' mN' hspN hWfN' hNodN' hPtN' hStkVN' hDepN'
                                hPotN' hBestN' hBetaN' hInvN' hmN'
                              have hNodNat : stN'.nodesExplored.toNat =
                                  stL.nodesExplored.toNat + 1 := by
                                rw [hNodN', hNodesN]
                              exact ihD (maxNodes.toNat - stN'.nodesExplored.toNat)
                                (jN, spN, ()) mN' (by omega)
                                ⟨hspN, stN', sbN', hWfN', by omega, rfl,
                                  hPtN', hStkVN', hDepN', hPotN', hBestN', hBetaN', hInvN', hmN'⟩
                            exact (dfs_inc_wp (X := X) (flags := flags) (stN := stN)
                              (maxNodes := maxNodes) (jVal := j) hSubHi hPrimalL0 hDualL0
                              hScreenL0 hLeafCert hVal hL0Val hlamLen hlamVal htolF htolNN rfl
                              rfl rfl rfl hspPos hspLe hWfP hPtL rfl rfl
                              hCurVC hStkVL hDepthL (by omega) hPotN hScrC hBestF hBetaBestF
                              hStkInv hmPFull
                              (fun stE sbE mE hWfE hPtE hmE hNoComp =>
                                hQ false stE sbE mE hWfE hPtE hmE (fun h => nomatch h)
                                  (fun hC => absurd hC hNoComp))
                              hLoopBack)
              · tactic =>
                  exact Or.inr (by
                    have : ¬(stL.nodesExplored.toNat < maxNodes.toNat) := by assumption
                    omega)
              · tactic =>
                  exact Or.inl (by
                    have hle : ¬((0 : BitVec 64).toNat < sp.toNat) := by assumption
                    have h0 : sp.toNat = 0 := by simp at hle; omega
                    exact BitVec.eq_of_toNat_eq h0)
      · sym =>
          fsteps_nogrp
          tactic =>
            exact hJt maxNodes.toNat (jInit, 1#64, ()) _
              ⟨by simp, st2, sb1, hWf1, Nat.zero_le _, by simp [st2], hPt1, hStkV1, hDepth1,
                by simpa [st2] using hPot1, hBestPHiF, hBeta0F, hInitInv,
                (dfsFullMem_iff_expMem st2 hPt1 sb1 _).mpr
                  (by unfold DfsExpMem; dsimp only [st2, ivPInfBits]; framecalc)⟩

/-! ## 7. Main Entry: `bwen_l0_vsolv_dfs_core_wp` -/

set_option maxHeartbeats 500000 in
public theorem bwen_l0_vsolv_dfs_core_wp (Γ : Env)
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec)
    (hPrimalL0 : Γ.Has "bwen_l0_vsolv_primal_upper" bwenL0VsolvPrimalUpperSpec)
    (hDualL0 : Γ.Has "bwen_l0_vsolv_node_dual_lower" bwenL0VsolvNodeDualLowerSpec)
    (hScreenL0 : Γ.Has "bwen_l0_vsolv_screen_node" bwenL0VsolvScreenNodeSpec)
    (hPropose : Γ.Has "bwen_l0_vsolv_node_propose" bwenL0VsolvNodeProposeSpec)
    (hLeafPrimal : Γ.Has "bwen_l0_vsolv_leaf_primal_upper" bwenL0VsolvLeafPrimalUpperSpec)
    (hLeafCert : Γ.Has "bwen_l0_vsolv_leaf_certify" bwenL0VsolvLeafCertifySpec) :
    ∀ xs m Q X, bwenL0VsolvDfsCoreSpec xs m Q X →
      Func.wp Γ bwen_l0_vsolv_dfs_core_body xs m Q X := by
  rintro ⟨probPtr, lam0Ptr, stPtr, tol, maxNodes, flags, ⟨⟩⟩ mem Q X
    ⟨ps, pb, P, lam0, lam0Ws, st0, sb0, R, hm, hVal, hL0Val, hWf0, hlamLen, hlamVal,
      htolF, htolNN, hQ⟩
  unfold Func.wp bwen_l0_vsolv_dfs_core_body
  have hPp : ps.p.toNat = P.p := hVal.2.1
  have hPpMax : P.p ≤ l0VsolvMaxP := hL0Val.2.2.1
  let stride := bwenAlign8 P.p
  have hpLeStr : P.p ≤ stride := by dsimp only [stride]; unfold bwenAlign8; omega
  have hm0 := (dfsFullMem_iff_expMem st0 (dfsPtEq_refl st0) sb0 mem).mp hm
  clear hm; unfold DfsExpMem at hm0
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_join_same (ts := [i64])
        (fun (li1, ()) => li1 = if (flags >>> 16#64) = 0#64 then 256#64 else flags >>> 16#64)
        ?_ ?_
      rotate_left 1
      · intro Jli1 hJli1
        sym =>
          fsteps_nogrp
          · tactic =>
              have h0 : (flags >>> 16#64) = 0#64 := by assumption
              simp [h0]
          · tactic =>
              have hne : (flags >>> 16#64) ≠ 0#64 := by assumption
              change flags >>> 16#64 = _
              rw [ite_eq_right hne]
      rintro Jli1 ⟨li1, ⟨⟩⟩ hLi1Eq
      refine wp_join_same (ts := [i64])
        (fun (leafIters, ()) => leafIters.toNat = l0VsolvEffLeafIters flags) ?_ ?_
      rotate_left 1
      · intro Jli hJli
        sym =>
          fsteps_nogrp
          · tactic =>
              have hgt : (4096#64 : BitVec 64).ult li1 = true := by
                have hlt : 4096 < li1.toNat := by assumption
                simpa [BitVec.ult] using hlt
              have h := dfs_leaf_iters_eq flags
              dsimp only at h
              rw [← hLi1Eq, hgt] at h
              simpa using h
          · tactic =>
              have hng : (4096#64 : BitVec 64).ult li1 = false := by
                have hle : ¬(4096 < li1.toNat) := by assumption
                cases h : (4096#64 : BitVec 64).ult li1
                · rfl
                · exfalso; exact hle (by simpa [BitVec.ult] using h)
              have h := dfs_leaf_iters_eq flags
              dsimp only at h
              rw [← hLi1Eq, hng] at h
              simpa using h
      · rintro Jli ⟨leafIters, ⟨⟩⟩ hLeafItersEq
        refine wp_loop_inv (ts := [i64])
          (fun (j, ()) m1 =>
            j.toNat ≤ P.p ∧
            ∃ sb1 : L0VsolvBufs,
              L0VsolvBufsWf P.n P.p sb1 ∧
              (∀ k : Fin P.p, k.val < j.toNat → sb1.betaBestWs.getD k.val 0#64 = 0#64) ∧
              (∀ k : Fin P.p, k.val < j.toNat → sb1.stackBs.getD k.val 0#8 = 0#8) ∧
              (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
                L0VsolvStateMem stPtr st0 sb1 ⋆ R) m1)
          (fun (j, ()) _ => P.p - j.toNat)
          (fun J1 hJ1 => ?_) (fun J1 (j, ()) m1 hinv1 ih1 => ?_)
        · sym =>
            fsteps_nogrp
            tactic =>
              exact ⟨Nat.zero_le _, sb0, hWf0, fun _ h => by simp at h, fun _ h => by simp at h,
                (dfsFullMem_iff_expMem st0 (dfsPtEq_refl st0) sb0 mem).mpr hm0⟩
        · rcases hinv1 with ⟨hjLe, sb1, hWf1, hZeroB1, hZero1, hm1P⟩
          have hm1 := (dfsFullMem_iff_expMem st0 (dfsPtEq_refl st0) sb1 m1).mp hm1P
          clear hm1P; unfold DfsExpMem at hm1
          have hbLen1 : sb1.betaBestWs.length = ps.p.toNat := by have := hWf1.1; omega
          have hstkGeP : ps.p.toNat ≤ sb1.stackBs.length := by
            have := hWf1.2.2.2.2.2.2; have := P.hp.1
            have h2 : 0 < bwenAlign8 P.p := by unfold bwenAlign8; omega
            have h3 : P.p + 2 ≤ (P.p + 2) * bwenAlign8 P.p := Nat.le_mul_of_pos_right _ h2
            omega
          sym =>
            fsteps_nogrp
            · tactic =>
                have hjLt : j.toNat < P.p := by omega
                have hj1 := bv64_add1_toNat j (by unfold l0VsolvMaxP at hPpMax; omega)
                rw [hj1]; omega
            · tactic =>
                have hjLt : j.toNat < P.p := by omega
                have hj1 := bv64_add1_toNat j (by unfold l0VsolvMaxP at hPpMax; omega)
                let sb1' : L0VsolvBufs :=
                  { sb1 with betaBestWs := sb1.betaBestWs.set j.toNat 0#64,
                             stackBs := sb1.stackBs.set j.toNat 0#8 }
                refine ⟨by rw [hj1]; omega, sb1',
                  ⟨by simp [sb1', hWf1.1], hWf1.2.1, hWf1.2.2.1, hWf1.2.2.2.1, hWf1.2.2.2.2.1,
                    hWf1.2.2.2.2.2.1, by simp [sb1', hWf1.2.2.2.2.2.2]⟩,
                  fun k hk => ?_, fun k hk => ?_,
                  (dfsFullMem_iff_expMem st0 (dfsPtEq_refl st0) sb1' _).mpr
                    (by unfold DfsExpMem; dsimp only [sb1']; framecalc)⟩
                · rw [hj1] at hk; dsimp only [sb1']
                  by_cases hkj : k.val = j.toNat
                  · rw [hkj]
                    simp [List.getD_eq_getElem?_getD, show j.toNat < sb1.betaBestWs.length by omega]
                  · have hne : j.toNat ≠ k.val := by omega
                    simp only [List.getD_eq_getElem?_getD, List.getElem?_set_ne hne]
                    exact hZeroB1 k (by omega)
                · rw [hj1] at hk; dsimp only [sb1']
                  by_cases hkj : k.val = j.toNat
                  · rw [hkj]
                    simp [List.getD_eq_getElem?_getD, show j.toNat < sb1.stackBs.length by omega]
                  · have hne : j.toNat ≠ k.val := by omega
                    simp only [List.getD_eq_getElem?_getD, List.getElem?_set_ne hne]
                    exact hZero1 k (by omega)
            · ftactic =>
                have hZeroBAll : ∀ k : Fin P.p, sb1.betaBestWs.getD k.val 0#64 = 0#64 :=
                  fun k => hZeroB1 k (by omega)
                have hRootAll : ∀ k : Fin P.p, sb1.stackBs.getD k.val 0#8 = 0#8 :=
                  fun k => hZero1 k (by omega)
                have hmPrCall :
                    (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
                      array64 st0.pBetaBest sb1.betaBestWs ⋆
                      BwenCertOutMem stPtr st0.cert ⋆
                      (array64 (stPtr + 72#64)
                          [st0.pBetaBest, st0.pBetaCand, st0.pThetaCand, st0.pRCand, st0.pWork2n,
                           st0.pCurAssign, st0.pStackBuf, st0.bestPHi, st0.minDLo, st0.maxGapHi,
                           st0.nodesExplored] ⋆
                        array64 st0.pBetaCand sb1.betaCandWs ⋆
                        array64 st0.pThetaCand sb1.thetaCandWs ⋆ array64 st0.pRCand sb1.rCandWs ⋆
                        array64 st0.pWork2n sb1.w2nWs ⋆
                        array (t := i8) st0.pCurAssign sb1.curAssignBs ⋆
                        array (t := i8) st0.pStackBuf sb1.stackBs ⋆ R)) m1 := by
                  have h1 := (dfsFullMem_iff_expMem st0 (dfsPtEq_refl st0) sb1 m1).mpr hm1
                  unfold L0VsolvStateMem at h1; rw [l0StateMem_split_cert] at h1
                  exact sep_cast h1 (by ac_rfl)
                refine head_wp_call
                  (vs := (probPtr, lam0Ptr, st0.pBetaBest, stPtr, ())) rfl
                  (hLeafPrimal (probPtr, lam0Ptr, st0.pBetaBest, stPtr, ()) m1 _ X
                    ⟨ps, pb, P, lam0, lam0Ws, sb1.betaBestWs, st0.cert, _, hmPrCall,
                      hVal, hL0Val, hlamLen, hWf1.1, hlamVal,
                      fun ok0 cert1 m2 hm2 hok0 hPrimReg => ?_⟩)
                let st1 : BwenL0VsolvStateStruct := { st0 with cert := cert1 }
                have hm2Full : (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
                    L0VsolvStateMem stPtr st1 sb1 ⋆ R) m2 := by
                  unfold L0VsolvStateMem; rw [l0StateMem_split_cert]
                  exact sep_cast hm2 (by ac_rfl)
                cases ok0
                · have hm2Exp := (dfsFullMem_iff_expMem st1 (dfsPtEq_refl st0) sb1 m2).mp hm2Full
                  clear hm1 hmPrCall hm2 hm2Full
                  unfold DfsExpMem at hm2Exp
                  let st1' : BwenL0VsolvStateStruct :=
                    { st1 with bestPHi := ivPInfBits, minDLo := ivNInfBits,
                               maxGapHi := ivPInfBits, nodesExplored := 0#64 }
                  sym =>
                    fsteps_nogrp
                    tactic =>
                      refine hQ false st1' sb1 _ hWf1 (dfsPtEq_refl st0)
                        ((dfsFullMem_iff_expMem st1' (dfsPtEq_refl st0) sb1 _).mpr (by
                          unfold DfsExpMem; dsimp only [st1', ivPInfBits, ivNInfBits]; framecalc))
                        (fun h => nomatch h) ?_
                      intro loVal hiVal hlo hhi hcurv Rg M_lam0 hReg _ _ _
                      have hFin0 : ∀ k : Fin P.p,
                          f64IsFinite (sb1.betaBestWs.getD k.val 0#64) = true := fun k => by
                        rw [hZeroBAll k]; exact f64IsFinite_zero
                      have hBox0 : P.BoxFeas
                          (fun k : Fin P.p => f64ValRat (sb1.betaBestWs.getD k.val 0#64)) :=
                        fun k => by
                          dsimp only; rw [hZeroBAll k, f64ValRat_zero]
                          exact ⟨(hL0Val.2.2.2 k).1, (hL0Val.2.2.2 k).2.1⟩
                      exact (hPrimReg loVal hiVal hlo hhi hcurv Rg M_lam0 hReg hFin0 hBox0).1
                obtain ⟨hBestPHiF, hBeta0F, hBeta0Box, hBeta0Obj⟩ := hok0 rfl
                have hInitInv : UnifiedL0OpenStackInv P lam0
                    (fun q => f64ValRat (sb1.betaBestWs.getD q.val 0#64))
                    (f64ValRat st1.cert.P_hi) (f64ValRat tol)
                    (decodeStack P.p stride sb1.stackBs 1) := by
                  rw [decodeStack_root sb1.stackBs hRootAll]
                  exact unifiedL0_stack_init hBeta0Box hBeta0Obj
                have hStkV1 : StackBytesValid P.p stride sb1.stackBs 1 :=
                  stackBytesValid_init sb1.stackBs hRootAll
                have hDepth1 : StackDepthInv (decodeStackSlot P.p stride sb1.stackBs) 1 :=
                  stackDepthInv_init _ (decodeStackSlot_root sb1.stackBs hRootAll)
                have hPot1 : stackPotential (decodeStack P.p stride sb1.stackBs 1) ≤
                    2 ^ (P.p + 1) - 1 := by
                  rw [decodeStack_root sb1.stackBs hRootAll, stackPotential_root]; omega
                sym =>
                  fstep
                  ftactic =>
                    exact (dfs_loop_wp (X := X) (flags := flags) (jInit := j) (st1 := st1)
                      hSubHi hPrimalL0 hDualL0 hScreenL0 hPropose
                      hLeafCert hVal hL0Val hlamLen hlamVal htolF htolNN rfl rfl rfl hWf1
                      (dfsPtEq_refl st0) hStkV1 hDepth1 hPot1 hBestPHiF hBeta0F hInitInv hm2Full
                      (fun ok st' sb' m' hWf' hPt' hm' hSound hComp =>
                        hQ ok st' sb' m' hWf' hPt' hm' hSound
                          (fun loVal hiVal hlo hhi hcurv Rg M_lam0 hReg hBud hFl hIt =>
                            hComp ⟨loVal, hiVal, hlo, hhi, hcurv, Rg, M_lam0, hReg, hBud, hFl,
                              hLeafItersEq.symm ▸ hIt⟩)))

#assert_std3 bwen_l0_vsolv_dfs_core_wp

end LeanQbe.T.Examples.NumOpt.Proofs.L0Solver.DfsCore
