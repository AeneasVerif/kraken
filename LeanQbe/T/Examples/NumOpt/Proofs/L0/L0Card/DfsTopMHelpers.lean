/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardSpecs
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Card.MathHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.CheckerHelpers
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalcExt.SubExpr

/-!
# `NumOpt.Proofs.L0Card.DfsTopMHelpers`: Pure Helpers & `c0_subexpr!` Slices for `DfsTopM`

Shared pure counting, bound-decoding, Top-`M` pool-update, stack-slot split/rejoin, expanded
state-heap (`CardDfsExpMem`), and structural `c0_subexpr!` phase definitions for
`bwen_l0_card_dfs_core_wp` (`<= std3`, zero `sorry`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Proofs.L0Card.DfsTopMHelpers

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext FC.Head LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Src.L0CardSolver
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.MathHelpers
open LeanQbe.T.Examples.GrindCheckers.Common
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind

/-! ## 1. Pure Helpers: Counting, Bounds, Pool Updates, Stack Slots, & State Heap -/

public theorem bv8_zext32_eq_iff (b : BitVec 8) (k : Nat) (hk : k < 256) :
    b.zeroExtend 32 = BitVec.ofNat 32 k ↔ b = BitVec.ofNat 8 k := by
  constructor <;> intro h <;> bv_omega

public theorem decodeCardMode_cap (flags : BitVec 64) (K : Nat) :
    (decodeCardMode flags K).cap = K := by
  unfold decodeCardMode
  split <;> rfl

public theorem decodeCardMode_eq_exact {flags : BitVec 64} {K : Nat}
    (h : (flags &&& 1#64) ≠ 0#64) :
    decodeCardMode flags K = .exact K := by
  unfold decodeCardMode
  have hb : ((flags &&& 1#64) != 0#64) = true := bne_iff_ne.mpr h
  simp [hb]

public theorem decodeCardMode_eq_atMost {flags : BitVec 64} {K : Nat}
    (h : (flags &&& 1#64) = 0#64) :
    decodeCardMode flags K = .atMost K := by
  unfold decodeCardMode
  simp [h]

@[expose] public def prefixCount {p : Nat} (pred : Fin p → Bool) (k : Nat) : Nat :=
  ((List.finRange p).take k).foldl (fun acc j => if pred j then acc + 1 else acc) 0

public theorem prefixCount_zero {p : Nat} (pred : Fin p → Bool) :
    prefixCount pred 0 = 0 := rfl

public theorem prefixCount_succ {p : Nat} (pred : Fin p → Bool) {k : Nat} (hk : k < p) :
    prefixCount pred (k + 1) = prefixCount pred k + if pred ⟨k, hk⟩ then 1 else 0 := by
  unfold prefixCount
  have hklt : k < (List.finRange p).length := by simp [hk]
  rw [List.take_succ_eq_append_getElem hklt, List.foldl_append]
  simp only [List.foldl_cons, List.foldl_nil, List.getElem_finRange]
  cases h : pred ⟨k, hk⟩ <;> simp [h]

public theorem prefixCount_full {p : Nat} (pred : Fin p → Bool) :
    prefixCount pred p = finCount pred := by
  unfold prefixCount finCount
  rw [List.take_of_length_le (by simp)]

public theorem prefixCount_le {p : Nat} (pred : Fin p → Bool) :
    ∀ k : Nat, k ≤ p → prefixCount pred k ≤ k
  | 0, _ => Nat.le_refl 0
  | k + 1, hk => by
    rw [prefixCount_succ pred (by omega)]
    have ih := prefixCount_le pred k (by omega)
    cases pred ⟨k, by omega⟩ <;> simp <;> omega

public theorem decodeNodeState_eq_fixed1_iff (b : BitVec 8) :
    (decodeNodeState b == .fixed1) = true ↔ b = 2#8 := by
  unfold decodeNodeState
  by_cases h1 : b = 1#8
  · subst h1; decide
  · by_cases h2 : b = 2#8
    · subst h2; decide
    · simp [h1, h2]

public theorem decodeNodeState_eq_undec_iff (b : BitVec 8) :
    (decodeNodeState b == .undec) = true ↔ (b ≠ 1#8 ∧ b ≠ 2#8) := by
  unfold decodeNodeState
  by_cases h1 : b = 1#8
  · subst h1; decide
  · by_cases h2 : b = 2#8
    · subst h2; decide
    · simp [h1, h2]

public theorem decodeLoBound_eq_some_zero {w : BitVec 64} {lo : Option Rat}
    (hdec : decodeLoBound w = some lo) (heq0 : fcmpLeaf .eq .d w 0#64 = true) :
    lo = some 0 := by
  unfold decodeLoBound at hdec
  by_cases hf : f64IsFinite w = true
  · simp only [hf, ↓reduceIte, Option.some.injEq] at hdec
    have hz := (fcmpLeaf_eq_zero_iff hf).mp heq0
    rw [← hdec, hz]
  · simp only [hf, Bool.false_eq_true, ↓reduceIte] at hdec
    by_cases hni : (w == 0xFFF0000000000000#64) = true
    · have hw : w = 0xFFF0000000000000#64 := beq_iff_eq.mp hni
      subst hw; exact absurd heq0 (by decide)
    · simp [hni] at hdec

public theorem decodeHiBound_eq_some_zero {w : BitVec 64} {hi : Option Rat}
    (hdec : decodeHiBound w = some hi) (heq0 : fcmpLeaf .eq .d w 0#64 = true) :
    hi = some 0 := by
  unfold decodeHiBound at hdec
  by_cases hf : f64IsFinite w = true
  · simp only [hf, ↓reduceIte, Option.some.injEq] at hdec
    have hz := (fcmpLeaf_eq_zero_iff hf).mp heq0
    rw [← hdec, hz]
  · simp only [hf, Bool.false_eq_true, ↓reduceIte] at hdec
    by_cases hpi : (w == 0x7FF0000000000000#64) = true
    · have hw : w = 0x7FF0000000000000#64 := beq_iff_eq.mp hpi
      subst hw; exact absurd heq0 (by decide)
    · simp [hpi] at hdec

public theorem pool_valid_of_insert_post {P : UnifiedProb} {lam0 : RVec P.p}
    {mode : CardMode} {M len0 : Nat} {pool0 pool' : TopMPool P.p} {cand : TopMEntry P.p}
    (hv : UnifiedTopMPoolValid P lam0 mode M pool0) (hlen0 : pool0.len = len0)
    (hBox : P.BoxFeas cand.beta) (hCard : CardFeas mode cand.beta)
    (hObj : unifiedL0Obj P lam0 cand.beta ≤ cand.pHi)
    (hpost :
      (∀ a b : Nat, a ≤ b → b < len0 → pool0.pHi a ≤ pool0.pHi b) →
      (∀ a b : Nat, a < len0 → b < len0 → a ≠ b →
        ¬ suppEq (pool0.beta a) (pool0.beta b)) →
      pool' = pool0 ∨
      (∃ idx : Nat, idx < len0 ∧ suppEq cand.beta (pool0.beta idx) ∧
        cand.pHi ≤ pool0.pHi idx ∧ pool' = poolUpdateSameSupp pool0 idx cand) ∨
      ((∀ a : Nat, a < len0 → ¬ suppEq cand.beta (pool0.beta a)) ∧
        (len0 < M ∨ (len0 = M ∧ cand.pHi ≤ pool0.pHi (M - 1))) ∧
        pool' = poolInsertDistinct M pool0 cand)) :
    UnifiedTopMPoolValid P lam0 mode M pool' := by
  have hsort : ∀ a b : Nat, a ≤ b → b < len0 → pool0.pHi a ≤ pool0.pHi b :=
    fun a b hab hb => hv.2.2.2 a b hab (by omega)
  have hdist : ∀ a b : Nat, a < len0 → b < len0 → a ≠ b →
      ¬ suppEq (pool0.beta a) (pool0.beta b) :=
    fun a b ha hb hne => hv.2.2.1 a b (by omega) (by omega) hne
  rcases hpost hsort hdist with rfl | ⟨idx, hidx, hsame, _, rfl⟩ | ⟨hnd, _, rfl⟩
  · exact hv
  · exact unifiedL0_topm_valid_of_update_same_supp hv idx (by omega) cand hBox hCard hObj hsame
  · exact unifiedL0_topm_valid_of_insert_distinct hv cand hBox hCard hObj
      (fun a ha => hnd a (by omega))

public theorem pool_inv_of_insert_post {P : UnifiedProb} {lam0 : RVec P.p}
    {mode : CardMode} {M len0 : Nat} {pool0 pool' : TopMPool P.p} {cand : TopMEntry P.p}
    {tol : Rat} {stack : List (Fin P.p → NodeState)}
    (hMpos : 0 < M) (hinv : UnifiedL0TopMPoolInv P lam0 mode M pool0 tol stack)
    (hlen0 : pool0.len = len0)
    (hBox : P.BoxFeas cand.beta) (hCard : CardFeas mode cand.beta)
    (hObj : unifiedL0Obj P lam0 cand.beta ≤ cand.pHi)
    (hpost :
      (∀ a b : Nat, a ≤ b → b < len0 → pool0.pHi a ≤ pool0.pHi b) →
      (∀ a b : Nat, a < len0 → b < len0 → a ≠ b →
        ¬ suppEq (pool0.beta a) (pool0.beta b)) →
      pool' = pool0 ∨
      (∃ idx : Nat, idx < len0 ∧ suppEq cand.beta (pool0.beta idx) ∧
        cand.pHi ≤ pool0.pHi idx ∧ pool' = poolUpdateSameSupp pool0 idx cand) ∨
      ((∀ a : Nat, a < len0 → ¬ suppEq cand.beta (pool0.beta a)) ∧
        (len0 < M ∨ (len0 = M ∧ cand.pHi ≤ pool0.pHi (M - 1))) ∧
        pool' = poolInsertDistinct M pool0 cand)) :
    UnifiedL0TopMPoolInv P lam0 mode M pool' tol stack := by
  have hsort : ∀ a b : Nat, a ≤ b → b < len0 → pool0.pHi a ≤ pool0.pHi b :=
    fun a b hab hb => hinv.1.2.2.2 a b hab (by omega)
  have hdist : ∀ a b : Nat, a < len0 → b < len0 → a ≠ b →
      ¬ suppEq (pool0.beta a) (pool0.beta b) :=
    fun a b ha hb hne => hinv.1.2.2.1 a b (by omega) (by omega) hne
  rcases hpost hsort hdist with rfl | ⟨idx, hidx, hsame, hle, rfl⟩ | ⟨hnd, hfit, rfl⟩
  · exact hinv
  · exact unifiedL0_topm_update_same_supp hinv idx (by omega) cand hBox hCard hObj hsame hle
  · refine unifiedL0_topm_insert_distinct hinv cand hBox hCard hObj
      (fun a ha => hnd a (by omega)) ?_
    rcases hfit with hlt | ⟨hfull, hle⟩
    · exact Or.inl (by omega)
    · exact Or.inr ⟨by omega, hMpos, hle⟩

public theorem nodeUndecCount_zero_imp {p : Nat} {ν : Fin p → NodeState}
    (h : nodeUndecCount ν = 0) : ∀ j : Fin p, ν j ≠ .undec := by
  intro j hEq
  have hall := (finCount_eq_zero_iff (fun q : Fin p => ν q == .undec)).mp h j
  rw [hEq] at hall; cases hall

public theorem nodeUndecCount_collapseUndecTo0 {p : Nat} (ν : Fin p → NodeState) :
    nodeUndecCount (collapseUndecTo0 ν) = 0 := by
  rw [nodeUndecCount, finCount_eq_zero_iff]
  intro j; unfold collapseUndecTo0; cases ν j <;> rfl

public theorem nodeFixed1Count_collapseUndecTo0 {p : Nat} (ν : Fin p → NodeState) :
    nodeFixed1Count (collapseUndecTo0 ν) = nodeFixed1Count ν := by
  unfold nodeFixed1Count
  refine finCount_congr fun j => ?_
  unfold collapseUndecTo0; cases ν j <;> rfl

public theorem nodeUndecCount_collapseUndecTo1 {p : Nat} (ν : Fin p → NodeState) :
    nodeUndecCount (collapseUndecTo1 ν) = 0 := by
  rw [nodeUndecCount, finCount_eq_zero_iff]
  intro j; unfold collapseUndecTo1; cases ν j <;> rfl

public theorem nodeFixed1Count_collapseUndecTo1 {p : Nat} (ν : Fin p → NodeState) :
    nodeFixed1Count (collapseUndecTo1 ν) = nodeFixed1Count ν + nodeUndecCount ν := by
  unfold nodeFixed1Count nodeUndecCount
  rw [← finCount_add_disjoint (fun j => ν j == .fixed1) (fun j => ν j == .undec)
    (fun j h => by cases hq : ν j <;> simp [hq] at h ⊢)]
  refine finCount_congr fun j => ?_
  unfold collapseUndecTo1; cases ν j <;> rfl

public theorem list_set_getD_eq {α : Type} (l : List α) (d : α) (i k : Nat) (v : α)
    (hi : i < l.length) :
    (l.set i v).getD k d = if k = i then v else l.getD k d := by
  by_cases hk : k = i
  · subst hk
    simp only [↓reduceIte, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by simp; exact hi : k < (l.set k v).length),
      List.getElem_set_self, Option.getD_some]
  · simp only [hk, ↓reduceIte, List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hk)]

@[expose] public def CardDfsTail (lam0Ptr : BitVec 64) (ps : BwenProbStruct) (pb : ProbBufs)
    (lam0Ws : List (BitVec 64)) (st0 : BwenL0CardStateStruct)
    (pBetaWs thWs rWs w2nWs cjWs gWs : List (BitVec 64))
    (R : Mem 64 → Prop) : Mem 64 → Prop :=
  array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
  array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆ array64 ps.pRho pb.rhoWs ⋆
  (if ps.nGroups = 0#64 then emp
   else array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆
        array (t := i32) ps.pGroupKind pb.gKindWs ⋆
        array64 ps.pGroupW pb.gWws) ⋆
  array64 lam0Ptr lam0Ws ⋆
  array64 st0.pPoolBeta pBetaWs ⋆
  array64 st0.pThetaCand thWs ⋆
  array64 st0.pRCand rWs ⋆
  array64 st0.pWork2n w2nWs ⋆
  array64 st0.pCjBuf cjWs ⋆
  array64 st0.pGBuf gWs ⋆ R

@[expose] public def CardDfsExpMem (probPtr lam0Ptr stPtr : BitVec 64)
    (ps : BwenProbStruct) (pb : ProbBufs) (lam0Ws : List (BitVec 64))
    (st0 st : BwenL0CardStateStruct) (sb : L0CardBufs) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
      ps.pRho, ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆
    array64 stPtr [st.cert.D_lo, st.cert.P_hi, st.cert.gap_hi, st.cert.rad_hi,
      st.cert.tmp_lo, st.cert.tmp_hi, st.cert.certified, st.cert.screenedCount, st.cert.errCode,
      st0.pPoolPHi, st0.pPoolBeta, st0.pBetaCand, st0.pThetaCand, st0.pRCand, st0.pWork2n,
      st0.pCjBuf, st0.pGBuf, st0.pCurAssign, st0.pStackBuf, st0.cardK, st0.poolM,
      st.poolLen, st.minDLo, st.nodesExplored] ⋆
    array64 ps.pLo pb.loWs ⋆
    array64 ps.pHi pb.hiWs ⋆
    array64 st0.pPoolPHi sb.poolPHiWs ⋆
    array64 st0.pBetaCand sb.betaCandWs ⋆
    array (t := i8) st0.pCurAssign sb.curAssignBs ⋆
    array (t := i8) st0.pStackBuf sb.stackBs ⋆
    CardDfsTail lam0Ptr ps pb lam0Ws st0 sb.poolBetaWs sb.thetaCandWs sb.rCandWs sb.w2nWs
      sb.cjWs sb.gWs R

public theorem cardDfsFullMem_iff_expMem {probPtr lam0Ptr stPtr : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {lam0Ws : List (BitVec 64)}
    {st0 : BwenL0CardStateStruct} (st : BwenL0CardStateStruct) (hPt : L0CardPtEq st st0)
    (sb : L0CardBufs) {R : Mem 64 → Prop} (m0 : Mem 64) :
    (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆ L0CardStateMem stPtr st sb ⋆ R) m0 ↔
    CardDfsExpMem probPtr lam0Ptr stPtr ps pb lam0Ws st0 st sb R m0 := by
  unfold ProbMem BwenProbMem BwenProbStruct.toWords
    L0CardStateMem BwenL0CardStateMem BwenL0CardStateStruct.toWords BwenCertOutStruct.toWords
    CardDfsExpMem CardDfsTail
  simp only [List.cons_append, List.nil_append]
  rw [hPt.1, hPt.2.1, hPt.2.2.1, hPt.2.2.2.1, hPt.2.2.2.2.1, hPt.2.2.2.2.2.1,
    hPt.2.2.2.2.2.2.1, hPt.2.2.2.2.2.2.2.1, hPt.2.2.2.2.2.2.2.2.1, hPt.2.2.2.2.2.2.2.2.2.1,
    hPt.2.2.2.2.2.2.2.2.2.2.1, hPt.2.2.2.2.2.2.2.2.2.2.2]
  constructor <;> intro h <;> exact sep_cast h (by ac_rfl)

public theorem cardStateMem_split_cert (stPtr : BitVec 64) (st : BwenL0CardStateStruct) :
    BwenL0CardStateMem stPtr st =
      (BwenCertOutMem stPtr st.cert ⋆
        array64 (stPtr + 72#64)
          [st.pPoolPHi, st.pPoolBeta, st.pBetaCand, st.pThetaCand, st.pRCand, st.pWork2n,
           st.pCjBuf, st.pGBuf, st.pCurAssign, st.pStackBuf, st.cardK, st.poolM,
           st.poolLen, st.minDLo, st.nodesExplored]) := by
  unfold BwenL0CardStateMem BwenL0CardStateStruct.toWords BwenCertOutMem
  rw [array64_split_at stPtr _ 9 (by simp)]
  have h1 : (st.cert.toWords ++ [st.pPoolPHi, st.pPoolBeta, st.pBetaCand, st.pThetaCand,
      st.pRCand, st.pWork2n, st.pCjBuf, st.pGBuf, st.pCurAssign, st.pStackBuf, st.cardK,
      st.poolM, st.poolLen, st.minDLo, st.nodesExplored]).take 9 = st.cert.toWords := by
    rw [List.take_left' (by rfl)]
  have h2 : (st.cert.toWords ++ [st.pPoolPHi, st.pPoolBeta, st.pBetaCand, st.pThetaCand,
      st.pRCand, st.pWork2n, st.pCjBuf, st.pGBuf, st.pCurAssign, st.pStackBuf, st.cardK,
      st.poolM, st.poolLen, st.minDLo, st.nodesExplored]).drop 9 =
      [st.pPoolPHi, st.pPoolBeta, st.pBetaCand, st.pThetaCand, st.pRCand, st.pWork2n,
       st.pCjBuf, st.pGBuf, st.pCurAssign, st.pStackBuf, st.cardK, st.poolM,
       st.poolLen, st.minDLo, st.nodesExplored] := by
    rw [List.drop_left' (by rfl)]
  rw [h1, h2]

public theorem array_i8_split_at (a : BitVec 64) (xs : List (BitVec 8)) (k : Nat)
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

public theorem decodeStack_congr {p stride : Nat} (hp : p ≤ stride) {s1 s2 : List (BitVec 8)} :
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

public theorem decodeStack_root {p stride : Nat} (sbs : List (BitVec 8))
    (h0 : ∀ j : Fin p, sbs.getD j.val 0#8 = 0#8) :
    decodeStack p stride sbs 1 = [fun _ => .undec] := by
  unfold decodeStack decodeStackSlot
  congr 1; funext j; simp only [Nat.zero_mul, Nat.zero_add, h0 j]; rfl

public theorem array_i8_slot_split {base : BitVec 64} {sbs : List (BitVec 8)}
    {p stride sp : Nat} (hlen : sbs.length = (p + 2) * stride)
    (hsp : sp < p + 2) (hstr : stride = bwenAlign8 p) (hpMax : p ≤ l0CardMaxP)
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
    unfold l0CardMaxP at hpMax; unfold bwenAlign8 at hstr
    have hlt : sp * stride < 2 ^ 30 := by
      have : sp * stride ≤ 16386 * 16392 := Nat.mul_le_mul (by omega) (by omega)
      omega
    simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, hspBV, hstrBV]
  rw [array_i8_split_at base sbs (sp * stride) h1,
    array_i8_split_at (base + BitVec.ofNat 64 (sp * stride))
      (sbs.drop (sp * stride)) stride (by simp; omega), haddr]
  ac_rfl

public theorem array_i8_slot_rejoin {base : BitVec 64} {sbs c : List (BitVec 8)}
    {p stride sp : Nat} (hlen : sbs.length = (p + 2) * stride)
    (hc : c.length = stride) (hsp : sp < p + 2)
    (hstr : stride = bwenAlign8 p) (hpMax : p ≤ l0CardMaxP)
    {spBV strBV : BitVec 64} (hspBV : spBV.toNat = sp) (hstrBV : strBV.toNat = stride) :
    let sbs' := sbs.take (sp * stride) ++ c ++ (sbs.drop (sp * stride)).drop stride
    sbs'.length = (p + 2) * stride ∧
    (∀ idx < sp * stride, sbs'.getD idx 0#8 = sbs.getD idx 0#8) ∧
    (∀ j : Fin p, sbs'.getD (sp * stride + j.val) 0#8 = c.getD j.val 0#8) ∧
    array (t := i8) base sbs' =
      (array (t := i8) (base + spBV * strBV) c ⋆
        (array (t := i8) base (sbs.take (sp * stride)) ⋆
          array (t := i8) (base + spBV * strBV + BitVec.ofNat 64 stride)
            ((sbs.drop (sp * stride)).drop stride))) := by
  intro sbs'
  have hpLeStr : p ≤ stride := by rw [hstr]; unfold bwenAlign8; omega
  have h1 : sp * stride ≤ sbs.length := by
    rw [hlen]; exact Nat.mul_le_mul_right stride (Nat.le_of_lt hsp)
  have h2 : sp * stride + stride ≤ sbs.length := by
    rw [hlen, ← Nat.succ_mul]; exact Nat.mul_le_mul_right stride hsp
  have htakeL : (sbs.take (sp * stride)).length = sp * stride := List.length_take_of_le h1
  have hlen' : sbs'.length = (p + 2) * stride := by
    dsimp only [sbs']
    simp only [List.length_append, htakeL, hc, List.length_drop, hlen]; omega
  refine ⟨hlen', ?_, ?_, ?_⟩
  · intro idx hlt; dsimp only [sbs']
    simp only [List.getD_eq_getElem?_getD, List.append_assoc]
    rw [List.getElem?_append_left (by omega), List.getElem?_take_of_lt hlt]
  · intro j; dsimp only [sbs']
    simp only [List.getD_eq_getElem?_getD, List.append_assoc]
    rw [List.getElem?_append_right (by omega), htakeL, Nat.add_sub_cancel_left,
      List.getElem?_append_left (by omega)]
  · have hlt : (sp + 1) * stride < 2 ^ 30 := by
      unfold l0CardMaxP at hpMax; unfold bwenAlign8 at hstr
      have : (sp + 1) * stride ≤ 16386 * 16392 := Nat.mul_le_mul (by omega) (by omega)
      omega
    have hsucc : sp * stride + stride = (sp + 1) * stride := (Nat.succ_mul sp stride).symm
    have haddr0 : base + BitVec.ofNat 64 (sp * stride) = base + spBV * strBV := by
      congr 1; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, hspBV, hstrBV]
    have haddr1 : base + BitVec.ofNat 64 (sp * stride + stride) =
        base + spBV * strBV + BitVec.ofNat 64 stride := by
      rw [← haddr0, BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    dsimp only [sbs']
    rw [array_append, array_append]
    have hs0 : i8.bytes = 1 := rfl
    simp only [htakeL, hc, List.length_append, hs0, Nat.one_mul]
    rw [haddr0, haddr1]; ac_rfl

public theorem array_i8_two_slots_split {base : BitVec 64} {sbs : List (BitVec 8)}
    {p stride sp : Nat} (hlen : sbs.length = (p + 2) * stride)
    (hsp2 : sp + 2 ≤ p + 2) (hstr : stride = bwenAlign8 p) (hpMax : p ≤ l0CardMaxP)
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
    unfold l0CardMaxP at hpMax; unfold bwenAlign8 at hstr
    have : (sp + 2) * stride ≤ 16386 * 16392 := Nat.mul_le_mul (by omega) (by omega)
    omega
  have haddr0 : base + BitVec.ofNat 64 (sp * stride) = base + spBV * strBV := by
    congr 1; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, hspBV, hstrBV]
  have haddr1 : base + BitVec.ofNat 64 (sp * stride) + BitVec.ofNat 64 stride =
      base + (spBV + 1#64) * strBV := by
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
    have hsp1 : (spBV + 1#64).toNat = sp + 1 := by
      unfold l0CardMaxP at hpMax; bv_omega
    simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, hsp1, hstrBV]
    omega
  rw [array_i8_split_at base sbs (sp * stride) h1,
    array_i8_split_at (base + BitVec.ofNat 64 (sp * stride))
      (sbs.drop (sp * stride)) stride (by simp; omega),
    array_i8_split_at (base + BitVec.ofNat 64 (sp * stride) + BitVec.ofNat 64 stride)
      ((sbs.drop (sp * stride)).drop stride) stride (by simp [List.drop_drop]; omega)]
  simp only [List.drop_drop, hsucc1, hsucc2]
  rw [haddr1, haddr0]; ac_rfl

public theorem array_i8_two_slots_rejoin {base : BitVec 64} {sbs ca cb : List (BitVec 8)}
    {p stride sp : Nat} (hlen : sbs.length = (p + 2) * stride)
    (hca : ca.length = stride) (hcb : cb.length = stride)
    (hsp2 : sp + 2 ≤ p + 2) (hstr : stride = bwenAlign8 p) (hpMax : p ≤ l0CardMaxP)
    {spBV strBV : BitVec 64} (hspBV : spBV.toNat = sp) (hstrBV : strBV.toNat = stride) :
    let sbs' := sbs.take (sp * stride) ++ ca ++ cb ++ sbs.drop ((sp + 2) * stride)
    sbs'.length = (p + 2) * stride ∧
    (∀ idx < sp * stride, sbs'.getD idx 0#8 = sbs.getD idx 0#8) ∧
    (∀ j : Fin p, sbs'.getD (sp * stride + j.val) 0#8 = ca.getD j.val 0#8) ∧
    (∀ j : Fin p, sbs'.getD ((sp + 1) * stride + j.val) 0#8 = cb.getD j.val 0#8) ∧
    array (t := i8) base sbs' =
      (array (t := i8) (base + spBV * strBV) ca ⋆
        array (t := i8) (base + (spBV + 1#64) * strBV) cb ⋆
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
    simp only [List.length_append, htakeL, hca, hcb, List.length_drop, hlen]; omega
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
      List.getElem?_append_right (by omega), hca, Nat.add_sub_cancel_left,
      List.getElem?_append_left (by omega)]
  · have hsp1 : (spBV + 1#64).toNat = sp + 1 := by
      unfold l0CardMaxP at hpMax; bv_omega
    have hlt1 : (sp + 2) * stride < 2 ^ 30 := by
      unfold l0CardMaxP at hpMax; unfold bwenAlign8 at hstr
      have : (sp + 2) * stride ≤ 16386 * 16392 := Nat.mul_le_mul (by omega) (by omega)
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
    simp only [htakeL, hca, hcb, List.length_append, hs0, Nat.one_mul]
    have h1a : base + BitVec.ofNat 64 (sp * stride + stride) =
        base + (spBV + 1#64) * strBV := by
      rw [← haddr1, BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have h2a : base + BitVec.ofNat 64 (sp * stride + stride + stride) =
        base + (spBV + 1#64) * strBV + BitVec.ofNat 64 stride := by
      rw [← h1a, BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    rw [haddr0, h1a, h2a]; ac_rfl

public theorem decodeStack_push1 {p stride sp : Nat} (hp : p ≤ stride)
    {sbs sbs' c : List (BitVec 8)} {a : Fin p → NodeState}
    (hpre : ∀ idx < sp * stride, sbs'.getD idx 0#8 = sbs.getD idx 0#8)
    (hcs : ∀ k : Fin p, sbs'.getD (sp * stride + k.val) 0#8 = c.getD k.val 0#8)
    (hc : ∀ k : Fin p, decodeNodeState (c.getD k.val 0#8) = a k) :
    decodeStack p stride sbs' (sp + 1) = a :: decodeStack p stride sbs sp := by
  change decodeStackSlot p stride sbs' sp :: decodeStack p stride sbs' sp = _
  rw [decodeStack_congr hp sp hpre]
  congr 1; funext k; unfold decodeStackSlot; rw [hcs k, hc k]

public theorem decodeStack_push2 {p stride sp : Nat} (hp : p ≤ stride)
    {sbs sbs' ca cb : List (BitVec 8)} {a : Fin p → NodeState} {jB : Fin p}
    {sa sb : NodeState}
    (hpre : ∀ idx < sp * stride, sbs'.getD idx 0#8 = sbs.getD idx 0#8)
    (hcas : ∀ k : Fin p, sbs'.getD (sp * stride + k.val) 0#8 = ca.getD k.val 0#8)
    (hcbs : ∀ k : Fin p, sbs'.getD ((sp + 1) * stride + k.val) 0#8 = cb.getD k.val 0#8)
    (hca : ∀ k : Fin p, decodeNodeState (ca.getD k.val 0#8) = setAssign a jB sa k)
    (hcb : ∀ k : Fin p, decodeNodeState (cb.getD k.val 0#8) = setAssign a jB sb k) :
    decodeStack p stride sbs' (sp + 2) =
      setAssign a jB sb :: setAssign a jB sa :: decodeStack p stride sbs sp := by
  change decodeStackSlot p stride sbs' (sp + 1) ::
    decodeStackSlot p stride sbs' sp :: decodeStack p stride sbs' sp = _
  rw [decodeStack_congr hp sp hpre]
  congr 1
  · funext k; unfold decodeStackSlot; rw [hcbs k, hcb k]
  · congr 1; funext k; unfold decodeStackSlot; rw [hcas k, hca k]

/-! ## 2. Structural Sub-ASTs (`c0_subexpr!`) for the DFS Phases -/

c0_subexpr! dfsRootSub from bwen_l0_card_dfs_core_body at
  [to_group 1, body 0, to_group 1, body 0, to_group 1, body 0, to_group 1, body 0]

c0_subexpr! dfsLoopSub from dfsRootSub at
  [to_group 1, body 0, to_jnz 1, jnzF, to_group 1]

c0_subexpr! dfsPopAndASub from dfsLoopSub at
  [body 0, to_group 1, entry, to_jnz 1, jnzT, to_jnz 1, jnzT, to_group 1]

c0_subexpr! dfsStepASub from dfsPopAndASub at
  [body 0, to_jnz 1, jnzF, to_group 1]

c0_subexpr! dfsStepBSub from dfsStepASub at
  [to_group 1, body 0]

c0_subexpr! dfsStepB2Sub from dfsStepBSub at
  [to_group 1, entry, to_jnz 1, jnzF, to_jnz 1, jnzT, to_group 1, entry,
   to_jnz 1, jnzF, to_group 1, entry, to_jnz 1, jnzT, to_jnz 1, jnzT, to_group 1]

c0_subexpr! dfsStepCDSub from dfsStepBSub at
  [to_group 1, body 0]

c0_subexpr! dfsStepCSub from dfsStepCDSub at
  [to_group 1, entry, to_jnz 1, jnzF, to_call "bwen_l0_card_node_propose", callSkip 1]

c0_subexpr! dfsPoolInsSub from dfsStepCSub at
  [to_group 1, entry, to_call "bwen_l0_card_primal_upper", callSkip 1,
   to_jnz 1, jnzT, to_group 1, body 0, to_jnz 1, jnzF, to_group 1]

c0_subexpr! dfsStepDSub from dfsStepCSub at
  [to_group 1, body 0]

c0_subexpr! dfsDualLowerSub from dfsStepDSub at
  [to_call "bwen_l0_card_compute_conj", callSkip 1, to_group 1, entry, to_jnz 1, jnzT,
   to_group 1, body 0]

c0_subexpr! dfsTryCloseSub from dfsDualLowerSub at
  [to_group 1, entry, to_call "bwen_l0_card_node_dual_lower", callSkip 1,
   to_jnz 1, jnzT, to_group 1, body 0]

c0_subexpr! dfsPruneScreenSub from dfsDualLowerSub at
  [to_group 1, entry, to_call "bwen_l0_card_node_dual_lower", callSkip 1,
   to_jnz 1, jnzT, to_group 1, entry, to_jnz 1, jnzT, to_call "f64_sub_hi", callSkip 1]

c0_subexpr! dfsStepESub from dfsStepCDSub at
  [to_group 1, body 0]

c0_subexpr! dfsStepELeafSub from dfsStepESub at
  [to_group 1, entry, to_jnz 1, jnzF, to_jnz 1, jnzF,
   to_group 1, body 0, to_jnz 1, jnzF, to_group 1, entry,
   to_jnz 1, jnzF, to_jnz 1, jnzF, to_group 1, body 0]

c0_subexpr! dfsPushSub from dfsStepESub at
  [to_group 1, entry, to_jnz 1, jnzF, to_jnz 1, jnzF,
   to_group 1, body 0, to_jnz 1, jnzF, to_group 1, body 0]

end LeanQbe.T.Examples.NumOpt.Proofs.L0Card.DfsTopMHelpers
