/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.DepthPsdSpecs
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.FrameHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.ReplayHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.MathHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.StepHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.CheckerHelpers
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalcExt.SubExpr
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.L0CardChecker.DepthPsdReplay`: Replay Dispatch & Scope Pop for DepthPSD (`<= std3`)

Modular WP helper lemmas for `l0c1_replay_stream` covering Upgrade 1B (`bwen_l0_card_depth_psd.h`):
1. `replay_get_psd_wp`: steps `BwenL0C1PsdState *psd = l0c1_get_psd(prob, st)` to
   `l0c1PsdPtr P.p st0.flags st0.pTmpBeta`.
2. `replay_pop_scope_wp`: steps the post-event `l0c1_psd_pop_scope(st, psd); ev = ev + 1ULL;`
   join block, preserving `PsdActiveInv` across every DFS stack pop (`tags 1..16` and `18..21`).
3. `replay_tags18to21_wp`: dispatches `OP_NODE_PSD` (`18`), `OP_PSD_PRUNE` (`19`),
   `OP_PSD_MC_PRUNE` (`20`), `OP_PSD_SCREEN` (`21`), and rejects unknown tags with `ERR_BAD_CERT`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true
set_option framecalc.normIdx true

namespace LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.DepthPsdReplay

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext FC.Head LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Src.L0CardChecker
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.Specs
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.DepthPsdSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.FrameHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.ReplayHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.MathHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.StepHelpers
open LeanQbe.T.Examples.GrindCheckers.Common
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind

/-! ## 1. Pure Pointer & Cell-Split Helpers -/

private theorem d_true {p : Prop} [Decidable p] (h : decide p = true) : p := of_decide_eq_true h

private theorem pt_pTmpBeta {a b : BwenL0C1StateStruct} (h : L0C1PtEq a b) :
    a.pTmpBeta = b.pTmpBeta := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem pt_flags {a b : BwenL0C1StateStruct} (h : L0C1PtEq a b) :
    a.flags = b.flags := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem pt_cardK {a b : BwenL0C1StateStruct} (h : L0C1PtEq a b) :
    a.cardK = b.cardK := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem pt_poolM {a b : BwenL0C1StateStruct} (h : L0C1PtEq a b) :
    a.poolM = b.poolM := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem pt_maxDepth {a b : BwenL0C1StateStruct} (h : L0C1PtEq a b) :
    a.maxDepth = b.maxDepth := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem pt_nComps {a b : BwenL0C1StateStruct} (h : L0C1PtEq a b) :
    a.nComps = b.nComps := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem pt_stride {a b : BwenL0C1StateStruct} (h : L0C1PtEq a b) :
    a.stride = b.stride := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem pt_deltaMin {a b : BwenL0C1StateStruct} (h : L0C1PtEq a b) :
    a.deltaMin = b.deltaMin := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem pt_nCoeffHi {a b : BwenL0C1StateStruct} (h : L0C1PtEq a b) :
    a.nCoeffHi = b.nCoeffHi := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem pt_etaN {a b : BwenL0C1StateStruct} (h : L0C1PtEq a b) :
    a.etaN = b.etaN := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

private theorem n_le_lt58_add1_lt60 {a b c d : Nat} (h1 : a ≤ b) (h2 : b ≤ c)
    (h3 : c < d) (h4 : d < 2 ^ 58) : a + 1 < 2 ^ 60 :=
  Nat.lt_trans (Nat.succ_lt_succ (Nat.lt_of_le_of_lt (Nat.le_trans h1 h2) (Nat.lt_trans h3 h4)))
    (d_true rfl : 2 ^ 58 + 1 < 2 ^ 60)

private theorem n_le_lt58_lt60 {a b c d : Nat} (h1 : a ≤ b) (h2 : b ≤ c)
    (h3 : c < d) (h4 : d < 2 ^ 58) : a < 2 ^ 60 :=
  Nat.lt_of_le_of_lt (Nat.le_succ _) (n_le_lt58_add1_lt60 h1 h2 h3 h4)

private theorem bv_pos_of_ne0 {x : BitVec 64} (h : x ≠ 0#64) : 0 < x.toNat :=
  Nat.pos_of_ne_zero fun hz => h (BitVec.eq_of_toNat_eq hz)

private theorem ptr_off8_eq {base offBV : BitVec 64} (h58 : offBV.toNat < 2 ^ 58) :
    base + offBV * 8#64 = base + BitVec.ofNat 64 (8 * offBV.toNat) := by
  congr 1; apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]
  have h8 : 8 % 2 ^ 64 = 8 := rfl
  have hlt : 8 * offBV.toNat < 2 ^ 64 := by omega
  rw [h8, Nat.mul_comm offBV.toNat 8, Nat.mod_eq_of_lt hlt]

private theorem array64_slice_ro {base : BitVec 64} {ws : List (BitVec 64)}
    {off len : Nat} {m : Mem 64} {Rw : Mem 64 → Prop}
    (hm : (array64 base ws ⋆ Rw) m) (hfit : off + len ≤ ws.length) :
    ∃ R', (array64 (base + BitVec.ofNat 64 (8 * off)) ((ws.drop off).take len) ⋆ R') m := by
  rw [array64_split_at base ws off (Nat.le_trans (Nat.le_add_right off len) hfit),
    array64_split_at (base + BitVec.ofNat 64 (8 * off)) (ws.drop off) len
      (by rw [List.length_drop]; exact Nat.le_sub_of_add_le' hfit)] at hm
  exact ⟨array64 base (ws.take off) ⋆
    array64 (base + BitVec.ofNat 64 (8 * off) + BitVec.ofNat 64 (8 * len))
      ((ws.drop off).drop len) ⋆ Rw, by fperm hm⟩

private theorem psd_stack_cons {p stride sp : Nat} {sa : List (BitVec 8)}
    {sm : List (BitVec 64)} (hsp : 1 ≤ sp) :
    decodeL0C1Stack p stride sa sm sp =
      decodeL0C1Node p stride sa sm (sp - 1) :: decodeL0C1Stack p stride sa sm (sp - 1) := by
  cases sp with
  | zero => omega
  | succ k => rfl

private theorem array64_cons_off (base o1 o2 x : BitVec 64) (xs : List (BitVec 64))
    (h : o1 + 8#64 = o2) :
    array64 (base + o1) (x :: xs) = (cell64 (base + o1) x ⋆ array64 (base + o2) xs) := by
  change (cell64 (base + o1) x ⋆ array64 ((base + o1) + 8#64) xs) = _
  rw [BitVec.add_assoc, h]

fc_unfold repStCells

private def popPsdShield (psdPtr : BitVec 64) (psd : BwenL0C1PsdStateStruct) : Mem 64 → Prop :=
  Shield (array64 psdPtr [psd.pCols, psd.pL, psd.pLNormHi, psd.pRhoEff, psd.pRowErr,
      psd.pXtyLo, psd.pXtyHi, psd.pEtaBuf, psd.mCap] ⋆
    array64 (psdPtr + 88#64) [psd.m, psd.y2Ok, psd.y2Lo])

private abbrev popPsdCells (psdPtr : BitVec 64) (psd : BwenL0C1PsdStateStruct)
    (act' : BitVec 64) : Mem 64 → Prop :=
  cell64 (psdPtr + 72#64) act' ⋆ cell64 (psdPtr + 80#64) psd.ownerSp ⋆
  cell64 (psdPtr + 112#64) psd.fixOff ⋆ cell64 (psdPtr + 120#64) psd.nFix ⋆
  cell64 (psdPtr + 128#64) psd.nextPos ⋆ cell64 (psdPtr + 136#64) psd.pad0 ⋆
  popPsdShield psdPtr psd

fc_unfold popPsdCells

private theorem psdMem_split_pop (psdPtr : BitVec 64) (psd : BwenL0C1PsdStateStruct) :
    BwenL0C1PsdStateMem psdPtr psd = popPsdCells psdPtr psd psd.active := by
  unfold BwenL0C1PsdStateMem BwenL0C1PsdStateStruct.toWords popPsdCells popPsdShield Shield
  let a0 := [psd.pCols, psd.pL, psd.pLNormHi, psd.pRhoEff, psd.pRowErr,
    psd.pXtyLo, psd.pXtyHi, psd.pEtaBuf, psd.mCap]
  let a1 := [psd.m, psd.y2Ok, psd.y2Lo]
  change array64 psdPtr (a0 ++ psd.active :: psd.ownerSp ::
    (a1 ++ psd.fixOff :: psd.nFix :: psd.nextPos :: [psd.pad0])) = _
  rw [array64_append, show BitVec.ofNat 64 (8 * a0.length) = 72#64 from rfl,
    array64_cons_off psdPtr 72#64 80#64 _ _ rfl,
    array64_cons_off psdPtr 80#64 88#64 _ _ rfl,
    array64_append,
    show (psdPtr + 88#64) + BitVec.ofNat 64 (8 * a1.length) = psdPtr + 112#64 by
      rw [BitVec.add_assoc]; rfl,
    array64_cons_off psdPtr 112#64 120#64 _ _ rfl,
    array64_cons_off psdPtr 120#64 128#64 _ _ rfl,
    array64_cons_off psdPtr 128#64 136#64 _ _ rfl,
    show array64 (psdPtr + 136#64) [psd.pad0] = cell64 (psdPtr + 136#64) psd.pad0 by
      change (cell64 (psdPtr + 136#64) psd.pad0 ⋆ emp) = _; rw [sep_emp]]
  sep_perm!

private theorem psdMem_join_pop (psdPtr : BitVec 64) (psd : BwenL0C1PsdStateStruct)
    (act' : BitVec 64) :
    popPsdCells psdPtr psd act' = BwenL0C1PsdStateMem psdPtr { psd with active := act' } :=
  (psdMem_split_pop psdPtr { psd with active := act' }).symm

private def evalStShield (stPtr : BitVec 64) (st : BwenL0C1StateStruct) : Mem 64 → Prop :=
  Shield (array64 stPtr [st.cert.certified, st.cert.D_lo, st.cert.P_hi, st.cert.gap_hi] ⋆
    array64 (stPtr + 40#64) [st.cert.tmp_lo, st.cert.tmp_hi, st.pPoolPHi, st.pPoolBeta,
      st.pWork2n, st.pColNormHi, st.pColNormOk, st.pStackAssign, st.pStackMm, st.pTileAssign,
      st.pTileTheta] ⋆
    array64 (stPtr + 136#64) [st.pTileU64, st.pTileClG, st.pTileMpMax, st.pTileMpCnt,
      st.pCjBuf, st.pTmpBeta, st.flags, st.cardK, st.poolM, st.maxDepth, st.nComps, st.nEvents,
      st.stride, st.poolLen, st.sp, st.tileCnt] ⋆
    array64 (stPtr + 272#64) [st.leavesChecked, st.deltaMin, st.nCoeffHi, st.etaN, st.minDLo])

private abbrev evalStCells (stPtr : BitVec 64) (st : BwenL0C1StateStruct)
    (errC curP' : BitVec 64) : Mem 64 → Prop :=
  cell64 (stPtr + 32#64) errC ⋆ cell64 (stPtr + 128#64) st.pTileF64 ⋆
  cell64 (stPtr + 264#64) curP' ⋆ evalStShield stPtr st

fc_unfold evalStCells

private theorem stMem_split_eval (stPtr : BitVec 64) (st : BwenL0C1StateStruct) :
    BwenL0C1StateMem stPtr st = evalStCells stPtr st st.cert.err_code st.curPos := by
  unfold BwenL0C1StateMem evalStCells evalStShield Shield
  rw [l0c1StList_eq]; unfold l0c1StList
  let a0 := [st.cert.certified, st.cert.D_lo, st.cert.P_hi, st.cert.gap_hi]
  let a1 := [st.cert.tmp_lo, st.cert.tmp_hi, st.pPoolPHi, st.pPoolBeta, st.pWork2n,
    st.pColNormHi, st.pColNormOk, st.pStackAssign, st.pStackMm, st.pTileAssign, st.pTileTheta]
  let a2 := [st.pTileU64, st.pTileClG, st.pTileMpMax, st.pTileMpCnt, st.pCjBuf, st.pTmpBeta,
    st.flags, st.cardK, st.poolM, st.maxDepth, st.nComps, st.nEvents, st.stride, st.poolLen,
    st.sp, st.tileCnt]
  let a3 := [st.leavesChecked, st.deltaMin, st.nCoeffHi, st.etaN, st.minDLo]
  change array64 stPtr (a0 ++ st.cert.err_code :: (a1 ++ st.pTileF64 :: (a2 ++ st.curPos :: a3)))
    = _
  rw [array64_append, show BitVec.ofNat 64 (8 * a0.length) = 32#64 from rfl,
    array64_cons_off stPtr 32#64 40#64 _ _ rfl,
    array64_append,
    show (stPtr + 40#64) + BitVec.ofNat 64 (8 * a1.length) = stPtr + 128#64 by
      rw [BitVec.add_assoc]; rfl,
    array64_cons_off stPtr 128#64 136#64 _ _ rfl,
    array64_append,
    show (stPtr + 136#64) + BitVec.ofNat 64 (8 * a2.length) = stPtr + 264#64 by
      rw [BitVec.add_assoc]; rfl,
    array64_cons_off stPtr 264#64 272#64 _ _ rfl]
  sep_perm!

private theorem stMem_join_eval (stPtr : BitVec 64) (st : BwenL0C1StateStruct)
    (errC curP' : BitVec 64) :
    evalStCells stPtr st errC curP' =
      BwenL0C1StateMem stPtr
        { st with cert := { st.cert with err_code := errC }, curPos := curP' } :=
  (stMem_split_eval stPtr
    { st with cert := { st.cert with err_code := errC }, curPos := curP' }).symm

/-! ## 2. Subexpression Anchors into `l0c1_replay_stream_body` -/

public section

c0_subexpr! replayPopScopeSub from l0c1_replay_stream_body at
  [to_loop 1, body 0, to_jnz 1, jnzT, to_jnz 1, jnzF, to_group 1, body 0]

c0_subexpr! replayTags18to21Sub from l0c1_replay_stream_body at
  [to_loop 1, body 0, to_jnz 1, jnzT, to_jnz 1, jnzF, to_group 1, entry, to_jnz 1, jnzF,
   entry, to_jnz 1, jnzF,
   entry, entry, to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF,
   entry, entry, to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF,
   entry, entry, to_jnz 1, jnzF, to_jnz 1, jnzF,
   entry, entry, to_jnz 1, jnzF, to_jnz 1, jnzF,
   entry, entry, to_jnz 1, jnzF, to_jnz 1, jnzF,
   entry, to_jnz 1, jnzF, entry, to_jnz 1, jnzF]

private c0_subexpr! replayPsdEvalTailSub from replayTags18to21Sub at
  [entry, to_jnz 1, jnzF, body 0, body 0, after_call "l0c1_psd_fill_cj", to_jnz 1, jnzT]

/-! ## 3. Pure `l0c1PsdPtr` Evaluation Lemmas -/

theorem l0c1PsdPtr_no_psd {p : Nat} {flags pTmpBeta : BitVec 64}
    (h : (flags &&& 64#64) = 0#64) :
    l0c1PsdPtr p flags pTmpBeta = 0#64 := by
  unfold l0c1PsdPtr l0c1HasNodePsd l0c1FlagNodePsd; simp [h]

theorem l0c1PsdPtr_yes_obbt {p : Nat} {pBV flags pTmpBeta : BitVec 64}
    (hPp : pBV.toNat = p) (hpM : p ≤ l0c1MaxP)
    (hPsd : (flags &&& 64#64) ≠ 0#64) (hOb : (flags &&& 8#64) ≠ 0#64) :
    l0c1PsdPtr p flags pTmpBeta = pTmpBeta + (pBV + pBV) * 8#64 := by
  have hp16k : p ≤ 16384 := hpM
  have h1 : l0c1HasNodePsd flags = true := by
    unfold l0c1HasNodePsd l0c1FlagNodePsd; exact bne_iff_ne.mpr hPsd
  have h2 : l0c1HasObbt flags = true := by
    unfold l0c1HasObbt l0c1FlagObbt; exact bne_iff_ne.mpr hOb
  have hmul : (pBV + pBV) * 8#64 = BitVec.ofNat 64 (8 * (p + p)) := by
    apply BitVec.eq_of_toNat_eq
    have h8 : 8 % 2 ^ 64 = 8 := rfl
    rw [BitVec.toNat_mul, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, hPp, h8,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega), Nat.mul_comm]
  unfold l0c1PsdPtr; simp [h1, h2, hmul]

theorem l0c1PsdPtr_no_obbt {p : Nat} {pBV flags pTmpBeta : BitVec 64}
    (hPp : pBV.toNat = p) (hpM : p ≤ l0c1MaxP)
    (hPsd : (flags &&& 64#64) ≠ 0#64) (hOb : (flags &&& 8#64) = 0#64) :
    l0c1PsdPtr p flags pTmpBeta = pTmpBeta + pBV * 8#64 := by
  have hp16k : p ≤ 16384 := hpM
  have h1 : l0c1HasNodePsd flags = true := by
    unfold l0c1HasNodePsd l0c1FlagNodePsd; exact bne_iff_ne.mpr hPsd
  have h2 : l0c1HasObbt flags = false := by
    unfold l0c1HasObbt l0c1FlagObbt; simp [hOb]
  have hmul : pBV * 8#64 = BitVec.ofNat 64 (8 * p) := by
    apply BitVec.eq_of_toNat_eq
    have h8 : 8 % 2 ^ 64 = 8 := rfl
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat, hPp, h8,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mul_comm]
  unfold l0c1PsdPtr; simp [h1, h2, hmul]

/-! ## 4. `replay_pop_scope_wp` (`l0c1_psd_pop_scope(st, psd); ev = ev + 1ULL;`) -/

theorem replay_pop_scope_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {probPtr stPtr psdPtr evBV : BitVec 64} {b : Bool} {oldSp : Nat}
    {ps : BwenL0C1ProbStruct} {pb' : L0C1ProbBufs} {P0 : UnifiedProb}
    {st0 st' : BwenL0C1StateStruct} {sb' : L0C1Bufs}
    {psd0 psd' : BwenL0C1PsdStateStruct} {psdb' : L0C1PsdBufs}
    {R : Mem 64 → Prop} {m' : Mem 64}
    {Jev : Cont [.bool, i64]}
    (hevLt : evBV.toNat < st0.nEvents.toNat)
    (hev1 : (evBV + 1#64).toNat = evBV.toNat + 1)
    (hPsdPt : L0C1PsdPtEq psd' psd0)
    (hPsdInv : psdPtr ≠ 0#64 →
      L0C1PsdBufsWf psd0.mCap.toNat psdb' ∧ PsdActiveInv P0 psd' psdb' oldSp)
    (hm' : (L0C1ProbMem probPtr ps pb' ⋆ L0C1StateMem stPtr st' sb' ⋆
      L0C1PsdOptMem psdPtr psd' psdb' ⋆ R) m')
    (hNext : ∀ (psd'' : BwenL0C1PsdStateStruct) (m'' : Mem 64),
      st0.nEvents.toNat - (evBV + 1#64).toNat < st0.nEvents.toNat - evBV.toNat →
      L0C1PsdPtEq psd'' psd0 →
      (psdPtr ≠ 0#64 →
        L0C1PsdBufsWf psd0.mCap.toNat psdb' ∧ PsdActiveInv P0 psd'' psdb' st'.sp.toNat) →
      (L0C1ProbMem probPtr ps pb' ⋆ L0C1StateMem stPtr st' sb' ⋆
        L0C1PsdOptMem psdPtr psd'' psdb' ⋆ R) m'' →
      Jev (b, evBV + 1#64, ()) m'') :
    wp Γ Q X (replayPopScopeSub stPtr psdPtr (Jev, ()) evBV b) m' := by
  unfold replayPopScopeSub
  have hDec : st0.nEvents.toNat - (evBV + 1#64).toNat < st0.nEvents.toNat - evBV.toNat := by
    rw [hev1]; exact Nat.sub_lt_sub_left hevLt (Nat.lt_succ_self _)
  by_cases hPsd0 : psdPtr = 0#64
  · subst hPsd0
    unfold L0C1PsdOptMem at hm'
    simp only [ne_eq, not_true_eq_false, ↓reduceIte, sep_emp] at hm'
    have hmU := replay_unpSt st' sb' m' hm'
    sym =>
      fsteps
      tactic =>
        refine hNext psd' _ hDec hPsdPt (fun h => absurd rfl h) ?_
        unfold L0C1PsdOptMem; simp only [ne_eq, not_true_eq_false, ↓reduceIte, sep_emp]
        exact hm'
  · obtain ⟨hBufWf', hInv'⟩ := hPsdInv hPsd0
    let RpsdArr : Mem 64 → Prop :=
      Shield (if 2 ≤ psd'.mCap.toNat then
        array (t := i32) psd'.pCols psdb'.colsUs ⋆
        array (t := i8) (psd'.pCols + BitVec.ofNat 64 (4 * psd'.mCap.toNat)) psdb'.colsPadBs ⋆
        array64 psd'.pL psdb'.lWs ⋆ array64 psd'.pLNormHi psdb'.lNormHiWs ⋆
        array64 psd'.pRhoEff psdb'.rhoEffWs ⋆ array64 psd'.pRowErr psdb'.rowErrWs ⋆
        array64 psd'.pXtyLo psdb'.xtyLoWs ⋆ array64 psd'.pXtyHi psdb'.xtyHiWs ⋆
        array64 psd'.pEtaBuf psdb'.etaBufWs
       else emp)
    have hmU0 : (L0C1ProbMem probPtr ps pb' ⋆ L0C1StateMem stPtr st' sb' ⋆
        (popPsdCells psdPtr psd' psd'.active ⋆ RpsdArr ⋆ R)) m' := by
      unfold L0C1PsdOptMem at hm'; rw [ite_eq_left hPsd0] at hm'
      unfold L0C1PsdMem at hm'; rw [psdMem_split_pop] at hm'
      dsimp only [RpsdArr]; unfold Shield; fperm hm'
    have hmU := replay_unpSt st' sb' m' hmU0
    have hPackPop : ∀ (act' : BitVec 64) (mP : Mem 64),
        (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
            ps.pRho, ps.pLo, ps.pHi] ⋆
          repStCells stPtr st' st'.cert.err_code st'.sp st'.tileCnt st'.curPos ⋆
          array (t := i8) st'.pStackAssign sb'.stackAssignBs ⋆
          array64 st'.pStackMm sb'.stackMmWs ⋆
          repBufShield ps pb' st' sb' ⋆
          (popPsdCells psdPtr psd' act' ⋆ RpsdArr ⋆ R)) mP →
        (L0C1ProbMem probPtr ps pb' ⋆ L0C1StateMem stPtr st' sb' ⋆
          L0C1PsdOptMem psdPtr { psd' with active := act' } psdb' ⋆ R) mP := by
      intro act' mP hmP
      have h1 := replay_packSt st' sb' st'.cert.err_code st'.sp st'.tileCnt st'.curPos
        sb'.stackAssignBs sb'.stackMmWs mP hmP
      unfold L0C1PsdOptMem; rw [ite_eq_left hPsd0]
      unfold L0C1PsdMem; dsimp only; rw [← psdMem_join_pop]
      dsimp only [RpsdArr] at h1; unfold Shield at h1; fperm h1
    clear hm' hmU0
    sym =>
      fsteps_nogrp
      fstep
      ftactic =>
        have hJpop : ∀ (act' : BitVec 64) (mP : Mem 64),
            PsdActiveInv P0 { psd' with active := act' } psdb' st'.sp.toNat →
            (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
                ps.pRho, ps.pLo, ps.pHi] ⋆
              repStCells stPtr st' st'.cert.err_code st'.sp st'.tileCnt st'.curPos ⋆
              array (t := i8) st'.pStackAssign sb'.stackAssignBs ⋆
              array64 st'.pStackMm sb'.stackMmWs ⋆
              repBufShield ps pb' st' sb' ⋆
              (popPsdCells psdPtr psd' act' ⋆ RpsdArr ⋆ R)) mP →
            J () mP := by
          intro act' mP hInvP hmP
          apply hJ () mP
          sym => fsteps_nogrp; tactic =>
            exact hNext { psd' with active := act' } mP hDec hPsdPt
              (fun _ => ⟨hBufWf', hInvP⟩) (hPackPop act' mP hmP)
        clear hJ
        sym =>
          fstep
          ftactic =>
            have hJ1 : ∀ (act' : BitVec 64) (mP : Mem 64),
                PsdActiveInv P0 { psd' with active := act' } psdb' st'.sp.toNat →
                (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
                    ps.pRho, ps.pLo, ps.pHi] ⋆
                  repStCells stPtr st' st'.cert.err_code st'.sp st'.tileCnt st'.curPos ⋆
                  array (t := i8) st'.pStackAssign sb'.stackAssignBs ⋆
                  array64 st'.pStackMm sb'.stackMmWs ⋆
                  repBufShield ps pb' st' sb' ⋆
                  (popPsdCells psdPtr psd' act' ⋆ RpsdArr ⋆ R)) mP →
                J () mP := by
              intro act' mP hInvP hmP
              apply hJ () mP; sym => fsteps_nogrp; tactic => exact hJpop act' mP hInvP hmP
            clear hJ
            sym =>
              fsteps_nogrp
              · tactic =>
                  exact hJ1 0#64 _ (psdActiveInv_of_inactive hInv'.1 rfl) (by framecalc)
              · tactic =>
                  have hge : psd'.ownerSp.toNat ≤ st'.sp.toNat := by omega
                  have hInvSame : PsdActiveInv P0 psd' psdb' st'.sp.toNat := by
                    refine ⟨hInv'.1, fun hact => ?_⟩
                    obtain ⟨h1, h2, h3, h4, _, h5, h6⟩ := hInv'.2 hact
                    exact ⟨h1, h2, h3, h4, hge, h5, h6⟩
                  exact hJ1 psd'.active _ hInvSame (by framecalc)
              · tactic =>
                  have hact0 : psd'.active = 0#64 := by assumption
                  exact hJ1 psd'.active _ (psdActiveInv_of_inactive hInv'.1 hact0) (by framecalc)

/-! ## 5. `replay_tags18to21_wp` (`OP_NODE_PSD`, `OP_PSD_PRUNE/MC_PRUNE/SCREEN`, Unknown Tag) -/

private theorem replay_psd_eval_tail_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (hEvalCj : Γ.Has "l0c1_eval_cj_top" l0c1EvalCjTopSpec)
    (hApplyScr : Γ.Has "l0c1_apply_screen_ops" l0c1ApplyScreenOpsSpec)
    (hFinishPrune : Γ.Has "l0c1_psd_finish_prune" l0c1PsdFinishPruneSpec)
    {probPtr lam0Ptr compPtr certWPtr clenW stPtr psdPtr tolBit evBV tagBV : BitVec 64}
    {ps : BwenL0C1ProbStruct} {pb : L0C1ProbBufs} {P : UnifiedProb}
    {lam0Ws compWs certWs : List (BitVec 64)}
    {st0 stF : BwenL0C1StateStruct} {sbF : L0C1Bufs}
    {psd0 psdF : BwenL0C1PsdStateStruct} {psdbF : L0C1PsdBufs}
    {R : Mem 64 → Prop} {mF : Mem 64}
    {J15 : Cont [.bool]}
    (hRo : L0C1CertRo st0.flags lam0Ptr compPtr certWPtr lam0Ws compWs certWs R)
    (hDualRo : L0C1DualRo st0.flags lam0Ptr compPtr lam0Ws compWs R)
    (hVal : ValidatedL0C1Prob ps pb P)
    (hPp : ps.p.toNat = P.p) (hpM : P.p ≤ l0c1MaxP)
    (hlam0L : lam0Ws.length = P.p)
    (hcompL : l0c1HasCompDist st0.flags = true → compWs.length = P.p)
    (hclenEq : clenW.toNat = certWs.length) (hclen58 : certWs.length < 2 ^ 58)
    (htolF : f64IsFinite tolBit = true) (htolNN : 0 ≤ f64ValRat tolBit)
    (hStrEq : st0.stride.toNat = bwenAlign8 P.p)
    (hKLe : st0.cardK.toNat ≤ P.p) (hM1 : 1 ≤ st0.poolM.toNat) (hMM : st0.poolM.toNat ≤ l0c1MaxM)
    (hmdLe : st0.maxDepth.toNat ≤ P.p + 2)
    (hValid : L0C1ValidProb P (fun k => f64ValRat (lam0Ws.getD k.val 0#64)) st0.flags
      st0.nComps.toNat
      (fun k => if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0))
    (hlam0Fin : ∀ j : Fin P.p, f64IsFinite (lam0Ws.getD j.val 0#64) = true)
    (hevLt : evBV.toNat < st0.nEvents.toNat)
    (hev1Cur : evBV.toNat + 1 ≤ stF.curPos.toNat)
    (hlcF : stF.leavesChecked.toNat ≤ evBV.toNat)
    (hPtF : L0C1PtEq stF st0) (hWfF : L0C1BufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sbF)
    (hCnF : ColNormCacheOk P pb sbF.colNormHiWs sbF.colNormOkBs)
    (hPFinF : PoolWordsFinite P.p stF.poolLen.toNat sbF.poolPHiWs sbF.poolBetaWs)
    (hInvF : L0C1PoolInv P (fun k => f64ValRat (lam0Ws.getD k.val 0#64)) st0.flags st0.cardK.toNat
      (f64ValRat st0.deltaMin)
      (fun k => if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0)
      st0.poolM.toNat (decodePool P.p sbF.poolPHiWs sbF.poolBetaWs stF.poolLen.toNat)
      (f64ValRat tolBit)
      (decodeL0C1Stack P.p st0.stride.toNat sbF.stackAssignBs sbF.stackMmWs stF.sp.toNat) []
      (l0c1FrontierExtra P.n P.p certWs))
    (htcF0 : stF.tileCnt = 0#64) (hspF : stF.sp.toNat ≤ st0.maxDepth.toNat)
    (hplFM : stF.poolLen = st0.poolM) (hspF1 : 1 ≤ stF.sp.toNat)
    (hPsdNe : psdPtr ≠ 0#64) (hPsdPtF : L0C1PsdPtEq psdF psd0)
    (hmCapCases : psd0.mCap.toNat = 0 ∨ 2 ≤ psd0.mCap.toNat)
    (hmCapLe : psd0.mCap.toNat ≤ l0c1PsdMc P.n P.p)
    (hpsdbWfF : L0C1PsdBufsWf psd0.mCap.toNat psdbF)
    (hPsdInvF : PsdActiveInv P psdF psdbF stF.sp.toNat)
    (hNextLt : stF.curPos.toNat < psdF.nextPos.toNat)
    (hNextLe : psdF.nextPos.toNat ≤ clenW.toNat)
    (hScrFix : tagBV = 21#64 →
      1 ≤ psdF.nFix.toNat ∧ psdF.nFix.toNat ≤ 2 * P.p ∧
      psdF.fixOff.toNat + psdF.nFix.toNat ≤ clenW.toNat)
    (hf0 : f64IsFinite (sbF.tileF64Ws.getD 0 0#64) = true)
    (hf2 : f64IsFinite (sbF.tileF64Ws.getD 2 0#64) = true)
    (hnn2 : 0 ≤ f64ValRat (sbF.tileF64Ws.getD 2 0#64))
    (hCbF : CachedDualBound P (fun k => f64ValRat (lam0Ws.getD k.val 0#64))
      (decodeL0C1Node P.p st0.stride.toNat sbF.stackAssignBs sbF.stackMmWs (stF.sp.toNat - 1))
      (sbF.tileF64Ws.getD 0 0#64) sbF.cjWs)
    (hmF : (L0C1ProbMem probPtr ps pb ⋆ L0C1StateMem stPtr stF sbF ⋆
      L0C1PsdOptMem psdPtr psdF psdbF ⋆ R) mF)
    (hOkOut : ∀ (b : Bool) (st' : BwenL0C1StateStruct) (sb' : L0C1Bufs)
      (psd' : BwenL0C1PsdStateStruct) (m' : Mem 64),
      L0C1PtEq st' st0 → L0C1BufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sb' →
      st'.poolLen = stF.poolLen → sb'.poolPHiWs = sbF.poolPHiWs →
      sb'.poolBetaWs = sbF.poolBetaWs →
      L0C1PsdPtEq psd' psd0 →
      (psdPtr ≠ 0#64 → L0C1PsdBufsWf psd0.mCap.toNat psdbF ∧
        PsdActiveInv P psd' psdbF st'.sp.toNat) →
      (L0C1ProbMem probPtr ps pb ⋆ L0C1StateMem stPtr st' sb' ⋆
        L0C1PsdOptMem psdPtr psd' psdbF ⋆ R) m' →
      evBV.toNat + 1 ≤ st0.nEvents.toNat →
      evBV.toNat + 1 ≤ st'.curPos.toNat → st'.curPos.toNat ≤ clenW.toNat →
      st'.leavesChecked.toNat + st'.tileCnt.toNat ≤ evBV.toNat + 1 →
      st'.poolLen.toNat ≤ st0.poolM.toNat → st'.sp.toNat ≤ st0.maxDepth.toNat →
      ColNormCacheOk P pb sb'.colNormHiWs sb'.colNormOkBs →
      PoolWordsFinite P.p st'.poolLen.toNat sb'.poolPHiWs sb'.poolBetaWs →
      TileBufMatches P.n P.p st0.stride.toNat sb' st'.tileCnt.toNat [] →
      L0C1PoolInv P (fun k => f64ValRat (lam0Ws.getD k.val 0#64)) st0.flags st0.cardK.toNat
        (f64ValRat st0.deltaMin)
        (fun k => if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0)
        st0.poolM.toNat (decodePool P.p sb'.poolPHiWs sb'.poolBetaWs st'.poolLen.toNat)
        (f64ValRat tolBit)
        (decodeL0C1Stack P.p st0.stride.toNat sb'.stackAssignBs sb'.stackMmWs st'.sp.toNat) []
        (l0c1FrontierExtra P.n P.p certWs) →
      (b = true →
        st'.tileCnt = 0#64 ∧ 0 < st'.sp.toNat ∧
        CachedDualBound P (fun k => f64ValRat (lam0Ws.getD k.val 0#64))
          (decodeL0C1Node P.p st0.stride.toNat sb'.stackAssignBs sb'.stackMmWs (st'.sp.toNat - 1))
          (sb'.tileF64Ws.getD 0 0#64) sb'.cjWs) →
      J15 (b, ()) m')
    (hFailOut : ∀ (st' : BwenL0C1StateStruct) (sb' : L0C1Bufs)
      (psd' : BwenL0C1PsdStateStruct) (m' : Mem 64),
      L0C1PtEq st' st0 → L0C1BufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sb' →
      L0C1PsdPtEq psd' psd0 →
      (L0C1ProbMem probPtr ps pb ⋆ L0C1StateMem stPtr st' sb' ⋆
        L0C1PsdOptMem psdPtr psd' psdbF ⋆ R) m' →
      Q (false, ()) m') :
    wp Γ Q X (replayPsdEvalTailSub probPtr lam0Ptr compPtr certWPtr stPtr ps.p tolBit psdPtr
      tagBV (J15, ())) mF := by
  unfold replayPsdEvalTailSub
  let lam0 : RVec P.p := fun k => f64ValRat (lam0Ws.getD k.val 0#64)
  let compId : Fin P.p → Nat := fun k =>
    if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0
  have hFlF := pt_flags hPtF; have hKF := pt_cardK hPtF; have hMF := pt_poolM hPtF
  have hMdF := pt_maxDepth hPtF; have hNcF := pt_nComps hPtF; have hStrF := pt_stride hPtF
  have hDmF := pt_deltaMin hPtF
  have htfL : sbF.tileF64Ws.length = 128 := hWfF.2.2.2.2.2.2.2.2.2.1
  have h2Tf : 2 < sbF.tileF64Ws.length := htfL ▸ (by decide)
  have hmuEq : sbF.tileF64Ws[2]'h2Tf = sbF.tileF64Ws.getD 2 0#64 :=
    getElem_eq_getD sbF.tileF64Ws 0#64 h2Tf rfl
  have hwfTop : L0C1NodeWf st0.flags compId
      (decodeL0C1Node P.p st0.stride.toNat sbF.stackAssignBs sbF.stackMmWs (stF.sp.toNat - 1)) := by
    have hcons := psd_stack_cons (p := P.p) (stride := st0.stride.toNat)
      (sa := sbF.stackAssignBs) (sm := sbF.stackMmWs) hspF1
    rw [hcons] at hInvF; exact hInvF.2.1 _ List.mem_cons_self
  have hPoolMFin : f64IsFinite (sbF.poolPHiWs.getD (st0.poolM.toNat - 1) 0#64) = true :=
    (hPFinF (st0.poolM.toNat - 1) (by rw [hplFM]; exact Nat.sub_lt hM1 (by decide))).1
  have hmFU : (evalStCells stPtr stF stF.cert.err_code stF.curPos ⋆
      array64 stF.pTileF64 sbF.tileF64Ws ⋆
      Shield (L0C1ProbMem probPtr ps pb ⋆
        array64 stF.pPoolPHi sbF.poolPHiWs ⋆ array64 stF.pPoolBeta sbF.poolBetaWs ⋆
        array64 stF.pWork2n sbF.w2nWs ⋆ array64 stF.pColNormHi sbF.colNormHiWs ⋆
        array (t := i8) stF.pColNormOk sbF.colNormOkBs ⋆
        array (t := i8) stF.pStackAssign sbF.stackAssignBs ⋆
        array64 stF.pStackMm sbF.stackMmWs ⋆
        array (t := i8) stF.pTileAssign sbF.tileAssignBs ⋆
        array64 stF.pTileTheta sbF.tileThetaWs ⋆ array64 stF.pTileU64 sbF.tileU64Ws ⋆
        array64 stF.pTileClG sbF.tileClGWs ⋆ array64 stF.pTileMpMax sbF.tileMpMaxWs ⋆
        array64 stF.pTileMpCnt sbF.tileMpCntWs ⋆ array64 stF.pCjBuf sbF.cjWs ⋆
        array64 stF.pTmpBeta sbF.tmpBetaWs ⋆
        L0C1PsdOptMem psdPtr psdF psdbF ⋆ R)) mF := by
    unfold L0C1StateMem at hmF; rw [stMem_split_eval] at hmF; unfold Shield; fperm hmF
  let Reval : Mem 64 → Prop := L0C1PsdOptMem psdPtr psdF psdbF ⋆ R
  have hDualRoEv : L0C1DualRo stF.flags lam0Ptr compPtr lam0Ws compWs Reval := by
    rw [hFlF]; exact fun mR hmR => dualRo_lift (P := L0C1PsdOptMem psdPtr psdF psdbF) hmR hDualRo
  sym =>
    fsteps_nogrp
    ftactic =>
      clear hmFU
      refine head_wp_call
        (vs := (probPtr, lam0Ptr, compPtr, sbF.tileF64Ws[2]'h2Tf, stPtr, ())) rfl
        (hEvalCj _ mF _ X
          ⟨ps, pb, P, lam0Ws, compWs, stF, sbF, Reval, by dsimp only [Reval]; fperm hmF,
            hDualRoEv, hVal, hlam0L, hFlF ▸ hcompL,
            hMF ▸ hMdF ▸ hWfF, hStrF ▸ hStrEq, hKF ▸ hKLe, hMF ▸ hM1, hMF ▸ hMM,
            hMF ▸ hplFM, hspF1, hMdF ▸ hspF, hMdF ▸ hmdLe,
            by rw [hmuEq]; exact hf2, by rw [hmuEq]; exact hnn2,
            hf0, hMF ▸ hPoolMFin,
            ⟨hFlF ▸ hNcF ▸ hValid, hlam0Fin, hFlF ▸ hStrF ▸ hwfTop⟩,
            fun ok3 st3 sb3 m3 hPt3 hpl3 hsp3 htc3 hcp3 hlc3 hmd3
              hPhi3 hBeta3 hCnH3 hCnO3 hSa3 hSm3 hCj3 hWf3 hm3 hPost3 => ?_⟩)
      have hPt30 := l0c1PtEq_trans hPt3 hPtF
      have hWf30 : L0C1BufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sb3 := by
        rwa [hMF, hMdF] at hWf3
      have hm3' : (L0C1ProbMem probPtr ps pb ⋆ L0C1StateMem stPtr st3 sb3 ⋆
          L0C1PsdOptMem psdPtr psdF psdbF ⋆ R) m3 := by dsimp only [Reval] at hm3; fperm hm3
      cases ok3
      · sym => fsteps; tactic => exact hFailOut st3 sb3 psdF m3 hPt30 hWf30 hPsdPtF hm3'
      have hEval3' := (hPost3 rfl).2
      rw [hmuEq, ← pt_flags hPt3, ← pt_nComps hPt3, ← pt_cardK hPt3, ← pt_poolM hPt3,
        ← pt_stride hPt3, ← hSa3, ← hSm3, ← hsp3, ← hPhi3] at hEval3'
      have hTf03 : sb3.tileF64Ws.getD 0 0#64 = sbF.tileF64Ws.getD 0 0#64 := hEval3'.2.2.2.2.1
      have hTf23 : sb3.tileF64Ws.getD 2 0#64 = sbF.tileF64Ws.getD 2 0#64 := hEval3'.2.2.2.2.2.1
      rw [← hTf03, ← hTf23] at hEval3'
      have hCb3 : CachedDualBound P lam0
          (decodeL0C1Node P.p st0.stride.toNat sb3.stackAssignBs sb3.stackMmWs
            (st3.sp.toNat - 1)) (sb3.tileF64Ws.getD 0 0#64) sb3.cjWs := by
        rw [hSa3, hSm3, hsp3, hTf03, hCj3]; exact hCbF
      have hCn3 : ColNormCacheOk P pb sb3.colNormHiWs sb3.colNormOkBs := by
        rw [hCnH3, hCnO3]; exact hCnF
      have hFl3 := pt_flags hPt30; have hK3 := pt_cardK hPt30; have hM3 := pt_poolM hPt30
      have hMd3 := pt_maxDepth hPt30; have hNc3 := pt_nComps hPt30; have hStr3 := pt_stride hPt30
      have hDm3 := pt_deltaMin hPt30
      sym =>
        fstep; ftactic =>
          refine wp_join_group (ts := [])
            (fun () mB =>
              ∃ (st4 : BwenL0C1StateStruct) (sb4 : L0C1Bufs) (psd4 : BwenL0C1PsdStateStruct),
                L0C1PtEq st4 st0 ∧ L0C1BufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sb4 ∧
                st4.poolLen = stF.poolLen ∧ sb4.poolPHiWs = sbF.poolPHiWs ∧
                sb4.poolBetaWs = sbF.poolBetaWs ∧
                st4.tileCnt = 0#64 ∧ st4.sp.toNat ≤ st0.maxDepth.toNat ∧
                st4.leavesChecked.toNat ≤ evBV.toNat + 1 ∧
                ColNormCacheOk P pb sb4.colNormHiWs sb4.colNormOkBs ∧
                L0C1PsdPtEq psd4 psd0 ∧ psd4.nextPos = psdF.nextPos ∧
                PsdActiveInv P psd4 psdbF st4.sp.toNat ∧
                L0C1PoolInv P lam0 st0.flags st0.cardK.toNat (f64ValRat st0.deltaMin) compId
                  st0.poolM.toNat (decodePool P.p sb4.poolPHiWs sb4.poolBetaWs st4.poolLen.toNat)
                  (f64ValRat tolBit)
                  (decodeL0C1Stack P.p st0.stride.toNat sb4.stackAssignBs sb4.stackMmWs
                    st4.sp.toNat) [] (l0c1FrontierExtra P.n P.p certWs) ∧
                (tagBV = 21#64 →
                  0 < st4.sp.toNat ∧
                  CachedDualBound P lam0
                    (decodeL0C1Node P.p st0.stride.toNat sb4.stackAssignBs sb4.stackMmWs
                      (st4.sp.toNat - 1)) (sb4.tileF64Ws.getD 0 0#64) sb4.cjWs) ∧
                (L0C1ProbMem probPtr ps pb ⋆ L0C1StateMem stPtr st4 sb4 ⋆
                  L0C1PsdOptMem psdPtr psd4 psdbF ⋆ R) mB)
            (fun _ () mB ⟨st4, sb4, psd4, hPt4, hWf4, hpl4, hPhi4, hBeta4, htc4, hsp4, hlc4,
              hCn4, hPsdPt4, hNp4, hPsdInv4, hInv4, hScr4, hmB⟩ => by
              let RstRest : Mem 64 → Prop :=
                Shield (L0C1ProbMem probPtr ps pb ⋆
                  cell64 (st4.pTileF64) (sb4.tileF64Ws.getD 0 0#64) ⋆ emp)
              have hmBU : (evalStCells stPtr st4 st4.cert.err_code st4.curPos ⋆
                  popPsdCells psdPtr psd4 psd4.active ⋆
                  Shield (L0C1ProbMem probPtr ps pb ⋆
                    array64 st4.pPoolPHi sb4.poolPHiWs ⋆ array64 st4.pPoolBeta sb4.poolBetaWs ⋆
                    array64 st4.pWork2n sb4.w2nWs ⋆ array64 st4.pColNormHi sb4.colNormHiWs ⋆
                    array (t := i8) st4.pColNormOk sb4.colNormOkBs ⋆
                    array (t := i8) st4.pStackAssign sb4.stackAssignBs ⋆
                    array64 st4.pStackMm sb4.stackMmWs ⋆
                    array (t := i8) st4.pTileAssign sb4.tileAssignBs ⋆
                    array64 st4.pTileTheta sb4.tileThetaWs ⋆
                    array64 st4.pTileF64 sb4.tileF64Ws ⋆ array64 st4.pTileU64 sb4.tileU64Ws ⋆
                    array64 st4.pTileClG sb4.tileClGWs ⋆ array64 st4.pTileMpMax sb4.tileMpMaxWs ⋆
                    array64 st4.pTileMpCnt sb4.tileMpCntWs ⋆ array64 st4.pCjBuf sb4.cjWs ⋆
                    array64 st4.pTmpBeta sb4.tmpBetaWs ⋆
                    (if 2 ≤ psd4.mCap.toNat then
                      array (t := i32) psd4.pCols psdbF.colsUs ⋆
                      array (t := i8) (psd4.pCols + BitVec.ofNat 64 (4 * psd4.mCap.toNat))
                        psdbF.colsPadBs ⋆
                      array64 psd4.pL psdbF.lWs ⋆ array64 psd4.pLNormHi psdbF.lNormHiWs ⋆
                      array64 psd4.pRhoEff psdbF.rhoEffWs ⋆ array64 psd4.pRowErr psdbF.rowErrWs ⋆
                      array64 psd4.pXtyLo psdbF.xtyLoWs ⋆ array64 psd4.pXtyHi psdbF.xtyHiWs ⋆
                      array64 psd4.pEtaBuf psdbF.etaBufWs
                     else emp) ⋆ R)) mB := by
                unfold L0C1StateMem L0C1PsdOptMem at hmB
                rw [ite_eq_left hPsdNe] at hmB; unfold L0C1PsdMem at hmB
                rw [stMem_split_eval, psdMem_split_pop] at hmB; unfold Shield; fperm hmB
              clear hmB
              sym =>
                fsteps_nogrp
                tactic =>
                  rename_i mPost hmPost
                  let st5 := { st4 with curPos := psd4.nextPos }
                  have hm5 : (L0C1ProbMem probPtr ps pb ⋆ L0C1StateMem stPtr st5 sb4 ⋆
                      L0C1PsdOptMem psdPtr psd4 psdbF ⋆ R) mPost := by
                    unfold L0C1StateMem L0C1PsdOptMem; rw [ite_eq_left hPsdNe]; unfold L0C1PsdMem
                    dsimp only [st5]; rw [← stMem_join_eval, ← psdMem_join_pop]
                    unfold Shield at hmPost; fperm hmPost
                  refine hOkOut (tagBV == 21#64) st5 sb4 psd4 mPost hPt4 hWf4 hpl4 hPhi4 hBeta4
                    hPsdPt4 (fun _ => ⟨hpsdbWfF, hPsdInv4⟩) hm5
                    (Nat.succ_le_of_lt hevLt)
                    (by
                      dsimp only [st5]; rw [hNp4]
                      exact Nat.le_of_lt (Nat.lt_of_le_of_lt hev1Cur hNextLt))
                    (by dsimp only [st5]; rw [hNp4]; exact hNextLe)
                    (by dsimp only [st5]; rw [htc4, show (0#64 : BitVec 64).toNat = 0 from rfl,
                        Nat.add_zero]; exact hlc4)
                    (by dsimp only [st5]; rw [hpl4, hplFM]; exact Nat.le_refl _)
                    hsp4 hCn4 (by dsimp only [st5]; rw [hpl4, hPhi4, hBeta4]; exact hPFinF)
                    (by dsimp only [st5]; rw [htc4]
                        exact ⟨Nat.zero_le _, rfl, fun _ h => nomatch h⟩)
                    hInv4 fun hEq21 => ?_
                  obtain ⟨hspP4, hCb4⟩ := hScr4 (beq_iff_eq.mp hEq21)
                  exact ⟨htc4, hspP4, hCb4⟩)
            (fun Jbr hJbr => ?_)
          by_cases hIs21 : tagBV = 21#64
          · subst hIs21
            obtain ⟨_, hnFixLe, hFixFit⟩ := hScrFix rfl
            have hfo58 : psdF.fixOff.toNat < 2 ^ 58 :=
              Nat.lt_of_le_of_lt (Nat.le_add_right _ psdF.nFix.toNat)
                (Nat.lt_of_le_of_lt (hclenEq ▸ hFixFit) hclen58)
            have hFixPtrEq : certWPtr + psdF.fixOff * 8#64 =
                certWPtr + BitVec.ofNat 64 (8 * psdF.fixOff.toNat) := ptr_off8_eq hfo58
            let Rscr : Mem 64 → Prop :=
              L0C1ProbMem probPtr ps pb ⋆ L0C1PsdOptMem psdPtr psdF psdbF ⋆ R
            have hRoScr : L0C1CertRo st3.flags lam0Ptr compPtr (certWPtr + psdF.fixOff * 8#64)
                lam0Ws compWs ((certWs.drop psdF.fixOff.toNat).take psdF.nFix.toNat) Rscr := by
              intro mR hmR
              have hmR' : ((L0C1ProbMem probPtr ps pb ⋆ L0C1PsdOptMem psdPtr psdF psdbF) ⋆ R) mR :=
                hmR
              rcases sep_iff.mp hmR' with ⟨m12, m30, rfl, hd12, hP12, hR0⟩
              obtain ⟨⟨Rl, hRl⟩, hC, ⟨Rw, hRw⟩⟩ := hRo m30 hR0
              have hJoin : ∀ {Q0 : Mem 64 → Prop} (hq : Q0 m30),
                  (Q0 ⋆ (L0C1ProbMem probPtr ps pb ⋆ L0C1PsdOptMem psdPtr psdF psdbF))
                    (m12.union m30) := fun hq => by
                have hb := sep_iff.mpr ⟨m12, m30, rfl, hd12, hP12, hq⟩
                fperm hb
              refine ⟨⟨_, by have h := hJoin hRl; fperm h⟩, fun hcd => ?_, ?_⟩
              · rw [hFl3] at hcd; obtain ⟨Rc, hRc⟩ := hC hcd
                exact ⟨_, by have h := hJoin hRc; fperm h⟩
              · rw [hFixPtrEq]
                obtain ⟨R', hR'⟩ := array64_slice_ro hRw (hclenEq ▸ hFixFit)
                exact ⟨_, by
                  have h := hJoin hR'
                  fperm h⟩
            have hm3PsdU : (popPsdCells psdPtr psdF psdF.active ⋆
                Shield (L0C1ProbMem probPtr ps pb ⋆ L0C1StateMem stPtr st3 sb3 ⋆
                  (if 2 ≤ psdF.mCap.toNat then
                    array (t := i32) psdF.pCols psdbF.colsUs ⋆
                    array (t := i8) (psdF.pCols + BitVec.ofNat 64 (4 * psdF.mCap.toNat))
                      psdbF.colsPadBs ⋆
                    array64 psdF.pL psdbF.lWs ⋆ array64 psdF.pLNormHi psdbF.lNormHiWs ⋆
                    array64 psdF.pRhoEff psdbF.rhoEffWs ⋆ array64 psdF.pRowErr psdbF.rowErrWs ⋆
                    array64 psdF.pXtyLo psdbF.xtyLoWs ⋆ array64 psdF.pXtyHi psdbF.xtyHiWs ⋆
                    array64 psdF.pEtaBuf psdbF.etaBufWs
                   else emp) ⋆ R)) m3 := by
              unfold L0C1PsdOptMem at hm3'; rw [ite_eq_left hPsdNe] at hm3'
              unfold L0C1PsdMem at hm3'; rw [psdMem_split_pop] at hm3'
              unfold Shield; fperm hm3'
            sym =>
              fsteps_nogrp
              ftactic =>
                clear hm3PsdU
                refine head_wp_call
                  (vs := (ps.p, lam0Ptr, compPtr, certWPtr + psdF.fixOff * 8#64, psdF.nFix,
                    stPtr, ())) rfl
                  (hApplyScr _ m3 _ X
                    ⟨P, lam0Ws, compWs, (certWs.drop psdF.fixOff.toNat).take psdF.nFix.toNat,
                      st3, sb3, f64ValRat tolBit, l0c1FrontierExtra P.n P.p certWs, Rscr,
                      by dsimp only [Rscr]; fperm hm3',
                      hRoScr, hPp, hVal.hp1, hpM, hlam0L, hFl3 ▸ hcompL,
                      by rw [List.length_take, List.length_drop]
                         exact Nat.le_min.mpr ⟨Nat.le_refl _,
                           Nat.le_sub_of_add_le' (hclenEq ▸ hFixFit)⟩,
                      hnFixLe, hM3 ▸ hMd3 ▸ hWf30, hStr3 ▸ hStrEq, hK3 ▸ hKLe, hM3 ▸ hM1,
                      hM3 ▸ hMM, by rw [hpl3, hplFM, hM3], by rw [hsp3]; exact hspF1,
                      by rw [hsp3, hMd3]; exact hspF, hMd3 ▸ hmdLe,
                      by rw [htc3]; exact htcF0, htolNN,
                      by rw [hTf23]; exact hf2, by rw [hTf23]; exact hnn2,
                      ⟨hFl3 ▸ hNc3 ▸ hValid, hlam0Fin,
                        by rw [hFl3, hK3, hDm3, hM3, hPhi3, hBeta3, hpl3, hStr3, hSa3, hSm3, hsp3]
                           exact hInvF,
                        by rw [hStr3]; exact hCb3,
                        hEval3'⟩,
                      fun ok4 st4 sb4 m4 hPt4 hpl4 hsp4 htc4 _ hlc4 _ hPhi4 hBeta4
                        hCnH4 hCnO4 _ _ hWf4 hm4 hPost4 => ?_⟩)
                have hPt40 := l0c1PtEq_trans hPt4 hPt30
                have hWf40 : L0C1BufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sb4 := by
                  rwa [hM3, hMd3] at hWf4
                have hm4' : (L0C1ProbMem probPtr ps pb ⋆ L0C1StateMem stPtr st4 sb4 ⋆
                    L0C1PsdOptMem psdPtr psdF psdbF ⋆ R) m4 := by
                  dsimp only [Rscr] at hm4; fperm hm4
                cases ok4
                · sym => fsteps; tactic => exact hFailOut st4 sb4 psdF m4 hPt40 hWf40 hPsdPtF hm4'
                obtain ⟨hInv4, hCb4⟩ := hPost4 rfl
                rw [hFl3, hK3, hDm3, hM3, pt_stride hPt4, hStr3] at hInv4
                rw [pt_stride hPt4, hStr3] at hCb4
                sym =>
                  fsteps_nogrp
                  tactic =>
                    exact ⟨st4, sb4, psdF, hPt40, hWf40, hpl4.trans hpl3, hPhi4.trans hPhi3,
                      hBeta4.trans hBeta3, htc4, by rw [hsp4, hsp3]; exact hspF,
                      by rw [hlc4, hlc3]; exact Nat.le_trans hlcF (Nat.le_succ _),
                      by rw [hCnH4, hCnO4]; exact hCn3,
                      hPsdPtF, rfl, by rw [hsp4, hsp3]; exact hPsdInvF, hInv4,
                      fun _ => ⟨by rw [hsp4, hsp3]; exact hspF1, hCb4⟩, hm4'⟩
          · sym =>
              fsteps_nogrp
              ftactic =>
                let Rpr : Mem 64 → Prop := L0C1ProbMem probPtr ps pb ⋆ R
                have hCap3 : psdF.mCap = psd0.mCap := hPsdPtF.2.2.2.2.2.2.2.2
                let compId3 : Fin P.p → Nat := fun k =>
                  if l0c1HasCompDist st3.flags then (compWs.getD k.val 0#64).toNat else 0
                have hCompId3 : compId3 = compId := by dsimp only [compId3, compId]; rw [hFl3]
                refine head_wp_call
                  (vs := (tolBit, stPtr, psdPtr, ())) rfl
                  (hFinishPrune _ m3 _ X
                    ⟨P, lam0, compId3, st3, sb3, psdF, psdbF, l0c1FrontierExtra P.n P.p certWs,
                      Rpr, by dsimp only [Rpr]; fperm hm3',
                      hM3 ▸ hMd3 ▸ hWf30, hStr3 ▸ hStrEq, hK3 ▸ hKLe, hM3 ▸ hM1, hM3 ▸ hMM,
                      by rw [hpl3, hplFM, hM3], by rw [hsp3]; exact hspF1,
                      by rw [hsp3, hMd3]; exact hspF, hMd3 ▸ hmdLe,
                      by rw [htc3]; exact htcF0,
                      by
                        rw [hlc3]
                        exact n_le_lt58_add1_lt60 hlcF
                          (Nat.le_trans (Nat.le_succ _) hev1Cur)
                          (Nat.lt_of_lt_of_le hNextLt (hclenEq ▸ hNextLe)) hclen58,
                      htolF, htolNN, by rw [hTf23]; exact hf2, by rw [hTf23]; exact hnn2,
                      by rw [hCompId3, hFl3, hNc3]; exact hValid,
                      ⟨by rw [hCompId3, hFl3, hK3, hDm3, hM3, hPhi3, hBeta3, hpl3, hStr3, hSa3,
                             hSm3, hsp3]
                          exact hInvF,
                       by rw [hStr3]; exact hCb3,
                       hEval3'⟩,
                      fun _ => ⟨hCap3 ▸ hmCapCases, hCap3 ▸ hmCapLe, hCap3 ▸ hpsdbWfF,
                        by rw [hsp3]; exact hPsdInvF⟩,
                      fun ok4 st4 psd4 m4 hPt4 hpl4 htc4 _ hPsdPt4 _ _ _ _ _ _ hNp4 hm4
                        hPost4 => ?_⟩)
                have hPt40 := l0c1PtEq_trans hPt4 hPt30
                have hPsdPt40 := l0c1PsdPtEq_trans hPsdPt4 hPsdPtF
                have hm4' : (L0C1ProbMem probPtr ps pb ⋆ L0C1StateMem stPtr st4 sb3 ⋆
                    L0C1PsdOptMem psdPtr psd4 psdbF ⋆ R) m4 := by
                  dsimp only [Rpr] at hm4; fperm hm4
                cases ok4
                · sym => fsteps; tactic => exact hFailOut st4 sb3 psd4 m4 hPt40 hWf30 hPsdPt40 hm4'
                obtain ⟨_, hspDec, hlcInc, hInv4, hPsdInv4⟩ := hPost4 rfl
                rw [hCompId3, hFl3, hK3, hDm3, hM3, pt_stride hPt4, hStr3] at hInv4
                sym =>
                  fsteps_nogrp
                  tactic =>
                    exact ⟨st4, sb3, psd4, hPt40, hWf30, hpl4.trans hpl3, hPhi3, hBeta3, htc4,
                      by rw [hspDec, hsp3]; exact Nat.le_trans (Nat.sub_le _ _) hspF,
                      by rw [hlcInc, hlc3]; exact Nat.add_le_add_right hlcF 1,
                      hCn3, hPsdPt40, hNp4, hPsdInv4 hPsdNe, hInv4,
                      fun h21 => absurd h21 hIs21, hm4'⟩

theorem replay_tags18to21_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (hCheckTile : Γ.Has "l0c1_check_dual_tile" l0c1CheckDualTileSpec)
    (hEvalCj : Γ.Has "l0c1_eval_cj_top" l0c1EvalCjTopSpec)
    (hApplyScr : Γ.Has "l0c1_apply_screen_ops" l0c1ApplyScreenOpsSpec)
    (hStepNodePsd : Γ.Has "l0c1_step_node_psd" l0c1StepNodePsdSpec)
    (hPsdFillCj : Γ.Has "l0c1_psd_fill_cj" l0c1PsdFillCjSpec)
    (hFinishPrune : Γ.Has "l0c1_psd_finish_prune" l0c1PsdFinishPruneSpec)
    {probPtr lam0Ptr compPtr certWPtr clenW stPtr psdPtr tolBit evBV tagBV : BitVec 64}
    {ps : BwenL0C1ProbStruct} {pb : L0C1ProbBufs} {P : UnifiedProb}
    {lam0Ws compWs certWs : List (BitVec 64)}
    {st0 stE : BwenL0C1StateStruct} {sbE : L0C1Bufs}
    {psd0 psdE : BwenL0C1PsdStateStruct} {psdbE : L0C1PsdBufs}
    {tileE : List (L0C1TileLeaf P.p)} {R : Mem 64 → Prop} {mCur : Mem 64}
    {J15 : Cont [.bool]}
    (hRo : L0C1CertRo st0.flags lam0Ptr compPtr certWPtr lam0Ws compWs certWs R)
    (hDualRo : L0C1DualRo st0.flags lam0Ptr compPtr lam0Ws compWs R)
    (hCertRo : ∀ mR, R mR → ∃ Rw, (array64 certWPtr certWs ⋆ Rw) mR)
    (hVal : ValidatedL0C1Prob ps pb P)
    (hPp : ps.p.toNat = P.p) (hpM : P.p ≤ l0c1MaxP)
    (hlam0L : lam0Ws.length = P.p)
    (hcompL : l0c1HasCompDist st0.flags = true → compWs.length = P.p)
    (hclenEq : clenW.toNat = certWs.length) (hclen58 : certWs.length < 2 ^ 58)
    (htolF : f64IsFinite tolBit = true) (htolNN : 0 ≤ f64ValRat tolBit)
    (hStrEq : st0.stride.toNat = bwenAlign8 P.p)
    (hKLe : st0.cardK.toNat ≤ P.p) (hM1 : 1 ≤ st0.poolM.toNat) (hMM : st0.poolM.toNat ≤ l0c1MaxM)
    (hmdLe : st0.maxDepth.toNat ≤ P.p + 2)
    (hCs : CsConstsOk P.n st0.nCoeffHi st0.etaN)
    (hValid : L0C1ValidProb P (fun k => f64ValRat (lam0Ws.getD k.val 0#64)) st0.flags
      st0.nComps.toNat
      (fun k => if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0))
    (hlam0Fin : ∀ j : Fin P.p, f64IsFinite (lam0Ws.getD j.val 0#64) = true)
    (hPsdFlagHyp : l0c1HasNodePsd st0.flags = true →
      l0c1HasShardDefer st0.flags = false ∧
      (psdPtr ≠ 0#64 →
        (psd0.mCap.toNat = 0 ∨ 2 ≤ psd0.mCap.toNat) ∧
        psd0.mCap.toNat ≤ l0c1PsdMc P.n P.p))
    (hPsdPtE : L0C1PsdPtEq psdE psd0)
    (hPsdInvE : psdPtr ≠ 0#64 →
      (psd0.mCap.toNat = 0 ∨ 2 ≤ psd0.mCap.toNat) ∧
      psd0.mCap.toNat ≤ l0c1PsdMc P.n P.p ∧
      L0C1PsdBufsWf psd0.mCap.toNat psdbE ∧
      PsdActiveInv P psdE psdbE stE.sp.toNat)
    (hPtE : L0C1PtEq stE st0)
    (hWfE : L0C1BufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sbE)
    (hevLt : evBV.toNat < st0.nEvents.toNat)
    (hevCur : evBV.toNat ≤ stE.curPos.toNat)
    (hcurLt : stE.curPos.toNat < certWs.length)
    (hcur1 : (stE.curPos + 1#64).toNat = stE.curPos.toNat + 1)
    (hlcTc : stE.leavesChecked.toNat + stE.tileCnt.toNat ≤ evBV.toNat)
    (hplE : stE.poolLen.toNat ≤ st0.poolM.toNat) (hspE : stE.sp.toNat ≤ st0.maxDepth.toNat)
    (hCnE : ColNormCacheOk P pb sbE.colNormHiWs sbE.colNormOkBs)
    (hPoolFinE : PoolWordsFinite P.p stE.poolLen.toNat sbE.poolPHiWs sbE.poolBetaWs)
    (hTileME : TileBufMatches P.n P.p st0.stride.toNat sbE stE.tileCnt.toNat tileE)
    (hInvE : L0C1PoolInv P (fun k => f64ValRat (lam0Ws.getD k.val 0#64)) st0.flags st0.cardK.toNat
      (f64ValRat st0.deltaMin)
      (fun k => if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0)
      st0.poolM.toNat (decodePool P.p sbE.poolPHiWs sbE.poolBetaWs stE.poolLen.toNat)
      (f64ValRat tolBit)
      (decodeL0C1Stack P.p st0.stride.toNat sbE.stackAssignBs sbE.stackMmWs stE.sp.toNat) tileE
      (l0c1FrontierExtra P.n P.p certWs))
    (hmE1 : (L0C1ProbMem probPtr ps pb ⋆
      L0C1StateMem stPtr { stE with curPos := stE.curPos + 1#64 } sbE ⋆
      L0C1PsdOptMem psdPtr psdE psdbE ⋆ R) mCur)
    (hOkOut : ∀ (b : Bool) (st' : BwenL0C1StateStruct) (sb' : L0C1Bufs)
      (psd' : BwenL0C1PsdStateStruct) (psdb' : L0C1PsdBufs) (m' : Mem 64),
      L0C1PtEq st' st0 → L0C1BufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sb' →
      st'.poolLen = stE.poolLen → sb'.poolPHiWs = sbE.poolPHiWs →
      sb'.poolBetaWs = sbE.poolBetaWs →
      L0C1PsdPtEq psd' psd0 →
      (psdPtr ≠ 0#64 → L0C1PsdBufsWf psd0.mCap.toNat psdb' ∧
        PsdActiveInv P psd' psdb' st'.sp.toNat) →
      (L0C1ProbMem probPtr ps pb ⋆ L0C1StateMem stPtr st' sb' ⋆
        L0C1PsdOptMem psdPtr psd' psdb' ⋆ R) m' →
      evBV.toNat + 1 ≤ st0.nEvents.toNat →
      evBV.toNat + 1 ≤ st'.curPos.toNat → st'.curPos.toNat ≤ clenW.toNat →
      st'.leavesChecked.toNat + st'.tileCnt.toNat ≤ evBV.toNat + 1 →
      st'.poolLen.toNat ≤ st0.poolM.toNat → st'.sp.toNat ≤ st0.maxDepth.toNat →
      ColNormCacheOk P pb sb'.colNormHiWs sb'.colNormOkBs →
      PoolWordsFinite P.p st'.poolLen.toNat sb'.poolPHiWs sb'.poolBetaWs →
      (l0c1HasShardDefer st0.flags = true →
        ∀ dn ∈ l0c1ExtractDefersAux P.n P.p certWs (st0.nEvents.toNat - (evBV.toNat + 1))
          st'.curPos.toNat, dn ∈ l0c1DeferredNodes P.n P.p certWs) →
      TileBufMatches P.n P.p st0.stride.toNat sb' st'.tileCnt.toNat [] →
      L0C1PoolInv P (fun k => f64ValRat (lam0Ws.getD k.val 0#64)) st0.flags st0.cardK.toNat
        (f64ValRat st0.deltaMin)
        (fun k => if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0)
        st0.poolM.toNat (decodePool P.p sb'.poolPHiWs sb'.poolBetaWs st'.poolLen.toNat)
        (f64ValRat tolBit)
        (decodeL0C1Stack P.p st0.stride.toNat sb'.stackAssignBs sb'.stackMmWs st'.sp.toNat) []
        (l0c1FrontierExtra P.n P.p certWs) →
      (b = true →
        st'.tileCnt = 0#64 ∧ 0 < st'.sp.toNat ∧
        CachedDualBound P (fun k => f64ValRat (lam0Ws.getD k.val 0#64))
          (decodeL0C1Node P.p st0.stride.toNat sb'.stackAssignBs sb'.stackMmWs (st'.sp.toNat - 1))
          (sb'.tileF64Ws.getD 0 0#64) sb'.cjWs) →
      J15 (b, ()) m')
    (hFailOut : ∀ (st' : BwenL0C1StateStruct) (sb' : L0C1Bufs)
      (psd' : BwenL0C1PsdStateStruct) (psdb' : L0C1PsdBufs) (m' : Mem 64),
      L0C1PtEq st' st0 → L0C1BufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sb' →
      L0C1PsdPtEq psd' psd0 →
      (psdPtr ≠ 0#64 → L0C1PsdBufsWf psd0.mCap.toNat psdb') →
      (L0C1ProbMem probPtr ps pb ⋆ L0C1StateMem stPtr st' sb' ⋆
        L0C1PsdOptMem psdPtr psd' psdb' ⋆ R) m' →
      Q (false, ()) m') :
    wp Γ Q X (replayTags18to21Sub probPtr lam0Ptr compPtr certWPtr clenW stPtr ps.p tolBit psdPtr
      tagBV (J15, ())) mCur := by
  unfold replayTags18to21Sub
  let stE1 : BwenL0C1StateStruct := { stE with curPos := stE.curPos + 1#64 }
  have hPtE1 : L0C1PtEq stE1 st0 := hPtE
  have hev1Cur : evBV.toNat + 1 ≤ stE1.curPos.toNat := hcur1 ▸ Nat.add_le_add_right hevCur 1
  have hcur1Le : stE1.curPos.toNat ≤ clenW.toNat := hclenEq ▸ hcur1 ▸ Nat.succ_le_of_lt hcurLt
  let RpsdE : Mem 64 → Prop := L0C1PsdOptMem psdPtr psdE psdbE ⋆ R
  have hDualRoE : L0C1DualRo st0.flags lam0Ptr compPtr lam0Ws compWs RpsdE :=
    fun mR hmR => dualRo_lift (P := L0C1PsdOptMem psdPtr psdE psdbE) hmR hDualRo
  have hmE1P : (L0C1ProbMem probPtr ps pb ⋆ L0C1StateMem stPtr stE1 sbE ⋆ RpsdE) mCur := by
    dsimp only [stE1, RpsdE]; fperm hmE1
  have hmE1U := replay_unpSt stE1 sbE mCur hmE1P
  have hCapE : psdE.mCap = psd0.mCap := hPsdPtE.2.2.2.2.2.2.2.2
  refine wp_join_group (ts := [.bool])
    (fun (b, ()) mN => J15 (b, ()) mN)
    (fun _ (b, ()) mN hN => by clear hmE1U; sym => fsteps_nogrp; tactic => exact hN)
    (fun J18 hJ18 => ?_)
  sym =>
    fsteps_nogrp
    · -- `tag == 18` (`OP_NODE_PSD`): flush tile if needed, then `l0c1_step_node_psd`!
      ftactic =>
        refine wp_join_group (ts := [])
          (fun () mA =>
            ∃ (stA : BwenL0C1StateStruct) (sbA : L0C1Bufs),
              L0C1PtEq stA st0 ∧ L0C1BufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sbA ∧
              (L0C1ProbMem probPtr ps pb ⋆ L0C1StateMem stPtr stA sbA ⋆
                L0C1PsdOptMem psdPtr psdE psdbE ⋆ R) mA ∧
              stA.poolLen = stE.poolLen ∧ sbA.poolPHiWs = sbE.poolPHiWs ∧
              sbA.poolBetaWs = sbE.poolBetaWs ∧
              stA.sp = stE.sp ∧ stA.tileCnt = 0#64 ∧ stA.curPos = stE1.curPos ∧
              stA.leavesChecked.toNat ≤ evBV.toNat ∧
              ColNormCacheOk P pb sbA.colNormHiWs sbA.colNormOkBs ∧
              L0C1PoolInv P (fun k => f64ValRat (lam0Ws.getD k.val 0#64)) st0.flags
                st0.cardK.toNat (f64ValRat st0.deltaMin)
                (fun k => if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0)
                st0.poolM.toNat (decodePool P.p sbA.poolPHiWs sbA.poolBetaWs stA.poolLen.toNat)
                (f64ValRat tolBit)
                (decodeL0C1Stack P.p st0.stride.toNat sbA.stackAssignBs sbA.stackMmWs
                  stA.sp.toNat) [] (l0c1FrontierExtra P.n P.p certWs))
          (fun _ () mA ⟨stA, sbA, hPtA, hWfA, hmA, hplA, hPhiA, hBetaA, hspA0, htc0, hcurA,
            hlcA, hCnA, hInvA⟩ => by
            refine head_wp_call
              (vs := (probPtr, certWPtr, clenW, stPtr, psdPtr, ())) rfl
              (hStepNodePsd _ mA _ X
                ⟨ps, pb, P, certWs, stA, sbA, psdE, psdbE, R, hmA, hCertRo, hVal,
                  hclenEq, hclen58, hcurA ▸ hcur1Le,
                  pt_poolM hPtA ▸ pt_maxDepth hPtA ▸ hWfA,
                  pt_stride hPtA ▸ hStrEq,
                  by rw [pt_maxDepth hPtA, hspA0]; exact hspE,
                  pt_maxDepth hPtA ▸ hmdLe,
                  pt_nCoeffHi hPtA ▸ pt_etaN hPtA ▸ hCs, hCnA,
                  fun hne => ⟨hCapE ▸ (hPsdInvE hne).2.1, hCapE ▸ (hPsdInvE hne).2.2.1,
                    by rw [hspA0]; exact (hPsdInvE hne).2.2.2⟩,
                  fun okS stS sbS psdS psdbS mS hPtS hplS hspS htcS hlcS _
                    hPhiS hBetaS _ hSaS hSmS _ _ _ _ _ _ _ _ _ hWfS hPsdPtS hpsdbWfS hmS
                    hPostS => ?_⟩)
            have hPtSA := l0c1PtEq_trans hPtS hPtA
            have hPsdPtS0 := l0c1PsdPtEq_trans hPsdPtS hPsdPtE
            have hWfS0 : L0C1BufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sbS := by
              rwa [pt_poolM hPtA, pt_maxDepth hPtA] at hWfS
            have hpsdbWfS0 : psdPtr ≠ 0#64 → L0C1PsdBufsWf psd0.mCap.toNat psdbS := by
              intro hne; have h := hpsdbWfS hne; rwa [hCapE] at h
            cases okS
            · sym => fsteps; tactic =>
                exact hFailOut stS sbS psdS psdbS mS hPtSA hWfS0 hPsdPtS0 hpsdbWfS0 hmS
            obtain ⟨hHasPsdA, _, _, _, hcurMono, hcurL, _, hCnS, _, _, hPsdInvS⟩ := hPostS rfl
            have hHasPsd0 : l0c1HasNodePsd st0.flags = true := by rwa [pt_flags hPtA] at hHasPsdA
            have hNoDefer := (hPsdFlagHyp hHasPsd0).1
            sym =>
              fsteps_nogrp
              tactic =>
                refine hOkOut false stS sbS psdS psdbS mS hPtSA hWfS0
                  (hplS.trans hplA) (hPhiS.trans hPhiA) (hBetaS.trans hBetaA) hPsdPtS0
                  (fun hne => ⟨hpsdbWfS0 hne, by rw [hspS]; exact hPsdInvS⟩) hmS
                  (Nat.succ_le_of_lt hevLt)
                  (Nat.le_trans hev1Cur (hcurA ▸ hcurMono)) hcurL
                  (by rw [hlcS, htcS, htc0, show (0#64 : BitVec 64).toNat = 0 from rfl,
                      Nat.add_zero]; exact Nat.le_trans hlcA (Nat.le_succ _))
                  (by rw [hplS, hplA]; exact hplE)
                  (by rw [hspS, hspA0]; exact hspE)
                  hCnS (by rw [hplS, hplA, hPhiS, hPhiA, hBetaS, hBetaA]; exact hPoolFinE)
                  (fun hdf => by rw [hNoDefer] at hdf; cases hdf)
                  (by rw [htcS, htc0]; exact ⟨Nat.zero_le _, rfl, fun _ h => nomatch h⟩)
                  (by rw [hplS, hPhiS, hBetaS, hspS, hSaS, hSmS]; exact hInvA)
                  (fun h => nomatch h))
          (fun Jfl hJfl => ?_)
        sym =>
          fsteps_nogrp
          · ftactic =>
              clear hmE1U
              refine head_wp_call (vs := (probPtr, lam0Ptr, compPtr, stPtr, tolBit, ())) rfl
                (replay_call_flush hCheckTile hDualRoE hVal hlam0L hcompL htolF htolNN hStrEq
                  hKLe hM1 hMM hCs hValid hlam0Fin hPtE1 hWfE
                  (by dsimp only [RpsdE]; fperm hmE1) hplE
                  (n_le_lt58_lt60 hlcTc hevCur hcurLt hclen58) hCnE hTileME hInvE _
                  fun okT stT sbT mT hPtT hWfT hmT hplT hspT hcurT hPhiT hBetaT _ _ hPostT => ?_)
              have hmT' : (L0C1ProbMem probPtr ps pb ⋆ L0C1StateMem stPtr stT sbT ⋆
                  L0C1PsdOptMem psdPtr psdE psdbE ⋆ R) mT := by dsimp only [RpsdE] at hmT; fperm hmT
              cases okT
              · sym => fsteps; tactic =>
                  exact hFailOut stT sbT psdE psdbE mT hPtT hWfT hPsdPtE
                    (fun hne => (hPsdInvE hne).2.2.1) hmT'
              obtain ⟨htc0, hlcE, hCnT, hInvT⟩ := hPostT rfl
              sym => fsteps; tactic =>
                exact ⟨stT, sbT, hPtT, hWfT, hmT', hplT, hPhiT, hBetaT, hspT, htc0, hcurT,
                  hlcE.symm ▸ hlcTc, hCnT, hInvT⟩
          · tactic =>
              have htc0 : stE.tileCnt = 0#64 := BitVec.eq_of_toNat_eq (by
                have hng : ¬((0#64 : BitVec 64).toNat < stE.tileCnt.toNat) := by assumption
                change ¬(0 < stE.tileCnt.toNat) at hng; exact Nat.eq_zero_of_not_pos hng)
              have htlNil : tileE = [] :=
                List.eq_nil_of_length_eq_zero (by rw [hTileME.2.1, htc0]; rfl)
              rw [htlNil] at hInvE
              exact ⟨stE1, sbE, hPtE1, hWfE, hmE1, rfl, rfl, rfl, rfl, htc0, rfl,
                Nat.le_trans (Nat.le_add_right _ _) hlcTc, hCnE, hInvE⟩
    · -- `tag == 19 || tag == 20 || tag == 21`, or unknown tag!
      ftactic =>
        refine wp_join_same (ts := [])
          (fun () => tagBV = 19#64 ∨ tagBV = 20#64 ∨ tagBV = 21#64)
          (fun _ () _ => ?_)
          (fun Jpr hJpr => ?_)
        · -- `tag ∈ {19, 20, 21}`: flush tile, `l0c1_psd_fill_cj`, then `replay_psd_eval_tail_wp`!
          refine wp_join_group (ts := [])
            (fun () mA =>
              ∃ (stA : BwenL0C1StateStruct) (sbA : L0C1Bufs),
                L0C1PtEq stA st0 ∧ L0C1BufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sbA ∧
                (L0C1ProbMem probPtr ps pb ⋆ L0C1StateMem stPtr stA sbA ⋆
                  L0C1PsdOptMem psdPtr psdE psdbE ⋆ R) mA ∧
                stA.poolLen = stE.poolLen ∧ sbA.poolPHiWs = sbE.poolPHiWs ∧
                sbA.poolBetaWs = sbE.poolBetaWs ∧
                stA.sp = stE.sp ∧ stA.tileCnt = 0#64 ∧ stA.curPos = stE1.curPos ∧
                stA.leavesChecked.toNat ≤ evBV.toNat ∧
                ColNormCacheOk P pb sbA.colNormHiWs sbA.colNormOkBs ∧
                L0C1PoolInv P (fun k => f64ValRat (lam0Ws.getD k.val 0#64)) st0.flags
                  st0.cardK.toNat (f64ValRat st0.deltaMin)
                  (fun k => if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0)
                  st0.poolM.toNat (decodePool P.p sbA.poolPHiWs sbA.poolBetaWs stA.poolLen.toNat)
                  (f64ValRat tolBit)
                  (decodeL0C1Stack P.p st0.stride.toNat sbA.stackAssignBs sbA.stackMmWs
                    stA.sp.toNat) [] (l0c1FrontierExtra P.n P.p certWs))
            (fun _ () mA ⟨stA, sbA, hPtA, hWfA, hmA, hplA, hPhiA, hBetaA, hspA0, htc0, hcurA,
              hlcA, hCnA, hInvA⟩ => by
              refine head_wp_call
                (vs := (probPtr, certWPtr, clenW, tagBV, stPtr, psdPtr, ())) rfl
                (hPsdFillCj _ mA _ X
                  ⟨ps, pb, P, (fun k => f64ValRat (lam0Ws.getD k.val 0#64)), certWs,
                    stA, sbA, psdE, psdbE, R, hmA, hCertRo, hVal,
                    hclenEq, hclen58, hcurA ▸ hcur1Le,
                    pt_poolM hPtA ▸ pt_maxDepth hPtA ▸ hWfA,
                    pt_stride hPtA ▸ hStrEq,
                    pt_poolM hPtA ▸ hM1, pt_poolM hPtA ▸ hMM,
                    by rw [pt_maxDepth hPtA, hspA0]; exact hspE,
                    pt_maxDepth hPtA ▸ hmdLe,
                    fun hne => ⟨hCapE ▸ (hPsdInvE hne).1, hCapE ▸ (hPsdInvE hne).2.1,
                      hCapE ▸ (hPsdInvE hne).2.2.1, by rw [hspA0]; exact (hPsdInvE hne).2.2.2⟩,
                    fun okF stF sbF psdF psdbF mF hPtF hplF hspF htcF hcpF hlcF _
                      hPhiF hBetaF hCnHF hCnOF hSaF hSmF _ _ _ _ _ _ _ hWfF
                      hPsdPtF _ _ _ _ _ hPsdWfF hmF hPostF => ?_⟩)
              have hPtF0 := l0c1PtEq_trans hPtF hPtA
              have hPsdPtF0 := l0c1PsdPtEq_trans hPsdPtF hPsdPtE
              have hWfF0 : L0C1BufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sbF := by
                rwa [pt_poolM hPtA, pt_maxDepth hPtA] at hWfF
              have hpsdbWfF0 : psdPtr ≠ 0#64 → L0C1PsdBufsWf psd0.mCap.toNat psdbF := by
                intro hne; have h := (hPsdWfF hne).1; rwa [hCapE] at h
              cases okF
              · sym => fsteps; tactic =>
                  exact hFailOut stF sbF psdF psdbF mF hPtF0 hWfF0 hPsdPtF0 hpsdbWfF0 hmF
              obtain ⟨hPsdNe, hHasPsdA, hspA1, hplAM, _, _, hNextLt, hNextLe, hScrFix,
                hf0, hf2, hnn2, hCbF⟩ := hPostF rfl
              have hHasPsd0 : l0c1HasNodePsd st0.flags = true := by
                rwa [pt_flags hPtA] at hHasPsdA
              have hNoDefer := (hPsdFlagHyp hHasPsd0).1
              obtain ⟨hmCapCases, hmCapLe⟩ := (hPsdFlagHyp hHasPsd0).2 hPsdNe
              refine head_wp_jnz rfl (fun _ => ?_) (fun h => nomatch h)
              fsplit_wp (replay_psd_eval_tail_wp hEvalCj hApplyScr hFinishPrune
                hRo hDualRo hVal hPp hpM hlam0L hcompL hclenEq hclen58 htolF htolNN hStrEq
                hKLe hM1 hMM hmdLe hValid hlam0Fin hevLt
                (by rw [hcpF, hcurA]; exact hev1Cur) (by rw [hlcF]; exact hlcA)
                hPtF0 hWfF0 (by rw [hCnHF, hCnOF]; exact hCnA)
                (by rw [hplF, hplA, hPhiF, hPhiA, hBetaF, hBetaA]; exact hPoolFinE)
                (by rw [hplF, hPhiF, hBetaF, hspF, hSaF, hSmF]; exact hInvA)
                (by rw [htcF]; exact htc0) (by rw [hspF, hspA0]; exact hspE)
                (by rw [hplF, hplAM, pt_poolM hPtA]) (by rw [hspF]; exact hspA1)
                hPsdNe hPsdPtF0 hmCapCases hmCapLe (hpsdbWfF0 hPsdNe)
                (by rw [hspF]; exact (hPsdWfF hPsdNe).2)
                (by rw [hcpF]; exact hNextLt) hNextLe hScrFix hf0 hf2 hnn2
                (by rw [pt_stride hPtA, ← hSaF, ← hSmF, ← hspF] at hCbF; exact hCbF)
                hmF
                (fun b st' sb' psd' m' h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16
                  h17 h18 h19 =>
                  hJ18 (b, ()) m' (hOkOut b st' sb' psd' psdbF m' h1 h2
                    (h3.trans (hplF.trans hplA)) (h4.trans (hPhiF.trans hPhiA))
                    (h5.trans (hBetaF.trans hBetaA)) h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16
                    (fun hdf => by rw [hNoDefer] at hdf; cases hdf) h17 h18 h19))
                (fun st' sb' psd' m' h1 h2 h3 h4 =>
                  hFailOut st' sb' psd' psdbF m' h1 h2 h3 (fun _ => hpsdbWfF0 hPsdNe) h4)))
            (fun Jfl hJfl => ?_)
          sym =>
            fsteps_nogrp
            · ftactic =>
                clear hmE1U
                refine head_wp_call (vs := (probPtr, lam0Ptr, compPtr, stPtr, tolBit, ())) rfl
                  (replay_call_flush hCheckTile hDualRoE hVal hlam0L hcompL htolF htolNN hStrEq
                    hKLe hM1 hMM hCs hValid hlam0Fin hPtE1 hWfE
                    (by dsimp only [RpsdE]; fperm hmE1) hplE
                    (n_le_lt58_lt60 hlcTc hevCur hcurLt hclen58) hCnE hTileME hInvE _
                    fun okT stT sbT mT hPtT hWfT hmT hplT hspT hcurT hPhiT hBetaT _ _
                      hPostT => ?_)
                have hmT' : (L0C1ProbMem probPtr ps pb ⋆ L0C1StateMem stPtr stT sbT ⋆
                    L0C1PsdOptMem psdPtr psdE psdbE ⋆ R) mT := by
                  dsimp only [RpsdE] at hmT; fperm hmT
                cases okT
                · sym => fsteps; tactic =>
                    exact hFailOut stT sbT psdE psdbE mT hPtT hWfT hPsdPtE
                      (fun hne => (hPsdInvE hne).2.2.1) hmT'
                obtain ⟨htc0, hlcE, hCnT, hInvT⟩ := hPostT rfl
                sym => fsteps; tactic =>
                  exact ⟨stT, sbT, hPtT, hWfT, hmT', hplT, hPhiT, hBetaT, hspT, htc0, hcurT,
                    hlcE.symm ▸ hlcTc, hCnT, hInvT⟩
            · tactic =>
                have htc0 : stE.tileCnt = 0#64 := BitVec.eq_of_toNat_eq (by
                  have hng : ¬((0#64 : BitVec 64).toNat < stE.tileCnt.toNat) := by assumption
                  change ¬(0 < stE.tileCnt.toNat) at hng; exact Nat.eq_zero_of_not_pos hng)
                have htlNil : tileE = [] :=
                  List.eq_nil_of_length_eq_zero (by rw [hTileME.2.1, htc0]; rfl)
                rw [htlNil] at hInvE
                exact ⟨stE1, sbE, hPtE1, hWfE, hmE1, rfl, rfl, rfl, rfl, htc0, rfl,
                  Nat.le_trans (Nat.le_add_right _ _) hlcTc, hCnE, hInvE⟩
        · sym =>
            fsteps_nogrp
            · tactic => exact Or.inl (by assumption)
            · tactic => exact Or.inr (Or.inl (by assumption))
            · tactic => exact Or.inr (Or.inr (by assumption))
            · -- Unknown tag: `err_code = 8; return false;`
              tactic =>
                rename_i mFail hmFail0
                have hmFail : (L0C1ProbMem probPtr ps pb ⋆
                    L0C1StateMem stPtr { stE1 with cert := { stE1.cert with err_code := 8#64 } }
                      sbE ⋆ RpsdE) mFail :=
                  replay_packSt stE1 sbE 8#64 stE1.sp stE1.tileCnt stE1.curPos
                    sbE.stackAssignBs sbE.stackMmWs mFail (by fperm hmFail0)
                exact hFailOut { stE1 with cert := { stE1.cert with err_code := 8#64 } } sbE
                  psdE psdbE mFail hPtE1 hWfE hPsdPtE (fun hne => (hPsdInvE hne).2.2.1)
                  (by dsimp only [RpsdE] at hmFail; fperm hmFail)

end

#assert_std3 l0c1PsdPtr_no_psd
#assert_std3 l0c1PsdPtr_yes_obbt
#assert_std3 l0c1PsdPtr_no_obbt
#assert_std3 replay_pop_scope_wp
#assert_std3 replay_tags18to21_wp

end LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.DepthPsdReplay
