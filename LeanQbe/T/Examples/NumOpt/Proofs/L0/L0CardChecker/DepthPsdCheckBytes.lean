/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.Specs
public import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.DepthPsdSpecs
public import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.CheckBytesHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.FrameHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.MathHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.ObbtHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Card.PathEntryHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.CheckerHelpers
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalcExt.SubExpr
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.L0CardChecker.DepthPsdCheckBytes`: `DepthPSD` Workspace & Tail WPs (`<= std3`)

Modular `bwen_l0_card_check_bytes` sub-proofs for `L0C1_FLAG_NODE_PSD` (`bit 6 = 64`):
- `cbLowerHalf`, `sPsdInit`, `cbAfterCsSub` AST slices
- `cbRtailFixed` / `cbRtailAny` flexible tail-bytes packing wrapper over `cb_obbt_mk_pack_{yes,no}`
- `cb_psd_init_wp`: verifies `if (has_node_psd) { l0c1_psd_init(...); }` and builds teardown closure
- `cb_after_cs_wp` + `cb_after_replay_wp`: threads `L0C1PsdOptMem` through `l0c1_replay_stream`
  and rejoins `L0C1PsdMem` back into `bytes` on both failure and success paths.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true
set_option framecalc.normIdx true

namespace LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.DepthPsdCheckBytes

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext FC.Head LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Src.L0CardChecker
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.PathEntryHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.Specs
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.DepthPsdSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.FrameHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.CheckBytesHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.MathHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.ObbtHelpers
open LeanQbe.T.Examples.GrindCheckers.Common
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind

/-! ## 1. Lower-Half AST Slices for `bwen_l0_card_check_bytes` -/

public section

c0_subexpr! cbLowerHalf from bwen_l0_card_check_bytes_body at
  [to_jnz 3, jnzF,
   to_group 1, body 0, to_group 1, body 0, to_group 1, body 0, to_group 1, body 0,
   to_group 1, body 0, to_group 1, body 0, to_group 1, body 0, to_group 1, body 0,
   to_jnz 6, jnzF,
   to_group 1, entry, to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzT, to_jnz 1, jnzT, to_jnz 1,
     jnzF,
   to_group 1, body 0,
   to_group 1, body 0,
   after_call "l0c1_work_bytes",
   to_group 1, entry, to_jnz 1, jnzF, to_jnz 1, jnzF,
   to_group 1, body 0,
   to_group 1, body 0, to_jnz 1, jnzF,
   to_group 1, body 0, to_jnz 1, jnzF,
   after_call "l0c1_parse_prob_bytes", to_jnz 1, jnzT,
   to_group 1, body 0,
   after_call "l0c1_validate_prob", to_jnz 1, jnzT]

c0_subexpr_slice! sPsdInit from cbLowerHalf at [to_group 1, body 0]
  cut [k at [to_group 1, body 0]]

c0_subexpr! cbAfterCsSub from cbLowerHalf at
  [to_group 1, body 0, to_group 1, body 0,
   after_call "f64_mul_hi", after_call "f64_sub_lo",
   to_group 1, entry, to_jnz 1, jnzT, to_jnz 1, jnzT,
   after_call "f64_div_hi", after_call "f64_mul_hi", after_call "f64_div_hi",
   to_group 1, entry, to_jnz 1, jnzT, to_jnz 1, jnzT,
   to_loop 1]

end

private c0_subexpr_slice! cbAfterCsSlice from cbAfterCsSub at []
  cut [k_rep at [body 0, to_jnz 1, jnzF,
    after_call "l0c1_replay_stream", to_jnz 1, jnzT,
    after_call "l0c1_certify_unseen_x", to_jnz 1, jnzT]]

private c0_subexpr! cbAfterReplaySub from cbAfterCsSub at
  [body 0, to_jnz 1, jnzF,
   after_call "l0c1_replay_stream", to_jnz 1, jnzT,
   after_call "l0c1_certify_unseen_x", to_jnz 1, jnzT]

/-! ## 2. Flexible Workspace-Tail Packing Wrapper -/

private theorem nat_bwenAlign8_ub {p B : Nat} (hp : p ≤ B) : bwenAlign8 p ≤ B + 7 :=
  Nat.le_trans (Nat.div_mul_le_self (p + 7) 8) (Nat.add_le_add_right hp 7)

private theorem nat_bwenAlign8_le (p : Nat) : p ≤ bwenAlign8 p := by
  unfold bwenAlign8
  have h1 := Nat.div_add_mod (p + 7) 8
  have h2 : (p + 7) % 8 ≤ 7 := Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
  rw [Nat.mul_comm] at h1; omega

private theorem sep_pull_ex_and_r {α : Type} {A : Mem 64 → Prop} {P : α → Prop}
    {F : α → Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ fun m0 => ∃ x, P x ∧ F x m0) m) :
    ∃ x, P x ∧ (A ⋆ F x) m := by
  rcases sep_iff.mp h with ⟨m1, m2, rfl, hd, h1, ⟨x, hpx, h2⟩⟩
  exact ⟨x, hpx, sep_iff.mpr ⟨m1, m2, rfl, hd, h1, h2⟩⟩

private theorem mCap_cases_of_layout {tailPtr : BitVec 64} {n p : Nat}
    {ps : BwenL0C1PsdStateStruct} (hlay : L0C1PsdLayout tailPtr n p ps) :
    ps.mCap.toNat = 0 ∨ 2 ≤ ps.mCap.toNat := by
  have hmcLe : l0c1PsdMc n p ≤ 512 := l0c1PsdMc_le_max n p
  unfold L0C1PsdLayout at hlay; dsimp only at hlay
  by_cases hlt : l0c1PsdMc n p < 2
  · simp only [hlt, ↓reduceIte] at hlay; left; rw [hlay.1]; rfl
  · simp only [hlt, ↓reduceIte] at hlay; right
    rw [hlay.1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega

public section

@[expose] def cbPsdBasePtr (workPtr flagsBit : BitVec 64) (n p : Nat) : BitVec 64 :=
  let L := mkCbOffs n p (l0c1PoolM flagsBit) (l0c1MaxDepth flagsBit)
  if l0c1HasObbt flagsBit then
    workPtr + BitVec.ofNat 64 L.o18 + BitVec.ofNat 64 (8 * p)
  else
    workPtr + BitVec.ofNat 64 L.o18

@[expose] def cbRtailFixed (probPtr workPtr flagsBit : BitVec 64) (n p : Nat)
    (pws : List (BitVec 64)) (psP : BwenL0C1ProbStruct) (pbP : L0C1ProbBufs)
    (R : Mem 64 → Prop) (remBs : List UInt8) : Mem 64 → Prop :=
  let base := cbPsdBasePtr workPtr flagsBit n p
  if l0c1HasObbt flagsBit then
    array64 psP.pHi pbP.hiWs ⋆ array64 probPtr (pws.take 8) ⋆ bytes base remBs ⋆ R
  else
    array64 probPtr (pws.take 8) ⋆ bytes base remBs ⋆ R

@[expose] def cbRtailAny (probPtr workPtr flagsBit : BitVec 64) (n p remLen : Nat)
    (pws : List (BitVec 64)) (psP : BwenL0C1ProbStruct) (pbP : L0C1ProbBufs)
    (R : Mem 64 → Prop) : Mem 64 → Prop :=
  fun m => ∃ remBs : List UInt8, remBs.length = remLen ∧
    cbRtailFixed probPtr workPtr flagsBit n p pws psP pbP R remBs m

theorem cb_mk_pack_rtail_any {Q : Post [i64]}
    {probPtr certPtr workPtr flagsBit ph2 ph3 : BitVec 64}
    {pb cb wb tailBs : List UInt8} {pws cws : List (BitVec 64)}
    {psP psEff : BwenL0C1ProbStruct} {pbP : L0C1ProbBufs} {P : UnifiedProb}
    {sb0 : L0C1Bufs} {R Rtail : Mem 64 → Prop}
    (hwb60 : wb.length < 2 ^ 60)
    (htailLen : (mkCbOffs ph2.toNat ph3.toNat (l0c1PoolM flagsBit) (l0c1MaxDepth flagsBit)).o18 +
      tailBs.length = wb.length)
    (htailObbt : l0c1HasObbt flagsBit = true → 8 * ph3.toNat ≤ tailBs.length)
    (hpsEff :
      let pHiEff := workPtr + BitVec.ofNat 64
        (mkCbOffs ph2.toNat ph3.toNat (l0c1PoolM flagsBit) (l0c1MaxDepth flagsBit)).o18
      psEff = if l0c1HasObbt flagsBit then ({ psP with pHi := pHiEff }) else psP)
    (hPp : P.p = ph3.toNat)
    (hLayout : ParsedL0C1ProbLayout probPtr pws psP pbP)
    (hValP : ValidatedL0C1Prob psP pbP P)
    (hpwsB : bytes64 pws = pb) (hCertArr : bytes certPtr cb = array64 certPtr cws)
    (hProbSpEq :
      (bytes probPtr (bytes64 pws) ⋆ BwenL0C1ProbMem (workPtr + BitVec.ofNat 64 (64 +
        l0c1PoolM flagsBit * 8 + l0c1PoolM flagsBit * ph3.toNat * 8)) psP) =
      (L0C1ProbMem (workPtr + BitVec.ofNat 64 (64 + l0c1PoolM flagsBit * 8 + l0c1PoolM flagsBit *
        ph3.toNat * 8)) psP pbP ⋆ array64 probPtr (pws.take 8)))
    (hsb0Wf : L0C1BufsWf ph2.toNat ph3.toNat (l0c1PoolM flagsBit) (l0c1MaxDepth flagsBit) sb0)
    (hWorkRejoin : ∀ (hdrW probW stW : List (BitVec 64)) (sb : L0C1Bufs) (tailBs' : List UInt8),
      hdrW.length = 8 → probW.length = 10 → stW.length = 39 →
      L0C1BufsWf ph2.toNat ph3.toNat (l0c1PoolM flagsBit) (l0c1MaxDepth flagsBit) sb →
      tailBs'.length = tailBs.length →
      ∃ wb' : List UInt8, wb'.length = wb.length ∧
        bytes64 hdrW = wb'.take 64 ∧
        bytes64 sb.poolPHiWs = (wb'.drop 64).take (8 * l0c1PoolM flagsBit) ∧
        bytes64 sb.poolBetaWs = (wb'.drop (64 + 8 * l0c1PoolM flagsBit)).take (8 *
          (l0c1PoolM flagsBit * ph3.toNat)) ∧
        (let L := mkCbOffs ph2.toNat ph3.toNat (l0c1PoolM flagsBit) (l0c1MaxDepth flagsBit)
         array64 workPtr hdrW ⋆ array64 (workPtr + BitVec.ofNat 64 L.o0) sb.poolPHiWs ⋆
         array64 (workPtr + BitVec.ofNat 64 L.o1) sb.poolBetaWs ⋆
           array64 (workPtr + BitVec.ofNat 64 L.o2) probW ⋆
         array64 (workPtr + BitVec.ofNat 64 L.o3) stW ⋆
           array64 (workPtr + BitVec.ofNat 64 L.o4) sb.w2nWs ⋆
         array64 (workPtr + BitVec.ofNat 64 L.o5) sb.colNormHiWs ⋆
           array (t := i8) (workPtr + BitVec.ofNat 64 L.o6) sb.colNormOkBs ⋆
         array (t := i8) (workPtr + BitVec.ofNat 64 L.o7) sb.stackAssignBs ⋆
           array64 (workPtr + BitVec.ofNat 64 L.o8) sb.stackMmWs ⋆
         array (t := i8) (workPtr + BitVec.ofNat 64 L.o9) sb.tileAssignBs ⋆
           array64 (workPtr + BitVec.ofNat 64 L.o10) sb.tileThetaWs ⋆
         array64 (workPtr + BitVec.ofNat 64 L.o11) sb.tileF64Ws ⋆
           array64 (workPtr + BitVec.ofNat 64 L.o12) sb.tileU64Ws ⋆
         array64 (workPtr + BitVec.ofNat 64 L.o13) sb.tileClGWs ⋆
           array64 (workPtr + BitVec.ofNat 64 L.o14) sb.tileMpMaxWs ⋆
         array64 (workPtr + BitVec.ofNat 64 L.o15) sb.tileMpCntWs ⋆
           array64 (workPtr + BitVec.ofNat 64 L.o16) sb.cjWs ⋆
         array64 (workPtr + BitVec.ofNat 64 L.o17) sb.tmpBetaWs ⋆
           bytes (workPtr + BitVec.ofNat 64 L.o18) tailBs') =
        bytes workPtr wb')
    (hQ : ∀ (rc : BitVec 64) (wOut : List UInt8) (m' : Mem 64),
      wOut.length = wb.length → (rc = 0#64 ∨ rc = 1#64) →
      (bytes probPtr pb ⋆ bytes certPtr cb ⋆ bytes workPtr wOut ⋆ R) m' →
      (rc = 1#64 → BwenL0CardCheckerBytesWitness pb cb wOut) → Q (rc, ()) m')
    (hToAny : ∀ m0, Rtail m0 →
      cbRtailAny probPtr workPtr flagsBit ph2.toNat ph3.toNat
        (tailBs.length - if l0c1HasObbt flagsBit then 8 * ph3.toNat else 0) pws psP pbP R m0) :
    let L := mkCbOffs ph2.toNat ph3.toNat (l0c1PoolM flagsBit) (l0c1MaxDepth flagsBit)
    (∀ (ows stW' : List (BitVec 64)) (m' : Mem 64), ows.length = 8 → stW'.length = 39 →
      (array64 workPtr ows ⋆ array64 (workPtr + BitVec.ofNat 64 L.o3) stW' ⋆
        array (t := i8) (workPtr + BitVec.ofNat 64 L.o6) sb0.colNormOkBs ⋆
        cbBufsEffSh certPtr workPtr L.o0 L.o1 L.o2 L.o4 L.o5 L.o7 L.o8 L.o9 L.o10 L.o11
          L.o12 L.o13 L.o14 L.o15 L.o16 L.o17 psEff pbP cws sb0 Rtail) m' → Q (0#64, ()) m') ∧
    CbPackPred probPtr certPtr workPtr flagsBit ph2 ph3 pb cb wb cws psEff pbP R Rtail := by
  intro L
  have hFixed : ∀ (remBs : List UInt8),
      remBs.length = tailBs.length - (if l0c1HasObbt flagsBit then 8 * ph3.toNat else 0) →
      let Rt := cbRtailFixed probPtr workPtr flagsBit ph2.toNat ph3.toNat pws psP pbP R remBs
      (∀ (ows stW' : List (BitVec 64)) (m' : Mem 64), ows.length = 8 → stW'.length = 39 →
        (array64 workPtr ows ⋆ array64 (workPtr + BitVec.ofNat 64 L.o3) stW' ⋆
          array (t := i8) (workPtr + BitVec.ofNat 64 L.o6) sb0.colNormOkBs ⋆
          cbBufsEffSh certPtr workPtr L.o0 L.o1 L.o2 L.o4 L.o5 L.o7 L.o8 L.o9 L.o10 L.o11
            L.o12 L.o13 L.o14 L.o15 L.o16 L.o17 psEff pbP cws sb0 Rt) m' → Q (0#64, ()) m') ∧
      CbPackPred probPtr certPtr workPtr flagsBit ph2 ph3 pb cb wb cws psEff pbP R Rt := by
    intro remBs hremL
    by_cases hob : l0c1HasObbt flagsBit = true
    · have hGe := htailObbt hob
      let tMod : List UInt8 := List.replicate (8 * ph3.toNat) (0 : UInt8) ++ remBs
      have htModL : tMod.length = tailBs.length := by
        dsimp only [tMod]; rw [List.length_append, List.length_replicate, hremL, ite_eq_left hob]
        exact Nat.add_sub_of_le hGe
      have htModDrop : tMod.drop (8 * ph3.toNat) = remBs :=
        List.drop_left' List.length_replicate
      have hRes := cb_obbt_mk_pack_yes (Q := Q) (tailBs := tMod) hwb60
        (by rw [htModL]; exact htailLen) (by rw [htModL]; exact hGe)
        hPp hLayout hValP hpwsB hCertArr hsb0Wf
        (fun hdrW probW stW sb tb' h1 h2 h3 h4 h5 =>
          hWorkRejoin hdrW probW stW sb tb' h1 h2 h3 h4 (h5.trans htModL))
        hQ
      dsimp only at hRes hpsEff ⊢
      have hpsEq : psEff = { psP with pHi := workPtr + BitVec.ofNat 64 L.o18 } := by
        rw [hpsEff, ite_eq_left hob]
      have hRtEq : cbRtailFixed probPtr workPtr flagsBit ph2.toNat ph3.toNat pws psP pbP R remBs =
          (array64 psP.pHi pbP.hiWs ⋆ array64 probPtr (pws.take 8) ⋆
            bytes (workPtr + BitVec.ofNat 64 L.o18 + BitVec.ofNat 64 (8 * ph3.toNat))
              (tMod.drop (8 * ph3.toNat)) ⋆ R) := by
        unfold cbRtailFixed cbPsdBasePtr; simp only [hob, ↓reduceIte, htModDrop]; rfl
      rw [hpsEq, hRtEq]; exact hRes
    · have hobF : l0c1HasObbt flagsBit = false := Bool.eq_false_iff.mpr hob
      have hremL' : remBs.length = tailBs.length := by
        rw [ite_eq_right hob, Nat.sub_zero] at hremL; exact hremL
      have hRes := cb_obbt_mk_pack_no (Q := Q) (tailBs := remBs) hobF hpwsB hCertArr
        hProbSpEq hsb0Wf
        (fun hdrW probW stW sb tb' h1 h2 h3 h4 h5 =>
          hWorkRejoin hdrW probW stW sb tb' h1 h2 h3 h4 (h5.trans hremL'))
        hQ
      dsimp only at hRes hpsEff ⊢
      have hpsEq : psEff = psP := by rw [hpsEff, ite_eq_right hob]
      have hRtEq : cbRtailFixed probPtr workPtr flagsBit ph2.toNat ph3.toNat pws psP pbP R remBs =
          (array64 probPtr (pws.take 8) ⋆ bytes (workPtr + BitVec.ofNat 64 L.o18) remBs ⋆ R) := by
        unfold cbRtailFixed cbPsdBasePtr; simp only [hobF, Bool.false_eq_true, ↓reduceIte]; rfl
      rw [hpsEq, hRtEq]; exact hRes
  refine ⟨?_, ?_⟩
  · intro ows stW' m' howL hstL hm'
    unfold cbBufsEffSh Shield at hm'
    have hmAssoc : (((array64 workPtr ows ⋆ array64 (workPtr + BitVec.ofNat 64 L.o3) stW' ⋆
        array (t := i8) (workPtr + BitVec.ofNat 64 L.o6) sb0.colNormOkBs) ⋆
        (L0C1ProbMem (workPtr + BitVec.ofNat 64 L.o2) psEff pbP ⋆ array64 certPtr cws ⋆
         array64 (workPtr + BitVec.ofNat 64 L.o0) sb0.poolPHiWs ⋆
         array64 (workPtr + BitVec.ofNat 64 L.o1) sb0.poolBetaWs ⋆
         array64 (workPtr + BitVec.ofNat 64 L.o4) sb0.w2nWs ⋆
         array64 (workPtr + BitVec.ofNat 64 L.o5) sb0.colNormHiWs ⋆
         array (t := i8) (workPtr + BitVec.ofNat 64 L.o7) sb0.stackAssignBs ⋆
         array64 (workPtr + BitVec.ofNat 64 L.o8) sb0.stackMmWs ⋆
         array (t := i8) (workPtr + BitVec.ofNat 64 L.o9) sb0.tileAssignBs ⋆
         array64 (workPtr + BitVec.ofNat 64 L.o10) sb0.tileThetaWs ⋆
         array64 (workPtr + BitVec.ofNat 64 L.o11) sb0.tileF64Ws ⋆
         array64 (workPtr + BitVec.ofNat 64 L.o12) sb0.tileU64Ws ⋆
         array64 (workPtr + BitVec.ofNat 64 L.o13) sb0.tileClGWs ⋆
         array64 (workPtr + BitVec.ofNat 64 L.o14) sb0.tileMpMaxWs ⋆
         array64 (workPtr + BitVec.ofNat 64 L.o15) sb0.tileMpCntWs ⋆
         array64 (workPtr + BitVec.ofNat 64 L.o16) sb0.cjWs ⋆
         array64 (workPtr + BitVec.ofNat 64 L.o17) sb0.tmpBetaWs)) ⋆ Rtail) m' := by
      fperm hm'
    have hmAny := sep_mono_r hToAny hmAssoc
    obtain ⟨remBs, hremL, hmF⟩ := sep_pull_ex_and_r hmAny
    refine (hFixed remBs hremL).1 ows stW' m' howL hstL ?_
    unfold cbBufsEffSh Shield; fperm hmF
  · intro ows pbR stR sbR mF how h0 h1 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17
      hx hy hlp hln hrho hlo hhiL hnoOb hWf hmF
    have hmAny := sep_mono_r hToAny hmF
    obtain ⟨remBs, hremL, hmFixed⟩ := sep_pull_ex_and_r hmAny
    exact (hFixed remBs hremL).2 ows pbR stR sbR mF how
      h0 h1 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17
      hx hy hlp hln hrho hlo hhiL hnoOb hWf hmFixed

/-! ## 3. `cb_psd_init_wp`: Optional `l0c1_psd_init` Workspace Carving & Teardown Closure -/

private def dummyPsdState : BwenL0C1PsdStateStruct :=
  { mCap := 0#64, pCols := 0#64, pL := 0#64, pLNormHi := 0#64, pRhoEff := 0#64,
    pRowErr := 0#64, pXtyLo := 0#64, pXtyHi := 0#64, pEtaBuf := 0#64,
    active := 0#64, ownerSp := 0#64, m := 0#64, y2Ok := 0#64, y2Lo := 0#64,
    fixOff := 0#64, nFix := 0#64, nextPos := 0#64, pad0 := 0#64 }

private def dummyPsdBufs : L0C1PsdBufs :=
  { colsUs := [], colsPadBs := [], lWs := [], lNormHiWs := [], rhoEffWs := [],
    rowErrWs := [], xtyLoWs := [], xtyHiWs := [], etaBufWs := [] }

private theorem cbPsdBasePtr_arith {workPtr flagsBit ph2 ph3 : BitVec 64}
    (ho18Lt : (mkCbOffs ph2.toNat ph3.toNat (l0c1PoolM flagsBit) (l0c1MaxDepth flagsBit)).o18 <
      2 ^ 60)
    (hpM : ph3.toNat ≤ l0c1MaxP) :
    let L := mkCbOffs ph2.toNat ph3.toNat (l0c1PoolM flagsBit) (l0c1MaxDepth flagsBit)
    let base := cbPsdBasePtr workPtr flagsBit ph2.toNat ph3.toNat
    (((workPtr + BitVec.ofNat 64 L.o17) + ph3 * 8#64) +
      (if l0c1HasObbt flagsBit then ph3 else 0#64) * 8#64 = base) ∧
    (l0c1HasNodePsd flagsBit = true →
      l0c1PsdPtr ph3.toNat flagsBit (workPtr + BitVec.ofNat 64 L.o17) = base) := by
  intro L base
  have hp16k : ph3.toNat ≤ 16384 := hpM
  have ho17d : L.o17 + 8 * ph3.toNat = L.o18 := by
    rw [Nat.mul_comm 8 ph3.toNat]; rfl
  have ho17Lt : L.o17 + 8 * ph3.toNat < 2 ^ 60 := ho17d ▸ ho18Lt
  rw [BitVec.add_assoc (workPtr + BitVec.ofNat 64 L.o17), ← BitVec.add_mul]
  by_cases hob : l0c1HasObbt flagsBit = true
  · have hmul : (ph3 + ph3) * 8#64 = BitVec.ofNat 64 (8 * (ph3.toNat + ph3.toNat)) := by
      apply BitVec.eq_of_toNat_eq
      have h8 : 8 % 2 ^ 64 = 8 := rfl
      rw [BitVec.toNat_mul, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, h8,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega), Nat.mul_comm]
    have hBaseEq : (workPtr + BitVec.ofNat 64 L.o17) +
        BitVec.ofNat 64 (8 * (ph3.toNat + ph3.toNat)) = base := by
      dsimp only [base, cbPsdBasePtr]; simp only [hob, ↓reduceIte]
      have hSplit : BitVec.ofNat 64 (8 * (ph3.toNat + ph3.toNat)) =
          BitVec.ofNat 64 (8 * ph3.toNat) + BitVec.ofNat 64 (8 * ph3.toNat) := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_ofNat, BitVec.toNat_add]
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt (by omega), Nat.mul_add]
      rw [hSplit, ← BitVec.add_assoc,
        bv64_add_ofNat_assoc workPtr L.o17 (8 * ph3.toNat) ho17Lt, ho17d]
    refine ⟨?_, fun hpsd => ?_⟩
    · simp only [hob, ↓reduceIte, hmul, hBaseEq]
    · unfold l0c1PsdPtr; simp only [hpsd, hob, ↓reduceIte, hBaseEq]
  · have hobF : l0c1HasObbt flagsBit = false := Bool.eq_false_iff.mpr hob
    have hmul : (ph3 + 0#64) * 8#64 = BitVec.ofNat 64 (8 * ph3.toNat) := by
      rw [BitVec.add_zero]; apply BitVec.eq_of_toNat_eq
      have h8 : 8 % 2 ^ 64 = 8 := rfl
      rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat, h8,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mul_comm]
    have hBaseEq : (workPtr + BitVec.ofNat 64 L.o17) + BitVec.ofNat 64 (8 * ph3.toNat) = base := by
      dsimp only [base, cbPsdBasePtr]; simp only [hobF, Bool.false_eq_true, ↓reduceIte]
      rw [bv64_add_ofNat_assoc workPtr L.o17 (8 * ph3.toNat) ho17Lt, ho17d]
    refine ⟨?_, fun hpsd => ?_⟩
    · simp only [hobF, Bool.false_eq_true, ↓reduceIte, hmul, hBaseEq]
    · unfold l0c1PsdPtr; simp only [hpsd, hobF, Bool.false_eq_true, ↓reduceIte, Nat.add_zero,
        hBaseEq]

theorem cb_psd_init_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hPsdInit : Γ.Has "l0c1_psd_init" l0c1PsdInitSpec)
    {probPtr certPtr workPtr flagsBit ph2 ph3 : BitVec 64}
    {hasObbtB hasNodePsdB : Bool}
    {pws cws stW1 : List (BitVec 64)}
    {psP psEff : BwenL0C1ProbStruct} {pbP : L0C1ProbBufs}
    {sb0 : L0C1Bufs} {remBs0 : List UInt8} {R : Mem 64 → Prop} {mA : Mem 64}
    {k : Expr Val Cont [i64]}
    (hHasObbt : hasObbtB = l0c1HasObbt flagsBit)
    (hHasPsd : hasNodePsdB = l0c1HasNodePsd flagsBit)
    (hNoDefer : l0c1HasNodePsd flagsBit = true → l0c1HasShardDefer flagsBit = false)
    (ho18Lt : (mkCbOffs ph2.toNat ph3.toNat (l0c1PoolM flagsBit) (l0c1MaxDepth flagsBit)).o18 <
      2 ^ 60)
    (hpM : ph3.toNat ≤ l0c1MaxP)
    (hRem60 : remBs0.length < 2 ^ 60)
    (hRemPsd : l0c1HasNodePsd flagsBit = true →
      l0c1PsdExtraBytes ph2.toNat ph3.toNat ≤ remBs0.length)
    (hstW1L : stW1.length = 39)
    (hst22 : stW1.getD 22 0#64 = workPtr + BitVec.ofNat 64
      (mkCbOffs ph2.toNat ph3.toNat (l0c1PoolM flagsBit) (l0c1MaxDepth flagsBit)).o17)
    (hmA :
      let L := mkCbOffs ph2.toNat ph3.toNat (l0c1PoolM flagsBit) (l0c1MaxDepth flagsBit)
      (array64 (workPtr + BitVec.ofNat 64 L.o3) stW1 ⋆
        Shield (array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, 7#64, 0#64, 0#64, 0#64] ⋆
          array (t := i8) (workPtr + BitVec.ofNat 64 L.o6) sb0.colNormOkBs ⋆
          cbBufsEffSh certPtr workPtr L.o0 L.o1 L.o2 L.o4 L.o5 L.o7 L.o8 L.o9 L.o10 L.o11
            L.o12 L.o13 L.o14 L.o15 L.o16 L.o17 psEff pbP cws sb0
            (cbRtailFixed probPtr workPtr flagsBit ph2.toNat ph3.toNat pws psP pbP R remBs0))) mA)
    (hk : ∀ (psdInit : BwenL0C1PsdStateStruct) (psdbInit : L0C1PsdBufs)
      (Rrem : Mem 64 → Prop) (mB : Mem 64),
      let L := mkCbOffs ph2.toNat ph3.toNat (l0c1PoolM flagsBit) (l0c1MaxDepth flagsBit)
      let psdPtr := l0c1PsdPtr ph3.toNat flagsBit (workPtr + BitVec.ofNat 64 L.o17)
      let RtailPsd := L0C1PsdOptMem psdPtr psdInit psdbInit ⋆ Rrem
      (l0c1HasNodePsd flagsBit = true →
        l0c1HasShardDefer flagsBit = false ∧
        (psdPtr ≠ 0#64 →
          (psdInit.mCap.toNat = 0 ∨ 2 ≤ psdInit.mCap.toNat) ∧
          psdInit.mCap.toNat ≤ l0c1PsdMc ph2.toNat ph3.toNat ∧
          L0C1PsdBufsWf psdInit.mCap.toNat psdbInit ∧
          ∀ (P0 : UnifiedProb) (sp : Nat), PsdActiveInv P0 psdInit psdbInit sp)) →
      (∀ (psd' : BwenL0C1PsdStateStruct) (psdb' : L0C1PsdBufs) (m0 : Mem 64),
        L0C1PsdPtEq psd' psdInit →
        (psdPtr ≠ 0#64 → L0C1PsdBufsWf psdInit.mCap.toNat psdb') →
        (L0C1PsdOptMem psdPtr psd' psdb' ⋆ Rrem) m0 →
        cbRtailAny probPtr workPtr flagsBit ph2.toNat ph3.toNat remBs0.length pws psP pbP R m0) →
      (∀ m0, RtailPsd m0 →
        cbRtailAny probPtr workPtr flagsBit ph2.toNat ph3.toNat remBs0.length pws psP pbP R m0) →
      (array64 (workPtr + BitVec.ofNat 64 L.o3) stW1 ⋆
        Shield (array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, 7#64, 0#64, 0#64, 0#64] ⋆
          array (t := i8) (workPtr + BitVec.ofNat 64 L.o6) sb0.colNormOkBs ⋆
          cbBufsEffSh certPtr workPtr L.o0 L.o1 L.o2 L.o4 L.o5 L.o7 L.o8 L.o9 L.o10 L.o11
            L.o12 L.o13 L.o14 L.o15 L.o16 L.o17 psEff pbP cws sb0 RtailPsd)) mB →
      wp Γ Q X k mB) :
    let L := mkCbOffs ph2.toNat ph3.toNat (l0c1PoolM flagsBit) (l0c1MaxDepth flagsBit)
    wp Γ Q X (sPsdInit hasObbtB hasNodePsdB ph2 ph3 (workPtr + BitVec.ofNat 64 L.o3) k) mA := by
  let L := mkCbOffs ph2.toNat ph3.toNat (l0c1PoolM flagsBit) (l0c1MaxDepth flagsBit)
  let o3 := L.o3
  let psdPtr := l0c1PsdPtr ph3.toNat flagsBit (workPtr + BitVec.ofNat 64 L.o17)
  let base := cbPsdBasePtr workPtr flagsBit ph2.toNat ph3.toNat
  have hmA0 : (array64 (workPtr + BitVec.ofNat 64 o3) stW1 ⋆
      Shield (array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, 7#64, 0#64, 0#64,
        0#64] ⋆
        array (t := i8) (workPtr + BitVec.ofNat 64 L.o6) sb0.colNormOkBs ⋆
        cbBufsEffSh certPtr workPtr L.o0 L.o1 L.o2 L.o4 L.o5 L.o7 L.o8 L.o9 L.o10 L.o11
          L.o12 L.o13 L.o14 L.o15 L.o16 L.o17 psEff pbP cws sb0
          (cbRtailFixed probPtr workPtr flagsBit ph2.toNat ph3.toNat pws psP pbP R
            remBs0))) mA := hmA
  clear hmA
  change wp Γ Q X (sPsdInit hasObbtB hasNodePsdB ph2 ph3 (workPtr + BitVec.ofNat 64 o3) k) mA
  generalize hstPtr : workPtr + BitVec.ofNat 64 o3 = stPtr at hmA0 ⊢
  unfold sPsdInit
  refine wp_join_group (ts := [])
    (fun () mB =>
      ∃ (psdInit : BwenL0C1PsdStateStruct) (psdbInit : L0C1PsdBufs) (Rrem : Mem 64 → Prop),
        (l0c1HasNodePsd flagsBit = true →
          l0c1HasShardDefer flagsBit = false ∧
          (psdPtr ≠ 0#64 →
            (psdInit.mCap.toNat = 0 ∨ 2 ≤ psdInit.mCap.toNat) ∧
            psdInit.mCap.toNat ≤ l0c1PsdMc ph2.toNat ph3.toNat ∧
            L0C1PsdBufsWf psdInit.mCap.toNat psdbInit ∧
            ∀ (P0 : UnifiedProb) (sp : Nat), PsdActiveInv P0 psdInit psdbInit sp)) ∧
        (∀ (psd' : BwenL0C1PsdStateStruct) (psdb' : L0C1PsdBufs) (m0 : Mem 64),
          L0C1PsdPtEq psd' psdInit →
          (psdPtr ≠ 0#64 → L0C1PsdBufsWf psdInit.mCap.toNat psdb') →
          (L0C1PsdOptMem psdPtr psd' psdb' ⋆ Rrem) m0 →
          cbRtailAny probPtr workPtr flagsBit ph2.toNat ph3.toNat remBs0.length pws psP pbP R m0) ∧
        (array64 stPtr stW1 ⋆
          Shield (array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, 7#64, 0#64, 0#64,
            0#64] ⋆
            array (t := i8) (workPtr + BitVec.ofNat 64 L.o6) sb0.colNormOkBs ⋆
            cbBufsEffSh certPtr workPtr L.o0 L.o1 L.o2 L.o4 L.o5 L.o7 L.o8 L.o9 L.o10 L.o11
              L.o12 L.o13 L.o14 L.o15 L.o16 L.o17 psEff pbP cws sb0
              (L0C1PsdOptMem psdPtr psdInit psdbInit ⋆ Rrem))) mB)
    (fun _ () mB ⟨psdInit, psdbInit, Rrem, hHyp, hRej, hmB⟩ => by
      subst hstPtr
      exact hk psdInit psdbInit Rrem mB hHyp hRej
        (fun m0 hm0 => hRej psdInit psdbInit m0 (l0c1PsdPtEq_refl psdInit)
          (fun hne => by
            have hHas : l0c1HasNodePsd flagsBit = true := by
              dsimp only [psdPtr] at hne; unfold l0c1PsdPtr at hne
              by_cases h : l0c1HasNodePsd flagsBit = true
              · exact h
              · simp [h] at hne
            exact ((hHyp hHas).2 hne).2.2.1) hm0)
        hmB)
    (fun Jpsd hJpsd => ?_)
  by_cases hpsd : l0c1HasNodePsd flagsBit = true
  · have hpsdB : hasNodePsdB = true := hHasPsd.trans hpsd
    rw [hpsdB]
    obtain ⟨hPtrArith, hPsdPtrEq⟩ := cbPsdBasePtr_arith (workPtr := workPtr) ho18Lt hpM
    have hPsdBase : psdPtr = base := hPsdPtrEq hpsd
    have h22Lt : 22 < stW1.length := hstW1L ▸ (by decide : 22 < 39)
    have h22Get : stW1[22]'h22Lt = workPtr + BitVec.ofNat 64 L.o17 := by
      rw [getElem_eq_getD stW1 0#64 h22Lt rfl]; exact hst22
    sym =>
      fsteps_nogrp
      ftactic =>
        refine wp_join_same (ts := [i64])
          (fun (obOff, ()) => obOff = if l0c1HasObbt flagsBit then ph3 else 0#64)
          (fun _ (obOff, ()) hobOffEq => ?_)
          (fun Job hJob => by
            by_cases hob : l0c1HasObbt flagsBit = true
            · rw [hHasObbt.trans hob]
              sym => fsteps_nogrp; tactic => simp only [hob, ↓reduceIte]
            · have hobF : l0c1HasObbt flagsBit = false := Bool.eq_false_iff.mpr hob
              rw [hHasObbt.trans hobF]
              sym => fsteps_nogrp; tactic => simp only [hobF, Bool.false_eq_true, ↓reduceIte]; rfl)
        subst hobOffEq
        sym =>
          fsteps_nogrp
          ftactic =>
            let exB := l0c1PsdExtraBytes ph2.toNat ph3.toNat
            have hexLe := hRemPsd hpsd
            have hRem64 : remBs0.length < 2 ^ 64 := Nat.lt_trans hRem60 (by decide)
            have hSplit := bytes_split_at base remBs0 exB hexLe hRem64
            let Rpre : Mem 64 → Prop :=
              (if l0c1HasObbt flagsBit then array64 psP.pHi pbP.hiWs else emp) ⋆
              array64 probPtr (pws.take 8) ⋆
              bytes (base + BitVec.ofNat 64 exB) (remBs0.drop exB) ⋆ R
            have hRtSplit :
                cbRtailFixed probPtr workPtr flagsBit ph2.toNat ph3.toNat pws psP pbP R remBs0 =
                (bytes base (remBs0.take exB) ⋆ Rpre) := by
              unfold cbRtailFixed; dsimp only [Rpre]
              change (if l0c1HasObbt flagsBit then _ else _) = _
              by_cases hob : l0c1HasObbt flagsBit = true
              · rw [ite_eq_left hob, ite_eq_left hob]
                change (_ ⋆ bytes base remBs0 ⋆ R) = _; rw [hSplit]; ac_rfl
              · rw [ite_eq_right hob, ite_eq_right hob, emp_sep]
                change (_ ⋆ bytes base remBs0 ⋆ R) = _; rw [hSplit]; ac_rfl
            let RinitCall : Mem 64 → Prop :=
              array64 stPtr stW1 ⋆
              array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, 7#64, 0#64, 0#64, 0#64] ⋆
              array (t := i8) (workPtr + BitVec.ofNat 64 L.o6) sb0.colNormOkBs ⋆
              L0C1ProbMem (workPtr + BitVec.ofNat 64 L.o2) psEff pbP ⋆
              array64 certPtr cws ⋆
              array64 (workPtr + BitVec.ofNat 64 L.o0) sb0.poolPHiWs ⋆
              array64 (workPtr + BitVec.ofNat 64 L.o1) sb0.poolBetaWs ⋆
              array64 (workPtr + BitVec.ofNat 64 L.o4) sb0.w2nWs ⋆
              array64 (workPtr + BitVec.ofNat 64 L.o5) sb0.colNormHiWs ⋆
              array (t := i8) (workPtr + BitVec.ofNat 64 L.o7) sb0.stackAssignBs ⋆
              array64 (workPtr + BitVec.ofNat 64 L.o8) sb0.stackMmWs ⋆
              array (t := i8) (workPtr + BitVec.ofNat 64 L.o9) sb0.tileAssignBs ⋆
              array64 (workPtr + BitVec.ofNat 64 L.o10) sb0.tileThetaWs ⋆
              array64 (workPtr + BitVec.ofNat 64 L.o11) sb0.tileF64Ws ⋆
              array64 (workPtr + BitVec.ofNat 64 L.o12) sb0.tileU64Ws ⋆
              array64 (workPtr + BitVec.ofNat 64 L.o13) sb0.tileClGWs ⋆
              array64 (workPtr + BitVec.ofNat 64 L.o14) sb0.tileMpMaxWs ⋆
              array64 (workPtr + BitVec.ofNat 64 L.o15) sb0.tileMpCntWs ⋆
              array64 (workPtr + BitVec.ofNat 64 L.o16) sb0.cjWs ⋆
              array64 (workPtr + BitVec.ofNat 64 L.o17) sb0.tmpBetaWs ⋆ Rpre
            have hmCallPre : (bytes base (remBs0.take exB) ⋆ RinitCall) mA := by
              have hm0 := hmA0
              unfold cbBufsEffSh Shield at hm0
              rw [hRtSplit] at hm0; dsimp only [RinitCall]; fperm hm0
            clear hmA0
            refine head_wp_call (vs := (base, ph2, ph3, ()))
              (by
                dsimp only [vals]; rw [h22Get]
                exact congrArg (fun x => (x, ph2, ph3, ())) hPtrArith)
              (hPsdInit _ mA _ X
                ⟨remBs0.take exB, RinitCall, hmCallPre, List.length_take_of_le hexLe,
                  fun psdInit psdbInit mB hmPost hLay hWfMc hWfCap hmCapLe _ _ hActInv => ?_⟩)
            have hmCapCases := mCap_cases_of_layout hLay
            have hJoinBytes : ∀ (bs1 : List UInt8) (R0 : Mem 64 → Prop) (m0 : Mem 64),
                bs1.length = exB →
                (bytes base bs1 ⋆ Rpre ⋆ R0) m0 →
                ∃ remBs' : List UInt8, remBs'.length = remBs0.length ∧
                  (cbRtailFixed probPtr workPtr flagsBit ph2.toNat ph3.toNat pws psP pbP R
                    remBs' ⋆ R0) m0 := by
              intro bs1 R0 m0 hbs1L hm0
              let remBs' := bs1 ++ remBs0.drop exB
              have hrem'L : remBs'.length = remBs0.length := by
                dsimp only [remBs']
                rw [List.length_append, hbs1L, List.length_drop, Nat.add_sub_of_le hexLe]
              have hrem'64 : remBs'.length < 2 ^ 64 := hrem'L ▸ hRem64
              have hSp' := bytes_split_at base remBs' exB (by rw [hrem'L]; exact hexLe) hrem'64
              have hTk' : remBs'.take exB = bs1 := List.take_left' hbs1L
              have hDr' : remBs'.drop exB = remBs0.drop exB := List.drop_left' hbs1L
              rw [hTk', hDr'] at hSp'
              refine ⟨remBs', hrem'L, ?_⟩
              unfold cbRtailFixed; dsimp only [Rpre] at hm0
              change ((if l0c1HasObbt flagsBit then _ else _) ⋆ R0) m0
              by_cases hob : l0c1HasObbt flagsBit = true
              · rw [ite_eq_left hob] at hm0 ⊢
                change ((_ ⋆ bytes base remBs' ⋆ R) ⋆ R0) m0
                rw [hSp']; fperm hm0
              · rw [ite_eq_right hob, emp_sep] at hm0
                rw [ite_eq_right hob]
                change ((_ ⋆ bytes base remBs' ⋆ R) ⋆ R0) m0
                rw [hSp']; fperm hm0
            sym =>
              fsteps_nogrp
              tactic =>
                by_cases hNe : psdPtr ≠ 0#64
                · refine ⟨psdInit, psdbInit, Rpre,
                    fun _ => ⟨hNoDefer hpsd, fun _ => ⟨hmCapCases, hmCapLe, hWfCap, hActInv⟩⟩,
                    fun psd' psdb' m0 hPt' hWf' hm0 => ?_, ?_⟩
                  · unfold L0C1PsdOptMem at hm0; rw [ite_eq_left hNe, hPsdBase] at hm0
                    have hLay' := l0c1PsdLayout_of_ptEq hPt' hLay
                    have hWfMc' := l0c1PsdBufsWf_mc_of_layout (pb := psdb') hLay'
                      (by rw [hPt'.2.2.2.2.2.2.2.2]; exact hWf' hNe)
                    obtain ⟨bs1, hbs1L, hmBs⟩ := l0c1PsdMem_to_bytes hLay' hWfMc' hm0
                    have hmBs' : (bytes base bs1 ⋆ Rpre ⋆ emp) m0 := by
                      rw [sep_emp]; exact hmBs
                    obtain ⟨remBs', hrem'L, hmOut⟩ := hJoinBytes bs1 emp m0 hbs1L hmBs'
                    rw [sep_emp] at hmOut; exact ⟨remBs', hrem'L, hmOut⟩
                  · unfold L0C1PsdOptMem; rw [ite_eq_left hNe, hPsdBase]
                    unfold cbBufsEffSh Shield; dsimp only [RinitCall] at hmPost
                    fperm hmPost
                · have hEq0 : psdPtr = 0#64 := Classical.not_not.mp hNe
                  obtain ⟨bs1, hbs1L, hmBs⟩ := l0c1PsdMem_to_bytes hLay hWfMc hmPost
                  have hmBsAssoc : (bytes base bs1 ⋆ Rpre ⋆
                      (array64 stPtr stW1 ⋆
                       array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, 7#64, 0#64,
                         0#64, 0#64] ⋆
                       array (t := i8) (workPtr + BitVec.ofNat 64 L.o6) sb0.colNormOkBs ⋆
                       L0C1ProbMem (workPtr + BitVec.ofNat 64 L.o2) psEff pbP ⋆
                       array64 certPtr cws ⋆
                       array64 (workPtr + BitVec.ofNat 64 L.o0) sb0.poolPHiWs ⋆
                       array64 (workPtr + BitVec.ofNat 64 L.o1) sb0.poolBetaWs ⋆
                       array64 (workPtr + BitVec.ofNat 64 L.o4) sb0.w2nWs ⋆
                       array64 (workPtr + BitVec.ofNat 64 L.o5) sb0.colNormHiWs ⋆
                       array (t := i8) (workPtr + BitVec.ofNat 64 L.o7) sb0.stackAssignBs ⋆
                       array64 (workPtr + BitVec.ofNat 64 L.o8) sb0.stackMmWs ⋆
                       array (t := i8) (workPtr + BitVec.ofNat 64 L.o9) sb0.tileAssignBs ⋆
                       array64 (workPtr + BitVec.ofNat 64 L.o10) sb0.tileThetaWs ⋆
                       array64 (workPtr + BitVec.ofNat 64 L.o11) sb0.tileF64Ws ⋆
                       array64 (workPtr + BitVec.ofNat 64 L.o12) sb0.tileU64Ws ⋆
                       array64 (workPtr + BitVec.ofNat 64 L.o13) sb0.tileClGWs ⋆
                       array64 (workPtr + BitVec.ofNat 64 L.o14) sb0.tileMpMaxWs ⋆
                       array64 (workPtr + BitVec.ofNat 64 L.o15) sb0.tileMpCntWs ⋆
                       array64 (workPtr + BitVec.ofNat 64 L.o16) sb0.cjWs ⋆
                       array64 (workPtr + BitVec.ofNat 64 L.o17) sb0.tmpBetaWs)) mB := by
                    dsimp only [RinitCall] at hmBs; fperm hmBs
                  obtain ⟨remBs', hrem'L, hmFixed⟩ := hJoinBytes bs1 _ mB hbs1L hmBsAssoc
                  let RtFixed :=
                    cbRtailFixed probPtr workPtr flagsBit ph2.toNat ph3.toNat pws psP pbP R remBs'
                  refine ⟨psdInit, psdbInit, RtFixed,
                    fun _ => ⟨hNoDefer hpsd, fun h => absurd h hNe⟩,
                    fun psd' psdb' m0 _ _ hm0 => ?_, ?_⟩
                  · unfold L0C1PsdOptMem at hm0
                    simp only [hEq0, ne_eq, not_true_eq_false, ↓reduceIte, emp_sep] at hm0
                    exact ⟨remBs', hrem'L, hm0⟩
                  · unfold L0C1PsdOptMem
                    simp only [hEq0, ne_eq, not_true_eq_false, ↓reduceIte, emp_sep]
                    unfold cbBufsEffSh Shield; fperm hmFixed
  · have hpsdF : l0c1HasNodePsd flagsBit = false := Bool.eq_false_iff.mpr hpsd
    have hpsdB : hasNodePsdB = false := hHasPsd.trans hpsdF
    have hPsd0 : psdPtr = 0#64 := by
      dsimp only [psdPtr]; unfold l0c1PsdPtr; simp [hpsdF]
    rw [hpsdB]
    sym =>
      fsteps_nogrp
      tactic =>
        let Rt0 := cbRtailFixed probPtr workPtr flagsBit ph2.toNat ph3.toNat pws psP pbP R remBs0
        refine ⟨dummyPsdState, dummyPsdBufs, Rt0,
          fun h => absurd h hpsd,
          fun psd' psdb' m0 _ _ hm0 => ?_, ?_⟩
        · unfold L0C1PsdOptMem at hm0
          simp only [hPsd0, ne_eq, not_true_eq_false, ↓reduceIte, emp_sep] at hm0
          exact ⟨remBs0, rfl, hm0⟩
        · unfold L0C1PsdOptMem
          simp only [hPsd0, ne_eq, not_true_eq_false, ↓reduceIte, emp_sep]
          exact hmA0

end

/-! ## 4. Post-Replay Header Packing & `cb_after_cs_wp` -/

private theorem cb_after_replay_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec)
    {probPtr certPtr workPtr stPtr poolMBV ph3 flagsBit kBit dminBit : BitVec 64}
    {pb cb wb : List UInt8} {pws cws : List (BitVec 64)}
    {psP : BwenL0C1ProbStruct} {pbP : L0C1ProbBufs} {P : UnifiedProb}
    {stR : BwenL0C1StateStruct} {sbR : L0C1Bufs}
    {R RoutSh : Mem 64 → Prop} {mR : Mem 64}
    (hLayout : ParsedL0C1ProbLayout probPtr pws psP pbP)
    (hValP : ValidatedL0C1Prob psP pbP P)
    (hDecP : decodeProbWords pws = some P)
    (hValidP : L0C1ValidProb P (fun j => f64ValRat (((cws.drop 8).take ph3.toNat).getD j.val 0#64))
      flagsBit (cws.getD 6 0#64).toNat
      (fun j => if l0c1HasCompDist flagsBit then (((cws.drop (8 +
        ph3.toNat)).take ph3.toNat).getD j.val 0#64).toNat else 0))
    (hLam0Fin : ∀ j : Fin P.p, f64IsFinite (((cws.drop 8).take ph3.toNat).getD j.val 0#64) = true)
    (hpwsB : bytes64 pws = pb) (hcwsB : bytes64 cws = cb)
    (hcwsGe8 : 8 ≤ cws.length)
    (hMagic : cws.getD 0 0#64 = l0c1Magic) (hVer : cws.getD 1 0#64 = l0c1Version)
    (hTolF : f64IsFinite (cws.getD 2 0#64) = true) (hTolNN : 0 ≤ f64ValRat (cws.getD 2 0#64))
    (hFlagsMask : (flagsBit &&& 0xFFFFFFFF00000080#64) = 0#64)
    (hM1 : 1 ≤ l0c1PoolM flagsBit) (hMM : l0c1PoolM flagsBit ≤ l0c1MaxM)
    (hd1 : 1 ≤ l0c1MaxDepth flagsBit) (hdM : l0c1MaxDepth flagsBit ≤ ph3.toNat + 2)
    (hDminOk : if l0c1HasMinEff flagsBit then f64IsFinite dminBit = true ∧
      0 < f64ValRat dminBit else dminBit = 0#64)
    (hkLeP : kBit.toNat ≤ ph3.toNat)
    (hPp : P.p = ph3.toNat)
    (hPoolMEq : poolMBV.toNat = l0c1PoolM flagsBit)
    (hCertSp : ((cws.drop 8).take ph3.toNat).length = ph3.toNat ∧
      (l0c1HasCompDist flagsBit = true → ((cws.drop (8 + ph3.toNat)).take ph3.toNat).length =
        ph3.toNat) ∧
      (∀ j < ph3.toNat, ((cws.drop 8).take ph3.toNat).getD j 0#64 = cws.getD (8 + j) 0#64) ∧
      (l0c1HasCompDist flagsBit = true → ∀ j < ph3.toNat,
        ((cws.drop (8 + ph3.toNat)).take ph3.toNat).getD j 0#64 = cws.getD (8 + ph3.toNat +
          j) 0#64) ∧
      True)
    (hWfR : L0C1BufsWf P.n P.p poolMBV.toNat (l0c1MaxDepth flagsBit) sbR)
    (hplPos : 1 ≤ stR.poolLen.toNat) (hplLeM : stR.poolLen.toNat ≤ poolMBV.toNat)
    (hlcPos : l0c1IsSharded flagsBit = false → 0 < stR.leavesChecked.toNat)
    (hmdFin : f64IsFinite stR.minDLo = true)
    (hPoolFinR : PoolWordsFinite P.p stR.poolLen.toNat sbR.poolPHiWs sbR.poolBetaWs)
    (hInvR : L0C1PoolInv P (fun j => f64ValRat (((cws.drop 8).take ph3.toNat).getD j.val 0#64))
      flagsBit kBit.toNat (f64ValRat dminBit)
      (fun j => if l0c1HasCompDist flagsBit then (((cws.drop (8 +
        ph3.toNat)).take ph3.toNat).getD j.val 0#64).toNat else 0)
      poolMBV.toNat (decodePool P.p sbR.poolPHiWs sbR.poolBetaWs stR.poolLen.toNat)
      (f64ValRat (cws.getD 2 0#64)) [] [] (l0c1FrontierExtra P.n P.p cws))
    (hFlagsEq : flagsBit = cws.getD 3 0#64) (hKEq : kBit = cws.getD 4 0#64)
    (hDminEq : dminBit = cws.getD 5 0#64)
    (hmRUnp : (array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, 7#64, 0#64, 0#64, 0#64] ⋆
        array64 stPtr (l0c1StList stR) ⋆
        array64 stR.pPoolPHi sbR.poolPHiWs ⋆ RoutSh) mR)
    (hPackOut : ∀ (ows : List (BitVec 64)) (mF : Mem 64), ows.length = 8 →
      (array64 workPtr ows ⋆ array64 stPtr (l0c1StList stR) ⋆
        array64 stR.pPoolPHi sbR.poolPHiWs ⋆ RoutSh) mF →
      ∃ wb' : List UInt8, wb'.length = wb.length ∧
        bytes64 ows = wb'.take 64 ∧
        bytes64 sbR.poolPHiWs = (wb'.drop 64).take (8 * l0c1PoolM flagsBit) ∧
        bytes64 sbR.poolBetaWs = (wb'.drop (64 + 8 * l0c1PoolM flagsBit)).take (8 *
          (l0c1PoolM flagsBit * ph3.toNat)) ∧
        (bytes probPtr pb ⋆ bytes certPtr cb ⋆ bytes workPtr wb' ⋆ R) mF)
    (hQ : ∀ (rc : BitVec 64) (wOut : List UInt8) (m' : Mem 64),
      wOut.length = wb.length → (rc = 0#64 ∨ rc = 1#64) →
      (bytes probPtr pb ⋆ bytes certPtr cb ⋆ bytes workPtr wOut ⋆ R) m' →
      (rc = 1#64 → BwenL0CardCheckerBytesWitness pb cb wOut) →
      Q (rc, ()) m') :
    wp Γ Q X (cbAfterReplaySub workPtr poolMBV stPtr) mR := by
  unfold cbAfterReplaySub
  let lam0Ws := (cws.drop 8).take ph3.toNat
  let compWs := (cws.drop (8 + ph3.toNat)).take ph3.toNat
  have hpHiL : sbR.poolPHiWs.length = l0c1PoolM flagsBit := by
    have h := hWfR.1; rwa [hPoolMEq] at h
  have h0LtM : 0 < sbR.poolPHiWs.length := hpHiL ▸ hM1
  rw [l0c1StMem_split_out4] at hmRUnp hPackOut
  sym =>
    fsteps_nogrp
    fcall hSubHi; rename_i gapHi hGapHi
    fsteps_nogrp; fstep; ftactic =>
      have hJeGap : J () mR := by
        apply hJ () mR; sym => fsteps; tactic =>
          refine (hPackOut [0#64, ivNInfBits, ivPInfBits, ivPInfBits, 5#64, 0#64, 0#64, 0#64] _ rfl
            (by framecalc)).elim fun wb' ⟨hwb'L, _, _, _, hwb'M⟩ =>
            hQ 0#64 wb' _ hwb'L (Or.inl rfl) hwb'M (fun h => nomatch h)
      clear hJ
      sym =>
        fsteps_nogrp
        ftactic =>
          have hBestPF : f64IsFinite (sbR.poolPHiWs.getD 0 0#64) = true := by
            rw [← getElem_eq_getD sbR.poolPHiWs 0#64 h0LtM rfl]
            exact (f64IsFinite_iff_expMask _).mpr (by assumption)
          have hGapF : f64IsFinite gapHi = true :=
            (f64IsFinite_iff_expMask gapHi).mpr (by assumption)
          refine wp_join_same_eb (ts := [f64])
            (fun (gapOut, ()) => f64IsFinite gapOut = true)
            (fun Jg hJg => by
              sym =>
                fsteps_nogrp
                · tactic => exact f64IsFinite_zero
                · tactic => exact hGapF)
            (fun _ (gapOut, ()) hGapOutF => ?_)
          sym =>
            fsteps
            tactic =>
              let owsFin : List (BitVec 64) :=
                [1#64, stR.minDLo, sbR.poolPHiWs.getD 0 0#64, gapOut, 0#64,
                 stR.leavesChecked, stR.poolLen, poolMBV]
              refine (hPackOut owsFin _ rfl ?_).elim
                fun wb' ⟨hwb'L, howsEq, hpHiEq, hpBetaEq, hwb'M⟩ =>
                hQ 1#64 wb' _ hwb'L (Or.inr rfl) hwb'M fun _ => ?_
              · dsimp only [owsFin]
                rw [← getElem_eq_getD sbR.poolPHiWs 0#64 h0LtM rfl]; framecalc
              · refine ⟨pws, cws, owsFin, sbR.poolPHiWs, sbR.poolBetaWs,
                  cws.getD 2 0#64, flagsBit, kBit, dminBit, cws.getD 6 0#64, cws.getD 7 0#64,
                  stR.poolLen.toNat, l0c1PoolM flagsBit, l0c1MaxDepth flagsBit,
                  hpwsB, hcwsB, howsEq, hcwsGe8, hMagic, hVer, rfl, hFlagsEq.symm, hKEq.symm,
                  hDminEq.symm, rfl, rfl, hTolF, hTolNN,
                  ⟨hFlagsMask, P, hDecP⟩, rfl, hM1, hMM, rfl, hd1, hDminOk,
                  rfl, rfl, hmdFin, hBestPF, hGapOutF, rfl, hlcPos,
                  by dsimp only [owsFin]; apply BitVec.eq_of_toNat_eq; simp,
                  by dsimp only [owsFin]; apply BitVec.eq_of_toNat_eq
                     change poolMBV.toNat = (BitVec.ofNat 64 (l0c1PoolM flagsBit)).toNat
                     rw [hPoolMEq, BitVec.toNat_ofNat,
                       Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hMM (by decide))],
                  hplPos, by rw [← hPoolMEq]; exact hplLeM, fun P2 hDec => ?_⟩
                have hPEq : P = P2 := validatedL0C1Prob_eq_decodeProbWords hLayout hValP hDec
                subst hPEq
                have hlamEq : (fun j : Fin P.p =>
                    f64ValRat (cws.getD (l0c1HdrWords + j.val) 0#64)) =
                      (fun j : Fin P.p => f64ValRat (lam0Ws.getD j.val 0#64)) := funext fun j => by
                  dsimp only [lam0Ws]; unfold l0c1HdrWords
                  rw [hCertSp.2.2.1 j.val (by rw [← hPp]; exact j.isLt)]
                have hcompEq : (fun j : Fin P.p => if l0c1HasCompDist flagsBit then (cws.getD
                  (l0c1HdrWords + P.p + j.val) 0#64).toNat else 0) =
                    (fun j : Fin P.p => if l0c1HasCompDist flagsBit then (compWs.getD j.val
                      0#64).toNat else 0) := funext fun j => by
                  by_cases hcd : l0c1HasCompDist flagsBit = true
                  · rw [ite_eq_left hcd, ite_eq_left hcd]; dsimp only [compWs]; unfold l0c1HdrWords
                    rw [hCertSp.2.2.2.1 hcd j.val (by rw [← hPp]; exact j.isLt)]
                    exact congrArg (fun k => (cws.getD k 0#64).toNat)
                      (congrArg (fun x => 8 + x + j.val) hPp)
                  · rw [ite_eq_right hcd, ite_eq_right hcd]
                refine ⟨hpHiEq, by rw [hPp]; exact hpBetaEq, hpHiL,
                  by have h := hWfR.2.1; rwa [hPoolMEq] at h,
                  by rw [hPp]; exact hkLeP, by rw [hPp]; exact hdM, hPoolFinR,
                  by rw [hlamEq, hcompEq]; exact hValidP,
                  fun j => by
                    unfold l0c1HdrWords
                    rw [← hCertSp.2.2.1 j.val (by rw [← hPp]; exact j.isLt)]; exact hLam0Fin j,
                  by rw [hlamEq, hcompEq, ← hPoolMEq]; exact hInvR⟩

public theorem cb_after_cs_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec)
    (hReplay : Γ.Has "l0c1_replay_stream" l0c1ReplayStreamSpec)
    (hCertUnseenX : Γ.Has "l0c1_certify_unseen_x" l0c1CertifyUnseenXSpec)
    {probPtr certPtr workPtr clenW flagsBit kBit dminBit nCompsBit nEventsBit poolMBV maxDBV ph2 ph3
      compPtrV : BitVec 64}
    {pb cb wb : List UInt8} {pws cws : List (BitVec 64)}
    {psP psEff : BwenL0C1ProbStruct} {pbP : L0C1ProbBufs} {P : UnifiedProb}
    {stInit : BwenL0C1StateStruct} {sb0 : L0C1Bufs}
    {psdInit : BwenL0C1PsdStateStruct} {psdbInit : L0C1PsdBufs}
    {R Rrem RtailOut : Mem 64 → Prop} {mCs : Mem 64}
    (hclenDiv : clenW.toNat = cws.length) (hcwsGe8 : 8 ≤ cws.length) (hcb60 : cb.length < 2 ^ 60)
    (hcwsTail : 8 + ph3.toNat + (if l0c1HasCompDist flagsBit then ph3.toNat else 0) ≤ cws.length)
    (hMagic : cws.getD 0 0#64 = l0c1Magic) (hVer : cws.getD 1 0#64 = l0c1Version)
    (hTolF : f64IsFinite (cws.getD 2 0#64) = true) (hTolNN : 0 ≤ f64ValRat (cws.getD 2 0#64))
    (hFlagsMask : (flagsBit &&& 0xFFFFFFFF00000080#64) = 0#64)
    (hDminOk : if l0c1HasMinEff flagsBit then f64IsFinite dminBit = true ∧
      0 < f64ValRat dminBit else dminBit = 0#64)
    (hpM : ph3.toNat ≤ l0c1MaxP)
    (hM1 : 1 ≤ l0c1PoolM flagsBit) (hMM : l0c1PoolM flagsBit ≤ l0c1MaxM)
    (hd1 : 1 ≤ l0c1MaxDepth flagsBit) (hdM : l0c1MaxDepth flagsBit ≤ ph3.toNat + 2)
    (hkLeP : kBit.toNat ≤ ph3.toNat)
    (hPn : P.n = ph2.toNat) (hPp : P.p = ph3.toNat)
    (hPoolMEq : poolMBV.toNat = l0c1PoolM flagsBit) (hMaxDEq : maxDBV.toNat = l0c1MaxDepth flagsBit)
    (hFlagsEq : flagsBit = cws.getD 3 0#64) (hKEq : kBit = cws.getD 4 0#64)
    (hDminEq : dminBit = cws.getD 5 0#64) (hNcEq : nCompsBit = cws.getD 6 0#64)
    (hNeEq : nEventsBit = cws.getD 7 0#64)
    (hCompPtrEq : compPtrV = if l0c1HasCompDist flagsBit then certPtr + BitVec.ofNat 64 (8 * (8 +
      ph3.toNat)) else 0#64)
    (hLayout : ParsedL0C1ProbLayout probPtr pws psP pbP)
    (hpwsB : bytes64 pws = pb) (hcwsB : bytes64 cws = cb)
    (hCertSp :
      ((cws.drop 8).take ph3.toNat).length = ph3.toNat ∧
      (l0c1HasCompDist flagsBit = true → ((cws.drop (8 + ph3.toNat)).take ph3.toNat).length =
        ph3.toNat) ∧
      (∀ j < ph3.toNat, ((cws.drop 8).take ph3.toNat).getD j 0#64 = cws.getD (8 + j) 0#64) ∧
      (l0c1HasCompDist flagsBit = true → ∀ j < ph3.toNat,
        ((cws.drop (8 + ph3.toNat)).take ph3.toNat).getD j 0#64 = cws.getD (8 + ph3.toNat +
          j) 0#64) ∧
      array64 certPtr cws =
        (array64 certPtr (cws.take 8) ⋆
         array64 (certPtr + 64#64) ((cws.drop 8).take ph3.toNat) ⋆
         (if l0c1HasCompDist flagsBit then array64 (certPtr + BitVec.ofNat 64 (8 * (8 +
           ph3.toNat))) ((cws.drop (8 + ph3.toNat)).take ph3.toNat) else emp) ⋆
         array64 (certPtr + BitVec.ofNat 64 (8 * (8 + ph3.toNat +
           if l0c1HasCompDist flagsBit then ph3.toNat else 0)))
           (cws.drop (8 + ph3.toNat + if l0c1HasCompDist flagsBit then ph3.toNat else 0))))
    (hValP : ValidatedL0C1Prob psP pbP P)
    (hValEff : ValidatedL0C1Prob psEff pbP P)
    (hObbtHyp : l0c1HasObbt flagsBit = true →
      let L := mkCbOffs ph2.toNat ph3.toNat (l0c1PoolM flagsBit) (l0c1MaxDepth flagsBit)
      psEff.pHi = (workPtr + BitVec.ofNat 64 L.o17) + BitVec.ofNat 64 (8 * P.p) ∧
      (∀ j : Fin P.p, P.lo j = some 0) ∧ (∀ (i : Fin P.n) (j : Fin P.p), 0 ≤ P.X i j))
    (hPsdHyp :
      let L := mkCbOffs ph2.toNat ph3.toNat (l0c1PoolM flagsBit) (l0c1MaxDepth flagsBit)
      let psdPtr := l0c1PsdPtr ph3.toNat flagsBit (workPtr + BitVec.ofNat 64 L.o17)
      l0c1HasNodePsd flagsBit = true →
        l0c1HasShardDefer flagsBit = false ∧
        (psdPtr ≠ 0#64 →
          (psdInit.mCap.toNat = 0 ∨ 2 ≤ psdInit.mCap.toNat) ∧
          psdInit.mCap.toNat ≤ l0c1PsdMc ph2.toNat ph3.toNat ∧
          L0C1PsdBufsWf psdInit.mCap.toNat psdbInit ∧
          ∀ (P0 : UnifiedProb) (sp : Nat), PsdActiveInv P0 psdInit psdbInit sp))
    (hPsdRejoin :
      let L := mkCbOffs ph2.toNat ph3.toNat (l0c1PoolM flagsBit) (l0c1MaxDepth flagsBit)
      let psdPtr := l0c1PsdPtr ph3.toNat flagsBit (workPtr + BitVec.ofNat 64 L.o17)
      ∀ (psd' : BwenL0C1PsdStateStruct) (psdb' : L0C1PsdBufs) (m0 : Mem 64),
        L0C1PsdPtEq psd' psdInit →
        (psdPtr ≠ 0#64 → L0C1PsdBufsWf psdInit.mCap.toNat psdb') →
        (L0C1PsdOptMem psdPtr psd' psdb' ⋆ Rrem) m0 →
        RtailOut m0)
    (hValidP : L0C1ValidProb P (fun j => f64ValRat (((cws.drop 8).take ph3.toNat).getD j.val 0#64))
      flagsBit nCompsBit.toNat
      (fun j => if l0c1HasCompDist flagsBit then (((cws.drop (8 +
        ph3.toNat)).take ph3.toNat).getD j.val 0#64).toNat else 0))
    (hLam0Fin : ∀ j : Fin P.p, f64IsFinite (((cws.drop 8).take ph3.toNat).getD j.val 0#64) = true)
    (hsb0Wf : L0C1BufsWf ph2.toNat ph3.toNat (l0c1PoolM flagsBit) (l0c1MaxDepth flagsBit) sb0)
    (hStFields :
      let L := mkCbOffs ph2.toNat ph3.toNat (l0c1PoolM flagsBit) (l0c1MaxDepth flagsBit)
      stInit.pPoolPHi = workPtr + BitVec.ofNat 64 L.o0 ∧
      stInit.pPoolBeta = workPtr + BitVec.ofNat 64 L.o1 ∧
      stInit.pWork2n = workPtr + BitVec.ofNat 64 L.o4 ∧
      stInit.pColNormHi = workPtr + BitVec.ofNat 64 L.o5 ∧
      stInit.pColNormOk = workPtr + BitVec.ofNat 64 L.o6 ∧
      stInit.pStackAssign = workPtr + BitVec.ofNat 64 L.o7 ∧
      stInit.pStackMm = workPtr + BitVec.ofNat 64 L.o8 ∧
      stInit.pTileAssign = workPtr + BitVec.ofNat 64 L.o9 ∧
      stInit.pTileTheta = workPtr + BitVec.ofNat 64 L.o10 ∧
      stInit.pTileF64 = workPtr + BitVec.ofNat 64 L.o11 ∧
      stInit.pTileU64 = workPtr + BitVec.ofNat 64 L.o12 ∧
      stInit.pTileClG = workPtr + BitVec.ofNat 64 L.o13 ∧
      stInit.pTileMpMax = workPtr + BitVec.ofNat 64 L.o14 ∧
      stInit.pTileMpCnt = workPtr + BitVec.ofNat 64 L.o15 ∧
      stInit.pCjBuf = workPtr + BitVec.ofNat 64 L.o16 ∧
      stInit.pTmpBeta = workPtr + BitVec.ofNat 64 L.o17 ∧
      stInit.flags = flagsBit ∧ stInit.cardK = kBit ∧
      stInit.poolM = poolMBV ∧ stInit.maxDepth = maxDBV ∧
      stInit.nComps = nCompsBit ∧ stInit.nEvents = nEventsBit ∧
      stInit.stride = BitVec.ofNat 64 (bwenAlign8 ph3.toNat) ∧
      stInit.poolLen = 0#64 ∧ stInit.sp = 0#64 ∧ stInit.tileCnt = 0#64 ∧
      stInit.curPos = BitVec.ofNat 64 (8 + ph3.toNat +
        if l0c1HasCompDist flagsBit then ph3.toNat else 0) ∧
      stInit.leavesChecked = 0#64 ∧ stInit.deltaMin = dminBit ∧ stInit.minDLo = ivPInfBits)
    (hCsOk : CsConstsOk P.n stInit.nCoeffHi stInit.etaN)
    (hPackCb : CbPackPred probPtr certPtr workPtr flagsBit ph2 ph3 pb cb wb cws psEff pbP R
      RtailOut)
    (hmCs :
      let L := mkCbOffs ph2.toNat ph3.toNat (l0c1PoolM flagsBit) (l0c1MaxDepth flagsBit)
      let psdPtr := l0c1PsdPtr ph3.toNat flagsBit (workPtr + BitVec.ofNat 64 L.o17)
      (cell64 (workPtr + BitVec.ofNat 64 L.o3 + 88#64) stInit.pColNormOk ⋆
        array (t := i8) (workPtr + BitVec.ofNat 64 L.o6) sb0.colNormOkBs ⋆
        Shield (array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, 7#64, 0#64, 0#64, 0#64] ⋆
          l0c1StCnOkRest (workPtr + BitVec.ofNat 64 L.o3) stInit ⋆
          cbBufsEffSh certPtr workPtr L.o0 L.o1 L.o2 L.o4 L.o5 L.o7 L.o8 L.o9 L.o10 L.o11
            L.o12 L.o13 L.o14 L.o15 L.o16 L.o17
            psEff pbP cws sb0 (L0C1PsdOptMem psdPtr psdInit psdbInit ⋆ Rrem))) mCs)
    (hQ : ∀ (rc : BitVec 64) (wOut : List UInt8) (m' : Mem 64),
      wOut.length = wb.length → (rc = 0#64 ∨ rc = 1#64) →
      (bytes probPtr pb ⋆ bytes certPtr cb ⋆ bytes workPtr wOut ⋆ R) m' →
      (rc = 1#64 → BwenL0CardCheckerBytesWitness pb cb wOut) →
      Q (rc, ()) m') :
    let L := mkCbOffs ph2.toNat ph3.toNat (l0c1PoolM flagsBit) (l0c1MaxDepth flagsBit)
    wp Γ Q X (cbAfterCsSub certPtr workPtr clenW poolMBV ph3
      (workPtr + BitVec.ofNat 64 L.o2) (certPtr + 64#64) compPtrV
      (workPtr + BitVec.ofNat 64 L.o3)) mCs := by
  let L := mkCbOffs ph2.toNat ph3.toNat (l0c1PoolM flagsBit) (l0c1MaxDepth flagsBit)
  let o0 := L.o0; let o1 := L.o1; let o2 := L.o2; let o3 := L.o3
  let o4 := L.o4; let o5 := L.o5; let o6 := L.o6; let o7 := L.o7
  let o8 := L.o8; let o9 := L.o9; let o10 := L.o10; let o11 := L.o11
  let o12 := L.o12; let o13 := L.o13; let o14 := L.o14; let o15 := L.o15
  let o16 := L.o16; let o17 := L.o17
  let psdPtr := l0c1PsdPtr ph3.toNat flagsBit (workPtr + BitVec.ofNat 64 o17)
  let RtailIn : Mem 64 → Prop := L0C1PsdOptMem psdPtr psdInit psdbInit ⋆ Rrem
  change wp Γ Q X (cbAfterCsSub certPtr workPtr clenW poolMBV ph3
    (workPtr + BitVec.ofNat 64 o2) (certPtr + 64#64) compPtrV (workPtr + BitVec.ofNat 64 o3)) mCs
  rw [cbAfterCsSlice_eq]
  generalize hkRep : cbAfterReplaySub workPtr poolMBV (workPtr + BitVec.ofNat 64 o3) = kRep
  unfold cbAfterCsSlice
  rcases hStFields with
    ⟨hF0, hF1, hF4, hF5, hF6, hF7, hF8, hF9, hF10, hF11, hF12, hF13, hF14, hF15, hF16, hF17,
     hFfl, hFk, hFm, hFd, hFnc, hFne, hFstr, hFpl, hFsp, hFtc, hFcp, hFlc, hFdm, hFmd⟩
  have hPsdPtrSt : l0c1PsdPtr P.p stInit.flags stInit.pTmpBeta = psdPtr := by
    rw [hPp, hFfl, hF17]
  let lam0Ws := (cws.drop 8).take ph3.toNat
  let compWs := (cws.drop (8 + ph3.toNat)).take ph3.toNat
  have hcws58 : cws.length < 2 ^ 58 := by
    have h8c : 8 * cws.length = cb.length := by rw [← hcwsB, bytes64_length]
    exact Nat.lt_of_mul_lt_mul_left (a := 8) (Nat.lt_trans (h8c.symm ▸ hcb60) (by decide))
  let RbufsEff : Mem 64 → Prop :=
    cbBufsEffSh certPtr workPtr o0 o1 o2 o4 o5 o7 o8 o9 o10 o11 o12 o13 o14 o15 o16 o17
      psEff pbP cws sb0 RtailIn
  let RcnLoopSh : Mem 64 → Prop :=
    Shield (array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, 7#64, 0#64, 0#64, 0#64] ⋆
      l0c1StCnOkRest (workPtr + BitVec.ofNat 64 o3) stInit ⋆ RbufsEff)
  have hmCs' : (cell64 (workPtr + BitVec.ofNat 64 o3 + 88#64) stInit.pColNormOk ⋆
      array (t := i8) (workPtr + BitVec.ofNat 64 o6) sb0.colNormOkBs ⋆ RcnLoopSh) mCs := hmCs
  clear hmCs
  refine wp_loop_inv (ts := [i64])
    (fun (jBV, ()) mC =>
      ∃ cnOk : List (BitVec 8),
        (cell64 (workPtr + BitVec.ofNat 64 o3 + 88#64) stInit.pColNormOk ⋆
          array (t := i8) (workPtr + BitVec.ofNat 64 o6) cnOk ⋆ RcnLoopSh) mC ∧
        cnOk.length = bwenAlign8 ph3.toNat ∧ jBV.toNat ≤ ph3.toNat ∧
        ∀ k < jBV.toNat, cnOk.getD k 0#8 = 0#8)
    (fun (jBV, ()) _ => ph3.toNat - jBV.toNat)
    (fun Jc hJc => by
      sym => fsteps; tactic =>
        exact ⟨sb0.colNormOkBs, hmCs', hsb0Wf.2.2.2.2.1, Nat.zero_le _,
          fun _ hk => absurd hk (Nat.not_lt_zero _)⟩)
    (fun Jc (jBV, ()) mC ⟨cnOk, hmC, hcnOkL, hjLe, hcnZero⟩ ihc => ?_)
  by_cases hjDone : ph3.toNat ≤ jBV.toNat
  · let sbInit : L0C1Bufs := { sb0 with colNormOkBs := cnOk }
    have hsbInitWf : L0C1BufsWf P.n P.p stInit.poolM.toNat stInit.maxDepth.toNat sbInit := by
      rw [hPn, hPp, hFm, hFd, hPoolMEq, hMaxDEq]
      exact ⟨hsb0Wf.1, hsb0Wf.2.1, hsb0Wf.2.2.1, hsb0Wf.2.2.2.1, hcnOkL,
        hsb0Wf.2.2.2.2.2.1, hsb0Wf.2.2.2.2.2.2.1, hsb0Wf.2.2.2.2.2.2.2.1,
        hsb0Wf.2.2.2.2.2.2.2.2.1, hsb0Wf.2.2.2.2.2.2.2.2.2.1,
        hsb0Wf.2.2.2.2.2.2.2.2.2.2.1, hsb0Wf.2.2.2.2.2.2.2.2.2.2.2.1,
        hsb0Wf.2.2.2.2.2.2.2.2.2.2.2.2.1, hsb0Wf.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hsb0Wf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hsb0Wf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
    have hCnInit : ColNormCacheOk P pbP sbInit.colNormHiWs sbInit.colNormOkBs := fun j hnz =>
      absurd (hcnZero j.val (Nat.lt_of_lt_of_le (hPp ▸ j.isLt) hjDone)) hnz
    let RrepCore : Mem 64 → Prop :=
      array64 certPtr cws ⋆
      (array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, 7#64, 0#64, 0#64, 0#64] ⋆ Rrem)
    have hmRep : (L0C1ProbMem (workPtr + BitVec.ofNat 64 o2) psEff pbP ⋆
        L0C1StateMem (workPtr + BitVec.ofNat 64 o3) stInit sbInit ⋆
        L0C1PsdOptMem (l0c1PsdPtr P.p stInit.flags stInit.pTmpBeta) psdInit psdbInit ⋆
        RrepCore) mC := by
      have hmC' : (array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, 7#64, 0#64, 0#64,
          0#64] ⋆
          BwenL0C1StateMem (workPtr + BitVec.ofNat 64 o3) stInit ⋆
          array (t := i8) (workPtr + BitVec.ofNat 64 o6) cnOk ⋆ RbufsEff) mC := by
        rw [l0c1StMem_split_cnOk]; dsimp only [RcnLoopSh] at hmC; unfold Shield at hmC
        fperm hmC
      dsimp only [RbufsEff] at hmC'; unfold cbBufsEffSh Shield at hmC'
      have h1 : (L0C1ProbMem (workPtr + BitVec.ofNat 64 o2) psEff pbP ⋆
          L0C1StateMem (workPtr + BitVec.ofNat 64 o3) stInit sbInit ⋆
          (array64 certPtr cws ⋆
           (array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, 7#64, 0#64, 0#64, 0#64] ⋆
            RtailIn))) mC := by
        unfold L0C1StateMem; rw [hF0, hF1, hF4, hF5, hF6, hF7, hF8, hF9, hF10, hF11, hF12, hF13,
          hF14, hF15, hF16, hF17]
        dsimp only [sbInit]; exact cb_cs_rep_eff ▸ hmC'
      rw [hPsdPtrSt]; dsimp only [RtailIn, RrepCore] at h1 ⊢; fperm h1
    have hCertRoRep : L0C1CertRo stInit.flags (certPtr + 64#64) compPtrV certPtr
        lam0Ws compWs cws RrepCore := by
      rw [hFfl, hCompPtrEq]; dsimp only [lam0Ws, compWs, RrepCore]
      exact array64_cert_to_certRo hpM hcwsTail
    have hTailLt64 :
        8 + ph3.toNat + (if l0c1HasCompDist flagsBit then ph3.toNat else 0) < 2 ^ 64 := by
      have h1 : (if l0c1HasCompDist flagsBit then ph3.toNat else 0) ≤ ph3.toNat := by
        by_cases h : l0c1HasCompDist flagsBit = true <;> simp [h]
      exact Nat.lt_of_le_of_lt (Nat.add_le_add (Nat.add_le_add_left hpM 8) (Nat.le_trans h1 hpM))
        (by decide)
    have hAlignLt64 : bwenAlign8 ph3.toNat < 2 ^ 64 :=
      Nat.lt_of_le_of_lt (nat_bwenAlign8_ub hpM) (by decide)
    sym =>
      fsteps_nogrp
      ftactic =>
        refine head_wp_call
          (vs := (workPtr + BitVec.ofNat 64 o2, certPtr + 64#64, compPtrV, certPtr, clenW,
            workPtr + BitVec.ofNat 64 o3, ())) rfl
          (hReplay _ mC _ X
            ⟨psEff, pbP, P, lam0Ws, compWs, cws, stInit, sbInit, psdInit, psdbInit,
              RrepCore, hmRep, hCertRoRep, hValEff, by rw [hPp]; exact hCertSp.1,
              fun hcd => by rw [hFfl] at hcd; rw [hPp]; exact hCertSp.2.1 hcd,
              hclenDiv, hcwsGe8, hcws58,
              by rw [hFfl, hFlagsEq], by rw [hFne, hNeEq],
              by rw [hFcp, hFfl, hPp, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hTailLt64]; rfl,
              by rw [hFcp, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hTailLt64, hclenDiv]
                 exact hcwsTail,
              hTolF, hTolNN, hsbInitWf,
              by rw [hFstr, hPp, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hAlignLt64],
              by rw [hFk, hPp]; exact hkLeP,
              by rw [hFm, hPoolMEq]; exact hM1,
              by rw [hFm, hPoolMEq]; exact hMM,
              by rw [hFd, hMaxDEq]; exact hd1,
              by rw [hFd, hMaxDEq, hPp]; exact hdM,
              hFpl, hFlc, hCsOk, hCnInit,
              fun hob => by rw [hFfl] at hob; rw [hF17]; exact hObbtHyp hob,
              fun hnp => by
                rw [hFfl] at hnp; rw [hPsdPtrSt, hPn, hPp, hFfl]
                exact ⟨(hPsdHyp hnp).1, fun hne => ⟨((hPsdHyp hnp).2 hne).1,
                  ((hPsdHyp hnp).2 hne).2.1, ((hPsdHyp hnp).2 hne).2.2.1,
                  ((hPsdHyp hnp).2 hne).2.2.2 P 0⟩⟩,
              fun hme => by
                rw [hFfl] at hme; rw [ite_eq_left hme] at hDminOk; rw [hFdm]; exact hDminOk,
              ⟨by rw [hFfl, hFnc]; exact hValidP, hLam0Fin⟩,
              fun okR pbR stR sbR psdR psdbR mR hPtR hxR hyR hlpR hlnR hrhoR hloR hhiRL hnoObR
                hWfR hPsdPtR hPsdWfR hmR hRepPost => ?_⟩)
        rw [hPsdPtrSt] at hPsdWfR hmR
        let RrepOut : Mem 64 → Prop :=
          array64 certPtr cws ⋆
          (array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, 7#64, 0#64, 0#64, 0#64] ⋆
            RtailOut)
        have hmROut : (L0C1ProbMem (workPtr + BitVec.ofNat 64 o2) psEff pbR ⋆
            L0C1StateMem (workPtr + BitVec.ofNat 64 o3) stR sbR ⋆ RrepOut) mR := by
          have h1 : ((L0C1ProbMem (workPtr + BitVec.ofNat 64 o2) psEff pbR ⋆
              L0C1StateMem (workPtr + BitVec.ofNat 64 o3) stR sbR ⋆
              array64 certPtr cws ⋆
              array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, 7#64, 0#64, 0#64, 0#64]) ⋆
              (L0C1PsdOptMem psdPtr psdR psdbR ⋆ Rrem)) mR := by
            dsimp only [RrepCore] at hmR; fperm hmR
          have h2 := sep_mono_r (hPsdRejoin psdR psdbR · hPsdPtR hPsdWfR) h1
          dsimp only [RrepOut]; fperm h2
        clear hmR
        have hWfR0 : L0C1BufsWf ph2.toNat ph3.toNat (l0c1PoolM flagsBit) (l0c1MaxDepth flagsBit)
            sbR := by
          rw [← hPn, ← hPp, ← hPoolMEq, ← hMaxDEq, ← hFm, ← hFd]; exact hWfR
        have hFailPack : ∀ (stF : BwenL0C1StateStruct) (mF : Mem 64), L0C1PtEq stF stInit →
            (array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, 7#64, 0#64, 0#64, 0#64] ⋆
              array64 (workPtr + BitVec.ofNat 64 o3) (l0c1StList stF) ⋆
              array64 stF.pPoolPHi sbR.poolPHiWs ⋆
              cbOutEffSh certPtr workPtr o2 psEff pbR stF sbR cws RtailOut) mF →
            ∀ (ows : List (BitVec 64)) (mF' : Mem 64), ows.length = 8 →
            (array64 workPtr ows ⋆
              array64 (workPtr + BitVec.ofNat 64 o3) (l0c1StList stF) ⋆
              array64 stF.pPoolPHi sbR.poolPHiWs ⋆
              cbOutEffSh certPtr workPtr o2 psEff pbR stF sbR cws RtailOut) mF' →
            ∃ wb' : List UInt8, wb'.length = wb.length ∧
              bytes64 ows = wb'.take 64 ∧
              bytes64 sbR.poolPHiWs = (wb'.drop 64).take (8 * l0c1PoolM flagsBit) ∧
              bytes64 sbR.poolBetaWs = (wb'.drop (64 + 8 * l0c1PoolM flagsBit)).take (8 *
                (l0c1PoolM flagsBit * ph3.toNat)) ∧
              (bytes probPtr pb ⋆ bytes certPtr cb ⋆ bytes workPtr wb' ⋆ R) mF' := by
          intro stF _ hPtF _ ows mF' howL hmF'
          refine hPackCb ows pbR stF sbR mF' howL
            (hPtF.1.trans hF0) (hPtF.2.1.trans hF1) (hPtF.2.2.1.trans hF4)
            (hPtF.2.2.2.1.trans hF5) (hPtF.2.2.2.2.1.trans hF6) (hPtF.2.2.2.2.2.1.trans hF7)
            (hPtF.2.2.2.2.2.2.1.trans hF8) (hPtF.2.2.2.2.2.2.2.1.trans hF9)
            (hPtF.2.2.2.2.2.2.2.2.1.trans hF10) (hPtF.2.2.2.2.2.2.2.2.2.1.trans hF11)
            (hPtF.2.2.2.2.2.2.2.2.2.2.1.trans hF12) (hPtF.2.2.2.2.2.2.2.2.2.2.2.1.trans hF13)
            (hPtF.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hF14)
            (hPtF.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hF15)
            (hPtF.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hF16)
            (hPtF.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hF17)
            hxR hyR hlpR hlnR hrhoR hloR (by rw [← hPp]; exact hhiRL)
            (fun hno => hnoObR (by rw [hFfl]; exact hno)) hWfR0 ?_
          unfold L0C1StateMem BwenL0C1StateMem; rw [l0c1StList_eq]
          unfold cbOutEffSh Shield at hmF'; fperm hmF'
        cases okR
        · have hmRUnp : (array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, 7#64, 0#64,
              0#64, 0#64] ⋆
              array64 (workPtr + BitVec.ofNat 64 o3) (l0c1StList stR) ⋆
              array64 stR.pPoolPHi sbR.poolPHiWs ⋆
              cbOutEffSh certPtr workPtr o2 psEff pbR stR sbR cws RtailOut) mR := by
            unfold L0C1StateMem BwenL0C1StateMem at hmROut; rw [l0c1StList_eq] at hmROut
            dsimp only [RrepOut] at hmROut; unfold cbOutEffSh Shield
            fperm hmROut
          have hPackErr := hFailPack stR mR hPtR hmRUnp
          have hmErrPre : (array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, 7#64, 0#64,
              0#64, 0#64] ⋆
              cell64 (workPtr + BitVec.ofNat 64 o3 + 32#64) stR.cert.err_code ⋆
              Shield (l0c1StErrRest (workPtr + BitVec.ofNat 64 o3) stR ⋆
                array64 stR.pPoolPHi sbR.poolPHiWs ⋆
                cbOutEffSh certPtr workPtr o2 psEff pbR stR sbR cws RtailOut)) mR := by
            rw [l0c1StMem_split_err] at hmRUnp; unfold Shield; fperm hmRUnp
          clear hmRUnp hmROut
          generalize hstPtrR : workPtr + BitVec.ofNat 64 o3 = stPtrR at hmErrPre hPackErr ⊢
          sym => fsteps; tactic =>
            rename_i hmPost
            subst hstPtrR
            refine (hPackErr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, stR.cert.err_code, 0#64,
              0#64, 0#64] _ rfl ?_).elim fun wb' ⟨hwb'L, _, _, _, hwb'M⟩ =>
              hQ 0#64 wb' _ hwb'L (Or.inl rfl) hwb'M (fun h => nomatch h)
            rw [l0c1StMem_split_err]; unfold Shield at hmPost; fperm hmPost
        obtain ⟨hplPos, hplLeM, hlcPos, hmdFin, hCnR, hPoolFinR, ⟨hiR, hboxR, hValR⟩, hInvR⟩ :=
          hRepPost rfl
        rw [hFm] at hplLeM; rw [hFfl] at hlcPos; rw [hFfl, hFk, hFdm, hFm] at hInvR
        sym =>
          fstep; ftactic =>
            refine head_wp_call
              (vs := (workPtr + BitVec.ofNat 64 o2, workPtr + BitVec.ofNat 64 o3, ())) rfl
              (hCertUnseenX _ mR _ X
                ⟨psEff, pbR, unifiedProbWithHi P hiR hboxR, stR, sbR, RrepOut, hmROut, hValR,
                  by rw [hPtR.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
                    hPtR.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact hWfR,
                  hCnR,
                  fun okU stU mU hPtU hplU _ _ _ hlcU hmdU hmU hPostU => ?_⟩)
            have hPtUR := l0c1PtEq_trans hPtU hPtR
            have hmUUnp : (array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, 7#64, 0#64,
                0#64, 0#64] ⋆
                array64 (workPtr + BitVec.ofNat 64 o3) (l0c1StList stU) ⋆
                array64 stU.pPoolPHi sbR.poolPHiWs ⋆
                cbOutEffSh certPtr workPtr o2 psEff pbR stU sbR cws RtailOut) mU := by
              unfold L0C1StateMem BwenL0C1StateMem at hmU; rw [l0c1StList_eq] at hmU
              dsimp only [RrepOut] at hmU; unfold cbOutEffSh Shield; exact sep_cast hmU (by fperm)
            have hPackU := hFailPack stU mU hPtUR hmUUnp
            clear hmU
            cases okU
            · have hmErrPre : (array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, 7#64,
                  0#64, 0#64, 0#64] ⋆
                  cell64 (workPtr + BitVec.ofNat 64 o3 + 32#64) stU.cert.err_code ⋆
                  Shield (l0c1StErrRest (workPtr + BitVec.ofNat 64 o3) stU ⋆
                    array64 stU.pPoolPHi sbR.poolPHiWs ⋆
                    cbOutEffSh certPtr workPtr o2 psEff pbR stU sbR cws RtailOut)) mU := by
                rw [l0c1StMem_split_err] at hmUUnp; unfold Shield; exact sep_cast hmUUnp (by fperm)
              clear hmUUnp
              generalize hstPtrU : workPtr + BitVec.ofNat 64 o3 = stPtrU at hmErrPre hPackU ⊢
              sym => fsteps; tactic =>
                rename_i hmPost
                subst hstPtrU
                refine (hPackU [0#64, ivNInfBits, ivPInfBits, ivPInfBits, stU.cert.err_code, 0#64,
                  0#64, 0#64] _ rfl ?_).elim fun wb' ⟨hwb'L, _, _, _, hwb'M⟩ =>
                  hQ 0#64 wb' _ hwb'L (Or.inl rfl) hwb'M (fun h => nomatch h)
                rw [l0c1StMem_split_err]; unfold Shield at hmPost; exact sep_cast hmPost (by fperm)
            have hXFinP : ∀ (i : Fin P.n) (j : Fin P.p),
                f64IsFinite (pbP.xWs.getD (j.val * P.n + i.val) 0#64) = true := by
              have h := hPostU rfl; rw [hxR] at h; exact h
            have hDecP : decodeProbWords pws = some P :=
              exists_decodeProbWords_of_validated_allXFin hLayout hValP hXFinP
            have hPostRep := cb_after_replay_wp (X := X) hSubHi hLayout hValP hDecP
              (by rw [← hNcEq]; exact hValidP) hLam0Fin hpwsB hcwsB
              hcwsGe8 hMagic hVer hTolF hTolNN hFlagsMask hM1 hMM hd1 hdM hDminOk hkLeP
              hPp hPoolMEq ⟨hCertSp.1, hCertSp.2.1, hCertSp.2.2.1, hCertSp.2.2.2.1, trivial⟩
              (by rw [hFm, hFd, hMaxDEq] at hWfR; exact hWfR)
              (hplU ▸ hplPos) (hplU ▸ hplLeM) (hlcU ▸ hlcPos) (hmdU ▸ hmdFin)
              (hplU ▸ hPoolFinR) (hplU ▸ hInvR)
              hFlagsEq hKEq hDminEq hmUUnp hPackU hQ
            dsimp only
            sym =>
              fstep; tactic => subst hkRep; exact hPostRep
  · have hjLt : jBV.toNat < ph3.toNat := Nat.lt_of_not_ge hjDone
    have hj1 := bv64_add1_toNat jBV (Nat.lt_of_le_of_lt hjLt (Nat.lt_of_le_of_lt hpM (by decide)))
    have hStrGe : ph3.toNat ≤ bwenAlign8 ph3.toNat := nat_bwenAlign8_le ph3.toNat
    have hjLtLen : jBV.toNat < cnOk.length := hcnOkL ▸ Nat.lt_of_lt_of_le hjLt hStrGe
    rw [hF6] at hmC
    sym =>
      fsteps_nogrp
      · tactic => rw [hj1]; exact Nat.sub_lt_sub_left hjLt (Nat.lt_succ_self _)
      · tactic =>
          rename_i pk hpk _ hmPost
          refine ⟨pk, by rw [hF6]; fperm hmPost,
            by rw [hpk, List.length_set, hcnOkL], by rw [hj1]; exact hjLt, fun k hk => ?_⟩
          rw [hj1] at hk; rw [hpk, FrameHelpers.list_set_getD_eq _ _ _ _ _ hjLtLen]
          by_cases hkj : k = jBV.toNat
          · rw [ite_eq_left hkj]
          · rw [ite_eq_right hkj]
            exact hcnZero k (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hk) hkj)

#assert_std3 cb_mk_pack_rtail_any
#assert_std3 cb_psd_init_wp
#assert_std3 cb_after_cs_wp

end LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.DepthPsdCheckBytes
