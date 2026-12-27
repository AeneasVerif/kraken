/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_4Bio.KahnProj

/-!
# 4-Core Epoch Composition & Full `Ed4KahnSpec` Instantiation (`Ed25519_4Bio.KahnCompose`)

Composes the 5 decidably certified epochs of `KahnEpochs` + `KahnProj` across all 21 comb rounds
and all 19+1 SafeGCD rounds + Phase 5, matches `commProj` against all 4 verified RV32IMC+Zmmul+BIO
firmware drivers (`c0_driver_exec`, `c1_full_exec`, `core2_full_exec`, `core3_full_exec`), and
exports:
1. `ed4KahnSpec`: full `Ed4KahnSpec` instantiation for `ed25519_4bio` Phase A (`r < 2^256`),
2. `ed25519_4bio_kahn_progress`: decidable-certificate-backed arbitrary-interleaving progress
   feeding directly into `ed4Kahn_fair_terminates_of_coreFair` (`CoreFair`),
3. `ed4KahnSpec_coreAt_meta`: step-level `pc`/`pendingWb`/`coreImemLoaded` metadata for the
   full-run 4-core `qPicoRv32` RTL lift.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_4Bio

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio (p25519Words)

/-! ## 1. Inductive Lockstep Comb-Loop Epoch Chain (`ed4CombChain_build`) -/

private structure PendingLo where
  idx : Fin 32
  neg : Bool
  pIn : Ed4PointWords
  pOut : Ed4PointWords
  c0m : C0MaddIn
  c1m : C1MaddIn
  cVal : List (BitVec 32)
  eVal : List (BitVec 32)
  hVal : List (BitVec 32)
  hIn : pIn.Valid
  hStep : ed4StepMadd 0 idx neg pIn = (pOut, c0m, c1m, cVal, eVal, hVal)

private theorem pendingLo_parts (pl : PendingLo) :
    let U0 := if pl.neg then pfAdd8 pl.pIn.X pl.pIn.Y else pfSub8 pl.pIn.Y pl.pIn.X
    let U1 := if pl.neg then pfSub8 pl.pIn.X pl.pIn.Y else pfAdd8 pl.pIn.Y pl.pIn.X
    let M0 := reduce512_8 (win4Mul16 U0 (coreTblWords 0 0 pl.idx))
    let M1 := reduce512_8 (win4Mul16 U1 (coreTblWords 1 0 pl.idx))
    let D := pfDbl8 pl.pIn.Z
    let F := if pl.neg then pfAdd8 D pl.cVal else pfSub8 D pl.cVal
    let G := if pl.neg then pfSub8 D pl.cVal else pfAdd8 D pl.cVal
    M0.length = 8 ∧ M1.length = 8 ∧ pl.cVal.length = 8 ∧ F.length = 8 ∧ G.length = 8 ∧
    pl.pOut.Valid ∧ pl.c0m.Valid ∧ pl.c1m.Valid ∧
    pl.c0m = ⟨pl.idx, pl.neg, pl.pIn.Y, M1, F⟩ ∧
    pl.c1m = ⟨pl.idx, pl.neg, pl.pIn.X, M0, G⟩ ∧
    c0MaddEval 0 pl.c0m pl.pIn.X = pl.pOut.X ∧
    c1MaddY 0 pl.c1m pl.pIn.Y = pl.pOut.Y ∧
    pl.cVal = reduce512_8 (win4Mul16 pl.pIn.T (coreTblWords 3 0 pl.idx)) ∧
    reduce512_8 (win4Mul16 F G) = pl.pOut.Z := by
  have hst := pl.hStep
  unfold ed4StepMadd at hst
  dsimp only at hst
  have ⟨hpX, hpY, hpZ, hpT⟩ := pl.hIn
  simp only [Prod.mk.injEq] at hst
  rcases hst with ⟨h1, h2, h3, h4, h5, h6⟩
  let U0 := if pl.neg then pfAdd8 pl.pIn.X pl.pIn.Y else pfSub8 pl.pIn.Y pl.pIn.X
  let U1 := if pl.neg then pfSub8 pl.pIn.X pl.pIn.Y else pfAdd8 pl.pIn.Y pl.pIn.X
  have hU0 : U0.length = 8 := by
    dsimp only [U0]
    cases pl.neg
    · exact pfSub8_len' hpY hpX
    · exact pfAdd8_len' hpX hpY
  have hU1 : U1.length = 8 := by
    dsimp only [U1]
    cases pl.neg
    · exact pfAdd8_len' hpY hpX
    · exact pfSub8_len' hpX hpY
  let M0 := reduce512_8 (win4Mul16 U0 (coreTblWords 0 0 pl.idx))
  let M1 := reduce512_8 (win4Mul16 U1 (coreTblWords 1 0 pl.idx))
  have hM0 : M0.length = 8 := mul8_len' hU0 (coreTblWords_len 0 0 pl.idx rfl)
  have hM1 : M1.length = 8 := mul8_len' hU1 (coreTblWords_len 1 0 pl.idx rfl)
  have hE : (if pl.neg then pfAdd8 M0 M1 else pfSub8 M1 M0).length = 8 := by
    cases pl.neg
    · exact pfSub8_len' hM1 hM0
    · exact pfAdd8_len' hM0 hM1
  have hH : (if pl.neg then pfSub8 M0 M1 else pfAdd8 M1 M0).length = 8 := by
    cases pl.neg
    · exact pfAdd8_len' hM1 hM0
    · exact pfSub8_len' hM0 hM1
  let C := reduce512_8 (win4Mul16 pl.pIn.T (coreTblWords 3 0 pl.idx))
  have hC : C.length = 8 := mul8_len' hpT (coreTblWords_len 3 0 pl.idx rfl)
  have hD : (pfDbl8 pl.pIn.Z).length = 8 := pfDbl8_len' hpZ
  have hF : (if pl.neg then pfAdd8 (pfDbl8 pl.pIn.Z) C else pfSub8 (pfDbl8 pl.pIn.Z) C).length =
    8 := by
    cases pl.neg
    · exact pfSub8_len' hD hC
    · exact pfAdd8_len' hD hC
  have hG : (if pl.neg then pfSub8 (pfDbl8 pl.pIn.Z) C else pfAdd8 (pfDbl8 pl.pIn.Z) C).length =
    8 := by
    cases pl.neg
    · exact pfAdd8_len' hD hC
    · exact pfSub8_len' hD hC
  rw [← h1, ← h2, ← h3, ← h4]
  refine ⟨hM0, hM1, hC, hF, hG,
    ⟨mul8_len' hF hE, mul8_len' hG hH, mul8_len' hF hG, mul8_len' hH hE⟩,
    ⟨hpY, hM1, hF⟩, ⟨hpX, hM0, hG⟩, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem ep1_post_quiet (st : FifoId → List (BitVec 32)) (sh : BioSharedState) :
    HBPost ep1Spec st sh → ShQuiet sh :=
  shQuiet_of_hbPost_eq ep1Spec st ep1Spec_meta.2.2.2.2.1 ep1Spec_meta.2.2.2.2.2.1 sh

private theorem epLoDbl_post_quiet (st : FifoId → List (BitVec 32)) (sh : BioSharedState) :
    HBPost epLoDblSpec st sh → ShQuiet sh :=
  shQuiet_of_hbPost_eq epLoDblSpec st epLoDblSpec_meta.2.2.2.2.1 epLoDblSpec_meta.2.2.2.2.2.1 sh

private theorem epHi_post_quiet (st : FifoId → List (BitVec 32)) (sh : BioSharedState) :
    HBPost epHiSpec st sh → ShQuiet sh :=
  shQuiet_of_hbPost_eq epHiSpec st epHiSpec_meta.2.2.2.2.1 epHiSpec_meta.2.2.2.2.2.1 sh

private theorem epLoFinal_post_quiet (st : FifoId → List (BitVec 32)) (sh : BioSharedState) :
    HBPost epLoFinalSpec st sh → ShQuiet sh :=
  shQuiet_of_hbPost_eq epLoFinalSpec st epLoFinalSpec_meta.2.2.2.2.1 epLoFinalSpec_meta.2.2.2.2.2.1
    sh

private theorem hbNextBlocked_comb_gate (spec : HBSpec)
    (hBar : spec.barrier 0 = .evWait 6 ∧ spec.barrier 1 = .evWait 7 ∧
      spec.barrier 2 = .last ∧ spec.barrier 3 = .evWait 9)
    (ops : CoreId → List BioIoOp) {t0 t1 t3 : List BioIoOp}
    (h0 : ops 0 = .evWait 64#32 :: t0) (h1 : ops 1 = .evWait 128#32 :: t1)
    (h2 : 0 < (ops 2).length) (h3 : ops 3 = .evWait 512#32 :: t3) :
    ∃ hNE : ∀ cid, 0 < (ops cid).length,
      ∀ cid, HBNextBlocked spec cid ((ops cid)[0]'(hNE cid)) := by
  have hNE : ∀ cid, 0 < (ops cid).length := fun cid => by
    rcases cid with ⟨n, hn⟩
    match n, hn with
    | 0, _ => rw [show (⟨0, _⟩ : CoreId) = 0 from rfl, h0]; exact Nat.zero_lt_succ _
    | 1, _ => rw [show (⟨1, _⟩ : CoreId) = 1 from rfl, h1]; exact Nat.zero_lt_succ _
    | 2, _ => exact h2
    | 3, _ => rw [show (⟨3, _⟩ : CoreId) = 3 from rfl, h3]; exact Nat.zero_lt_succ _
  refine ⟨hNE, fun cid => ?_⟩
  rcases cid with ⟨n, hn⟩
  match n, hn with
  | 0, _ =>
    rw [show (⟨0, _⟩ : CoreId) = 0 from rfl]
    unfold HBNextBlocked; rw [hBar.1]; simp [h0]; rfl
  | 1, _ =>
    rw [show (⟨1, _⟩ : CoreId) = 1 from rfl]
    unfold HBNextBlocked; rw [hBar.2.1]; simp [h1]; rfl
  | 2, _ =>
    rw [show (⟨2, _⟩ : CoreId) = 2 from rfl]
    unfold HBNextBlocked; rw [hBar.2.2.1]; trivial
  | 3, _ =>
    rw [show (⟨3, _⟩ : CoreId) = 3 from rfl]
    unfold HBNextBlocked; rw [hBar.2.2.2]; simp [h3]; rfl

private theorem ed4CombLoop_l2_length (bs : List (BitVec 32)) :
    ∀ (k : Nat) (p : Ed4PointWords), (ed4CombLoop bs k p).2.2.2.1.length = k
  | 0, _ => rfl
  | k + 1, p => by
    simp only [ed4CombLoop, List.length_cons]
    exact congrArg (· + 1) (ed4CombLoop_l2_length bs k (ed4StepCombRound bs k p).1)

private theorem ed4CombChain_build (bs : List (BitVec 32)) :
    ∀ (k : Nat) (pl : PendingLo),
      let (pEnd, cr0, cr1, cr2, cr3) := ed4CombLoop bs k pl.pOut
      ∃ (e : KahnEpoch),
        (∀ sh, ShQuiet sh → e.pre sh) ∧
        (∀ sh, e.post sh → ShQuiet sh) ∧
        (∀ cid op, op ∈ e.ops cid → op ≠ .halt) ∧
        (∀ cid, ∃ h0 : 0 < (e.ops cid).length,
          HBNextBlocked ep1Spec cid ((e.ops cid)[0]'h0)) ∧
        (∀ cid op, HBNextBlocked epLoFinalSpec cid op → e.nextBlocked cid op) ∧
        e.ops 0 = commProj (c0MaddInTr 0 pl.c0m pl.pIn.X) ++
          commProj (c0CombLoopTr cr0 pl.pOut.X) ∧
        e.ops 1 = commProj (c1MaddInTr 0 pl.c1m pl.pIn.Y) ++
          commProj (c1CombLoopTr cr1 pl.pOut.Y) ∧
        e.ops 2 = commProj (c2BcastCmdTr (mkCombCmd 0 pl.idx pl.neg) ++
          c2MaddTr pl.neg false (k ≠ 0) true pl.pIn.Z pl.cVal) ++
          commProj (c2CombLoopTrace bs pl.pOut.Z cr2).1 ∧
        e.ops 3 = commProj (c3MaddS1Tr (mkCombCmd 0 pl.idx pl.neg) pl.cVal) ++
          commProj ((cr3.map c3CombRoundTr).flatten) ∧
        (c0CombLoopEval cr0 pl.pOut.X = pEnd.X ∧
         c1CombLoopEval cr1 pl.pOut.Y = pEnd.Y ∧
         (c2CombLoopTrace bs pl.pOut.Z cr2).2 = pEnd.Z ∧
         pEnd.Valid) := by
  intro k
  induction k with
  | zero =>
    intro pl
    dsimp only [ed4CombLoop]
    have hp := pendingLo_parts pl
    let U0 := if pl.neg then pfAdd8 pl.pIn.X pl.pIn.Y else pfSub8 pl.pIn.Y pl.pIn.X
    let U1 := if pl.neg then pfSub8 pl.pIn.X pl.pIn.Y else pfAdd8 pl.pIn.Y pl.pIn.X
    let M0 := reduce512_8 (win4Mul16 U0 (coreTblWords 0 0 pl.idx))
    let M1 := reduce512_8 (win4Mul16 U1 (coreTblWords 1 0 pl.idx))
    let D := pfDbl8 pl.pIn.Z
    let F := if pl.neg then pfAdd8 D pl.cVal else pfSub8 D pl.cVal
    let G := if pl.neg then pfSub8 D pl.cVal else pfAdd8 D pl.cVal
    let cmd := mkCombCmd 0 pl.idx pl.neg
    let ep := mkEpLoFinal cmd pl.pIn.X pl.pIn.Y M0 M1 pl.cVal F G
      pl.hIn.1 pl.hIn.2.1 hp.1 hp.2.1 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2.1
    have hM := epLoFinal_ops_match cmd pl.pIn.X pl.pIn.Y M0 M1 pl.cVal F G
      pl.hIn.1 pl.hIn.2.1 hp.1 hp.2.1 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2.1
    have h0Eq : ep.ops 0 = commProj (c0MaddInTr 0 pl.c0m pl.pIn.X) := by
      have hc0 := commProj_c0Madd 0 pl.c0m pl.pIn.X pl.hIn.1 hp.2.2.2.2.2.2.1
      rw [hp.2.2.2.2.2.2.2.2.1] at hc0
      dsimp only [Fin.val_zero] at hc0
      simp only [show (0 : Nat) ≠ 1 by decide, ↓reduceIte, List.append_nil] at hc0
      rw [hM.1, hp.2.2.2.2.2.2.2.2.1, hc0]
    have h1Eq : ep.ops 1 = commProj (c1MaddInTr 0 pl.c1m pl.pIn.Y) := by
      have hc1 := commProj_c1Madd 0 pl.c1m pl.pIn.Y pl.hIn.2.1 hp.2.2.2.2.2.2.2.1
      rw [hp.2.2.2.2.2.2.2.2.2.1] at hc1
      dsimp only [Fin.val_zero] at hc1
      simp only [show (0 : Nat) ≠ 1 by decide, ↓reduceIte, List.append_nil] at hc1
      rw [hM.2.1, hp.2.2.2.2.2.2.2.2.2.1, hc1]
    have h2Eq : ep.ops 2 = commProj (c2BcastCmdTr cmd ++
        c2MaddTr pl.neg false (0 ≠ 0) true pl.pIn.Z pl.cVal) := by
      rw [hM.2.2.1, commProj_append, commProj_c2Madd pl.neg false _ true hp.2.2.1]
      simp only [Bool.false_eq_true, ↓reduceIte,
        List.append_nil, List.append_assoc,
        show commProj (c2BcastCmdTr cmd) =
          [.fifoPush 0 cmd, .fifoPush 1 cmd, .fifoPush 3 cmd, .evSet 704#24] from rfl]
      rfl
    have h3Eq : ep.ops 3 = commProj (c3MaddS1Tr cmd pl.cVal) := by
      rw [hM.2.2.2, commProj_c3MaddS1 cmd hp.2.2.1]
    have ⟨hNE, hGate⟩ := hbNextBlocked_comb_gate ep1Spec
      ⟨ep1Spec_barrier 0, ep1Spec_barrier 1, ep1Spec_barrier 2, ep1Spec_barrier 3⟩ ep.ops
      hM.1 hM.2.1 (by rw [hM.2.2.1]; exact Nat.zero_lt_succ _) hM.2.2.2
    refine ⟨ep,
      fun sh h => by
        dsimp only [ep, mkEpLoFinal]; rw [hbEpoch_pre]
        exact hbPre_of_shQuiet epLoFinalSpec _ epLoFinalSpec_initWr sh h,
      fun sh h => by
        dsimp only [ep, mkEpLoFinal] at h; rw [hbEpoch_post] at h
        exact epLoFinal_post_quiet _ sh h,
      fun cid op hmem => by
        dsimp only [ep, mkEpLoFinal] at hmem; rw [hbEpoch_ops] at hmem
        exact noHalt_of_symOps epLoFinalSpec _ epLoFinalSpec_meta.2.2.2.2.2.2 cid op hmem,
      fun cid => ⟨hNE cid, hGate cid⟩,
      fun cid op h => by dsimp only [ep, mkEpLoFinal]; rw [hbEpoch_nextBlocked]; exact h,
      by rw [h0Eq]; simp only [c0CombLoopTr, commProj_nil, List.append_nil],
      by rw [h1Eq]; simp only [c1CombLoopTr, commProj_nil, List.append_nil],
      by rw [h2Eq]; simp only [c2CombLoopTrace, commProj_nil, List.append_nil]; rfl,
      by rw [h3Eq]; simp only [List.map_nil, List.flatten_nil, commProj_nil, List.append_nil]; rfl,
      ⟨rfl, rfl, rfl, hp.2.2.2.2.2.1⟩⟩
  | succ k ih =>
    intro pl
    dsimp only [ed4CombLoop, ed4StepCombRound]
    have hp := pendingLo_parts pl
    rcases hdbl : ed4StepDbl pl.pOut with ⟨Pdbl, A, B, Gneg, H', F', Eneg⟩
    let idxHi := ed4CombIdx bs 1 k
    let negHi := c2CmdNeg bs 1 k
    rcases hmHi : ed4StepMadd 1 idxHi negHi Pdbl with ⟨Phi, c0Hi, c1Hi, cHi, eHi, hHi⟩
    let idxLo := ed4CombIdx bs 0 k
    let negLo := c2CmdNeg bs 0 k
    rcases hmLo : ed4StepMadd 0 idxLo negLo Phi with ⟨Plo, c0Lo, c1Lo, cLo, eLo, hLo⟩
    have hdUnf := hdbl
    unfold ed4StepDbl at hdUnf
    dsimp only at hdUnf
    simp only [Prod.mk.injEq] at hdUnf
    rcases hdUnf with ⟨hPdbl, hAeq, hBeq, hGeq, hHeq, hFeq, hEeq⟩
    have hPoV := hp.2.2.2.2.2.1
    have hAL : A.length = 8 := hAeq ▸ mul8_len' hPoV.1 hPoV.1
    have hBL : B.length = 8 := hBeq ▸ mul8_len' hPoV.2.1 hPoV.2.1
    have hZ2L : (reduce512_8 (win4Mul16 pl.pOut.Z pl.pOut.Z)).length = 8 :=
      mul8_len' hPoV.2.2.1 hPoV.2.2.1
    have hCDblL : (pfDbl8 (reduce512_8 (win4Mul16 pl.pOut.Z pl.pOut.Z))).length = 8 :=
      pfDbl8_len' hZ2L
    have hXYL : (pfAdd8 pl.pOut.X pl.pOut.Y).length = 8 := pfAdd8_len' hPoV.1 hPoV.2.1
    have hSL : (reduce512_8 (win4Mul16 (pfAdd8 pl.pOut.X pl.pOut.Y)
        (pfAdd8 pl.pOut.X pl.pOut.Y))).length = 8 := mul8_len' hXYL hXYL
    have hH'L : H'.length = 8 := hHeq ▸ pfAdd8_len' (hBeq ▸ hBL) (hAeq ▸ hAL)
    have hGnL : Gneg.length = 8 := hGeq ▸ pfSub8_len' (hBeq ▸ hBL) (hAeq ▸ hAL)
    have hF'L : F'.length = 8 := hFeq ▸ pfSub8_len' hCDblL (hGeq ▸ hGnL)
    have hEnL : Eneg.length = 8 := hEeq ▸ pfSub8_len' hSL (hHeq ▸ hH'L)
    have hPdblV : Pdbl.Valid := hPdbl ▸
      ⟨mul8_len' (hEeq ▸ hEnL) (hFeq ▸ hF'L), mul8_len' (hGeq ▸ hGnL) (hHeq ▸ hH'L),
       mul8_len' (hFeq ▸ hF'L) (hGeq ▸ hGnL), mul8_len' (hEeq ▸ hEnL) (hHeq ▸ hH'L)⟩
    have hmHiUnf := hmHi
    unfold ed4StepMadd at hmHiUnf
    dsimp only at hmHiUnf
    simp only [Prod.mk.injEq] at hmHiUnf
    rcases hmHiUnf with ⟨hPhi, hC0Hi, hC1Hi, hCHi, hEHi, hHHi⟩
    have hU0h : (if negHi then pfAdd8 Pdbl.X Pdbl.Y else pfSub8 Pdbl.Y Pdbl.X).length = 8 := by
      cases negHi
      · exact pfSub8_len' hPdblV.2.1 hPdblV.1
      · exact pfAdd8_len' hPdblV.1 hPdblV.2.1
    have hU1h : (if negHi then pfSub8 Pdbl.X Pdbl.Y else pfAdd8 Pdbl.Y Pdbl.X).length = 8 := by
      cases negHi
      · exact pfAdd8_len' hPdblV.2.1 hPdblV.1
      · exact pfSub8_len' hPdblV.1 hPdblV.2.1
    have hM0hL : (reduce512_8 (win4Mul16 _ (coreTblWords 0 1 idxHi))).length = 8 :=
      mul8_len' hU0h (coreTblWords_len 0 1 idxHi rfl)
    have hM1hL : (reduce512_8 (win4Mul16 _ (coreTblWords 1 1 idxHi))).length = 8 :=
      mul8_len' hU1h (coreTblWords_len 1 1 idxHi rfl)
    have hEHiL : eHi.length = 8 := hEHi ▸ by
      cases hNeg : negHi
      · exact pfSub8_len' (by simpa [hNeg] using hM1hL) (by simpa [hNeg] using hM0hL)
      · exact pfAdd8_len' (by simpa [hNeg] using hM0hL) (by simpa [hNeg] using hM1hL)
    have hHHiL : hHi.length = 8 := hHHi ▸ by
      cases hNeg : negHi
      · exact pfAdd8_len' (by simpa [hNeg] using hM1hL) (by simpa [hNeg] using hM0hL)
      · exact pfSub8_len' (by simpa [hNeg] using hM0hL) (by simpa [hNeg] using hM1hL)
    have hCHiL : cHi.length = 8 := hCHi ▸ mul8_len' hPdblV.2.2.2 (coreTblWords_len 3 1 idxHi rfl)
    have hDhL : (pfDbl8 Pdbl.Z).length = 8 := pfDbl8_len' hPdblV.2.2.1
    have hFhL : (if negHi then pfAdd8 (pfDbl8 Pdbl.Z)
      (reduce512_8 (win4Mul16 Pdbl.T (coreTblWords 3 1 idxHi)))
        else pfSub8 (pfDbl8 Pdbl.Z)
          (reduce512_8 (win4Mul16 Pdbl.T (coreTblWords 3 1 idxHi)))).length = 8 := by
      cases negHi
      · exact pfSub8_len' hDhL (hCHi ▸ hCHiL)
      · exact pfAdd8_len' hDhL (hCHi ▸ hCHiL)
    have hGhL : (if negHi then pfSub8 (pfDbl8 Pdbl.Z)
      (reduce512_8 (win4Mul16 Pdbl.T (coreTblWords 3 1 idxHi)))
        else pfAdd8 (pfDbl8 Pdbl.Z)
          (reduce512_8 (win4Mul16 Pdbl.T (coreTblWords 3 1 idxHi)))).length = 8 := by
      cases negHi
      · exact pfAdd8_len' hDhL (hCHi ▸ hCHiL)
      · exact pfSub8_len' hDhL (hCHi ▸ hCHiL)
    have hPhiV : Phi.Valid := hPhi ▸
      ⟨mul8_len' hFhL (hEHi ▸ hEHiL), mul8_len' hGhL (hHHi ▸ hHHiL),
       mul8_len' hFhL hGhL, mul8_len' (hHHi ▸ hHHiL) (hEHi ▸ hEHiL)⟩
    let U0p := if pl.neg then pfAdd8 pl.pIn.X pl.pIn.Y else pfSub8 pl.pIn.Y pl.pIn.X
    let U1p := if pl.neg then pfSub8 pl.pIn.X pl.pIn.Y else pfAdd8 pl.pIn.Y pl.pIn.X
    let M0p := reduce512_8 (win4Mul16 U0p (coreTblWords 0 0 pl.idx))
    let M1p := reduce512_8 (win4Mul16 U1p (coreTblWords 1 0 pl.idx))
    let Dp := pfDbl8 pl.pIn.Z
    let Fp := if pl.neg then pfAdd8 Dp pl.cVal else pfSub8 Dp pl.cVal
    let Gp := if pl.neg then pfSub8 Dp pl.cVal else pfAdd8 Dp pl.cVal
    let cmdPrev := mkCombCmd 0 pl.idx pl.neg
    let epLD := mkEpLoDbl cmdPrev pl.pIn.X pl.pIn.Y M0p M1p pl.cVal Fp Gp
      pl.pOut.X pl.pOut.Y A B Gneg F' H' Eneg
      pl.hIn.1 pl.hIn.2.1 hp.1 hp.2.1 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2.1
      hPoV.1 hPoV.2.1 hAL hBL hGnL hF'L hH'L hEnL
    let U0h := if negHi then pfAdd8 Pdbl.X Pdbl.Y else pfSub8 Pdbl.Y Pdbl.X
    let U1h := if negHi then pfSub8 Pdbl.X Pdbl.Y else pfAdd8 Pdbl.Y Pdbl.X
    let M0h := reduce512_8 (win4Mul16 U0h (coreTblWords 0 1 idxHi))
    let M1h := reduce512_8 (win4Mul16 U1h (coreTblWords 1 1 idxHi))
    let Dh := pfDbl8 Pdbl.Z
    let Fh := if negHi then pfAdd8 Dh cHi else pfSub8 Dh cHi
    let Gh := if negHi then pfSub8 Dh cHi else pfAdd8 Dh cHi
    let cmdHi := mkCombCmd 1 idxHi negHi
    let epH := mkEpHi cmdHi Pdbl.X Pdbl.Y M0h M1h eHi hHi cHi Fh Gh
      hPdblV.1 hPdblV.2.1 hM0hL hM1hL hEHiL hHHiL hCHiL
      (by dsimp only [Fh, Dh]; rw [← hCHi]; exact hFhL)
      (by dsimp only [Gh, Dh]; rw [← hCHi]; exact hGhL)
    have hMLD := epLoDbl_ops_match cmdPrev pl.pIn.X pl.pIn.Y M0p M1p pl.cVal Fp Gp
      pl.pOut.X pl.pOut.Y A B Gneg F' H' Eneg
      pl.hIn.1 pl.hIn.2.1 hp.1 hp.2.1 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2.1
      hPoV.1 hPoV.2.1 hAL hBL hGnL hF'L hH'L hEnL
    have hMH := epHi_ops_match cmdHi Pdbl.X Pdbl.Y M0h M1h eHi hHi cHi Fh Gh
      hPdblV.1 hPdblV.2.1 hM0hL hM1hL hEHiL hHHiL hCHiL
      (by dsimp only [Fh, Dh]; rw [← hCHi]; exact hFhL)
      (by dsimp only [Gh, Dh]; rw [← hCHi]; exact hGhL)
    let plNext : PendingLo := ⟨idxLo, negLo, Phi, Plo, c0Lo, c1Lo, cLo, eLo, hLo, hPhiV, hmLo⟩
    have hRec := ih plNext
    rcases hcl : ed4CombLoop bs k Plo with ⟨pEnd, l0, l1, l2, l3⟩
    dsimp only [plNext] at hRec
    rw [hcl] at hRec
    obtain ⟨eRest, hRPre, hRPost, hRNoHalt, hRGate, hRNextB, hR0, hR1, hR2, hR3, hREval⟩ := hRec
    have ⟨hNE_H, hG_LDH⟩ := hbNextBlocked_comb_gate epLoDblSpec
      ⟨epLoDblSpec_barrier 0, epLoDblSpec_barrier 1, epLoDblSpec_barrier 2, epLoDblSpec_barrier 3⟩
      epH.ops hMH.1 hMH.2.1 (by rw [hMH.2.2.1]; exact Nat.zero_lt_succ _) hMH.2.2.2
    let eLDH := epLD.seq epH
      (fun sh h => by
        dsimp only [epLD, mkEpLoDbl] at h; rw [hbEpoch_post] at h
        dsimp only [epH, mkEpHi]; rw [hbEpoch_pre]
        exact hbPre_of_shQuiet epHiSpec _ epHiSpec_initWr sh (epLoDbl_post_quiet _ sh h))
      (fun cid op hmem => by
        dsimp only [epLD, mkEpLoDbl] at hmem; rw [hbEpoch_ops] at hmem
        exact noHalt_of_symOps epLoDblSpec _ epLoDblSpec_meta.2.2.2.2.2.2 cid op hmem)
      hNE_H (fun cid => by dsimp only [epLD, mkEpLoDbl]; rw [hbEpoch_nextBlocked]; exact hG_LDH cid)
    have hNE_R : ∀ cid, 0 < (eRest.ops cid).length := fun cid => (hRGate cid).1
    have hG_HR : ∀ cid, eLDH.nextBlocked cid ((eRest.ops cid)[0]'(hNE_R cid)) := fun cid => by
      dsimp only [eLDH]; rw [KahnEpoch.seq_nextBlocked]
      dsimp only [epH, mkEpHi]; rw [hbEpoch_nextBlocked]
      exact (hRGate cid).2
    let eAll := eLDH.seq eRest
      (fun sh h => by
        dsimp only [eLDH] at h; rw [KahnEpoch.seq_post] at h
        dsimp only [epH, mkEpHi] at h; rw [hbEpoch_post] at h
        exact hRPre sh (epHi_post_quiet _ sh h))
      (fun cid op hmem => by
        dsimp only [eLDH] at hmem; rw [KahnEpoch.seq_ops] at hmem
        rcases List.mem_append.mp hmem with h1 | h2
        · dsimp only [epLD, mkEpLoDbl] at h1; rw [hbEpoch_ops] at h1
          exact noHalt_of_symOps epLoDblSpec _ epLoDblSpec_meta.2.2.2.2.2.2 cid op h1
        · dsimp only [epH, mkEpHi] at h2; rw [hbEpoch_ops] at h2
          exact noHalt_of_symOps epHiSpec _ epHiSpec_meta.2.2.2.2.2.2 cid op h2)
      hNE_R hG_HR
    have ⟨hNE_LD, hG_1LD⟩ := hbNextBlocked_comb_gate ep1Spec
      ⟨ep1Spec_barrier 0, ep1Spec_barrier 1, ep1Spec_barrier 2, ep1Spec_barrier 3⟩ epLD.ops
      hMLD.1 hMLD.2.1 (by rw [hMLD.2.2.1]; exact Nat.zero_lt_succ _) hMLD.2.2.2
    have hl2Len : l2.length = k := by
      have h := ed4CombLoop_l2_length bs k Plo
      rw [hcl] at h
      exact h
    have hC0HiV : c0Hi.Valid := hC0Hi ▸ ⟨hPdblV.2.1, hM1hL, hFhL⟩
    have hC1HiV : c1Hi.Valid := hC1Hi ▸ ⟨hPdblV.1, hM0hL, hGhL⟩
    have hC0HiEval : c0MaddEval 1 c0Hi Pdbl.X = Phi.X := by rw [← hC0Hi, ← hPhi]; rfl
    have hC1HiEval : c1MaddY 1 c1Hi Pdbl.Y = Phi.Y := by rw [← hC1Hi, ← hPhi]; rfl
    have hPdblX : reduce512_8 (win4Mul16 Eneg F') = Pdbl.X := by rw [← hPdbl, ← hEeq, ← hFeq]
    have hPdblY : (c1PtDblEval pl.pOut.Y A Gneg).2.2 = Pdbl.Y := by
      dsimp only [c1PtDblEval]
      rw [← hPdbl, ← hAeq, ← hGeq]
    have hFeq' : pfSub8 (pfDbl8 (reduce512_8 (win4Mul16 pl.pOut.Z pl.pOut.Z))) Gneg = F' := by
      rw [← hFeq, ← hGeq]
    have hZdEq : reduce512_8 (win4Mul16 F' Gneg) = Pdbl.Z := by
      rw [← hPdbl, ← hFeq, ← hGeq]
    have hZhiEq : reduce512_8 (win4Mul16
        (if c2CmdNeg bs 1 k then pfAdd8 (pfDbl8 Pdbl.Z) cHi else pfSub8 (pfDbl8 Pdbl.Z) cHi)
        (if c2CmdNeg bs 1 k then pfSub8 (pfDbl8 Pdbl.Z) cHi else pfAdd8 (pfDbl8 Pdbl.Z) cHi)) =
        Phi.Z := by
      rw [← hPhi, ← hCHi]
    have hC2Round : (c2CombRoundStep bs k pl.pOut.Z ⟨Gneg, cHi, cLo⟩).2 = Plo.Z := by
      dsimp only [c2CombRoundStep]
      rw [hFeq', hZdEq, hZhiEq]
      have hPloZ : Plo.Z = (ed4StepMadd 0 idxLo negLo Phi).1.Z := by rw [hmLo]
      rw [hPloZ]
      have hLoC : cLo = reduce512_8 (win4Mul16 Phi.T (coreTblWords 3 0 idxLo)) :=
        (pendingLo_parts plNext).2.2.2.2.2.2.2.2.2.2.2.2.1
      rw [hLoC]
      rfl
    have h0Step : eAll.ops 0 = commProj (c0MaddInTr 0 pl.c0m pl.pIn.X) ++
        commProj (c0CombLoopTr (⟨B, F', Eneg, c0Hi, c0Lo⟩ :: l0) pl.pOut.X) := by
      simp only [eAll, eLDH, KahnEpoch.seq_ops, c0CombLoopTr, c0CombRoundTr, c0CombRoundEval,
        commProj_append, hR0]
      have hc0P := commProj_c0Madd 0 pl.c0m pl.pIn.X pl.hIn.1 hp.2.2.2.2.2.2.1
      have hGnB : (pfSub8 B (reduce512_8 (win4Mul16 pl.pOut.X pl.pOut.X))).length = 8 := by
        rw [← hBeq]; exact hGeq ▸ hGnL
      have hc0D := commProj_c0PtDbl hPoV.1 (hAeq ▸ hAL) hBL hGnB hF'L hEnL
      have hc0H := commProj_c0Madd 1 c0Hi Pdbl.X hPdblV.1 hC0HiV
      rw [hMLD.1, hMH.1, ← hAeq, ← hGeq, hPdblX,
        show (⟨1, by decide⟩ : Fin 2) = 1 from rfl, hC0HiEval,
        show (⟨0, by decide⟩ : Fin 2) = 0 from rfl,
        show c0MaddEval 0 c0Lo Phi.X = Plo.X from
          (pendingLo_parts plNext).2.2.2.2.2.2.2.2.2.2.1]
      dsimp only [Fin.val_zero, Fin.val_one] at hc0P hc0H ⊢
      rw [hc0P, hc0D, hc0H, hp.2.2.2.2.2.2.2.2.1, ← hC0Hi, ← hEHi, ← hBeq]
      dsimp only [Fh, Dh]
      rw [← hCHi]
      simp only [show (0 : Nat) ≠ 1 by decide, ↓reduceIte, commProj_cons_pure, commProj_nil,
        List.append_nil, List.nil_append, List.append_assoc, List.cons_append]
      rfl
    have h1Step : eAll.ops 1 = commProj (c1MaddInTr 0 pl.c1m pl.pIn.Y) ++
        commProj (c1CombLoopTr (⟨A, Gneg, c1Hi, c1Lo⟩ :: l1) pl.pOut.Y) := by
      simp only [eAll, eLDH, KahnEpoch.seq_ops, c1CombLoopTr, c1CombRoundTr, c1CombRoundEval,
        commProj_append, commProj_purePcs, hR1]
      have hc1P := commProj_c1Madd 0 pl.c1m pl.pIn.Y pl.hIn.2.1 hp.2.2.2.2.2.2.2.1
      have hc1D := commProj_c1PtDbl hPoV.2.1 hAL hGnL
      have hc1H := commProj_c1Madd 1 c1Hi Pdbl.Y hPdblV.2.1 hC1HiV
      rw [hMLD.2.1, hMH.2.1, hPdblY,
        show (⟨1, by decide⟩ : Fin 2) = 1 from rfl, hC1HiEval,
        show (⟨0, by decide⟩ : Fin 2) = 0 from rfl,
        show c1MaddY 0 c1Lo Phi.Y = Plo.Y from
          (pendingLo_parts plNext).2.2.2.2.2.2.2.2.2.2.2.1]
      dsimp only [Fin.val_zero, Fin.val_one] at hc1P hc1H ⊢
      rw [hc1P, hc1D, hc1H, hp.2.2.2.2.2.2.2.2.2.1, ← hC1Hi, ← hAeq, ← hBeq, ← hHeq, ← hHHi]
      dsimp only [Gh, Dh]
      rw [← hCHi]
      simp only [show (0 : Nat) ≠ 1 by decide, ↓reduceIte, commProj_cons_pure, commProj_nil,
        List.append_nil, List.nil_append, List.append_assoc, List.cons_append]
      rfl
    have h2Step : eAll.ops 2 = commProj (c2BcastCmdTr cmdPrev ++
        c2MaddTr pl.neg false (k + 1 ≠ 0) true pl.pIn.Z pl.cVal) ++
        commProj (c2CombLoopTrace bs pl.pOut.Z (⟨Gneg, cHi, cLo⟩ :: l2)).1 := by
      simp only [eAll, eLDH, KahnEpoch.seq_ops, c2CombLoopTrace, hl2Len, hC2Round,
        commProj_append, hR2]
      have hc2P := commProj_c2Madd pl.neg false (k + 1 ≠ 0) true (zVals := pl.pIn.Z) hp.2.2.1
      have hc2H := commProj_c2Madd (c2CmdNeg bs 1 k) true true false (zVals := Pdbl.Z) hCHiL
      have hc2S := commProj_c2SubPopX18PushX16 hCDblL hGnL
      have hc2Bc : ∀ cmd, commProj (c2BcastCmdTr cmd) =
          [.fifoPush 0 cmd, .fifoPush 1 cmd, .fifoPush 3 cmd, .evSet 704#24] := fun _ => rfl
      unfold c2CombRoundStep
      dsimp only
      rw [hMLD.2.2.1, hMH.2.2.1, hFeq', hZdEq, hZhiEq]
      simp only [commProj_append, commProj_purePcs, commProj_feSqr, commProj_c2FeDbl,
        commProj_feMul, hc2P, hc2H, hc2S, hFeq', cmd_c2_eq_mk, hc2Bc,
        show commProj (c2WaitEvTr 8#32) = [.evWait 8#32, .evClr 8#24] from rfl,
        show commProj (c2WaitEvTr 16#32) = [.evWait 16#32, .evClr 16#24] from rfl,
        Bool.false_eq_true, ↓reduceIte, List.append_nil, List.nil_append, List.append_assoc,
        List.cons_append]
      rfl
    have h3Step : eAll.ops 3 = commProj (c3MaddS1Tr cmdPrev pl.cVal) ++
        commProj (((⟨pl.pOut.X, pl.pOut.Y, H', idxHi, negHi, eHi, hHi, idxLo, negLo⟩ :: l3).map
          c3CombRoundTr).flatten) := by
      simp only [eAll, eLDH, KahnEpoch.seq_ops, List.map_cons, List.flatten_cons, commProj_append,
        hR3]
      unfold c3CombRoundTr
      dsimp only
      have hc3A := commProj_c3AddX18X19 hPoV.1 hPoV.2.1
      have hc3S := commProj_c3SubPopX19PushX17 hSL hH'L
      have hCloEq : reduce512_8 (win4Mul16 (reduce512_8 (win4Mul16 hHi eHi))
          (coreTblWords 3 0 idxLo)) = cLo := by
        have h := (pendingLo_parts plNext).2.2.2.2.2.2.2.2.2.2.2.2.1
        dsimp only [plNext] at h
        rw [← hPhi] at h
        rw [← hHHi, ← hEHi]
        exact h.symm
      have hChiEq : reduce512_8 (win4Mul16
          (reduce512_8 (win4Mul16
            (pfSub8 (reduce512_8 (win4Mul16 (pfAdd8 pl.pOut.X pl.pOut.Y)
              (pfAdd8 pl.pOut.X pl.pOut.Y))) H') H'))
          (coreTblWords 3 1 idxHi)) = cHi := by
        rw [← hCHi, ← hPdbl, ← hHeq]
      rw [hChiEq, hCloEq]
      have hCLoL : cLo.length = 8 := (pendingLo_parts plNext).2.2.1
      simp only [commProj_append, commProj_purePcs, commProj_feSqr, commProj_feMul,
        commProj_c3MaddS1 _ hp.2.2.1, commProj_c3MaddS1 _ hCHiL, commProj_c3MaddS1 _ hCLoL,
        commProj_c3PopX16 hEHiL, commProj_feMulAFifo 3 hHHiL, hc3A, hc3S,
        show commProj (c3WaitEvTr 1#32) = [.evWait 1#32, .evClr 1#24] from rfl,
        show commProj (c3WaitEvTr 2#32) = [.evWait 2#32, .evClr 2#24] from rfl,
        show mulAFifoId 3 = 1 from rfl, show mulAFifoEv 3 = 8#24 from rfl,
        List.append_nil]
      rw [hMLD.2.2.2, hMH.2.2.2, ← hHeq, ← hEeq]
      simp only [commProj_cons_pure, commProj_cons_evSet, commProj_nil,
        List.append_assoc, List.cons_append, List.nil_append]
      rfl
    refine ⟨eAll,
      fun sh h => by
        dsimp only [eAll, eLDH]
        rw [KahnEpoch.seq_pre, KahnEpoch.seq_pre]
        dsimp only [epLD, mkEpLoDbl]
        rw [hbEpoch_pre]
        exact hbPre_of_shQuiet epLoDblSpec _ epLoDblSpec_initWr sh h,
      fun sh h => by
        dsimp only [eAll] at h
        rw [KahnEpoch.seq_post] at h
        exact hRPost sh h,
      fun cid op hmem => by
        simp only [eAll, eLDH, KahnEpoch.seq_ops] at hmem
        rcases List.mem_append.mp hmem with h12 | h3
        · rcases List.mem_append.mp h12 with h1 | h2
          · dsimp only [epLD, mkEpLoDbl] at h1
            rw [hbEpoch_ops] at h1
            exact noHalt_of_symOps epLoDblSpec _ epLoDblSpec_meta.2.2.2.2.2.2 cid op h1
          · dsimp only [epH, mkEpHi] at h2
            rw [hbEpoch_ops] at h2
            exact noHalt_of_symOps epHiSpec _ epHiSpec_meta.2.2.2.2.2.2 cid op h2
        · exact hRNoHalt cid op h3,
      fun cid => ⟨by simp [eAll, eLDH, KahnEpoch.seq_ops]; have := hNE_LD cid; omega, by
        have hlt := hNE_LD cid
        have hEq0 : (eAll.ops cid)[0]'(by simp [eAll, eLDH, KahnEpoch.seq_ops]; omega) =
            (epLD.ops cid)[0]'hlt := by
          simp only [eAll, eLDH, KahnEpoch.seq_ops, List.append_assoc]
          exact List.getElem_append_left hlt
        rw [hEq0]
        exact hG_1LD cid⟩,
      fun cid op hnb => by
        simp only [eAll, KahnEpoch.seq_nextBlocked]
        exact hRNextB cid op hnb,
      h0Step, h1Step, h2Step, h3Step, ?_⟩
    refine ⟨?_, ?_, ?_, hREval.2.2.2⟩
    · dsimp only [c0CombLoopEval, c0CombRoundEval]
      rw [hPdblX, show (⟨1, by decide⟩ : Fin 2) = 1 from rfl, hC0HiEval,
        show (⟨0, by decide⟩ : Fin 2) = 0 from rfl,
        show c0MaddEval 0 c0Lo Phi.X = Plo.X from
          (pendingLo_parts plNext).2.2.2.2.2.2.2.2.2.2.1]
      exact hREval.1
    · dsimp only [c1CombLoopEval, c1CombRoundEval]
      rw [hPdblY, show (⟨1, by decide⟩ : Fin 2) = 1 from rfl, hC1HiEval,
        show (⟨0, by decide⟩ : Fin 2) = 0 from rfl,
        show c1MaddY 0 c1Lo Phi.Y = Plo.Y from
          (pendingLo_parts plNext).2.2.2.2.2.2.2.2.2.2.2.1]
      exact hREval.2.1
    · simp only [c2CombLoopTrace, hl2Len, hC2Round]
      exact hREval.2.2.1

/-! ## 2. Full 4-Core Epoch Composition (`ed4FullEpoch_exists`) & `ed4KahnSpec` -/

@[expose] public section

/-- Exact 4-core full trace for scalar `rWords` (derived from `ed4BuildWitnesses rWords`). -/
noncomputable def ed4CoreTr (rWords : List (BitVec 32)) :
    CoreId → List (BitVec 32 × BioIoOp)
  | ⟨0, _⟩ => c0FullTr (ed4BuildWitnesses rWords).c0
  | ⟨1, _⟩ => c1FullTr (ed4BuildWitnesses rWords).c1
  | ⟨2, _⟩ => core2FullTr (ed4BuildWitnesses rWords).c2
  | ⟨3, _⟩ => core3FullTr (ed4BuildWitnesses rWords).c3

/-- Exact end PC of each core of `ed25519_4bio` (Core 0 traps at `0x762`, Cores 1..3 park). -/
def ed4EndPc : CoreId → BitVec 32
  | ⟨0, _⟩ => 0x0762#32
  | ⟨1, _⟩ => 0x0760#32
  | ⟨2, _⟩ => 0x0e94#32
  | ⟨3, _⟩ => 0x0764#32

/-- Feed an 8-word scalar `rWords` into FIFO 0 of a clean `BioSystem`. -/
def ed4FeedScalar (rWords : List (BitVec 32)) (bio0 : BioSystem) : BioSystem :=
  { bio0 with shared := { bio0.shared with fifos := bio0.shared.fifos.set 0 ⟨rWords, 0#32⟩ } }

/-- All 4 BIO IMEMs hold the exact `.text` + `.rodata` of `ed25519_4core_c{0,1,2,3}`. -/
def Ed4ImemsLoaded (imems : Vec4 Imem) : Prop :=
  ∀ cid : CoreId, coreImemLoaded cid (imems.get cid)

theorem ed4ImemsLoaded_of_target {imems : Vec4 Imem}
    (h : TargetImemsLoaded .ed25519_4bio imems) : Ed4ImemsLoaded imems :=
  fun cid => coreImemLoaded_of_targetImemsLoaded cid h

theorem cryptoBioReady_to_ed4 {bio0 : BioSystem}
    (h : CryptoBioReadyState 15#4 (TargetImemsLoaded .ed25519_4bio) bio0) :
    CryptoBioReadyState 15#4 Ed4ImemsLoaded bio0 :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
    ed4ImemsLoaded_of_target h.2.2.2.2.2.2⟩

end

private theorem commProj_zfPush (zs : List (BitVec 32)) :
    (zs.map fun v => commProj [(0xd88#32, BioIoOp.pure), (0xd8a#32, .pure),
      (0xd8c#32, .pure), (0xd90#32, .pure), (0xd92#32, .fifoPush 3 v), (0xd94#32, .pure),
      (0xd96#32, .pure), (0xd98#32, .pure)]).flatten = pushOps 3 zs := by
  induction zs with
  | nil => rfl
  | cons w r ih => simp only [List.map_cons, List.flatten_cons, ih]; rfl

private theorem commProj_c3Pop18 (ws : List (BitVec 32)) :
    commProj ((ws.map fun v => [(0x662#32, BioIoOp.fifoPop 2 v), (0x664#32, .pure),
      (0x666#32, .pure), (0x668#32, .pure), (0x66a#32, .pure)]).flatten) = popOps 2 ws := by
  rw [commProj_flatten_map]
  induction ws with
  | nil => rfl
  | cons w r ih => simp only [List.map_cons, List.flatten_cons, ih]; rfl

set_option maxRecDepth 16000 in
private theorem epPhase45Spec_pushAny3_isSome : epPhase45Spec.pushAny3.isSome = true := by
  decide

private theorem ep45_ops_match (pEndZ zf s0 s1 s2 s3 : List (BitVec 32))
    (m19 f019 g019 : BitVec 32) (f19 g19 d19 e19 : List (BitVec 32))
    (sg0 : List C0SgRoundIn) (sg1 : List C1SgRoundIn)
    (sg2 : List (BitVec 32 × BitVec 32)) (sg3 : List Core3SgRound)
    (m20 f020 g020 u20 v20 q20 r20 fSign : BitVec 32)
    (d20 dFrz pSubD zInv xRaw yRaw xFrz yFrz encR : List (BitVec 32))
    (hzf : zf = c2FoldZ pEndZ)
    (hSg : ed4SgLoop 19 0xffffffff#32 0xffffffed#32 (zf.getD 0 0#32)
      (p25519Words ++ [0#32]) (zf ++ [0#32]) c0ZeroWords c2ConstInv2Words =
      (⟨m19, f019, g019, f19, g19, d19, e19⟩, sg0, sg1, sg2, sg3))
    (hSgSt : sgStreamsAux 19 0xffffffff#32 0xffffffed#32 (zf.getD 0 0#32)
      (p25519Words ++ [0#32]) (zf ++ [0#32]) c0ZeroWords c2ConstInv2Words = (s0, s1, s2, s3))
    (hMat20 : c2SwarRoundMat true m19 f019 g019 = (m20, f020, g020, u20, v20, q20, r20))
    (hfSign : fSign = (sgUpdateFg u20 v20 (f19.take 3) (g19.take 3)).getLastD 0#32)
    (hdFrz : dFrz = feFreeze8 d20) (hpSubD : pSubD = pfSub8 p25519Words dFrz)
    (hzInv : zInv = cswap8 (fSign.sshiftRight 31) dFrz pSubD)
    (hxFrz : xFrz = feFreeze8 xRaw) (hyFrz : yFrz = feFreeze8 yRaw)
    (hencR : encR = yFrz.take 7 ++ [yFrz.getD 7 0#32 ||| (xFrz.getD 0 0#32 <<< 31)])
    (hzfL : zf.length = 8) (hs0L : s0.length = 190) (hs1L : s1.length = 190)
    (hs2L : s2.length = 38) (hs3L : s3.length = 76)
    (hd20L : d20.length = 8) (hzInvL : zInv.length = 8)
    (hxRawL : xRaw.length = 8) (hyRawL : yRaw.length = 8) (hencRL : encR.length = 8) :
    let ep45 := mkEpPhase45 zf s0 s1 s2 s3 u20 v20 fSign d20 zInv xRaw yRaw encR
      hzfL hs0L hs1L hs2L hs3L hd20L hzInvL hxRawL hyRawL hencRL
    c0SgLoopEval (sg0 ++ [⟨u20, v20, c0ZeroWords⟩]) c0ZeroWords c2ConstInv2Words =
      sgUpdateDeBv u20 v20 d19 e19 ∧
    (c2SgLoopTrace 0xffffffff#32 0xffffffed#32 (zf.getD 0 0#32) sg2).2 = (m19, f019, g019) ∧
    (c3SgLoopTrace (p25519Words ++ [0#32]) (zf ++ [0#32]) sg3).2 = (f19, g19) ∧
    ep45.ops 0 = popOps 0 c2ConstInv2Words ++
      commProj (c0SgLoopTr (sg0 ++ [⟨u20, v20, c0ZeroWords⟩]) c0ZeroWords c2ConstInv2Words) ++
      pushOps 2 d20 ++ popOps 0 zInv ++ pushOps 2 xRaw ++ [.evWait 4#32, .evClr 4#24, .halt] ∧
    ep45.ops 1 =
      (c2ConstInv2Words.map fun w => [BioIoOp.fifoPop 1 w, .fifoPush 0 w]).flatten ++
      commProj (c1SgLoopTr sg1 c1ZeroWords c2ConstInv2Words) ++
      popOps 1 zInv ++ pushOps 3 yRaw ∧
    ep45.ops 2 =
      commProj (c2Phase4InitTr pEndZ) ++
      commProj (c2SgLoopTrace 0xffffffff#32 0xffffffed#32 (zf.getD 0 0#32) sg2).1 ++
      commProj (c2SgLastAndPhase5Tr m19 f019 g019 fSign d20 xRaw yRaw).1 ∧
    ep45.ops 3 =
      commProj (c3Phase4InitTr zf) ++
      commProj (c3SgLoopTrace (p25519Words ++ [0#32]) (zf ++ [0#32]) sg3).1 ++
      commProj (c3SgLastTr f19 g19 u20 v20) := by
  intro ep45
  let st45 := epPhase45Streams zf s0 s1 s2 s3 u20 v20 fSign d20 zInv xRaw yRaw encR
  have hSgMatch := by
    let p19 : { n : Nat // n = 19 } := ⟨19, rfl⟩
    have hS := sgLoop_comm_match st45 p19.1 8 8 0 8 0xffffffff#32 0xffffffed#32
      (zf.getD 0 0#32) (p25519Words ++ [0#32]) (zf ++ [0#32]) c0ZeroWords c2ConstInv2Words
      u20 v20 rfl rfl
    rw [p19.2, hSgSt, hSg] at hS
    dsimp only at hS
    exact hS
      (fun i hi => by
        have h := getD_slice_mid c2ConstInv2Words s0 ([u20, v20] ++ zInv) i hi
        simpa [st45, epPhase45Streams, show c2ConstInv2Words.length = 8 from rfl,
          List.append_assoc] using h)
      (fun i hi => by
        have h := getD_slice_mid c2ConstInv2Words s1 zInv i hi
        simpa [st45, epPhase45Streams, show c2ConstInv2Words.length = 8 from rfl,
          List.append_assoc] using h)
      (fun i hi => by
        simp only [Nat.zero_add, st45, epPhase45Streams, List.append_assoc]
        exact getD_append_left hi)
      (fun i hi => by
        have h := getD_slice_mid zf s3 ([u20, v20, fSign] ++ yRaw) i hi
        simpa [st45, epPhase45Streams, hzfL, List.append_assoc] using h)
      (by
        have h := getD_slice_mid (c2ConstInv2Words ++ s0) [u20, v20] zInv 0 (by simp)
        simpa [st45, epPhase45Streams, hs0L, show c2ConstInv2Words.length = 8 from rfl] using h)
      (by
        have h := getD_slice_mid (c2ConstInv2Words ++ s0) [u20, v20] zInv 1 (by simp)
        simpa [st45, epPhase45Streams, hs0L, show c2ConstInv2Words.length = 8 from rfl] using h)
  refine ⟨hSgMatch.2.2.2.2.1, hSgMatch.2.2.2.2.2.1, hSgMatch.2.2.2.2.2.2, ?_, ?_, ?_, ?_⟩
  · rw [show ep45.ops 0 = (epPhase45Spec.ops 0).map (SymOp.toBioIoOp st45) from hbEpoch_ops ..,
      epPhase45Spec_ops]
    unfold epPhase45Ops symEvWC
    simp only [List.map_append]
    rw [show (symRangePop 0 0 8).map (SymOp.toBioIoOp st45) = popOps 0 c2ConstInv2Words from
      symRangePop_toOps st45 0 0 c2ConstInv2Words fun i hi => by
        simp only [Nat.zero_add, st45, epPhase45Streams, List.append_assoc]
        exact getD_append_left hi]
    rw [show (symRangePush 2 38 8).map (SymOp.toBioIoOp st45) = pushOps 2 d20 from by
      rw [← hd20L]
      exact symRangePush_toOps st45 2 38 d20 fun i hi => by
        have h := getD_slice_mid s2 d20 (xRaw ++ encR) i hi
        simpa [st45, epPhase45Streams, hs2L, List.append_assoc] using h]
    rw [show (symRangePop 0 200 8).map (SymOp.toBioIoOp st45) = popOps 0 zInv from by
      rw [← hzInvL]
      exact symRangePop_toOps st45 0 200 zInv fun i hi => by
        simp only [st45, epPhase45Streams]
        rw [getD_append_right (by simp [hs0L, show c2ConstInv2Words.length = 8 from rfl])]
        simp [hs0L, show c2ConstInv2Words.length = 8 from rfl]]
    rw [show (symRangePush 2 46 8).map (SymOp.toBioIoOp st45) = pushOps 2 xRaw from by
      rw [← hxRawL]
      exact symRangePush_toOps st45 2 46 xRaw fun i hi => by
        have h := getD_slice_mid (s2 ++ d20) xRaw encR i hi
        simpa [st45, epPhase45Streams, hs2L, hd20L, List.append_assoc] using h]
    have hSg0 :
        (((List.range 19).map fun k =>
            [SymOp.evSet [4], .pop 0 (8 + 10 * k), .pop 0 (9 + 10 * k)] ++
            symRangePush 1 (10 + 10 * k) 8 ++ symRangePop 0 (10 + 10 * k) 8).flatten ++
          [SymOp.evSet [4], .pop 0 198, .pop 0 199]).map (SymOp.toBioIoOp st45) =
        commProj (c0SgLoopTr (sg0 ++ [⟨u20, v20, c0ZeroWords⟩]) c0ZeroWords c2ConstInv2Words) := by
      rw [← hSgMatch.1]
      congr 1
    simp only [List.map_cons, List.map_nil, SymOp.toBioIoOp,
      show (1#32 <<< (2 : Fin 10).val : BitVec 32) = 4#32 from rfl,
      show (1#24 <<< (2 : Fin 10).val : BitVec 24) = 4#24 from rfl]
    have hSg0' :
        (((List.range 19).map fun k =>
            [SymOp.evSet [4], .pop 0 (8 + 10 * k), .pop 0 (9 + 10 * k)] ++
            (symRangePush 1 (10 + 10 * k) 8 ++ symRangePop 0 (10 + 10 * k) 8)).flatten).map
            (SymOp.toBioIoOp st45) ++
          [BioIoOp.evSet (bitsMask24 [4]), .fifoPop 0 ((st45 0).getD 198 0#32),
           .fifoPop 0 ((st45 0).getD 199 0#32)] =
        commProj (c0SgLoopTr (sg0 ++ [⟨u20, v20, c0ZeroWords⟩]) c0ZeroWords c2ConstInv2Words) := by
      simpa only [List.map_append, List.map_cons, List.map_nil, SymOp.toBioIoOp,
        List.append_assoc] using hSg0
    simp only [List.append_assoc]
    rw [← List.append_assoc _ [BioIoOp.evSet _, _, _], hSg0']
    rfl
  · rw [show ep45.ops 1 = (epPhase45Spec.ops 1).map (SymOp.toBioIoOp st45) from hbEpoch_ops ..,
      epPhase45Spec_ops]
    unfold epPhase45Ops
    simp only [List.map_append]
    have hE0F : (((List.range 8).map fun i => [SymOp.pop 1 i, .push 0 i]).flatten).map
        (SymOp.toBioIoOp st45) =
        (c2ConstInv2Words.map fun w => [BioIoOp.fifoPop 1 w, .fifoPush 0 w]).flatten := by
      rw [List.map_flatten, List.map_map]
      congr 1
    have hSg1 : (((List.range 19).map fun k =>
          [SymOp.pop 1 (8 + 10 * k), .pop 1 (9 + 10 * k)] ++
          symRangePop 1 (10 + 10 * k) 8 ++ symRangePush 0 (10 + 10 * k) 8).flatten).map
        (SymOp.toBioIoOp st45) = commProj (c1SgLoopTr sg1 c1ZeroWords c2ConstInv2Words) := by
      rw [show c1ZeroWords = c0ZeroWords from rfl, ← hSgMatch.2.1]
      congr 1
    rw [hE0F, hSg1]
    rw [show (symRangePop 1 198 8).map (SymOp.toBioIoOp st45) = popOps 1 zInv from by
      rw [← hzInvL]
      exact symRangePop_toOps st45 1 198 zInv fun i hi => by
        simp only [st45, epPhase45Streams]
        rw [getD_append_right (by simp [hs1L, show c2ConstInv2Words.length = 8 from rfl])]
        simp [hs1L, show c2ConstInv2Words.length = 8 from rfl]]
    rw [show (symRangePush 3 87 8).map (SymOp.toBioIoOp st45) = pushOps 3 yRaw from by
      rw [← hyRawL]
      exact symRangePush_toOps st45 3 87 yRaw fun i hi => by
        simp only [st45, epPhase45Streams]
        rw [getD_append_right (by simp [hzfL, hs3L])]
        simp [hzfL, hs3L]]
  · rw [show ep45.ops 2 = (epPhase45Spec.ops 2).map (SymOp.toBioIoOp st45) from hbEpoch_ops ..,
      epPhase45Spec_ops]
    unfold epPhase45Ops symEvWC c2Phase4InitTr c2SgLastAndPhase5Tr
    dsimp only
    rw [← hzf, hMat20, ← hdFrz, ← hpSubD, ← hzInv, ← hxFrz, ← hyFrz, ← hencR]
    simp only [List.map_append, List.map_cons, List.map_nil, SymOp.toBioIoOp, commProj_append,
      commProj_purePcs, commProj_flatten_map, commProj_c2PushFifo, commProj_c2DivstepsHalf,
      commProj_c2PopX18 hd20L, commProj_c2PopX18 hxRawL, commProj_c2PopX19,
      commProj_c2FeFreeze, commProj_c2FeSub, commProj_c2Cswap32,
      show commProj (c2WaitEvTr 8#32) = [.evWait 8#32, .evClr 8#24] from rfl,
      show bitsMask24 [3] = 8#24 from rfl, show bitsMask24 [2] = 4#24 from rfl,
      show (1#32 <<< (4 : Fin 10).val : BitVec 32) = 16#32 from rfl,
      show (1#24 <<< (4 : Fin 10).val : BitVec 24) = 16#24 from rfl,
      show (1#32 <<< (3 : Fin 10).val : BitVec 32) = 8#32 from rfl,
      show (1#24 <<< (3 : Fin 10).val : BitVec 24) = 8#24 from rfl,
      List.append_nil, List.nil_append]
    rw [commProj_zfPush]
    rw [show (symRangePush 3 0 8).map (SymOp.toBioIoOp st45) = pushOps 3 zf from by
      rw [← hzfL]
      exact symRangePush_toOps st45 3 0 zf fun i hi => by
        simp only [Nat.zero_add, st45, epPhase45Streams, List.append_assoc, getD_append_left hi]]
    rw [show (symRangePush 1 0 8).map (SymOp.toBioIoOp st45) = pushOps 1 c2ConstInv2Words from
      symRangePush_toOps st45 1 0 c2ConstInv2Words fun i hi => by
        simp only [Nat.zero_add, st45, epPhase45Streams, List.append_assoc, getD_append_left hi]]
    have hSg2 : (((List.range 19).map fun k =>
          [SymOp.push 3 (8 + 4 * k), .push 3 (9 + 4 * k)] ++
          [SymOp.evWait 4 k, .evClr 4] ++
          [.push 3 (10 + 4 * k), .push 3 (11 + 4 * k),
           .push 1 (8 + 10 * k), .push 1 (9 + 10 * k),
           .push 0 (8 + 10 * k), .push 0 (9 + 10 * k),
           .pop 2 (2 * k), .pop 2 (2 * k + 1)]).flatten).map (SymOp.toBioIoOp st45) =
        commProj (c2SgLoopTrace 0xffffffff#32 0xffffffed#32 (zf.getD 0 0#32) sg2).1 := by
      rw [← hSgMatch.2.2.1]
      congr 1
    rw [hSg2]
    have hu3_84 : (st45 3).getD 84 0#32 = u20 := by
      have h := getD_slice_mid (zf ++ s3) [u20, v20, fSign] yRaw 0 (by simp)
      simpa [st45, epPhase45Streams, hzfL, hs3L] using h
    have hv3_85 : (st45 3).getD 85 0#32 = v20 := by
      have h := getD_slice_mid (zf ++ s3) [u20, v20, fSign] yRaw 1 (by simp)
      simpa [st45, epPhase45Streams, hzfL, hs3L] using h
    have hfs3_86 : (st45 3).getD 86 0#32 = fSign := by
      have h := getD_slice_mid (zf ++ s3) [u20, v20, fSign] yRaw 2 (by simp)
      simpa [st45, epPhase45Streams, hzfL, hs3L] using h
    have hu0_198 : (st45 0).getD 198 0#32 = u20 := by
      have h := getD_slice_mid (c2ConstInv2Words ++ s0) [u20, v20] zInv 0 (by simp)
      simpa [st45, epPhase45Streams, hs0L, show c2ConstInv2Words.length = 8 from rfl] using h
    have hv0_199 : (st45 0).getD 199 0#32 = v20 := by
      have h := getD_slice_mid (c2ConstInv2Words ++ s0) [u20, v20] zInv 1 (by simp)
      simpa [st45, epPhase45Streams, hs0L, show c2ConstInv2Words.length = 8 from rfl] using h
    rw [hu3_84, hv3_85, hfs3_86, hu0_198, hv0_199]
    rw [show (symRangePop 2 38 8).map (SymOp.toBioIoOp st45) = popOps 2 d20 from by
      rw [← hd20L]
      exact symRangePop_toOps st45 2 38 d20 fun i hi => by
        have h := getD_slice_mid s2 d20 (xRaw ++ encR) i hi
        simpa [st45, epPhase45Streams, hs2L, List.append_assoc] using h]
    rw [show (symRangePush 0 200 8).map (SymOp.toBioIoOp st45) = pushOps 0 zInv from by
      rw [← hzInvL]
      exact symRangePush_toOps st45 0 200 zInv fun i hi => by
        simp only [st45, epPhase45Streams]
        rw [getD_append_right (by simp [hs0L, show c2ConstInv2Words.length = 8 from rfl])]
        simp [hs0L, show c2ConstInv2Words.length = 8 from rfl]]
    rw [show (symRangePush 1 198 8).map (SymOp.toBioIoOp st45) = pushOps 1 zInv from by
      rw [← hzInvL]
      exact symRangePush_toOps st45 1 198 zInv fun i hi => by
        simp only [st45, epPhase45Streams]
        rw [getD_append_right (by simp [hs1L, show c2ConstInv2Words.length = 8 from rfl])]
        simp [hs1L, show c2ConstInv2Words.length = 8 from rfl]]
    rw [show (symRangePop 2 46 8).map (SymOp.toBioIoOp st45) = popOps 2 xRaw from by
      rw [← hxRawL]
      exact symRangePop_toOps st45 2 46 xRaw fun i hi => by
        have h := getD_slice_mid (s2 ++ d20) xRaw encR i hi
        simpa [st45, epPhase45Streams, hs2L, hd20L, List.append_assoc] using h]
    rw [show (symRangePop 3 87 8).map (SymOp.toBioIoOp st45) = popOps 3 yRaw from by
      rw [← hyRawL]
      exact symRangePop_toOps st45 3 87 yRaw fun i hi => by
        simp only [st45, epPhase45Streams]
        rw [getD_append_right (by simp [hzfL, hs3L])]
        simp [hzfL, hs3L]]
    rw [show (symRangePush 2 54 8).map (SymOp.toBioIoOp st45) = pushOps 2 encR from by
      rw [← hencRL]
      exact symRangePush_toOps st45 2 54 encR fun i hi => by
        simp only [st45, epPhase45Streams]
        rw [getD_append_right (by simp [hs2L, hd20L, hxRawL])]
        simp [hs2L, hd20L, hxRawL]]
    simp only [commProj_cons_pure, commProj_cons_readClk, commProj_cons_push, commProj_cons_pushAny,
      commProj_cons_pop, commProj_cons_evSet, commProj_cons_evClr, commProj_cons_evWait,
      commProj_nil, List.append_assoc, List.cons_append, List.nil_append]
  · rw [show ep45.ops 3 = (epPhase45Spec.ops 3).map (SymOp.toBioIoOp st45) from hbEpoch_ops ..,
      epPhase45Spec_ops]
    unfold epPhase45Ops symEvWC c3Phase4InitTr c3SgLastTr
    simp only [List.map_append, List.map_cons, List.map_nil, SymOp.toBioIoOp, commProj_append,
      commProj_purePcs, commProj_c3PopX19, commProj_sgUpdateFg,
      show commProj (c3WaitEvTr 8#32) = [.evWait 8#32, .evClr 8#24] from rfl,
      show (1#32 <<< (3 : Fin 10).val : BitVec 32) = 8#32 from rfl,
      show (1#24 <<< (3 : Fin 10).val : BitVec 24) = 8#24 from rfl,
      show bitsMask24 [3] = 8#24 from rfl, List.append_nil]
    rw [show (symRangePop 3 0 8).map (SymOp.toBioIoOp st45) = popOps 3 zf from by
      rw [← hzfL]
      exact symRangePop_toOps st45 3 0 zf fun i hi => by
        simp only [Nat.zero_add, st45, epPhase45Streams, List.append_assoc, getD_append_left hi]]
    have hSg3 : (((List.range 19).map fun k =>
          [SymOp.pop 3 (8 + 4 * k), .pop 3 (9 + 4 * k), .push 2 (2 * k),
           .pop 3 (10 + 4 * k), .pop 3 (11 + 4 * k), .push 2 (2 * k + 1)]).flatten).map
        (SymOp.toBioIoOp st45) =
        commProj (c3SgLoopTrace (p25519Words ++ [0#32]) (zf ++ [0#32]) sg3).1 := by
      rw [← hSgMatch.2.2.2.1]
      congr 1
    rw [hSg3]
    have hu3_84 : (st45 3).getD 84 0#32 = u20 := by
      have h := getD_slice_mid (zf ++ s3) [u20, v20, fSign] yRaw 0 (by simp)
      simpa [st45, epPhase45Streams, hzfL, hs3L] using h
    have hv3_85 : (st45 3).getD 85 0#32 = v20 := by
      have h := getD_slice_mid (zf ++ s3) [u20, v20, fSign] yRaw 1 (by simp)
      simpa [st45, epPhase45Streams, hzfL, hs3L] using h
    have hfs3_86 : (st45 3).getD 86 0#32 = fSign := by
      have h := getD_slice_mid (zf ++ s3) [u20, v20, fSign] yRaw 2 (by simp)
      simpa [st45, epPhase45Streams, hzfL, hs3L] using h
    rw [hu3_84, hv3_85, hfs3_86, ← hfSign]
    simp only [commProj_cons_pure, commProj_cons_push, commProj_cons_pop, commProj_cons_evSet,
      commProj_nil, List.append_assoc, List.cons_append, List.nil_append]

private theorem ed4FullEpoch_exists (rWords : List (BitVec 32)) (hr : rWords.length = 8) :
    ∃ e : KahnEpoch,
      (∀ sh, ShInitScalar rWords sh → e.pre sh) ∧
      (∀ c : CoreId, commProj (ed4CoreTr rWords c) = e.ops c) ∧
      (∀ q sh, (∀ c, q.get c ≤ (e.ops c).length) → q.get 0 = (e.ops 0).length → e.inv q sh →
        (sh.fifos.get ⟨2, by decide⟩).entries = edScalarmultBaseSpecWords rWords ∧
        (edScalarmultBaseSpecWords rWords).length = 8 ∧
        (sh.fifos.get ⟨3, by decide⟩).entries.length = 1) := by
  have hSpec := ed4BuildWitnesses_valid_and_spec rWords hr
  obtain ⟨bs, hbs⟩ : ∃ x, x = c2BuildCombWords rWords := ⟨_, rfl⟩
  obtain ⟨idx21, hidx21⟩ : ∃ x, x = ed4CombIdx bs 1 21 := ⟨_, rfl⟩
  obtain ⟨ymx21, hymx⟩ : ∃ x, x = coreTblWords 0 1 idx21 := ⟨_, rfl⟩
  obtain ⟨ypx21, hypx⟩ : ∃ x, x = coreTblWords 1 1 idx21 := ⟨_, rfl⟩
  obtain ⟨e21, he21⟩ : ∃ x, x = pfSub8 ypx21 ymx21 := ⟨_, rfl⟩
  obtain ⟨h21, hh21⟩ : ∃ x, x = pfAdd8 ypx21 ymx21 := ⟨_, rfl⟩
  obtain ⟨xInit, hxI⟩ : ∃ x, x = reduce512_8 (win4Mul16 c0TwoWords e21) := ⟨_, rfl⟩
  obtain ⟨yInit, hyI⟩ : ∃ x, x = reduce512_8 (win4Mul16 c1TwoWords h21) := ⟨_, rfl⟩
  obtain ⟨tInit, htI⟩ : ∃ x, x = reduce512_8 (win4Mul16 e21 h21) := ⟨_, rfl⟩
  let zInit : List (BitVec 32) := [4#32, 0#32, 0#32, 0#32, 0#32, 0#32, 0#32, 0#32]
  let pInit : Ed4PointWords := ⟨xInit, yInit, zInit, tInit⟩
  obtain ⟨idxLo21, hidxLo⟩ : ∃ x, x = ed4CombIdx bs 0 21 := ⟨_, rfl⟩
  obtain ⟨negLo21, hnegLo⟩ : ∃ x, x = c2CmdNeg bs 0 21 := ⟨_, rfl⟩
  rcases hm21 : ed4StepMadd 0 idxLo21 negLo21 pInit with ⟨p21, c0Lo21, c1Lo21, cLo21, eLo21, hLo21⟩
  rcases hcl : ed4CombLoop bs 21 p21 with ⟨pEnd, cr0, cr1, cr2, cr3⟩
  obtain ⟨zf, hzf⟩ : ∃ x, x = c2FoldZ pEnd.Z := ⟨_, rfl⟩
  rcases hSg : ed4SgLoop 19 0xffffffff#32 0xffffffed#32 (zf.getD 0 0#32)
      (p25519Words ++ [0#32]) (zf ++ [0#32]) c0ZeroWords c2ConstInv2Words with
    ⟨⟨m19, f019, g019, f19, g19, d19, e19⟩, sg0, sg1, sg2, sg3⟩
  rcases hMat20 : c2SwarRoundMat true m19 f019 g019 with ⟨m20, f020, g020, u20, v20, q20, r20⟩
  obtain ⟨d20, hd20⟩ : ∃ x, x = sgUpdateDeBv u20 v20 d19 e19 := ⟨_, rfl⟩
  obtain ⟨fSign, hfSign⟩ : ∃ x, x = (sgUpdateFg u20 v20 (f19.take 3) (g19.take 3)).getLastD 0#32 :=
    ⟨_, rfl⟩
  obtain ⟨dFrz, hdFrz⟩ : ∃ x, x = feFreeze8 d20 := ⟨_, rfl⟩
  obtain ⟨pSubD, hpSubD⟩ : ∃ x, x = pfSub8 p25519Words dFrz := ⟨_, rfl⟩
  obtain ⟨zInv, hzInv⟩ : ∃ x, x = cswap8 (fSign.sshiftRight 31) dFrz pSubD := ⟨_, rfl⟩
  obtain ⟨xRaw, hxRaw⟩ : ∃ x, x = reduce512_8 (win4Mul16 pEnd.X zInv) := ⟨_, rfl⟩
  obtain ⟨yRaw, hyRaw⟩ : ∃ x, x = reduce512_8 (win4Mul16 pEnd.Y zInv) := ⟨_, rfl⟩
  obtain ⟨xFrz, hxFrz⟩ : ∃ x, x = feFreeze8 xRaw := ⟨_, rfl⟩
  obtain ⟨yFrz, hyFrz⟩ : ∃ x, x = feFreeze8 yRaw := ⟨_, rfl⟩
  obtain ⟨encR, hencR⟩ : ∃ x, x = yFrz.take 7 ++ [yFrz.getD 7 0#32 ||| (xFrz.getD 0 0#32 <<< 31)] :=
    ⟨_, rfl⟩
  have hUnf := ed4BuildWitnesses_unfold rWords bs idx21 idxLo21 negLo21
    ymx21 ypx21 e21 h21 xInit yInit tInit pInit p21 pEnd
    c0Lo21 c1Lo21 cLo21 eLo21 hLo21 cr0 cr1 cr2 cr3 zf
    m19 f019 g019 f19 g19 d19 e19 sg0 sg1 sg2 sg3 m20 f020 g020 u20 v20 q20 r20
    d20 fSign dFrz pSubD zInv xRaw yRaw xFrz yFrz encR
    hbs hidx21 hymx hypx he21 hh21 hxI hyI htI rfl hidxLo hnegLo hm21 hcl hzf
    hSg hMat20 hd20 hfSign hdFrz hpSubD hzInv hxRaw hyRaw hxFrz hyFrz hencR
  rw [hUnf] at hSpec
  dsimp only at hSpec
  rcases hSpec with ⟨hc0V, hc1V, hc2V, hc3V, hNeg21, hEncEq⟩
  have hymxL : ymx21.length = 8 := hymx ▸ coreTblWords_len 0 1 idx21 rfl
  have hypxL : ypx21.length = 8 := hypx ▸ coreTblWords_len 1 1 idx21 rfl
  have he21L : e21.length = 8 := he21 ▸ pfSub8_len' hypxL hymxL
  have hh21L : h21.length = 8 := hh21 ▸ pfAdd8_len' hypxL hymxL
  have hpInitV : pInit.Valid :=
    ⟨by change xInit.length = 8; rw [hxI]; exact mul8_len' rfl he21L,
     by change yInit.length = 8; rw [hyI]; exact mul8_len' rfl hh21L,
     rfl,
     by change tInit.length = 8; rw [htI]; exact mul8_len' he21L hh21L⟩
  let cmdHi21 := mkCombCmd 1 idx21 false
  let ep1 := mkEp1 rWords cmdHi21 ymx21 ypx21 e21 h21 hr hymxL hypxL he21L hh21L
  have hEp1M := ep1_ops_match rWords idx21 ymx21 ypx21 e21 h21 hr hymxL hypxL he21L hh21L
  let pl0 : PendingLo := ⟨idxLo21, negLo21, pInit, p21, c0Lo21, c1Lo21, cLo21, eLo21, hLo21,
    hpInitV, hm21⟩
  have hComb := ed4CombChain_build bs 21 pl0
  rw [hcl] at hComb
  obtain ⟨eComb, hCPre, hCPost, hCNoHalt, hCGate, hCNextB, hC0, hC1, hC2, hC3, hCEval⟩ := hComb
  have hSgL := sgStreamsAux_lens 19 0xffffffff#32 0xffffffed#32 (zf.getD 0 0#32)
    (p25519Words ++ [0#32]) (zf ++ [0#32]) c0ZeroWords c2ConstInv2Words rfl rfl
  rcases hSgSt : sgStreamsAux 19 0xffffffff#32 0xffffffed#32 (zf.getD 0 0#32)
      (p25519Words ++ [0#32]) (zf ++ [0#32]) c0ZeroWords c2ConstInv2Words with ⟨s0, s1, s2, s3⟩
  rw [hSgSt] at hSgL
  dsimp only at hSgL
  have hzfL : zf.length = 8 := hc3V.2.2.2.2.1
  have hd20L : d20.length = 8 := hc2V.2.2.2.2.2.1
  have hzInvL : zInv.length = 8 := hc0V.2.2.2.2.2.2.2.2
  have hxRawL : xRaw.length = 8 := hc2V.2.2.2.2.2.2.1
  have hyRawL : yRaw.length = 8 := hc2V.2.2.2.2.2.2.2
  have hyFrzL : yFrz.length = 8 := hyFrz ▸ (feFreeze8_exact hyRawL).1
  have hencRL : encR.length = 8 := by rw [hencR]; simp [hyFrzL]
  let st45 := epPhase45Streams zf s0 s1 s2 s3 u20 v20 fSign d20 zInv xRaw yRaw encR
  let ep45 := mkEpPhase45 zf s0 s1 s2 s3 u20 v20 fSign d20 zInv xRaw yRaw encR
    hzfL hSgL.1 hSgL.2.1 hSgL.2.2.1 hSgL.2.2.2 hd20L hzInvL hxRawL hyRawL hencRL
  obtain ⟨hSgD, hSg2Snd, hSg3Snd, h45_0', h45_1', h45_2, h45_3⟩ :=
    ep45_ops_match pEnd.Z zf s0 s1 s2 s3
    m19 f019 g019 f19 g19 d19 e19 sg0 sg1 sg2 sg3 m20 f020 g020 u20 v20 q20 r20 fSign
    d20 dFrz pSubD zInv xRaw yRaw xFrz yFrz encR
    hzf hSg hSgSt hMat20 hfSign hdFrz hpSubD hzInv hxFrz hyFrz hencR
    hzfL hSgL.1 hSgL.2.1 hSgL.2.2.1 hSgL.2.2.2 hd20L hzInvL hxRawL hyRawL hencRL
  have h45_0 : ep45.ops 0 = commProj (c0PostLoopTr (ed4BuildWitnesses rWords).c0) := by
    rw [hUnf]
    dsimp only [c0PostLoopTr, c0FinalD, c0FinalAffX, c0FinalX]
    have hXfin : c0CombLoopEval cr0 (c0AfterJ21X (ed4BuildWitnesses rWords).c0) = pEnd.X := by
      have h21 : c0AfterJ21X (ed4BuildWitnesses rWords).c0 = p21.X := by
        rw [hUnf]
        dsimp only [c0AfterJ21X, c0InitX, c0InitE21]
        rw [show (⟨1, by decide⟩ : Fin 2) = 1 from rfl, ← hymx, ← he21, ← hxI]
        exact (pendingLo_parts pl0).2.2.2.2.2.2.2.2.2.2.1
      rw [h21]
      exact hCEval.1
    rw [hUnf] at hXfin
    rw [hXfin, ← hxRaw, hSgD, ← hd20, h45_0']
    simp only [commProj_append, commProj_c0Zero8, commProj_c0PopX16, commProj_c0PushX18,
      commProj_c0Mul032, show commProj c0WaitEv2Tr = [.evWait 4#32, .evClr 4#24] from rfl,
      commProj_cons_pure, commProj_cons_halt, commProj_nil, List.nil_append,
      List.append_assoc]
    rfl
  have h45_1 : ep45.ops 1 = commProj (c1PostLoopTr (ed4BuildWitnesses rWords).c1) := by
    rw [hUnf]
    dsimp only [c1PostLoopTr, c1FinalAffY, c1FinalY]
    have hYfin : c1CombLoopEval cr1 (c1AfterJ21Y (ed4BuildWitnesses rWords).c1) = pEnd.Y := by
      have h21 : c1AfterJ21Y (ed4BuildWitnesses rWords).c1 = p21.Y := by
        rw [hUnf]
        dsimp only [c1AfterJ21Y, c1InitY, c1InitH21]
        rw [show (⟨1, by decide⟩ : Fin 2) = 1 from rfl, ← hypx, ← hh21, ← hyI]
        exact (pendingLo_parts pl0).2.2.2.2.2.2.2.2.2.2.2.1
      rw [h21]
      exact hCEval.2.1
    rw [hUnf] at hYfin
    rw [hYfin, ← hyRaw, h45_1']
    simp only [commProj_append, commProj_purePcs, commProj_c1Zero8, commProj_c1E0Fwd,
      commProj_c1PopX17, commProj_feMul, commProj_c1PushX19 hyRawL, commProj_cons_pure,
      commProj_nil, List.nil_append, List.append_assoc]
  have hNE_C : ∀ cid, 0 < (eComb.ops cid).length := fun cid => (hCGate cid).1
  let e1C := ep1.seq eComb
    (fun sh h => by
      dsimp only [ep1, mkEp1] at h; rw [hbEpoch_post] at h
      exact hCPre sh (ep1_post_quiet _ sh h))
    (fun cid op hmem => by
      dsimp only [ep1, mkEp1] at hmem; rw [hbEpoch_ops] at hmem
      exact noHalt_of_symOps ep1Spec _ ep1Spec_meta.2.2.2.2.2.2 cid op hmem)
    hNE_C (fun cid => by dsimp only [ep1, mkEp1]; rw [hbEpoch_nextBlocked]; exact (hCGate cid).2)
  have hNE_45 : ∀ cid, 0 < (ep45.ops cid).length := fun cid => by
    dsimp only [ep45, mkEpPhase45]; rw [hbEpoch_ops, List.length_map]
    exact epPhase45Spec_meta.2.2.2.2.2 cid
  have hG_C45 : ∀ cid, e1C.nextBlocked cid ((ep45.ops cid)[0]'(hNE_45 cid)) := fun cid => by
    dsimp only [e1C]; rw [KahnEpoch.seq_nextBlocked]
    apply hCNextB
    have hOpEq : ∀ c : CoreId, ep45.ops c = (epPhase45Spec.ops c).map (SymOp.toBioIoOp st45) :=
      fun c => hbEpoch_ops ..
    unfold HBNextBlocked
    rw [epLoFinalSpec_barrier cid]
    rcases cid with ⟨n, hn⟩
    match n, hn with
    | 0, _ =>
      have h0 : ep45.ops 0 = .fifoPop 0 (c2ConstInv2Words.getD 0 0#32) ::
          (popOps 0 c2ConstInv2Words.tail ++
            commProj (c0SgLoopTr (sg0 ++ [⟨u20, v20, c0ZeroWords⟩]) c0ZeroWords c2ConstInv2Words) ++
            pushOps 2 d20 ++ popOps 0 zInv ++ pushOps 2 xRaw ++
            [.evWait 4#32, .evClr 4#24, .halt]) := by
        rw [h45_0']
        rfl
      refine ⟨c2ConstInv2Words.getD 0 0#32, ?_⟩
      change (ep45.ops 0)[0]'(hNE_45 0) = _
      simp only [h0, List.getElem_cons_zero]
    | 1, _ =>
      have h1 : ep45.ops 1 = .fifoPop 1 (c2ConstInv2Words.getD 0 0#32) ::
          (.fifoPush 0 (c2ConstInv2Words.getD 0 0#32) ::
            ((c2ConstInv2Words.tail.map fun w => [BioIoOp.fifoPop 1 w, .fifoPush 0 w]).flatten ++
              commProj (c1SgLoopTr sg1 c1ZeroWords c2ConstInv2Words) ++
              popOps 1 zInv ++ pushOps 3 yRaw)) := by
        rw [h45_1']
        rfl
      refine ⟨c2ConstInv2Words.getD 0 0#32, ?_⟩
      change (ep45.ops 1)[0]'(hNE_45 1) = _
      simp only [h1, List.getElem_cons_zero]
    | 2, _ => trivial
    | 3, _ =>
      have h3 : ep45.ops 3 = .evWait 8#32 :: (.evClr 8#24 :: (popOps 3 zf ++
          commProj (c3SgLoopTrace (p25519Words ++ [0#32]) (zf ++ [0#32]) sg3).1 ++
          commProj (c3SgLastTr f19 g19 u20 v20))) := by
        rw [h45_3]
        unfold c3Phase4InitTr
        simp only [commProj_append, commProj_purePcs, commProj_c3PopX19,
          show commProj (c3WaitEvTr 8#32) = [.evWait 8#32, .evClr 8#24] from rfl,
          commProj_cons_pure, List.nil_append, List.append_nil, List.append_assoc,
          List.cons_append]
      change (ep45.ops 3)[0]'(hNE_45 3) = _
      simp only [h3, List.getElem_cons_zero]
      rfl
  let eFull := e1C.seq ep45
    (fun sh h => by
      dsimp only [e1C] at h; rw [KahnEpoch.seq_post] at h
      dsimp only [ep45, mkEpPhase45]; rw [hbEpoch_pre]
      exact hbPre_of_shQuiet epPhase45Spec _ epPhase45Spec_initWr sh (hCPost sh h))
    (fun cid op hmem => by
      dsimp only [e1C] at hmem; rw [KahnEpoch.seq_ops] at hmem
      rcases List.mem_append.mp hmem with h1 | h2
      · dsimp only [ep1, mkEp1] at h1; rw [hbEpoch_ops] at h1
        exact noHalt_of_symOps ep1Spec _ ep1Spec_meta.2.2.2.2.2.2 cid op h1
      · exact hCNoHalt cid op h2)
    hNE_45 hG_C45
  refine ⟨eFull, ?_, ?_, ?_⟩
  · intro sh hInit
    dsimp only [eFull, e1C]; rw [KahnEpoch.seq_pre, KahnEpoch.seq_pre]
    dsimp only [ep1, mkEp1]; rw [hbEpoch_pre]
    refine ⟨fun fid => ?_, hInit.2.2.2.2⟩
    rcases fid with ⟨n, hn⟩
    match n, hn with
    | 0, _ =>
      rw [show (⟨0, _⟩ : FifoId) = 0 from rfl, ep1Spec_initWr 0]
      change (sh.fifos.get 0).entries = (rWords ++ [cmdHi21] ++ rot7 ypx21).take 8
      rw [hInit.1, List.append_assoc, List.take_left' hr]
    | 1, _ =>
      rw [show (⟨1, _⟩ : FifoId) = 1 from rfl, ep1Spec_initWr 1]
      exact hInit.2.1
    | 2, _ =>
      rw [show (⟨2, _⟩ : FifoId) = 2 from rfl, ep1Spec_initWr 2]
      exact hInit.2.2.1
    | 3, _ =>
      rw [show (⟨3, _⟩ : FifoId) = 3 from rfl, ep1Spec_initWr 3]
      exact hInit.2.2.2.1
  · intro c
    rcases c with ⟨n, hn⟩
    match n, hn with
    | 0, _ =>
      rw [show (⟨0, _⟩ : CoreId) = 0 from rfl]
      have h21 : c0AfterJ21X (ed4BuildWitnesses rWords).c0 = p21.X := by
        rw [hUnf]
        dsimp only [c0AfterJ21X, c0InitX, c0InitE21]
        rw [show (⟨1, by decide⟩ : Fin 2) = 1 from rfl, ← hymx, ← he21, ← hxI]
        exact (pendingLo_parts pl0).2.2.2.2.2.2.2.2.2.2.1
      simp only [ed4CoreTr, eFull, e1C, KahnEpoch.seq_ops, c0FullTr, commProj_append, h45_0, h21]
      rw [hUnf]
      dsimp only [c0PreLoopTr, c0InitX, c0InitE21]
      rw [show (⟨1, by decide⟩ : Fin 2) = 1 from rfl, ← hymx, ← he21, ← hxI, hC0, hEp1M.1]
      simp only [commProj_append, commProj_c0PopX16, commProj_c0PushX18, commProj_c0TblA2,
        commProj_feSubBaFifo 1 0 hymxL hypxL, commProj_c0Zero8, commProj_c0Mul032, cmd_c0_eq_mk,
        show commProj (c0WaitEvTr 64#32) = [.evWait 64#32, .evClr 64#24] from rfl,
        commProj_cons_pure, commProj_cons_pop, commProj_cons_evSet,
        commProj_nil, List.append_nil, List.nil_append, List.append_assoc, List.cons_append]
      rfl
    | 1, _ =>
      rw [show (⟨1, _⟩ : CoreId) = 1 from rfl]
      have h21 : c1AfterJ21Y (ed4BuildWitnesses rWords).c1 = p21.Y := by
        rw [hUnf]
        dsimp only [c1AfterJ21Y, c1InitY, c1InitH21]
        rw [show (⟨1, by decide⟩ : Fin 2) = 1 from rfl, ← hypx, ← hh21, ← hyI]
        exact (pendingLo_parts pl0).2.2.2.2.2.2.2.2.2.2.2.1
      simp only [ed4CoreTr, eFull, e1C, KahnEpoch.seq_ops, c1FullTr, commProj_append, h45_1, h21]
      rw [hUnf]
      dsimp only [c1PreLoopTr, c1InitY, c1InitH21]
      rw [show (⟨1, by decide⟩ : Fin 2) = 1 from rfl, ← hypx, ← hh21, ← hyI, hC1, hEp1M.2.1]
      simp only [commProj_append, commProj_purePcs, commProj_feAddFifo 0 1 hypxL hymxL,
        commProj_c1PushX19 hh21L, commProj_c1Zero8, commProj_feMul, cmd_c1_eq_mk,
        show commProj (c1WaitEvTr 128#32) = [.evWait 128#32, .evClr 128#24] from rfl,
        commProj_cons_pure, commProj_cons_pop,
        List.append_nil, List.nil_append, List.append_assoc, List.cons_append]
      rfl
    | 2, _ =>
      rw [show (⟨2, _⟩ : CoreId) = 2 from rfl]
      simp only [ed4CoreTr, eFull, e1C, KahnEpoch.seq_ops, core2FullTr, commProj_append]
      rw [hUnf]
      dsimp only
      have hZ21 : (c2Phase1InitTr (ed4BuildWitnesses rWords).c2).2 = p21.Z := by
        rw [hUnf]
        dsimp only [c2Phase1InitTr]
        rw [← hbs, ← hnegLo]
        exact (pendingLo_parts pl0).2.2.2.2.2.2.2.2.2.2.2.2.2
      rw [hUnf] at hZ21
      have hZEnd : (c2CombLoopTrace bs p21.Z cr2).2 = pEnd.Z := hCEval.2.2.1
      have hSg2P : c2SgLoopTrace 0xffffffff#32 0xffffffed#32 (zf.getD 0 0#32) sg2 =
          ((c2SgLoopTrace 0xffffffff#32 0xffffffed#32 (zf.getD 0 0#32) sg2).1,
            m19, f019, g019) := Prod.ext rfl hSg2Snd
      have hP1P : c2Phase1InitTr
          { rWords := rWords, initLoC := cLo21, combRounds := cr2, sgF0G0 := sg2,
            fSign := fSign, dFinal := d20, xRaw := xRaw, yRaw := yRaw } =
          ((c2Phase1InitTr
            { rWords := rWords, initLoC := cLo21, combRounds := cr2, sgF0G0 := sg2,
              fSign := fSign, dFinal := d20, xRaw := xRaw, yRaw := yRaw }).1, p21.Z) :=
        Prod.ext rfl hZ21
      have hLP : c2CombLoopTrace bs p21.Z cr2 =
          ((c2CombLoopTrace bs p21.Z cr2).1, pEnd.Z) := Prod.ext rfl hZEnd
      rw [← hbs, hP1P, hLP, ← hzf, hSg2P]
      dsimp only
      rw [h45_2, hC2, hEp1M.2.2.1]
      unfold c2Phase1InitTr
      dsimp only
      rw [← hbs] at hNeg21
      rw [← hbs, cmd_c2_eq_mk, cmd_c2_eq_mk, ← hidx21, hNeg21, ← hidxLo, ← hnegLo]
      simp only [commProj_append, commProj_purePcs, commProj_c2PopX18 hr, commProj_c2GetCmd,
        show commProj (c2WaitEvTr 4#32) = [.evWait 4#32, .evClr 4#24] from rfl,
        commProj_cons_pure, commProj_cons_readClk, commProj_cons_push,
        commProj_cons_evSet, List.append_nil, List.nil_append, List.append_assoc,
        List.cons_append]
      rfl
    | 3, _ =>
      rw [show (⟨3, _⟩ : CoreId) = 3 from rfl]
      simp only [ed4CoreTr, eFull, e1C, KahnEpoch.seq_ops, core3FullTr, commProj_append]
      rw [hUnf]
      dsimp only
      have hSg3P : c3SgLoopTrace (p25519Words ++ [0#32]) (zf ++ [0#32]) sg3 =
          ((c3SgLoopTrace (p25519Words ++ [0#32]) (zf ++ [0#32]) sg3).1, f19, g19) :=
        Prod.ext rfl hSg3Snd
      rw [hSg3P]
      dsimp only
      rw [h45_3, hC3, hEp1M.2.2.2]
      unfold c3Phase1InitTr
      dsimp only
      rw [← htI, show reduce512_8 (win4Mul16 tInit (coreTblWords 3 0 idxLo21)) = cLo21 from
        (pendingLo_parts pl0).2.2.2.2.2.2.2.2.2.2.2.2.1.symm]
      simp only [commProj_append, commProj_purePcs, commProj_c3PopX19, commProj_c3Pop18,
        commProj_feMul, show commProj (c3WaitEvTr 1#32) = [.evWait 1#32, .evClr 1#24] from rfl,
        commProj_cons_pure, commProj_cons_evSet, commProj_nil,
        List.append_nil, List.nil_append, List.append_assoc, List.cons_append]
      rfl
  · intro q sh hle hq0 hinv
    have hgt : (e1C.ops 0).length < q.get 0 := by
      have hpos := hNE_45 0
      have hlen : (eFull.ops 0).length = (e1C.ops 0).length + (ep45.ops 0).length := by
        dsimp only [eFull]; rw [KahnEpoch.seq_ops, List.length_append]
      omega
    have ⟨_, hinv45⟩ := KahnEpoch.seq_inv_right_of_gt0 e1C ep45 _ _ _ _ hgt hinv
    have hsubGet : ∀ c : CoreId, (vec4SubLens q e1C.ops).get c = q.get c - (e1C.ops c).length := by
      intro c; rcases c with ⟨n, hn⟩; match n, hn with | 0, _ | 1, _ | 2, _ | 3, _ => rfl
    have hle45 : ∀ c, (vec4SubLens q e1C.ops).get c ≤ (epPhase45Spec.ops c).length := fun c => by
      have hc := hle c
      dsimp only [eFull] at hc; rw [KahnEpoch.seq_ops, List.length_append] at hc
      dsimp only [ep45, mkEpPhase45] at hc; rw [hbEpoch_ops, List.length_map] at hc
      rw [hsubGet]
      omega
    have hq0_45 : (vec4SubLens q e1C.ops).get 0 = (epPhase45Spec.ops 0).length := by
      dsimp only [eFull] at hq0; rw [KahnEpoch.seq_ops, List.length_append] at hq0
      dsimp only [ep45, mkEpPhase45] at hq0; rw [hbEpoch_ops, List.length_map] at hq0
      rw [hsubGet]
      omega
    have hPost45 := hbEpoch_post_of_c0_done epPhase45Spec st45 epPhase45Spec_hb_ok _
      epPhase45Spec_c0_dom hle45 hq0_45 hinv45
    rcases hPost45 with ⟨h02, h3, _⟩
    have hf2 : (sh.fifos.get 2).entries =
        ((st45 2).take (epPhase45Spec.totalWr 2)).drop (epPhase45Spec.totalRd 2) :=
      h02 ⟨2, by decide⟩ (by decide)
    have hSlice2 : ((st45 2).take (epPhase45Spec.totalWr 2)).drop (epPhase45Spec.totalRd 2) =
      encR := by
      rw [epPhase45Spec_meta.2.2.1, epPhase45Spec_meta.2.2.2.2.1]
      have hst2 : st45 2 = (s2 ++ d20 ++ xRaw) ++ encR := by
        simp only [st45, epPhase45Streams, List.append_assoc]
      rw [hst2]
      have hpreLen : (s2 ++ d20 ++ xRaw).length = 54 := by
        simp only [List.length_append, hSgL.2.2.1, hd20L, hxRawL]
      rw [List.take_of_length_le (by simp only [List.length_append, hpreLen, hencRL]; omega),
        List.drop_append_of_le_length (by omega), ← hpreLen, List.drop_length, List.nil_append]
    rw [hSlice2, hEncEq] at hf2
    have h3' : (sh.fifos.get ⟨3, by decide⟩).entries.length = 1 := by
      cases hpa : epPhase45Spec.pushAny3 with
      | none =>
        have hp := epPhase45Spec_pushAny3_isSome
        simp [hpa] at hp
      | some p =>
        rw [hpa] at h3
        exact h3
    exact ⟨hf2, by rw [← hEncEq]; exact hencRL, h3'⟩

private noncomputable def ed4EpochOf (rWords : List (BitVec 32)) : KahnEpoch :=
  if h : rWords.length = 8 then Classical.choose (ed4FullEpoch_exists rWords h)
  else hbEpoch_of_check epPhase45Spec (fun _ => List.replicate 210 0#32) epPhase45Spec_hb_ok
    (fun f => by
      have hm := epPhase45Spec_meta
      rcases f with ⟨n, hn⟩
      match n, hn with
      | 0, _ =>
        rw [show (⟨0, _⟩ : FifoId) = 0 from rfl, hm.1]; simp only [List.length_replicate]; omega
      | 1, _ =>
        rw [show (⟨1, _⟩ : FifoId) = 1 from rfl, hm.2.1]; simp only [List.length_replicate]; omega
      | 2, _ =>
        rw [show (⟨2, _⟩ : FifoId) = 2 from rfl, hm.2.2.1]
        simp only [List.length_replicate]; omega
      | 3, _ =>
        rw [show (⟨3, _⟩ : FifoId) = 3 from rfl, hm.2.2.2.1]
        simp only [List.length_replicate]; omega)

private theorem ed4EpochOf_spec (rWords : List (BitVec 32)) (hr : rWords.length = 8) :
    (∀ sh, ShInitScalar rWords sh → (ed4EpochOf rWords).pre sh) ∧
    (∀ c : CoreId, commProj (ed4CoreTr rWords c) = (ed4EpochOf rWords).ops c) ∧
    (∀ q sh, (∀ c, q.get c ≤ ((ed4EpochOf rWords).ops c).length) →
      q.get 0 = ((ed4EpochOf rWords).ops 0).length → (ed4EpochOf rWords).inv q sh →
      (sh.fifos.get ⟨2, by decide⟩).entries = edScalarmultBaseSpecWords rWords ∧
      (edScalarmultBaseSpecWords rWords).length = 8 ∧
      (sh.fifos.get ⟨3, by decide⟩).entries.length = 1) := by
  simp only [ed4EpochOf, hr, ↓reduceDIte]
  exact Classical.choose_spec (ed4FullEpoch_exists rWords hr)

private theorem ed4CoreExec_indexed (rWords : List (BitVec 32)) (hr : rWords.length = 8)
    (cid : CoreId) :
    ∃ InvAt : Nat → BioCoreState → Imem → Prop,
      (∀ c im, coreImemLoaded cid im → c.trapped = false → c.pendingWb = none → c.pc = 0#32 →
        InvAt 0 c im) ∧
      (∀ c im, InvAt (ed4CoreTr rWords cid).length c im →
        CoreEndState cid c im ∧ c.pc = ed4EndPc cid ∧ coreImemLoaded cid im) ∧
      (∀ (k : Nat) (hk : k < (ed4CoreTr rWords cid).length) c im sh,
        InvAt k c im → sh.imems.get cid = im →
        c.pc = ((ed4CoreTr rWords cid)[k]'hk).1 ∧ c.trapped = false ∧ c.pendingWb = none ∧
        coreImemLoaded cid im ∧ c.pc.toNat < coreTextBytes cid ∧
        NoQuantumAccess cid c sh ∧ NoGpioAccess cid c sh ∧
        IoStepMatches cid ((ed4CoreTr rWords cid)[k]'hk).2 c sh (InvAt (k + 1))) := by
  have hSpec := ed4BuildWitnesses_valid_and_spec rWords hr
  rcases cid with ⟨n, hn⟩
  match n, hn with
  | 0, _ =>
    have hExec : CoreIoExec 0 (ed4CoreTr rWords 0)
        (fun c im => coreImemLoaded 0 im ∧ c.trapped = false ∧ c.pendingWb = none ∧ c.pc = 0#32)
        (fun c im => CoreEndState 0 c im ∧ c.pc = ed4EndPc 0 ∧ coreImemLoaded 0 im) :=
      (coreIoExec_exists_left fun (x : { p : BioCoreState × Imem //
          coreImemLoaded 0 p.2 ∧ p.1.trapped = false ∧ p.1.pendingWb = none ∧ p.1.pc = 0#32 }) =>
        c0_driver_exec x.val.1 x.val.2 (ed4BuildWitnesses rWords).c0 hSpec.1
          x.property.1 x.property.2.1 x.property.2.2.1 x.property.2.2.2).conseq
        (fun c im h => ⟨⟨(c, im), h⟩, rfl, rfl⟩) (fun _ _ h => h)
    obtain ⟨InvAt, h0, hEnd, hStep⟩ := coreIoExec_to_indexed hExec
    exact ⟨InvAt, fun c im h1 h2 h3 h4 => h0 c im ⟨h1, h2, h3, h4⟩, hEnd, hStep⟩
  | 1, _ =>
    have hExec : CoreIoExec 1 (ed4CoreTr rWords 1)
        (fun c im => coreImemLoaded 1 im ∧ c.trapped = false ∧ c.pendingWb = none ∧ c.pc = 0#32)
        (fun c im => CoreEndState 1 c im ∧ c.pc = ed4EndPc 1 ∧ coreImemLoaded 1 im) :=
      (coreIoExec_exists_left fun (x : { p : BioCoreState × Imem //
          coreImemLoaded 1 p.2 ∧ p.1.trapped = false ∧ p.1.pendingWb = none ∧ p.1.pc = 0#32 }) =>
        (c1_full_exec x.val.1 x.val.2 (ed4BuildWitnesses rWords).c1 hSpec.2.1
          x.property.1 x.property.2.1 x.property.2.2.1 x.property.2.2.2).conseq
          (fun _ _ h => h) (fun _ _ ⟨h1, h2, h3, _⟩ => ⟨h1, h3, h2⟩)).conseq
        (fun c im h => ⟨⟨(c, im), h⟩, rfl, rfl⟩) (fun _ _ h => h)
    obtain ⟨InvAt, h0, hEnd, hStep⟩ := coreIoExec_to_indexed hExec
    exact ⟨InvAt, fun c im h1 h2 h3 h4 => h0 c im ⟨h1, h2, h3, h4⟩, hEnd, hStep⟩
  | 2, _ =>
    have hExec := core2_full_exec (ed4BuildWitnesses rWords).c2 hSpec.2.2.1
    obtain ⟨InvAt, h0, hEnd, hStep⟩ := coreIoExec_to_indexed hExec
    exact ⟨InvAt, fun c im h1 h2 h3 h4 => h0 c im ⟨h1, h2, h3, h4⟩, hEnd, hStep⟩
  | 3, _ =>
    have hExec := core3_full_exec (ed4BuildWitnesses rWords).c3 hSpec.2.2.2.1
    obtain ⟨InvAt, h0, hEnd, hStep⟩ := coreIoExec_to_indexed hExec
    exact ⟨InvAt, fun c im h1 h2 h3 h4 => h0 c im ⟨h1, h2, h3, h4⟩, hEnd, hStep⟩

private noncomputable def ed4CoreAtOf (rWords : List (BitVec 32)) (cid : CoreId) :
    Nat → BioCoreState → Imem → Prop :=
  if h : rWords.length = 8 then Classical.choose (ed4CoreExec_indexed rWords h cid)
  else fun _ _ _ => False

private theorem ed4CoreAtOf_spec (rWords : List (BitVec 32)) (hr : rWords.length =
    8) (cid : CoreId) :
    (∀ c im, coreImemLoaded cid im → c.trapped = false → c.pendingWb = none → c.pc = 0#32 →
      ed4CoreAtOf rWords cid 0 c im) ∧
    (∀ c im, ed4CoreAtOf rWords cid (ed4CoreTr rWords cid).length c im →
      CoreEndState cid c im ∧ c.pc = ed4EndPc cid ∧ coreImemLoaded cid im) ∧
    (∀ (k : Nat) (hk : k < (ed4CoreTr rWords cid).length) c im sh,
      ed4CoreAtOf rWords cid k c im → sh.imems.get cid = im →
      c.pc = ((ed4CoreTr rWords cid)[k]'hk).1 ∧ c.trapped = false ∧ c.pendingWb = none ∧
      coreImemLoaded cid im ∧ c.pc.toNat < coreTextBytes cid ∧
      NoQuantumAccess cid c sh ∧ NoGpioAccess cid c sh ∧
      IoStepMatches cid ((ed4CoreTr rWords cid)[k]'hk).2 c sh (ed4CoreAtOf rWords cid (k + 1))) :=
        by
  simp only [ed4CoreAtOf, hr, ↓reduceDIte]
  exact Classical.choose_spec (ed4CoreExec_indexed rWords hr cid)

private theorem ed4CoreAtOf_imem (rWords : List (BitVec 32)) (hr : rWords.length = 8)
    (cid : CoreId) (k : Nat) (hk : k ≤ (ed4CoreTr rWords cid).length)
    (c : BioCoreState) (im : Imem) (hat : ed4CoreAtOf rWords cid k c im) :
    coreImemLoaded cid im := by
  have hs := ed4CoreAtOf_spec rWords hr cid
  by_cases hlt : k < (ed4CoreTr rWords cid).length
  · let sh : BioSharedState := { ({} : BioSharedState) with imems := Vec4.replicate im }
    have him : sh.imems.get cid = im := by
      rcases cid with ⟨n, hn⟩
      match n, hn with | 0, _ | 1, _ | 2, _ | 3, _ => rfl
    exact (hs.2.2 k hlt c im sh hat him).2.2.2.1
  · have heq : k = (ed4CoreTr rWords cid).length := by omega
    exact (hs.2.1 c im (heq ▸ hat)).2.2

private theorem c0FullTr_end_halt (w : C0RunInputs) :
    ∃ pre, c0FullTr w = pre ++ [(0x762#32, .halt)] := by
  refine ⟨c0PreLoopTr w ++ c0CombLoopTr w.combRounds (c0AfterJ21X w) ++
    ([(0x71c#32, .pure), (0x71e#32, .pure), (0x720#32, .pure)] ++
      c0Zero8Tr ++ [(0x722#32, .pure), (0x724#32, .pure)] ++
      c0PopX16Tr w.e0 ++ [(0x726#32, .pure), (0x728#32, .pure)] ++
      c0SgLoopTr w.sgRounds c0ZeroWords w.e0 ++ [(0x754#32, .pure)] ++
      c0PushX18Tr (c0FinalD w) ++
      [(0x756#32, .pure), (0x758#32, .pure), (0x75a#32, .pure)] ++
      c0PopX16Tr w.zInv ++ [(0x75c#32, .pure)] ++ c0Mul032Tr ++ [(0x75e#32, .pure)] ++
      c0PushX18Tr (c0FinalAffX w) ++ [(0x760#32, .pure)] ++ c0WaitEv2Tr), ?_⟩
  simp only [c0FullTr, c0PostLoopTr, List.append_assoc]

private theorem commCount_eq_len_of_halt_last {tr : List (BitVec 32 × BioIoOp)} {k : Nat}
    (hk : k < tr.length) (hlast : ∃ pre, tr = pre ++ [(0x762#32, .halt)])
    (hfull : commCount tr (k + 1) = (commProj tr).length) : k + 1 = tr.length := by
  rcases hlast with ⟨pre, rfl⟩
  let tr' := pre ++ [(0x762#32, BioIoOp.halt)]
  have hLastComm : (tr'[pre.length]'(by simp [tr'])).2.isComm = true := by
    simp [tr', BioIoOp.isComm]
  exact Classical.byContradiction fun hne => by
    have hltLast : k + 1 ≤ pre.length := by
      simp at hk hne
      omega
    have hmono : ∀ a b, a ≤ b → commCount tr' a ≤ commCount tr' b := by
      intro a b hab
      have hsp : tr'.take b = tr'.take a ++ (tr'.take b).drop a := by
        have h1 := (List.take_append_drop a (tr'.take b)).symm
        rw [List.take_take, Nat.min_eq_left hab] at h1
        exact h1
      unfold commCount
      rw [hsp, commProj_append, List.length_append]
      omega
    have hstepLast := (commCount_succ_comm (k := pre.length) (by simp [tr']) hLastComm).2.2
    have hle1 := hmono (k + 1) pre.length hltLast
    have hfull2 : commCount tr' (pre.length + 1) = (commProj tr').length := by
      rw [show pre.length + 1 = tr'.length by simp [tr']]
      exact commCount_full _
    change commCount tr' (k + 1) = (commProj tr').length at hfull
    omega

private theorem wave_c0_end_aux (tr : CoreId → List (BitVec 32 × BioIoOp)) (e : KahnEpoch)
    (hOps : ∀ c, commProj (tr c) = e.ops c) :
    (schedProgress (liftCommSched tr e.sched) ⟨0, 0, 0, 0⟩).get 0 = (tr 0).length := by
  have hOpsEq : (fun c => commProj (tr c)) = e.ops := funext hOps
  have hComp : schedProgress e.sched ⟨0, 0, 0, 0⟩ =
      ⟨(commProj (tr 0)).length, (commProj (tr 1)).length,
       (commProj (tr 2)).length, (commProj (tr 3)).length⟩ := by
    rw [hOps 0, hOps 1, hOps 2, hOps 3]
    exact e.sched_complete
  have hAll := (liftCommSched_unblocked_complete tr e.inv e.sched
    (hOpsEq ▸ e.sched_unblocked) hComp).2
  exact congrArg (fun v : Vec4 Nat => v.get 0) hAll

public section

/-- **Complete 4-Core `Ed4KahnSpec` Instantiation for `ed25519_4bio` Phase A (`ed4KahnSpec`):**
Composes all 4 verified RV32IMC+Zmmul+BIO firmware drivers (`c0_driver_exec`, `c1_full_exec`,
`core2_full_exec`, `core3_full_exec`) with the 5 decidably certified happens-before epochs
(`ep1Spec`..`epPhase45Spec`) and `MathModel.ed4BuildWitnesses_valid_and_spec`. -/
noncomputable def ed4KahnSpec :
    Ed4KahnSpec (List (BitVec 32)) Ed4ImemsLoaded (fun r => r.length = 8)
      ed4FeedScalar edScalarmultBaseSpecWords where
  coreImemOk := coreImemLoaded
  imemPred_iff := fun _ => Iff.rfl
  feed_frame := fun _ _ _ _ => ⟨rfl, rfl, rfl⟩
  endPc := ed4EndPc
  tr := ed4CoreTr
  coreAt := ed4CoreAtOf
  coreAt_init := fun r bio0 cid hr hR => by
    have hs := (ed4CoreAtOf_spec r hr cid).1
    have hpc0 := hR.2.1 cid (by
      rcases cid with ⟨n, hn⟩
      match n, hn with
      | 0, _ => exact (by decide : (15#4).getLsbD 0 = true)
      | 1, _ => exact (by decide : (15#4).getLsbD 1 = true)
      | 2, _ => exact (by decide : (15#4).getLsbD 2 = true)
      | 3, _ => exact (by decide : (15#4).getLsbD 3 = true))
    exact hs _ _ (hR.2.2.2.2.2.2 cid) hpc0.2.1 hpc0.2.2.1 hpc0.1
  coreAt_imem := fun r cid k c im hr hk hat => ed4CoreAtOf_imem r hr cid k hk c im hat
  coreAt_step := fun r cid k hk c im sh hr hat him => by
    have hs := (ed4CoreAtOf_spec r hr cid).2.2 k hk c im sh hat him
    exact ⟨hs.1, hs.2.1, hs.2.2.2.2.2.1, hs.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2⟩
  coreAt_end := fun r cid c im hr hat => by
    have hs := (ed4CoreAtOf_spec r hr cid).2.1 c im hat
    exact ⟨hs.1, hs.2.1⟩
  commInv := fun r p sh => (ed4EpochOf r).inv (vec4CommCount (ed4CoreTr r) p) sh
  comm_eq := fun r p sh₁ sh₂ hsc hi => (ed4EpochOf r).inv_eq _ sh₁ sh₂ hsc hi
  comm_init := fun r bio0 hr hR => by
    have hSpec := (ed4EpochOf_spec r hr).1
    have h0 : vec4CommCount (ed4CoreTr r) ⟨0, 0, 0, 0⟩ = ⟨0, 0, 0, 0⟩ := rfl
    rw [h0]
    apply (ed4EpochOf r).inv_init
    apply hSpec
    refine ⟨?_, ?_, ?_, ?_, hR.2.2.2.2.1⟩
    · simp only [ed4FeedScalar, Vec4.get_set_same]
    · simp only [ed4FeedScalar, Vec4.get_set_of_ne _ (by decide : (0 : FifoId) ≠ 1)]
      exact hR.2.2.2.1 1
    · simp only [ed4FeedScalar, Vec4.get_set_of_ne _ (by decide : (0 : FifoId) ≠ 2)]
      exact hR.2.2.2.1 2
    · simp only [ed4FeedScalar, Vec4.get_set_of_ne _ (by decide : (0 : FifoId) ≠ 3)]
      exact hR.2.2.2.1 3
  comm_step := fun r p sh cid hk hr hi => by
    have hOps := (ed4EpochOf_spec r hr).2.1
    have hle : ∀ c : CoreId, (vec4CommCount (ed4CoreTr r) p).get c ≤
        ((ed4EpochOf r).ops c).length := fun c => by
      rw [← hOps c, vec4CommCount_get]
      exact commCount_le_len _ _
    cases hcomm : ((ed4CoreTr r cid)[p.get cid]'hk).2.isComm with
    | false =>
      have hsame : vec4CommCount (ed4CoreTr r) (p.set cid (p.get cid + 1)) =
          vec4CommCount (ed4CoreTr r) p := by
        rw [vec4CommCount_set_eq, commCount_succ_nonComm hk hcomm, ← vec4CommCount_get]
        exact vec4_set_get_same _ _
      cases hop : ((ed4CoreTr r cid)[p.get cid]'hk).2 <;>
        simp [BioIoOp.isComm, hop] at hcomm ⊢
      · exact hsame ▸ hi
      · exact hsame ▸ hi
    | true =>
      obtain ⟨hq, hOpEq, hCnt⟩ := commCount_succ_comm hk hcomm
      have hq' : (vec4CommCount (ed4CoreTr r) p).get cid < ((ed4EpochOf r).ops cid).length := by
        rw [← hOps cid, vec4CommCount_get]
        exact hq
      have hStep := (ed4EpochOf r).inv_step (vec4CommCount (ed4CoreTr r) p) sh cid hq' hle hi
      have hOp : ((ed4EpochOf r).ops cid)[(vec4CommCount (ed4CoreTr r) p).get cid]'hq' =
          ((ed4CoreTr r cid)[p.get cid]'hk).2 := by
        have h1 : (ed4EpochOf r).ops cid = commProj (ed4CoreTr r cid) := (hOps cid).symm
        have h2 : (vec4CommCount (ed4CoreTr r) p).get cid =
          commCount (ed4CoreTr r cid) (p.get cid) :=
          vec4CommCount_get _ _ _
        clear hStep hi hle hCnt
        revert hq'
        rw [h1, h2]
        intro _
        exact hOpEq
      have hNext : vec4CommCount (ed4CoreTr r) (p.set cid (p.get cid + 1)) =
          (vec4CommCount (ed4CoreTr r) p).set cid ((vec4CommCount (ed4CoreTr r) p).get cid + 1) :=
            by
        rw [vec4CommCount_set_eq, hCnt, vec4CommCount_get]
      rw [hOp] at hStep
      dsimp only
      rw [hNext]
      cases hop : ((ed4CoreTr r cid)[p.get cid]'hk).2 <;> simp only [hop, CommOpStepOk] at hStep ⊢
      · exact hStep
      · exact hStep
      · exact hStep
      · exact hStep
      · exact hStep
      · exact hStep
      · exact hStep
      · exact hStep
      · refine ⟨hStep.1, ?_, hStep.2.2⟩
        have hlt0 : p.get 0 < (ed4CoreTr r 0).length := hStep.1 ▸ hk
        have hStep0 := hStep.2.1
        rw [hStep.1] at hCnt
        have hlenEq : ((ed4EpochOf r).ops 0).length = (commProj (ed4CoreTr r 0)).length := by
          rw [hOps 0]
        have hcntEnd : commCount (ed4CoreTr r 0) (p.get 0 + 1) =
            (commProj (ed4CoreTr r 0)).length := by
          rw [hCnt, ← hlenEq]
          exact hStep0
        exact commCount_eq_len_of_halt_last hlt0 (c0FullTr_end_halt _) hcntEnd
  comm_done_out := fun r p sh hr hle hp0 hi => by
    have hSpec := ed4EpochOf_spec r hr
    have hleQ : ∀ c, (vec4CommCount (ed4CoreTr r) p).get c ≤ ((ed4EpochOf r).ops c).length :=
      fun c => by rw [← hSpec.2.1 c, vec4CommCount_get]; exact commCount_le_len _ _
    have hq0 : (vec4CommCount (ed4CoreTr r) p).get 0 = ((ed4EpochOf r).ops 0).length := by
      rw [← hSpec.2.1 0, vec4CommCount_get, hp0, commCount_full]
    exact hSpec.2.2 _ sh hleQ hq0 hi
  waveSched := fun r => liftCommSched (ed4CoreTr r) (ed4EpochOf r).sched
  wave_unblocked := fun r hr => by
    have hOps := (ed4EpochOf_spec r hr).2.1
    have hOpsEq : (fun c => commProj (ed4CoreTr r c)) = (ed4EpochOf r).ops := funext hOps
    have hComp : schedProgress (ed4EpochOf r).sched ⟨0, 0, 0, 0⟩ =
        ⟨(commProj (ed4CoreTr r 0)).length, (commProj (ed4CoreTr r 1)).length,
         (commProj (ed4CoreTr r 2)).length, (commProj (ed4CoreTr r 3)).length⟩ := by
      rw [hOps 0, hOps 1, hOps 2, hOps 3]
      exact (ed4EpochOf r).sched_complete
    exact (liftCommSched_unblocked_complete (ed4CoreTr r) (ed4EpochOf r).inv (ed4EpochOf r).sched
      (hOpsEq ▸ (ed4EpochOf r).sched_unblocked) hComp).1
  wave_reaches_c0_end := fun r hr =>
    wave_c0_end_aux (ed4CoreTr r) (ed4EpochOf r) (ed4EpochOf_spec r hr).2.1

/-- **P0-2 Decidable-Certificate Progress (`ed25519_4bio_kahn_progress`):**
At every unfinished 4-core instruction progress vector `p`, at least one core `cid` is guaranteed
unblocked (`CommOpEnabled`) in every reachable `ed4KahnSpec.commInv` state — derived directly from
the 5 decidable happens-before certificates (`ep1Spec_hb_ok`..`epPhase45Spec_hb_ok`). -/
theorem ed25519_4bio_kahn_progress (rWords : List (BitVec 32)) (hr : rWords.length = 8) :
    ∀ p, (∀ c : CoreId, p.get c ≤ (ed4KahnSpec.tr rWords c).length) →
      (∃ c : CoreId, p.get c < (ed4KahnSpec.tr rWords c).length) →
      ∃ (cid : CoreId) (hk : p.get cid < (ed4KahnSpec.tr rWords cid).length),
        ∀ sh, ed4KahnSpec.commInv rWords p sh →
          CommOpEnabled ((ed4KahnSpec.tr rWords cid)[p.get cid]'hk).2 sh :=
  commEpoch_progress_lift (ed4CoreTr rWords) (ed4EpochOf rWords)
    (ed4EpochOf_spec rWords hr).2.1

/-- Projection `ed4KahnSpec.tr = ed4CoreTr` for downstream RTL lift without exposing internals. -/
theorem ed4KahnSpec_tr : ed4KahnSpec.tr = ed4CoreTr := by rfl

/-- Exported step-level metadata from `ed4KahnSpec.coreAt` (used for the full-run `qPicoRv32` lift).
-/
theorem ed4KahnSpec_coreAt_meta (rWords : List (BitVec 32)) (hr : rWords.length = 8)
    (cid : CoreId) (k : Nat) (hk : k < (ed4KahnSpec.tr rWords cid).length)
    (c : BioCoreState) (im : Imem) (sh : BioSharedState)
    (hat : ed4KahnSpec.coreAt rWords cid k c im) (him : sh.imems.get cid = im) :
    c.pc = ((ed4KahnSpec.tr rWords cid)[k]'hk).1 ∧ c.trapped = false ∧ c.pendingWb = none ∧
    coreImemLoaded cid im ∧ c.pc.toNat < coreTextBytes cid := by
  have hs := (ed4CoreAtOf_spec rWords hr cid).2.2 k hk c im sh hat him
  exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_4Bio
