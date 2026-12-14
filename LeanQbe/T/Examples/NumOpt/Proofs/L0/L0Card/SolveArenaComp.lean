/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Card.CompleteSpecs
public import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Card.SolveArenaTailComp
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Card.SolveBytes
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Card.PathEntryHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Card.MathHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.CheckerHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Solver.SolveEntryHelpers
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalcExt.SubExpr
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.L0Card.SolveArenaComp`: Arena Completeness WP (`bwen_l0_card_solve_arena_comp_wp`)

Proves `bwen_l0_card_solve_arena_comp_wp` against `bwenL0CardSolveArenaCompSpec` (`M = 1`, BOTH
`.atMost K` & `.exact K`, unconditional `rc = 1#64` + `BwenL0CardBytesWitness` under
`BwenL0CardCompletePre`, `<= std3`, zero `sorry`, zero `maxHeartbeats` overrides, zero `ac_rfl`).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true
set_option framecalc.foldPk false

namespace LeanQbe.T.Examples.NumOpt.Proofs.L0Card.SolveArenaComp

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext FC.Head LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Src.L0CardSolver
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.MathHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.PathEntryHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.CompleteSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.SolveArenaTailComp
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.SolveBytes
open LeanQbe.T.Examples.GrindCheckers.Common
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind

private theorem sep_slab_cfg_pack
    (Ppb Plam Pwarm PcfgH Phdr Pphi Ppbeta Pprob Pst Pw2n Pbc Ptc Prc Pcj Pg Pcur Pstk Ptail R :
      Mem 64 → Prop) :
    (Ppb ⋆ (Plam ⋆ Pwarm ⋆ PcfgH) ⋆
      (Phdr ⋆ Pphi ⋆ Ppbeta ⋆ Pprob ⋆ Pst ⋆ Pw2n ⋆ Pbc ⋆ Ptc ⋆ Prc ⋆ Pcj ⋆ Pg ⋆ Pcur ⋆ Pstk ⋆
        Ptail) ⋆ R) =
    (Ppb ⋆ Pprob ⋆ Plam ⋆ Phdr ⋆ Pst ⋆ Pphi ⋆ Ppbeta ⋆ Pbc ⋆ Ptc ⋆ Prc ⋆ Pw2n ⋆ Pcj ⋆ Pg ⋆
      Pcur ⋆ Pstk ⋆ Pwarm ⋆ (PcfgH ⋆ Ptail ⋆ R)) := by sep_perm

private theorem sep_slab_cfg_unpack
    (Ppb Plam Phdr Pphi Ppbeta Pprob Pst Pw2n Pbc Ptc Prc Pcj Pg Pcur Pstk Pwarm PcfgH Ptail R :
      Mem 64 → Prop) :
    (Ppb ⋆ Plam ⋆ Phdr ⋆ Pphi ⋆ Ppbeta ⋆ Pprob ⋆ Pst ⋆ Pw2n ⋆ Pbc ⋆ Ptc ⋆ Prc ⋆ Pcj ⋆ Pg ⋆
      Pcur ⋆ Pstk ⋆ Pwarm ⋆ (PcfgH ⋆ Ptail ⋆ R)) =
    (Ppb ⋆ (Plam ⋆ Pwarm ⋆ PcfgH) ⋆
      (Phdr ⋆ Pphi ⋆ Ppbeta ⋆ Pprob ⋆ Pst ⋆ Pw2n ⋆ Pbc ⋆ Ptc ⋆ Prc ⋆ Pcj ⋆ Pg ⋆ Pcur ⋆ Pstk ⋆
        Ptail) ⋆ R) := by sep_perm

/-- Generic byte-level arena completeness precondition parameterized by `DfsCoreCallOk`,
shared verbatim between S3-B strong-convexity completeness and CR-3 relaxed completeness! -/
@[expose] public def BwenL0CardArenaGenPre (Γ : Env) (probBytes cfgBytes : List UInt8)
    (workLen : Nat) : Prop :=
  ∃ (pws cws : List (BitVec 64)) (P : UnifiedProb) (lam0 : RVec P.p),
    bytes64 pws = probBytes ∧ bytes64 cws = cfgBytes ∧
    decodeProbWords pws = some P ∧ L0CardValidProb P lam0 ∧
    let tolBit := cws.getD 0 0#64
    let maxNodesBit := cws.getD 1 0#64
    let flagsBit := cws.getD 2 0#64
    let kBit := cws.getD 3 0#64
    f64IsFinite tolBit = true ∧ 0 ≤ f64ValRat tolBit ∧
    (flagsBit &&& 8#64) = 0#64 ∧ ((flagsBit >>> 8) &&& 255#64).toNat = 1 ∧ kBit.toNat ≤ P.p ∧
    (if (flagsBit &&& 4#64) == 0#64 then cws.length = 4 + P.p
     else ∃ warmCnt : Nat, cws.getD (4 + P.p) 0#64 = BitVec.ofNat 64 warmCnt ∧
       warmCnt ≤ 1 ∧ cws.length = 5 + P.p + warmCnt * P.p) ∧
    (∀ j : Fin P.p, f64IsFinite (cws.getD (4 + j.val) 0#64) = true ∧
      f64ValRat (cws.getD (4 + j.val) 0#64) = lam0 j) ∧
    bwenL0CardWorkBytes P.n P.p 1 0 ≤ workLen ∧ workLen % 8 = 0 ∧
    (∀ maxNodes : BitVec 64, maxNodes.toNat = l0CardEffMaxNodes maxNodesBit →
      DfsCoreCallOk Γ tolBit maxNodes flagsBit kBit P lam0)

private theorem sa_post_slab_comp_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {probPtr plen cfgPtr workPtr a104 a192 nBV pBV tol flags kBV maxNodes warmCntBV : BitVec 64}
    {hasWarm exactCard : Bool}
    {pBs cBs wBsCur : List UInt8} {pws cws : List (BitVec 64)} {P : UnifiedProb} {lam0 : RVec P.p}
    {R : Mem 64 → Prop} {m0 : Mem 64}
    (hParse : Γ.Has "bwen_l0_card_parse_prob_arena" bwenL0CardParseProbArenaSpec)
    (hValC : Γ.Has "bwen_l0_card_validate_prob" bwenL0CardValidateProbCompSpec)
    (hPrimal : Γ.Has "bwen_l0_card_primal_upper" bwenL0CardPrimalUpperSpec)
    (hPoolIns : Γ.Has "bwen_l0_card_pool_insert" bwenL0CardPoolInsertSpec)
    (hDfsOk : DfsCoreCallOk Γ tol maxNodes flags kBV P lam0)
    (ha104 : a104 = 104#64) (ha192 : a192 = 192#64)
    (hpLen : pBs.length = plen.toNat) (hp60 : pBs.length < 2 ^ 60)
    (hpNoWrap : probPtr.toNat + pBs.length < 2 ^ 64)
    (hcNoWrap : cfgPtr.toNat + cBs.length < 2 ^ 64)
    (hwNoWrap : workPtr.toNat + wBsCur.length < 2 ^ 64)
    (hPws : bytes64 pws = pBs) (hdecP : decodeProbWords pws = some P)
    (hL0P : L0CardValidProb P lam0)
    (hnBV : nBV.toNat = P.n) (hpBV : pBV.toNat = P.p)
    (hFlagsPath0 : (flags &&& 8#64) = 0#64) (hPoolM1 : ((flags >>> 8) &&& 255#64) = 1#64)
    (hKLe : kBV.toNat ≤ P.p)
    (hHasWarmEq : hasWarm = ((flags &&& 4#64) != 0#64))
    (hExactEq : exactCard = ((flags &&& 1#64) != 0#64))
    (hwGeNeed : bwenL0CardWorkBytes P.n P.p 1 0 ≤ wBsCur.length)
    (hwMod8 : wBsCur.length % 8 = 0) (hw60 : wBsCur.length < 2 ^ 60)
    (hcwsB : bytes64 cws = cBs) (hcwsGet0 : cws.getD 0 0#64 = tol)
    (hcwsGet2 : cws.getD 2 0#64 = flags) (hcwsGet3 : cws.getD 3 0#64 = kBV)
    (hlamVal : ∀ j : Fin P.p,
      f64IsFinite (cws.getD (4 + j.val) 0#64) = true ∧
      f64ValRat (cws.getD (4 + j.val) 0#64) = lam0 j)
    (htolF : f64IsFinite tol = true) (htolNN : 0 ≤ f64ValRat tol)
    (hcwsShape : if hasWarm then
        cws.getD (4 + P.p) 0#64 = warmCntBV ∧ warmCntBV.toNat ≤ 1 ∧
        cws.length = 5 + P.p + warmCntBV.toNat * P.p
      else cws.length = 4 + P.p)
    (hm0 : (bytes probPtr pBs ⋆ bytes cfgPtr cBs ⋆ bytes workPtr wBsCur ⋆ R) m0)
    (hQ : ∀ (wOut : List UInt8) (m' : Mem 64),
      wOut.length = wBsCur.length →
      (bytes probPtr pBs ⋆ bytes cfgPtr cBs ⋆ bytes workPtr wOut ⋆ R) m' →
      BwenL0CardBytesWitness pBs cBs wOut →
      Q (1#64, ()) m') :
    wp Γ Q X (saPostSlabSub probPtr plen cfgPtr workPtr a104 a192 nBV pBV tol flags kBV
      1#64 hasWarm exactCard maxNodes warmCntBV) m0 := by
  subst ha104 ha192
  have hn1 : 1 ≤ P.n := P.hn.1; have hnM : P.n ≤ bwenMaxDim := P.hn.2
  have hp1 : 1 ≤ P.p := P.hp.1; have hpM : P.p ≤ l0CardMaxP := hL0P.2.2.1
  let stride := bwenAlign8 P.p
  let oPHi := bwenOutHdrBytes; let oPBeta := oPHi + 8; let oProb := oPBeta + P.p * 8
  let oSt := oProb + bwenAlign8 104; let oW2n := oSt + bwenAlign8 192
  let oBCand := oW2n + 2 * P.n * 8; let oTCand := oBCand + P.p * 8
  let oRCand := oTCand + P.n * 8; let oCj := oRCand + P.n * 8
  let oG := oCj + P.p * 8; let oCur := oG + P.p * 8
  let oStk := oCur + stride; let oEnd := oStk + (P.p + 2) * stride
  have hcwsGe4p : 4 + P.p ≤ cws.length := by cases hasWarm <;> simp at hcwsShape <;> omega
  have hcwsLt64 : 8 * cws.length ≤ 2 ^ 64 := by
    cases hasWarm
    · simp only [Bool.false_eq_true, ↓reduceIte] at hcwsShape; unfold l0CardMaxP at hpM; omega
    · simp only [↓reduceIte] at hcwsShape; unfold l0CardMaxP at hpM
      have : warmCntBV.toNat * P.p ≤ 1 * 16384 := Nat.mul_le_mul hcwsShape.2.1 hpM; omega
  have hcBsLen : cBs.length = 8 * cws.length := by rw [← hcwsB, bytes64_length_eq]
  have hLamPtrNe0 : cfgPtr + 32#64 ≠ 0#64 :=
    bv64_add_ne_zero_of_no_wrap (off := 32) (by decide) (by omega) hcNoWrap
  have hProbPtrNe0 : workPtr + BitVec.ofNat 64 oProb ≠ 0#64 :=
    bv64_add_ne_zero_of_no_wrap (off := oProb)
      (by dsimp only [oProb, oPBeta, oPHi, bwenOutHdrBytes]; omega)
      (Nat.le_trans (work_bytes_gt_oProb hn1 hnM hp1 hpM) hwGeNeed) hwNoWrap
  let lam0Ws := (cws.drop 4).take P.p
  let warmBetaWs := cws.drop (5 + P.p)
  have hlam0L : lam0Ws.length = P.p := by dsimp only [lam0Ws]; simp; omega
  have hlam0Val : ∀ j : Fin P.p,
      f64IsFinite (lam0Ws.getD j.val 0#64) = true ∧ f64ValRat (lam0Ws.getD j.val 0#64) = lam0 j :=
    fun j => by
      have hget : lam0Ws.getD j.val 0#64 = cws.getD (4 + j.val) 0#64 := by
        simp only [lam0Ws, List.getD_eq_getElem?_getD, List.getElem?_take, List.getElem?_drop,
          j.isLt, ↓reduceIte]
      rw [hget]; exact hlamVal j
  have hWarmCfg : hasWarm = true →
      warmCntBV.toNat ≤ 1 ∧ warmBetaWs.length = warmCntBV.toNat * P.p := fun hw => by
    simp only [hw, ↓reduceIte] at hcwsShape
    exact ⟨hcwsShape.2.1, by dsimp only [warmBetaWs]; simp; omega⟩
  have hCfgSplit : bytes cfgPtr cBs =
      (array64 (cfgPtr + 32#64) lam0Ws ⋆
        (if hasWarm then array64 (cfgPtr + 32#64 + pBV * 8#64 + 8#64) warmBetaWs else emp) ⋆
        (array64 cfgPtr (cws.take 4) ⋆
          (if hasWarm then array64 (cfgPtr + 32#64 + pBV * 8#64) [cws.getD (4 + P.p) 0#64]
           else emp))) := by
    rw [← hcwsB, bytes_bytes64_eq_array64 cfgPtr cws hcwsLt64,
      array64_split_at cfgPtr cws 4 (by omega)]
    have h32 : BitVec.ofNat 64 (8 * 4) = 32#64 := rfl
    rw [h32, array64_split_at (cfgPtr + 32#64) (cws.drop 4) P.p (by simp; omega), List.drop_drop]
    have hp8Addr : cfgPtr + 32#64 + BitVec.ofNat 64 (8 * P.p) = cfgPtr + 32#64 + pBV * 8#64 := by
      congr 1; apply BitVec.eq_of_toNat_eq; unfold l0CardMaxP at hpM
      simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, hpBV]
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
    rw [hp8Addr]
    cases hasWarm
    · simp only [Bool.false_eq_true, ↓reduceIte] at hcwsShape ⊢
      have hNil : cws.drop (4 + P.p) = [] := by apply List.eq_nil_of_length_eq_zero; simp; omega
      rw [hNil, array64_nil, sep_emp, sep_emp]; exact (by sep_perm)
    · simp only [↓reduceIte] at hcwsShape ⊢
      rw [array64_split_at (cfgPtr + 32#64 + pBV * 8#64) (cws.drop (4 + P.p)) 1 (by simp; omega),
        List.drop_drop]
      have htk1 : (cws.drop (4 + P.p)).take 1 = [cws.getD (4 + P.p) 0#64] := by
        apply List.ext_getElem (by simp; omega)
        intro i hi1 hi2; have hi0 : i = 0 := by simp at hi2; omega
        subst hi0
        simp only [List.getElem_take, List.getElem_drop, Nat.add_zero, List.getElem_cons_zero,
          List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : 4 + P.p < cws.length),
          Option.getD_some]
      have h8 : BitVec.ofNat 64 (8 * 1) = 8#64 := rfl
      have h5p : 4 + P.p + 1 = 5 + P.p := by omega
      rw [htk1, h8, h5p]; dsimp only [lam0Ws, warmBetaWs]; exact (by sep_perm)
  obtain ⟨hdrW, pHiW, pBetaW, probW, stW, w2nW, bcW, tcW, rcW, cjW, gW, curB, stkB, tailB,
    hhL, hpHiL, hpBetaL, hpL, hstL, hw2L, hbcL, htcL, hrcL, hcjL, hgL, hcurL, hstkL, _, _,
    hSlabSplit, hSlabRejoin⟩ :=
    l0_card_work_slab_split (workPtr := workPtr) (wBs := wBsCur) (flags := 0)
      hn1 hnM hp1 hpM (by decide) (Or.inl ⟨rfl, by unfold l0CardMaxM; decide⟩)
      hwGeNeed hw60 hwMod8
  rcases hdrW with _ | ⟨hw0, _ | ⟨hw1, _ | ⟨hw2, _ | ⟨hw3, _ | ⟨hw4, _ | ⟨hw5, _ | ⟨hw6,
    _ | ⟨hw7, _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> simp at hhL
  rcases stW with _ | ⟨sw0, _ | ⟨sw1, _ | ⟨sw2, _ | ⟨sw3, _ | ⟨sw4, _ | ⟨sw5, _ | ⟨sw6,
    _ | ⟨sw7, _ | ⟨sw8, _ | ⟨sw9, _ | ⟨sw10, _ | ⟨sw11, _ | ⟨sw12, _ | ⟨sw13, _ | ⟨sw14,
    _ | ⟨sw15, _ | ⟨sw16, _ | ⟨sw17, _ | ⟨sw18, _ | ⟨sw19, _ | ⟨sw20, _ | ⟨sw21, _ | ⟨sw22,
    _ | ⟨sw23, _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> simp at hstL
  unfold saPostSlabSub
  sym =>
    fsteps_nogrp
    ftactic =>
      have hOffEqs := l0_card_slab_offs_eq (workPtr := workPtr) (nBV := nBV) (pBV := pBV)
        (slotsBV := 1#64) (by rw [hnBV]; exact hnM) (by rw [hpBV]; exact hpM)
        (by unfold l0CardMaxP; decide)
      rw [hnBV, hpBV] at hOffEqs
      let RcfgTail : Mem 64 → Prop :=
        array64 cfgPtr (cws.take 4) ⋆
          (if hasWarm then array64 (cfgPtr + 32#64 + pBV * 8#64) [cws.getD (4 + P.p) 0#64]
           else emp) ⋆
          bytes (workPtr + BitVec.ofNat 64 oEnd) tailB ⋆ R
      have hm0Pack : (bytes probPtr pBs ⋆ array64 (workPtr + BitVec.ofNat 64 oProb) probW ⋆
          array64 (cfgPtr + 32#64) lam0Ws ⋆
          array64 workPtr [hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7] ⋆
          array64 (workPtr + BitVec.ofNat 64 oSt) [sw0, sw1, sw2, sw3, sw4, sw5, sw6, sw7, sw8,
            sw9, sw10, sw11, sw12, sw13, sw14, sw15, sw16, sw17, sw18, sw19, sw20, sw21, sw22,
            sw23] ⋆
          array64 (workPtr + BitVec.ofNat 64 oPHi) pHiW ⋆
          array64 (workPtr + BitVec.ofNat 64 oPBeta) pBetaW ⋆
          array64 (workPtr + BitVec.ofNat 64 oBCand) bcW ⋆
          array64 (workPtr + BitVec.ofNat 64 oTCand) tcW ⋆
          array64 (workPtr + BitVec.ofNat 64 oRCand) rcW ⋆
          array64 (workPtr + BitVec.ofNat 64 oW2n) w2nW ⋆
          array64 (workPtr + BitVec.ofNat 64 oCj) cjW ⋆
          array64 (workPtr + BitVec.ofNat 64 oG) gW ⋆
          array (t := i8) (workPtr + BitVec.ofNat 64 oCur) curB ⋆
          array (t := i8) (workPtr + BitVec.ofNat 64 oStk) stkB ⋆
          (if hasWarm then array64 (cfgPtr + 32#64 + pBV * 8#64 + 8#64) warmBetaWs else emp) ⋆
          OpaqueFrame RcfgTail) m0 := by
        unfold OpaqueFrame; dsimp only [RcfgTail]
        rw [hSlabSplit, hCfgSplit] at hm0
        dsimp only [oPHi, oPBeta, oProb, oSt, oW2n, oBCand, oTCand, oRCand, oCj, oG, oCur, oStk,
          oEnd, stride] at hm0 ⊢
        simp only [Nat.one_mul] at hm0
        exact sep_cast hm0 (sep_slab_cfg_pack _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)
      have hCallP2 := sa_parse2_comp_wp (X := X) (maxNodes := maxNodes) (warmCntBV := warmCntBV)
        hParse hValC hPrimal hPoolIns hDfsOk hpLen hp60 hpNoWrap hProbPtrNe0 hLamPtrNe0 hPws hdecP
        hL0P hpBV hExactEq hKLe hlam0L hlam0Val htolF htolNN hWarmCfg hpHiL hpBetaL hpL hw2L hbcL
        htcL hrcL hcjL hgL hcurL hstkL hm0Pack
        (fun hdr' pHi' pBeta' prob' st' w2n' bc' tc' rc' cj' g' cur' stk' m1
            hh' hpHi' hpBeta' hp' hst' hw2' hbc' htc' hrc' hcj' hg' hcur' hstk' hm1
            h0 h1F h2F h3F h6 h7 hFin hInv => by
          obtain ⟨wBs', hL', hTakeH, hTakePHi, hTakePBeta, hEq'⟩ :=
            hSlabRejoin hdr' pHi' pBeta' prob' st' w2n' bc' tc' rc' cj' g' cur' stk'
              hh' hpHi' hpBeta' hp' hst' hw2' hbc' htc' hrc' hcj' hg' hcur' hstk'
          refine hQ wBs' m1 hL' ?_ ?_
          · unfold OpaqueFrame at hm1; dsimp only [RcfgTail] at hm1
            rw [hEq', hCfgSplit]
            dsimp only [oPHi, oPBeta, oProb, oSt, oW2n, oBCand, oTCand, oRCand, oCj, oG, oCur,
              oStk, oEnd, stride] at hm1 ⊢
            simp only [Nat.one_mul]
            exact sep_cast hm1 (sep_slab_cfg_unpack _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)
          · refine ⟨pws, cws, hdr', pHi', pBeta', P, lam0, tol, cws.getD 1 0#64, flags, kBV,
              1, 1, hPws, hcwsB, hTakeH.symm, hTakePHi.symm, hTakePBeta.symm, hdecP, hL0P,
              hcwsGet0, rfl, hcwsGet2, hcwsGet3, htolF, htolNN, hFlagsPath0,
              by rw [hPoolM1]; rfl, by decide, by unfold l0CardMaxM; decide, hKLe, ?_, hlamVal,
              hh', h0, h1F, h2F, h3F, h6, h7, hpHi', hpBeta', by decide, by decide, hFin, hInv⟩
            cases hasWarm
            · have hf0 : ((flags &&& 4#64) == 0#64) = true := by
                have : ((flags &&& 4#64) != 0#64) = false := hHasWarmEq.symm
                simpa [bne] using this
              simp only [hf0, ↓reduceIte]; simp only [Bool.false_eq_true, ↓reduceIte] at hcwsShape
              exact hcwsShape
            · have hf1 : ((flags &&& 4#64) == 0#64) = false := by
                have : ((flags &&& 4#64) != 0#64) = true := hHasWarmEq.symm
                simpa [bne] using this
              simp only [hf1, Bool.false_eq_true, ↓reduceIte]
              simp only [↓reduceIte] at hcwsShape
              exact ⟨warmCntBV.toNat, by rw [hcwsShape.1]; simp, hcwsShape.2.1, hcwsShape.2.2⟩)
      have hM1N : (1#64 : BitVec 64).toNat = 1 := rfl
      simp only [hM1N, Nat.one_mul] at hOffEqs
      rw [hOffEqs.1, hOffEqs.2.1, hOffEqs.2.2.1, hOffEqs.2.2.2.1, hOffEqs.2.2.2.2.1,
        hOffEqs.2.2.2.2.2.1, hOffEqs.2.2.2.2.2.2.1, hOffEqs.2.2.2.2.2.2.2.1,
        hOffEqs.2.2.2.2.2.2.2.2.1, hOffEqs.2.2.2.2.2.2.2.2.2.1,
        hOffEqs.2.2.2.2.2.2.2.2.2.2.1, hOffEqs.2.2.2.2.2.2.2.2.2.2.2]
      fsplit_wp hCallP2

private theorem sa_after_work_comp_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {probPtr plen cfgPtr clen workPtr a104 a192 nBV pBV tol flags kBV poolMBV maxNodes :
      BitVec 64}
    {hasWarm exactCard : Bool}
    {pBs cBs wBs : List UInt8} {pws cws hdrCur tmpP : List (BitVec 64)}
    {P : UnifiedProb} {lam0 : RVec P.p} {R : Mem 64 → Prop} {m0 : Mem 64}
    (hParse : Γ.Has "bwen_l0_card_parse_prob_arena" bwenL0CardParseProbArenaSpec)
    (hValC : Γ.Has "bwen_l0_card_validate_prob" bwenL0CardValidateProbCompSpec)
    (hPrimal : Γ.Has "bwen_l0_card_primal_upper" bwenL0CardPrimalUpperSpec)
    (hPoolIns : Γ.Has "bwen_l0_card_pool_insert" bwenL0CardPoolInsertSpec)
    (hDfsOk : DfsCoreCallOk Γ tol maxNodes flags kBV P lam0)
    (ha104 : a104 = 104#64) (ha192 : a192 = 192#64) (hPoolMBV : poolMBV = 1#64)
    (hpLen : pBs.length = plen.toNat) (hcLen : cBs.length = clen.toNat)
    (hp60 : pBs.length < 2 ^ 60) (hc60 : cBs.length < 2 ^ 60) (hw60 : wBs.length < 2 ^ 60)
    (hpNoWrap : probPtr.toNat + pBs.length < 2 ^ 64)
    (hcNoWrap : cfgPtr.toNat + cBs.length < 2 ^ 64)
    (hwNoWrap : workPtr.toNat + wBs.length < 2 ^ 64)
    (hwMod8 : wBs.length % 8 = 0) (hwGe168 : 168 ≤ wBs.length)
    (hPws : bytes64 pws = pBs) (hdecP : decodeProbWords pws = some P)
    (hL0P : L0CardValidProb P lam0)
    (hnBV : nBV.toNat = P.n) (hpBV : pBV.toNat = P.p)
    (hFlagsPath0 : (flags &&& 8#64) = 0#64) (hPoolM1 : ((flags >>> 8) &&& 255#64) = 1#64)
    (hKLe : kBV.toNat ≤ P.p)
    (hHasWarmEq : hasWarm = ((flags &&& 4#64) != 0#64))
    (hExactEq : exactCard = ((flags &&& 1#64) != 0#64))
    (hwGeNeed : bwenL0CardWorkBytes P.n P.p 1 0 ≤ wBs.length)
    (hcwsB : bytes64 cws = cBs) (hcwsGet0 : cws.getD 0 0#64 = tol)
    (hcwsGet2 : cws.getD 2 0#64 = flags) (hcwsGet3 : cws.getD 3 0#64 = kBV)
    (hlamVal : ∀ j : Fin P.p,
      f64IsFinite (cws.getD (4 + j.val) 0#64) = true ∧
      f64ValRat (cws.getD (4 + j.val) 0#64) = lam0 j)
    (htolF : f64IsFinite tol = true) (htolNN : 0 ≤ f64ValRat tol)
    (hPreShape : if (flags &&& 4#64) == 0#64 then cws.length = 4 + P.p
      else ∃ warmCnt : Nat, cws.getD (4 + P.p) 0#64 = BitVec.ofNat 64 warmCnt ∧
        warmCnt ≤ 1 ∧ cws.length = 5 + P.p + warmCnt * P.p)
    (hhdrL : hdrCur.length = 8) (htmpL : tmpP.length = 13)
    (hm0 : (bytes probPtr pBs ⋆ bytes cfgPtr cBs ⋆
      array64 workPtr hdrCur ⋆ array64 (workPtr + 64#64) tmpP ⋆
      bytes (workPtr + 168#64) (wBs.drop 168) ⋆ R) m0)
    (hQ : ∀ (wOut : List UInt8) (m' : Mem 64),
      wOut.length = wBs.length →
      (bytes probPtr pBs ⋆ bytes cfgPtr cBs ⋆ bytes workPtr wOut ⋆ R) m' →
      BwenL0CardBytesWitness pBs cBs wOut →
      Q (1#64, ()) m') :
    wp Γ Q X (saAfterWorkSub probPtr plen cfgPtr clen workPtr a104 a192 nBV pBV tol flags
      kBV poolMBV hasWarm exactCard maxNodes) m0 := by
  subst ha104 ha192 hPoolMBV
  have hpM : P.p ≤ l0CardMaxP := hL0P.2.2.1
  have hcwsLen8 : cws.length * 8 = clen.toNat := by
    have := congrArg List.length hcwsB; rw [bytes64_length_eq] at this; omega
  unfold saAfterWorkSub
  refine wp_join_same (ts := [i64])
    (fun (warmCntBV, ()) =>
      if hasWarm then
        cws.getD (4 + P.p) 0#64 = warmCntBV ∧ warmCntBV.toNat ≤ 1 ∧
        cws.length = 5 + P.p + warmCntBV.toNat * P.p
      else cws.length = 4 + P.p)
    (fun _ (warmCntBV, ()) hcwsShape => ?_) (fun J hJ => ?_)
  · obtain ⟨hwCurL, _, hEqW⟩ := rejoin_work_tmp_prob (workPtr := workPtr) (wBs := wBs)
      hhdrL htmpL hwGe168 hw60
    have hmCur : (bytes probPtr pBs ⋆ bytes cfgPtr cBs ⋆
        bytes workPtr (bytes64 hdrCur ++ bytes64 tmpP ++ wBs.drop 168) ⋆ R) m0 := by
      rw [hEqW]; exact sep_cast hm0 (by sep_perm)
    have hCall := sa_post_slab_comp_wp (X := X) (maxNodes := maxNodes) (warmCntBV := warmCntBV)
      hParse hValC hPrimal hPoolIns hDfsOk rfl rfl hpLen hp60 hpNoWrap hcNoWrap
      (by rw [hwCurL]; exact hwNoWrap) hPws hdecP hL0P hnBV hpBV hFlagsPath0 hPoolM1 hKLe
      hHasWarmEq hExactEq (hwCurL.symm ▸ hwGeNeed) (hwCurL.symm ▸ hwMod8) (hwCurL.symm ▸ hw60)
      hcwsB hcwsGet0 hcwsGet2 hcwsGet3 hlamVal htolF htolNN hcwsShape hmCur
      fun wOut m' hL' hm' hw => hQ wOut m' (hL'.trans hwCurL) hm' hw
    fsplit_wp hCall
  · cases hasWarm
    · have hf0 : ((flags &&& 4#64) == 0#64) = true := by
        have : ((flags &&& 4#64) != 0#64) = false := hHasWarmEq.symm; simpa [bne] using this
      simp only [hf0, ↓reduceIte] at hPreShape
      have hclEq : clen = 32#64 + pBV * 8#64 := by
        apply BitVec.eq_of_toNat_eq; unfold l0CardMaxP at hpM
        simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, hpBV]
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
      sym =>
        fsteps_nogrp
        tactic => simp only [Bool.false_eq_true, ↓reduceIte]; exact hPreShape
    · have hf1 : ((flags &&& 4#64) == 0#64) = false := by
        have : ((flags &&& 4#64) != 0#64) = true := hHasWarmEq.symm; simpa [bne] using this
      simp only [hf1, Bool.false_eq_true, ↓reduceIte] at hPreShape
      obtain ⟨warmCnt, hwcGet, hwcLe1, hwcLen⟩ := hPreShape
      have hcwsGe5p : 5 + P.p ≤ cws.length := by omega
      have hGe40 : ¬(clen.toNat < (32#64 + pBV * 8#64 + 8#64).toNat) := by
        unfold l0CardMaxP at hpM
        simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, hpBV]
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt (by omega)]; omega
      have hCfgCell : bytes cfgPtr cBs =
          (cell64 (cfgPtr + (32#64 + pBV * 8#64)) (cws.getD (4 + P.p) 0#64) ⋆
            (array64 cfgPtr (cws.take (4 + P.p)) ⋆
             array64 (cfgPtr + BitVec.ofNat 64 (8 * (5 + P.p))) (cws.drop (5 + P.p)))) := by
        rw [← hcwsB, bytes_bytes64_eq_array64 cfgPtr cws (by omega),
          array64_split_at cfgPtr cws (4 + P.p) (by omega),
          array64_split_at (cfgPtr + BitVec.ofNat 64 (8 * (4 + P.p)))
            (cws.drop (4 + P.p)) 1 (by simp; omega), List.drop_drop]
        have htk1 : (cws.drop (4 + P.p)).take 1 = [cws.getD (4 + P.p) 0#64] := by
          apply List.ext_getElem (by simp; omega)
          intro i hi1 hi2; have hi0 : i = 0 := by simp at hi2; omega
          subst hi0
          simp only [List.getElem_take, List.getElem_drop, Nat.add_zero,
            List.getElem_cons_zero, List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem (by omega : 4 + P.p < cws.length), Option.getD_some]
        have hA1 : cfgPtr + BitVec.ofNat 64 (8 * (4 + P.p)) =
            cfgPtr + (32#64 + pBV * 8#64) := by
          congr 1; apply BitVec.eq_of_toNat_eq; unfold l0CardMaxP at hpM
          simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, hpBV]
          rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
        have hA2 : cfgPtr + BitVec.ofNat 64 (8 * (4 + P.p)) + BitVec.ofNat 64 (8 * 1) =
            cfgPtr + BitVec.ofNat 64 (8 * (5 + P.p)) := by
          rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
          unfold l0CardMaxP at hpM
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
          rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
        have h5p : 4 + P.p + 1 = 5 + P.p := by omega
        rw [htk1, hA2, hA1, h5p, array64_cons, array64_nil, sep_emp]; exact (by sep_perm)
      let Rcell : Mem 64 → Prop :=
        bytes probPtr pBs ⋆ array64 cfgPtr (cws.take (4 + P.p)) ⋆
          array64 (cfgPtr + BitVec.ofNat 64 (8 * (5 + P.p))) (cws.drop (5 + P.p)) ⋆
          array64 workPtr hdrCur ⋆ array64 (workPtr + 64#64) tmpP ⋆
          bytes (workPtr + 168#64) (wBs.drop 168) ⋆ R
      have hmCell : (cell64 (cfgPtr + (32#64 + pBV * 8#64)) (cws.getD (4 + P.p) 0#64) ⋆
          OpaqueFrame Rcell) m0 := by
        unfold OpaqueFrame; dsimp only [Rcell]; rw [hCfgCell] at hm0
        exact sep_cast hm0 (by sep_perm)
      clear hm0
      have hwcToNat : (cws.getD (4 + P.p) 0#64).toNat = warmCnt := by
        rw [hwcGet]; simp only [BitVec.toNat_ofNat]; omega
      have hclEq : clen = 32#64 + pBV * 8#64 + 8#64 +
          cws.getD (4 + P.p) 0#64 * pBV * 8#64 := by
        apply BitVec.eq_of_toNat_eq; unfold l0CardMaxP at hpM
        have hmul : warmCnt * P.p ≤ 1 * 16384 := Nat.mul_le_mul hwcLe1 hpM
        simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, hpBV, hwcToNat]
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
      sym =>
        fsteps_nogrp
        fstep
        ftactic =>
          clear hJ
          sym =>
            fsteps_nogrp
            tactic =>
              simp only [↓reduceIte]
              exact ⟨trivial, by omega, by rw [hwcToNat]; exact hwcLen⟩

private theorem sa_before_work_comp_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {probPtr plen cfgPtr clen workPtr wlen a104 a192 nBV pBV tol flags kBV poolMBV maxNodes :
      BitVec 64}
    {hasWarm exactCard : Bool}
    {pBs cBs wBs : List UInt8} {pws cws hdrCur tmpP : List (BitVec 64)}
    {P : UnifiedProb} {R : Mem 64 → Prop} {m1 : Mem 64}
    (hParse : Γ.Has "bwen_l0_card_parse_prob_arena" bwenL0CardParseProbArenaSpec)
    (hWork : Γ.Has "bwen_l0_card_work_bytes" bwenL0CardWorkBytesSpec)
    (hValC : Γ.Has "bwen_l0_card_validate_prob" bwenL0CardValidateProbCompSpec)
    (hPrimal : Γ.Has "bwen_l0_card_primal_upper" bwenL0CardPrimalUpperSpec)
    (hPoolIns : Γ.Has "bwen_l0_card_pool_insert" bwenL0CardPoolInsertSpec)
    (ha104 : a104 = 104#64) (ha192 : a192 = 192#64)
    (hpLen : pBs.length = plen.toNat) (hcLen : cBs.length = clen.toNat)
    (hwLen : wBs.length = wlen.toNat)
    (hp60 : pBs.length < 2 ^ 60) (hc60 : cBs.length < 2 ^ 60) (hw60 : wBs.length < 2 ^ 60)
    (hpNoWrap : probPtr.toNat + pBs.length < 2 ^ 64)
    (hcNoWrap : cfgPtr.toNat + cBs.length < 2 ^ 64)
    (hwNoWrap : workPtr.toNat + wBs.length < 2 ^ 64)
    (hwMod8 : wBs.length % 8 = 0) (hwGe168 : 168 ≤ wBs.length)
    (hPws : bytes64 pws = pBs) (hcwsB : bytes64 cws = cBs) (hdecP : decodeProbWords pws = some P)
    (hnBV : nBV.toNat = P.n) (hpBV : pBV.toNat = P.p)
    (hPoolM1 : poolMBV = 1#64)
    (hHasWarmEq : hasWarm = ((flags &&& 4#64) != 0#64))
    (hExactEq : exactCard = ((flags &&& 1#64) != 0#64))
    (hcwsGet0 : cws.getD 0 0#64 = tol) (hcwsGet2 : cws.getD 2 0#64 = flags)
    (hcwsGet3 : cws.getD 3 0#64 = kBV)
    (hmnEq : maxNodes.toNat = l0CardEffMaxNodes (cws.getD 1 0#64))
    (hPre : BwenL0CardArenaGenPre Γ pBs cBs wBs.length)
    (hhdrL : hdrCur.length = 8) (htmpL : tmpP.length = 13)
    (hm1 : (bytes probPtr pBs ⋆ bytes cfgPtr cBs ⋆
      array64 workPtr hdrCur ⋆ array64 (workPtr + 64#64) tmpP ⋆
      bytes (workPtr + 168#64) (wBs.drop 168) ⋆ R) m1)
    (hQ : ∀ (wOut : List UInt8) (m' : Mem 64),
      wOut.length = wBs.length →
      (bytes probPtr pBs ⋆ bytes cfgPtr cBs ⋆ bytes workPtr wOut ⋆ R) m' →
      BwenL0CardBytesWitness pBs cBs wOut →
      Q (1#64, ()) m') :
    wp Γ Q X (saBeforeWorkSub probPtr plen cfgPtr clen workPtr wlen a104 a192 nBV pBV tol flags
      kBV poolMBV hasWarm exactCard maxNodes) m1 := by
  rcases hPre with ⟨pws', cws2, P', lam0, hPws', hcwsB', hdecP', hL0P,
    htolF', htolNN', hFlagsPath0', hPoolM1Nat', hKLe', hPreShape, hlamVal, hwGeNeed, _, hDfsAll⟩
  have hpEq : pws = pws' := bytes64_inj (hPws.trans hPws'.symm); rcases hpEq with rfl
  have hPEq : P = P' := Option.some.inj (hdecP.symm.trans hdecP'); rcases hPEq with rfl
  have hcEq : cws = cws2 := bytes64_inj (hcwsB.trans hcwsB'.symm); rcases hcEq with rfl
  have hNeedPos : 0 < bwenL0CardWorkBytes P.n P.p 1 0 :=
    Nat.lt_of_lt_of_le (by decide) (work_bytes_ge_168 P.hn.1 P.hn.2 P.hp.1 hL0P.2.2.1)
  have hNeedLt64 : bwenL0CardWorkBytes P.n P.p 1 0 < 2 ^ 64 :=
    Nat.lt_trans (bwenL0CardWorkBytes_lt P.hn.2 hL0P.2.2.1 (by unfold l0CardMaxP; omega)) (by omega)
  have hM1N : (1#64 : BitVec 64).toNat = 1 := rfl
  have h0N : (0#64 : BitVec 64).toNat = 0 := rfl
  have hNeedToNat :
      (BitVec.ofNat 64
        (bwenL0CardWorkBytes nBV.toNat pBV.toNat poolMBV.toNat (0#64).toNat)).toNat =
      bwenL0CardWorkBytes P.n P.p 1 0 := by
    rw [hPoolM1, hnBV, hpBV, hM1N, h0N, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hNeedLt64]
  have hNeedNe0 : BitVec.ofNat 64
      (bwenL0CardWorkBytes nBV.toNat pBV.toNat poolMBV.toNat (0#64).toNat) ≠ 0#64 := fun h0 => by
    have h1 := congrArg BitVec.toNat h0; rw [hNeedToNat] at h1
    change bwenL0CardWorkBytes P.n P.p 1 0 = 0 at h1; omega
  have hNeedLeW : (BitVec.ofNat 64
      (bwenL0CardWorkBytes nBV.toNat pBV.toNat poolMBV.toNat (0#64).toNat)).toNat ≤
      wlen.toNat := by rw [hNeedToNat]; omega
  have hDfsOk : DfsCoreCallOk Γ tol maxNodes flags kBV P lam0 := by
    rw [← hcwsGet0, ← hcwsGet2, ← hcwsGet3]; exact hDfsAll maxNodes hmnEq
  have hCall := sa_after_work_comp_wp (X := X) (maxNodes := maxNodes)
    hParse hValC hPrimal hPoolIns hDfsOk ha104 ha192 hPoolM1 hpLen hcLen hp60 hc60 hw60
    hpNoWrap hcNoWrap hwNoWrap hwMod8 hwGe168 hPws hdecP hL0P hnBV hpBV
    (by rw [← hcwsGet2]; exact hFlagsPath0')
    (by rw [← hcwsGet2]; exact BitVec.eq_of_toNat_eq hPoolM1Nat')
    (by rw [← hcwsGet3]; exact hKLe')
    hHasWarmEq hExactEq hwGeNeed hcwsB hcwsGet0 hcwsGet2 hcwsGet3 hlamVal
    (by rw [← hcwsGet0]; exact htolF') (by rw [← hcwsGet0]; exact htolNN')
    (by rw [← hcwsGet2]; exact hPreShape) hhdrL htmpL hm1 hQ
  clear hNeedPos hNeedLt64 hNeedToNat hwGeNeed hDfsAll hDfsOk hPreShape hlamVal hL0P
  unfold saBeforeWorkSub
  refine head_wp_call (vs := (nBV, pBV, poolMBV, 0#64, ())) rfl
    (hWork (nBV, pBV, poolMBV, 0#64, ()) m1 _ X ?_)
  unfold bwenL0CardWorkBytesSpec; dsimp only
  generalize BitVec.ofNat 64
    (bwenL0CardWorkBytes nBV.toNat pBV.toNat poolMBV.toNat (0#64).toNat) = need
    at hNeedNe0 hNeedLeW ⊢
  sym =>
    fsteps_nogrp
    ftactic => fsplit_wp hCall

private theorem genPre_hdr_facts {Γ : Env} {pBs cBs : List UInt8} {wLen : Nat}
    (hPre : BwenL0CardArenaGenPre Γ pBs cBs wLen) :
    ∃ (pws cws : List (BitVec 64)) (P : UnifiedProb),
      bytes64 pws = pBs ∧ bytes64 cws = cBs ∧ decodeProbWords pws = some P ∧
      f64IsFinite (cws.getD 0 0#64) = true ∧ 0 ≤ f64ValRat (cws.getD 0 0#64) ∧
      (cws.getD 2 0#64 &&& 8#64) = 0#64 ∧
      ((cws.getD 2 0#64 >>> 8) &&& 255#64) = 1#64 ∧
      (cws.getD 3 0#64).toNat ≤ P.p := by
  rcases hPre with ⟨pws, cws, P, _, hPws, hcwsB, hdecP, _,
    htolF, htolNN, hFlagsPath0, hPoolM1Nat, hKLe, _, _, _, _, _⟩
  exact ⟨pws, cws, P, hPws, hcwsB, hdecP, htolF, htolNN, hFlagsPath0,
    BitVec.eq_of_toNat_eq hPoolM1Nat, hKLe⟩

set_option maxRecDepth 2000 in
private theorem sa_post_temp_parse_comp_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {probPtr plen cfgPtr clen workPtr wlen a104 a192 : BitVec 64}
    {pBs cBs wBs : List UInt8} {R : Mem 64 → Prop} {m0 : Mem 64}
    (hParse : Γ.Has "bwen_l0_card_parse_prob_arena" bwenL0CardParseProbArenaSpec)
    (hWork : Γ.Has "bwen_l0_card_work_bytes" bwenL0CardWorkBytesSpec)
    (hValC : Γ.Has "bwen_l0_card_validate_prob" bwenL0CardValidateProbCompSpec)
    (hPrimal : Γ.Has "bwen_l0_card_primal_upper" bwenL0CardPrimalUpperSpec)
    (hPoolIns : Γ.Has "bwen_l0_card_pool_insert" bwenL0CardPoolInsertSpec)
    (ha104 : a104 = 104#64) (ha192 : a192 = 192#64)
    (hpLen : pBs.length = plen.toNat) (hcLen : cBs.length = clen.toNat)
    (hwLen : wBs.length = wlen.toNat)
    (hp60 : pBs.length < 2 ^ 60) (hc60 : cBs.length < 2 ^ 60) (hw60 : wBs.length < 2 ^ 60)
    (hpNoWrap : probPtr.toNat + pBs.length < 2 ^ 64)
    (hcNoWrap : cfgPtr.toNat + cBs.length < 2 ^ 64)
    (hwNoWrap : workPtr.toNat + wBs.length < 2 ^ 64)
    (hwMod8 : wBs.length % 8 = 0) (hwGe168 : 168 ≤ wBs.length)
    (hcGe32 : 32 ≤ cBs.length) (hcMod8 : cBs.length % 8 = 0)
    (hPre : BwenL0CardArenaGenPre Γ pBs cBs wBs.length)
    (hm0 : (array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf,
        0#64, 0#64, 0#64] ⋆
      bytes probPtr pBs ⋆ bytes cfgPtr cBs ⋆ bytes (workPtr + 64#64) (wBs.drop 64) ⋆ R) m0)
    (hQ : ∀ (wOut : List UInt8) (m' : Mem 64),
      wOut.length = wBs.length →
      (bytes probPtr pBs ⋆ bytes cfgPtr cBs ⋆ bytes workPtr wOut ⋆ R) m' →
      BwenL0CardBytesWitness pBs cBs wOut →
      Q (1#64, ()) m') :
    wp Γ Q X (saPostTempParseSub probPtr plen cfgPtr clen workPtr wlen a104 a192) m0 := by
  subst ha104 ha192
  obtain ⟨pws, cws, P, hPws, hcwsB, hdecP, htolF, htolNN, hFlagsPath0, hPoolM1, hKLe⟩ :=
    genPre_hdr_facts hPre
  have hpMod8 : (plen &&& 7#64) = 0#64 := by
    have hL : pBs.length = 8 * pws.length := by rw [← hPws, bytes64_length_eq]
    exact and7_eq_zero_of_mod8 (by omega)
  have hTmpNe0 : workPtr + 64#64 ≠ 0#64 :=
    bv64_add_ne_zero_of_no_wrap (off := 64) (by decide) (by omega) hwNoWrap
  let initHdr : List (BitVec 64) :=
    [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64, 0#64, 0#64]
  obtain ⟨tmpProb0, htmpL, _, hTmpSplit⟩ := split_work_tmp_prob (workPtr := workPtr) hwGe168 hw60
  obtain ⟨cws', _, _, hcwsB', hCfgHdr⟩ := split_cfg_hdr4 (cfgPtr := cfgPtr) hcGe32 hcMod8 hc60
  have hcwsEq : cws' = cws := bytes64_inj (hcwsB'.trans hcwsB.symm)
  rw [hcwsEq] at hCfgHdr
  have hmParse1 :
      (bytes probPtr pBs ⋆ array64 (workPtr + 64#64) tmpProb0 ⋆
        (array64 workPtr initHdr ⋆ bytes cfgPtr cBs ⋆
          bytes (workPtr + 168#64) (wBs.drop 168) ⋆ R)) m0 := by
    rw [hTmpSplit] at hm0; dsimp only [initHdr]; exact sep_cast hm0 (by sep_perm)
  clear hm0; unfold saPostTempParseSub
  sym =>
    fsteps_nogrp
    ftactic =>
      refine head_wp_call (vs := (probPtr, plen, workPtr + 64#64, ())) rfl
        (hParse (probPtr, plen, workPtr + 64#64, ()) m0 _ X
          ⟨pBs, bwenProbStruct_ofWords tmpProb0, _,
            by unfold BwenProbMem; rw [bwenProbStruct_ofWords_toWords tmpProb0 htmpL]
               exact hmParse1,
            hpLen.symm, hp60, fun okP1 ps1 m1 hm1 hokP1Comp hokP1 => ?_⟩)
      have hokP1T : okP1 = true := hokP1Comp hTmpNe0 hpMod8 ⟨pws, P, hPws, hdecP⟩
      subst hokP1T
      unfold BwenProbMem at hm1
      obtain ⟨_, pws1, pb1, _, hPws1, hLay1, _, _⟩ := hokP1 rfl
      have hpws1Eq : pws1 = pws := bytes64_inj (hPws1.trans hPws.symm)
      subst hpws1Eq
      have hVal1 : ValidatedProb ps1 pb1 P :=
        Solver.SolveEntry.validatedProb_of_parsed_decode hLay1 hdecP (by rwa [hPws1])
      have hn1Eq : ps1.n.toNat = P.n := hVal1.1
      have hp1Eq : ps1.p.toNat = P.p := hVal1.2.1
      let Rcf : Mem 64 → Prop :=
        bytes probPtr pBs ⋆ array64 (cfgPtr + 32#64) (cws.drop 4) ⋆
          array64 workPtr initHdr ⋆ bytes (workPtr + 168#64) (wBs.drop 168) ⋆ R
      have hm1Read :
          (array64 (workPtr + 64#64) ps1.toWords ⋆
            array64 cfgPtr [cws.getD 0 0#64, cws.getD 1 0#64, cws.getD 2 0#64, cws.getD 3 0#64] ⋆
            OpaqueFrame Rcf) m1 := by
        unfold OpaqueFrame; dsimp only [Rcf]; rw [hCfgHdr] at hm1
        exact sep_cast hm1 (by sep_perm)
      unfold BwenProbStruct.toWords at hm1Read
      clear hm1
      have hTolNotBad := (f64IsFinite_iff_expMask _).mp htolF
      have hTolGe0 := (fcmpLeaf_ge_zero_iff htolF).mpr htolNN
      have hMLe64 : (cws.getD 2 0#64).toNat / 256 % 256 ≤ 64 := by
        have h1 := congrArg BitVec.toNat hPoolM1
        rw [BitVec.toNat_and, BitVec.toNat_ushiftRight] at h1
        have h255 : (255#64 : BitVec 64).toNat = 2 ^ 8 - 1 := rfl
        rw [h255, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow] at h1
        change _ = 1 at h1; omega
      have hNotGtK : ¬(ps1.p.toNat < (cws.getD 3 0#64).toNat) := by omega
      sym =>
        fsteps_nogrp
        fstep
        ftactic =>
          clear hJ
          sym =>
            fsteps_nogrp
            fstep
            ftactic =>
                have hmAfter : (bytes probPtr pBs ⋆ bytes cfgPtr cBs ⋆
                    array64 workPtr initHdr ⋆ array64 (workPtr + 64#64) ps1.toWords ⋆
                    bytes (workPtr + 168#64) (wBs.drop 168) ⋆ R) m1 := by
                  unfold OpaqueFrame at hm1Read; dsimp only [Rcf] at hm1Read
                  unfold BwenProbStruct.toWords; rw [hCfgHdr]; exact sep_cast hm1Read (by sep_perm)
                have hJmax : ∀ maxNodes : BitVec 64,
                    maxNodes.toNat = l0CardEffMaxNodes (cws.getD 1 0#64) →
                    True ∧ J (maxNodes, ()) m1 := fun maxNodes hmnEq => by
                  refine ⟨trivial, hJ (maxNodes, ()) m1 ?_⟩; clear hJ
                  have hCallBW := sa_before_work_comp_wp (X := X) (maxNodes := maxNodes)
                    (hasWarm := decide ((cws.getD 2 0#64 &&& 4#64) ≠ 0#64))
                    (exactCard := decide ((cws.getD 2 0#64 &&& 1#64) ≠ 0#64))
                    hParse hWork hValC hPrimal hPoolIns rfl rfl hpLen hcLen hwLen hp60 hc60
                    hw60 hpNoWrap hcNoWrap hwNoWrap hwMod8 hwGe168 hPws hcwsB hdecP hn1Eq hp1Eq
                    hPoolM1
                    (by generalize cws.getD 2 0#64 &&& 4#64 = x; by_cases h : x = 0#64 <;> simp [h])
                    (by generalize cws.getD 2 0#64 &&& 1#64 = x; by_cases h : x = 0#64 <;> simp [h])
                    rfl rfl rfl hmnEq hPre rfl rfl hmAfter hQ
                  fsplit_wp hCallBW
                clear hJ hm1Read hmAfter
                sym =>
                  fsteps_nogrp
                  · tactic =>
                      have h0 : cws.getD 1 0#64 = 0#64 := by assumption
                      exact (hJmax 65536#64
                        (by simp only [l0CardEffMaxNodes, l0CardDefNodes, h0, ↓reduceIte]; rfl)).2
                  · tactic =>
                      have hne : cws.getD 1 0#64 ≠ 0#64 := by assumption
                      exact (hJmax (cws.getD 1 0#64)
                        (by simp only [l0CardEffMaxNodes, hne, ↓reduceIte])).2

/-! ## 4. Generic Arena Completeness WP (`bwen_l0_card_solve_arena_gen_wp`) & S3-B Wrapper -/

private theorem genPre_buf_bounds {Γ : Env} {pBs cBs : List UInt8} {wLen : Nat}
    (hPre : BwenL0CardArenaGenPre Γ pBs cBs wLen) :
    168 ≤ wLen ∧ wLen % 8 = 0 ∧ 32 ≤ cBs.length ∧ cBs.length % 8 = 0 := by
  rcases hPre with ⟨pws, cws, P, lam0, hPws, hcwsB, hdecP, hL0P,
    _, _, _, _, _, hPreShape, _, hwGeNeed, hwMod8, _⟩
  have hw168 : 168 ≤ wLen :=
    Nat.le_trans (work_bytes_ge_168 P.hn.1 P.hn.2 P.hp.1 hL0P.2.2.1) hwGeNeed
  have hc4 : 4 ≤ cws.length := by
    cases h : ((cws.getD 2 0#64 &&& 4#64) == 0#64)
    · simp only [h, Bool.false_eq_true, ↓reduceIte] at hPreShape
      obtain ⟨_, _, _, hl⟩ := hPreShape; omega
    · simp only [h, ↓reduceIte] at hPreShape; omega
  have hc8 : cBs.length = 8 * cws.length := by rw [← hcwsB, bytes64_length_eq]
  exact ⟨hw168, hwMod8, by omega, by omega⟩

set_option maxRecDepth 2000 in
private theorem sa_after_init_hdr_comp_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {probPtr plen cfgPtr clen workPtr wlen : BitVec 64}
    {pBs cBs wBs : List UInt8} {R : Mem 64 → Prop} {mNext : Mem 64}
    (hParse : Γ.Has "bwen_l0_card_parse_prob_arena" bwenL0CardParseProbArenaSpec)
    (hWork : Γ.Has "bwen_l0_card_work_bytes" bwenL0CardWorkBytesSpec)
    (hValC : Γ.Has "bwen_l0_card_validate_prob" bwenL0CardValidateProbCompSpec)
    (hPrimal : Γ.Has "bwen_l0_card_primal_upper" bwenL0CardPrimalUpperSpec)
    (hPoolIns : Γ.Has "bwen_l0_card_pool_insert" bwenL0CardPoolInsertSpec)
    (hpLen : plen.toNat = pBs.length) (hcLen : clen.toNat = cBs.length)
    (hwLen : wlen.toNat = wBs.length)
    (hp60 : pBs.length < 2 ^ 60) (hc60 : cBs.length < 2 ^ 60) (hw60 : wBs.length < 2 ^ 60)
    (hpNoWrap : probPtr.toNat + pBs.length < 2 ^ 64)
    (hcNoWrap : cfgPtr.toNat + cBs.length < 2 ^ 64)
    (hwNoWrap : workPtr.toNat + wBs.length < 2 ^ 64)
    (hwMod8 : wBs.length % 8 = 0) (hwGe168 : 168 ≤ wBs.length)
    (hcGe32 : 32 ≤ cBs.length) (hcMod8 : cBs.length % 8 = 0)
    (hcAnd7 : (clen &&& 7#64) = 0#64)
    (hPre : BwenL0CardArenaGenPre Γ pBs cBs wBs.length)
    (hmNext : (array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf,
        0#64, 0#64, 0#64] ⋆
      bytes probPtr pBs ⋆ bytes cfgPtr cBs ⋆ bytes (workPtr + 64#64) (wBs.drop 64) ⋆ R) mNext)
    (hQ : ∀ (wOut : List UInt8) (m' : Mem 64),
      wOut.length = wBs.length →
      (bytes probPtr pBs ⋆ bytes cfgPtr cBs ⋆ bytes workPtr wOut ⋆ R) m' →
      BwenL0CardBytesWitness pBs cBs wOut →
      Q (1#64, ()) m') :
    wp Γ Q X (saAfterInitHdrSub probPtr plen cfgPtr clen workPtr wlen) mNext := by
  have hCall := sa_post_temp_parse_comp_wp (X := X)
    (a104 := (104#64 + 7#64) &&& ~~~7#64) (a192 := (192#64 + 7#64) &&& ~~~7#64)
    hParse hWork hValC hPrimal hPoolIns (by decide) (by decide)
    hpLen.symm hcLen.symm hwLen.symm hp60 hc60 hw60 hpNoWrap hcNoWrap hwNoWrap
    hwMod8 hwGe168 hcGe32 hcMod8 hPre hmNext hQ
  have hwGe : 168 ≤ wlen.toNat := by omega
  have hcGe : 32 ≤ clen.toNat := by omega
  clear hParse hWork hValC hPrimal hPoolIns hpLen hcLen hwLen hp60 hc60 hw60
    hpNoWrap hcNoWrap hwNoWrap hwMod8 hwGe168 hcGe32 hcMod8 hPre hmNext hQ
  unfold saAfterInitHdrSub
  sym =>
    fstep; fstep; fstep; fstep; fstep; fstep; fstep; fstep; fstep; fstep
    fstep; fstep; fstep
    ftactic =>
      have hUltF : wlen.ult (64#64 + ((104#64 + 7#64) &&& ~~~7#64)) = false := by
        have h168 : (64#64 + ((104#64 + 7#64) &&& ~~~7#64)) = 168#64 := by decide
        rw [h168, BitVec.ult]; exact decide_eq_false (by change ¬(wlen.toNat < 168); omega)
      exact head_wp_jnz (vc := false) hUltF (fun h => by cases h) (fun _ => hCall)

set_option maxRecDepth 2000 in
private theorem sa_mid_init_hdr_comp_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {probPtr plen cfgPtr clen workPtr wlen h4 h5 h6 h7 : BitVec 64}
    {pBs cBs wBs : List UInt8} {R : Mem 64 → Prop} {mMid : Mem 64}
    (hParse : Γ.Has "bwen_l0_card_parse_prob_arena" bwenL0CardParseProbArenaSpec)
    (hWork : Γ.Has "bwen_l0_card_work_bytes" bwenL0CardWorkBytesSpec)
    (hValC : Γ.Has "bwen_l0_card_validate_prob" bwenL0CardValidateProbCompSpec)
    (hPrimal : Γ.Has "bwen_l0_card_primal_upper" bwenL0CardPrimalUpperSpec)
    (hPoolIns : Γ.Has "bwen_l0_card_pool_insert" bwenL0CardPoolInsertSpec)
    (hpLen : plen.toNat = pBs.length) (hcLen : clen.toNat = cBs.length)
    (hwLen : wlen.toNat = wBs.length)
    (hp60 : pBs.length < 2 ^ 60) (hc60 : cBs.length < 2 ^ 60) (hw60 : wBs.length < 2 ^ 60)
    (hpNoWrap : probPtr.toNat + pBs.length < 2 ^ 64)
    (hcNoWrap : cfgPtr.toNat + cBs.length < 2 ^ 64)
    (hwNoWrap : workPtr.toNat + wBs.length < 2 ^ 64)
    (hwMod8 : wBs.length % 8 = 0) (hwGe168 : 168 ≤ wBs.length)
    (hcGe32 : 32 ≤ cBs.length) (hcMod8 : cBs.length % 8 = 0)
    (hcAnd7 : (clen &&& 7#64) = 0#64)
    (hPre : BwenL0CardArenaGenPre Γ pBs cBs wBs.length)
    (hmMid : (array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits, h4, h5, h6, h7] ⋆
      OpaqueFrame (bytes probPtr pBs ⋆ bytes cfgPtr cBs ⋆
        bytes (workPtr + 64#64) (wBs.drop 64) ⋆ R)) mMid)
    (hQ : ∀ (wOut : List UInt8) (m' : Mem 64),
      wOut.length = wBs.length →
      (bytes probPtr pBs ⋆ bytes cfgPtr cBs ⋆ bytes workPtr wOut ⋆ R) m' →
      BwenL0CardBytesWitness pBs cBs wOut →
      Q (1#64, ()) m') :
    wp Γ Q X (saMidInitHdrSub probPtr plen cfgPtr clen workPtr wlen) mMid := by
  let Rh0 : Mem 64 → Prop :=
    bytes probPtr pBs ⋆ bytes cfgPtr cBs ⋆ bytes (workPtr + 64#64) (wBs.drop 64) ⋆ R
  let initHdr : List (BitVec 64) :=
    [0#64, ivNInfBits, ivPInfBits, ivPInfBits, bwenErrBadBuf, 0#64, 0#64, 0#64]
  unfold saMidInitHdrSub
  sym =>
    fstep; fsteps_nogrp
    fstep; fsteps_nogrp
    fstep; fsteps_nogrp
    ftactic =>
      refine wp_join0 (fun mNext => (array64 workPtr initHdr ⋆ OpaqueFrame Rh0) mNext)
        (fun _ mNext hmNext => ?_) (fun J hJ => by
          sym =>
            fsteps_nogrp
            tactic => dsimp only [initHdr, ivNInfBits, ivPInfBits, bwenErrBadBuf]; assumption)
      have hmNext' : (array64 workPtr [0#64, ivNInfBits, ivPInfBits, ivPInfBits,
          bwenErrBadBuf, 0#64, 0#64, 0#64] ⋆ bytes probPtr pBs ⋆ bytes cfgPtr cBs ⋆
          bytes (workPtr + 64#64) (wBs.drop 64) ⋆ R) mNext := by
        unfold OpaqueFrame at hmNext; dsimp only [Rh0, initHdr] at hmNext
        exact sep_cast hmNext (by sep_perm)
      have hCall := sa_after_init_hdr_comp_wp (X := X) hParse hWork hValC hPrimal hPoolIns
        hpLen hcLen hwLen hp60 hc60 hw60 hpNoWrap hcNoWrap hwNoWrap hwMod8 hwGe168 hcGe32 hcMod8
        hcAnd7 hPre hmNext' hQ
      fsplit_wp hCall

set_option maxRecDepth 2000 in
/-- **Generic Arena Completeness WP (`bwen_l0_card_solve_arena_gen_wp`, `<= std3`):**
Proves BOTH soundness (`rc = 1#64 → BwenL0CardBytesWitness`) AND guaranteed completeness
(`BwenL0CardArenaGenPre Γ pBs cBs wBs.length → rc = 1#64`), shared verbatim by S3-B & CR-3! -/
public theorem bwen_l0_card_solve_arena_gen_wp (Γ : Env)
    (hParse : Γ.Has "bwen_l0_card_parse_prob_arena" bwenL0CardParseProbArenaSpec)
    (hWork : Γ.Has "bwen_l0_card_work_bytes" bwenL0CardWorkBytesSpec)
    (hVal : Γ.Has "bwen_l0_card_validate_prob" bwenL0CardValidateProbSpec)
    (hValC : Γ.Has "bwen_l0_card_validate_prob" bwenL0CardValidateProbCompSpec)
    (hPrimal : Γ.Has "bwen_l0_card_primal_upper" bwenL0CardPrimalUpperSpec)
    (hPoolIns : Γ.Has "bwen_l0_card_pool_insert" bwenL0CardPoolInsertSpec)
    (hDfs : Γ.Has "bwen_l0_card_dfs_core" bwenL0CardDfsCoreSpec)
    {probPtr plen cfgPtr clen workPtr wlen : BitVec 64}
    {pBs cBs wBs : List UInt8} {R : Mem 64 → Prop} {mem : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hm : (bytes probPtr pBs ⋆ bytes cfgPtr cBs ⋆ bytes workPtr wBs ⋆ R) mem)
    (hpLen : plen.toNat = pBs.length) (hcLen : clen.toNat = cBs.length)
    (hwLen : wlen.toNat = wBs.length)
    (hp60 : pBs.length < 2 ^ 60) (hc60 : cBs.length < 2 ^ 60) (hw60 : wBs.length < 2 ^ 60)
    (hpNoWrap : probPtr.toNat + pBs.length < 2 ^ 64)
    (hcNoWrap : cfgPtr.toNat + cBs.length < 2 ^ 64)
    (hwNoWrap : workPtr.toNat + wBs.length < 2 ^ 64)
    (hQ : ∀ (rc : BitVec 64) (wBs' : List UInt8) (m' : Mem 64),
      wBs'.length = wBs.length → (rc = 0#64 ∨ rc = 1#64) →
      (bytes probPtr pBs ⋆ bytes cfgPtr cBs ⋆ bytes workPtr wBs' ⋆ R) m' →
      (rc = 1#64 → BwenL0CardBytesWitness pBs cBs wBs') →
      (BwenL0CardArenaGenPre Γ pBs cBs wBs.length → rc = 1#64) →
      Q (rc, ()) m') :
    Func.wp Γ bwen_l0_card_solve_arena_body (probPtr, plen, cfgPtr, clen, workPtr, wlen, ())
      mem Q X := by
  by_cases hPre : BwenL0CardArenaGenPre Γ pBs cBs wBs.length
  · obtain ⟨hwGe168, hwMod8, hcGe32, hcMod8⟩ := genPre_buf_bounds hPre
    have hwGe64 : 64 ≤ wBs.length := by omega
    have hwAnd7 : (wlen &&& 7#64) = 0#64 := and7_eq_zero_of_mod8 (by omega)
    have hcAnd7 : (clen &&& 7#64) = 0#64 := and7_eq_zero_of_mod8 (by omega)
    unfold Func.wp bwen_l0_card_solve_arena_body
    sym =>
      fsteps_nogrp
      ftactic =>
          obtain ⟨hdr0, hhdr0L, _, hHdrSplit⟩ := split_work_hdr64 (workPtr := workPtr) hwGe64 hw60
          rcases hdr0 with _ | ⟨h0, _ | ⟨h1, _ | ⟨h2, _ | ⟨h3, _ | ⟨h4, _ | ⟨h5, _ | ⟨h6,
            _ | ⟨h7, _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> simp at hhdr0L
          let Rh0 : Mem 64 → Prop :=
            bytes probPtr pBs ⋆ bytes cfgPtr cBs ⋆ bytes (workPtr + 64#64) (wBs.drop 64) ⋆ R
          have hmH0 : (array64 workPtr [h0, h1, h2, h3, h4, h5, h6, h7] ⋆
              OpaqueFrame Rh0) mem := by
            unfold OpaqueFrame; dsimp only [Rh0]; rw [hHdrSplit] at hm
            exact sep_cast hm (by sep_perm)
          clear hm hHdrSplit
          sym =>
            fstep; fsteps_nogrp
            fstep; fsteps_nogrp
            fstep; fsteps_nogrp
            fstep; fsteps_nogrp
            fstep; fsteps_nogrp
            ftactic =>
              refine wp_join0 (fun mMid => (array64 workPtr [0#64, ivNInfBits, ivPInfBits,
                  ivPInfBits, h4, h5, h6, h7] ⋆ OpaqueFrame Rh0) mMid)
                (fun _ mMid hmMid => ?_) (fun J hJ => by
                  sym =>
                    fsteps_nogrp; fstep; fsteps_nogrp
                    tactic => dsimp only [ivNInfBits, ivPInfBits]; assumption)
              have hCall := sa_mid_init_hdr_comp_wp (X := X) hParse hWork hValC hPrimal hPoolIns
                hpLen hcLen hwLen hp60 hc60 hw60 hpNoWrap hcNoWrap hwNoWrap hwMod8 hwGe168
                hcGe32 hcMod8 hcAnd7 hPre hmMid
                (fun wOut m' hL' hm' hWit =>
                  hQ 1#64 wOut m' hL' (Or.inr rfl) hm' (fun _ => hWit) (fun _ => rfl))
              fsplit_wp hCall
  · exact bwen_l0_card_solve_arena_wp Γ hParse hWork hVal hPrimal hPoolIns hDfs
      (probPtr, plen, cfgPtr, clen, workPtr, wlen, ()) mem Q X
      ⟨pBs, cBs, wBs, R, hm, hpLen, hcLen, hwLen, hp60, hc60, hw60,
        fun rc wBs' m' hL h01 hm' hWit => hQ rc wBs' m' hL h01 hm' hWit (fun h => absurd h hPre)⟩

/-- **Master Arena Completeness WP (`bwen_l0_card_solve_arena_comp_wp`, `<= std3`):**
Proves BOTH soundness (`rc = 1#64 → BwenL0CardBytesWitness`) AND guaranteed completeness
(`BwenL0CardCompletePre pBs cBs wBs.length → rc = 1#64`) for `bwen_l0_card_solve_arena`! -/
public theorem bwen_l0_card_solve_arena_comp_wp (Γ : Env)
    (hParse : Γ.Has "bwen_l0_card_parse_prob_arena" bwenL0CardParseProbArenaSpec)
    (hWork : Γ.Has "bwen_l0_card_work_bytes" bwenL0CardWorkBytesSpec)
    (hVal : Γ.Has "bwen_l0_card_validate_prob" bwenL0CardValidateProbSpec)
    (hValC : Γ.Has "bwen_l0_card_validate_prob" bwenL0CardValidateProbCompSpec)
    (hPrimal : Γ.Has "bwen_l0_card_primal_upper" bwenL0CardPrimalUpperSpec)
    (hPoolIns : Γ.Has "bwen_l0_card_pool_insert" bwenL0CardPoolInsertSpec)
    (hDfs : Γ.Has "bwen_l0_card_dfs_core" bwenL0CardDfsCoreSpec)
    (hDfsC : Γ.Has "bwen_l0_card_dfs_core" bwenL0CardDfsCoreCompSpec) :
    ∀ xs m Q X, bwenL0CardSolveArenaCompSpec xs m Q X →
      Func.wp Γ bwen_l0_card_solve_arena_body xs m Q X := by
  rintro ⟨probPtr, plen, cfgPtr, clen, workPtr, wlen, ⟨⟩⟩ mem Q X
    ⟨pBs, cBs, wBs, R, hm, hpLen, hcLen, hwLen, hp60, hc60, hw60,
      hpNoWrap, hcNoWrap, hwNoWrap, hQ⟩
  refine bwen_l0_card_solve_arena_gen_wp Γ hParse hWork hVal hValC hPrimal hPoolIns hDfs
    hm hpLen hcLen hwLen hp60 hc60 hw60 hpNoWrap hcNoWrap hwNoWrap
    fun rc wBs' m' hL h01 hm' hWit hGen =>
      hQ rc wBs' m' hL h01 hm' hWit fun hComp => hGen ?_
  rcases hComp with ⟨pws, cws, P, lam0, loVal, hiVal, hlo, hhi, hcurv, Rg, M_lam0, β_feas,
    hPws, hcwsB, hdecP, hL0P, hReg, htolF, htolNN, hFlagsPath0, hPoolM1Nat, hKLe,
    hPreShape, hlamVal, hwGeNeed, hwMod8, hTreeBd, hFloor, hEffIt, hFeasBox, hFeasCard⟩
  exact ⟨pws, cws, P, lam0, hPws, hcwsB, hdecP, hL0P, htolF, htolNN, hFlagsPath0, hPoolM1Nat,
    hKLe, hPreShape, hlamVal, hwGeNeed, hwMod8, fun maxNodes hmnEq =>
      fun probPtrW lam0Ptr stPtr ps2 pb2 lam0Ws st0 sb0 R' m0 Q' X' hm0 hValP hL0P' hStM hStK
          hKLe' hPlenLe hWf0 hlam0L hlamVal' htolF' htolNN' hFin0 hValid0 hPost =>
        hDfsC (probPtrW, lam0Ptr, stPtr, cws.getD 0 0#64, maxNodes, cws.getD 2 0#64, ()) m0 Q' X'
          ⟨ps2, pb2, P, lam0, loVal, hiVal, hlo, hhi, hcurv, Rg, M_lam0, β_feas,
            lam0Ws, st0, sb0, R', hm0, hValP, hL0P', hReg, hStM, hKLe', hPlenLe, hWf0,
            hlam0L, hlamVal', htolF', htolNN', hFin0, hValid0,
            by rw [hStK, hmnEq]; exact hTreeBd, hFloor, hEffIt, hFeasBox,
            by rw [hStK]; exact hFeasCard, hPost⟩⟩

#assert_std3 bwen_l0_card_solve_arena_gen_wp
#assert_std3 bwen_l0_card_solve_arena_comp_wp

end LeanQbe.T.Examples.NumOpt.Proofs.L0Card.SolveArenaComp
