/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh1Bio.DriverFinalize

/-!
# O(1) Symbolic Instruction Step Counts (`P256.Ecdh1Bio.StepCounts`)

Proves the exact concrete instruction counts `ecdhFullPcs.length` and `ecdhClkEndIdx`
symbolically via compositional per-subroutine length lemmas without ever unfolding the
~3.37M-step `ecdhFullPcs` trace.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh1Bio

open Kraken.RISCV
open Kraken.RISCV.CT
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Subr

@[expose] public section

private theorem fp_app (a b : LeakTrace 32) :
    (fetchPcsOfLeak (a ++ b)).length = (fetchPcsOfLeak a).length + (fetchPcsOfLeak b).length := by
  rw [fetchPcsOfLeak_append, List.length_append]

private theorem fp_alu (b : BitVec 32) (o : Nat) (ops : List (Nat × Operation)) :
    (fetchPcsOfLeak (aluBlockLeak b o ops)).length = ops.length := by
  induction ops generalizing o with
  | nil => rfl
  | cons _ rest ih => simp only [aluBlockLeak, fetchPcsOfLeak, List.length_cons, ih]

private theorem app_len_eq {α : Type} {xs ys : List α} {m n : Nat}
    (hx : xs.length = m) (hy : ys.length = n) : (xs ++ ys).length = m + n := by
  rw [List.length_append, hx, hy]

private theorem lazyFoldAdd_len (b o r : BitVec 32) :
    (fetchPcsOfLeak (lazyFoldAddLeak b o r)).length = 27 := by
  simp [lazyFoldAddLeak, fetchPcsOfLeak]

private theorem lazyFoldSub_len (b o r : BitVec 32) :
    (fetchPcsOfLeak (lazyFoldSubLeak b o r)).length = 27 := by
  simp [lazyFoldSubLeak, fetchPcsOfLeak]

private theorem feFreezeBody_len (b x : BitVec 32) :
    (fetchPcsOfLeak (feFreezeBodyLeak b x)).length = 25 := by
  simp [feFreezeBodyLeak, fetchPcsOfLeak]

private theorem lazyAddSubLimb_len (b x y : BitVec 32) (o l : Nat) :
    (fetchPcsOfLeak (lazyAddSubLimbLeak b x y o l)).length = 7 := by
  simp [lazyAddSubLimbLeak, fetchPcsOfLeak]

private theorem feAddBody_len (b x y : BitVec 32) :
    (fetchPcsOfLeak (feAddBodyLeak b x y)).length = 58 := by
  simp [feAddBodyLeak, lazyAddSubLimb_len, fp_app, fetchPcsOfLeak]

private theorem feSubBody_len (b x y : BitVec 32) :
    (fetchPcsOfLeak (feSubBodyLeak b x y)).length = 57 := by
  simp [feSubBodyLeak, lazyAddSubLimb_len, fp_app, fetchPcsOfLeak]

private theorem copyW_len (b s d : BitVec 32) (n : Nat) :
    (fetchPcsOfLeak (copyWLoopLeak b s d n)).length = 6 * n := by
  induction n generalizing s d with
  | zero => rfl
  | succ k ih =>
    simp only [copyWLoopLeak, fp_app, fetchPcsOfLeak, List.length_cons, List.length_nil, ih]
    omega

private theorem zeroW_len (b d : BitVec 32) (n : Nat) :
    (fetchPcsOfLeak (zeroWLoopLeak b d n)).length = 4 * n := by
  induction n generalizing d with
  | zero => rfl
  | succ k ih =>
    simp only [zeroWLoopLeak, fp_app, fetchPcsOfLeak, List.length_cons, List.length_nil, ih]
    omega

private theorem cmovW_len (b d s : BitVec 32) (n : Nat) :
    (fetchPcsOfLeak (cmovWLoopLeak b d s n)).length = 10 * n := by
  induction n generalizing d s with
  | zero => rfl
  | succ k ih =>
    simp only [cmovWLoopLeak, fp_app, fetchPcsOfLeak, List.length_cons, List.length_nil, ih]
    omega

private theorem isZeroOr_len (p : BitVec 32) (n : Nat) :
    (fetchPcsOfLeak (isZeroOrLoopLeak p n)).length = 5 * n := by
  induction n generalizing p with
  | zero => rfl
  | succ k ih =>
    simp only [isZeroOrLoopLeak, fp_app, fetchPcsOfLeak, List.length_cons, List.length_nil, ih]
    omega

private theorem zero8_len (d r : BitVec 32) : (fetchPcsOfLeak (zero8Leak d r)).length = 35 := by
  simp [zero8Leak, zeroW_len, fp_app, fetchPcsOfLeak]

private theorem copy8_len (s d r : BitVec 32) : (fetchPcsOfLeak (copy8Leak s d r)).length = 51 := by
  simp [copy8Leak, copyW_len, fp_app, fetchPcsOfLeak]

private theorem copy16_len (s d r : BitVec 32) :
    (fetchPcsOfLeak (copy16Leak s d r)).length = 99 := by
  simp [copy16Leak, copyW_len, fp_app, fetchPcsOfLeak]

private theorem copy8R_len (d r : BitVec 32) : (fetchPcsOfLeak (copy8RLeak d r)).length = 55 := by
  simp [copy8RLeak, copy8_len, fetchPcsOfLeak]

private theorem cmov8_len (d s r : BitVec 32) : (fetchPcsOfLeak (cmov8Leak d s r)).length = 83 := by
  simp [cmov8Leak, cmovW_len, fp_app, fetchPcsOfLeak]

private theorem cmov8R_len (d r : BitVec 32) : (fetchPcsOfLeak (cmov8RLeak d r)).length = 85 := by
  simp [cmov8RLeak, cmov8_len, fetchPcsOfLeak]

private theorem cmov16_len (d s r : BitVec 32) :
    (fetchPcsOfLeak (cmov16Leak d s r)).length = 163 := by
  simp [cmov16Leak, cmovW_len, fp_app, fetchPcsOfLeak]

private theorem isZeroFrozen_len (sp p r : BitVec 32) :
    (fetchPcsOfLeak (isZeroFrozenLeak sp p r)).length = 102 := by
  simp [isZeroFrozenLeak, feFreezeBody_len, lazyFoldAdd_len, isZeroOr_len, fp_app, fetchPcsOfLeak]

private theorem cnegLazy_len (sp p r : BitVec 32) :
    (fetchPcsOfLeak (cnegLazyLeak sp p r)).length = 219 := by
  simp [cnegLazyLeak, zero8_len, feSubBody_len, lazyFoldSub_len, cmov8_len, fp_app, fetchPcsOfLeak]

private theorem ctScanIter_len (sp : BitVec 32) (i : Nat) :
    (fetchPcsOfLeak (ctScanIterLeak sp i)).length = 173 := by
  simp [ctScanIterLeak, cmov16_len, fp_app, fp_alu, fetchPcsOfLeak]

private theorem ctScanTbl_len (sp r : BitVec 32) :
    (fetchPcsOfLeak (ctScanTblLeak sp r)).length = 766 := by
  simp [ctScanTblLeak, zeroW_len, ctScanIter_len, fp_app, fp_alu, fetchPcsOfLeak]

private theorem fstep_len (base b : BitVec 32) (p2 pf : Bool) :
    (fstepPcsObs base b p2 pf).1.length = 34 + (if p2 then 4 else 0) + (if pf then 1 else 0) := by
  cases p2 <;> cases pf <;> simp [fstepPcsObs, fstepMacOps, fp_alu, fetchPcsOfLeak]

private theorem feMulIter_len (b : BitVec 32) (p2 pf cont : Bool) :
    (feMulIterPcsObs b p2 pf cont).1.length =
      (34 + (if p2 then 4 else 0) + (if pf then 1 else 0)) * 2 + 10 := by
  cases p2 <;> cases pf <;> cases cont <;>
    simp [feMulIterPcsObs, fstep_len, feMulTailOps, fp_app, fp_alu, fetchPcsOfLeak]

private theorem feMulPass_len (a b : BitVec 32) (p2 : Bool) :
    (feMulPassPcsObs a b p2).1.length = if p2 then 361 else 329 := by
  cases p2 <;> simp [feMulPassPcsObs, feMulIter_len, fp_alu, fetchPcsOfLeak]

private theorem feMul_len (sp o a b r : BitVec 32) :
    (feMulPcsObs sp o a b r).1.length = 869 := by
  simp [feMulPcsObs, feMulProdPcsObs, feMulPass_len, montRedFifoPcsObs, montRedLoPcsObs,
    montRedHiPcsObs, montHi4PcsObs, montHi3PcsObs, montTailLeak, lazyFoldAdd_len, fp_app, fp_alu,
    fetchPcsOfLeak]

private theorem toMont_len (sp p r : BitVec 32) : (toMontPcsObs sp p r).1.length = 872 := by
  simp [toMontPcsObs, feMul_len]

private def bcOpSteps : Bc9Op → Nat
  | .mul _ _ _ => 903
  | .sqr _ _ => 906
  | .add _ _ _ => 124
  | .sub _ _ _ => 123

private theorem bcOp_len (sp p : BitVec 32) (op : Bc9Op) :
    (bcOpPcsObs sp p op).1.length = bcOpSteps op := by
  have hhd : (fetchPcsOfLeak (bcOpHeadLeak sp p)).length = 31 := by
    simp [bcOpHeadLeak, bcDecLeak, bcDecOps, fp_app, fp_alu, fetchPcsOfLeak]
  cases op <;> simp [bcOpPcsObs, bcOpSteps, hhd, feMul_len, feAddBody_len, feSubBody_len,
    lazyFoldAdd_len, lazyFoldSub_len, fp_app, fetchPcsOfLeak]

private theorem runBc_len (sp p ra : BitVec 32) (ops : List Bc9Op) :
    (runBcPcsObs sp p ra ops).1.length = (ops.map bcOpSteps).sum + 11 := by
  have hlp : ∀ p, (bcLoopPcsObs sp ra p ops).1.length = (ops.map bcOpSteps).sum + 9 := by
    induction ops with
    | nil => intro _; simp [bcLoopPcsObs, fetchPcsOfLeak]
    | cons op rest ih =>
      intro p
      simp only [bcLoopPcsObs, bcOp_len, List.length_append, ih, List.map_cons, List.sum_cons]
      omega
  simp [runBcPcsObs, hlp, fetchPcsOfLeak]

private theorem dsN_len (sp r : BitVec 32) :
    (fetchPcsOfLeak (ecdhDivstepsNLeak sp r)).length = 785 := by
  have hlp : ∀ n, (fetchPcsOfLeak (ecdhDsLoopLeak n)).length = 24 * n := by
    intro n
    induction n with
    | zero => rfl
    | succ k ih =>
      have hst : ecdhDsStepOps.length = 23 := rfl
      simp only [ecdhDsLoopLeak, fp_app, fp_alu, hst, fetchPcsOfLeak, List.length_cons,
        List.length_nil, ih]
      omega
  have h1 : ecdhDsProOps.length = 4 := rfl
  have h2 : ecdhDsUnpackOps.length = 15 := rfl
  have h3 : ecdhDsMidOps.length = 4 := rfl
  have h4 : dsMul2x2Ops.length = 14 := rfl
  simp only [ecdhDivstepsNLeak, ecdhDsSwar15Leak, fp_app, fp_alu, hlp, h1, h2, h3, h4,
    fetchPcsOfLeak, List.length_cons, List.length_nil]

private theorem sgUpdateFg_len (d f g r : BitVec 32) :
    (fetchPcsOfLeak (sgUpdateFgLeak d f g r)).length = 236 := by
  have hit : ∀ d f g b,
      (fetchPcsOfLeak (sgFgIterLeak d f g b)).length = if b then 28 else 27 := fun d f g b => by
    cases b <;> simp [sgFgIterLeak, sgFgLastMulOps, sgFgMidMulOps, sgFgJoinOps, sgFgPostOps,
      fp_app, fp_alu, fetchPcsOfLeak]
  have hlp : ∀ n d f g,
      (fetchPcsOfLeak (sgFgLoopLeak d f g n)).length = if n = 0 then 0 else 27 * (n - 1) + 28 := by
    intro n
    induction n with
    | zero => intro _ _ _; rfl
    | succ k ih =>
      intro d f g
      rw [sgFgLoopLeak, fp_app, hit, ih]
      cases k <;> simp <;> omega
  have h1 : sgFgInitOps.length = 11 := rfl
  have h2 : sgFgEpiOps.length = 4 := rfl
  simp only [sgUpdateFgLeak, fp_app, fp_alu, hlp, h1, h2, fetchPcsOfLeak, List.length_cons,
    List.length_nil]
  rfl

private theorem sgUpdateDeP_len (d a b r : BitVec 32) :
    (fetchPcsOfLeak (sgUpdateDePLeak d a b r)).length = 475 := by
  have hmac : ∀ n d a b, (fetchPcsOfLeak (sgDeMacLoopLeak d a b n)).length = 21 * n := by
    intro n
    induction n with
    | zero => intro _ _ _; rfl
    | succ k ih =>
      intro d a b
      simp only [sgDeMacLoopLeak, sgDeMacOps, sgDeMacPostOps, fp_app, fp_alu, fetchPcsOfLeak,
        List.length_cons, List.length_nil, ih]
      omega
  have hlb : ∀ p i, (fetchPcsOfLeak (sgDeFoldLimbLeak p i)).length =
      if i = 0 then 15 else if i = 7 then 17 else
      if i = 3 then 20 else if i = 6 then 22 else 17 := fun p i => by
    unfold sgDeFoldLimbLeak
    by_cases h0 : i = 0
    · subst h0
      simp [sgDeFoldPreOps, sgDeAddqOps, sgDeFoldPostOps, fp_app, fp_alu, fetchPcsOfLeak]
    · by_cases h7 : i = 7
      · subst h7
        simp [sgDeFoldPreOps, sgDeAddqOps, sgDeFoldPostOps, fp_app, fp_alu, fetchPcsOfLeak]
      · by_cases h3 : i = 3
        · subst h3
          simp [sgDeFoldPreOps, sgDeSubqOps, sgDeFoldPostOps, fp_app, fp_alu, fetchPcsOfLeak]
        · by_cases h6 : i = 6
          · subst h6
            simp [sgDeFoldPreOps, sgDeSubqOps, sgDeFoldPostOps, fp_app, fp_alu, fetchPcsOfLeak]
          · simp [h0, h7, h3, h6, sgDeFoldPreOps, sgDeFoldPostOps, fp_app, fp_alu, fetchPcsOfLeak]
  have hps : ∀ p c, (fetchPcsOfLeak (sgDeFoldPassLeak p c)).length = 151 := fun p c => by
    cases c <;> simp [sgDeFoldPassLeak, hlb, sgDeFoldInitOps, fp_app, fp_alu, fetchPcsOfLeak]
  simp [sgUpdateDePLeak, hmac, hps, sgDeInitOps, fp_app, fp_alu, fetchPcsOfLeak]

private theorem safegcd_len (sp g e r : BitVec 32) :
    (fetchPcsOfLeak (safegcdInvPLeak sp g e r)).length = 46782 := by
  have hrnd : ∀ b, (fetchPcsOfLeak (sgRoundLeak sp b)).length = if b then 1519 else 2357 := by
    intro b
    cases b <;> simp [sgRoundLeak, dsN_len, sgFg6832Leak, sgDe140172Leak, sgUpdateFg_len,
      sgUpdateDeP_len, copyW_len, copy8_len, fp_app, fp_alu, fetchPcsOfLeak]
  have hlp : ∀ n, (fetchPcsOfLeak (sgLoopLeak sp n)).length =
      if n = 0 then 0 else 2357 * (n - 1) + 1519 := by
    intro n
    induction n with
    | zero => rfl
    | succ k ih =>
      rw [sgLoopLeak, fp_app, hrnd, ih]
      cases k <;> simp <;> omega
  simp [safegcdInvPLeak, feFreezeBody_len, lazyFoldAdd_len, zeroW_len, zero8_len, copy8_len,
    hlp, cnegLazy_len, fp_app, fetchPcsOfLeak]

private theorem ecdhPrologue_len : ecdhProloguePcsObs.1.length = 3 := by
  simp [ecdhProloguePcsObs, ecdhPrologueOps, fp_alu]

private theorem ecdhIngest_len : ecdhIngestPcsObs.1.length = 84 := by
  have hlp : ∀ n k p, (ecdhIngestLoopPcsObs k p n).1.length = 10 * n := by
    intro n
    induction n with
    | zero => intro _ _; rfl
    | succ m ih =>
      intro k p
      have hi : ∀ t, (ecdhIngestIterPcsObs k p t).1.length = 10 := by
        intro t
        cases t <;> simp [ecdhIngestIterPcsObs, fetchPcsOfLeak]
      dsimp only [ecdhIngestLoopPcsObs]
      rw [List.length_append, hi, ih]
      omega
  dsimp only [ecdhIngestPcsObs]
  rw [List.length_append, hlp]
  rfl

private theorem ecdhPrecomp_len : ecdhPrecompPcsObs.1.length = 86275 := by
  have hph1 : precompPhase1PcsObs.1.length = 8665 := by
    have h1 : (bcDblu2yProg.map bcOpSteps).sum = 6542 := by decide
    dsimp only [precompPhase1PcsObs]
    simp only [List.length_append, toMont_len, runBc_len, h1, precompInitLeak, precompPostDbluLeak,
      copy8_len, copy16_len, copy8R_len, feAddBody_len, lazyFoldAdd_len, fp_app, fetchPcsOfLeak,
      List.length_cons, List.length_nil]
  have hzad : ∀ t h tk, (precompZadduIterPcsObs t h tk).1.length = 7734 := fun t h tk => by
    have h1 : (bcZaddu2yProg.map bcOpSteps).sum = 7560 := by decide
    dsimp only [precompZadduIterPcsObs]
    simp only [List.length_append, runBc_len, h1, precompZadduTailLeak, copy16_len, copy8_len,
      fp_app, fetchPcsOfLeak, List.length_cons, List.length_nil]
  have hsg1 : precompSafeGcd1PcsObs.1.length = 46790 := by
    dsimp only [precompSafeGcd1PcsObs]
    simp only [List.length_append, safegcd_len, precompSafeGcd1PostLeak, fetchPcsOfLeak,
      List.length_cons, List.length_nil]
  have hbwd : ∀ t h c tk,
      (precompBwdIterPcsObs t h c tk).1.length = if c then 4800 else 4747 := fun t h c tk => by
    have h1 : (bcBwdPtProg.map bcOpSteps).sum = 4518 := by decide
    dsimp only [precompBwdIterPcsObs]
    simp only [List.length_append, runBc_len, h1]
    cases c <;> simp [precompBwdPreLeak, precompBwdPostLeak, copy16_len, copy8_len, fp_app,
      fetchPcsOfLeak]
  have htop : (fetchPcsOfLeak precompTopWinLeak).length = 1005 := by
    simp [precompTopWinLeak, ctScanTbl_len, copy16_len, zero8_len, cmov8R_len, fp_app,
      fetchPcsOfLeak]
  have hp1 : precompPart1PcsObs.1.length = 70923 :=
    app_len_eq (app_len_eq (app_len_eq hph1 (hzad _ _ _)) (hzad _ _ _)) hsg1
  exact app_len_eq (app_len_eq (app_len_eq (app_len_eq hp1 (hbwd _ _ true true))
    (hbwd _ _ true true)) (hbwd _ _ false false)) htop

private def mainIterSteps (iter : Nat) : Nat :=
  (if iter = 0 then 8 else if (3 * iter - 1) % 32 ≤ 28 then 14 else 19) +
  (if iter = 0 then 724 else 510) + 37423

private def mainLoopFromSteps : Nat → Nat
  | 0 => mainIterSteps 0
  | n + 1 => mainIterSteps (n + 1) + mainLoopFromSteps n

private theorem ecdhMainLoop_len : ecdhMainLoopPcsObs.1.length = 3225738 := by
  have hdbl : (bcDbl2yProg.map bcOpSteps).sum = 8348 := by decide
  have hmadd : (bcMadd2yProg.map bcOpSteps).sum = 11052 := by decide
  have hds : ∀ tk, (mainIterDblStepPcsObs tk).1.length = 8366 := fun tk => by
    have hrun : (runDbl2yPcsObs ecdhSp0 0x110#32).1.length = 8361 := by
      simp [runDbl2yPcsObs, runBc_len, hdbl]
    unfold mainIterDblStepPcsObs
    simp only [List.length_append, hrun, fetchPcsOfLeak]
    cases tk <;> decide
  have hd3 : mainIterDbl3PcsObs.1.length = 25099 :=
    app_len_eq (app_len_eq (app_len_eq (rfl : ([0x10a#32] : List (BitVec 32)).length = 1)
      (hds true)) (hds true)) (hds false)
  have hpt : (fetchPcsOfLeak mainIterPrepTailLeak).length = 1258 := by
    simp [mainIterPrepTailLeak, ctScanTbl_len, cnegLazy_len, copyW_len, isZeroFrozen_len,
      fp_app, fetchPcsOfLeak]
  have hit : ∀ iter, (ecdhMainIterPcsObs iter).1.length = mainIterSteps iter := fun iter => by
    have hw : (fetchPcsOfLeak (mainIterWinExtractLeak iter)).length =
        if iter = 0 then 8 else if (3 * iter - 1) % 32 ≤ 28 then 14 else 19 := by
      unfold mainIterWinExtractLeak
      by_cases h0 : iter = 0
      · simp [h0, fetchPcsOfLeak]
      · simp only [h0, ↓reduceIte]
        split <;> simp [fetchPcsOfLeak]
    have hsel : (fetchPcsOfLeak (mainIterSelectLeak iter)).length =
        if iter = 0 then 724 else 510 := by
      unfold mainIterSelectLeak
      by_cases h0 : iter = 0
      · simp [h0, isZeroFrozen_len, cmov16_len, cmov8R_len, cmovW_len, fp_app, fetchPcsOfLeak]
      · simp [h0, cmov16_len, cmov8R_len, cmovW_len, fp_app, fetchPcsOfLeak]
    have hprep : (mainIterPrepPcsObs iter).1.length = 25099 +
        ((if iter = 0 then 8 else if (3 * iter - 1) % 32 ≤ 28 then 14 else 19) + 1258) :=
      app_len_eq hd3 (by rw [fp_app, hw, hpt])
    have hrun : (runBcPcsObs ecdhSp0 0x0ce4#32 0x1aa#32 bcMadd2yProg).1.length = 11063 := by
      rw [runBc_len, hmadd]
    have htot : (ecdhMainIterPcsObs iter).1.length = 25099 +
        ((if iter = 0 then 8 else if (3 * iter - 1) % 32 ≤ 28 then 14 else 19) + 1258) + 3 +
        11063 + (if iter = 0 then 724 else 510) :=
      app_len_eq (app_len_eq (app_len_eq hprep (by decide)) hrun) hsel
    rw [htot, mainIterSteps]
    omega
  have hlp : ∀ n, (ecdhMainLoopFromPcsObs n).1.length = mainLoopFromSteps n := by
    intro n
    induction n with
    | zero => exact hit 0
    | succ k ih => exact app_len_eq (hit (k + 1)) ih
  rw [ecdhMainLoopPcsObs, hlp]
  decide

private theorem ecdhFinalize_len : ecdhFinalizePcsObs.1.length = 57477 := by
  have hdbl : (bcDbl2yProg.map bcOpSteps).sum = 8348 := by decide
  have hrun : (runDbl2yPcsObs ecdhSp0 0x20e#32).1.length = 8361 := by
    simp [runDbl2yPcsObs, runBc_len, hdbl]
  have hpre : (fetchPcsOfLeak finDblPreLeak).length = 258 := by
    simp [finDblPreLeak, copy8_len, copyW_len, fp_app, fetchPcsOfLeak]
  have hpost : (fetchPcsOfLeak finDblPostLeak).length = 228 := by
    simp [finDblPostLeak, cmov8_len, copy8_len, fp_app, fetchPcsOfLeak]
  have hfrz : (fetchPcsOfLeak finFreezeLeak).length = 58 := by
    simp [finFreezeLeak, feFreezeBody_len, lazyFoldAdd_len, fp_app, fetchPcsOfLeak]
  have hem : ∀ n p, (finEmitLoopPcsObs p n).1.length = 5 * n := by
    intro n
    induction n with
    | zero => intro _; rfl
    | succ m ih =>
      intro p
      have hi : ∀ t, (finEmitIterPcsObs p t).1.length = 5 := by
        intro t
        cases t <;> simp [finEmitIterPcsObs, fetchPcsOfLeak]
      exact (app_len_eq (hi _) (ih (p + 4#32))).trans (by omega)
  exact app_len_eq (app_len_eq (app_len_eq (app_len_eq (app_len_eq (app_len_eq (app_len_eq
    (app_len_eq (app_len_eq (app_len_eq hpre hrun) hpost)
      (rfl : ([0x226#32, 0x228#32, 0x22c#32, 0x230#32] : List (BitVec 32)).length = 4))
    (safegcd_len _ _ _ _))
    (rfl : ([0x232#32, 0x234#32, 0x236#32, 0x238#32] : List (BitVec 32)).length = 4))
    (feMul_len _ _ _ _ _))
    (rfl : ([0x23a#32, 0x23c#32, 0x23e#32, 0x240#32] : List (BitVec 32)).length = 4))
    (feMul_len _ _ _ _ _)) hfrz) (hem 8 _)

/-- Exact concrete index of the end clock read (`0x0258`) in `p256_ecdh_1core`. -/
theorem ecdhClkEndIdx_eq : ecdhClkEndIdx = 3369578 :=
  app_len_eq (app_len_eq (app_len_eq (app_len_eq
    (app_len_eq ecdhPrologue_len (rfl : ([0x0a#32] : List (BitVec 32)).length = 1))
    ecdhIngest_len) ecdhPrecomp_len) ecdhMainLoop_len) ecdhFinalize_len

/-- Exact concrete total instruction step count of `p256_ecdh_1core` (`0x0000` to halt `0x0264`). -/
theorem ecdhFullPcs_length : ecdhFullPcs.length = 3369585 :=
  app_len_eq (app_len_eq ecdhClkEndIdx_eq (rfl : ([0x258#32] : List (BitVec 32)).length = 1))
    (by simp [ecdhEmitClkPcsObs, fetchPcsOfLeak] : ecdhEmitClkPcsObs.1.length = 5) |>
    fun h => app_len_eq h (rfl : ([0x264#32] : List (BitVec 32)).length = 1)

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh1Bio
