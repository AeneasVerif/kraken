/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proc.Convex
public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.DualGap.SolverComp
public import LeanQbe.T.Exec.Abi
public import LeanQbe.T.Native.InterpCodec
public import LeanQbe.T.Native.ExecConfig
import LeanQbe.T.Examples.GrindCheckers.Common.ProofKit
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.DualGapProc`: Guaranteed Dual-Gap Certification (`obs.rc = 1#64`, `<= std3`)

Packages the 55-function `bwenDualGapUnit` / `bwenDualGapProc` (over the EXACT same C0 module
`Src.VerifiedSolver.bwenVerifiedSolverMod` and ABI/domain as `bwenVerifiedSolverProc`), proving:

1. **`bwenDualGap_callSpec`**: arch-free `QbeCallSpec` establishing `bwenDualGapPost` (duality
   soundness + code-level convergence + guaranteed `obs.rc = 1#64` certification!).
2. **`bwen_vsolv_dual_gap_termination_sound`** (`<= std3`): directly on
   `(bwenDualGapProc workLen outLen hout).Returns ins obs`, under `DualGapBudgetOk` (either
   Regime A `0 < R.ρMin ≤ R.cMin` OR Regime B `ρ = 0`, finite box) for BOTH default
   `enable_screen = 1` AND `enable_screen = 0` (and ANY `aux` length `alen ≥ 0`), whenever
   `hRun` (`work[48] = P.n ≠ 0`, witnessing 8-byte pointer alignment and
   `bwenVsolvWorkBytes P.n P.p P.ng ≤ workLen ∧ workLen % 8 = 0`) holds, **`obs.rc = 1#64` IS
   GUARANTEED** together with finite `betaWs`, exact primal-dual optimality
   (`B.obj βOut - B.obj β' ≤ tol`), and the dual-sphere bound!
3. **`bwen_vsolv_dual_gap_termination_rho`** & **`bwen_vsolv_dual_gap_termination_box`**: clean
   Regime A (`ρMin > 0`, `ρMin ≤ cMin`) and Regime B (`ρ = 0`, finite box) entrypoints.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt

open Std.ExtHashMap LeanQbe.T LeanQbe.T.Native LeanQbe.T.Exec LeanQbe.T.ProofUtil
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.SolverSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Specs
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.SolverComp
open LeanQbe.T.Examples.GrindCheckers.Common

/-! ## 1. Dual-Gap Verified `QbeUnit`, Postcondition, & `QbeCallSpec` -/

/-- Closed verified 55-function QBE unit for `bwenVerifiedSolverMod` equipped with the
completeness-enriched `bwenDualGapEnv` (`<= std3`). -/
@[expose] public def bwenDualGapUnit : QbeUnit :=
  ⟨Src.VerifiedSolver.bwenVerifiedSolverMod, bwenDualGapEnv, bwenDualGapModule_ok⟩

/-- Solution-readback byte-level postcondition carrying duality soundness, code-level convergence,
AND guaranteed certification (`obs.rc = 1#64`) under `DualGapBudgetOk`. -/
@[expose] public def bwenDualGapPost (outLen : Nat) : NativePost := fun ins obs =>
  (obs.rc = 0#64 ∨ obs.rc = 1#64) ∧
  ∃ (outBs wb' : List UInt8),
    obs.outs = #[outBs] ∧ outBs = wb'.take outLen ∧
    (obs.rc = 1#64 → (h : 1 < ins.size) → BwenVsolvBytesWitness ins[0] ins[1] wb') ∧
    ((∃ ows : List (BitVec 64),
        bytes64 ows = wb'.take bwenOutHdrBytes ∧ ows.getD 6 0#64 ≠ 0#64) →
      (h : 1 < ins.size) →
      BwenVsolvConvergeWitness ins[0] ins[1] wb' ∧
      BwenVsolvDualGapWitness ins[0] ins[1] wb' obs.rc)

private theorem bwen_vsolv_solve_and_check_bytes_mem_dg :
    Src.VerifiedSolver.bwen_vsolv_solve_and_check_bytes ∈ bwenDualGapUnit.mod.fns := by
  change Src.VerifiedSolver.bwen_vsolv_solve_and_check_bytes ∈
    Src.VerifiedSolver.bwenVerifiedSolverMod.fns
  rw [bwenVerifiedSolverFns_eq]
  simp [verifiedSolverFns]

private theorem sep_rearr5_dg (A B C D E : Mem 64 → Prop) :
    (A ⋆ B ⋆ (C ⋆ D) ⋆ E) = (C ⋆ (D ⋆ A ⋆ B ⋆ E)) := by
  ac_rfl

private theorem bwenDualGapEnv_wp_solve_and_check_bytes_comp :
    ∀ xs m Q X, bwenVsolvSolveAndCheckBytesCompSpec xs m Q X →
      Func.wp bwenDualGapEnv Src.VerifiedSolver.bwen_vsolv_solve_and_check_bytes_body
        xs m Q X := by
  have hmem : Src.VerifiedSolver.bwen_vsolv_solve_and_check_bytes ∈
      Src.VerifiedSolver.bwenVerifiedSolverMod.fns := bwen_vsolv_solve_and_check_bytes_mem_dg
  obtain ⟨pre, post, hsp⟩ := List.append_of_mem hmem
  have hfn := (bwenDualGapModule_ok.fnsOk pre
    Src.VerifiedSolver.bwen_vsolv_solve_and_check_bytes post hsp).2.2
  exact fun xs m Q X hs =>
    hfn xs m Q X (bwenDualGapEnv_has_solve_and_check_bytes_comp xs m Q X hs)

/-- Arch-free `QbeCallSpec` for `bwen_vsolv_solve_and_check_bytes` proving `bwenDualGapPost`
(duality soundness + convergence + guaranteed `obs.rc = 1#64` certification!). -/
public theorem bwenDualGap_callSpec (workLen outLen : Nat) (hout : outLen ≤ workLen) :
    QbeCallSpec bwenDualGapUnit "bwen_vsolv_solve_and_check_bytes"
      (bwenVerifiedSolverAbi workLen outLen) (bwenVerifiedSolverDom workLen outLen)
      (bwenDualGapPost outLen) := by
  have hwfScr : (bwenVerifiedSolverAbi workLen outLen).scratchWellFormed = true := by
    dsimp only [bwenVerifiedSolverAbi, NativeAbi.buf2Out, NativeAbi.ofBufArgs, ofBufArgsList,
      pushScratchSpec, NativeAbi.ofArgs, NativeAbi.scratchWellFormed, NativeAbi.outsWellFormed]
    simp [hout]
  refine ⟨Src.VerifiedSolver.bwen_vsolv_solve_and_check_bytes_body,
    bwen_vsolv_solve_and_check_bytes_mem_dg, hwfScr, fun _ h => h, ?_⟩
  intro ins hdom inBufs scrBufs hIn hScr hNwIn hNwScr m hm
  have hdom' := hdom
  unfold bwenVerifiedSolverDom nativeArenaDom at hdom'
  have hwf := (Bool.and_eq_true _ _).mp hdom' |>.1
  have hsum : (ins.toList.map List.length).sum + workLen ≤ maxNativeArenaBytes := by
    have hs := of_decide_eq_true ((Bool.and_eq_true _ _).mp hdom' |>.2)
    simpa [bwenVerifiedSolverAbi, NativeAbi.buf2Out, NativeAbi.ofBufArgs, ofBufArgsList,
      pushScratchSpec, NativeAbi.ofArgs] using hs
  have hins2 : 2 ≤ ins.size := by
    simp [bwenVerifiedSolverAbi, NativeAbi.buf2Out, NativeAbi.ofBufArgs, ofBufArgsList,
      pushScratchSpec, NativeAbi.ofArgs, NativeAbi.wellFormed] at hwf
    omega
  obtain ⟨p0, b0, p1, b1, inRest, ps, bs, rfl, rfl, hlen0, hlen1, hscrLe, ⟨hi, hb0, hb1⟩,
    hbs, hm'⟩ := arenaUnpack_2_1 hins2 hsum hIn (by
      simpa [bwenVerifiedSolverAbi, NativeAbi.buf2Out, NativeAbi.ofBufArgs, ofBufArgsList,
        pushScratchSpec, NativeAbi.ofArgs] using hScr) hm
  subst hb0; subst hb1
  have hnw0 : p0.toNat + ins[0].length < 2 ^ 64 := by
    simpa using hNwIn (p0, ins[0]) (by simp)
  have hnws : ps.toNat + (List.replicate workLen (0 : UInt8)).length < 2 ^ 64 := by
    have := hNwScr (ps, bs) (by simp)
    simpa [hbs] using this
  unfold maxNativeArenaBytes at hlen0 hlen1 hscrLe
  have hbsLen : bs.length = workLen := by rw [hbs, List.length_replicate]
  let Qpost : Post [i64] := fun rets m' =>
    ∃ outs : NativeOutputs,
      ArenaReadsOuts m' [(ps, bs)] (bwenVerifiedSolverAbi workLen outLen).outs outs ∧
      bwenDualGapPost outLen ins ⟨rets.1, outs⟩
  have hwp := bwenDualGapEnv_wp_solve_and_check_bytes_comp
    (p0, BitVec.ofNat 64 ins[0].length, p1, BitVec.ofNat 64 ins[1].length,
      ps, BitVec.ofNat 64 workLen, ()) m Qpost (fun _ _ _ _ => False)
    ⟨ins[0], ins[1], List.replicate workLen 0, arenaMem inRest, hm',
      toNat_ofNat_lt64 (by omega), toNat_ofNat_lt64 (by omega),
      by rw [List.length_replicate]; exact toNat_ofNat_lt64 (by omega),
      by omega, by omega, by rw [List.length_replicate]; omega,
      fun rc wb' m' hwbL h01 hmOut hCert hConvDG => by
        have hlenW : wb'.length = workLen := by rwa [List.length_replicate] at hwbL
        have houtLen : (wb'.take outLen).length = outLen := by
          rw [List.length_take, hlenW, Nat.min_eq_left hout]
        have hmSplit : (Eq ((wb'.take outLen).At ps) ⋆
            (bytes (ps + BitVec.ofNat 64 outLen) (wb'.drop outLen) ⋆
              bytes p0 ins[0] ⋆ bytes p1 ins[1] ⋆ arenaMem inRest)) m' := by
          have hsp := eq_append_At ps (wb'.take outLen) (wb'.drop outLen) (by simp; omega)
          rw [List.take_append_drop, List.length_take_of_le (by omega)] at hsp
          dsimp only [bytes] at hmOut ⊢
          rw [hsp] at hmOut
          exact (sep_rearr5_dg (Eq (ins[0].At p0)) (Eq (ins[1].At p1))
            (Eq ((wb'.take outLen).At ps))
            (Eq ((wb'.drop outLen).At (ps + BitVec.ofNat 64 outLen)))
            (arenaMem inRest)) ▸ hmOut
        have hro : ArenaReadsOuts m' [(ps, bs)] (bwenVerifiedSolverAbi workLen outLen).outs
            #[wb'.take outLen] := by
          have hro0 := arenaReadsOuts_at (bs := bs) (by rw [houtLen]; omega) hmSplit
          simpa [bwenVerifiedSolverAbi, NativeAbi.buf2Out, NativeAbi.ofBufArgs, ofBufArgsList,
            pushScratchSpec, NativeAbi.ofArgs, houtLen] using hro0
        exact ⟨#[wb'.take outLen], hro, h01, wb'.take outLen, wb', rfl, rfl,
          fun h1 _ => hCert h1,
          fun hows _ => hConvDG hows (by rw [List.length_replicate]) hnws hnw0⟩⟩
  have hargs : nativeArgs ((p0, ins[0]) :: (p1, ins[1]) :: inRest) [(ps, bs)]
      (bwenVerifiedSolverAbi workLen outLen).args.toList =
      (p0, BitVec.ofNat 64 ins[0].length, p1, BitVec.ofNat 64 ins[1].length,
        ps, BitVec.ofNat 64 workLen, ()) := by
    simp [bwenVerifiedSolverAbi, NativeAbi.buf2Out, NativeAbi.ofBufArgs, ofBufArgsList,
      pushScratchSpec, NativeAbi.ofArgs, nativeArgs, evalNativeArg, hbsLen]
    rfl
  change Func.wp bwenDualGapEnv _ _ _ Qpost _
  rw [hargs]
  exact hwp

/-- Verified `NativeProc` for `bwen_vsolv_solve_and_check_bytes` carrying guaranteed dual-gap
certification (`obs.rc = 1#64`) under `DualGapBudgetOk`. -/
@[expose] public def bwenDualGapProc (workLen outLen : Nat)
    (hout : outLen ≤ workLen := by omega) : NativeProc where
  unit := bwenDualGapUnit
  fn := "bwen_vsolv_solve_and_check_bytes"
  abi := bwenVerifiedSolverAbi workLen outLen
  dom := bwenVerifiedSolverDom workLen outLen
  post := bwenDualGapPost outLen
  spec := bwenDualGap_callSpec workLen outLen hout

/-! ## 2. Top-Level Dual-Gap Termination Theorems (`<= std3`) -/

private theorem bytes64_inj_dg {xs ys : List (BitVec 64)} (h : bytes64 xs = bytes64 ys) :
    xs = ys :=
  bytesOf64_inj ((bytesOf_i64_eq_bytes64 xs).trans (h.trans (bytesOf_i64_eq_bytes64 ys).symm))

private theorem decodeProbWords_bwen_of_ng0 {pws : List (BitVec 64)} {P : UnifiedProb}
    (hdec : decodeProbWords pws = some P) (hng0 : P.ng = 0) :
    ∀ g : Fin P.effNg, P.gKind g = .bwen ∨ P.gWeight g = 0 := by
  unfold decodeProbWords at hdec
  split at hdec
  · cases hdec
  · dsimp only at hdec
    split at hdec
    · unfold buildUnifiedProbFromValidated at hdec
      dsimp only at hdec
      split at hdec
      · cases hdec
        intro g; left
        change (probGKindOpt pws _ _ g).getD .bwen = .bwen
        unfold probGKindOpt
        dsimp only at hng0 ⊢
        split
        · rfl
        · rename_i h; exact absurd (beq_iff_eq.mpr hng0) h
      · cases hdec
    · cases hdec

/-- Shared extraction lemma from `bwenDualGapPost` (reused by both `DualGapProc` and x86-64
`NumOpt.Amd64.DualGap`!). -/
public theorem bwen_dual_gap_of_post
    {outLen : Nat} {ins : NativeInputs} {obs : NativeObs}
    {pws aws : List (BitVec 64)} {P : UnifiedProb}
    {loVal hiVal : RVec P.p}
    (hpost : bwenDualGapPost outLen ins obs)
    (hi : 1 < ins.size)
    (hpBytes : bytes64 pws = ins[0]) (hdecP : decodeProbWords pws = some P)
    (haBytes : bytes64 aws = ins[1])
    (houtFit : bwenOutHdrBytes + 8 * P.p ≤ outLen)
    (hRun : ∀ outBs, obs.outs = #[outBs] →
      ∃ ows : List (BitVec 64), bytes64 ows = outBs.take bwenOutHdrBytes ∧ ows.getD 6 0#64 ≠ 0#64)
    (hng0 : P.ng = 0)
    (hlo : ∀ c, P.lo c = some (loVal c)) (hhi : ∀ c, P.hi c = some (hiVal c))
    (hcurv : ∀ c : Fin P.p, 0 < finSum (fun i => ratSq (P.X i c)) + P.rho c)
    (hBudget : DualGapBudgetOk P (vsolvEffTolBits aws) (vsolvEffMaxIters aws)) :
    obs.rc = 1#64 ∧
    ∃ (outBs : List UInt8) (betaWs : List (BitVec 64)),
      obs.outs = #[outBs] ∧
      betaWs.length = P.p ∧
      bytes64 betaWs = (outBs.drop bwenOutHdrBytes).take (8 * P.p) ∧
      (∀ c : Fin P.p, f64IsFinite (betaWs.getD c.val 0#64) = true) ∧
      let B := P.toBwenProblem loVal hiVal hlo hhi hcurv
      let βOut : RVec P.p := fun c => f64ValRat (betaWs.getD c.val 0#64)
      ∃ θ : RVec P.n,
        B.BoxFeas βOut ∧
        (∀ β' : RVec P.p, B.BoxFeas β' →
          B.obj βOut - B.obj β' ≤ f64ValRat (vsolvEffTolBits aws)) ∧
        (∀ βstar : RVec P.p, B.BoxFeas βstar → (∀ γ, B.BoxFeas γ → B.obj βstar ≤ B.obj γ) →
          normSq (vecSub (B.res βstar) θ) ≤ 2 * f64ValRat (vsolvEffTolBits aws)) := by
  obtain ⟨_, outBs, wb', houts, houtEq, _, hConvDG⟩ := hpost
  have htakeHdr : outBs.take bwenOutHdrBytes = wb'.take bwenOutHdrBytes := by
    rw [houtEq, List.take_take, Nat.min_eq_left (by omega)]
  have htakeBeta : (outBs.drop bwenOutHdrBytes).take (8 * P.p) =
      (wb'.drop bwenOutHdrBytes).take (8 * P.p) := by
    rw [houtEq, List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
  obtain ⟨ows, hows, hne0⟩ := hRun outBs houts
  have ⟨_, hDG⟩ := hConvDG ⟨ows, htakeHdr ▸ hows, hne0⟩ hi
  obtain ⟨hrc1, hBytesW⟩ := hDG pws aws P hpBytes hdecP haBytes hBudget
  rcases hBytesW with ⟨pws', aws', ows', betaWs, P', hdr, hp', hdecP', ha', _, _,
    _, _, _, _, hbetaB, hw⟩
  have hpEq : pws' = pws := bytes64_inj_dg (hp'.trans hpBytes.symm)
  rw [hpEq, hdecP, Option.some.injEq] at hdecP'
  subst hdecP'
  have haEq : aws' = aws := bytes64_inj_dg (ha'.trans haBytes.symm)
  rcases haEq with rfl
  have hbwen : ∀ g : Fin P.effNg, P.gKind g = .bwen ∨ P.gWeight g = 0 :=
    decodeProbWords_bwen_of_ng0 hdecP hng0
  obtain ⟨θ, hβ, hgap, hsph⟩ := hw.tier1_gap_and_sphere loVal hiVal hlo hhi hcurv hbwen
  have htolLe : f64ValRat hdr.gap_hi ≤ f64ValRat (vsolvEffTolBits aws') := hw.2.2.2.2.2.2.2.1
  refine ⟨hrc1, outBs, betaWs, houts, hw.1, htakeBeta ▸ hbetaB, hw.2.2.2.2.2.2.2.2.2.1,
    θ, hβ, fun β' hβ' => ?_, fun βstar hstar hmin => ?_⟩
  · have h1 := (hgap β' hβ').1; grind
  · have h1 := hsph βstar hstar hmin; grind

/-- **End-to-End Guaranteed Dual-Gap Certification Theorem (`bwen_vsolv_dual_gap_termination_sound`,
`<= std3`):**
Proved directly on `(bwenDualGapProc workLen outLen hout).Returns ins obs` (valid for BOTH
`InterpVM` and closed x86-64 `byteSem` machine code!): under `DualGapBudgetOk` (for BOTH default
`enable_screen = 1` AND `enable_screen = 0`, and ANY `aux` length `alen ≥ 0`), whenever `hRun`
(`work[48] = P.n ≠ 0`, witnessing 8-byte pointer alignment and
`bwenVsolvWorkBytes P.n P.p P.ng ≤ workLen ∧ workLen % 8 = 0`) holds, **`obs.rc = 1#64` IS
GUARANTEED** together with finite `betaWs`, exact primal-dual optimality
(`B.obj βOut - B.obj β' ≤ tol`), and the dual-sphere bound! -/
public theorem bwen_vsolv_dual_gap_termination_sound
    {workLen outLen : Nat} {hout : outLen ≤ workLen}
    {ins : NativeInputs} {obs : NativeObs}
    {pws aws : List (BitVec 64)} {P : UnifiedProb}
    {loVal hiVal : RVec P.p}
    (hret : (bwenDualGapProc workLen outLen hout).Returns ins obs)
    (hi : 1 < ins.size)
    (hpBytes : bytes64 pws = ins[0]) (hdecP : decodeProbWords pws = some P)
    (haBytes : bytes64 aws = ins[1])
    (houtFit : bwenOutHdrBytes + 8 * P.p ≤ outLen)
    (hRun : ∀ outBs, obs.outs = #[outBs] →
      ∃ ows : List (BitVec 64), bytes64 ows = outBs.take bwenOutHdrBytes ∧ ows.getD 6 0#64 ≠ 0#64)
    (hng0 : P.ng = 0)
    (hlo : ∀ c, P.lo c = some (loVal c)) (hhi : ∀ c, P.hi c = some (hiVal c))
    (hcurv : ∀ c : Fin P.p, 0 < finSum (fun i => ratSq (P.X i c)) + P.rho c)
    (hBudget : DualGapBudgetOk P (vsolvEffTolBits aws) (vsolvEffMaxIters aws)) :
    obs.rc = 1#64 ∧
    ∃ (outBs : List UInt8) (betaWs : List (BitVec 64)),
      obs.outs = #[outBs] ∧
      betaWs.length = P.p ∧
      bytes64 betaWs = (outBs.drop bwenOutHdrBytes).take (8 * P.p) ∧
      (∀ c : Fin P.p, f64IsFinite (betaWs.getD c.val 0#64) = true) ∧
      let B := P.toBwenProblem loVal hiVal hlo hhi hcurv
      let βOut : RVec P.p := fun c => f64ValRat (betaWs.getD c.val 0#64)
      ∃ θ : RVec P.n,
        B.BoxFeas βOut ∧
        (∀ β' : RVec P.p, B.BoxFeas β' →
          B.obj βOut - B.obj β' ≤ f64ValRat (vsolvEffTolBits aws)) ∧
        (∀ βstar : RVec P.p, B.BoxFeas βstar → (∀ γ, B.BoxFeas γ → B.obj βstar ≤ B.obj γ) →
          normSq (vecSub (B.res βstar) θ) ≤ 2 * f64ValRat (vsolvEffTolBits aws)) :=
  bwen_dual_gap_of_post (NativeProc.post_of_returns hret) hi hpBytes hdecP haBytes houtFit hRun
    hng0 hlo hhi hcurv hBudget

/-- **Regime A (`0 < R.ρMin ≤ R.cMin`) Guaranteed Dual-Gap Certification (`<= std3`):** -/
public theorem bwen_vsolv_dual_gap_termination_rho
    {workLen outLen : Nat} {hout : outLen ≤ workLen}
    {ins : NativeInputs} {obs : NativeObs}
    {pws aws : List (BitVec 64)} {P : UnifiedProb}
    {loVal hiVal : RVec P.p}
    (hret : (bwenDualGapProc workLen outLen hout).Returns ins obs)
    (hi : 1 < ins.size)
    (hpBytes : bytes64 pws = ins[0]) (hdecP : decodeProbWords pws = some P)
    (haBytes : bytes64 aws = ins[1])
    (houtFit : bwenOutHdrBytes + 8 * P.p ≤ outLen)
    (hRun : ∀ outBs, obs.outs = #[outBs] →
      ∃ ows : List (BitVec 64), bytes64 ows = outBs.take bwenOutHdrBytes ∧ ows.getD 6 0#64 ≠ 0#64)
    (hng0 : P.ng = 0)
    (htolFin : f64IsFinite (vsolvEffTolBits aws) = true)
    (htolNN : 0 ≤ f64ValRat (vsolvEffTolBits aws))
    (hMaxLt : vsolvEffMaxIters aws < 2 ^ 63)
    (hlo : ∀ c, P.lo c = some (loVal c)) (hhi : ∀ c, P.hi c = some (hiVal c))
    (hcurv : ∀ c : Fin P.p, 0 < finSum (fun i => ratSq (P.X i c)) + P.rho c)
    (R : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv))
    (hRhoSep : R.RhoWellSeparated)
    (hρPos : 0 < R.ρMin) (hρLe : R.ρMin ≤ R.cMin)
    {βstar : RVec P.p} {H0 : Rat}
    (hstar : (P.toBwenProblem loVal hiVal hlo hhi hcurv).BoxFeas βstar)
    (hmin : ∀ γ, (P.toBwenProblem loVal hiVal hlo hhi hcurv).BoxFeas γ →
      (P.toBwenProblem loVal hiVal hlo hhi hcurv).obj βstar ≤
        (P.toBwenProblem loVal hiVal hlo hhi hcurv).obj γ)
    (hH0 : (P.toBwenProblem loVal hiVal hlo hhi hcurv).obj
      (bwenZeroClamp (P.toBwenProblem loVal hiVal hlo hhi hcurv)) -
      (P.toBwenProblem loVal hiVal hlo hhi hcurv).obj βstar ≤ H0)
    (hH0nn : 0 ≤ H0)
    (hFloor : R.E_cyc / (1 - bwenCycleFactorQ P.p R.ρMin R.L) <
      R.primalTargetRho (f64ValRat (vsolvEffTolBits aws)))
    (hBudget : R.bwenDualGapIterBoundRho H0 (f64ValRat (vsolvEffTolBits aws)) ≤
      vsolvEffMaxIters aws) :
    obs.rc = 1#64 ∧
    ∃ (outBs : List UInt8) (betaWs : List (BitVec 64)),
      obs.outs = #[outBs] ∧
      betaWs.length = P.p ∧
      bytes64 betaWs = (outBs.drop bwenOutHdrBytes).take (8 * P.p) ∧
      (∀ c : Fin P.p, f64IsFinite (betaWs.getD c.val 0#64) = true) ∧
      let B := P.toBwenProblem loVal hiVal hlo hhi hcurv
      let βOut : RVec P.p := fun c => f64ValRat (betaWs.getD c.val 0#64)
      ∃ θ : RVec P.n,
        B.BoxFeas βOut ∧
        (∀ β' : RVec P.p, B.BoxFeas β' →
          B.obj βOut - B.obj β' ≤ f64ValRat (vsolvEffTolBits aws)) ∧
        (∀ βstar' : RVec P.p, B.BoxFeas βstar' → (∀ γ, B.BoxFeas γ → B.obj βstar' ≤ B.obj γ) →
          normSq (vecSub (B.res βstar') θ) ≤ 2 * f64ValRat (vsolvEffTolBits aws)) :=
  bwen_vsolv_dual_gap_termination_sound hret hi hpBytes hdecP haBytes houtFit hRun
    hng0 hlo hhi hcurv
    ⟨hng0, htolFin, htolNN, hMaxLt, loVal, hiVal, hlo, hhi, hcurv, R, βstar, H0,
      hRhoSep, hstar, hmin, hH0, hH0nn, Or.inl ⟨hρPos, hρLe, hFloor, hBudget⟩⟩

/-- **Regime B (`ρ = 0`, Finite Box) Guaranteed Dual-Gap Certification (`<= std3`):** -/
public theorem bwen_vsolv_dual_gap_termination_box
    {workLen outLen : Nat} {hout : outLen ≤ workLen}
    {ins : NativeInputs} {obs : NativeObs}
    {pws aws : List (BitVec 64)} {P : UnifiedProb}
    {loVal hiVal : RVec P.p}
    (hret : (bwenDualGapProc workLen outLen hout).Returns ins obs)
    (hi : 1 < ins.size)
    (hpBytes : bytes64 pws = ins[0]) (hdecP : decodeProbWords pws = some P)
    (haBytes : bytes64 aws = ins[1])
    (houtFit : bwenOutHdrBytes + 8 * P.p ≤ outLen)
    (hRun : ∀ outBs, obs.outs = #[outBs] →
      ∃ ows : List (BitVec 64), bytes64 ows = outBs.take bwenOutHdrBytes ∧ ows.getD 6 0#64 ≠ 0#64)
    (hng0 : P.ng = 0)
    (htolFin : f64IsFinite (vsolvEffTolBits aws) = true)
    (htolNN : 0 ≤ f64ValRat (vsolvEffTolBits aws))
    (hMaxLt : vsolvEffMaxIters aws < 2 ^ 63)
    (hlo : ∀ c, P.lo c = some (loVal c)) (hhi : ∀ c, P.hi c = some (hiVal c))
    (hcurv : ∀ c : Fin P.p, 0 < finSum (fun i => ratSq (P.X i c)) + P.rho c)
    (R : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv))
    (hRhoSep : R.RhoWellSeparated)
    (hDboxPos : 0 < R.D_box2) (hLpos : 0 < R.L)
    {βstar : RVec P.p} {H0 : Rat}
    (hstar : (P.toBwenProblem loVal hiVal hlo hhi hcurv).BoxFeas βstar)
    (hmin : ∀ γ, (P.toBwenProblem loVal hiVal hlo hhi hcurv).BoxFeas γ →
      (P.toBwenProblem loVal hiVal hlo hhi hcurv).obj βstar ≤
        (P.toBwenProblem loVal hiVal hlo hhi hcurv).obj γ)
    (hH0 : (P.toBwenProblem loVal hiVal hlo hhi hcurv).obj
      (bwenZeroClamp (P.toBwenProblem loVal hiVal hlo hhi hcurv)) -
      (P.toBwenProblem loVal hiVal hlo hhi hcurv).obj βstar ≤ H0)
    (hH0pos : 0 < H0)
    (hTolBase : R.E_cert_box_base < f64ValRat (vsolvEffTolBits aws))
    (hEpsPos : 0 < R.primalTargetBox (f64ValRat (vsolvEffTolBits aws)))
    (hEwBudget : 4 * R.E_w ≤ R.primalTargetBox (f64ValRat (vsolvEffTolBits aws)))
    (hFloorBudget : 4 * R.E_floor_rho0 ≤
      R.a_ccd * ratSq (R.primalTargetBox (f64ValRat (vsolvEffTolBits aws))))
    (hBudget : R.bwenDualGapIterBoundBox H0 (f64ValRat (vsolvEffTolBits aws)) ≤
      vsolvEffMaxIters aws) :
    obs.rc = 1#64 ∧
    ∃ (outBs : List UInt8) (betaWs : List (BitVec 64)),
      obs.outs = #[outBs] ∧
      betaWs.length = P.p ∧
      bytes64 betaWs = (outBs.drop bwenOutHdrBytes).take (8 * P.p) ∧
      (∀ c : Fin P.p, f64IsFinite (betaWs.getD c.val 0#64) = true) ∧
      let B := P.toBwenProblem loVal hiVal hlo hhi hcurv
      let βOut : RVec P.p := fun c => f64ValRat (betaWs.getD c.val 0#64)
      ∃ θ : RVec P.n,
        B.BoxFeas βOut ∧
        (∀ β' : RVec P.p, B.BoxFeas β' →
          B.obj βOut - B.obj β' ≤ f64ValRat (vsolvEffTolBits aws)) ∧
        (∀ βstar' : RVec P.p, B.BoxFeas βstar' → (∀ γ, B.BoxFeas γ → B.obj βstar' ≤ B.obj γ) →
          normSq (vecSub (B.res βstar') θ) ≤ 2 * f64ValRat (vsolvEffTolBits aws)) :=
  bwen_vsolv_dual_gap_termination_sound hret hi hpBytes hdecP haBytes houtFit hRun
    hng0 hlo hhi hcurv
    ⟨hng0, htolFin, htolNN, hMaxLt, loVal, hiVal, hlo, hhi, hcurv, R, βstar, H0,
      hRhoSep, hstar, hmin, hH0, Rat.le_of_lt hH0pos,
      Or.inr ⟨hDboxPos, hLpos, hH0pos, hTolBase, hEpsPos, hEwBudget, hFloorBudget, hBudget⟩⟩

#assert_std3 bwenDualGapModule_ok
#assert_std3 bwenDualGap_callSpec
#assert_std3 bwen_vsolv_dual_gap_termination_sound
#assert_std3 bwen_vsolv_dual_gap_termination_rho
#assert_std3 bwen_vsolv_dual_gap_termination_box

end LeanQbe.T.Examples.NumOpt
