/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Tier1.Host.NumOptX64
public import Examples.NativeNumOpt
public import LeanQbe.T.Examples.NumOpt.Proc
public import LeanQbe.T.Examples.NumOpt.Proc.DualShard
public import LeanQbe.T.Examples.NumOpt.Proc.L0CardChecker
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Card.MathHelpers
import LeanQbe.T.FlatLemmas
public import LeanQbe.T.Examples.GrindCheckers.Common.Wire64
public import LeanQbeAttest
public import Tier1.PostKit
public import Bench.NumOpt.Cases
public meta import Lean
public meta import LeanQbeAttest
public meta import Tier1.Host.NumOptX64
public meta import Examples.NativeNumOpt
public meta import LeanQbe.T.Examples.NumOpt.Proc
public meta import LeanQbe.T.Examples.NumOpt.Proc.DualShard
public meta import LeanQbe.T.Examples.NumOpt.Proc.L0CardChecker
public meta import LeanQbe.T.Examples.NumOpt.Amd64.Stage1.Stage1L0CardImg
public meta import Tier1.PostKit
public meta import Bench.NumOpt.Cases

/-!
# Unified Native x86-64 W^X JIT Verified NumOpt Showcase (`Examples.NativeNumOptX64`)

Executes all verified NumOpt closed x86-64 `byteSem` `CodeImage`s natively via W^X `mmap`
(`Tier1.Host.NumOptX64`, `.native .x86_64`, `<= std3 + _native_obs`):
1. **Convex Tier-1 & Tier-2 (`bwenCheckerImg`, `bwenVerifiedSolverImg`)**:
   LASSO, Box-Asymmetric Elastic Net, Elitist `L_{1,2}`, Group-SGL, adversarial warm-start
   rollback (`warm_start = 1u` & `2u`), plus realistic `100×500` LASSO & poisoned warm-start.
2. **Direct Verified Exact `ℓ₀` BnB (`bwenL0VerifiedSolverImg`)**:
   `l0_bnb_demo_global_opt` and `l0_bnb_nonneg_global_opt` + hostile rejection/impossibility.
3. **Exact `ℓ₀`-Card / Path / Best-`M` Rashomon (`bwenL0CardSolverImg`)**:
   Beer-Lambert spectral unmixing (`l0_card_beers_law_bss_atMost3_opt`,
   `l0_card_beers_law_exact3_opt`, `l0_card_beers_law_path_q1_4`,
   `l0_card_beers_law_top5_rashomon`) + hostile rejection/impossibility.
-/

set_option autoImplicit false

namespace Examples.NativeNumOptX64

open Lean Lean.Meta Lean.Elab Lean.Elab.Tactic
open LeanQbe.T LeanQbe.T.Native NumOptDemo
open LeanQbe.T.Examples.NumOpt
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.GrindCheckers.Common
open Bench.NumOpt

@[qbe_no_stack_alloc] public theorem bwenL0VerifiedSolverUnit_noStackAlloc :
    bwenL0VerifiedSolverUnit.mod.noStackAlloc = true :=
  qbeUnit_noStackAlloc_of_exprNoStackAlloc bwenL0VerifiedSolverUnit (by t_kernel_rfl)

@[expose, qbe_det_float_mod] public def bwenL0VerifiedSolverDetFloatMod : LeanQbe.T.Module :=
  detFloatMod bwenL0VerifiedSolverUnit.mod

@[qbe_no_stack_alloc] public theorem bwenL0CardSolverUnit_noStackAlloc :
    bwenL0CardSolverUnit.mod.noStackAlloc = true :=
  qbeUnit_noStackAlloc_of_exprNoStackAlloc bwenL0CardSolverUnit (by t_kernel_rfl)

@[expose, qbe_det_float_mod] public def bwenL0CardSolverDetFloatMod : LeanQbe.T.Module :=
  detFloatMod bwenL0CardSolverUnit.mod

@[qbe_no_stack_alloc] public theorem bwenDualShardUnit_noStackAlloc :
    bwenDualShardUnit.mod.noStackAlloc = true :=
  qbeUnit_noStackAlloc_of_exprNoStackAlloc bwenDualShardUnit (by t_kernel_rfl)

@[expose, qbe_det_float_mod] public def bwenDualShardDetFloatMod : LeanQbe.T.Module :=
  detFloatMod bwenDualShardUnit.mod

@[qbe_no_stack_alloc] public theorem bwenL0CardCheckerUnit_noStackAlloc :
    bwenL0CardCheckerUnit.mod.noStackAlloc = true :=
  qbeUnit_noStackAlloc_of_exprNoStackAlloc bwenL0CardCheckerUnit (by t_kernel_rfl)

@[expose, qbe_det_float_mod] public def bwenL0CardCheckerDetFloatMod : LeanQbe.T.Module :=
  detFloatMod bwenL0CardCheckerUnit.mod

/-! # Part I: Convex Tier-1 & Tier-2 W^X JIT Showcase (`bwenCheckerImg`, `bwenVerifiedSolverImg`) -/

public meta section

/-- Realistic `100×500` iid LASSO (`420,864` B, `seed = 11`, `lam = 0.15 * lmax`). -/
def demoLasso100x500ProbBA : ByteArray :=
  let base := Cases.BwenProbData.build 100 500 11 0.0 20
  let lam := 0.15 * base.maxXty
  Cases.encodeBwenProbBytes {
    base with
    lamPos := Array.replicate 500 lam
    lamNeg := Array.replicate 500 lam
  }

/-- Adversarial 500-dim poisoned warm-start (`NaN`, `+1e200`, `-1e200`) for `100×500` LASSO. -/
def demoLasso100x500PoisonAuxBA : ByteArray := Id.run do
  let mut bad := Array.emptyWithCapacity 500
  for j in [0 : 500] do
    let v :=
      if j % 3 == 0 then Cases.f64QNaN
      else if j % 3 == 1 then 1e200
      else -1e200
    bad := bad.push v
  return Cases.encodeBwenVsolvAuxBytes 1e-10 5000 true 10 (some bad) none

/-- Probe concrete Stage-1 certificate & Stage-2 checker output bytes for `demoBoxEnetProbBA`. -/
def probeBoxEnetCertAndOutBA : MetaM (ByteArray × ByteArray) := do
  let vWork := max 368 (Cases.bwenVsolvWorkBytes 6 8 0)
  let sliceLen := Cases.bwenOutHdrBytes + (8 + 6) * 8
  let vProc ← mkVsolvProcExpr vWork Cases.bwenOutHdrBytes
  let s1 ← withCurrHeartbeats <|
    LeanQbe.Attest.probeExec vProc #[demoBoxEnetProbBA, demoStdAuxBA] #[(0, 0, sliceLen)]
  unless s1.rc == 1 && s1.outputs.size == 1 do
    throwError "probeBoxEnetCertAndOutBA: Stage-1 failed (rc={s1.rc})"
  let certBA := Cases.encodeBwenCertFromWork 1e-10 6 8 s1.outputs[0]!
  let cWork := Cases.bwenCheckWorkBytes 6
  let cProc ← mkCheckerOutProcExpr cWork Cases.bwenOutHdrBytes
  let s2 ← withCurrHeartbeats <|
    LeanQbe.Attest.probeExec cProc #[demoBoxEnetProbBA, certBA] #[(0, 0, Cases.bwenOutHdrBytes)]
  unless s2.rc == 1 && s2.outputs.size == 1 do
    throwError "probeBoxEnetCertAndOutBA: Stage-2 checker failed (rc={s2.rc})"
  return (certBA, s2.outputs[0]!)

end

elab "demo_lasso_100x500_prob_sb%" : term =>
  return Tier1.PostKit.mkSbLit demoLasso100x500ProbBA
elab "demo_lasso_100x500_poison_aux_sb%" : term =>
  return Tier1.PostKit.mkSbLit demoLasso100x500PoisonAuxBA
elab "demo_box_enet_cert_sb%" : term => do
  return Tier1.PostKit.mkSbLit (← probeBoxEnetCertAndOutBA).1
elab "demo_box_enet_chk_out_sb%" : term => do
  return Tier1.PostKit.mkSbLit (← probeBoxEnetCertAndOutBA).2

@[expose] public section

def demoLasso100x500ProbSb : SizedBytes := demo_lasso_100x500_prob_sb%
def demoLasso100x500PoisonAuxSb : SizedBytes := demo_lasso_100x500_poison_aux_sb%
set_option maxHeartbeats 2000000 in
def demoBoxEnetCertSb : SizedBytes := demo_box_enet_cert_sb%
set_option maxHeartbeats 600000 in
def demoBoxEnetChkOutSb : SizedBytes := demo_box_enet_chk_out_sb%

end

public section

set_option maxHeartbeats 2000000 in
public theorem bwen_lasso_certified :
    BwenProbOptCertified demoLassoProbSb tol1e10Bits := by
  native_bwen_solve_check

public theorem bwen_box_asym_enet_certified :
    BwenVsolvCertified demoBoxEnetProbSb demoStdAuxSb := by
  native_bwen_vsolv

public theorem bwen_elitist_certified :
    BwenProbOptCertified demoElitistProbSb tol1e10Bits := by
  native_bwen_solve_check

public theorem bwen_group_sgl_certified :
    BwenProbOptCertified demoGroupSglProbSb tol1e10Bits := by
  native_bwen_vsolv_opt

public theorem bwen_poisoned_warmstart_recovered :
    BwenVsolvCertified demoBoxEnetProbSb demoPoisonedNanAuxSb := by
  native_bwen_vsolv

public theorem bwen_poisoned_dual_warmstart_recovered :
    BwenVsolvCertified demoBoxEnetProbSb demoPoisonedDualAuxSb := by
  native_bwen_vsolv

/-- Realistic **`100×500`** (`420,864` B) LASSO solved & certified natively via x86-64 W^X JIT
(Stage-1 `probeExec bwenVerifiedSolverProc` + Stage-2 zero-copyback `runExec bwenCheckerProc`). -/
public theorem bwen_lasso_100x500_certified :
    BwenProbOptCertified demoLasso100x500ProbSb tol1e10Bits := by
  native_bwen_solve_check

/-- Realistic **`100×500`** adversarial warm-start rollback under x86-64 W^X JIT: feeds 500
poisoned `NaN`/`±1e200` coordinates to `bwenVerifiedSolverProc`, proving safe rollback via
`P_hi <= P_lo` and full certified convergence (`gap_hi ≤ 1e-10`). -/
public theorem bwen_lasso_100x500_poisoned_warmstart_recovered :
    BwenVsolvCertified demoLasso100x500ProbSb demoLasso100x500PoisonAuxSb := by
  native_bwen_vsolv

/-- Concrete attested checker output-bytes binding (`BwenCheckerOutCertified`) under x86-64
W^X JIT, tying `demoBoxEnetChkOutSb` (`[status=1, D_lo, P_hi, gap_hi, err=0, screened, n=6, p=8]`)
directly to `bwenCheckerOutProc`! -/
public theorem bwen_box_asym_enet_checker_out_certified :
    BwenCheckerOutCertified demoBoxEnetProbSb demoBoxEnetCertSb demoBoxEnetChkOutSb := by
  native_bwen_check_out

public theorem bwen_hostile_infeasible_beta_rejected : True := by
  fail_if_success
    have : BwenCheckerCertified demoBoxEnetProbSb demoHostileBoxBetaCertSb := by
      native_bwen_check
  trivial

public theorem bwen_hostile_bad_gap_rejected : True := by
  fail_if_success
    have : BwenCheckerCertified demoLassoProbSb demoHostileBadGapCertSb := by
      native_bwen_check
  trivial

public theorem bwen_hostile_corrupt_magic_rejected : True := by
  fail_if_success
    have : BwenCheckerCertified demoHostileCorruptMagicProbSb demoHostileBadGapCertSb := by
      native_bwen_check
  trivial

end

run_meta do
  auditNumOptDemo
    [``bwen_lasso_certified, ``bwen_box_asym_enet_certified,
     ``bwen_box_asym_enet_checker_out_certified,
     ``bwen_elitist_certified, ``bwen_group_sgl_certified,
     ``bwen_poisoned_warmstart_recovered, ``bwen_poisoned_dual_warmstart_recovered,
     ``bwen_lasso_100x500_certified, ``bwen_lasso_100x500_poisoned_warmstart_recovered]
    [``bwen_hostile_infeasible_beta_rejected,
     ``bwen_hostile_bad_gap_rejected,
     ``bwen_hostile_corrupt_magic_rejected,
     ``NumOptDemo.bwen_checker_empty_prob_impossible,
     ``NumOptDemo.bwen_checker_empty_cert_impossible,
     ``NumOptDemo.bwen_checker_out_empty_out_impossible,
     ``NumOptDemo.bwen_checker_corrupt_magic_impossible,
     ``NumOptDemo.bwen_checker_nan_tol_impossible,
     ``NumOptDemo.bwen_checker_infeasible_box_beta_impossible,
     ``NumOptDemo.bwen_checker_suboptimal_gap_impossible]
    (expectNativeOnX64 := true)

#print axioms bwen_lasso_certified
#print axioms bwen_box_asym_enet_certified
#print axioms bwen_elitist_certified
#print axioms bwen_group_sgl_certified
#print axioms bwen_poisoned_warmstart_recovered
#print axioms bwen_poisoned_dual_warmstart_recovered
#print axioms bwen_lasso_100x500_certified
#print axioms bwen_lasso_100x500_poisoned_warmstart_recovered
#print axioms bwen_hostile_infeasible_beta_rejected
#print axioms bwen_hostile_bad_gap_rejected
#print axioms bwen_hostile_corrupt_magic_rejected


/-! # Part II: Direct Verified Exact `ℓ₀` BnB W^X JIT Showcase (`bwenL0VerifiedSolverImg`) -/

section L0Section
open LeanQbe.T.Examples.NumOpt.Proofs.L0VerifiedSolverSpecs

/-! ## 1. Semantic Global `ℓ₀`-Optimality Predicate & `O(1)` Postcondition Bridge (`<= std3`) -/

@[expose] public section

/-- Certified global exact `ℓ₀`-optimality for a `BWN1` wire problem `probSb`, `L0` config
`cfgSb`, and concrete attested output `outSb`: `probSb` decodes to `P`, `cfgSb` decodes to `cws`
of length `3 + P.p` binding `tolBit = cws[0]` and `lam0 j = cws[3 + j]` (all finite and
non-negative), `outSb` directly decodes to certified header `ows` (`ows.length = 8`,
`ows[0] = 1#64`, `pHiBit = ows[2]`) and finite solution `betaWs`, and `β_best : RVec P.p` is
box-feasible and globally `tolBit`-optimal over EVERY `β ∈ [lo, hi]^p`. -/
def BwenL0GlobalOptCertified (probSb cfgSb outSb : SizedBytes) : Prop :=
  ∃ (pws cws ows betaWs : List (BitVec 64)) (P : UnifiedProb)
    (lam0 : RVec P.p) (tolBit pHiBit : BitVec 64),
    bytes64 pws = probSb.toList ∧
    bytes64 cws = cfgSb.toList ∧
    bytes64 ows = outSb.toList.take bwenOutHdrBytes ∧
    bytes64 betaWs = (outSb.toList.drop bwenOutHdrBytes).take (8 * P.p) ∧
    decodeProbWords pws = some P ∧
    L0ValidProb P lam0 ∧
    cws.length = 3 + P.p ∧
    cws.getD 0 0#64 = tolBit ∧
    f64IsFinite tolBit = true ∧ 0 ≤ f64ValRat tolBit ∧
    (∀ j : Fin P.p,
      f64IsFinite (cws.getD (3 + j.val) 0#64) = true ∧
      f64ValRat (cws.getD (3 + j.val) 0#64) = lam0 j) ∧
    ows.length = 8 ∧
    ows.getD 0 0#64 = 1#64 ∧
    ows.getD 2 0#64 = pHiBit ∧
    f64IsFinite pHiBit = true ∧
    betaWs.length = P.p ∧
    (∀ j : Fin P.p, f64IsFinite (betaWs.getD j.val 0#64) = true) ∧
    let β_best : RVec P.p := fun j => f64ValRat (betaWs.getD j.val 0#64)
    P.BoxFeas β_best ∧
    unifiedL0Obj P lam0 β_best ≤ f64ValRat pHiBit ∧
    ∀ β : RVec P.p, P.BoxFeas β →
      unifiedL0Obj P lam0 β_best - unifiedL0Obj P lam0 β ≤ f64ValRat tolBit

end

public theorem bwenL0GlobalOptCertified_of_post_eq {outLen : Nat}
    {in0 in1 out0 probSb cfgSb outSb : SizedBytes}
    (h0 : in0 = probSb) (h1 : in1 = cfgSb) (ho : out0 = outSb)
    (houtFit : bwenOutHdrBytes + (cfgSb.len - 24) ≤ outLen)
    (hpost : bwenL0VerifiedSolverPost outLen
      (sizedInputs #[in0, in1]) ⟨1#64, sizedOutputs #[out0]⟩) :
    BwenL0GlobalOptCertified probSb cfgSb outSb := by
  subst in0; subst in1; subst out0
  obtain ⟨_, outBs, wb', houts, htake, hwit⟩ := hpost
  obtain ⟨pws, cws, ows, betaWs, P, lam0, tolBit, pHiBit,
    hpws, hcws, hows, hbeta, hdec, hl0val, hcwsLen, htolEq, htolF, htolNN,
    hlam0Eq, howsLen, hows0, hows2, hpHiF, hbetaLen, hbetaFin, hbox, hobj, hglob⟩ :=
    hwit rfl (by simp [sizedInputs])
  simp only [sizedInputs, List.map_toArray, List.map_cons, List.map_nil,
    List.getElem_toArray, List.getElem_cons_zero, List.getElem_cons_succ] at hpws hcws
  have houtEq : outBs = outSb.toList := by
    have h1 : #[outBs] = #[outSb.toList] := by simpa [sizedOutputs] using houts.symm
    have h2 : [outBs] = [outSb.toList] := congrArg Array.toList h1
    exact (List.cons.inj h2).1
  have hcfgLen : cfgSb.len = 24 + 8 * P.p := by
    have hl := congrArg List.length hcws
    rw [bytes64_length_eq, SizedBytes.toList_length] at hl
    omega
  have hFit : bwenOutHdrBytes + 8 * P.p ≤ outLen := by omega
  have htakeHdr : outSb.toList.take bwenOutHdrBytes = wb'.take bwenOutHdrBytes := by
    rw [← houtEq, htake, List.take_take, Nat.min_eq_left (by omega)]
  have htakeBeta : (outSb.toList.drop bwenOutHdrBytes).take (8 * P.p) =
      (wb'.drop bwenOutHdrBytes).take (8 * P.p) := by
    rw [← houtEq, htake, List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
  exact ⟨pws, cws, ows, betaWs, P, lam0, tolBit, pHiBit,
    hpws, hcws, htakeHdr ▸ hows, htakeBeta ▸ hbeta, hdec, hl0val, hcwsLen, htolEq, htolF, htolNN,
    hlam0Eq, howsLen, hows0, hows2, hpHiF, hbetaLen, hbetaFin, hbox, hobj, hglob⟩

/-! ## 2. Wire Codecs, Deterministic Exact `ℓ₀` Fixtures & Attested Runner (`public meta`) -/

public meta section

/-- Exact scratch size in bytes for `bwen_l0_vsolv_solve_and_check_bytes`, matching
`bwen_l0_vsolv_work_bytes` in `bwen_l0_verified_solver.h`. -/
def bwenL0VsolvWorkBytes (n p : Nat) : Nat :=
  let stride := Cases.align8 p
  328 + 16 * p + 32 * n + (p + 3) * stride

/-- Encode the `24 + 8*p`-byte `L0` solver configuration payload `(tol, maxNodes, flags, lam0)`. -/
def encodeBwenL0CfgBytes (tol : Float) (maxNodes flags : UInt64) (lam0 : Array Float) :
    ByteArray :=
  let ba := ByteArray.emptyWithCapacity (24 + 8 * lam0.size)
  let ba := Cases.pushF64LE ba tol
  let ba := Cases.pushU64LE ba maxNodes
  let ba := Cases.pushU64LE ba flags
  Cases.pushF64ArrayLE ba lam0

/-- Correlated `16×10` exact `ℓ₀`-`ℓ₁`-`ℓ₂`-Box regression (`asym`, `ρ = 0.25`, `[-2, 2]`). -/
def demoL0BoxEnetData : Cases.BwenProbData :=
  let base := Cases.BwenProbData.build 16 10 505 0.45 3
  let lmax := base.maxXty
  { base with
    lamPos := Array.replicate 10 (0.04 * lmax)
    lamNeg := Array.replicate 10 (0.06 * lmax)
    rho := Array.replicate 10 0.25
    lo := Array.replicate 10 (-2.0)
    hi := Array.replicate 10 2.0 }

def demoL0BoxEnetProbBA : ByteArray :=
  Cases.encodeBwenProbBytes demoL0BoxEnetData

def demoL0BoxEnetCfgBA : ByteArray :=
  let lmax := demoL0BoxEnetData.maxXty
  encodeBwenL0CfgBytes 1e-8 65536 1 (Array.replicate 10 (0.12 * lmax))

/-- Correlated `16×10` non-negative exact `ℓ₀`-`ℓ₂`-Box regression (`lo = 0`, `hi = 3`). -/
def demoL0NonnegData : Cases.BwenProbData :=
  let base := Cases.BwenProbData.build 16 10 606 0.4 3
  { base with
    lamPos := Array.replicate 10 0.0
    lamNeg := Array.replicate 10 0.0
    rho := Array.replicate 10 0.25
    lo := Array.replicate 10 0.0
    hi := Array.replicate 10 3.0 }

def demoL0NonnegProbBA : ByteArray :=
  Cases.encodeBwenProbBytes demoL0NonnegData

def demoL0NonnegCfgBA : ByteArray :=
  let lmax := demoL0NonnegData.maxXty
  encodeBwenL0CfgBytes 1e-8 65536 1 (Array.replicate 10 (0.15 * lmax))

/-- Hostile config #1: negative `lam0[0] = -1.0` (must be rejected with `rc = 0`). -/
def demoL0HostileNegLam0CfgBA : ByteArray :=
  encodeBwenL0CfgBytes 1e-8 65536 1 ((Array.replicate 10 0.5).set! 0 (-1.0))

/-- Hostile config #2: `NaN` tolerance (must be rejected with `rc = 0` and is provably
unsatisfiable under `BwenL0GlobalOptCertified`). -/
def demoL0HostileNanTolCfgBA : ByteArray :=
  encodeBwenL0CfgBytes Cases.f64QNaN 65536 1 (Array.replicate 10 0.5)

/-- Hostile problem #3: corrupted `BWN1` magic header byte (must be rejected with `rc = 0`). -/
def demoL0HostileCorruptMagicProbBA : ByteArray :=
  demoL0BoxEnetProbBA.set! 0 0x00

private def natLitOfExpr? (e : Expr) : Option Nat :=
  match e.consumeMData with
  | .lit (.natVal n) => some n
  | .const ``Nat.zero _ => some 0
  | _ => none

private def evalSizedBytes (e : Expr) : MetaM (SizedBytes × ByteArray) := do
  let w ← whnf e
  let (``SizedBytes.mk, #[lenE, nE]) := w.consumeMData.getAppFnArgs
    | throwError "expected SizedBytes.mk literal, got {w}"
  let some len := natLitOfExpr? (← whnf lenE)
    | throwError "expected Nat literal for SizedBytes.len, got {lenE}"
  let some n := natLitOfExpr? (← whnf nE)
    | throwError "expected Nat literal for SizedBytes.n, got {nE}"
  let sb : SizedBytes := ⟨len, n⟩
  let ba := sb.toByteArray
  unless ba.size == len && encodeByteArray ba == n do
    throwError "invalid non-canonical SizedBytes (len={len})"
  return (sb, ba)

private def parseProbDims (probBA : ByteArray) : Nat × Nat :=
  if probBA.size < Cases.bwenWireHdrBytes then (1, 1)
  else
    let n := (Cases.readU64LE probBA 16).toNat
    let p := (Cases.readU64LE probBA 24).toNat
    if n == 0 || p == 0 || n > Cases.bwenMaxDim || p > 4096 then (1, 1)
    else (n, p)

private def mkL0VsolvProcExpr (workLen outLen : Nat) : MetaM Expr := do
  let hout ← mkDecideProof (← mkAppM ``LE.le #[mkNatLit outLen, mkNatLit workLen])
  return mkApp3 (mkConst ``bwenL0VerifiedSolverProc) (mkNatLit workLen) (mkNatLit outLen) hout

private def probeL0OutBA (probBA cfgBA : ByteArray) : MetaM ByteArray := do
  let (n, p) := parseProbDims probBA
  let workLen := max 368 (bwenL0VsolvWorkBytes n p)
  let outLen := Cases.bwenOutHdrBytes + 8 * p
  let procE ← mkL0VsolvProcExpr workLen outLen
  let r ← withCurrHeartbeats <|
    LeanQbe.Attest.probeExec procE #[probBA, cfgBA] #[(0, 0, outLen)]
  unless r.rc == 1 && r.outputs.size == 1 do
    throwError "probeL0OutBA: L0 BnB solver failed to certify (rc={r.rc})"
  return r.outputs[0]!

def closeL0VsolvGoal (probSbE cfgSbE : Expr) (outSbE? : Option Expr := none) : MetaM Expr := do
  let (_, probBA) ← evalSizedBytes probSbE
  let (_, cfgBA) ← evalSizedBytes cfgSbE
  let (n, p) := parseProbDims probBA
  let workLen := max 368 (bwenL0VsolvWorkBytes n p)
  let outLen := Cases.bwenOutHdrBytes + 8 * p
  let procE ← mkL0VsolvProcExpr workLen outLen
  let (res, hPost) ← withCurrHeartbeats <| LeanQbe.Attest.runExec procE #[probBA, cfgBA]
  unless res.rc == 1 && res.outputs.size == 1 do
    throwError "native_bwen_l0_vsolv: L0 BnB solver failed to certify (rc={res.rc})"
  withCurrHeartbeats do
    let parts ← Tier1.PostKit.destructNativePost hPost 2 (some 1)
    let some outSbs := parts.outSbs?
      | throwError "native_bwen_l0_vsolv: missing output SizedBytes"
    let out0E := outSbs[0]!
    let h0 := Tier1.PostKit.mkDefEqRefl (mkConst ``SizedBytes) parts.inSbs[0]! probSbE
    let h1 := Tier1.PostKit.mkDefEqRefl (mkConst ``SizedBytes) parts.inSbs[1]! cfgSbE
    let fitTy ← mkAppM ``LE.le
      #[← mkAppM ``HAdd.hAdd #[mkConst ``bwenOutHdrBytes,
          ← mkAppM ``HSub.hSub #[← mkAppM ``SizedBytes.len #[cfgSbE], mkNatLit 24]],
        mkNatLit outLen]
    let houtFit ← mkDecideProof fitTy
    match outSbE? with
    | some outSbE =>
      let ho := Tier1.PostKit.mkDefEqRefl (mkConst ``SizedBytes) out0E outSbE
      mkAppM ``bwenL0GlobalOptCertified_of_post_eq #[h0, h1, ho, houtFit, hPost]
    | none =>
      let ho ← mkEqRefl out0E
      let body ← mkAppM ``bwenL0GlobalOptCertified_of_post_eq #[h0, h1, ho, houtFit, hPost]
      mkAppM ``Exists.intro #[out0E, body]

end

/-! ## 3. Native x86-64 Attested Tactic & Materialized `SizedBytes` Fixtures -/

public section

/-- Close `BwenL0GlobalOptCertified probSb cfgSb outSb` (or `∃ outSb, ...`) natively via
`bwenL0VerifiedSolverProc`. -/
syntax "native_bwen_l0_vsolv" : tactic

end

public meta section

elab_rules : tactic
  | `(tactic| native_bwen_l0_vsolv) => withMainContext do
    let gTy ← instantiateMVars (← getMainTarget)
    match gTy with
    | .app (.app (.app (.const ``BwenL0GlobalOptCertified _) probSbE) cfgSbE) outSbE =>
      let pf ← closeL0VsolvGoal probSbE cfgSbE (some outSbE)
      withCurrHeartbeats <| closeMainGoal `native_bwen_l0_vsolv pf
    | .app (.app (.const ``Exists _) _) (.lam _ _
        (.app (.app (.app (.const ``BwenL0GlobalOptCertified _) probSbE) cfgSbE) (.bvar 0)) _) =>
      let pf ← closeL0VsolvGoal probSbE cfgSbE none
      withCurrHeartbeats <| closeMainGoal `native_bwen_l0_vsolv pf
    | _ =>
      throwError
        "native_bwen_l0_vsolv: expected `BwenL0GlobalOptCertified probSb cfgSb outSb`, got {gTy}"

end

elab "demo_l0_box_enet_prob_sb%" : term =>
  return Tier1.PostKit.mkSbLit demoL0BoxEnetProbBA
elab "demo_l0_box_enet_cfg_sb%" : term =>
  return Tier1.PostKit.mkSbLit demoL0BoxEnetCfgBA
elab "demo_l0_box_enet_out_sb%" : term => do
  return Tier1.PostKit.mkSbLit (← probeL0OutBA demoL0BoxEnetProbBA demoL0BoxEnetCfgBA)
elab "demo_l0_nonneg_prob_sb%" : term =>
  return Tier1.PostKit.mkSbLit demoL0NonnegProbBA
elab "demo_l0_nonneg_cfg_sb%" : term =>
  return Tier1.PostKit.mkSbLit demoL0NonnegCfgBA
elab "demo_l0_nonneg_out_sb%" : term => do
  return Tier1.PostKit.mkSbLit (← probeL0OutBA demoL0NonnegProbBA demoL0NonnegCfgBA)
elab "demo_l0_hostile_neg_lam0_cfg_sb%" : term =>
  return Tier1.PostKit.mkSbLit demoL0HostileNegLam0CfgBA
elab "demo_l0_hostile_nan_tol_cfg_sb%" : term =>
  return Tier1.PostKit.mkSbLit demoL0HostileNanTolCfgBA
elab "demo_l0_hostile_corrupt_magic_prob_sb%" : term =>
  return Tier1.PostKit.mkSbLit demoL0HostileCorruptMagicProbBA

run_meta do
  let workLen := max 368 (bwenL0VsolvWorkBytes 16 10)
  let outLen := Cases.bwenOutHdrBytes + 8 * 10
  let procE ← mkL0VsolvProcExpr workLen outLen
  discard <| LeanQbe.T.Native.Std3Guard.ensureStd3ClosedOfTypeIn
    default procE (mkConst ``NativeProc)

run_meta do
  let realTy ← mkAppM ``Realization
    #[mkConst ``LeanQbe.T.Amd64.Native.byteSem, mkConst ``bwenL0VerifiedSolverUnit]
  discard <| LeanQbe.T.Native.Std3Guard.ensureStd3ClosedOfTypeIn default
    (mkConst ``LeanQbe.T.Examples.NumOpt.Amd64.L0Solver.bwenL0VerifiedSolverReal) realTy

@[expose] public section

def demoL0BoxEnetProbSb : SizedBytes := demo_l0_box_enet_prob_sb%
def demoL0BoxEnetCfgSb : SizedBytes := demo_l0_box_enet_cfg_sb%
set_option maxHeartbeats 600000 in
def demoL0BoxEnetOutSb : SizedBytes := demo_l0_box_enet_out_sb%
def demoL0NonnegProbSb : SizedBytes := demo_l0_nonneg_prob_sb%
def demoL0NonnegCfgSb : SizedBytes := demo_l0_nonneg_cfg_sb%
def demoL0NonnegOutSb : SizedBytes := demo_l0_nonneg_out_sb%
def demoL0HostileNegLam0CfgSb : SizedBytes := demo_l0_hostile_neg_lam0_cfg_sb%
def demoL0HostileNanTolCfgSb : SizedBytes := demo_l0_hostile_nan_tol_cfg_sb%
def demoL0HostileCorruptMagicProbSb : SizedBytes := demo_l0_hostile_corrupt_magic_prob_sb%

end

/-! ## 4. Certified Native x86-64 Global Exact `ℓ₀`-Optimality Theorems -/

public section

set_option maxHeartbeats 600000 in
/-- Correlated `16×10` exact `ℓ₀`-`ℓ₁`-`ℓ₂`-Box regression solved and globally certified natively
via x86-64 W^X JIT execution of `bwenL0VerifiedSolverImg` (`<= std3 + 1 _native_obs`), certifying
the concrete attested output bytes `demoL0BoxEnetOutSb`! -/
public theorem l0_bnb_demo_global_opt :
    BwenL0GlobalOptCertified demoL0BoxEnetProbSb demoL0BoxEnetCfgSb demoL0BoxEnetOutSb := by
  native_bwen_l0_vsolv

/-- Correlated `16×10` non-negative exact `ℓ₀`-`ℓ₂`-Box regression solved and globally certified
natively via x86-64 W^X JIT execution of `bwenL0VerifiedSolverImg` (`<= std3 + 1 _native_obs`),
certifying the concrete attested output bytes `demoL0NonnegOutSb`! -/
public theorem l0_bnb_nonneg_global_opt :
    BwenL0GlobalOptCertified demoL0NonnegProbSb demoL0NonnegCfgSb demoL0NonnegOutSb := by
  native_bwen_l0_vsolv

/-- Negative test #1 (`0` obs axioms, `<= std3`): negative `lam0` rejected (`rc = 0`). -/
public theorem l0_bnb_hostile_bad_cfg_rejected : True := by
  fail_if_success
    have : ∃ outSb, BwenL0GlobalOptCertified demoL0BoxEnetProbSb demoL0HostileNegLam0CfgSb outSb :=
      by native_bwen_l0_vsolv
  trivial

/-- Negative test #2 (`0` obs axioms, `<= std3`): corrupted `BWN1` magic rejected (`rc = 0`). -/
public theorem l0_bnb_hostile_corrupt_magic_rejected : True := by
  fail_if_success
    have : ∃ outSb,
        BwenL0GlobalOptCertified demoL0HostileCorruptMagicProbSb demoL0BoxEnetCfgSb outSb := by
      native_bwen_l0_vsolv
  trivial

private theorem cfg_word_eq_of_bytes64 {cfgSb : SizedBytes} {cws : List (BitVec 64)}
    (hcws : bytes64 cws = cfgSb.toList) {k : Nat} (hk : k < cws.length) :
    cws.getD k 0#64 =
      BitVec.ofNat 64 (Nat.land (Nat.shiftRight cfgSb.n (64 * k)) mask64) := by
  have hmod := sizedBytes_mod_limbsVal hcws
  rw [limbsVal_eq_streamOf] at hmod
  have hget := streamOf_getD_eq cws k hk
  rw [← hmod] at hget
  have hdrop := shiftRight_mod_pow_land cfgSb.n (64 * cws.length) (64 * k) 64 (by omega)
  change Nat.land (Nat.shiftRight (cfgSb.n % 2 ^ (64 * cws.length)) (64 * k)) mask64 =
    Nat.land (Nat.shiftRight cfgSb.n (64 * k)) mask64 at hdrop
  rw [hdrop] at hget
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by rw [land_mask64]; exact Nat.mod_lt _ (by decide))]
  exact hget.symm

/-- Non-vacuity / wire-binding soundness (`0` obs axioms, `<= std3`): empty `cfgSb` is provably
unsatisfiable under `BwenL0GlobalOptCertified` for EVERY `probSb` and `outSb`. -/
public theorem l0_bnb_empty_cfg_impossible (probSb outSb : SizedBytes) :
    ¬ BwenL0GlobalOptCertified probSb ⟨0, 0⟩ outSb := by
  intro h
  obtain ⟨_, cws, _, _, P, _, _, _, _, hcws, _, _, _, _, hcwsLen, _⟩ := h
  have hlen := congrArg List.length hcws
  rw [bytes64_length_eq, SizedBytes.toList_length] at hlen
  change 8 * cws.length = 0 at hlen
  omega

/-- Non-vacuity / output-binding soundness (`0` obs axioms, `<= std3`): empty `outSb` is provably
unsatisfiable under `BwenL0GlobalOptCertified` for EVERY `probSb` and `cfgSb`. -/
public theorem l0_bnb_empty_out_impossible (probSb cfgSb : SizedBytes) :
    ¬ BwenL0GlobalOptCertified probSb cfgSb ⟨0, 0⟩ := by
  intro h
  obtain ⟨_, _, ows, _, _, _, _, _, _, _, hows, _, _, _, _, _, _, _, _, howsLen, _⟩ := h
  have hlen := congrArg List.length hows
  rw [bytes64_length_eq, List.length_take, SizedBytes.toList_length] at hlen
  change 8 * ows.length = min bwenOutHdrBytes 0 at hlen
  omega

/-- Non-vacuity / wire-binding soundness (`0` obs axioms, `<= std3`): negative `lam0[0] = -1.0`
(`demoL0HostileNegLam0CfgSb`) is provably unsatisfiable under `BwenL0GlobalOptCertified` for EVERY
`probSb` and `outSb`. -/
public theorem l0_bnb_hostile_neg_lam0_impossible (probSb outSb : SizedBytes) :
    ¬ BwenL0GlobalOptCertified probSb demoL0HostileNegLam0CfgSb outSb := by
  intro h
  obtain ⟨_, cws, _, _, P, lam0, _, _, _, hcws, _, _, _, hl0val, hcwsLen, _, _, _, hlam0Eq,
    _⟩ := h
  have hlen := congrArg List.length hcws
  rw [bytes64_length_eq, SizedBytes.toList_length] at hlen
  have hclen : cws.length = 13 := by
    have h104 : demoL0HostileNegLam0CfgSb.len = 104 := rfl
    omega
  have hp : P.p = 10 := by omega
  have hw3 : cws.getD 3 0#64 = 0xbff0000000000000#64 := by
    rw [cfg_word_eq_of_bytes64 hcws (by omega)]
    rfl
  have h0 : (0 : Nat) < P.p := by omega
  have hlam0 := (hlam0Eq ⟨0, h0⟩).2
  have hnn := (hl0val.2.2.2 ⟨0, h0⟩).2.2
  rw [show 3 + (⟨0, h0⟩ : Fin P.p).val = 3 from rfl, hw3] at hlam0
  rw [← hlam0] at hnn
  have hpos : (0 : Rat) < f64MagRat 0xbff0000000000000#64 := by
    unfold f64MagRat
    have he : f64Exp 0xbff0000000000000#64 = 1023 := rfl
    rw [he]; dsimp only
    exact Rat.mul_pos (by decide) (pow2Z_pos _)
  have hval : f64ValRat 0xbff0000000000000#64 = -f64MagRat 0xbff0000000000000#64 := by
    unfold f64ValRat
    have hs : f64Sign 0xbff0000000000000#64 = true := rfl
    rw [hs]; rfl
  rw [hval] at hnn
  have hlt : -f64MagRat 0xbff0000000000000#64 < 0 := by
    have hsum := (Rat.add_lt_add_left (c := -f64MagRat 0xbff0000000000000#64)).mpr hpos
    simpa [Rat.add_zero, Rat.neg_add_cancel] using hsum
  exact (Rat.not_le.mpr hlt) hnn

/-- Non-vacuity / wire-binding soundness (`0` obs axioms, `<= std3`): `NaN` tolerance
(`demoL0HostileNanTolCfgSb`) is provably unsatisfiable under `BwenL0GlobalOptCertified` for EVERY
`probSb` and `outSb`. -/
public theorem l0_bnb_hostile_nan_tol_impossible (probSb outSb : SizedBytes) :
    ¬ BwenL0GlobalOptCertified probSb demoL0HostileNanTolCfgSb outSb := by
  intro h
  obtain ⟨_, cws, _, _, P, _, tolBit, _, _, hcws, _, _, _, _, hcwsLen, htolEq, htolF, _⟩ := h
  have hlen := congrArg List.length hcws
  rw [bytes64_length_eq, SizedBytes.toList_length] at hlen
  have hclen : cws.length = 13 := by
    have h104 : demoL0HostileNanTolCfgSb.len = 104 := rfl
    omega
  have hw0 : cws.getD 0 0#64 = 0x7ff8000000000000#64 := by
    rw [cfg_word_eq_of_bytes64 hcws (by omega)]
    rfl
  rw [← htolEq, hw0] at htolF
  have hnan : f64IsFinite 0x7ff8000000000000#64 = false := rfl
  rw [hnan] at htolF
  cases htolF

end

/-! ## 5. Elaboration-Time Mechanism, Non-Trivial Search Tree & Strict Axiom Audit -/

open LeanQbe.T.Native.Std3Guard in
run_meta do
  let vk ← LeanQbe.Attest.isVerifiedKernelMode
  let isNatObs (n : Name) : Bool :=
    (n.toString.splitOn "_native_obs").length > 1 &&
    (n.toString.splitOn "_native_obs_unpinned").length == 1
  let isIntObs (n : Name) : Bool := (n.toString.splitOn "_interp_obs").length > 1
  let isObs (n : Name) : Bool := isNatObs n || isIntObs n

  let workLen := bwenL0VsolvWorkBytes 16 10
  let outLen := Cases.bwenOutHdrBytes + 8 * 10
  let procE ← mkL0VsolvProcExpr workLen outLen
  let rDemo ← LeanQbe.Attest.probeExec procE #[demoL0BoxEnetProbBA, demoL0BoxEnetCfgBA]
    #[(0, 0, outLen)]
  unless rDemo.rc == 1 && rDemo.outputs.size == 1 do
    throwError "NativeNumOptX64/L0 audit: demo probe failed (rc={rDemo.rc})"
  let outBA := rDemo.outputs[0]!
  let nodes := Cases.readU64LE outBA 40
  let minDLo := Cases.readF64LE outBA 8
  let bestPHi := Cases.readF64LE outBA 16
  let maxGap := Cases.readF64LE outBA 24
  unless nodes > 1 do
    throwError "NativeNumOptX64/L0 audit: expected non-trivial BnB tree (nodes > 1), got {nodes}"
  if LeanQbe.Native.hostArch? == some .x86_64 then
    unless rDemo.mechanism == .native .x86_64 do
      throwError "expected .native .x86_64 on x86-64 host, got {repr rDemo.mechanism}"
    let imgs ← LeanQbe.Attest.loadedImages
    unless imgs == 3 do
      throwError "expected 3 shared W^X images (+bwenL0VerifiedSolverImg), got {imgs}"

  let posThms := [``l0_bnb_demo_global_opt, ``l0_bnb_nonneg_global_opt]
  for thm in posThms do
    let axs ← collectAxioms thm
    if vk then
      unless (axs.filter isObs).isEmpty do
        throwError "{thm}: expected 0 obs axioms (<= std3), got {axs}"
      for ax in axs do
        unless allowedStd3Axioms.contains ax do throwError "{thm}: unexpected axiom {ax}"
    else
      let natObs := axs.filter isNatObs
      unless natObs.size == 1 && !axs.any isIntObs do
        throwError "{thm}: expected exactly 1 _native_obs axiom, got {axs}"
      for ax in axs do
        unless isNatObs ax || allowedStd3Axioms.contains ax do
          throwError "{thm}: unexpected axiom {ax}"
  let rejThms := [``l0_bnb_hostile_bad_cfg_rejected, ``l0_bnb_hostile_corrupt_magic_rejected,
    ``l0_bnb_empty_cfg_impossible, ``l0_bnb_empty_out_impossible,
    ``l0_bnb_hostile_neg_lam0_impossible, ``l0_bnb_hostile_nan_tol_impossible]
  for thm in rejThms do
    let axs ← collectAxioms thm
    for ax in axs do
      unless allowedStd3Axioms.contains ax do
        throwError "{thm}: unexpected axiom {ax}"

  IO.println ("NativeNumOptX64/L0 (mechanism=" ++ s!"{repr rDemo.mechanism}" ++
    s!", nodes={nodes}, min_D_lo={minDLo}, best_P_hi={bestPHi}, max_gap={maxGap}) -> PASS")

#print axioms l0_bnb_demo_global_opt
#print axioms l0_bnb_nonneg_global_opt
#print axioms l0_bnb_hostile_bad_cfg_rejected
#print axioms l0_bnb_hostile_corrupt_magic_rejected


end L0Section

/-! # Part III: Exact `ℓ₀`-Card / Path / Best-`M` Rashomon Showcase (`bwenL0CardSolverImg`) -/

section L0CardSection
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.MathHelpers

/-! ## 1. Semantic Certified Predicates & `O(1)` Postcondition Bridges (`<= std3`) -/

@[expose] public section

/-- Extract 64-bit little-endian word `k` from a `SizedBytes` payload as a `Nat`. -/
def sbWord64 (sb : SizedBytes) (k : Nat) : Nat :=
  Nat.land (Nat.shiftRight sb.n (64 * k)) mask64

/-- Extract `poolM = ((flags >>> 8) &&& 255)` from an `L0Card` config `SizedBytes`. -/
def sbPoolM (cfgSb : SizedBytes) : Nat :=
  Nat.land (Nat.shiftRight (sbWord64 cfgSb 2) 8) 255

/-- Certified Extension 1 (`M = 1`) & Extension 3 (Best-`M` Rashomon) optimality + completeness
for `BWN1` wire problem `probSb`, `L0Card` config `cfgSb`, and concrete attested output `outSb`
(ALL wire bindings preserved directly on `outSb.toList`, `1 ≤ poolLen`, finite `ows[1..3]`). -/
def BwenL0CardCertified (probSb cfgSb outSb : SizedBytes) : Prop :=
  ∃ (pws cws ows pHiWs pBetaWs : List (BitVec 64))
    (P : UnifiedProb) (lam0 : RVec P.p)
    (tolBit maxNodesBit flagsBit kBit : BitVec 64) (poolLen poolM : Nat),
    bytes64 pws = probSb.toList ∧
    bytes64 cws = cfgSb.toList ∧
    bytes64 ows = outSb.toList.take bwenOutHdrBytes ∧
    bytes64 pHiWs = (outSb.toList.drop bwenOutHdrBytes).take (8 * poolM) ∧
    bytes64 pBetaWs = (outSb.toList.drop (bwenOutHdrBytes + 8 * poolM)).take (8 * (poolM * P.p)) ∧
    decodeProbWords pws = some P ∧
    L0CardValidProb P lam0 ∧
    cws.getD 0 0#64 = tolBit ∧ cws.getD 1 0#64 = maxNodesBit ∧
    cws.getD 2 0#64 = flagsBit ∧ cws.getD 3 0#64 = kBit ∧
    f64IsFinite tolBit = true ∧ 0 ≤ f64ValRat tolBit ∧
    (flagsBit &&& 8#64) = 0#64 ∧
    poolM = ((flagsBit >>> 8) &&& 255#64).toNat ∧
    1 ≤ poolM ∧ poolM ≤ l0CardMaxM ∧ kBit.toNat ≤ P.p ∧
    (if (flagsBit &&& 4#64) == 0#64 then
       cws.length = 4 + P.p
     else
       ∃ warmCnt : Nat,
         cws.getD (4 + P.p) 0#64 = BitVec.ofNat 64 warmCnt ∧
         warmCnt ≤ poolM ∧ cws.length = 5 + P.p + warmCnt * P.p) ∧
    (∀ j : Fin P.p,
      f64IsFinite (cws.getD (4 + j.val) 0#64) = true ∧
      f64ValRat (cws.getD (4 + j.val) 0#64) = lam0 j) ∧
    ows.length = 8 ∧ ows.getD 0 0#64 = 1#64 ∧
    f64IsFinite (ows.getD 1 0#64) = true ∧
    f64IsFinite (ows.getD 2 0#64) = true ∧
    f64IsFinite (ows.getD 3 0#64) = true ∧
    ows.getD 6 0#64 = BitVec.ofNat 64 poolLen ∧
    ows.getD 7 0#64 = BitVec.ofNat 64 poolM ∧
    pHiWs.length = poolM ∧ pBetaWs.length = poolM * P.p ∧
    1 ≤ poolLen ∧ poolLen ≤ poolM ∧ PoolWordsFinite P.p poolLen pHiWs pBetaWs ∧
    let mode := decodeCardMode flagsBit kBit.toNat
    let pool := decodePool P.p pHiWs pBetaWs poolLen
    UnifiedTopMPoolValid P lam0 mode poolM pool ∧
    (∀ β : RVec P.p, P.BoxFeas β → CardFeas mode β →
      (∀ a : Nat, a < pool.len → ¬ suppEq β (pool.beta a)) →
      pool.len = poolM ∧ 0 < poolM ∧
        pool.pHi (poolM - 1) - unifiedL0Obj P lam0 β ≤ f64ValRat tolBit ∧
        unifiedL0Obj P lam0 (pool.beta (poolM - 1)) - unifiedL0Obj P lam0 β ≤ f64ValRat tolBit) ∧
    (∀ a : Nat, a < pool.len → ∀ β : RVec P.p, P.BoxFeas β → CardFeas mode β →
      suppEq β (pool.beta a) →
      pool.pHi a - unifiedL0Obj P lam0 β ≤ f64ValRat tolBit ∧
        unifiedL0Obj P lam0 (pool.beta a) - unifiedL0Obj P lam0 β ≤ f64ValRat tolBit) ∧
    (∀ f : Fin poolM → RVec P.p,
      (∀ i : Fin poolM, P.BoxFeas (f i) ∧ CardFeas mode (f i)) →
      (∀ i j : Fin poolM, i ≠ j → ¬ suppEq (f i) (f j)) →
      pool.len = poolM)

/-- Certified Extension 2 Globally-Optimal Cardinality-Capped Path (`‖β‖₀ ≤ q`, `q = 1..Q`)
optimality & pairwise `tol`-monotonicity for `BWN1` wire problem `probSb`, path config `cfgSb`,
and concrete attested output `outSb` (ALL wire bindings preserved directly on `outSb.toList`). -/
def BwenL0CardPathCertified (probSb cfgSb outSb : SizedBytes) : Prop :=
  ∃ (pws cws ows pHiWs pBetaWs : List (BitVec 64))
    (P : UnifiedProb) (lam0 : RVec P.p)
    (tolBit maxNodesBit flagsBit qBit : BitVec 64) (Q : Nat),
    bytes64 pws = probSb.toList ∧
    bytes64 cws = cfgSb.toList ∧
    bytes64 ows = outSb.toList.take bwenOutHdrBytes ∧
    bytes64 pHiWs = (outSb.toList.drop bwenOutHdrBytes).take (8 * Q) ∧
    bytes64 pBetaWs = (outSb.toList.drop (bwenOutHdrBytes + 8 * Q)).take (8 * (Q * P.p)) ∧
    decodeProbWords pws = some P ∧
    L0CardValidProb P lam0 ∧
    cws.length = 4 + P.p ∧
    cws.getD 0 0#64 = tolBit ∧ cws.getD 1 0#64 = maxNodesBit ∧
    cws.getD 2 0#64 = flagsBit ∧ cws.getD 3 0#64 = qBit ∧
    f64IsFinite tolBit = true ∧ 0 ≤ f64ValRat tolBit ∧
    (flagsBit &&& 13#64) = 8#64 ∧ ((flagsBit >>> 8) &&& 255#64) = 1#64 ∧
    Q = qBit.toNat ∧ 1 ≤ Q ∧ Q ≤ P.p ∧
    (∀ j : Fin P.p,
      f64IsFinite (cws.getD (4 + j.val) 0#64) = true ∧
      f64ValRat (cws.getD (4 + j.val) 0#64) = lam0 j) ∧
    ows.length = 8 ∧ ows.getD 0 0#64 = 1#64 ∧ ows.getD 1 0#64 = qBit ∧
    ows.getD 6 0#64 = BitVec.ofNat 64 P.n ∧ ows.getD 7 0#64 = BitVec.ofNat 64 P.p ∧
    pHiWs.length = Q ∧ pBetaWs.length = Q * P.p ∧ PoolWordsFinite P.p Q pHiWs pBetaWs ∧
    let pathPHi : Nat → Rat := fun q => f64ValRat (pHiWs.getD (q - 1) 0#64)
    let pathBeta : Nat → RVec P.p := fun q j =>
      f64ValRat (pBetaWs.getD ((q - 1) * P.p + j.val) 0#64)
    UnifiedL0CardPathCertified P lam0 Q (f64ValRat tolBit) pathPHi pathBeta ∧
    (∀ q₁ q₂ : Nat, 1 ≤ q₁ → q₁ ≤ q₂ → q₂ ≤ Q →
      unifiedL0Obj P lam0 (pathBeta q₂) ≤ unifiedL0Obj P lam0 (pathBeta q₁) + f64ValRat tolBit)

end

private theorem sbWord64_lt (sb : SizedBytes) (k : Nat) : sbWord64 sb k < 2 ^ 64 := by
  unfold sbWord64
  rw [land_mask64]
  exact Nat.mod_lt _ (by decide)

private theorem sb_word_eq_of_bytes64 {sb : SizedBytes} {ws : List (BitVec 64)}
    (hws : bytes64 ws = sb.toList) {k : Nat} (hk : k < ws.length) :
    ws.getD k 0#64 = BitVec.ofNat 64 (sbWord64 sb k) := by
  have hmod := sizedBytes_mod_limbsVal hws
  rw [limbsVal_eq_streamOf] at hmod
  have hget := streamOf_getD_eq ws k hk
  rw [← hmod] at hget
  have hdrop := shiftRight_mod_pow_land sb.n (64 * ws.length) (64 * k) 64 (by omega)
  change Nat.land (Nat.shiftRight (sb.n % 2 ^ (64 * ws.length)) (64 * k)) mask64 =
    Nat.land (Nat.shiftRight sb.n (64 * k)) mask64 at hdrop
  rw [hdrop] at hget
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (sbWord64_lt sb k)]
  exact hget.symm

private theorem decodeProbWords_p_eq {pws : List (BitVec 64)} {P : UnifiedProb}
    (h : decodeProbWords pws = some P) :
    8 ≤ pws.length ∧ (pws.getD 3 0#64).toNat = P.p := by
  unfold decodeProbWords buildUnifiedProbFromValidated at h
  split at h
  · cases h
  · dsimp only at h
    split at h
    · rename_i hge hhdr
      split at h
      · injection h with hP; subst hP; exact ⟨by omega, rfl⟩
      · cases h
    · cases h

public theorem bwenL0CardCertified_of_post_eq {outLen : Nat}
    {in0 in1 out0 probSb cfgSb outSb : SizedBytes}
    (h0 : in0 = probSb) (h1 : in1 = cfgSb) (ho : out0 = outSb)
    (houtFit : bwenOutHdrBytes + 8 * sbPoolM cfgSb +
      8 * (sbPoolM cfgSb * sbWord64 probSb 3) ≤ outLen)
    (hpost : bwenL0CardSolverPost outLen
      (sizedInputs #[in0, in1]) ⟨1#64, sizedOutputs #[out0]⟩) :
    BwenL0CardCertified probSb cfgSb outSb := by
  subst in0; subst in1; subst out0
  obtain ⟨_, outBs, wb', houts, htake, hwit⟩ := hpost
  obtain ⟨pws, cws, ows, pHiWs, pBetaWs, P, lam0, tolBit, maxNodesBit, flagsBit, kBit,
    poolLen, poolM, hpws, hcws, hows, hpHi, hpBeta, hdec, hl0val, hc0, hc1, hc2, hc3,
    htolF, htolNN, hf8, hMdef, hM1, hMM, hKLe, hWarm, hlam, howsL, hows0, hows1F, hows2F, hows3F,
    hows6, hows7, hpHiL, hpBetaL, hlen1, hlenLe, hFin, hInv⟩ := hwit rfl (by simp [sizedInputs])
  simp only [sizedInputs, List.map_toArray, List.map_cons, List.map_nil,
    List.getElem_toArray, List.getElem_cons_zero, List.getElem_cons_succ] at hpws hcws
  have houtEq : outBs = outSb.toList := by
    have h1 : #[outBs] = #[outSb.toList] := by simpa [sizedOutputs] using houts.symm
    exact (List.cons.inj (congrArg Array.toList h1)).1
  have ⟨hpLen8, hpWord⟩ := decodeProbWords_p_eq hdec
  have hpSbEq : sbWord64 probSb 3 = P.p := by
    have hw3 := sb_word_eq_of_bytes64 hpws (k := 3) (by omega)
    rw [hw3, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (sbWord64_lt probSb 3)] at hpWord
    exact hpWord
  have hcwsGe4 : 4 ≤ cws.length := by
    split at hWarm
    · omega
    · rcases hWarm with ⟨_, _, _, hcl⟩; omega
  have hPoolMEq : sbPoolM cfgSb = poolM := by
    have hw2 := sb_word_eq_of_bytes64 hcws (k := 2) (by omega)
    rw [hMdef, ← hc2, hw2]
    unfold sbPoolM
    rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (sbWord64_lt cfgSb 2)]
    rfl
  have hFit : bwenOutHdrBytes + 8 * poolM + 8 * (poolM * P.p) ≤ outLen := by
    rw [← hPoolMEq, ← hpSbEq]; exact houtFit
  have htakeHdr : outSb.toList.take bwenOutHdrBytes = wb'.take bwenOutHdrBytes := by
    rw [← houtEq, htake, List.take_take, Nat.min_eq_left (by omega)]
  have htakePHi : (outSb.toList.drop bwenOutHdrBytes).take (8 * poolM) =
      (wb'.drop bwenOutHdrBytes).take (8 * poolM) := by
    rw [← houtEq, htake, List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
  have htakePBeta : (outSb.toList.drop (bwenOutHdrBytes + 8 * poolM)).take (8 * (poolM * P.p)) =
      (wb'.drop (bwenOutHdrBytes + 8 * poolM)).take (8 * (poolM * P.p)) := by
    rw [← houtEq, htake, List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
  have hRash := unifiedL0_topm_stack_empty_rashomon_opt hInv
  exact ⟨pws, cws, ows, pHiWs, pBetaWs, P, lam0, tolBit, maxNodesBit, flagsBit, kBit,
    poolLen, poolM, hpws, hcws, htakeHdr ▸ hows, htakePHi ▸ hpHi, htakePBeta ▸ hpBeta,
    hdec, hl0val, hc0, hc1, hc2, hc3, htolF, htolNN, hf8, hMdef, hM1, hMM, hKLe, hWarm, hlam,
    howsL, hows0, hows1F, hows2F, hows3F, hows6, hows7, hpHiL, hpBetaL, hlen1, hlenLe, hFin,
    hRash.1, hRash.2.1, hRash.2.2.1, hRash.2.2.2⟩

public theorem bwenL0CardPathCertified_of_post_eq {outLen : Nat}
    {in0 in1 out0 probSb cfgSb outSb : SizedBytes}
    (h0 : in0 = probSb) (h1 : in1 = cfgSb) (ho : out0 = outSb)
    (houtFit : bwenOutHdrBytes + 8 * sbWord64 cfgSb 3 +
      8 * (sbWord64 cfgSb 3 * ((cfgSb.len - 32) / 8)) ≤ outLen)
    (hpost : bwenL0CardPathPost outLen
      (sizedInputs #[in0, in1]) ⟨1#64, sizedOutputs #[out0]⟩) :
    BwenL0CardPathCertified probSb cfgSb outSb := by
  subst in0; subst in1; subst out0
  obtain ⟨_, outBs, wb', houts, htake, hwit⟩ := hpost
  obtain ⟨pws, cws, ows, pHiWs, pBetaWs, P, lam0, tolBit, maxNodesBit, flagsBit, qBit, Q,
    hpws, hcws, hows, hpHi, hpBeta, hdec, hl0val, hcwsL, hc0, hc1, hc2, hc3,
    htolF, htolNN, hf13, hfM, hQeq, hQ1, hQle, hlam, howsL, hows0, hows1, hows6, hows7,
    hpHiL, hpBetaL, hFin, hCert, hMono⟩ := hwit rfl (by simp [sizedInputs])
  simp only [sizedInputs, List.map_toArray, List.map_cons, List.map_nil,
    List.getElem_toArray, List.getElem_cons_zero, List.getElem_cons_succ] at hpws hcws
  have houtEq : outBs = outSb.toList := by
    have h1 : #[outBs] = #[outSb.toList] := by simpa [sizedOutputs] using houts.symm
    exact (List.cons.inj (congrArg Array.toList h1)).1
  have hpCfgEq : (cfgSb.len - 32) / 8 = P.p := by
    have hl := congrArg List.length hcws
    rw [bytes64_length_eq, SizedBytes.toList_length] at hl
    omega
  have hQCfgEq : sbWord64 cfgSb 3 = Q := by
    have hw3 := sb_word_eq_of_bytes64 hcws (k := 3) (by omega)
    rw [hQeq, ← hc3, hw3, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (sbWord64_lt cfgSb 3)]
  have hFit : bwenOutHdrBytes + 8 * Q + 8 * (Q * P.p) ≤ outLen := by
    rw [← hQCfgEq, ← hpCfgEq]; exact houtFit
  have htakeHdr : outSb.toList.take bwenOutHdrBytes = wb'.take bwenOutHdrBytes := by
    rw [← houtEq, htake, List.take_take, Nat.min_eq_left (by omega)]
  have htakePHi : (outSb.toList.drop bwenOutHdrBytes).take (8 * Q) =
      (wb'.drop bwenOutHdrBytes).take (8 * Q) := by
    rw [← houtEq, htake, List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
  have htakePBeta : (outSb.toList.drop (bwenOutHdrBytes + 8 * Q)).take (8 * (Q * P.p)) =
      (wb'.drop (bwenOutHdrBytes + 8 * Q)).take (8 * (Q * P.p)) := by
    rw [← houtEq, htake, List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
  exact ⟨pws, cws, ows, pHiWs, pBetaWs, P, lam0, tolBit, maxNodesBit, flagsBit, qBit, Q,
    hpws, hcws, htakeHdr ▸ hows, htakePHi ▸ hpHi, htakePBeta ▸ hpBeta,
    hdec, hl0val, hcwsL, hc0, hc1, hc2, hc3, htolF, htolNN, hf13, hfM, hQeq, hQ1, hQle, hlam,
    howsL, hows0, hows1, hows6, hows7, hpHiL, hpBetaL, hFin, hCert, hMono⟩

/-! ## 2. Wire Codecs, Real EM Spectral Beer-Lambert Fixture & Attested Runners (`public meta`) -/

public meta section

/-- Exact scratch size in bytes matching `bwen_l0_card_work_bytes` in `bwen_l0_card_solver.h`. -/
def bwenL0CardWorkBytesHost (n p slots : Nat) : Nat :=
  let stride := Cases.align8 p
  64 + slots * 8 + slots * p * 8 + 104 + 192 +
    2 * n * 8 + p * 8 + n * 8 + n * 8 + p * 8 + p * 8 + stride + (p + 2) * stride

/-- Encode the unified `L0Card` config payload `(tol, maxNodes, flags, K_or_Q, lam0, [warm])`. -/
def encodeL0CardCfgBytes (tol : Float) (maxNodes flags kOrQ : UInt64)
    (lam0 : Array Float) (warm : Option (Array (Array Float)) := none) : ByteArray := Id.run do
  let extra := match warm with | none => 0 | some ws => 8 + ws.size * lam0.size * 8
  let mut ba := ByteArray.emptyWithCapacity (32 + 8 * lam0.size + extra)
  ba := Cases.pushF64LE ba tol
  ba := Cases.pushU64LE ba maxNodes
  ba := Cases.pushU64LE ba flags
  ba := Cases.pushU64LE ba kOrQ
  ba := Cases.pushF64ArrayLE ba lam0
  match warm with
  | none => return ba
  | some ws =>
    ba := Cases.pushU64LE ba (UInt64.ofNat ws.size)
    for v in ws do
      ba := Cases.pushF64ArrayLE ba v
    return ba

/-- Realistic `20×10` EM Spectral Beer-Lambert Unmixing problem (10 Voigt-like Lorentzian+Gaussian
chromophore peaks across 20 wavelength channels, 3 true chromophores `#1, #4, #8`, non-negative
concentrations `β ∈ [0, 5]`, matching `make_beers_law_spectral_prob` in
`test_l0_card_verified.cpp`). -/
def demoBeersLawData : Cases.BwenProbData := Id.run do
  let n := 20
  let p := 10
  let centers : Array Float := #[1.5, 3.2, 5.0, 6.8, 8.6, 10.5, 12.2, 14.0, 15.9, 17.8]
  let widths  : Array Float := #[1.4, 1.5, 1.3, 1.6, 1.4, 1.5, 1.4, 1.6, 1.3, 1.5]
  let mut X := Array.replicate (n * p) 0.0
  for j in [0 : p] do
    for i in [0 : n] do
      let d := (Float.ofNat i - centers[j]!) / widths[j]!
      let a := 0.65 / (1.0 + d * d) + 0.35 * Float.exp (-0.5 * d * d)
      X := X.set! (j * n + i) a
  let cTrue : Array Float := #[0.0, 1.25, 0.0, 0.0, 0.90, 0.0, 0.0, 0.0, 1.10, 0.0]
  let mut rng : Cases.SplitMix64 := { state := 20260717 }
  let mut y := Array.replicate n 0.0
  for i in [0 : n] do
    let mut s := 0.0
    for j in [0 : p] do
      s := s + X[j * n + i]! * cTrue[j]!
    let (z, rng') := rng.normal
    rng := rng'
    let yi := s + 0.03 * z
    y := y.set! i (if yi < 0.0 then 0.0 else yi)
  return {
    n := n, p := p, X := X, y := y,
    lamPos := Array.replicate p 0.01,
    lamNeg := Array.replicate p 0.01,
    rho := Array.replicate p 0.05,
    lo := Array.replicate p 0.0,
    hi := Array.replicate p 5.0
  }

def demoBeersLawProbBA : ByteArray :=
  Cases.encodeBwenProbBytes demoBeersLawData

/-- Ext 1: Pure Best Subset Selection (`lam0 = 0`, `‖β‖₀ ≤ 3`, `M = 1`, `leaf_iters = 512`). -/
def demoBeersBssAtMost3CfgBA : ByteArray :=
  encodeL0CardCfgBytes 1e-7 200000 (((1 : UInt64) <<< 8) ||| ((512 : UInt64) <<< 16)) 3
    (Array.replicate 10 0.0)

/-- Ext 1: Exact Cardinality (`lam0 = 0`, `‖β‖₀ = 3`, `M = 1`, `leaf_iters = 512`). -/
def demoBeersExact3CfgBA : ByteArray :=
  encodeL0CardCfgBytes 1e-7 200000
    ((1 : UInt64) ||| ((1 : UInt64) <<< 8) ||| ((512 : UInt64) <<< 16)) 3 (Array.replicate 10 0.0)

/-- Ext 2: Globally-Optimal Cardinality-Capped Path (`‖β‖₀ ≤ q`, `q = 1..4`, `lam0 = 0`, `M = 1`,
`PATH_MODE` bit 3 = `8`, `leaf_iters = 512`). -/
def demoBeersPathQ4CfgBA : ByteArray :=
  encodeL0CardCfgBytes 1e-7 200000
    ((8 : UInt64) ||| ((1 : UInt64) <<< 8) ||| ((512 : UInt64) <<< 16)) 4
    (Array.replicate 10 0.0)

/-- Ext 3: Best-5 Rashomon Pool (`‖β‖₀ = 3`, `M = 5`, `lam0 = 0`) with a **poisoned** untrusted
Stage-1 warm-pool (`NaN`, out-of-box `999999.0`, wrong-cardinality dense, 1 feasible seed). -/
def demoBeersTop5RashomonCfgBA : ByteArray :=
  let wNan := (Array.replicate 10 0.0).set! 0 Cases.f64QNaN
  let wOob := (Array.replicate 10 0.0).set! 0 999999.0
  let wDense := Array.replicate 10 0.1
  let wSeed := (((Array.replicate 10 0.0).set! 0 0.25).set! 1 0.25).set! 2 0.25
  encodeL0CardCfgBytes 1e-7 200000
    ((1 : UInt64) ||| (4 : UInt64) ||| ((5 : UInt64) <<< 8) ||| ((512 : UInt64) <<< 16)) 3
    (Array.replicate 10 0.0) (some #[wNan, wOob, wDense, wSeed])

/-- Hostile #1: `K = 11 > p = 10` (must be rejected with `rc = 0`). -/
def demoCardHostileKGtPCfgBA : ByteArray :=
  encodeL0CardCfgBytes 1e-7 65536 ((1 : UInt64) <<< 8) 11 (Array.replicate 10 0.0)

/-- Hostile #2: `pool_M = 0` (must be rejected with `rc = 0` and provably impossible). -/
def demoCardHostileM0CfgBA : ByteArray :=
  encodeL0CardCfgBytes 1e-7 65536 0 3 (Array.replicate 10 0.0)

/-- Hostile #3: negative `lam0[0] = -1.0` (must be rejected with `rc = 0`). -/
def demoCardHostileNegLam0CfgBA : ByteArray :=
  encodeL0CardCfgBytes 1e-7 65536 ((1 : UInt64) <<< 8) 3 ((Array.replicate 10 0.0).set! 0 (-1.0))

/-- Hostile #4: `NaN` tolerance (must be rejected with `rc = 0` and provably impossible). -/
def demoCardHostileNanTolCfgBA : ByteArray :=
  encodeL0CardCfgBytes Cases.f64QNaN 65536 ((1 : UInt64) <<< 8) 3 (Array.replicate 10 0.0)

/-- Hostile #5: corrupted `BWN1` magic byte (must be rejected with `rc = 0`). -/
def demoCardHostileCorruptMagicProbBA : ByteArray :=
  demoBeersLawProbBA.set! 0 0x00

private def parseCfgSlots (cfgBA : ByteArray) (isPath : Bool) : Nat :=
  if cfgBA.size < 32 then 1
  else if isPath then
    let q := (Cases.readU64LE cfgBA 24).toNat
    if q == 0 || q > 4096 then 1 else q
  else
    let flags := Cases.readU64LE cfgBA 16
    let m := ((flags >>> 8) &&& 255).toNat
    if m == 0 || m > 64 then 1 else m

private def mkCardProcExpr (procName : Name) (workLen outLen : Nat) : MetaM Expr := do
  let hout ← mkDecideProof (← mkAppM ``LE.le #[mkNatLit outLen, mkNatLit workLen])
  return mkApp3 (mkConst procName) (mkNatLit workLen) (mkNatLit outLen) hout

private def probeCardOutBA (procName : Name) (probBA cfgBA : ByteArray) (isPath : Bool) :
    MetaM ByteArray := do
  let (n, p) := parseProbDims probBA
  let slots := parseCfgSlots cfgBA isPath
  let workLen := max 512 (bwenL0CardWorkBytesHost n p slots)
  let outLen := Cases.bwenOutHdrBytes + 8 * slots + 8 * slots * p
  let procE ← mkCardProcExpr procName workLen outLen
  let r ← withCurrHeartbeats <|
    LeanQbe.Attest.probeExec procE #[probBA, cfgBA] #[(0, 0, outLen)]
  unless r.rc == 1 && r.outputs.size == 1 do
    throwError "probeCardOutBA: L0Card solver failed to certify (rc={r.rc})"
  return r.outputs[0]!

def closeL0CardGoal (probSbE cfgSbE : Expr) (outSbE? : Option Expr := none) : MetaM Expr := do
  let (_, probBA) ← evalSizedBytes probSbE
  let (_, cfgBA) ← evalSizedBytes cfgSbE
  let (n, p) := parseProbDims probBA
  let m := parseCfgSlots cfgBA false
  let workLen := max 512 (bwenL0CardWorkBytesHost n p m)
  let outLen := Cases.bwenOutHdrBytes + 8 * m + 8 * m * p
  let procE ← mkCardProcExpr ``bwenL0CardSolverProc workLen outLen
  let (res, hPost) ← withCurrHeartbeats <| LeanQbe.Attest.runExec procE #[probBA, cfgBA]
  unless res.rc == 1 && res.outputs.size == 1 do
    throwError "native_bwen_l0_card: L0Card solver failed to certify (rc={res.rc})"
  withCurrHeartbeats do
    let parts ← Tier1.PostKit.destructNativePost hPost 2 (some 1)
    let some outSbs := parts.outSbs?
      | throwError "native_bwen_l0_card: missing output SizedBytes"
    let out0E := outSbs[0]!
    let h0 := Tier1.PostKit.mkDefEqRefl (mkConst ``SizedBytes) parts.inSbs[0]! probSbE
    let h1 := Tier1.PostKit.mkDefEqRefl (mkConst ``SizedBytes) parts.inSbs[1]! cfgSbE
    let poolME ← mkAppM ``sbPoolM #[cfgSbE]
    let probPE ← mkAppM ``sbWord64 #[probSbE, mkNatLit 3]
    let fitLhs ← mkAppM ``HAdd.hAdd
      #[← mkAppM ``HAdd.hAdd #[mkConst ``bwenOutHdrBytes,
          ← mkAppM ``HMul.hMul #[mkNatLit 8, poolME]],
        ← mkAppM ``HMul.hMul #[mkNatLit 8, ← mkAppM ``HMul.hMul #[poolME, probPE]]]
    let houtFit ← mkDecideProof (← mkAppM ``LE.le #[fitLhs, mkNatLit outLen])
    match outSbE? with
    | some outSbE =>
      let ho := Tier1.PostKit.mkDefEqRefl (mkConst ``SizedBytes) out0E outSbE
      mkAppM ``bwenL0CardCertified_of_post_eq #[h0, h1, ho, houtFit, hPost]
    | none =>
      let ho ← mkEqRefl out0E
      let body ← mkAppM ``bwenL0CardCertified_of_post_eq #[h0, h1, ho, houtFit, hPost]
      mkAppM ``Exists.intro #[out0E, body]

def closeL0CardPathGoal (probSbE cfgSbE : Expr) (outSbE? : Option Expr := none) : MetaM Expr := do
  let (_, probBA) ← evalSizedBytes probSbE
  let (_, cfgBA) ← evalSizedBytes cfgSbE
  let (n, p) := parseProbDims probBA
  let q := parseCfgSlots cfgBA true
  let workLen := max 512 (bwenL0CardWorkBytesHost n p q)
  let outLen := Cases.bwenOutHdrBytes + 8 * q + 8 * q * p
  let procE ← mkCardProcExpr ``bwenL0CardPathProc workLen outLen
  let (res, hPost) ← withCurrHeartbeats <| LeanQbe.Attest.runExec procE #[probBA, cfgBA]
  unless res.rc == 1 && res.outputs.size == 1 do
    throwError "native_bwen_l0_card_path: L0Card path solver failed to certify (rc={res.rc})"
  withCurrHeartbeats do
    let parts ← Tier1.PostKit.destructNativePost hPost 2 (some 1)
    let some outSbs := parts.outSbs?
      | throwError "native_bwen_l0_card_path: missing output SizedBytes"
    let out0E := outSbs[0]!
    let h0 := Tier1.PostKit.mkDefEqRefl (mkConst ``SizedBytes) parts.inSbs[0]! probSbE
    let h1 := Tier1.PostKit.mkDefEqRefl (mkConst ``SizedBytes) parts.inSbs[1]! cfgSbE
    let qE ← mkAppM ``sbWord64 #[cfgSbE, mkNatLit 3]
    let pE ← mkAppM ``HDiv.hDiv
      #[← mkAppM ``HSub.hSub #[← mkAppM ``SizedBytes.len #[cfgSbE], mkNatLit 32], mkNatLit 8]
    let fitLhs ← mkAppM ``HAdd.hAdd
      #[← mkAppM ``HAdd.hAdd #[mkConst ``bwenOutHdrBytes,
          ← mkAppM ``HMul.hMul #[mkNatLit 8, qE]],
        ← mkAppM ``HMul.hMul #[mkNatLit 8, ← mkAppM ``HMul.hMul #[qE, pE]]]
    let houtFit ← mkDecideProof (← mkAppM ``LE.le #[fitLhs, mkNatLit outLen])
    match outSbE? with
    | some outSbE =>
      let ho := Tier1.PostKit.mkDefEqRefl (mkConst ``SizedBytes) out0E outSbE
      mkAppM ``bwenL0CardPathCertified_of_post_eq #[h0, h1, ho, houtFit, hPost]
    | none =>
      let ho ← mkEqRefl out0E
      let body ← mkAppM ``bwenL0CardPathCertified_of_post_eq #[h0, h1, ho, houtFit, hPost]
      mkAppM ``Exists.intro #[out0E, body]

end

/-! ## 3. Native x86-64 Attested Tactics & Materialized `SizedBytes` Fixtures -/

public section

syntax "native_bwen_l0_card" : tactic
syntax "native_bwen_l0_card_path" : tactic

end

public meta section

elab_rules : tactic
  | `(tactic| native_bwen_l0_card) => withMainContext do
    let gTy ← instantiateMVars (← getMainTarget)
    match gTy with
    | .app (.app (.app (.const ``BwenL0CardCertified _) probSbE) cfgSbE) outSbE =>
      let pf ← closeL0CardGoal probSbE cfgSbE (some outSbE)
      withCurrHeartbeats <| closeMainGoal `native_bwen_l0_card pf
    | .app (.app (.const ``Exists _) _) (.lam _ _
        (.app (.app (.app (.const ``BwenL0CardCertified _) probSbE) cfgSbE) (.bvar 0)) _) =>
      let pf ← closeL0CardGoal probSbE cfgSbE none
      withCurrHeartbeats <| closeMainGoal `native_bwen_l0_card pf
    | _ =>
      throwError "native_bwen_l0_card: expected `BwenL0CardCertified probSb cfgSb outSb`, got {gTy}"
  | `(tactic| native_bwen_l0_card_path) => withMainContext do
    let gTy ← instantiateMVars (← getMainTarget)
    match gTy with
    | .app (.app (.app (.const ``BwenL0CardPathCertified _) probSbE) cfgSbE) outSbE =>
      let pf ← closeL0CardPathGoal probSbE cfgSbE (some outSbE)
      withCurrHeartbeats <| closeMainGoal `native_bwen_l0_card_path pf
    | .app (.app (.const ``Exists _) _) (.lam _ _
        (.app (.app (.app (.const ``BwenL0CardPathCertified _) probSbE) cfgSbE) (.bvar 0)) _) =>
      let pf ← closeL0CardPathGoal probSbE cfgSbE none
      withCurrHeartbeats <| closeMainGoal `native_bwen_l0_card_path pf
    | _ =>
      throwError
        "native_bwen_l0_card_path: expected `BwenL0CardPathCertified probSb cfgSb outSb`, got {gTy}"

end

elab "demo_beers_law_prob_sb%" : term =>
  return Tier1.PostKit.mkSbLit demoBeersLawProbBA
elab "demo_beers_bss_atMost3_cfg_sb%" : term =>
  return Tier1.PostKit.mkSbLit demoBeersBssAtMost3CfgBA
elab "demo_beers_bss_atMost3_out_sb%" : term => do
  return Tier1.PostKit.mkSbLit
    (← probeCardOutBA ``bwenL0CardSolverProc demoBeersLawProbBA demoBeersBssAtMost3CfgBA false)
elab "demo_beers_exact3_cfg_sb%" : term =>
  return Tier1.PostKit.mkSbLit demoBeersExact3CfgBA
elab "demo_beers_exact3_out_sb%" : term => do
  return Tier1.PostKit.mkSbLit
    (← probeCardOutBA ``bwenL0CardSolverProc demoBeersLawProbBA demoBeersExact3CfgBA false)
elab "demo_beers_path_q4_cfg_sb%" : term =>
  return Tier1.PostKit.mkSbLit demoBeersPathQ4CfgBA
elab "demo_beers_path_q4_out_sb%" : term => do
  return Tier1.PostKit.mkSbLit
    (← probeCardOutBA ``bwenL0CardPathProc demoBeersLawProbBA demoBeersPathQ4CfgBA true)
elab "demo_beers_top5_rashomon_cfg_sb%" : term =>
  return Tier1.PostKit.mkSbLit demoBeersTop5RashomonCfgBA
elab "demo_beers_top5_rashomon_out_sb%" : term => do
  return Tier1.PostKit.mkSbLit
    (← probeCardOutBA ``bwenL0CardSolverProc demoBeersLawProbBA demoBeersTop5RashomonCfgBA false)
elab "demo_card_hostile_k_gt_p_cfg_sb%" : term =>
  return Tier1.PostKit.mkSbLit demoCardHostileKGtPCfgBA
elab "demo_card_hostile_m0_cfg_sb%" : term =>
  return Tier1.PostKit.mkSbLit demoCardHostileM0CfgBA
elab "demo_card_hostile_neg_lam0_cfg_sb%" : term =>
  return Tier1.PostKit.mkSbLit demoCardHostileNegLam0CfgBA
elab "demo_card_hostile_nan_tol_cfg_sb%" : term =>
  return Tier1.PostKit.mkSbLit demoCardHostileNanTolCfgBA
elab "demo_card_hostile_corrupt_magic_prob_sb%" : term =>
  return Tier1.PostKit.mkSbLit demoCardHostileCorruptMagicProbBA

run_meta do
  let workLen := max 512 (bwenL0CardWorkBytesHost 20 10 1)
  let outLen := Cases.bwenOutHdrBytes + 8 + 80
  let procE ← mkCardProcExpr ``bwenL0CardSolverProc workLen outLen
  discard <| LeanQbe.T.Native.Std3Guard.ensureStd3ClosedOfTypeIn
    default procE (mkConst ``NativeProc)

run_meta do
  let realTy ← mkAppM ``Realization
    #[mkConst ``LeanQbe.T.Amd64.Native.byteSem, mkConst ``bwenL0CardSolverUnit]
  discard <| LeanQbe.T.Native.Std3Guard.ensureStd3ClosedOfTypeIn default
    (mkConst ``LeanQbe.T.Examples.NumOpt.Amd64.L0CardSolver.bwenL0CardSolverReal) realTy

@[expose] public section

def demoBeersLawProbSb : SizedBytes := demo_beers_law_prob_sb%
def demoBeersBssAtMost3CfgSb : SizedBytes := demo_beers_bss_atMost3_cfg_sb%
set_option maxHeartbeats 600000 in
def demoBeersBssAtMost3OutSb : SizedBytes := demo_beers_bss_atMost3_out_sb%
def demoBeersExact3CfgSb : SizedBytes := demo_beers_exact3_cfg_sb%
def demoBeersExact3OutSb : SizedBytes := demo_beers_exact3_out_sb%
def demoBeersPathQ4CfgSb : SizedBytes := demo_beers_path_q4_cfg_sb%
def demoBeersPathQ4OutSb : SizedBytes := demo_beers_path_q4_out_sb%
def demoBeersTop5RashomonCfgSb : SizedBytes := demo_beers_top5_rashomon_cfg_sb%
def demoBeersTop5RashomonOutSb : SizedBytes := demo_beers_top5_rashomon_out_sb%
def demoCardHostileKGtPCfgSb : SizedBytes := demo_card_hostile_k_gt_p_cfg_sb%
def demoCardHostileM0CfgSb : SizedBytes := demo_card_hostile_m0_cfg_sb%
def demoCardHostileNegLam0CfgSb : SizedBytes := demo_card_hostile_neg_lam0_cfg_sb%
def demoCardHostileNanTolCfgSb : SizedBytes := demo_card_hostile_nan_tol_cfg_sb%
def demoCardHostileCorruptMagicProbSb : SizedBytes := demo_card_hostile_corrupt_magic_prob_sb%

end

/-! ## 4. Certified Native x86-64 Theorems for All 3 Extensions + Hostile Rejection/Non-Vacuity -/

public section

set_option maxHeartbeats 600000 in
/-- **Extension 1 (Pure BSS `lam0 = 0`, `‖β‖₀ ≤ 3`):** Real `20×10` EM Spectral Beer-Lambert
unmixing solved and globally certified natively on x86-64 W^X JIT (`<= std3 + 1 _native_obs`),
certifying the concrete attested output bytes `demoBeersBssAtMost3OutSb`! -/
public theorem l0_card_beers_law_bss_atMost3_opt :
    BwenL0CardCertified demoBeersLawProbSb demoBeersBssAtMost3CfgSb demoBeersBssAtMost3OutSb := by
  native_bwen_l0_card

/-- **Extension 1 (Exact Cardinality `‖β‖₀ = 3`, `lam0 = 0`):** Real `20×10` EM Spectral
Beer-Lambert unmixing certified natively on x86-64 W^X JIT (`<= std3 + 1 _native_obs`), certifying
the concrete attested output bytes `demoBeersExact3OutSb`! -/
public theorem l0_card_beers_law_exact3_opt :
    BwenL0CardCertified demoBeersLawProbSb demoBeersExact3CfgSb demoBeersExact3OutSb := by
  native_bwen_l0_card

/-- **Extension 2 (Globally-Optimal Cardinality-Capped Path `‖β‖₀ ≤ q`, `q = 1..4` +
Monotonicity):** Full certified cardinality-capped path on `20×10` EM Spectral Beer-Lambert
unmixing (`<= std3 + 1 _native_obs`), certifying `demoBeersPathQ4OutSb`! -/
public theorem l0_card_beers_law_path_q1_4 :
    BwenL0CardPathCertified demoBeersLawProbSb demoBeersPathQ4CfgSb demoBeersPathQ4OutSb := by
  native_bwen_l0_card_path

/-- **Extension 3 (Best-5 Diverse Rashomon Pool with Poisoned Warm-Pool):** Single-pass certified
Top-5 pairwise-distinct Rashomon pool at `‖β‖₀ = 3` on `20×10` EM Spectral Beer-Lambert unmixing,
fed poisoned `NaN` / out-of-box / wrong-cardinality untrusted Stage-1 proposals
(`<= std3 + 1 _native_obs`), certifying `demoBeersTop5RashomonOutSb`! -/
public theorem l0_card_beers_law_top5_rashomon :
    BwenL0CardCertified demoBeersLawProbSb demoBeersTop5RashomonCfgSb
      demoBeersTop5RashomonOutSb := by
  native_bwen_l0_card

/-- Negative test #1 (`0` obs axioms, `<= std3`): `K = 11 > p = 10` rejected (`rc = 0`). -/
public theorem l0_card_hostile_k_gt_p_rejected : True := by
  fail_if_success
    have : ∃ outSb, BwenL0CardCertified demoBeersLawProbSb demoCardHostileKGtPCfgSb outSb := by
      native_bwen_l0_card
  trivial

/-- Negative test #2 (`0` obs axioms, `<= std3`): `pool_M = 0` rejected (`rc = 0`). -/
public theorem l0_card_hostile_m0_rejected : True := by
  fail_if_success
    have : ∃ outSb, BwenL0CardCertified demoBeersLawProbSb demoCardHostileM0CfgSb outSb := by
      native_bwen_l0_card
  trivial

/-- Negative test #3 (`0` obs axioms, `<= std3`): negative `lam0` rejected (`rc = 0`). -/
public theorem l0_card_hostile_neg_lam0_rejected : True := by
  fail_if_success
    have : ∃ outSb, BwenL0CardCertified demoBeersLawProbSb demoCardHostileNegLam0CfgSb outSb := by
      native_bwen_l0_card
  trivial

/-- Negative test #4 (`0` obs axioms, `<= std3`): corrupted `BWN1` magic rejected (`rc = 0`). -/
public theorem l0_card_hostile_corrupt_magic_rejected : True := by
  fail_if_success
    have : ∃ outSb,
        BwenL0CardCertified demoCardHostileCorruptMagicProbSb demoBeersBssAtMost3CfgSb outSb := by
      native_bwen_l0_card
  trivial

/-- Non-vacuity (`0` obs axioms, `<= std3`): empty `cfgSb` impossible (`BwenL0CardCertified`). -/
public theorem l0_card_empty_cfg_impossible (probSb outSb : SizedBytes) :
    ¬ BwenL0CardCertified probSb ⟨0, 0⟩ outSb := by
  intro h
  rcases h with ⟨_, cws, _, _, _, P, _, _, _, flagsBit, _, _, _,
    _, hcws, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hWarm, _⟩
  have hlen := congrArg List.length hcws
  rw [bytes64_length_eq, SizedBytes.toList_length] at hlen
  change 8 * cws.length = 0 at hlen
  split at hWarm
  · omega
  · rcases hWarm with ⟨_, _, _, hcl⟩; omega

/-- Non-vacuity (`0` obs axioms, `<= std3`): empty `outSb` impossible (`BwenL0CardCertified`). -/
public theorem l0_card_empty_out_impossible (probSb cfgSb : SizedBytes) :
    ¬ BwenL0CardCertified probSb cfgSb ⟨0, 0⟩ := by
  intro h
  rcases h with ⟨_, _, ows, _, _, _, _, _, _, _, _, _, _,
    _, _, hows, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, howsL, _⟩
  have hlen := congrArg List.length hows
  rw [bytes64_length_eq, List.length_take, SizedBytes.toList_length] at hlen
  change 8 * ows.length = min bwenOutHdrBytes 0 at hlen
  omega

/-- Non-vacuity (`0` obs axioms, `<= std3`): `pool_M = 0` impossible under `BwenL0CardCertified`. -/
public theorem l0_card_hostile_m0_impossible (probSb outSb : SizedBytes) :
    ¬ BwenL0CardCertified probSb demoCardHostileM0CfgSb outSb := by
  intro h
  rcases h with ⟨_, cws, _, _, _, _, _, _, _, flagsBit, _, _, poolM,
    _, hcws, _, _, _, _, _, _, _, hc2, _, _, _, _, hMdef, hM1, _⟩
  have hlen := congrArg List.length hcws
  rw [bytes64_length_eq, SizedBytes.toList_length] at hlen
  have hclen : cws.length = 14 := by
    have h112 : demoCardHostileM0CfgSb.len = 112 := rfl
    omega
  have hw2 : cws.getD 2 0#64 = 0#64 := by
    rw [cfg_word_eq_of_bytes64 hcws (by omega)]; rfl
  rw [← hc2, hw2] at hMdef
  have h0 : ((0#64 >>> 8) &&& 255#64).toNat = 0 := rfl
  omega

/-- Non-vacuity (`0` obs axioms, `<= std3`): `NaN` tol impossible (`BwenL0CardCertified`). -/
public theorem l0_card_hostile_nan_tol_impossible (probSb outSb : SizedBytes) :
    ¬ BwenL0CardCertified probSb demoCardHostileNanTolCfgSb outSb := by
  intro h
  rcases h with ⟨_, cws, _, _, _, _, _, tolBit, _, _, _, _, _,
    _, hcws, _, _, _, _, _, hc0, _, _, _, htolF, _⟩
  have hlen := congrArg List.length hcws
  rw [bytes64_length_eq, SizedBytes.toList_length] at hlen
  have hclen : cws.length = 14 := by
    have h112 : demoCardHostileNanTolCfgSb.len = 112 := rfl
    omega
  have hw0 : cws.getD 0 0#64 = 0x7ff8000000000000#64 := by
    rw [cfg_word_eq_of_bytes64 hcws (by omega)]; rfl
  rw [← hc0, hw0] at htolF
  have hnan : f64IsFinite 0x7ff8000000000000#64 = false := rfl
  rw [hnan] at htolF
  cases htolF

/-- Non-vacuity (`0` obs axioms, `<= std3`): `K = 11 > p = 10` impossible. -/
public theorem l0_card_hostile_k_gt_p_impossible (probSb outSb : SizedBytes) :
    ¬ BwenL0CardCertified probSb demoCardHostileKGtPCfgSb outSb := by
  intro h
  rcases h with ⟨_, cws, _, _, _, P, _, _, _, flagsBit, kBit, _, _,
    _, hcws, _, _, _, _, _, _, _, hc2, hc3, _, _, _, _, _, _, hKLe, hWarm, _⟩
  have hlen := congrArg List.length hcws
  rw [bytes64_length_eq, SizedBytes.toList_length] at hlen
  have hclen : cws.length = 14 := by
    have h112 : demoCardHostileKGtPCfgSb.len = 112 := rfl
    omega
  have hw2 : cws.getD 2 0#64 = 256#64 := by
    rw [cfg_word_eq_of_bytes64 hcws (by omega)]; rfl
  have hw3 : cws.getD 3 0#64 = 11#64 := by
    rw [cfg_word_eq_of_bytes64 hcws (by omega)]; rfl
  rw [← hc2, hw2] at hWarm
  have hf0 : ((256#64 &&& 4#64) == 0#64) = true := rfl
  rw [hf0] at hWarm; simp only [↓reduceIte] at hWarm
  have hk11 : kBit.toNat = 11 := by rw [← hc3, hw3]; rfl
  omega

/-- Non-vacuity (`0` obs axioms, `<= std3`): negative `lam0[0] = -1.0` impossible. -/
public theorem l0_card_hostile_neg_lam0_impossible (probSb outSb : SizedBytes) :
    ¬ BwenL0CardCertified probSb demoCardHostileNegLam0CfgSb outSb := by
  intro h
  rcases h with ⟨_, cws, _, _, _, P, lam0, _, _, flagsBit, _, _, _,
    _, hcws, _, _, _, _, hL0Val, _, _, hc2, _, _, _, _, _, _, _, _, hWarm, hlam, _⟩
  have hlen := congrArg List.length hcws
  rw [bytes64_length_eq, SizedBytes.toList_length] at hlen
  have hclen : cws.length = 14 := by
    have h112 : demoCardHostileNegLam0CfgSb.len = 112 := rfl
    omega
  have hw2 : cws.getD 2 0#64 = 256#64 := by
    rw [cfg_word_eq_of_bytes64 hcws (by omega)]; rfl
  rw [← hc2, hw2] at hWarm
  have hf0 : ((256#64 &&& 4#64) == 0#64) = true := rfl
  rw [hf0] at hWarm; simp only [↓reduceIte] at hWarm
  have hp : P.p = 10 := by omega
  have hw4 : cws.getD 4 0#64 = 0xbff0000000000000#64 := by
    rw [cfg_word_eq_of_bytes64 hcws (by omega)]; rfl
  have h0 : (0 : Nat) < P.p := by omega
  have hlam0 := (hlam ⟨0, h0⟩).2
  have hnn := (hL0Val.2.2.2 ⟨0, h0⟩).2.2
  rw [show 4 + (⟨0, h0⟩ : Fin P.p).val = 4 from rfl, hw4] at hlam0
  rw [← hlam0] at hnn
  have hpos : (0 : Rat) < f64MagRat 0xbff0000000000000#64 := by
    unfold f64MagRat
    have he : f64Exp 0xbff0000000000000#64 = 1023 := rfl
    rw [he]; dsimp only
    exact Rat.mul_pos (by decide) (pow2Z_pos _)
  have hval : f64ValRat 0xbff0000000000000#64 = -f64MagRat 0xbff0000000000000#64 := by
    unfold f64ValRat
    have hs : f64Sign 0xbff0000000000000#64 = true := rfl
    rw [hs]; rfl
  rw [hval] at hnn
  have hlt : -f64MagRat 0xbff0000000000000#64 < 0 := by
    have hsum := (Rat.add_lt_add_left (c := -f64MagRat 0xbff0000000000000#64)).mpr hpos
    simpa [Rat.add_zero, Rat.neg_add_cancel] using hsum
  exact (Rat.not_le.mpr hlt) hnn

/-- Non-vacuity (`0` obs axioms, `<= std3`): empty path `cfgSb` impossible. -/
public theorem l0_card_path_empty_cfg_impossible (probSb outSb : SizedBytes) :
    ¬ BwenL0CardPathCertified probSb ⟨0, 0⟩ outSb := by
  intro h
  rcases h with ⟨_, cws, _, _, _, P, _, _, _, _, _, _,
    _, hcws, _, _, _, _, _, hcwsL, _⟩
  have hlen := congrArg List.length hcws
  rw [bytes64_length_eq, SizedBytes.toList_length] at hlen
  change 8 * cws.length = 0 at hlen
  omega

/-- Non-vacuity (`0` obs axioms, `<= std3`): empty path `outSb` impossible. -/
public theorem l0_card_path_empty_out_impossible (probSb cfgSb : SizedBytes) :
    ¬ BwenL0CardPathCertified probSb cfgSb ⟨0, 0⟩ := by
  intro h
  rcases h with ⟨_, _, ows, _, _, _, _, _, _, _, _, _,
    _, _, hows, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, howsL, _⟩
  have hlen := congrArg List.length hows
  rw [bytes64_length_eq, List.length_take, SizedBytes.toList_length] at hlen
  change 8 * ows.length = min bwenOutHdrBytes 0 at hlen
  omega

end

/-! ## 5. Elaboration-Time Mechanism, Non-Trivial Search Tree & Strict Axiom Audit -/

open LeanQbe.T.Native.Std3Guard in
run_meta do
  let vk ← LeanQbe.Attest.isVerifiedKernelMode
  let isNatObs (n : Name) : Bool :=
    (n.toString.splitOn "_native_obs").length > 1 &&
    (n.toString.splitOn "_native_obs_unpinned").length == 1
  let isIntObs (n : Name) : Bool := (n.toString.splitOn "_interp_obs").length > 1
  let isObs (n : Name) : Bool := isNatObs n || isIntObs n

  -- Probe 1: Top-5 Rashomon with poisoned warm-pool via `bwen_l0_card_solve_bytes`
  let workTop5 := bwenL0CardWorkBytesHost 20 10 5
  let outTop5 := Cases.bwenOutHdrBytes + 8 * 5 + 8 * 5 * 10
  let procTop5 ← mkCardProcExpr ``bwenL0CardSolverProc workTop5 outTop5
  let rTop5 ← LeanQbe.Attest.probeExec procTop5 #[demoBeersLawProbBA, demoBeersTop5RashomonCfgBA]
    #[(0, 0, outTop5)]
  unless rTop5.rc == 1 && rTop5.outputs.size == 1 do
    throwError "NativeNumOptX64/L0Card audit: Top-5 Rashomon probe failed (rc={rTop5.rc})"
  let out5 := rTop5.outputs[0]!
  let nodes5 := Cases.readU64LE out5 40
  let plen5 := Cases.readU64LE out5 48
  let best5 := Cases.readF64LE out5 16
  let worst5 := Cases.readF64LE out5 24
  unless nodes5 > 1 && plen5 == 5 do
    throwError
      "NativeNumOptX64/L0Card audit: expected nodes > 1 & plen == 5, got {nodes5}/{plen5}"

  -- Probe 2: Globally-Optimal Cardinality-Capped Path `‖β‖₀ ≤ q`, `q = 1..4`
  let workPath := bwenL0CardWorkBytesHost 20 10 4
  let outPath := Cases.bwenOutHdrBytes + 8 * 4 + 8 * 4 * 10
  let procPath ← mkCardProcExpr ``bwenL0CardPathProc workPath outPath
  let rPath ← LeanQbe.Attest.probeExec procPath #[demoBeersLawProbBA, demoBeersPathQ4CfgBA]
    #[(0, 0, outPath)]
  unless rPath.rc == 1 && rPath.outputs.size == 1 do
    throwError "NativeNumOptX64/L0Card audit: Path q=1..4 probe failed (rc={rPath.rc})"
  let outP := rPath.outputs[0]!
  let nodesP := Cases.readU64LE outP 40
  let qOut := Cases.readU64LE outP 8
  let pHi1 := Cases.readF64LE outP 16
  let pHi4 := Cases.readF64LE outP 24
  unless nodesP > 1 && qOut == 4 do
    throwError
      "NativeNumOptX64/L0Card audit: expected path nodes > 1 & Q == 4, got {nodesP}/{qOut}"

  if LeanQbe.Native.hostArch? == some .x86_64 then
    unless rTop5.mechanism == .native .x86_64 && rPath.mechanism == .native .x86_64 do
      throwError "expected .native .x86_64, got {repr rTop5.mechanism} / {repr rPath.mechanism}"
    let imgs ← LeanQbe.Attest.loadedImages
    unless imgs == 4 do
      throwError "expected 4 shared W^X images (+bwenL0CardSolverImg), got {imgs}"

  let posThms := [``l0_card_beers_law_bss_atMost3_opt, ``l0_card_beers_law_exact3_opt,
    ``l0_card_beers_law_path_q1_4, ``l0_card_beers_law_top5_rashomon]
  for thm in posThms do
    let axs ← collectAxioms thm
    if vk then
      unless (axs.filter isObs).isEmpty do
        throwError "{thm}: expected 0 obs axioms (<= std3), got {axs}"
      for ax in axs do
        unless allowedStd3Axioms.contains ax do throwError "{thm}: unexpected axiom {ax}"
    else
      let natObs := axs.filter isNatObs
      unless natObs.size == 1 && !axs.any isIntObs do
        throwError "{thm}: expected exactly 1 _native_obs axiom, got {axs}"
      for ax in axs do
        unless isNatObs ax || allowedStd3Axioms.contains ax do
          throwError "{thm}: unexpected axiom {ax}"
  let rejThms := [``l0_card_hostile_k_gt_p_rejected, ``l0_card_hostile_m0_rejected,
    ``l0_card_hostile_neg_lam0_rejected, ``l0_card_hostile_corrupt_magic_rejected,
    ``l0_card_empty_cfg_impossible, ``l0_card_empty_out_impossible,
    ``l0_card_hostile_m0_impossible, ``l0_card_hostile_nan_tol_impossible,
    ``l0_card_hostile_k_gt_p_impossible, ``l0_card_hostile_neg_lam0_impossible,
    ``l0_card_path_empty_cfg_impossible, ``l0_card_path_empty_out_impossible]
  for thm in rejThms do
    let axs ← collectAxioms thm
    for ax in axs do
      unless allowedStd3Axioms.contains ax do
        throwError "{thm}: unexpected axiom {ax}"

  IO.println ("NativeNumOptX64/L0Card (mechanism=" ++ s!"{repr rTop5.mechanism}" ++
    s!", top5_nodes={nodes5}, top5_best={best5}, top5_worst={worst5}" ++
    s!", path_nodes={nodesP}, q1_pHi={pHi1}, q4_pHi={pHi4}) -> PASS")

#print axioms l0_card_beers_law_bss_atMost3_opt
#print axioms l0_card_beers_law_exact3_opt
#print axioms l0_card_beers_law_path_q1_4
#print axioms l0_card_beers_law_top5_rashomon


end L0CardSection

/-! # Part IV: Multi-Shard Zero-Concurrency-Axiom (`bwenDualShardImg`) & Live `L0C1` Proof-Tree
(`bwenStage1L0CardImg` -> `bwenL0CardCheckerImg`) W^X JIT Showcase -/

section Wave3MultiShardAndL0C1
open LeanQbe.T.Examples.NumOpt.Proofs.DualShard.Specs
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.Specs

public section

/-- Specialized 2-way kernel wrapper over `bwenL0C1ParFrontierCertified_of_returns` (`<= std3`). -/
public theorem bwenL0C1ParFrontierCertified_of_2way_returns
    {rWorkLen rOutLen wWorkLen wOutLen : Nat}
    {hROut : rOutLen ≤ rWorkLen} {hWOut : wOutLen ≤ wWorkLen}
    {inR0 inR1 inW0_0 inW0_1 inW1_0 inW1_1 probSb rootCertSb rootOutSb
      sh0CertSb sh1CertSb sh0OutSb sh1OutSb : SizedBytes}
    (hR0 : inR0 = probSb) (hR1 : inR1 = rootCertSb)
    (hW0_0 : inW0_0 = probSb) (hW0_1 : inW0_1 = sh0CertSb)
    (hW1_0 : inW1_0 = probSb) (hW1_1 : inW1_1 = sh1CertSb)
    (hprobOk : sbDecodeProbOk probSb = true)
    (hRootOk : l0c1HasShardInit (sbWord64Z rootCertSb 3) = false ∧
      l0c1HasShardDefer (sbWord64Z rootCertSb 3) = true ∧
      (sbL0c1DeferPos (sbWord64Nat probSb 2) (sbWord64Nat probSb 3) rootCertSb).length = 2 ∧
      bwenOutHdrBytes + 8 * sbL0c1PoolM rootCertSb +
        8 * (sbL0c1PoolM rootCertSb * sbWord64Nat probSb 3) ≤
        min rOutLen (min wOutLen rootOutSb.len))
    (hSh0Ok : sbL0c1ParShardOk (sbWord64Nat probSb 3) (sbL0c1PoolM rootCertSb) rootCertSb
      rootOutSb sh0CertSb sh0OutSb
      ((sbL0c1DeferPos (sbWord64Nat probSb 2) (sbWord64Nat probSb 3) rootCertSb).getD 0 0) = true)
    (hSh1Ok : sbL0c1ParShardOk (sbWord64Nat probSb 3) (sbL0c1PoolM rootCertSb) rootCertSb
      rootOutSb sh1CertSb sh1OutSb
      ((sbL0c1DeferPos (sbWord64Nat probSb 2) (sbWord64Nat probSb 3) rootCertSb).getD 1 0) = true)
    (hRootRet : (bwenL0CardCheckerProc rWorkLen rOutLen hROut).Returns
      (sizedInputs #[inR0, inR1]) ⟨1#64, sizedOutputs #[rootOutSb]⟩)
    (hW0Ret : (bwenL0CardCheckerProc wWorkLen wOutLen hWOut).Returns
      (sizedInputs #[inW0_0, inW0_1]) ⟨1#64, sizedOutputs #[sh0OutSb]⟩)
    (hW1Ret : (bwenL0CardCheckerProc wWorkLen wOutLen hWOut).Returns
      (sizedInputs #[inW1_0, inW1_1]) ⟨1#64, sizedOutputs #[sh1OutSb]⟩) :
    BwenL0C1ParFrontierCertified probSb rootCertSb rootOutSb := by
  subst inR0; subst inR1; subst inW0_0; subst inW0_1; subst inW1_0; subst inW1_1
  exact bwenL0C1ParFrontierCertified_of_returns
    (fun s : Fin 2 => if s.val = 0 then sh0CertSb else sh1CertSb)
    (fun s : Fin 2 => if s.val = 0 then sh0OutSb else sh1OutSb)
    (by decide) hprobOk hRootOk
    (by rw [List.all_eq_true]; intro s _
        by_cases hs : s.val = 0
        · simp only [hs, ↓reduceIte]; exact hSh0Ok
        · have hs1 : s.val = 1 := by omega
          simp only [hs, ↓reduceIte]; rw [hs1]; exact hSh1Ok)
    hRootRet fun s => by
      by_cases hs : s.val = 0
      · simp only [hs, ↓reduceIte]; exact hW0Ret
      · simp only [hs, ↓reduceIte]; exact hW1Ret

end

public meta section
open LeanQbe.T.Examples.NumOpt.Amd64.Stage1.Stage1L0CardImg

/-- Execute 2 contiguous column shards `[0, p/2)` and `[p/2, p)` of `bwen_dual_shard_worker_bytes`
(`bwenDualShardImg`) via `runExecBatch` + 1 `bwen_dual_shard_reduce_bytes` call via `runExec`,
composing the 3 pure `_native_obs` observations through `bwen_dual_shard_reduce_sound` (`0`
concurrency axioms!). -/
def closeMultiShard2WayGoal (probSbE tolBitsE : Expr) : MetaM Expr := do
  let (_, probBA) ← evalSizedBytes probSbE
  let tolU64 ← evalBitVec64 tolBitsE
  let tolF := Float.ofBits tolU64
  let (n, p, ng) := NumOptDemo.parseProbDims probBA
  unless ng == 0 && p >= 2 do
    throwError "native_bwen_multishard_2way: expected ng = 0 and p >= 2, got ng={ng} p={p}"
  -- Stage-1 (`0` axioms): `probeExec bwenVerifiedSolverProc` extracts `(beta[p], theta[n])`
  let vWorkLen := max 368 (Cases.bwenVsolvWorkBytes n p ng)
  let payloadLen := (p + n) * 8
  let sliceLen := Cases.bwenOutHdrBytes + payloadLen
  let auxBA := Cases.encodeBwenVsolvAuxBytes tolF 5000 true 5
  let vProcE ← mkVsolvProcExpr vWorkLen Cases.bwenOutHdrBytes
  let stage1 ← LeanQbe.Attest.probeExec vProcE #[probBA, auxBA] #[(0, 0, sliceLen)]
  unless stage1.rc == 1 && stage1.outputs.size == 1 do
    throwError "native_bwen_multishard_2way: Stage-1 solver failed (rc={stage1.rc})"
  let betaThetaBA := stage1.outputs[0]!.extract Cases.bwenOutHdrBytes sliceLen
  -- Stage-2A (`2` pure `_native_obs`): parallel 2-way contiguous shards `[0, p/2)` and `[p/2, p)`
  let mid := p / 2
  let modeFlag := Cases.bwenDsFlagColMode
  let req0BA := Cases.encodeBwenDualShardReq 0 (UInt64.ofNat mid) modeFlag 0.0 betaThetaBA
  let req1BA :=
    Cases.encodeBwenDualShardReq (UInt64.ofNat mid) (UInt64.ofNat p) modeFlag 0.0 betaThetaBA
  let wLenW := Cases.bwenDualShardWorkerWorkBytes (max mid (p - mid)) modeFlag
  let outLenW := 64
  let workerProcE ← mkDsProcExpr ``bwenDualShardWorkerProc wLenW outLenW
  let wRes ← LeanQbe.Attest.runExecBatch workerProcE #[#[probBA, req0BA], #[probBA, req1BA]]
  unless wRes.size == 2 && wRes[0]!.1.rc == 1 && wRes[1]!.1.rc == 1 &&
      wRes[0]!.1.outputs.size == 1 && wRes[1]!.1.outputs.size == 1 do
    throwError "native_bwen_multishard_2way: shard workers failed"
  let hdr0BA := wRes[0]!.1.outputs[0]!
  let hdr1BA := wRes[1]!.1.outputs[0]!
  -- Stage-2B (`1` pure `_native_obs`): `bwen_dual_shard_reduce_bytes` over the 2 shard headers
  let redBA := Cases.encodeBwenDualShardReduce tolF modeFlag #[hdr0BA, hdr1BA] betaThetaBA
  let wLenR := Cases.bwenDualShardReduceWorkBytes n
  let outLenR := 64
  let reduceProcE ← mkDsProcExpr ``bwenDualShardReduceProc wLenR outLenR
  let (rRed, hPostRed) ← LeanQbe.Attest.runExec reduceProcE #[probBA, redBA]
  unless rRed.rc == 1 && rRed.outputs.size == 1 do
    throwError "native_bwen_multishard_2way: reducer rejected (rc={rRed.rc})"
  let pW0 ← Tier1.PostKit.destructNativePost wRes[0]!.2 2 (some 1)
  let pW1 ← Tier1.PostKit.destructNativePost wRes[1]!.2 2 (some 1)
  let pRed ← Tier1.PostKit.destructNativePost hPostRed 2 (some 1)
  let some outW0Sbs := pW0.outSbs? | throwError "missing worker 0 output"
  let some outW1Sbs := pW1.outSbs? | throwError "missing worker 1 output"
  let outW0E := outW0Sbs[0]!
  let outW1E := outW1Sbs[0]!
  let req0SbE := pW0.inSbs[1]!
  let req1SbE := pW1.inSbs[1]!
  let redSbE := pRed.inSbs[1]!
  let hRetRed ← extractReturnsOfPost "reduce" hPostRed
  let hRetW0 ← extractReturnsOfPost "worker0" wRes[0]!.2
  let hRetW1 ← extractReturnsOfPost "worker1" wRes[1]!.2
  let houtW64 ← mkDecideProof
    (← mkAppM ``LE.le #[mkConst ``bwenDsShardHdrBytes, mkNatLit outLenW])
  let sbTy := mkConst ``SizedBytes
  let natTy := mkConst ``Nat
  let hR0 := Tier1.PostKit.mkDefEqRefl sbTy pRed.inSbs[0]! probSbE
  let hR1 ← mkEqRefl redSbE
  let hW0_0 := Tier1.PostKit.mkDefEqRefl sbTy pW0.inSbs[0]! probSbE
  let hW0_1 ← mkEqRefl req0SbE
  let hW1_0 := Tier1.PostKit.mkDefEqRefl sbTy pW1.inSbs[0]! probSbE
  let hW1_1 ← mkEqRefl req1SbE
  let lhsTol := mkApp2 (mkConst ``Nat.land)
    (mkApp (mkConst ``SizedBytes.n) redSbE) (mkConst ``mask64)
  let rhsTol := mkApp2 (mkConst ``BitVec.toNat) (mkNatLit 64) tolBitsE
  let htol := Tier1.PostKit.mkDefEqRefl natTy lhsTol rhsTol
  let lhsT2 := mkApp2 (mkConst ``Nat.land)
    (mkApp2 (mkConst ``Nat.shiftRight) (mkApp (mkConst ``SizedBytes.n) redSbE) (mkNatLit 64))
    (mkConst ``mask64)
  let hT2 := Tier1.PostKit.mkDefEqRefl natTy lhsT2 (mkNatLit 2)
  let hOutW0Len ← mkDecideProof
    (← mkAppM ``LE.le #[mkNatLit 64, mkApp (mkConst ``SizedBytes.len) outW0E])
  let hOutW1Len ← mkDecideProof
    (← mkAppM ``LE.le #[mkNatLit 64, mkApp (mkConst ``SizedBytes.len) outW1E])
  let hRedHdrFit ← mkDecideProof
    (← mkAppM ``LE.le #[mkNatLit 152, mkApp (mkConst ``SizedBytes.len) redSbE])
  let mkSlice (sbE : Expr) (offE lenE : Expr) : Expr :=
    mkApp3 (mkConst ``natSlice) (mkApp (mkConst ``SizedBytes.n) sbE) offE lenE
  let hHdr0 := Tier1.PostKit.mkDefEqRefl natTy
    (mkSlice outW0E (mkNatLit 0) (mkNatLit 64))
    (mkSlice redSbE (mkNatLit 24) (mkNatLit 64))
  let hHdr1 := Tier1.PostKit.mkDefEqRefl natTy
    (mkSlice outW1E (mkNatLit 0) (mkNatLit 64))
    (mkSlice redSbE (mkNatLit 88) (mkNatLit 64))
  let redVecLenE ← mkAppM ``HSub.hSub #[mkApp (mkConst ``SizedBytes.len) redSbE, mkNatLit 152]
  let reqVecRhsE ← mkAppM ``HAdd.hAdd #[mkNatLit 32, redVecLenE]
  let hVec0Len := Tier1.PostKit.mkDefEqRefl natTy
    (mkApp (mkConst ``SizedBytes.len) req0SbE) reqVecRhsE
  let hVec1Len := Tier1.PostKit.mkDefEqRefl natTy
    (mkApp (mkConst ``SizedBytes.len) req1SbE) reqVecRhsE
  let redVecSliceE := mkSlice redSbE (mkNatLit 152) redVecLenE
  let hVec0 := Tier1.PostKit.mkDefEqRefl natTy
    (mkSlice req0SbE (mkNatLit 32) redVecLenE) redVecSliceE
  let hVec1 := Tier1.PostKit.mkDefEqRefl natTy
    (mkSlice req1SbE (mkNatLit 32) redVecLenE) redVecSliceE
  mkAppM ``bwenProbOptCertified_of_dual_shard_2way_returns
    #[houtW64, hR0, hR1, hW0_0, hW0_1, hW1_0, hW1_1, htol, hT2,
      hOutW0Len, hOutW1Len, hRedHdrFit, hHdr0, hHdr1, hVec0Len, hVec1Len, hVec0, hVec1,
      hRetRed, hRetW0, hRetW1]

private def s1FastWorkBytes (n p kMax poolM : Nat) : Nat :=
  let ps := Cases.align8 p
  let maxCuts := 16
  let sz0 := 64 + p * 8 + poolM * 16 +
    Cases.align8 (poolM * kMax * 4) + poolM * kMax * 8 + 104 + 1744 + 7 * p * 8
  let szGram := 2 * p * p * 8
  let szSos := 4 * Cases.align8 (p * 4) + Cases.align8 ((p + 1) * 4)
  let szMc := maxCuts * n * 8 + maxCuts * p * 8 + p * 8 +
    5 * maxCuts * 8 + 2 * Cases.align8 (p * 4) +
    Cases.align8 (maxCuts * (64 + 2) * 4) + Cases.align8 (maxCuts * 4)
  let szObbtRins := p * 8 + 32 * 16 + Cases.align8 (32 * 4) +
    poolM * 8 + Cases.align8 (poolM * kMax * 4) + poolM * kMax * 8 +
    64 * 64 * 8 + Cases.align8 (64 * 4) + 64 * 8 + 64 +
    Cases.align8 ((14 * (64 + 2) + 32) * 4) + (2 * (64 + 2) + 32) * 8
  let szRest := 5 * n * 8 + 16 * p * 8 + szSos + 5 * ps +
    15 * 64 * 8 + 2 * 64 * 64 * 8 +
    68 * 8 + 64 * 8 + 64 * 4 + 32 +
    7 * 66 * 8 + 16 * 66 * 8 +
    131072 * 56 + 131072 * 16 + 524288 * 8 + szMc + szObbtRins
  sz0 + szGram + szRest

private def encodeStage1FastEmitCfg (tolRel : Float) (maxNodes kCap poolM : Nat)
    (extraFlags : UInt64 := 0) : ByteArray :=
  Id.run do
    -- flags = SCREEN(1) | REL_TOL(4) | GRAM(8) | STRONG(16) | EMIT_L0C1(128) = 157
    let flags : UInt64 := (1 ||| 4 ||| 8 ||| 16 ||| 128) ||| extraFlags
    let mut ba := ByteArray.emptyWithCapacity 56
    ba := Cases.pushF64LE ba tolRel
    ba := Cases.pushU64LE ba (UInt64.ofNat maxNodes)
    ba := Cases.pushU64LE ba flags
    ba := Cases.pushU64LE ba (UInt64.ofNat kCap)
    ba := Cases.pushU64LE ba (UInt64.ofNat poolM)
    ba := Cases.pushU64LE ba (UInt64.ofNat (10000 * 1000))
    ba := Cases.pushU64LE ba 0
    return ba

/-- Run untrusted `bwenStage1L0CardImg` natively (`0` axioms) on `demoBeersLawProbBA` (`20×10`,
Top-5 Rashomon `‖β‖₀ ≤ 3, M = 5, lam0 = 0`) to emit a compact `L0C1` binary proof tree! -/
def emitBeersLawStage1L0C1CertBA (extraFlags : UInt64 := 0) : IO ByteArray := do
  let some solveOff := bwenStage1L0CardImg.entry? "bwen_l0_card_fast_solve_bytes"
    | throw (IO.userError "bwenStage1L0CardImg missing bwen_l0_card_fast_solve_bytes")
  let s1Code ← LeanQbe.Native.Code.load .x86_64 bwenStage1L0CardImg.text
  let (n, p, kCap, poolM) := (20, 10, 3, 5)
  let cfgBA := encodeStage1FastEmitCfg 1e-6 50000 kCap poolM extraFlags
  let baseWork := s1FastWorkBytes n p kCap poolM
  let totalWork := baseWork + 32 * 1024 * 1024
  LeanQbe.Native.RoBuf.withLoaded demoBeersLawProbBA fun probRo =>
    LeanQbe.Native.RoBuf.withLoaded cfgBA fun cfgRo =>
      LeanQbe.Native.WorkBuf.withAlloc totalWork fun work1 => do
        let args : Array LeanQbe.Native.WorkArg :=
          #[.roPtr 0, .roLen 0, .roPtr 1, .roLen 1, .workPtr 0, .workLen 0]
        let res1 ← s1Code.runWithRoAndWork solveOff #[probRo, cfgRo] #[work1] #[] args
        unless res1.rc == 1 do
          throw (IO.userError s!"Stage-1 L0CardFast solve failed (rc={res1.rc})")
        let szBA ← work1.read baseWork 8
        let certBytes := (Cases.readU64LE szBA 0).toNat
        unless certBytes >= 64 && baseWork + 8 + certBytes <= totalWork do
          throw (IO.userError s!"Invalid emitted L0C1 cert size ({certBytes})")
        work1.read (baseWork + 8) certBytes

private def u64ArrToByteArray (ws : Array UInt64) : ByteArray := Id.run do
  let mut ba := ByteArray.emptyWithCapacity (ws.size * 8)
  for w in ws do ba := Cases.pushU64LE ba w
  return ba

private def packAssignWords (ass : Array UInt8) : Array UInt64 := Id.run do
  let nAw := Cases.align8 ass.size / 8
  let mut out := Array.replicate nAw (0 : UInt64)
  for j in [:ass.size] do
    let wIdx := j / 8
    let sh := UInt64.ofNat ((j % 8) * 8)
    out := out.set! wIdx (out[wIdx]! ||| (ass[j]!.toUInt64 <<< sh))
  return out

private def l0c1OpBodyLenU64 (n p : Nat) (ws : Array UInt64) (tag : UInt64) (bp : Nat) : Nat :=
  if tag == 1 then 1 + 2 * (ws.getD bp 0).toNat
  else if tag == 2 then 1
  else if tag == 3 || tag == 4 then 2 + (ws.getD (bp + 1) 0).toNat
  else if tag == 5 then 2
  else if tag == 6 || tag == 7 || tag == 8 then 0
  else if tag == 9 || tag == 10 then 1 + n
  else if tag == 11 then 2 + (ws.getD (bp + 1) 0).toNat + n
  else if tag == 12 then 2 + (ws.getD (bp + 1) 0).toNat
  else if tag == 13 then let t := (ws.getD (bp + 1) 0).toNat; 2 + t + t * n
  else if tag == 14 then
    let t := (ws.getD (bp + 1) 0).toNat; 3 + t + (ws.getD (bp + 2) 0).toNat + t * n
  else if tag == 15 then
    let mode := ws.getD bp 0
    if mode == 2 then 3 + n + 2 * (ws.getD (bp + 2) 0).toNat
    else 2 + (if mode == 0 then n else 0)
  else if tag == 16 then 2 + Cases.align8 p / 8
  else 0

/-- Split a live unsharded `L0C1` proof tree (emitted by `bwenStage1L0CardImg` on
`demoBeersLawProbBA`) at its root `OP_BRANCH` into a verified sharded parallel frontier forest
`(T_root, #[T_1, T_2])` using verbatim `OP_FRONTIER_DEFER` (`tag 16`) + `L0C1_FLAG_SHARD_INIT`! -/
def emitBeersLawParForestBA : IO (ByteArray × Array ByteArray) := do
  -- Flag 65536 = L0_CARD_FAST_FLAG_NO_OBBT_RINS so shards stay self-contained without DUAL_XJ OBBT
  let certBA ← emitBeersLawStage1L0C1CertBA 65536
  let (n, p) := (20, 10)
  let nw := certBA.size / 8
  let mut ws : Array UInt64 := Array.emptyWithCapacity nw
  for k in [:nw] do ws := ws.push (Cases.readU64LE certBA (8 * k))
  let flags := ws[3]!
  let nEvents := ws[7]!.toNat
  let hdrEnd := 8 + p
  let mut pos := hdrEnd
  let mut poolWs : Array UInt64 := #[]
  let mut poolEvs : Nat := 0
  let mut preWs : Array UInt64 := #[]
  let mut preEvs : Nat := 0
  let mut rootAss : Array UInt8 := Array.replicate p 0
  let mut bvar : Nat := p
  let mut splitEv : Nat := nEvents
  let mut ev : Nat := 0
  while ev < nEvents do
    let tag := ws[pos]!
    let bp := pos + 1
    let blen := l0c1OpBodyLenU64 n p ws tag bp
    let evSlice := ws.extract pos (bp + blen)
    if tag == 1 && preEvs == 0 then
      poolWs := poolWs ++ evSlice
      poolEvs := poolEvs + 1
    else if tag == 2 then
      bvar := ws[bp]!.toNat
      pos := bp + blen
      splitEv := ev + 1
      break
    else
      preWs := preWs ++ evSlice
      preEvs := preEvs + 1
      if tag == 11 || tag == 12 || tag == 14 then
        let nf := if tag == 14 then ws[bp + 2]!.toNat else ws[bp + 1]!.toNat
        let fOff := if tag == 14 then bp + 3 + ws[bp + 1]!.toNat else bp + 2
        for r in [:nf] do
          let opw := ws[fOff + r]!
          let kind := opw >>> 32
          let arg := (opw &&& 0xFFFFFFFF).toNat
          if kind == 0 || kind == 3 then rootAss := rootAss.set! arg 1
          else if kind == 1 then rootAss := rootAss.set! arg 2
    pos := bp + blen
    ev := ev + 1
  unless bvar < p && splitEv < nEvents do
    throw (IO.userError s!"emitBeersLawParForestBA: no root OP_BRANCH found (bvar={bvar})")
  -- Partition remaining DFS events into Left (`sp >= 2 -> 1`) and Right (`sp >= 1 -> 0`) subtrees
  let mut sp : Nat := 2
  let mut leftWs : Array UInt64 := #[]
  let mut leftEvs : Nat := 0
  let mut rightWs : Array UInt64 := #[]
  let mut rightEvs : Nat := 0
  let mut inLeft : Bool := true
  let mut ev2 := splitEv
  while ev2 < nEvents do
    let tag := ws[pos]!
    let bp := pos + 1
    let blen := l0c1OpBodyLenU64 n p ws tag bp
    let evSlice := ws.extract pos (bp + blen)
    if inLeft then
      leftWs := leftWs ++ evSlice; leftEvs := leftEvs + 1
    else
      rightWs := rightWs ++ evSlice; rightEvs := rightEvs + 1
    if tag == 2 || tag == 3 || tag == 4 then sp := sp + 1
    else if tag == 6 || tag == 9 || tag == 10 || tag == 13 || tag == 16 then sp := sp - 1
    if inLeft && sp == 1 then inLeft := false
    pos := bp + blen
    ev2 := ev2 + 1
  unless sp == 0 && leftEvs > 0 && rightEvs > 0 do
    throw (IO.userError s!"emitBeersLawParForestBA: bad split sp={sp} L={leftEvs} R={rightEvs}")
  let assL := rootAss.set! bvar 2
  let assR := rootAss.set! bvar 1
  let packL := packAssignWords assL
  let packR := packAssignWords assR
  let baseHdr := ws.extract 0 hdrEnd
  let rFlags := (flags &&& (~~~(48 : UInt64))) ||| 16
  let sFlags := (flags &&& (~~~(48 : UInt64))) ||| 32
  let rootWs := (baseHdr.set! 3 rFlags |>.set! 7 (UInt64.ofNat (poolEvs + preEvs + 3))) ++
    poolWs ++ preWs ++ #[2, UInt64.ofNat bvar] ++
    #[16, 1, 0] ++ packL ++ #[16, 2, 0] ++ packR
  let sh1Ws := (baseHdr.set! 3 sFlags |>.set! 7 (UInt64.ofNat (poolEvs + leftEvs))) ++
    #[0] ++ packL ++ poolWs ++ leftWs
  let sh2Ws := (baseHdr.set! 3 sFlags |>.set! 7 (UInt64.ofNat (poolEvs + rightEvs))) ++
    #[0] ++ packR ++ poolWs ++ rightWs
  return (u64ArrToByteArray rootWs, #[u64ArrToByteArray sh1Ws, u64ArrToByteArray sh2Ws])

/-- Execute `T_root` via `runExec` + all `S = 2` disjoint frontier shards **concurrently via
`LeanQbe.Attest.runExecBatch`** on `bwenL0CardCheckerImg`, composing the `1 + 2 = 3` pure
`_native_obs` axioms through `bwenL0C1ParFrontierCertified_of_returns` (`0` concurrency axioms)! -/
def closeParL0C1FrontierGoal (probSbE rootCertSbE : Expr) (shardCertsBA : Array ByteArray) :
    MetaM Expr := do
  let (_, probBA) ← evalSizedBytes probSbE
  let (_, rootCertBA) ← evalSizedBytes rootCertSbE
  let (n, p, _) := NumOptDemo.parseProbDims probBA
  unless shardCertsBA.size == 2 do
    throwError "native_bwen_l0c1_par_check: expected 2 shards, got {shardCertsBA.size}"
  let rFlags := Cases.readU64LE rootCertBA 24
  let poolM := max 1 (((rFlags >>> 8) &&& 255).toNat)
  let maxD := max 1 (min (p + 2) (((rFlags >>> 16) &&& 65535).toNat))
  let workLen := max 512 (l0c1CheckerWorkBytesHost n p poolM maxD)
  let outLen := Cases.bwenOutHdrBytes + 8 * poolM + 8 * poolM * p
  let procE ← mkDsProcExpr ``bwenL0CardCheckerProc workLen outLen
  let (rRoot, hPostRoot) ← LeanQbe.Attest.runExec procE #[probBA, rootCertBA]
  unless rRoot.rc == 1 && rRoot.outputs.size == 1 do
    throwError "native_bwen_l0c1_par_check: T_root rejected (rc={rRoot.rc})"
  let wRes ← LeanQbe.Attest.runExecBatch procE (shardCertsBA.map fun sba => #[probBA, sba])
  unless wRes.size == 2 && wRes[0]!.1.rc == 1 && wRes[1]!.1.rc == 1 &&
      wRes[0]!.1.outputs.size == 1 && wRes[1]!.1.outputs.size == 1 do
    throwError "native_bwen_l0c1_par_check: concurrent shard batch failed"
  let pRoot ← Tier1.PostKit.destructNativePost hPostRoot 2 (some 1)
  let pW0 ← Tier1.PostKit.destructNativePost wRes[0]!.2 2 (some 1)
  let pW1 ← Tier1.PostKit.destructNativePost wRes[1]!.2 2 (some 1)
  let some rootOutSbs := pRoot.outSbs? | throwError "missing root out"
  let some w0OutSbs := pW0.outSbs? | throwError "missing shard 0 out"
  let some w1OutSbs := pW1.outSbs? | throwError "missing shard 1 out"
  let rootOutE := rootOutSbs[0]!
  let sh0CertE := pW0.inSbs[1]!
  let sh1CertE := pW1.inSbs[1]!
  let sh0OutE := w0OutSbs[0]!
  let sh1OutE := w1OutSbs[0]!
  let hRetRoot ← extractReturnsOfPost "par_root" hPostRoot
  let hRetW0 ← extractReturnsOfPost "par_w0" wRes[0]!.2
  let hRetW1 ← extractReturnsOfPost "par_w1" wRes[1]!.2
  let sbTy := mkConst ``SizedBytes
  let hR0 := Tier1.PostKit.mkDefEqRefl sbTy pRoot.inSbs[0]! probSbE
  let hR1 := Tier1.PostKit.mkDefEqRefl sbTy pRoot.inSbs[1]! rootCertSbE
  let hW0_0 := Tier1.PostKit.mkDefEqRefl sbTy pW0.inSbs[0]! probSbE
  let hW0_1 ← mkEqRefl sh0CertE
  let hW1_0 := Tier1.PostKit.mkDefEqRefl sbTy pW1.inSbs[0]! probSbE
  let hW1_1 ← mkEqRefl sh1CertE
  let hprobOk ← mkDecideProof
    (← mkAppM ``Eq #[← mkAppM ``sbDecodeProbOk #[probSbE], mkConst ``true])
  let probNE ← mkAppM ``sbWord64Nat #[probSbE, mkNatLit 2]
  let probPE ← mkAppM ``sbWord64Nat #[probSbE, mkNatLit 3]
  let poolME ← mkAppM ``sbL0c1PoolM #[rootCertSbE]
  let deferPosE ← mkAppM ``sbL0c1DeferPos #[probNE, probPE, rootCertSbE]
  let fitLhs ← mkAppM ``HAdd.hAdd
    #[← mkAppM ``HAdd.hAdd #[mkConst ``bwenOutHdrBytes, ← mkAppM ``HMul.hMul #[mkNatLit 8, poolME]],
      ← mkAppM ``HMul.hMul #[mkNatLit 8, ← mkAppM ``HMul.hMul #[poolME, probPE]]]
  let minRhs ← mkAppM ``Min.min #[mkNatLit outLen,
    ← mkAppM ``Min.min #[mkNatLit outLen, mkApp (mkConst ``SizedBytes.len) rootOutE]]
  let rootInitE ← mkAppM ``l0c1HasShardInit #[← mkAppM ``sbWord64Z #[rootCertSbE, mkNatLit 3]]
  let rootDefE ← mkAppM ``l0c1HasShardDefer #[← mkAppM ``sbWord64Z #[rootCertSbE, mkNatLit 3]]
  let hRootOk ← mkDecideProof (← mkAppM ``And
    #[← mkAppM ``Eq #[rootInitE, mkConst ``false],
      ← mkAppM ``And #[← mkAppM ``Eq #[rootDefE, mkConst ``true],
        ← mkAppM ``And #[← mkAppM ``Eq #[← mkAppM ``List.length #[deferPosE], mkNatLit 2],
          ← mkAppM ``LE.le #[fitLhs, minRhs]]]])
  let hSh0Ok ← mkDecideProof (← mkAppM ``Eq #[← mkAppM ``sbL0c1ParShardOk
    #[probPE, poolME, rootCertSbE, rootOutE, sh0CertE, sh0OutE,
      ← mkAppM ``List.getD #[deferPosE, mkNatLit 0, mkNatLit 0]], mkConst ``true])
  let hSh1Ok ← mkDecideProof (← mkAppM ``Eq #[← mkAppM ``sbL0c1ParShardOk
    #[probPE, poolME, rootCertSbE, rootOutE, sh1CertE, sh1OutE,
      ← mkAppM ``List.getD #[deferPosE, mkNatLit 1, mkNatLit 0]], mkConst ``true])
  let pf ← mkAppM ``bwenL0C1ParFrontierCertified_of_2way_returns
    #[hR0, hR1, hW0_0, hW0_1, hW1_0, hW1_1, hprobOk, hRootOk, hSh0Ok, hSh1Ok,
      hRetRoot, hRetW0, hRetW1]
  mkAppM ``Exists.intro #[rootOutE, pf]

end

elab "native_bwen_multishard_2way" : tactic => withMainContext do
  let goal ← instantiateMVars (← getMainTarget)
  let (``NumOptDemo.BwenProbOptCertified, #[probSbE, tolBitsE]) := goal.getAppFnArgs
    | throwError "native_bwen_multishard_2way: expected `BwenProbOptCertified probSb tolBits`"
  closeMainGoal `native_bwen_multishard_2way (← closeMultiShard2WayGoal probSbE tolBitsE)

elab "native_bwen_l0c1_check" : tactic => withMainContext do
  let goal ← instantiateMVars (← getMainTarget)
  let (``Exists, #[_, lam]) := goal.getAppFnArgs
    | throwError "native_bwen_l0c1_check: expected `∃ outSb, BwenL0C1CheckerCertified ...`"
  let body := match lam with | .lam _ _ b _ => b | _ => lam
  match body.getAppFnArgs with
  | (``BwenL0C1CheckerCertified, #[probSbE, certSbE, _]) =>
    closeMainGoal `native_bwen_l0c1_check (← closeL0C1CheckerGoal probSbE certSbE)
  | (``And, #[lhs, rhs]) =>
    let (``BwenL0C1CheckerCertified, #[probSbE, certSbE, _]) := lhs.getAppFnArgs
      | throwError "native_bwen_l0c1_check: expected `BwenL0C1CheckerCertified ... ∧ ...`"
    let exPf ← closeL0C1CheckerGoal probSbE certSbE
    let (``Exists.intro, #[_, _, out0E, hCertE]) := exPf.getAppFnArgs
      | throwError "native_bwen_l0c1_check: unexpected proof term from closeL0C1CheckerGoal"
    let rhsInst := rhs.instantiate1 out0E
    let hParams ← Lean.Meta.mkDecideProof rhsInst
    let pairPf ← Lean.Meta.mkAppM ``And.intro #[hCertE, hParams]
    let fullPf ← Lean.Meta.mkAppOptM ``Exists.intro #[none, some lam, some out0E, some pairPf]
    closeMainGoal `native_bwen_l0c1_check fullPf
  | _ =>
    throwError "native_bwen_l0c1_check: expected `∃ outSb, BwenL0C1CheckerCertified ...`"

elab "demo_beers_stage1_l0c1_cert_sb%" : term => do
  let certBA ← emitBeersLawStage1L0C1CertBA
  return Tier1.PostKit.mkSbLit certBA

elab "demo_beers_par_root_cert_sb%" : term => do
  let (rootBA, _) ← emitBeersLawParForestBA
  return Tier1.PostKit.mkSbLit rootBA

elab "native_bwen_l0c1_par_beers" : tactic => withMainContext do
  let goal ← instantiateMVars (← getMainTarget)
  let (``Exists, #[_, lam]) := goal.getAppFnArgs
    | throwError "native_bwen_l0c1_par_beers: expected `∃ outSb, BwenL0C1ParFrontierCertified ...`"
  let body := match lam with | .lam _ _ b _ => b | _ => lam
  let (``BwenL0C1ParFrontierCertified, #[probSbE, rootCertSbE, _]) := body.getAppFnArgs
    | throwError "native_bwen_l0c1_par_beers: expected `BwenL0C1ParFrontierCertified ...`"
  let (_, shardBAs) ← emitBeersLawParForestBA
  let pf ← closeParL0C1FrontierGoal probSbE rootCertSbE shardBAs
  closeMainGoal `native_bwen_l0c1_par_beers pf

@[expose] public section

/-- Compact `L0C1` proof-tree certificate emitted live by `bwenStage1L0CardImg` on
`demoBeersLawProbSb` (`20×10` Beer-Lambert Top-5 Rashomon `‖β‖₀ ≤ 3, M = 5`). -/
def demoBeersStage1L0C1CertSb : SizedBytes := demo_beers_stage1_l0c1_cert_sb%

/-- Sharded Root Skeleton `T_root` (`SHARD_DEFER = 0x10`, deferring `S = 2` disjoint frontier
shards verbatim via `tag 16`) for `demoBeersLawProbSb` (`20×10` Top-5 Rashomon). -/
def demoBeersParRootCertSb : SizedBytes := demo_beers_par_root_cert_sb%

end

public section

/-- **Zero-Concurrency-Axiom 2-Way Multi-Shard Attested Theorem (`<= std3 + 3 _native_obs`):**
Executes 2 contiguous column shards `[0, 4)` and `[4, 8)` of `bwen_dual_shard_worker_bytes`
(`bwenDualShardImg`) concurrently via `runExecBatch` + 1 `bwen_dual_shard_reduce_bytes` call via
`runExec`, composing the 3 pure `_native_obs` observations through `bwen_dual_shard_reduce_sound`
into a single kernel-checked `UnifiedProb` optimality theorem with **ZERO concurrency axioms**! -/
public theorem bwen_lasso_multishard_2way_certified :
    NumOptDemo.BwenProbOptCertified demoLassoProbSb tol1e10Bits := by
  native_bwen_multishard_2way

/-- **Live Verified `L0C1` Proof-Tree Attested Theorem (`<= std3 + 1 _native_obs`):**
Executes `bwenL0CardCheckerImg` (`bwen_l0_card_check_bytes`) live via W^X `mmap` on the compact
`L0C1` binary proof tree emitted by `bwenStage1L0CardImg` on the `20×10` Beer-Lambert spectral
unmixing instance, certifying exact Top-5 Rashomon global optimality and binding all emitted
instance parameters (`K = 3`, `poolM = 5`, `poolLen = 5`, `tol < 2^-13 ≈ 1.22e-4`, `lam0 = 0`,
`leaves > 1`)! -/
public theorem l0_card_l0c1_checker_beers_law_attested :
    ∃ outSb : SizedBytes,
      BwenL0C1CheckerCertified demoBeersLawProbSb demoBeersStage1L0C1CertSb outSb ∧
      sbWord64Nat demoBeersStage1L0C1CertSb 4 = 3 ∧
      sbL0c1PoolM demoBeersStage1L0C1CertSb = 5 ∧
      f64Sign (sbWord64 demoBeersStage1L0C1CertSb 2) = false ∧
      f64Exp (sbWord64 demoBeersStage1L0C1CertSb 2) ≤ 1009 ∧
      (∀ j : Fin 10, sbWord64 demoBeersStage1L0C1CertSb (l0c1HdrWords + j.val) = 0#64) ∧
      1 < sbWord64Nat outSb 5 ∧
      sbWord64Nat outSb 6 = 5 ∧
      sbWord64Nat outSb 7 = 5 := by
  native_bwen_l0c1_check

/-- **Live Multi-Thread W^X Attested Parallel BnB `L0C1` Frontier-Forest Theorem
(`<= std3 + 3 _native_obs`, ZERO Concurrency Axioms!):**
Executes Root Skeleton `T_root` (`demoBeersParRootCertSb`, deferring `S = 2` disjoint frontier
shards verbatim via `L0C1_OP_FRONTIER_DEFER`) via `runExec` AND executes all `S = 2` disjoint
frontier shards **concurrently via `LeanQbe.Attest.runExecBatch`** on `bwenL0CardCheckerImg`,
composing all `1 + 2 = 3` pure `_native_obs` axioms through `Spec.L0ParallelBnb`
(`l0_topm_frontier_union_sound{,_R}`) into global Top-5 Rashomon optimality over `ℚ^10` AND over
EVERY `[ArchimedeanField R]` (`ℝ^10`) with **ZERO concurrency axioms**! -/
public theorem l0_card_par_l0c1_beers_law_attested :
    ∃ rootOutSb : SizedBytes,
      BwenL0C1ParFrontierCertified demoBeersLawProbSb demoBeersParRootCertSb rootOutSb := by
  native_bwen_l0c1_par_beers

/-- Non-vacuity (`0` obs axioms, `<= std3`): empty `probSb` impossible under
`BwenL0C1CheckerCertified` (standalone existential `∃ P, decodeProbWords pws = some P`). -/
public theorem l0_card_l0c1_empty_prob_impossible (certSb outSb : SizedBytes) :
    ¬ BwenL0C1CheckerCertified ⟨0, 0⟩ certSb outSb := by
  intro h
  rcases h with ⟨pws, _, _, _, _, _, _, _, _, _, _, hpSb, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, P, hdecP, _⟩
  have hlen := congrArg List.length hpSb
  rw [bytes64_length_eq, SizedBytes.toList_length] at hlen
  change 8 * pws.length = 0 at hlen
  have hp0 : pws.length < 8 := by omega
  unfold decodeProbWords at hdecP
  simp [hp0] at hdecP

/-- Non-vacuity (`0` obs axioms, `<= std3`): empty `outSb` impossible under
`BwenL0C1CheckerCertified`. -/
public theorem l0_card_l0c1_empty_out_impossible (probSb certSb : SizedBytes) :
    ¬ BwenL0C1CheckerCertified probSb certSb ⟨0, 0⟩ := by
  intro h
  rcases h with ⟨_, _, ows, _, _, _, _, _, _, _, _, _, _, hows, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, howL, _⟩
  have hlen := congrArg List.length hows
  rw [bytes64_length_eq, List.length_take, SizedBytes.toList_length] at hlen
  change 8 * ows.length = min bwenOutHdrBytes 0 at hlen
  omega

end

open LeanQbe.T.Native.Std3Guard in
run_meta do
  let vk ← LeanQbe.Attest.isVerifiedKernelMode
  let isNatObs (n : Name) : Bool :=
    (n.toString.splitOn "_native_obs").length > 1 &&
    (n.toString.splitOn "_native_obs_unpinned").length == 1
  let isIntObs (n : Name) : Bool := (n.toString.splitOn "_interp_obs").length > 1
  let isObs (n : Name) : Bool := isNatObs n || isIntObs n

  -- Verify exact obs counts (0 <= std3 in verified mode, 3/1/3 _native_obs in upstream mode)
  for (posNm, wantNat) in [(``bwen_lasso_multishard_2way_certified, 3),
      (``l0_card_l0c1_checker_beers_law_attested, 1),
      (``l0_card_par_l0c1_beers_law_attested, 3)] do
    let axs ← collectAxioms posNm
    if vk then
      unless (axs.filter isObs).isEmpty do
        throwError "{posNm}: expected 0 obs axioms (<= std3), got {axs}"
      for ax in axs do
        unless allowedStd3Axioms.contains ax do throwError "{posNm}: unexpected axiom {ax}"
    else
      let natObs := axs.filter isNatObs
      unless natObs.size == wantNat && !axs.any isIntObs do
        throwError "{posNm}: expected {wantNat} _native_obs, got {axs}"
      for ax in axs do
        unless isNatObs ax || allowedStd3Axioms.contains ax do
          throwError "{posNm}: unexpected axiom {ax}"

  for negNm in [``l0_card_l0c1_empty_prob_impossible, ``l0_card_l0c1_empty_out_impossible] do
    let axsNeg ← collectAxioms negNm
    for ax in axsNeg do
      unless allowedStd3Axioms.contains ax do
        throwError "{negNm}: expected <= std3 (0 obs axioms), got {axsNeg}"

  -- Probe live L0C1 output header stats, parameter bindings, & shared W^X image count (`6`)
  let (_, certBA) ← evalSizedBytes (mkConst ``demoBeersStage1L0C1CertSb)
  let tolF64 := Cases.readF64LE certBA 16
  let flags2 := Cases.readU64LE certBA 24
  let kWord := Cases.readU64LE certBA 32
  let poolM := max 1 (((flags2 >>> 8) &&& 255).toNat)
  let maxD := max 1 (min 12 (((flags2 >>> 16) &&& 65535).toNat))
  let mut lam0Zero := true
  for j in [:10] do
    if Cases.readU64LE certBA (64 + 8 * j) != 0 then lam0Zero := false
  let obbtExtra := if (flags2 &&& 8) != 0 then 10 * 8 else 0
  let wLen := max 512 (l0c1CheckerWorkBytesHost 20 10 poolM maxD + obbtExtra)
  let procE ← mkDsProcExpr ``bwenL0CardCheckerProc wLen 64
  let rChk ← LeanQbe.Attest.probeExec procE #[demoBeersLawProbBA, certBA] #[(0, 0, 64)]
  unless rChk.rc == 1 && rChk.outputs.size == 1 do
    throwError "L0C1 probe failed (rc={rChk.rc})"
  let hdr := rChk.outputs[0]!
  let leaves := Cases.readU64LE hdr 40
  let plen := Cases.readU64LE hdr 48
  let pHi := Cases.readF64LE hdr 16
  let gapHi := Cases.readF64LE hdr 24
  unless kWord == 3 && poolM == 5 && plen == 5 && leaves > 1 &&
      tolF64 > 0.0 && tolF64 <= 1e-4 && lam0Zero do
    throwError ("L0C1 parameter binding failed: " ++
      s!"K={kWord}, poolM={poolM}, plen={plen}, leaves={leaves}, tol={tolF64}, lam0Zero={lam0Zero}")
  if LeanQbe.Native.hostArch? == some .x86_64 then
    unless rChk.mechanism == .native .x86_64 do
      throwError "expected .native .x86_64 for bwenL0CardCheckerImg, got {repr rChk.mechanism}"
    let imgs ← LeanQbe.Attest.loadedImages
    let wantImgs : Nat := if vk then 5 else 6
    unless imgs == wantImgs do
      throwError "expected {wantImgs} shared W^X images (+L0CardChecker), got {imgs}"

  let imgsFinal ← LeanQbe.Attest.loadedImages
  IO.println (s!"NativeNumOptX64/Wave3 (vk={vk}" ++
    s!", l0c1_cert_bytes={certBA.size}, l0c1_K={kWord}, l0c1_tol={tolF64}" ++
    s!", l0c1_leaves={leaves}, l0c1_pool={plen}/{poolM}" ++
    s!", l0c1_pHi={pHi}, l0c1_gapHi={gapHi}, shared_mmap_images={imgsFinal}) -> PASS")

#print axioms bwen_lasso_multishard_2way_certified
#print axioms l0_card_l0c1_checker_beers_law_attested
#print axioms l0_card_par_l0c1_beers_law_attested
#print axioms l0_card_l0c1_empty_prob_impossible
#print axioms l0_card_l0c1_empty_out_impossible

end Wave3MultiShardAndL0C1

end Examples.NativeNumOptX64
