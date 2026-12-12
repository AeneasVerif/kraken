/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Tier1.Host.NumOptX64
public import Examples.NativeNumOpt
public meta import Lean
public meta import Tier1.Host.NumOptX64
public meta import Examples.NativeNumOpt
public meta import Tier1.PostKit
public meta import Bench.NumOpt.Cases

/-!
# Native x86-64 W^X JIT Verified NumOpt Showcase (`Examples.NativeNumOptX64`)

Re-proves every Tier-1 & Tier-2 showcase theorem and adversarial warm-start rollback theorem from
`Examples.NativeNumOpt` natively under `Tier1.Host.NumOptX64` (`.native .x86_64`), PLUS a
realistic **`100×500`** (`420,864` B) LASSO W^X JIT certified theorem and `100×500` poisoned
warm-start rollback theorem, verifying `loadedImages == 2` (1 shared W^X `mmap` for
`bwenCheckerImg` + 1 for `bwenVerifiedSolverImg`) and strict `std3 + _native_obs` discipline.
-/

set_option autoImplicit false

namespace Examples.NativeNumOptX64

open LeanQbe.T.Native NumOptDemo
open Bench.NumOpt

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

end

elab "demo_lasso_100x500_prob_sb%" : term =>
  return Tier1.PostKit.mkSbLit demoLasso100x500ProbBA
elab "demo_lasso_100x500_poison_aux_sb%" : term =>
  return Tier1.PostKit.mkSbLit demoLasso100x500PoisonAuxBA

@[expose] public section

def demoLasso100x500ProbSb : SizedBytes := demo_lasso_100x500_prob_sb%
def demoLasso100x500PoisonAuxSb : SizedBytes := demo_lasso_100x500_poison_aux_sb%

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
     ``bwen_elitist_certified, ``bwen_group_sgl_certified,
     ``bwen_poisoned_warmstart_recovered, ``bwen_poisoned_dual_warmstart_recovered,
     ``bwen_lasso_100x500_certified, ``bwen_lasso_100x500_poisoned_warmstart_recovered]
    [``bwen_hostile_infeasible_beta_rejected,
     ``bwen_hostile_bad_gap_rejected,
     ``bwen_hostile_corrupt_magic_rejected]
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

end Examples.NativeNumOptX64
