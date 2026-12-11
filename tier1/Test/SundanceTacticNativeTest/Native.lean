/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SundanceTactic.Tactic
public import SundanceTacticTest.AxiomCheck
public import Tier1.Host.CheckCoreExtX64
public meta import SundanceTactic.Tactic
public meta import SundanceTacticTest.AxiomCheck
public meta import Lean

/-!
# `by sundance` with the native x86-64 checker (`SundanceTacticNativeTest/Native.lean`)

Imports `Tier1.Host.CheckCoreExtX64` (`checkCoreExtRealX64`), so `sundance.checker native` and
`auto` run the verified `CheckCoreExt` checker as machine code. Checks the positive path, the
workspace retry of `runChecker`, and that `runChecker` rejects a truncated certificate and a
well-formed certificate for a different problem at every workspace of `checkWorkLens`.
Every command is wrapped in `x86_64_only`: on other hosts there is no imported realization.
-/

set_option autoImplicit false

open Lean Meta Elab Tactic SundanceTactic LeanQbe.T.Examples.Sundance.Tactic
  LeanQbe.T.Examples.Cpc.CheckCore.Proofs LeanQbe.T.Examples.Sundance.Ref LeanQbe.T.Native

/-- Elaborate `cmd` only on an x86-64 host (this file imports only the x86-64 realization). -/
elab "x86_64_only " cmd:command : command => do
  if LeanQbe.Native.hostArch? == some .x86_64 then Command.elabCommand cmd
  else logInfo "skipped: not an x86-64 host"

/-- Solve the negated goal `g` (on a copy, leaving `g` open) and return the UNSAT `(q, cert)`. -/
meta def solveGoal (g : MVarId) : MetaM (ByteArray × ByteArray) := g.withContext do
  let g ← negateGoal (← mkFreshExprSyntheticOpaqueMVar (← g.getType)).mvarId!
  g.withContext do
  let r ← reifyWithNatPreprocess g
  let some p := encode r.value | throwError "encode failed"
  let input := ByteArray.mk (encodeProbBytes p).toArray
  match ← solve input (SolveConfig.ofOptions (← getOptions) { workCap := solveWorkCap }) with
  | .unsat q cert => return (q, cert)
  | _ => throwError "expected UNSAT"

/-- `solveGoal` on the closed proposition `ty` (its binders become hypotheses). -/
meta def solveProp (ty : Expr) : MetaM (ByteArray × ByteArray) := do
  let (_, g) ← (← mkFreshExprSyntheticOpaqueMVar ty).mvarId!.intros
  solveGoal g

/-- The native checker's return code on `(q, cert)` with a `w`-byte workspace (unattested
`probeExec`: no observation axiom). -/
meta def nativeRc (q cert : ByteArray) (w : Nat) : MetaM UInt64 := do
  let res ← LeanQbe.Attest.probeExec
    (mkApp (mkConst ``checkCoreExtSundanceProc) (mkNatLit w)) #[q, cert]
    (c := { policy := some .nativeOnly })
  unless res.mechanism matches .native _ do throwError "expected a native run"
  return res.rc

/-- `runChecker` (native only) must reject `(q, cert)` after trying every `checkWorkLens`. -/
meta def expectReject (what : String) (q cert : ByteArray) : MetaM Unit := do
  let run ← runChecker q cert .nativeOnly
  if run.hpost?.isSome then throwError "{what}: accepted"
  unless run.tried.map (·.1) == checkWorkLens.toArray do
    throwError "{what}: workspaces tried {run.tried.toList}, expected all of {checkWorkLens}"
  if run.tried.any (·.2 == 1) then throwError "{what}: an attempt returned rc 1"

/-! ## Positive -/

x86_64_only
set_option sundance.checker "native" in
theorem checker_native (x y : Int) (h : x ≤ y) : ¬ y < x := by sundance
x86_64_only
#assert_sundance_axioms checker_native native

x86_64_only
theorem checker_auto (x y : Int) (h : x ≤ y) : ¬ y < x := by sundance
x86_64_only
#assert_sundance_axioms checker_auto native

/-! ## Workspace retry: this certificate is rejected at `checkWorkLen` and needs `2^24` bytes -/

x86_64_only
set_option sundance.checker "native" in
theorem checker_native_large_ws (x y : BitVec 32) (f : BitVec 32 → BitVec 32) (h : x = y) :
    f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f x))))))))))))))) =
      f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f y))))))))))))))) := by
  run_tac do
    let (q, cert) ← solveGoal (← getMainGoal)
    unless (← nativeRc q cert checkWorkLen) == 0 do
      throwError "the certificate no longer exhausts `checkWorkLen`; this test needs a new goal"
    let run ← runChecker q cert .nativeOnly
    unless run.hpost?.isSome && run.tried == #[(checkWorkLen, (0 : UInt64)), (1 <<< 24, 1)] do
      throwError "runChecker: unexpected attempts {run.tried.toList}"
  sundance
x86_64_only
#assert_sundance_axioms checker_native_large_ws native

/-! ## Negative: `runChecker` rejects bad certificates at every workspace -/

x86_64_only
run_elab do
  let (q, cert) ← solveProp (← Term.elabTermAndSynthesize (← `(∀ x y : Int, x ≤ y → ¬ y < x)) none)
  -- Malformed: the first half of a valid certificate.
  expectReject "truncated certificate" q (cert.extract 0 (cert.size / 2))
  -- Well-formed but for another problem: `cert'` is accepted on its own `q'`, not on `q`.
  let (q', cert') ← solveProp
    (← Term.elabTermAndSynthesize (← `(∀ a b c : Int, a ≤ b → b ≤ c → ¬ c < a)) none)
  unless (← nativeRc q' cert' checkWorkLen) == 1 do throwError "cert' rejected on its own q'"
  expectReject "certificate of a different problem" q cert'
