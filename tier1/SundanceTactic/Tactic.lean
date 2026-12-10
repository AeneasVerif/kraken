/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Sundance.Tactic.RefuteCheckCoreExt
public import SundanceTactic.Checker
public import SundanceTactic.Preprocess
public import Tier1.PostKit
public meta import Lean
public meta import LeanQbeAttest
public meta import LeanQbe.T.Examples.Sundance.Tactic.Encode
public meta import LeanQbe.T.Examples.Sundance.Tactic.RefuteCheckCoreExt
public meta import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.SundanceProcBridge
public meta import LeanQbe.T.Examples.Sundance.Ref.Wire
public meta import SundanceTactic.Model
public meta import SundanceTactic.Preprocess
public meta import SundanceTactic.Reify
public meta import SundanceTactic.Solve
public meta import Tier1.PostKit

/-!
# The `sundance` tactic (`SundanceTactic/Tactic.lean`)

`sundance` closes a goal whose negation, together with the hypotheses, is unsatisfiable in the
fragment of `SundanceTactic.Reify`:
1. `negateGoal` and `reifyWithNatPreprocess` (`Preprocess.lean` + `reifyHyps`) give the DAG
   `g : Goal`, `c : Ctx` and `hc : g.Holds c`;
2. the PROB bytes `encodeProbBytes p` of `p := encode g` (evaluated on the reifier's `Goal`
   value) go to the untrusted solver (`SundanceTactic.solve`), which returns a PROB `q`
   extending `p` and a certificate;
3. `LeanQbe.Attest.runExec` runs the verified 398-function `CheckCoreExt` checker
   `checkCoreExtSundanceProc` on `#[q, cert]`, giving `hpost : checkCoreExtSundancePost ins obs`;
4. `checkCoreExt_refute_prefix_sized` closes the goal; its `checkProbPrefixExtNat g len n = true`
   premise (`encode g` and `O(|p| log |p|)` prefix check of `(len, n)` via `checkProbPrefixNat`,
   without kernel-decoding solver-appended extensions) is proved by `Eq.refl true` and checked by
   the kernel only.

The solver backend is chosen by `set_option sundance.solver` (`auto`, `native`, `interp`).
The checker runs through the realizations of `checkCoreExtUnit` (`checkCoreExtInterpRealLit` from
`SundanceTactic.Checker` and any imported `@[native_realization]`), chosen by
`set_option sundance.checker`:
* `interp` / `native`: that realization (`runExec` policy `interpOnly` / `nativeOnly`);
* `auto` (default): the interpreter when `q` and the certificate together are smaller than
  `sundance.checkerInterpMaxBytes` (default 0) bytes, else the native realization, falling
  back to the interpreter when no native realization is imported for the host (`runExec` policy
  `auto`).

Either way the proof has exactly one observation axiom (`_interp_obs_*` or `_native_obs_*`).
-/

set_option autoImplicit false

namespace SundanceTactic

public meta section

open Lean Meta LeanQbe.T.Examples.Sundance.Tactic LeanQbe.T.Examples.Cpc.CheckCore.Proofs
  LeanQbe.T.Examples.Sundance.Ref LeanQbe.T.Native

register_option sundance.checker : String := {
  defValue := "auto"
  descr := "realization of the verified checker used by `sundance`: auto | interp | native"
}

register_option sundance.checkerInterpMaxBytes : Nat := {
  defValue := 0
  descr := "`sundance.checker auto`: use the interpreter below this many checker input bytes"
}

register_option sundance.showModel : Bool := {
  defValue := true
  descr := "pretty-print a concrete SAT counterexample when `sundance` fails on a \
    satisfiable goal"
}

/-- The `runExec` policy for checker inputs of `bytes` bytes, from `sundance.checker`. -/
def checkerPolicy (opts : Options) (bytes : Nat) : MetaM ExecPolicy :=
  match sundance.checker.get opts with
  | "interp" => return .interpOnly
  | "native" => return .nativeOnly
  | "auto" =>
    return if bytes < sundance.checkerInterpMaxBytes.get opts then .interpOnly else .auto
  | s => throwError "sundance.checker: invalid value `{s}` (expected auto, interp, native)"

/-- Scratch workspace of the verified checker (bytes). -/
def checkWorkLen : Nat := 1 <<< 20

/-- Solver workspace (bytes): the `SolveConfig` default (16 MiB) makes the solver give up on
~2000-node goals (`x_i ≤ x_{i+1}` chain, n = 1000); 64 MiB solves them. -/
def solveWorkCap : Nat := 1 <<< 26

/-- Close `g` with `sundance`. -/
def sundanceCore (g : MVarId) : MetaM Unit := do
  let g ← negateGoal g
  let g ← obtainExists g
  g.withContext do
  let r ← reifyWithNatPreprocess g
  let some p := encode r.value
    | throwError "sundance: internal error: `encode` failed on the reified goal"
  let input := ByteArray.mk (encodeProbBytes p).toArray
  let qNote : MessageData :=
    if r.qAtoms.isEmpty then m!"" else
      m!"\nquantified propositions outside the quantifier fragment, treated as atoms:\
        {MessageData.joinSep (r.qAtoms.toList.take 3 |>.map indentExpr) m!""}"
  match ← solve input (SolveConfig.ofOptions (← getOptions) { workCap := solveWorkCap }) with
  | .sat model =>
    let base := m!"sundance: the hypotheses and the negated goal are satisfiable \
      (in the fragment: {r.roots.length} hypotheses, {r.nodes.size} nodes){qNote}"
    if sundance.showModel.get (← getOptions) then
      if let some cm ← formatCountermodel r model then
        throwError "{base}\ncounterexample:\n{cm}"
    throwError base
  | .unknown _ why => throwError "sundance: the solver gave up: {why}{qNote}"
  | .unsat q cert =>
    let policy ← checkerPolicy (← getOptions) (q.size + cert.size)
    let (res, hpost) ← LeanQbe.Attest.runExec
      (mkApp (mkConst ``checkCoreExtSundanceProc) (mkNatLit checkWorkLen)) #[q, cert] { policy }
    unless res.rc == 1 do
      throwError "sundance: the verified checker rejected the certificate (rc = {res.rc})"
    -- `hpost : (checkCoreExtSundanceProc w).post ins obs`
    let parts ← Tier1.PostKit.destructNativePost hpost 1
    let (insE, obsE, sb, bs) := (parts.insE, parts.obsE, parts.inSbs[0]!, parts.inListTail)
    let_expr SizedBytes.mk lenE nE := sb.consumeMData
      | throwError "sundance: internal error: expected SizedBytes.mk, got{indentExpr sb}"
    let natE? (e : Expr) : MetaM (Option Nat) := do
      let e ← instantiateMVars e
      return e.rawNatLit? <|> e.nat?
    if let (some len, some n) := (← natE? lenE, ← natE? nE) then
      unless checkProbPrefixNat p len n do
        throwError "sundance: the certificate's problem does not extend the encoded goal \
          (prefix check failed)"
    let h0 ← mkDecideProof (← mkLt (mkNatLit 0) (← mkAppM ``Array.size #[insE]))
    let hrc ← mkEqRefl (← mkAppM ``LeanQbe.T.Native.NativeObs.rc #[obsE])
    let hins := mkApp3 (mkConst ``Tier1.PostKit.sizedInputs_getElem_zero) sb bs h0
    let hchk ← mkEqRefl (mkConst ``Bool.true)
    g.assign (mkAppN (mkConst ``checkCoreExt_refute_prefix_sized)
      #[r.goal, insE, obsE, hpost, hrc, h0, lenE, nE, hins, hchk, r.ctx, r.pf])

end

/-- Prove the goal by refuting its negation with the verified Sundance SMT checker. -/
elab "sundance" : tactic => Lean.Elab.Tactic.liftMetaFinishingTactic sundanceCore

end SundanceTactic
