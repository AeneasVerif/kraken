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
public meta import SundanceTactic.Checker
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
3. `LeanQbe.Attest.runExec` runs the verified `CheckCoreExt` checker (all 401 functions of
   `checkCoreExtMod`, including the 210 linked sub-checker functions)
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
  `auto`). The native realizations `checkCoreExtRealX64` / `checkCoreExtRealArm64` come from
  importing `Tier1.Host.CheckCoreExtX64` / `Tier1.Host.CheckCoreExtArm64`.

The checker workspace is `checkWorkLen` bytes; after a native rejection `runChecker` probes the
larger workspaces of `checkWorkLens` (unattested) and attests only an accepting one.

Either way the proof depends only on Lean's standard three axioms (`<= std3`, `0` observation
axioms).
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

/-- Scratch workspace of the verified checker (bytes): the first size tried. -/
def checkWorkLen : Nat := 1 <<< 20

/-- Checker workspaces tried in order while a native run rejects (`rc ≠ 1`), headed by
`checkWorkLen` (see `runChecker`); certificates such as `uf_nested32/16` exhaust `2^20` (it needs
`2^23`). Interpreted runs are not retried: their time grows with the workspace (6 s at `2^20`,
20 s at `2^24` on a 30 KB certificate). -/
def checkWorkLens : List Nat := [checkWorkLen, 1 <<< 24, 1 <<< 26]

/-- Solver workspace (bytes): the `SolveConfig` default (16 MiB) makes the solver give up on
~2000-node goals (`x_i ≤ x_{i+1}` chain, n = 1000); 64 MiB solves them. -/
def solveWorkCap : Nat := 1 <<< 26

/-- Outcome of `runChecker`: the `post` proof of the accepting run, if any, and the
`(workspace, rc)` of every attempt in order. -/
structure CheckerRun where
  hpost? : Option Expr
  tried : Array (Nat × UInt64)

/-- Run the verified checker `checkCoreExtSundanceProc` on `#[q, cert]` under `policy`: first an
attested `runExec` at `checkWorkLen`. After a rejected native run, the remaining `checkWorkLens`
are tried with the unattested `probeExec` (no observation axiom), and only an accepting
workspace is re-run with `runExec`. Interpreted runs are not retried. -/
def runChecker (q cert : ByteArray) (policy : ExecPolicy) : MetaM CheckerRun := do
  let proc (w : Nat) := mkApp (mkConst ``checkCoreExtSundanceProc) (mkNatLit w)
  let (res, hpost) ← LeanQbe.Attest.runExec (proc checkWorkLen) #[q, cert] { policy }
  let mut tried := #[(checkWorkLen, res.rc)]
  if res.rc == 1 then return { hpost? := some hpost, tried }
  unless res.mechanism matches .native _ do return { hpost? := none, tried }
  for w in checkWorkLens.drop 1 do
    let p ← LeanQbe.Attest.probeExec (proc w) #[q, cert] (c := { policy })
    tried := tried.push (w, p.rc)
    if p.rc == 1 then
      let (res, hpost) ← LeanQbe.Attest.runExec (proc w) #[q, cert] { policy }
      unless res.rc == 1 do
        throwError "sundance: checker probe accepted but the attested run returned \
          rc = {res.rc} at workspace {w}"
      return { hpost? := some hpost, tried }
  return { hpost? := none, tried }

/-- Close `g` (with goal `False`) from the reified hypotheses `r`. Returns `false` without
assigning `g` when `retry` is set and the solver gives up, its problem extension fails the
kernel prefix check `checkProbPrefixExtNat`, or it finds a model while some quantifier was
atomized for a datatype sort. -/
def sundanceWith (g : MVarId) (r : Reified) (retry : Bool) (retried : Bool := false) :
    MetaM Bool := do
  let throwError' (msg : MessageData) : MetaM Bool :=
    throwError (if retried then m!"{msg}\nnote: retried without datatypes (with them, the solver \
      gave up, the kernel prefix check rejected its problem extension, or a quantifier over a \
      datatype sort was treated as an atom)" else msg)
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
    let base := if r.noDtInsts.isEmpty then base else
      m!"{base}\nnote: uninterpreted sorts without `SmtDatatype` instance: \
        {MessageData.joinSep (r.noDtInsts.toList.map MessageData.ofExpr) ", "} \
        (add `deriving SmtDatatype` to reason about their constructors)"
    let base := if r.customSizeOf.isEmpty then base else
      m!"{base}\nnote: uninterpreted sorts with a custom `SizeOf` instance (unsupported by \
        `SmtDatatype`): {MessageData.joinSep (r.customSizeOf.toList.map MessageData.ofExpr) ", "}"
    let base := if r.badDtInsts.isEmpty then base else
      m!"{base}\nnote: uninterpreted sorts whose `SmtDatatype` instance could not be read: \
        {MessageData.joinSep (r.badDtInsts.toList.map MessageData.ofExpr) ", "}"
    if retry && r.qDtAtom then return false
    if sundance.showModel.get (← getOptions) then
      if let some cm ← formatCountermodel r model then
        return ← throwError' m!"{base}\ncounterexample:\n{cm}"
    throwError' base
  | .unknown _ why =>
    if retry then return false
    throwError' m!"sundance: the solver gave up: {why}{qNote}"
  | .unsat q cert =>
    let sbQ := SizedBytes.ofByteArray q
    unless checkProbPrefixExtNat r.value sbQ.len sbQ.n do
      if retry then return false
      return ← throwError' m!"sundance: the solver's problem extension is not accepted by the \
        kernel check `checkProbPrefixExtNat` (it appends assertions the check does not support)"
    let policy ← checkerPolicy (← getOptions) (q.size + cert.size)
    let run ← runChecker q cert policy
    let some hpost := run.hpost?
      | throwError "sundance: the verified checker rejected the certificate \
          ((workspace, rc) tried: {run.tried.toList})"
    -- `hpost : (checkCoreExtSundanceProc w).post ins obs`
    let parts ← Tier1.PostKit.destructNativePost hpost 1
    let (insE, obsE, sb, bs) := (parts.insE, parts.obsE, parts.inSbs[0]!, parts.inListTail)
    let_expr SizedBytes.mk lenE nE := sb.consumeMData
      | throwError "sundance: internal error: expected SizedBytes.mk, got{indentExpr sb}"
    let h0 ← mkDecideProof (← mkLt (mkNatLit 0) (← mkAppM ``Array.size #[insE]))
    let hrc ← mkEqRefl (← mkAppM ``LeanQbe.T.Native.NativeObs.rc #[obsE])
    let hins := mkApp3 (mkConst ``Tier1.PostKit.sizedInputs_getElem_zero) sb bs h0
    let hchk ← mkEqRefl (mkConst ``Bool.true)
    let hdt := r.dtOk.getD <| mkApp3 (mkConst ``Goal.dtOk_of_nil) r.goal r.ctx
      (mkApp2 (mkConst ``Eq.refl [Level.one])
        (mkApp (mkConst ``List [Level.zero]) (mkConst ``DtSpec))
        (mkApp (mkConst ``List.nil [Level.zero]) (mkConst ``DtSpec)))
    g.assign (mkAppN (mkConst ``checkCoreExt_refute_prefix_sized)
      #[r.goal, insE, obsE, hpost, hrc, h0, lenE, nE, hins, hchk, r.ctx, r.pf, hdt])
    return true

/-- Close `g` with `sundance`. A goal with datatypes that fails only for lack of support
(solver gives up, its extension fails the kernel prefix check, or it is satisfiable with a
quantifier atomized for a datatype sort) is retried with every type an uninterpreted sort, as
without `SmtDatatype` instances. -/
def sundanceCore (g : MVarId) : MetaM Unit := do
  let g ← negateGoal g
  let g ← obtainExists g
  g.withContext do
  let r ← reifyWithNatPreprocess g
  if ← sundanceWith g r (retry := !r.value.dts.isEmpty) then return
  discard <| sundanceWith g (← reifyWithNatPreprocess g (useDts := false)) (retry := false)
    (retried := true)

end

/-- Prove the goal by refuting its negation with the verified Sundance SMT checker. -/
elab "sundance" : tactic => Lean.Elab.Tactic.liftMetaFinishingTactic sundanceCore

end SundanceTactic
