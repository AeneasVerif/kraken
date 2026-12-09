/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Sundance.Tactic.Refute
public import SundanceTactic.Checker
public import LeanQbe.T.Amd64.Examples.NativeSundanceCheck
public meta import Lean
public meta import LeanQbeAttest
public meta import LeanQbe.T.Examples.Sundance.Tactic.Encode
public meta import LeanQbe.T.Examples.Sundance.Proofs.CheckCert
public meta import LeanQbe.T.Examples.Sundance.Ref.Wire
public meta import SundanceTactic.Reify
public meta import SundanceTactic.Solve

/-!
# The `sundance` tactic (`SundanceTactic/Tactic.lean`)

`sundance` closes a goal whose negation, together with the hypotheses, is unsatisfiable in the
fragment of `SundanceTactic.Reify`:
1. `negateGoal` and `reifyHyps` give the DAG `g : Goal`, `c : Ctx` and `hc : g.Holds c`;
2. the PROB bytes `encodeProbBytes p` of `p := encode g` (evaluated on the reifier's `Goal`
   value) go to the untrusted solver (`SundanceTactic.solve`), which returns a PROB `q`
   extending `p` and a certificate;
3. `LeanQbe.Attest.runExec` runs the verified checker `sundanceProc` on `#[q, cert]`, giving
   `hpost : sundancePost ins obs`;
4. `sundance_refute_sized` closes the goal; its `checkProbNat g len n = true` premise
   (`encode g`, decoding `q` from its `SizedBytes` literal `⟨len, n⟩`, `probExtends`) is proved
   by `Eq.refl true` and checked by the kernel only.

The solver backend is chosen by `set_option sundance.solver` (`auto`, `native`, `interp`).
The checker runs through one of the two realizations of `sundanceUnit` imported here, the
interpreter's `sundanceInterpRealLit` or the x86-64 `sundanceCheckRealX64`, chosen by
`set_option sundance.checker`:
* `interp` / `native`: that realization (`runExec` policy `interpOnly` / `nativeOnly`);
* `auto` (default): the interpreter when `q` and the certificate together are smaller than
  `sundance.checkerInterpMaxBytes` (default 8192) bytes, else the native realization, falling
  back to the interpreter when no native realization exists for the host (`runExec` policy
  `auto`). Measured: the interpreter takes ~3 s per call up to ~3 KB of input and did not finish
  within 600 s at 34 KB; the native checker takes 5.3 s on its first call in a process (loading
  the image), then ~1.4 s, nearly independent of the input size up to 170 KB.

Either way the proof has exactly one observation axiom (`_interp_obs_*` or `_native_obs_*`).
-/

set_option autoImplicit false

namespace SundanceTactic

open LeanQbe.T.Native in
/-- The first checker input, symbolically: checking `ins[0] = ⟨len, n⟩.toList` on the literal
instead makes the kernel unfold `SizedBytes.toList` byte by byte (deep recursion at ~15 KB). -/
public theorem sizedInputs_getElem_zero (a : SizedBytes) (bs : List SizedBytes)
    (h : 0 < (sizedInputs (a :: bs).toArray).size) :
    (sizedInputs (a :: bs).toArray)[0] = a.toList := by
  simp [sizedInputs]

public meta section

open Lean Meta LeanQbe.T.Examples.Sundance.Tactic LeanQbe.T.Examples.Sundance.Proofs
  LeanQbe.T.Examples.Sundance.Ref LeanQbe.T.Native

register_option sundance.checker : String := {
  defValue := "auto"
  descr := "realization of the verified checker used by `sundance`: auto | interp | native"
}

register_option sundance.checkerInterpMaxBytes : Nat := {
  defValue := 8192
  descr := "`sundance.checker auto`: use the interpreter below this many checker input bytes"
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
  g.withContext do
  let r ← reifyHyps g
  let some p := encode r.value
    | throwError "sundance: internal error: `encode` failed on the reified goal"
  let input := ByteArray.mk (encodeProbBytes p).toArray
  match ← solve input (SolveConfig.ofOptions (← getOptions) { workCap := solveWorkCap }) with
  | .sat _ => throwError "sundance: the hypotheses and the negated goal are satisfiable \
      (in the fragment: {r.roots.length} hypotheses, {r.nodes.size} nodes)"
  | .unknown _ why => throwError "sundance: the solver gave up: {why}"
  | .unsat q cert =>
    let policy ← checkerPolicy (← getOptions) (q.size + cert.size)
    let (res, hpost) ← LeanQbe.Attest.runExec
      (mkApp (mkConst ``sundanceProc) (mkNatLit checkWorkLen)) #[q, cert] { policy }
    unless res.rc == 1 do
      throwError "sundance: the verified checker rejected the certificate (rc = {res.rc})"
    -- `hpost : (sundanceProc w).post ins obs`
    let args := (← inferType hpost).getAppArgs
    let (insE, obsE) := (args[args.size - 2]!, args[args.size - 1]!)
    -- `insE = sizedInputs (List.toArray (⟨len, n⟩ :: bs))`: the kernel decodes `q` from `n`
    let lst := insE.appArg!.appArg!
    unless lst.isAppOfArity ``List.cons 3 do
      throwError "sundance: internal error: unexpected checker inputs{indentExpr insE}"
    let (sb, bs) := (lst.getArg! 1, lst.getArg! 2)
    let (lenE, nE) := (sb.getArg! 0, sb.getArg! 1)
    let h0 ← mkDecideProof (← mkLt (mkNatLit 0) (← mkAppM ``Array.size #[insE]))
    let hrc ← mkEqRefl (← mkAppM ``LeanQbe.T.Native.NativeObs.rc #[obsE])
    let hins := mkApp3 (mkConst ``sizedInputs_getElem_zero) sb bs h0
    let hchk ← mkEqRefl (mkConst ``Bool.true)
    g.assign (mkAppN (mkConst ``sundance_refute_sized)
      #[r.goal, insE, obsE, hpost, hrc, h0, lenE, nE, hins, hchk, r.ctx, r.pf])

end

/-- Prove the goal by refuting its negation with the verified Sundance SMT checker. -/
elab "sundance" : tactic => Lean.Elab.Tactic.liftMetaFinishingTactic sundanceCore

end SundanceTactic
