/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lean
public import LeanQbe.T.Native.NatBytes
public import LeanQbe.T.Native.Std3Guard
public meta import Lean
public meta import LeanQbe.T.Native.NatBytes
public meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Qbe3WpElab

/-!
# `Common.MetaBench`: Shared `MetaM` / C++ Kernel Benchmark & Proof-Term Harness

Unified `unsafe`-free `MetaM` and `Environment.addDeclCore` benchmark combinators shared across
`AcBench`, `CcBench`, `BenchKernel`, `BenchCutsat`, `field/GrindKernelBench`, and
`run_4way_grind_bench.py`:
- Formatting & external CLI helpers (`fmtMs`, `fmtF6`, `fmtX`, `parseFloatStr`, `runExtBench`)
- Structural DAG & constant traversal (`dagSize`, `measureExpr`, `collectNewConsts`)
- Goal elaboration & flat telescopes (`elabGoal`, `withFlatDecls`, `forallTelescopeFlat`)
- Reflection term builders (`sizedLit`, `mkSizedBytesValidDecl`, `mkRArrayExpr`, `mkAndChain`,
  `mkAndRightChain`)
- Kernel replay & `grind` harness (`checkDeclsBestOf`, `GrindMeas`, `benchGrindGoal`,
  `benchGrindGoalPrint`, `auditAttestedObsAxioms`).
-/

set_option autoImplicit false

namespace Common.MetaBench

open Lean Lean.Meta Lean.Elab Lean.Elab.Tactic
open LeanQbe.T.Native LeanQbe.T.Native.Std3Guard

@[expose] public section

def fmtMs (f : Float) : String :=
  let scaled := (Float.round (f * 1000.0)).toUInt64.toNat
  let whole := scaled / 1000
  let frac := toString (scaled % 1000)
  let pad := String.ofList (List.replicate (3 - frac.length) '0')
  s!"{whole}.{pad}{frac}"

def fmtF6 (f : Float) : String :=
  let scaled := (Float.round (f * 1000000.0)).toUInt64.toNat
  let whole := scaled / 1000000
  let frac := toString (scaled % 1000000)
  let pad := String.ofList (List.replicate (6 - frac.length) '0')
  s!"{whole}.{pad}{frac}"

def fmtX (f : Float) : String :=
  let scaled := (Float.round (f * 10.0)).toUInt64.toNat
  s!"{scaled / 10}.{scaled % 10}x"

def parseFloatStr (s : String) : IO Float := do
  match s.trimAscii.toString.splitOn "." with
  | [w] => return w.toNat!.toFloat
  | [w, f] =>
    let denom := Float.pow 10.0 f.length.toFloat
    return w.toNat!.toFloat + f.toNat!.toFloat / denom
  | _ => throw (IO.userError s!"cannot parse float: {s}")

def runExtBench (bin? : Option String) (extraPreArgs : Array String := #[])
    (probPath certPath : String) (workLen iters : Nat) : IO Float := do
  let some bin := bin? | return 0.0
  let out ← IO.Process.output {
    cmd := bin
    args := extraPreArgs ++ #[probPath, certPath, toString workLen, toString iters]
  }
  unless out.exitCode == 0 do
    throw (IO.userError s!"{bin} failed ({out.exitCode}): {out.stderr}")
  parseFloatStr out.stdout

end

public meta section

/-- Structural `(dagNodes, eagerReduceCount, eqReflCount)` over an `Expr` DAG (`0` `unsafe`). -/
def measureExpr (e : Expr) : Nat × Nat × Nat := Id.run do
  let mut seen : Std.HashSet Expr := {}
  let mut work : Array Expr := #[e]
  let mut eag : Nat := 0
  let mut rfls : Nat := 0
  while !work.isEmpty do
    let x := work.back!
    work := work.pop
    if !seen.contains x then
      seen := seen.insert x
      match x with
      | .const n _ =>
        if n == ``eagerReduce then eag := eag + 1
        else if n == ``Eq.refl then rfls := rfls + 1
      | .app f a => work := work.push a |>.push f
      | .lam _ t b _ | .forallE _ t b _ => work := work.push b |>.push t
      | .letE _ t v b _ => work := work.push b |>.push v |>.push t
      | .mdata _ b | .proj _ _ b => work := work.push b
      | _ => pure ()
  return (seen.size, eag, rfls)

/-- Structural DAG node count (`0` `unsafe`). -/
def dagSize (e : Expr) : Nat :=
  (measureExpr e).1

/-- Collect newly minted helper constants in topological order (`0` `unsafe`). -/
def collectNewConsts (envBefore envAfter : Environment) (e : Expr) : Array Name := Id.run do
  let mut seenE : Std.HashSet Expr := {}
  let mut seenN : Std.HashSet Name := {}
  let mut ord : Array Name := #[]
  let mut stack : Array (Bool × Name × Expr) := #[(false, .anonymous, e)]
  while !stack.isEmpty do
    let (emit, nm, x) := stack.back!
    stack := stack.pop
    if emit then
      ord := ord.push nm
    else if !seenE.contains x then
      seenE := seenE.insert x
      match x with
      | .const n _ =>
        if !envBefore.contains n && !seenN.contains n then
          seenN := seenN.insert n
          if let some ci := envAfter.find? n then
            stack := stack.push (true, n, x)
            if let some v := ci.value? (allowOpaque := true) then
              stack := stack.push (false, .anonymous, v)
            stack := stack.push (false, .anonymous, ci.type)
      | .app f a =>
        stack := stack.push (false, .anonymous, a) |>.push (false, .anonymous, f)
      | .lam _ t b _ | .forallE _ t b _ =>
        stack := stack.push (false, .anonymous, b) |>.push (false, .anonymous, t)
      | .letE _ t v b _ =>
        stack := stack.push (false, .anonymous, b) |>.push (false, .anonymous, v)
          |>.push (false, .anonymous, t)
      | .mdata _ b | .proj _ _ b =>
        stack := stack.push (false, .anonymous, b)
      | _ => pure ()
  return ord

def elabGoal (code : String) : MetaM Expr := do
  let env ← getEnv
  match Parser.runParserCategory env `term code with
  | .error e => throwError "parse error: {e}"
  | .ok stx =>
    let (e, _) ← (do
      let e ← Elab.Term.elabTerm stx (some (mkSort Level.zero))
      Elab.Term.synthesizeSyntheticMVarsNoPostponing
      instantiateMVars e).run {} {}
    return e

def withFlatDecls (specs : Array (Name × (Array Expr → MetaM Expr)))
    (k : Array Expr → MetaM Expr) : MetaM Expr := do
  let mut lctx ← getLCtx
  let mut fvars : Array Expr := #[]
  for (nm, mkTy) in specs do
    let ty ← withLCtx lctx (← getLocalInstances) (mkTy fvars)
    let id ← mkFreshFVarId
    lctx := lctx.mkLocalDecl id nm ty .default
    fvars := fvars.push (mkFVar id)
  withLCtx lctx (← getLocalInstances) do
    let body ← k fvars
    mkForallFVars fvars body

def forallTelescopeFlat {α : Type} (ty : Expr) (k : Array Expr → Expr → MetaM α) : MetaM α := do
  let mut lctx ← getLCtx
  let mut fvars : Array Expr := #[]
  let mut cur := ty
  while cur.isForall do
    let n := cur.bindingName!
    let bi := cur.bindingInfo!
    let d := cur.bindingDomain!.instantiateRev fvars
    let fvId ← mkFreshFVarId
    lctx := lctx.mkLocalDecl fvId n d bi
    fvars := fvars.push (mkFVar fvId)
    cur := cur.bindingBody!
  let body := cur.instantiateRev fvars
  withLCtx lctx (← getLocalInstances) do
    k fvars body

def sizedLit (b : ByteArray) : Expr :=
  mkApp2 (mkConst ``SizedBytes.mk) (mkRawNatLit b.size) (mkRawNatLit (encodeByteArray b))

def mkSizedBytesValidDecl (nm : Name) (sbExpr : Expr) : Declaration :=
  let lhs := mkApp (.const ``SizedBytes.valid []) sbExpr
  let rhs := .const ``Bool.true []
  let ty := mkApp3 (.const ``Eq [Level.succ Level.zero]) (.const ``Bool []) lhs rhs
  let pf := mkApp2 (.const ``Eq.refl [Level.succ Level.zero]) (.const ``Bool []) rhs
  .thmDecl { name := nm, levelParams := [], type := ty, value := pf }

def mkRArrayExpr (αExpr : Expr) (xs : Array Expr) (lo hi : Nat) : Expr :=
  if _h : lo + 1 ≥ hi then
    mkApp2 (.const ``Lean.RArray.leaf [Level.zero]) αExpr xs[lo]!
  else
    let mid := (lo + hi) / 2
    let l := mkRArrayExpr αExpr xs lo mid
    let r := mkRArrayExpr αExpr xs mid hi
    mkApp4 (.const ``Lean.RArray.branch [Level.zero]) αExpr (mkNatLit mid) l r
termination_by hi - lo

def mkAndChain (pfs : Array Expr) : MetaM Expr := do
  let mut acc : Expr := .const ``True.intro []
  for pf in pfs.reverse do
    acc ← mkAppM ``And.intro #[pf, acc]
  return acc

partial def mkAndRightChain (hyps : Array Expr) (i : Nat := 0) : MetaM (Expr × Expr) := do
  let hi := hyps[i]!
  let tyi ← inferType hi
  if i + 1 >= hyps.size then
    return (tyi, hi)
  else
    let (restTy, restPrf) ← mkAndRightChain hyps (i + 1)
    let prf := mkApp4 (mkConst ``And.intro) tyi restTy hi restPrf
    let ty := mkApp2 (mkConst ``And) tyi restTy
    return (ty, prf)

/-- Pure C++ kernel `Environment.addDeclCore` best-of-`reps` replay timer (in ms). -/
def checkDeclsBestOf (envBase : Environment) (decls : Array Declaration)
    (reps : Nat := 5) (opts : Options := {}) : IO Float := do
  let mut bestNs : Nat := 10 ^ 18
  for _ in [0 : max 1 reps] do
    let t0 ← IO.monoNanosNow
    let mut cur := envBase
    for d in decls do
      match cur.addDeclCore 0 0 d none with
      | .ok e' => cur := e'
      | .error err =>
        throw (IO.userError s!"KERNEL ERROR: {← (err.toMessageData opts).toString}")
    let t1 ← IO.monoNanosNow
    let dt := t1 - t0
    if dt < bestNs then bestNs := dt
  return Float.ofNat bestNs / 1e6

structure GrindMeas where
  ok : Bool
  tacMs : Float
  kerMs : Float
  dag : Nat
  eager : Nat := 0
  rfls : Nat := 0
  auxCount : Nat := 0
  errMsg : String := ""

/-- Run `grind` on `goalTy` (best-of-`reps`) and replay all generated declarations in the clean
base `Environment` via `Environment.addDeclCore`. -/
def benchGrindGoal (label : String) (goalTy : Expr) (reps : Nat := 5)
    (useIntros : Bool := false) (earlyStopMs : Float := 250.0)
    (ringSteps? : Option Nat := none) : MetaM GrindMeas := do
  let envBefore ← getEnv
  let opts ← getOptions
  let mut bestTac := 1e18
  let mut savedDecls : Array Declaration := #[]
  let mut savedDag := 0
  let mut savedEag := 0
  let mut savedRfl := 0
  let mut auxCnt := 0
  for rep in [0 : max 1 reps] do
    setEnv envBefore
    let t0 ← IO.monoNanosNow
    let mvar ← mkFreshExprMVar goalTy
    let (ok, errMsg) ← try
      Core.withCurrHeartbeats do
        let stx ← match ringSteps?, useIntros with
          | some rs, _ =>
            let rsStx := Syntax.mkNumLit (toString rs)
            `(tactic| grind (ringSteps := $rsStx))
          | none, true => `(tactic| (intros; grind))
          | none, false => `(tactic| grind)
        let (goals, _) ← Elab.runTactic mvar.mvarId! stx
        pure (goals.isEmpty, if goals.isEmpty then "" else s!"{goals.length}_goals")
    catch e =>
      pure (false, ← e.toMessageData.toString)
    let t1 ← IO.monoNanosNow
    if !ok then
      setEnv envBefore
      return { ok := false, tacMs := (t1 - t0).toFloat / 1e6, kerMs := 0.0,
               dag := 0, errMsg }
    let ms := (t1 - t0).toFloat / 1e6
    if ms < bestTac then bestTac := ms
    if rep == 0 then
      let envAfter ← getEnv
      let pf ← instantiateMVars mvar
      let newConsts := collectNewConsts envBefore envAfter pf
      let (d0, e0, r0) := measureExpr pf
      let mut dag := d0
      let mut eag := e0
      let mut rfls := r0
      let mut decls : Array Declaration := #[]
      for n in newConsts do
        if let some ci := envAfter.find? n then
          if let some v := ci.value? (allowOpaque := true) then
            let (dn, en, rn) := measureExpr v
            dag := dag + dn; eag := eag + en; rfls := rfls + rn
            decls := decls.push (.thmDecl {
              name := n, levelParams := ci.levelParams, type := ci.type, value := v
            })
      auxCnt := decls.size
      decls := decls.push (.thmDecl {
        name := Name.mkSimple s!"_grind_{label}_{t1}"
        levelParams := [], type := goalTy, value := pf
      })
      savedDecls := decls
      savedDag := dag; savedEag := eag; savedRfl := rfls
    if ms > earlyStopMs then break
  setEnv envBefore
  let kerMs ← checkDeclsBestOf envBefore savedDecls reps opts
  return { ok := true, tacMs := bestTac, kerMs, dag := savedDag,
           eager := savedEag, rfls := savedRfl, auxCount := auxCnt }

/-- One-line pipe-delimited `GRIND|...` printer for `run_4way_grind_bench.py`. -/
def benchGrindGoalPrint (sid : String) (sz : Nat) (code : String) : MetaM Unit := do
  let goalTy ← try
    elabGoal code
  catch e =>
    let msg := (← e.toMessageData.toString).replace "\n" " "
    IO.println s!"GRIND|{sid}|{sz}|ok=0|err=parse:{msg}"
    return
  let gm ← benchGrindGoal s!"{sid}_{sz}" goalTy 1
  if !gm.ok then
    IO.println s!"GRIND|{sid}|{sz}|ok=0|err=tac:{gm.errMsg.replace "\n" " "}"
  else
    let tacNs := (gm.tacMs * 1e6).toUInt64
    let kerNs := (gm.kerMs * 1e6).toUInt64
    IO.println (
      s!"GRIND|{sid}|{sz}|ok=1|tac_ns={tacNs}|ker_ns={kerNs}|" ++
      s!"dag={gm.dag}|eager={gm.eager}|rfl={gm.rfls}")

structure C0ProofMeas where
  encMs : Float
  jitMs : Float
  kerMs : Float
  dag   : Nat

end

public meta section

/-- Verify `thmName` depends only on `allowedStd3Axioms` (`0` obs) in verified-kernel mode, or
`allowedStd3Axioms` plus exactly one observation axiom containing `obsMarker` in upstream mode. -/
def auditAttestedObsAxioms (label : String) (thmName : Name)
    (obsMarker : String := "_obs") : MetaM Unit := do
  let vk ← LeanQbe.T.Native.detectVerifiedKernelMode
  let axs ← collectAxioms thmName
  if vk then
    let isObs (nm : Name) : Bool :=
      (nm.toString.splitOn "_native_obs").length > 1 ||
      (nm.toString.splitOn "_interp_obs").length > 1
    unless (axs.filter isObs).isEmpty do
      throwError "{label}: expected 0 obs axioms (<= std3), got {axs}"
    for ax in axs do
      unless allowedStd3Axioms.contains ax do
        throwError "{label}: disallowed axiom {ax}"
  else
    let isObs (nm : Name) : Bool := (nm.toString.splitOn obsMarker).length > 1
    unless (axs.filter isObs).size == 1 do
      throwError "{label}: expected 1 {obsMarker} axiom, got {axs}"
    for ax in axs do
      unless isObs ax || allowedStd3Axioms.contains ax do
        throwError "{label}: disallowed axiom {ax}"

end

end Common.MetaBench
