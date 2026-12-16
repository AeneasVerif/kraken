module

public import LeanQbe.T.Native.Portable
public import LeanQbe.T.Native.Image
public import LeanQbe.T.Native.InterpCodec
public import LeanQbe.T.Native.Qbe3WpElab
public meta import Lean
public meta import LeanQbeNative
public meta import LeanQbe.T.Native.Std3GuardElab
public meta import LeanQbe.T.Native.ExecConfig
public meta import LeanQbe.T.Native.Qbe3WpElab

/-!
# Zero-Axiom Attestation Hook (`LeanQbeAttest`: `runAttested`, `runExec`, `probeExec`)

Zero minted axioms (`0` custom-axiom sites, strictly `<= std3`!). Exposes:
- `runExec` / `runExecBatch`: mechanism-agnostic attested execution (`.auto`, `.nativeOnly`,
  `.interpOnly`, `.kernelOnly`) returning `ExecResult × Proof(proc.post ...)`; attested runs emit
  `0`-axiom `NativeProc.post_of_returns` proofs via `evalQbe3Wp` + `Eq.refl` (evaluated natively
  by the in-kernel PHOAS JIT hook in `LeanKernel`), verified by `Std3Guard` before returning.
- `probeExec` / `probeExecBatch`: unattested `0`-axiom companions with dynamic scratch reads.
- `runAttested` / `runAttestedWith`: realization-gated entry points (`0` axioms).

Fail-closed under `.auto`: any security, `Std3Guard`, pin-origin, `isDefEq`, `exported`,
`CodeImage.ofNat`, or architecture error rejects immediately without falling back.
-/

set_option autoImplicit false
namespace LeanQbe.Attest
public meta section
open Lean Meta Std LeanQbe.Native LeanQbe.T LeanQbe.T.Native LeanQbe.T.Native.Std3Guard

/-- Pinned host-free byte-fetching semantics per host architecture, with defining module. -/
def pinnedSems : Arch → Name × Name := fun a => let m := a.casesOn `Amd64 `Arm64
  ((`LeanQbe.T ++ m) ++ `Native.byteSem, (`LeanQbe.T ++ m) ++ `Native.ByteSem)
private def toNArch : Arch → NativeArch | .x86_64 => .x86_64 | .aarch64 => .aarch64
private initialize loaded : Mutex (Array (Arch × Nat × Code)) ← Mutex.new #[]
/-- Number of `Code.load` calls performed in this process. -/
def loadedImages : IO Nat := loaded.atomically ((·.size) <$> get)
private initialize loadedFlat : Mutex (Array (Nat × FlatModule)) ← Mutex.new #[]
/-- Number of `FlatModule` decodings cached in this process. -/
def loadedFlatModules : IO Nat := loadedFlat.atomically ((·.size) <$> get)

private def prodPin (a : Arch) : MetaM Name := do
  let ((p, m), e) := (pinnedSems a, ← getEnv)
  if (e.getModuleIdxFor? p).bind (e.header.moduleNames[·]?) == some m then pure p
  else throwError "attest: `{p}` is not the constant defined in module `{m}`"

private abbrev RealKey := ImportStamp × Arch × Name × Name × String × Name
private initialize verifiedReals : Mutex (Array (RealKey × Expr × Expr × Nat × Nat)) ← Mutex.new #[]

private def verifyReal (pinOf : Arch → MetaM Name) (a : Arch) (env : Environment) (s : Std3Session)
    (uc : Name) (fn : String) (unit fnE r : Expr) : MetaM (Name × Expr × Expr × Nat × Nat) := do
  let (pin, isImp) := (← pinOf a, fun c => (env.getModuleIdxFor? c).isSome)
  let eqDef x y := Kernel.isDefEq env {} x y matches .ok true
  let key? : Option RealKey := (← importStamp? env).bind fun ik => match r with
    | .const rC [] => if isImp pin && isImp rC && isImp uc && eqDef (mkConst uc) unit &&
        eqDef (mkStrLit fn) fnE then some (ik, a, pin, rC, fn, uc) else none | _ => none
  if let some k := key? then
    if let some p ← verifiedReals.atomically ((·.find? (·.1 == k)) <$> get) then return (pin, p.2)
  let (uE, fE) := if key?.isSome then (mkConst uc, mkStrLit fn) else (unit, fnE)
  let s ← ensureStd3ClosedOfTypeIn s r (← mkAppM ``Realization #[mkConst pin, uE])
  let (expE, img) := (← mkAppM ``Realization.exports #[r], ← mkAppM ``Realization.image #[r])
  kBoolTrue env "not an export of the realization" (mkApp2 (mkConst ``exported) fE expE)
  let hfn := mkApp3 (mkConst ``mem_of_exported) fE expE (← mkEqRefl (mkConst ``Bool.true))
  let _ ← ensureStd3ClosedOfTypeIn s hfn (← mkAppM ``Membership.mem #[expE, fE])
  let (``CodeImage.mk, #[archE, textE, _]) := (← kWhnf env img).getAppFnArgs
    | throwError "attest: the image is not a `CodeImage` literal"
  unless (← kWhnf env archE).isConstOf (if a == .x86_64 then ``NativeArch.x86_64 else
      ``NativeArch.aarch64) do throwError "attest: not for the host architecture"
  let .app (.const ``decodeByteArray _) textN := textE.consumeMData
    | throwError "attest: image text is not `decodeByteArray` of a literal (`CodeImage.ofNat`)"
  let (``Option.some, #[_, offE]) := (← kWhnf env (mkApp2 (mkConst ``CodeImage.entry?) img fE))
    |>.getAppFnArgs | throwError "attest: no entry in image"
  let out := (img, hfn, ← kNatLit env textN, ← kNatLit env offE)
  if let some k := key? then verifiedReals.atomically <| modify fun xs =>
    if (xs.find? (·.1 == k)).isNone then xs.push (k, out) else xs
  return (pin, out)

private def loadNatOnce (a : Arch) (t : Nat) : IO (Except String Code) := loaded.atomically do
  if let some p := (← get).find? fun p => p.1 == a && p.2.1 == t then return .ok p.2.2
  try let c ← Code.load a (decodeByteArray t); modify (·.push (a, t, c)); return .ok c
  catch | .userError m => return .error m | e => throw e

private def loadFlatOnce (n : Nat) : IO (Option FlatModule) := loadedFlat.atomically do
  if let some p := (← get).find? (·.1 == n) then return some p.2
  (decodeFlatModule n).mapM fun fm => modify (·.push (n, fm)) *> pure fm

private def runCoreBatch (pinOf : Arch → MetaM Name) (proc : Expr) (real? : Option Expr)
    (batch : Array (Array ByteArray)) (rs? : Option ProbeSlices) (cfg : ExecConfig) :
    MetaM (Array (ExecResult × Expr)) := do
  let ((pol, fuel, jobs), env, proc) :=
    (← resolveExecOpts cfg, (← getEnv).setExporting false, ← instantiateMVars proc)
  if Lean.debug.skipKernelTC.get (← getOptions) then
    throwError "attest: refusing to run with `debug.skipKernelTC` enabled"
  let tl := env.header.trustLevel
  if tl != 0 && tl != 1024 && tl != 1025 then
    throwError "attest: refusing to run with unexpected trustLevel ({tl})"
  let mut sess ← ensureStd3ClosedOfTypeIn default proc (mkConst ``NativeProc)
  let mkP c := mkApp (mkConst c) proc; let (unit, abiE, fnE, domE) :=
    (mkP ``NativeProc.unit, mkP ``NativeProc.abi, mkP ``NativeProc.fn, mkP ``NativeProc.dom)
  let abi ← kNativeAbi env abiE
  unless Kernel.isDefEq env {} abiE (← abiToExpr abi) matches .ok true do throwError "attest: ABI"
  let .lit (.strVal fn) ← kWhnf env fnE | throwError "attest: expected string `proc.fn`"
  let (rs, modE, uc) := (← kCheckProbes abi rs? (real?.isNone && pol == .kernelOnly),
    mkApp (mkConst ``QbeUnit.mod) unit, (unitConst? env unit).getD .anonymous)
  if batch.isEmpty then return #[]
  let lenOnly := isLenOnlyDom env proc abiE; let mut encs := Array.mkEmpty batch.size
  for inputs in batch do
    let (bsE, insE) ← mkInputsExpr inputs; let hdom ← kDomCheckWith env proc abiE bsE insE lenOnly
    sess ← ensureStd3ClosedOfTypeIn sess hdom (← mkEq (mkApp domE insE) (mkConst ``Bool.true))
    encs := encs.push (inputs, bsE, insE, hdom)
  if real?.isNone && pol == .kernelOnly then return ← encs.mapM fun (_, bE, iE, _) => do
    let (r, oE, p) ← mkKernelExec env proc unit abiE bE iE lenOnly fuel
    ensureStd3ClosedOfTypeIn sess p (mkApp3 (mkConst ``NativeProc.post) proc iE oE) *> pure (r, p)
  let chkR := rs?.isSome || real?.isSome || !cfg.realizations.isEmpty || pol == .nativeOnly
  let nat? ← match ← kSelectNativeCand env uc pol (hostArch?.map toNArch) real? cfg.realizations,
      hostArch? with
    | some r, some a =>
      if chkR then
        let (_, _, _, t, e) ← verifyReal pinOf a env sess uc fn unit fnE r
        if rs?.isSome then match ← loadNatOnce a t with
          | .ok c => pure (some (some c, a, e))
          | .error m => if real?.isNone && pol == .auto then pure none else throwError "{m}"
        else pure (some (none, a, e))
      else pinOf a *> pure (some (none, a, 0))
    | _, _ => pure none
  if let some _ := rs? then
    let results ← match nat? with
      | some (some c, a, e) => runParallelIO jobs (batch.map fun ins => do
          let a' := abi.args.map fun
            | .imm v => .imm v | .ptr i => .ptr i | .len i => .len i
            | .scratchPtr j => .ptr (ins.size + j) | .scratchLen j => .len (ins.size + j)
          let o ← c.run e (ins.map (Buf.mk · 0) ++ abi.scratch.map (Buf.mk .empty ·)) a'
            (rs.map fun (j, o, l) => (ins.size + j, o, l))
          return { rc := o.rc, outputs := o.outputs, mechanism := .native (toNArch a) })
      | _ =>
        if real?.isSome || pol == .nativeOnly then throwError "attest: no Realization for `{uc}`"
        if cfg.interpFuel.isNone then
          if let some irC := findInterpRealization? env uc cfg.interpRealizations then
            let _ ← ensureStd3ClosedOfTypeIn sess (mkConst irC)
              (← mkAppM ``InterpRealization #[unit])
          runQbe3ProbeBatch proc unit modE uc fn abi encs rs .interp
        else
          let irE ← kInterpTarget env unit modE uc cfg.interpRealizations
          let (fnNatE, _) := (mkApp2 (mkConst ``InterpRealization.flatNat) unit irE,
            ← ensureStd3ClosedOfTypeIn sess irE (← mkAppM ``InterpRealization #[unit]))
          let some fm ← loadFlatOnce (← kNatLit env fnNatE) | throwError "attest: bad FlatModule"
          runParallelIO jobs (batch.map fun i => match interpFlatProbeBA fm fn abi i rs fuel with
            | .ok rc o => pure { rc, outputs := o, mechanism := .interp }
            | .outOfFuel => throw (.userError s!"attest: interpreter ran out of fuel ({fuel})")
            | _ => throw (.userError "attest: verified interpreter error"))
    return results.map (·, mkConst ``True.intro)
  let mech ← match nat? with
    | some (_, a, _) => pure (.native (toNArch a))
    | none =>
      if real?.isSome || pol == .nativeOnly then throwError "attest: no Realization for `{uc}`"
      if let some irC := findInterpRealization? env uc cfg.interpRealizations then
        let _ ← ensureStd3ClosedOfTypeIn sess (mkConst irC) (← mkAppM ``InterpRealization #[unit])
      pure .interp
  runQbe3Batch proc unit modE uc fn abi encs mech

private def mkRR : ExecResult × Expr → RunResult × Expr | (r, h) => (⟨r.rc, r.outputs⟩, h)
/-- Mechanism-agnostic attested batch execution of verified `proc : NativeProc` (`0` axioms). -/
def runExecBatch (p) (b) (c : ExecConfig := {}) := runCoreBatch prodPin p none b none c
/-- Unattested `0`-axiom batch companion for parallel Stage-1 search/CEGAR with scratch reads. -/
def probeExecBatch (p) (b) (rs : ProbeSlices := #[]) (c : ExecConfig := {}) :=
  (·.map (·.1)) <$> runCoreBatch prodPin p none b (some rs) c
/-- Mechanism-agnostic attested execution of verified `proc : NativeProc` (`0` axioms). -/
def runExec (p) (i) (c : ExecConfig := {}) := (·[0]!) <$> runExecBatch p #[i] c
/-- Unattested `0`-axiom companion for Stage-1 search/CEGAR with dynamic scratch read slices. -/
def probeExec (p) (i) (rs : ProbeSlices := #[]) (c : ExecConfig := {}) :=
  (·[0]!) <$> probeExecBatch p #[i] rs c
/-- Run `proc : NativeProc` gated by `real : Realization <pinned> proc.unit` (`0` axioms). -/
def runAttested (p r : Expr) (i : Array ByteArray) :=
  (mkRR ·[0]!) <$> runCoreBatch prodPin p (some r) #[i] none {}
/-- Test-only explicit pin table entry (`attest/Test/` only; `0` minted axioms). -/
def runAttestedWith (pins : Arch → Option Name) (p r : Expr) (i : Array ByteArray) :=
  (mkRR ·[0]!) <$> runCoreBatch (fun a => (pins a).elim (throwError "attest: no pinned semantics")
    pure) p (some r) #[i] none {}
end
end LeanQbe.Attest
