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
# Dual-Mode Attestation Hook (`LeanQbeAttest`: `runAttested`, `runExec`, `probeExec`)

Supports both `verified-kernel` mode (`isVerifiedKernelMode = true`, fail-closed `evalQbe3Wp`
with `0` minted axioms `<= std3`) and `upstream-kernel` mode (`false`, stock Lean `4.38.0`,
sole production narrow observation axiom mint site repo-wide).
-/

set_option autoImplicit false
namespace LeanQbe.Attest
public meta section
open Lean Meta Std LeanQbe.Native LeanQbe.T LeanQbe.T.Native LeanQbe.T.Native.Std3Guard

/-- True when running in zero-axiom verified-kernel (`evalQbe3Wp` PHOAS JIT) mode. -/
def isVerifiedKernelMode : MetaM Bool := detectVerifiedKernelMode
/-- Pinned host-free byte-fetching semantics per host architecture, with defining module. -/
def pinnedSems : Arch → Name × Name := fun a => let m := a.casesOn `Amd64 `Arm64
  ((`LeanQbe.T ++ m) ++ `Native.byteSem, (`LeanQbe.T ++ m) ++ `Native.ByteSem)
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

private def runCoreBatch (pinOf : Arch → MetaM Name) (k? : Option Name) (proc : Expr)
    (real? : Option Expr) (batch : Array (Array ByteArray)) (rs? : Option ProbeSlices)
    (cfg : ExecConfig) : MetaM (Array (ExecResult × Expr)) := do
  let ((pol, fuel, jobs), env, proc) :=
    (← resolveExecOpts cfg, (← getEnv).setExporting false, ← instantiateMVars proc)
  if Lean.debug.skipKernelTC.get (← getOptions) then throwError "attest: `debug.skipKernelTC`"
  if ![0, 1024, 1025].contains env.header.trustLevel then throwError "attest: unexpected trustLevel"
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
  let vk ← isVerifiedKernelMode
  let chkR := !vk || rs?.isSome || real?.isSome || !cfg.realizations.isEmpty || pol == .nativeOnly
  let nat? ← match ← kSelectNativeCand env uc pol (hostArch?.map (·.casesOn .x86_64 .aarch64)) real?
      cfg.realizations, hostArch? with
    | some r, some a =>
      if !chkR then pinOf a *> pure (some (none, a, 0, .anonymous, r, r, r)) else
        let (pin, img, hfn, t, e) ← verifyReal pinOf a env sess uc fn unit fnE r
        if vk && rs?.isNone then pure (some (none, a, e, pin, r, img, hfn)) else
          match ← loadNatOnce a t with
          | .ok c => pure (some (some c, a, e, pin, r, img, hfn))
          | .error m => if real?.isNone && pol == .auto then pure none else throwError "{m}"
    | _, _ => pure none
  let chkIR (c : Name) : MetaM Unit := do
    discard <| ensureStd3ClosedOfTypeIn sess (mkConst c) (← mkAppM ``InterpRealization #[unit])
  if vk && rs?.isNone then return ← (runQbe3VerifiedExec env chkIR proc unit modE uc fn abi encs
    cfg real? pol (nat?.map fun p => p.2.1.casesOn .x86_64 .aarch64))
  let (results, ir?) ← match nat? with
    | some (some c, a, e, pin, r, img, hfn) =>
      (·, Sum.inl (pin, r, img, hfn)) <$> runParallelIO jobs (batch.map fun x => do
        let a' := abi.args.map (·.casesOn .imm .ptr .len (.ptr <| x.size + ·) (.len <| x.size + ·))
        let o ← c.run e (x.map (Buf.mk · 0) ++ abi.scratch.map (Buf.mk .empty ·)) a'
          (rs.map fun (j, o, l) => (x.size + j, o, l))
        return ⟨o.rc, o.outputs, .native (a.casesOn .x86_64 .aarch64)⟩)
    | _ =>
      if real?.isSome || pol == .nativeOnly then throwError "attest: no Realization for `{uc}`"
      if vk && cfg.interpFuel.isNone then
        return ← runQbe3VerifiedProbe env chkIR proc unit modE uc fn abi encs rs cfg
      let irE ← kInterpTarget env unit modE uc cfg.interpRealizations
      let (fnNatE, _) := (mkApp2 (mkConst ``InterpRealization.flatNat) unit irE,
        ← ensureStd3ClosedOfTypeIn sess irE (← mkAppM ``InterpRealization #[unit]))
      let some fm ← loadFlatOnce (← kNatLit env fnNatE) | throwError "attest: bad FlatModule"
      (·, Sum.inr (irE, fnNatE)) <$> runParallelIO jobs (batch.map fun i => match rs?.elim
          (interpFlatCallBA fm fn abi i fuel) (interpFlatProbeBA fm fn abi i · fuel) with
        | .ok rc o => pure { rc, outputs := o, mechanism := .interp }
        | .outOfFuel => throw (.userError s!"attest: interpreter ran out of fuel ({fuel})")
        | _ => throw (.userError "attest: verified interpreter error"))
  unless results.size == encs.size do throwError "attest: batch result size mismatch"
  if rs?.isSome then return results.map (·, mkConst ``True.intro)
  if vk then throwError "attest: verified mode cannot mint observation axioms"
  encs.zip results |>.mapM fun ((_, _, insE, hdom), r) => do
    let (obsE, fLit) := (← mkObsExpr r.rc r.outputs, mkNatLit fuel)
    let (ty, retPrf) := ir?.elim
      (fun (p, r, im, h) => (mkApp6 (mkConst ``CodeImage.Returns) im (mkConst p) fnE abiE insE obsE,
        mkApp8 (mkConst ``Realization.returns) (mkConst p) proc r h insE obsE hdom))
      fun (irE, fnN) => (mkApp3 (mkConst ``Eq [Level.one]) (mkConst ``InterpCallResult)
          (mkApp5 (mkConst ``interpFlatNatResult) fnN fnE abiE insE fLit)
          (mkApp (mkConst ``InterpCallResult.ok) obsE),
        mkApp7 (mkConst ``InterpRealization.returns) proc irE insE fLit obsE hdom)
    let ax ← mkAuxDeclName (k?.getD (if r.mechanism == .interp then `_interp_obs else `_native_obs))
    addDecl (.axiomDecl { name := ax, levelParams := [], type := ty, isUnsafe := false })
    return (r, mkApp4 (mkConst ``NativeProc.post_of_returns) proc insE obsE (retPrf (mkConst ax)))

private def mkRR : ExecResult × Expr → RunResult × Expr | (r, h) => (⟨r.rc, r.outputs⟩, h)
/-- Mechanism-agnostic attested batch execution of verified `proc : NativeProc`. -/
def runExecBatch (p) (b) (c : ExecConfig := {}) := runCoreBatch prodPin none p none b none c
/-- Unattested `0`-axiom batch companion for parallel Stage-1 search/CEGAR with scratch reads. -/
def probeExecBatch (p) (b) (rs : ProbeSlices := #[]) (c : ExecConfig := {}) :=
  (·.map (·.1)) <$> runCoreBatch prodPin none p none b (some rs) c
/-- Mechanism-agnostic attested execution of verified `proc : NativeProc` on `inputs`. -/
def runExec (p) (i) (c : ExecConfig := {}) := (·[0]!) <$> runExecBatch p #[i] c
/-- Unattested `0`-axiom companion for Stage-1 search/CEGAR with dynamic scratch read slices. -/
def probeExec (p) (i) (rs : ProbeSlices := #[]) (c : ExecConfig := {}) :=
  (·[0]!) <$> probeExecBatch p #[i] rs c
/-- Run `proc : NativeProc` gated by `real : Realization <pinned> proc.unit`. -/
def runAttested (p r : Expr) (i : Array ByteArray) :=
  (mkRR ·[0]!) <$> runCoreBatch prodPin (some `_native_obs) p (some r) #[i] none {}
/-- Test-only explicit pin table entry (`attest/Test/` only). -/
def runAttestedWith (pins : Arch → Option Name) (p r : Expr) (i : Array ByteArray) :=
  (mkRR ·[0]!) <$> runCoreBatch (fun a => (pins a).elim (throwError "attest: no pinned semantics")
    pure) (some `_native_obs_unpinned) p (some r) #[i] none {}
end
end LeanQbe.Attest
