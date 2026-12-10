module

public import LeanQbe.T.Native.Portable
public import LeanQbe.T.Native.Image
public import LeanQbe.T.Native.InterpCodec
public meta import Lean
public meta import LeanQbeNative
public meta import LeanQbe.T.Native.Std3GuardElab
public meta import LeanQbe.T.Native.ExecConfig

/-!
# The Attestation Hook (`LeanQbeAttest`: `runAttested`, `runExec`, `runExecBatch`, `probeExec`)

The only code in the tree that mints observation axioms (`1` `.axiomDecl` site). Exposes:
- `runExec` / `runExecBatch`: mechanism-agnostic attested execution (`.auto`, `.nativeOnly`,
  `.interpOnly`, `.kernelOnly`) returning `ExecResult × Proof(proc.post ...)`; `runExecBatch`
  hoists verification and `Code.load` once, runs independent calls concurrently via `runParallelIO`,
  and mints narrow observation axioms sequentially in `MetaM`.
- `probeExec` / `probeExecBatch`: unattested `0`-axiom companions with dynamic scratch reads.
- `runAttested` / `runAttestedWith`: backward-compatible native JIT attestation wrappers.

Fail-closed under `.auto`: any security, `Std3Guard`, pin-origin, `isDefEq`, `exported`,
`CodeImage.ofNat`, or architecture error rejects immediately without falling back.
-/

set_option autoImplicit false
namespace LeanQbe.Attest
public meta section
open Lean Meta LeanQbe.Native LeanQbe.T LeanQbe.T.Native LeanQbe.T.Native.Std3Guard

/-- Pinned host-free byte-fetching semantics per host architecture, with defining module. -/
def pinnedSems : Arch → Name × Name
  | .x86_64 => (`LeanQbe.T.Amd64.Native.byteSem, `LeanQbe.T.Amd64.Native.ByteSem)
  | .aarch64 => (`LeanQbe.T.Arm64.Native.byteSem, `LeanQbe.T.Arm64.Native.ByteSem)
private def toNArch : Arch → NativeArch | .x86_64 => .x86_64 | .aarch64 => .aarch64
private initialize loaded : Std.Mutex (Array (Arch × Nat × Code)) ← Std.Mutex.new #[]
/-- Number of `Code.load` calls performed in this process. -/
def loadedImages : IO Nat := loaded.atomically do return (← get).size
private initialize loadedFlat : Std.Mutex (Array (Nat × FlatModule)) ← Std.Mutex.new #[]
/-- Number of `FlatModule` decodings cached in this process. -/
def loadedFlatModules : IO Nat := loadedFlat.atomically do return (← get).size

private def prodPin (arch : Arch) : MetaM Name := do
  let ((p, m), e) := (pinnedSems arch, ← getEnv)
  if (e.getModuleIdxFor? p).bind (e.header.moduleNames[·]?) == some m then pure p
  else throwError "attest: `{p}` is not the constant defined in module `{m}`"

private abbrev RealKey := ImportStamp × Arch × Name × Name × String × Name
private initialize verifiedReals :
    Std.Mutex (Array (RealKey × Expr × Expr × Nat × Nat)) ← Std.Mutex.new #[]

private def verifyReal (pinOf : Arch → MetaM Name) (a : Arch) (env : Environment) (s : Std3Session)
    (uc : Name) (fn : String) (unit fnE r : Expr) : MetaM (Name × Expr × Expr × Nat × Nat) := do
  let (pin, isImp) := (← pinOf a, fun c => (env.getModuleIdxFor? c).isSome)
  let key? : Option RealKey := (← importStamp? env).bind fun ik => match r with
    | .const rC [] => if isImp pin && isImp rC && isImp uc &&
        (Kernel.isDefEq env {} (mkConst uc) unit matches .ok true) &&
        (Kernel.isDefEq env {} (mkStrLit fn) fnE matches .ok true)
      then some (ik, a, pin, rC, fn, uc) else none | _ => none
  if let some k := key? then if let some (_, v) ← (verifiedReals.atomically do
      return (← get).find? (·.1 == k)) then return (pin, v)
  let (uE, fE) := if key?.isSome then (mkConst uc, mkStrLit fn) else (unit, fnE)
  let s ← ensureStd3ClosedOfTypeIn s r (← mkAppM ``Realization #[mkConst pin, uE])
  let expE ← mkAppM ``Realization.exports #[r]; let img ← mkAppM ``Realization.image #[r]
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

private def loadNatOnce (arch : Arch) (text : Nat) : IO (Except String Code) := loaded.atomically do
  if let some p := (← get).find? fun p => p.1 == arch && p.2.1 == text then return .ok p.2.2
  try let c ← Code.load arch (decodeByteArray text); modify (·.push (arch, text, c)); return .ok c
  catch | .userError m => return .error m | e => throw e

private def loadFlatOnce (n : Nat) : IO (Option FlatModule) := loadedFlat.atomically do
  if let some p := (← get).find? (·.1 == n) then return some p.2
  (decodeFlatModule n).mapM fun fm => do modify (·.push (n, fm)); return fm

private def runCoreBatch (pinOf : Arch → MetaM Name) (kind? : Option Name) (proc : Expr)
    (real? : Option Expr) (batch : Array (Array ByteArray)) (rs? : Option ProbeSlices)
    (cfg : ExecConfig) : MetaM (Array (ExecResult × Expr)) := do
  let ((pol, fuel, jobs), env, proc) :=
    (← resolveExecOpts cfg, (← getEnv).setExporting false, ← instantiateMVars proc)
  let mut sess ← ensureStd3ClosedOfTypeIn default proc (mkConst ``NativeProc)
  let (unit, abiE, fnE) := (mkApp (mkConst ``NativeProc.unit) proc,
    mkApp (mkConst ``NativeProc.abi) proc, mkApp (mkConst ``NativeProc.fn) proc)
  let abi ← kNativeAbi env abiE
  unless Kernel.isDefEq env {} abiE (← abiToExpr abi) matches .ok true do throwError "attest: ABI"
  let .lit (.strVal fn) ← kWhnf env fnE | throwError "attest: expected string `proc.fn`"
  let (rs, modE, uc) := (← kCheckProbes abi rs? (real?.isNone && pol == .kernelOnly),
    mkApp (mkConst ``QbeUnit.mod) unit, unitConst? env unit |>.getD .anonymous)
  if batch.isEmpty then return #[]
  let (lenOnly, domE) := (isLenOnlyDom env proc abiE, mkApp (mkConst ``NativeProc.dom) proc)
  let mut encs : Array (Expr × Expr × Expr) := Array.mkEmpty batch.size
  for inputs in batch do
    let (bsE, insE) ← mkInputsExpr inputs; let hdom ← kDomCheckWith env proc abiE bsE insE lenOnly
    sess ← ensureStd3ClosedOfTypeIn sess hdom (← mkEq (mkApp domE insE) (mkConst ``Bool.true))
    encs := encs.push (bsE, insE, hdom)
  if real?.isNone && pol == .kernelOnly then return ← encs.mapM fun (bsE, insE, _) => do
    let (res, obsE, prf) ← mkKernelExec env proc unit abiE bsE insE lenOnly fuel
    let _ ← ensureStd3ClosedOfTypeIn sess prf (mkApp3 (mkConst ``NativeProc.post) proc insE obsE)
    return (res, prf)
  let nat? ← match ← kSelectNativeCand env uc pol (hostArch?.map toNArch) real? cfg.realizations,
      hostArch? with
    | some r, some a =>
      let (pin, img, hfn, t, e) ← verifyReal pinOf a env sess uc fn unit fnE r
      match ← loadNatOnce a t with
      | .ok c => pure (some (c, a, e, pin, r, img, hfn))
      | .error m => if real?.isNone && pol == .auto then pure none else throwError "{m}"
    | _, _ => pure none
  let (results, ir?) ← match nat? with
    | some (c, a, e, pin, r, img, hfn) =>
      (·, Sum.inl (pin, r, img, hfn)) <$> runParallelIO jobs (batch.map fun ins => do
        let a' := abi.args.map fun
          | .imm v => .imm v | .ptr i => .ptr i | .len i => .len i
          | .scratchPtr j => .ptr (ins.size + j) | .scratchLen j => .len (ins.size + j)
        let o ← c.run e (ins.map (Buf.mk · 0) ++ abi.scratch.map (Buf.mk .empty ·)) a'
          (rs.map fun (j, o, l) => (ins.size + j, o, l))
        return { rc := o.rc, outputs := o.outputs, mechanism := .native (toNArch a) })
    | none =>
      if real?.isSome || pol == .nativeOnly then throwError "attest: no Realization for `{uc}`"
      let irE ← kInterpTarget env unit modE uc cfg.interpRealizations
      let _ ← ensureStd3ClosedOfTypeIn sess irE (← mkAppM ``InterpRealization #[unit])
      let fnNatE := mkApp2 (mkConst ``InterpRealization.flatNat) unit irE
      let some fm ← loadFlatOnce (← kNatLit env fnNatE) | throwError "attest: bad FlatModule"
      let res ← runParallelIO jobs <| batch.map fun ins =>
        match rs?.elim (interpFlatCallBA fm fn abi ins fuel)
            (interpFlatProbeBA fm fn abi ins · fuel) with
        | .ok rc outs => pure { rc, outputs := outs, mechanism := .interp }
        | .outOfFuel => throw (.userError s!"attest: interpreter ran out of fuel ({fuel})")
        | _ => throw (.userError "attest: verified interpreter error")
      pure (res, Sum.inr (irE, fnNatE))
  unless results.size == encs.size do throwError "attest: batch result size mismatch"
  if rs?.isSome then return results.map (·, mkConst ``True.intro)
  encs.zip results |>.mapM fun ((_, insE, hdom), res) => do
    let obsE ← mkObsExpr res.rc res.outputs
    let (ty, retPrf) ← match ir? with
      | .inl (pin, r, img, hfn) =>
        pure (mkApp6 (mkConst ``CodeImage.Returns) img (mkConst pin) fnE abiE insE obsE,
          mkApp8 (mkConst ``Realization.returns) (mkConst pin) proc r hfn insE obsE hdom)
      | .inr (irE, fnNatE) => pure (mkApp3 (mkConst ``Eq [Level.one]) (mkConst ``InterpCallResult)
          (mkApp5 (mkConst ``interpFlatNatResult) fnNatE fnE abiE insE (mkNatLit fuel))
          (mkApp (mkConst ``InterpCallResult.ok) obsE),
          mkApp7 (mkConst ``InterpRealization.returns) proc irE insE (mkNatLit fuel) obsE hdom)
    let ax ← mkAuxDeclName <| kind?.getD <| match res.mechanism with
      | .native _ => `_native_obs | _ => `_interp_obs
    addDecl (.axiomDecl { name := ax, levelParams := [], type := ty, isUnsafe := false })
    return (res, mkApp4 (mkConst ``NativeProc.post_of_returns) proc insE obsE (retPrf (mkConst ax)))

private def mkRR : ExecResult × Expr → RunResult × Expr | (r, h) => (⟨r.rc, r.outputs⟩, h)
/-- Mechanism-agnostic attested batch execution of verified `proc : NativeProc` in parallel. -/
def runExecBatch (p : Expr) (b : Array (Array ByteArray)) (c : ExecConfig := {}) :=
  runCoreBatch prodPin none p none b none c
/-- Unattested `0`-axiom batch companion for parallel Stage-1 search/CEGAR with scratch reads. -/
def probeExecBatch (p : Expr) (b : Array (Array ByteArray)) (rs : ProbeSlices := #[])
    (c : ExecConfig := {}) := (·.map (·.1)) <$> runCoreBatch prodPin none p none b (some rs) c
/-- Mechanism-agnostic attested execution of verified `proc : NativeProc` on `inputs`. -/
def runExec (p : Expr) (i : Array ByteArray) (c : ExecConfig := {}) :=
  (·[0]!) <$> runExecBatch p #[i] c
/-- Unattested `0`-axiom companion for Stage-1 search/CEGAR with dynamic scratch read slices. -/
def probeExec (p : Expr) (i : Array ByteArray) (rs : ProbeSlices := #[]) (c : ExecConfig := {}) :=
  (·[0]!) <$> probeExecBatch p #[i] rs c
/-- Run `proc : NativeProc` natively through `real : Realization <pinned> proc.unit`. -/
def runAttested (p r : Expr) (i : Array ByteArray) :=
  (mkRR ·[0]!) <$> runCoreBatch prodPin (some `_native_obs) p (some r) #[i] none {}
/-- Test-only explicit pin table entry (`attest/Test/` only); mints `_native_obs_unpinned`. -/
def runAttestedWith (pins : Arch → Option Name) (p r : Expr) (i : Array ByteArray) :=
  (mkRR ·[0]!) <$> runCoreBatch (fun a => (pins a).elim (throwError "attest: no pinned semantics")
    pure) (some `_native_obs_unpinned) p (some r) #[i] none {}
end
end LeanQbe.Attest
