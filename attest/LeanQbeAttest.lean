module

public import LeanQbe.T.Native.Portable
public import LeanQbe.T.Native.Image
public meta import Lean
public meta import LeanQbeNative
public meta import LeanQbe.T.Native.Std3GuardElab
public meta import LeanQbe.T.Native.ExecConfig
public meta import LeanQbe.T.Native.InterpCodec

/-!
# The Attestation Hook (`LeanQbeAttest`: `runAttested`, `runExec`, `probeExec`)

The only code in the tree that mints observation axioms (`1` `.axiomDecl` site). Exposes:
- `runExec`: mechanism-agnostic attested execution (`.auto`, `.nativeOnly`, `.interpOnly`,
  `.kernelOnly`) returning `ExecResult × Proof(proc.post ...)`.
- `probeExec`: unattested `0`-axiom companion for Stage-1 search/CEGAR with dynamic scratch reads.
- `runAttested` / `runAttestedWith`: backward-compatible native JIT attestation wrappers.

Fail-closed under `.auto`: any security, `Std3Guard`, pin-origin, `isDefEq`, `exported`,
`CodeImage.ofNat`, or architecture error rejects immediately without falling back.
-/

set_option autoImplicit false
namespace LeanQbe.Attest
open LeanQbe.T LeanQbe.T.Native

/-- Kernel-evaluated export membership check. Its `BEq String` instance is fixed here. -/
@[expose] public def exported (fn : Sym) (es : List Sym) : Bool := es.contains fn

public meta section
open Lean Meta LeanQbe.Native Std3Guard

/-- Pinned host-free byte-fetching semantics per host architecture, with defining module. -/
def pinnedSems : Arch → Name × Name
  | .x86_64 => (`LeanQbe.T.Amd64.Native.byteSem, `LeanQbe.T.Amd64.Native.ByteSem)
  | .aarch64 => (`LeanQbe.T.Arm64.Native.byteSem, `LeanQbe.T.Arm64.Native.ByteSem)

private def toNArch : Arch → NativeArch | .x86_64 => .x86_64 | .aarch64 => .aarch64
private initialize loaded : IO.Ref (Array (Arch × Nat × Code)) ← IO.mkRef #[]
/-- Number of `Code.load` calls performed in this process. -/
def loadedImages : IO Nat := return (← loaded.get).size
private initialize loadedFlat : IO.Ref (Array (Nat × FlatModule)) ← IO.mkRef #[]
/-- Number of `FlatModule` decodings cached in this process. -/
def loadedFlatModules : IO Nat := return (← loadedFlat.get).size

private def prodPin (arch : Arch) : MetaM Name := do
  let ((pin, mod), env) := (pinnedSems arch, ← getEnv)
  unless (env.getModuleIdxFor? pin).bind (env.header.moduleNames[·]?) == some mod do
    throwError "attest: `{pin}` is not the constant defined in module `{mod}`"
  return pin

private def verifyReal (pinOf : Arch → MetaM Name) (arch : Arch) (env : Environment)
    (proc real : Expr) : MetaM (Nat × Nat) := do
  let (pin, fnE) := (← pinOf arch, mkApp (mkConst ``NativeProc.fn) proc)
  ensureStd3ClosedOfType real
    (← mkAppM ``Realization #[mkConst pin, mkApp (mkConst ``NativeProc.unit) proc])
  kBoolTrue env "the procedure is not an export of the realization"
    (mkApp2 (mkConst ``exported) fnE (← mkAppM ``Realization.exports #[real]))
  let img ← mkAppM ``Realization.image #[real]
  let (``CodeImage.mk, #[archE, textE, _]) := (← kWhnf env img).getAppFnArgs
    | throwError "attest: the image is not a `CodeImage` literal"
  let aC := if arch == .x86_64 then ``NativeArch.x86_64 else ``NativeArch.aarch64
  unless (← kWhnf env archE).isConstOf aC do throwError "attest: not for the host architecture"
  let .app (.const ``decodeByteArray _) textN := textE.consumeMData
    | throwError "attest: the image text is not `decodeByteArray` of a literal (`CodeImage.ofNat`)"
  let ent ← kWhnf env (mkApp2 (mkConst ``CodeImage.entry?) img fnE)
  let (``Option.some, #[_, offE]) := ent.getAppFnArgs | throwError "attest: no entry in image"
  return (← kNatLit env textN, ← kNatLit env offE)

private def tryNat (arch : Arch) (text entry : Nat) (inputs : Array ByteArray) (abi : NativeAbi)
    (rs : Array (Nat × Nat × Nat)) (allowFb : Bool) : MetaM (Option ExecResult) := do
  let c ← match ← (show IO (Except String Code) from do
      let p? := (← loaded.get).find? fun p => p.1 == arch && p.2.1 == text
      try .ok <$> p?.elim (do let c ← Code.load arch (decodeByteArray text)
                              loaded.modify (·.push (arch, text, c)); pure c) (pure ·.2.2)
      catch | .userError m => pure (.error m) | e => throw e) with
    | .ok c => pure c | .error m => if allowFb then return none else throwError "{m}"
  let bufs := inputs.map (Buf.mk · 0) ++ abi.scratch.map (Buf.mk .empty ·)
  let cvt : NativeArg → Arg
    | .imm v => .imm v | .ptr i => .ptr i | .len i => .len i
    | .scratchPtr j => .ptr (inputs.size + j) | .scratchLen j => .len (inputs.size + j)
  let res ← c.run entry bufs (abi.args.map cvt) (rs.map fun (j, o, l) => (inputs.size + j, o, l))
  return some { rc := res.rc, outputs := res.outputs, mechanism := .native (toNArch arch) }

private def runCore (pinOf : Arch → MetaM Name) (kind? : Option Name) (proc : Expr)
    (real? : Option Expr) (inputs : Array ByteArray) (rs? : Option (Array (Nat × Nat × Nat)))
    (cfg : ExecConfig) : MetaM (ExecResult × Expr) := do
  let ((pol, fuel), env, proc) :=
    (← resolvePolicyFuel cfg, (← getEnv).setExporting false, ← instantiateMVars proc)
  let explicit? ← match real? with
    | some r =>
      let some a := hostArch? | throwError "attest: unsupported host architecture"
      ensureStd3Closed proc
      some <$> Prod.mk a <$> verifyReal pinOf a env proc (← instantiateMVars r)
    | none => ensureStd3ClosedOfType proc (mkConst ``NativeProc); pure none
  let (unit, abiE, fnE, maxE) := (mkApp (mkConst ``NativeProc.unit) proc,
    mkApp (mkConst ``NativeProc.abi) proc, mkApp (mkConst ``NativeProc.fn) proc,
    mkConst ``maxNativeArenaBytes)
  let kL f := do kListElems env (← mkAppM ``Array.toList #[mkApp (mkConst f) abiE])
  let args ← (← kL ``NativeAbi.args).mapM (kNativeArg env)
  let scr ← (← kL ``NativeAbi.scratch).mapM (kNatLit env)
  let outs ← (← kL ``NativeAbi.outs).mapM fun e => do
    let (``Prod.mk, #[_, _, jE, lE]) := (← kWhnf env e).getAppFnArgs | throwError "attest: bad out"
    let (j, len) := (← kNatLit env jE, ← kNatLit env lE)
    if j < scr.size then pure (j, len) else throwError "attest: output slice {j} out of range"
  let (bsE, dom) := (← mkSizedBytesArray inputs, mkApp (mkConst ``NativeProc.dom) proc)
  let (insE, lenOnly) := (mkApp (mkConst ``sizedInputs) bsE,
    (Kernel.isDefEq env {} dom (mkApp2 (mkConst ``nativeArenaDom) abiE maxE)) matches .ok true)
  kBoolTrue env "the input is outside the procedure's domain" <|
    if lenOnly then mkApp3 (mkConst ``nativeArenaDomSized) abiE bsE maxE else mkApp dom insE
  let .lit (.strVal fn) ← kWhnf env fnE | throwError "attest: expected string `proc.fn`"
  let (abi, defRs) : NativeAbi × _ := (⟨args, scr, outs⟩, outs.map fun (j, l) => (j, 0, l))
  let (rs, modE, uc) :=
    (rs?.getD defRs, mkApp (mkConst ``QbeUnit.mod) unit, unitConst? env unit |>.getD .anonymous)
  for (j, o, l) in rs do if scr.size ≤ j || scr[j]! < o + l then throwError "attest: bad probe {j}"
  if real?.isNone && pol == .kernelOnly then
    unless rs?.isNone || rs == defRs do throwError "attest: probe .kernelOnly slice mismatch"
    kBoolTrue env "the module has externs"
      (← mkAppM ``List.isEmpty #[mkApp (mkConst ``Module.externs) modE])
    let (res, obsE, prf) ← mkKernelExec env proc unit abiE bsE insE lenOnly fuel
    ensureStd3ClosedOfType prf (mkApp3 (mkConst ``NativeProc.post) proc insE obsE)
    return (res, prf)
  let out? ← match explicit?, pol, hostArch? with
    | some (arch, t, e), _, _ => tryNat arch t e inputs abi rs false
    | none, .auto, some a | none, .nativeOnly, some a =>
      if let some rC := findNativeRealization? env uc (toNArch a) cfg.realizations then
        let (t, e) ← verifyReal pinOf a env proc (mkConst rC)
        tryNat a t e inputs abi rs (pol == .auto)
      else pure none
    | none, .nativeOnly, none => throwError "attest: unsupported host architecture"
    | _, _, _ => pure none
  let res ← match out? with
    | some r => pure r
    | none =>
      if real?.isSome || pol == .nativeOnly then throwError "attest: no Realization for `{uc}`"
      let flatNat ← match findInterpRealization? env uc cfg.interpRealizations with
        | some irC => ensureStd3ClosedOfType (mkConst irC) (← mkAppM ``InterpRealization #[unit])
                      kNatLit env (mkApp2 (mkConst ``InterpRealization.flatNat) unit (mkConst irC))
        | none =>
          kBoolTrue env "the module has externs"
            (← mkAppM ``List.isEmpty #[mkApp (mkConst ``Module.externs) modE])
          kNatLit env (mkApp (mkConst ``encodeModuleToNat) modE)
      let fm ← if let some p := (← loadedFlat.get).find? (·.1 == flatNat) then pure p.2 else
        let some fm := decodeFlatModule flatNat | throwError "attest: bad FlatModule"
        loadedFlat.modify (·.push (flatNat, fm)); pure fm
      match rs?.elim (interpFlatCallBA fm fn abi inputs fuel)
          (interpFlatProbeBA fm fn abi inputs · fuel) with
      | .ok rc outs => pure { rc, outputs := outs, mechanism := .interp }
      | .outOfFuel => throwError "attest: verified interpreter ran out of fuel ({fuel})"
      | _ => throwError "attest: verified interpreter error"
  if rs?.isSome then return (res, mkConst ``True.intro)
  let obsE ← mkObsExpr res.rc res.outputs
  let k := kind?.getD (if res.mechanism matches .native _ then `_native_obs else `_interp_obs)
  let ax ← mkAuxDeclName k; let ty := mkApp3 (mkConst ``NativeProc.Returns) proc insE obsE
  addDecl (.axiomDecl { name := ax, levelParams := [], type := ty, isUnsafe := false })
  return (res, mkApp4 (mkConst ``NativeProc.post_of_returns) proc insE obsE (mkConst ax))

private def mkRR : ExecResult × Expr → RunResult × Expr | (r, h) => (⟨r.rc, r.outputs⟩, h)
/-- Mechanism-agnostic attested execution of verified `proc : NativeProc` on `inputs`. -/
def runExec (proc : Expr) (inputs : Array ByteArray) (cfg : ExecConfig := {}) :
    MetaM (ExecResult × Expr) := runCore prodPin none proc none inputs none cfg
/-- Unattested `0`-axiom companion for Stage-1 search/CEGAR with dynamic scratch read slices. -/
def probeExec (proc : Expr) (inputs : Array ByteArray) (reads : Array (Nat × Nat × Nat) := #[])
    (cfg : ExecConfig := {}) : MetaM ExecResult :=
  (·.1) <$> runCore prodPin none proc none inputs (some reads) cfg
/-- Run `proc : NativeProc` natively through `real : Realization <pinned> proc.unit`. -/
def runAttested (proc real : Expr) (inputs : Array ByteArray) : MetaM (RunResult × Expr) :=
  mkRR <$> runCore prodPin (some `_native_obs) proc (some real) inputs none {}
/-- Test-only explicit pin table entry (`attest/Test/` only); mints `_native_obs_unpinned`. -/
def runAttestedWith (pins : Arch → Option Name) (proc real : Expr) (inputs : Array ByteArray) :
    MetaM (RunResult × Expr) :=
  let p a := match pins a with | some s => pure s | none => throwError "attest: no pinned semantics"
  mkRR <$> runCore p (some `_native_obs_unpinned) proc (some real) inputs none {}
end
end LeanQbe.Attest
