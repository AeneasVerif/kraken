module

public import LeanQbe.T.Native.Portable
public import LeanQbe.T.Native.Image
public import LeanQbe.T.Native.InterpCodec
public meta import Lean
public meta import LeanQbeNative
public meta import LeanQbe.T.Native.Std3GuardElab
public meta import LeanQbe.T.Native.ExecConfig

/-!
# The Attestation Hook (`LeanQbeAttest`: `runAttested`, `runExec`, `probeExec`)

The only code in the tree that mints observation axioms (`1` `.axiomDecl` site). Exposes:
- `runExec`: mechanism-agnostic attested execution (`.auto`, `.nativeOnly`, `.interpOnly`,
  `.kernelOnly`) returning `ExecResult × Proof(proc.post ...)`.
- `probeExec`: unattested `0`-axiom companion for Stage-1 search/CEGAR with dynamic scratch reads.
- `runAttested` / `runAttestedWith`: backward-compatible native JIT attestation wrappers.

Fail-closed under `.auto`: any security, `Std3Guard`, pin-origin, `isDefEq`, `exported`,
`CodeImage.ofNat`, or architecture error rejects immediately without falling back.
Mints only the narrow machine/interpreter observation axiom; export, decoding, domain, and
postcondition lifting are kernel-checked via `Realization.returns` / `InterpRealization.returns`.
-/

set_option autoImplicit false
namespace LeanQbe.Attest
open LeanQbe.T LeanQbe.T.Native

/-- Kernel-evaluated export membership check. Its `BEq String` instance is fixed here. -/
@[expose] public def exported (fn : Sym) (es : List Sym) : Bool := es.contains fn

public theorem mem_of_exported {fn : Sym} {es : List Sym} (h : exported fn es = true) : fn ∈ es :=
  List.mem_of_elem_eq_true h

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
    (proc real : Expr) : MetaM (Name × Expr × Nat × Nat) := do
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
  return (pin, img, ← kNatLit env textN, ← kNatLit env offE)

private def tryNat (arch : Arch) (text entry : Nat) (inputs : Array ByteArray) (abi : NativeAbi)
    (rs : Array (Nat × Nat × Nat)) (allowFb : Bool) : MetaM (Option ExecResult) := do
  let c ← match ← (show IO (Except String Code) from do
      let p? := (← loaded.get).find? fun p => p.1 == arch && p.2.1 == text
      try .ok <$> p?.elim (do let c ← Code.load arch (decodeByteArray text)
                              loaded.modify (·.push (arch, text, c)); pure c) (pure ·.2.2)
      catch | .userError m => pure (.error m) | e => throw e) with
    | .ok c => pure c | .error m => if allowFb then return none else throwError "{m}"
  let res ← c.run entry (inputs.map (Buf.mk · 0) ++ abi.scratch.map (Buf.mk .empty ·))
    (abi.args.map fun
      | .imm v => .imm v | .ptr i => .ptr i | .len i => .len i
      | .scratchPtr j => .ptr (inputs.size + j) | .scratchLen j => .len (inputs.size + j))
    (rs.map fun (j, o, l) => (inputs.size + j, o, l))
  return some { rc := res.rc, outputs := res.outputs, mechanism := .native (toNArch arch) }

private def abiToExpr (abi : NativeAbi) : MetaM Expr := do
  let ap c e := mkApp (mkConst c) e
  let args ← mkArrayLit (mkConst ``NativeArg) <| abi.args.toList.map fun
    | .imm v => ap ``NativeArg.imm (toExpr v)
    | .ptr i => ap ``NativeArg.ptr (mkNatLit i) | .len i => ap ``NativeArg.len (mkNatLit i)
    | .scratchPtr j => ap ``NativeArg.scratchPtr (mkNatLit j)
    | .scratchLen j => ap ``NativeArg.scratchLen (mkNatLit j)
  return mkApp3 (mkConst ``NativeAbi.mk) args (toExpr abi.scratch) (toExpr abi.outs)

private def runCore (pinOf : Arch → MetaM Name) (kind? : Option Name) (proc : Expr)
    (real? : Option Expr) (inputs : Array ByteArray) (rs? : Option (Array (Nat × Nat × Nat)))
    (cfg : ExecConfig) : MetaM (ExecResult × Expr) := do
  let ((pol, fuel), env, proc) :=
    (← resolvePolicyFuel cfg, (← getEnv).setExporting false, ← instantiateMVars proc)
  let explicit? ← match real? with
    | none => ensureStd3ClosedOfType proc (mkConst ``NativeProc); pure none
    | some r =>
      let some a := hostArch? | throwError "attest: unsupported host architecture"
      ensureStd3Closed proc; let r ← instantiateMVars r
      pure (some (a, r, ← verifyReal pinOf a env proc r))
  let np c := mkApp (mkConst c) proc
  let (unit, abiE, fnE) := (np ``NativeProc.unit, np ``NativeProc.abi, np ``NativeProc.fn)
  let abi ← kNativeAbi env abiE
  unless Kernel.isDefEq env {} abiE (← abiToExpr abi) matches .ok true do throwError "attest: ABI"
  let (bsE, insE, lenOnly) ← kDomCheck env proc abiE inputs
  let .lit (.strVal fn) ← kWhnf env fnE | throwError "attest: expected string `proc.fn`"
  let (rs, modE, uc) := (← kCheckProbes abi rs? (real?.isNone && pol == .kernelOnly),
    mkApp (mkConst ``QbeUnit.mod) unit, unitConst? env unit |>.getD .anonymous)
  if real?.isNone && pol == .kernelOnly then
    let (res, obsE, prf) ← mkKernelExec env proc unit abiE bsE insE lenOnly fuel
    ensureStd3ClosedOfType prf (mkApp3 (mkConst ``NativeProc.post) proc insE obsE)
    return (res, prf)
  let nat? ← match explicit?, pol, hostArch? with
    | some (a, r, pin, img, t, e), _, _ =>
      (·.map (·, pin, r, img)) <$> tryNat a t e inputs abi rs false
    | none, .auto, some a | none, .nativeOnly, some a =>
      if let some rC := findNativeRealization? env uc (toNArch a) cfg.realizations then
        let r := mkConst rC; let (pin, img, t, e) ← verifyReal pinOf a env proc r
        (·.map (·, pin, r, img)) <$> tryNat a t e inputs abi rs (pol == .auto)
      else pure none
    | none, .nativeOnly, none => throwError "attest: unsupported host architecture"
    | _, _, _ => pure none
  let (res, kind, ir?) ← match nat? with
    | some (r, pin, realE, img) => pure (r, `_native_obs, Sum.inl (pin, realE, img))
    | none =>
      if real?.isSome || pol == .nativeOnly then throwError "attest: no Realization for `{uc}`"
      let irE ← kInterpTarget env unit modE uc cfg.interpRealizations
      ensureStd3ClosedOfType irE (← mkAppM ``InterpRealization #[unit])
      let flatNat ← kNatLit env (mkApp2 (mkConst ``InterpRealization.flatNat) unit irE)
      let fm ← if let some p := (← loadedFlat.get).find? (·.1 == flatNat) then pure p.2 else
        let some fm := decodeFlatModule flatNat | throwError "attest: bad FlatModule"
        loadedFlat.modify (·.push (flatNat, fm)); pure fm
      match rs?.elim (interpFlatCallBA fm fn abi inputs fuel)
          (interpFlatProbeBA fm fn abi inputs · fuel) with
      | .ok rc outs =>
        pure ({ rc, outputs := outs, mechanism := .interp }, `_interp_obs, Sum.inr irE)
      | .outOfFuel => throwError "attest: verified interpreter ran out of fuel ({fuel})"
      | _ => throwError "attest: verified interpreter error"
  if rs?.isSome then return (res, mkConst ``True.intro)
  let (obsE, hdom) := (← mkObsExpr res.rc res.outputs, ← mkDomProof abiE bsE lenOnly)
  ensureStd3ClosedOfType hdom (← mkEq (mkApp (np ``NativeProc.dom) insE) (mkConst ``Bool.true))
  let (ty, retPrf) ← match ir? with
    | .inl (pin, r, img) =>
      let expE ← mkAppM ``Realization.exports #[r]
      let hfn := mkApp3 (mkConst ``mem_of_exported) fnE expE (← mkEqRefl (mkConst ``Bool.true))
      ensureStd3ClosedOfType hfn (← mkAppM ``Membership.mem #[expE, fnE])
      pure (mkApp6 (mkConst ``CodeImage.Returns) img (mkConst pin) fnE abiE insE obsE,
        mkApp8 (mkConst ``Realization.returns) (mkConst pin) proc r hfn insE obsE hdom)
    | .inr irE =>
      let (fE, fn) := (mkNatLit fuel, mkApp2 (mkConst ``InterpRealization.flatNat) unit irE)
      let lhs := mkApp5 (mkConst ``interpFlatNatResult) fn fnE abiE insE fE
      pure (← mkEq lhs (mkApp (mkConst ``InterpCallResult.ok) obsE),
        mkApp7 (mkConst ``InterpRealization.returns) proc irE insE fE obsE hdom)
  let ax ← mkAuxDeclName (kind?.getD kind)
  addDecl (.axiomDecl { name := ax, levelParams := [], type := ty, isUnsafe := false })
  return (res, mkApp4 (mkConst ``NativeProc.post_of_returns) proc insE obsE (retPrf (mkConst ax)))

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
