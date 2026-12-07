module

public import LeanQbe.T.Native.Spec
public meta import Lean
public meta import LeanQbe.T.Native.Spec
public meta import LeanQbe.T.Native.NatBytes
meta import LeanQbe.T.Native.Portable
meta import LeanQbe.T.Native.InterpCodec

/-!
# Execution Policy, Options & Realization Registries (`LeanQbe.T.Native.ExecConfigElab`)

Elaboration/option/registry engine for `LeanQbe.T.Native.ExecConfig` (`0` ISA imports, `0`
`LeanQbeNative` imports, `0` minted axioms, `0` `@[extern]`, `<= std3` where non-meta).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Native

/-- Execution policy selecting among native JIT, compiled interpreter, and kernel reduction. -/
inductive ExecPolicy where
  | auto
  | nativeOnly
  | interpOnly
  | kernelOnly
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Execution mechanism that actually ran a `NativeProc` call (telemetry only). -/
inductive ExecMechanism where
  | native (arch : NativeArch)
  | interp
  | interpHook
  | kernel
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Mechanism-agnostic execution result returned by `runExec` and `probeExec`. -/
structure ExecResult where
  rc : UInt64
  outputs : Array ByteArray := #[]
  mechanism : ExecMechanism := .interp
  deriving Inhabited

/-- Per-call execution overrides for `runExec`, `probeExec`, and batch variants. -/
structure ExecConfig where
  policy : Option ExecPolicy := none
  interpFuel : Option Nat := none
  realizations : Array Lean.Name := #[]
  interpRealizations : Array Lean.Name := #[]
  maxJobs : Option Nat := none
  deriving Repr, Inhabited

/-- Attribute registering a native `Realization sem unit` declaration for `runExec`. -/
syntax (name := nativeRealAttr) "native_realization" (ppSpace ident (ppSpace ident)?)? : attr

/-- Attribute registering an `InterpRealization unit` declaration for `runExec`. -/
syntax (name := interpRealAttr) "interp_realization" (ppSpace ident)? : attr

end LeanQbe.T.Native

end

public meta section

namespace LeanQbe.T.Native

open Lean Elab Meta

/-- Parse string option values for `leanqbe.exec.policy`. -/
def ExecPolicy.ofString? : String → Option ExecPolicy
  | "auto" => some .auto
  | "native" | "nativeOnly" => some .nativeOnly
  | "interp" | "interpOnly" => some .interpOnly
  | "kernel" | "kernelOnly" => some .kernelOnly
  | _ => none

/-- Global execution policy option (`auto`, `native`, `interp`, or `kernel`). -/
register_option leanqbe.exec.policy : String := {
  defValue := "auto"
  descr := "Execution policy for LeanQbe.Attest (auto, native, interp, or kernel)"
}

/-- Default step fuel for the compiled verified QBE interpreter fallback. -/
register_option leanqbe.exec.interpFuel : Nat := {
  defValue := 100000000
  descr := "Default fuel for LeanQbe.Attest verified interpreter execution"
}

/-- Default maximum concurrent worker tasks for `runExecBatch` / `probeExecBatch`. -/
register_option leanqbe.exec.jobs : Nat := {
  defValue := 16
  descr := "Default maximum parallel tasks for LeanQbe.Attest batch execution"
}

/-- Entry in the untrusted `@[native_realization]` discovery registry. -/
structure NativeRealEntry where
  unitConst : Name
  arch : NativeArch
  realConst : Name
  deriving BEq, Repr, Inhabited

/-- Entry in the untrusted `@[interp_realization]` discovery registry. -/
structure InterpRealEntry where
  unitConst : Name
  irealConst : Name
  deriving BEq, Repr, Inhabited

/-- Persistent registry of `@[native_realization]` declarations (untrusted discovery hints). -/
initialize nativeRealExt :
    SimplePersistentEnvExtension NativeRealEntry (Array NativeRealEntry) ←
  registerSimplePersistentEnvExtension {
    name := `LeanQbe.T.Native.nativeRealExt
    addEntryFn := fun arr e => arr.push e
    addImportedFn := fun xss => xss.foldl (init := #[]) (· ++ ·)
  }

/-- Persistent registry of `@[interp_realization]` declarations (untrusted discovery hints). -/
initialize interpRealExt :
    SimplePersistentEnvExtension InterpRealEntry (Array InterpRealEntry) ←
  registerSimplePersistentEnvExtension {
    name := `LeanQbe.T.Native.interpRealExt
    addEntryFn := fun arr e => arr.push e
    addImportedFn := fun xss => xss.foldl (init := #[]) (· ++ ·)
  }

/-- Extract the exact zero-argument constant name of a `QbeUnit` expression (or
`NativeProc.unit p`) without stripping application arguments or unfolding named `QbeUnit`
definitions such as `collatzUnit`. -/
partial def unitConst? (env : Environment) (e : Lean.Expr) : Option Name :=
  let env' := env.setExporting false
  let e' := e.consumeMData.headBeta
  match e' with
  | .letE _ _ v b _ => unitConst? env (b.instantiate1 v)
  | .proj ``NativeProc 0 p =>
    match Kernel.whnf env' {} p |>.toOption with
    | some wh => match wh.getAppFnArgs with
      | (``NativeProc.mk, args) => args[0]?.bind (unitConst? env)
      | _ => none
    | none => none
  | .const c [] => if c == ``QbeUnit.mk then none else some c
  | _ =>
    if e'.isAppOfArity ``NativeProc.unit 1 then
      match Kernel.whnf env' {} e'.appArg! |>.toOption with
      | some wh => match wh.getAppFnArgs with
        | (``NativeProc.mk, args) => args[0]?.bind (unitConst? env)
        | _ => none
      | none => none
    else
      match Kernel.whnf env' {} e' |>.toOption with
      | some wh =>
        if wh == e' then none
        else match wh.consumeMData with
          | .const c [] => if c == ``QbeUnit.mk then none else some c
          | _ => none
      | none => none

private def semArch? (env : Environment) (sem : Lean.Expr) : Option NativeArch :=
  let env' := env.setExporting false
  match Kernel.whnf env' {} (mkApp (mkConst ``NativeSem.arch) sem) |>.toOption with
  | some wh =>
    if wh.isConstOf ``NativeArch.x86_64 then some .x86_64
    else if wh.isConstOf ``NativeArch.aarch64 then some .aarch64
    else none
  | none => none

private def whnfTypeAppArgs? (env : Environment) (ty : Lean.Expr) :
    Option (Name × Array Lean.Expr) :=
  let env' := env.setExporting false
  match ty.consumeMData.getAppFnArgs with
  | (c, args) =>
    if c == ``Realization || c == ``InterpRealization then some (c, args)
    else match Kernel.whnf env' {} ty |>.toOption with
      | some wh => some wh.getAppFnArgs
      | none => none

private def nativeOverrideMatches (env : Environment) (unitConst : Name) (arch : NativeArch)
    (c : Name) : Bool :=
  let env' := env.setExporting false
  match env'.find? c with
  | none => true
  | some ci =>
    match whnfTypeAppArgs? env ci.type with
    | some (``Realization, #[sem, u]) =>
      let unitOk := match unitConst? env u with
        | some uC => uC == unitConst
        | none => true
      let archOk := match semArch? env sem with
        | some a => a == arch
        | none => true
      unitOk && archOk
    | _ => true

private def interpOverrideMatches (env : Environment) (unitConst : Name) (c : Name) : Bool :=
  let env' := env.setExporting false
  match env'.find? c with
  | none => true
  | some ci =>
    match whnfTypeAppArgs? env ci.type with
    | some (``InterpRealization, #[u]) =>
      match unitConst? env u with
      | some uC => uC == unitConst
      | none => true
    | _ => true

/-- Look up a candidate `Realization` constant for `(unitConst, arch)` from explicit overrides
first and then `@[native_realization]` entries (newest first). Strictly an untrusted hint. -/
def findNativeRealization? (env : Environment) (unitConst : Name) (arch : NativeArch)
    (overrides : Array Name := #[]) : Option Name :=
  if let some c := overrides.find? (nativeOverrideMatches env unitConst arch) then
    some c
  else
    let entries := nativeRealExt.getState env
    entries.reverse.findSome? fun e =>
      if e.unitConst == unitConst && e.arch == arch then some e.realConst else none

/-- Look up a candidate `InterpRealization` constant for `unitConst` from explicit overrides
first and then `@[interp_realization]` entries (newest first). Strictly an untrusted hint. -/
def findInterpRealization? (env : Environment) (unitConst : Name)
    (overrides : Array Name := #[]) : Option Name :=
  if let some c := overrides.find? (interpOverrideMatches env unitConst) then
    some c
  else
    let entries := interpRealExt.getState env
    entries.reverse.findSome? fun e =>
      if e.unitConst == unitConst then some e.irealConst else none

/-- Resolve active `ExecPolicy` from `cfg.policy` override or `leanqbe.exec.policy` option. -/
def resolvePolicy (opts : Options) (cfg : ExecConfig := {}) : Except String ExecPolicy :=
  if let some p := cfg.policy then
    .ok p
  else
    let s := leanqbe.exec.policy.get opts
    match ExecPolicy.ofString? s with
    | some p => .ok p
    | none =>
      .error s!"leanqbe.exec.policy: invalid policy `{s}` (expected auto, native, interp, kernel)"

/-- Resolve interpreter fuel from `cfg.interpFuel` override or `leanqbe.exec.interpFuel` option. -/
def resolveFuel (opts : Options) (cfg : ExecConfig := {}) : Nat :=
  cfg.interpFuel.getD (leanqbe.exec.interpFuel.get opts)

/-- Resolve parallel job cap from `cfg.maxJobs` override or `leanqbe.exec.jobs` option. -/
def resolveJobs (opts : Options) (cfg : ExecConfig := {}) : Nat :=
  cfg.maxJobs.getD (leanqbe.exec.jobs.get opts)

private def parseNativeAttrArch? : Name → Option NativeArch
  | `x86_64 | `NativeArch.x86_64 => some .x86_64
  | `aarch64 | `NativeArch.aarch64 => some .aarch64
  | _ => none

initialize registerBuiltinAttribute {
  ref := by exact decl_name%
  name := `nativeRealAttr
  descr := "Register a native `Realization sem unit` constant for `LeanQbe.Attest.runExec`"
  applicationTime := .afterTypeChecking
  add := fun decl stx kind => do
    unless kind == .global do
      throwError "native_realization: attribute must be global"
    let env ← getEnv
    let env' := env.setExporting false
    let some ci := env'.find? decl | throwError "native_realization: unknown `{decl}`"
    let some (``Realization, #[sem, u]) := whnfTypeAppArgs? env ci.type
      | throwError "native_realization: `{decl}` must have type `Realization sem unit`"
    let explicitArch ← if stx[1].isNone then pure none else
      match parseNativeAttrArch? stx[1][0].getId with
      | some a => pure (some a)
      | none => throwError
          "native_realization: expected `x86_64` or `aarch64`, got `{stx[1][0].getId}`"
    let explicitUnit ← if stx[1].isNone || stx[1][1].isNone then pure none else
      some <$> Elab.realizeGlobalConstNoOverloadWithInfo stx[1][1][0]
    let some unitConst := explicitUnit.orElse (fun _ => unitConst? env u)
      | throwError "native_realization: cannot determine `QbeUnit` constant for `{decl}`"
    let some arch := explicitArch.orElse (fun _ => semArch? env sem)
      | throwError "native_realization: cannot determine `NativeArch` for `{decl}`"
    setEnv (nativeRealExt.addEntry env { unitConst, arch, realConst := decl })
}

initialize registerBuiltinAttribute {
  ref := by exact decl_name%
  name := `interpRealAttr
  descr := "Register an `InterpRealization unit` constant for `LeanQbe.Attest.runExec`"
  applicationTime := .afterTypeChecking
  add := fun decl stx kind => do
    unless kind == .global do
      throwError "interp_realization: attribute must be global"
    let env ← getEnv
    let env' := env.setExporting false
    let some ci := env'.find? decl | throwError "interp_realization: unknown `{decl}`"
    let some (``InterpRealization, #[u]) := whnfTypeAppArgs? env ci.type
      | throwError "interp_realization: `{decl}` must have type `InterpRealization unit`"
    let explicitUnit ← if stx[1].isNone then pure none else
      some <$> Elab.realizeGlobalConstNoOverloadWithInfo stx[1][0]
    let some unitConst := explicitUnit.orElse (fun _ => unitConst? env u)
      | throwError "interp_realization: cannot determine `QbeUnit` constant for `{decl}`"
    setEnv (interpRealExt.addEntry env { unitConst, irealConst := decl })
}

/-- Dynamic scratch read-slice descriptors `(scratchIdx, byteOffset, byteLen)` for `probeExec`. -/
abbrev ProbeSlices := Array (Nat × Nat × Nat)

/-- Trust-bearing `.interp` accelerator hook `(uc, flatNat, fn, abi, inputs) ↦ (rc, outs)`.
Minted observations are tagged `_interp_hook_obs` with existential fuel. -/
abbrev InterpHookFn :=
  Name → Nat → String → NativeAbi → Array ByteArray → IO (Option (UInt64 × Array ByteArray))

-- BEGIN TCB_RUNTIME_ENCODE
-- Trusted runtime-to-term helpers connected to `LeanQbeAttest` observation axioms;
-- guarded by `native/check.sh` (line cap and same bans as `attest/LeanQbeAttest.lean`).

/-- Kernel-check and reduce `e` to WHNF in `env`. -/
def kWhnf (env : Environment) (e : Lean.Expr) : MetaM Lean.Expr := do
  match Kernel.check env {} e *> Kernel.whnf env {} e with
  | .ok v => pure v | .error ex => throwError "attest: {ex.toMessageData (← getOptions)}"

/-- Kernel-reduce `e` to a `Nat` literal. -/
def kNatLit (env : Environment) (e : Lean.Expr) : MetaM Nat := do
  match ← kWhnf env e with
  | .lit (.natVal n) => pure n | .const ``Nat.zero _ => pure 0
  | v => throwError "attest: expected Nat literal, got{indentExpr v}"

/-- Encode `Array ByteArray` as a canonical `Array SizedBytes` literal expression. -/
def mkSizedBytesArray (bas : Array ByteArray) : MetaM Lean.Expr :=
  mkArrayLit (mkConst ``SizedBytes) (bas.toList.map fun b =>
    mkApp2 (mkConst ``SizedBytes.mk) (mkRawNatLit b.size) (mkRawNatLit (encodeByteArray b)))

/-- Encode runtime `inputs` as `(bsE : Array SizedBytes, insE := sizedInputs bsE)`. -/
def mkInputsExpr (inputs : Array ByteArray) : MetaM (Lean.Expr × Lean.Expr) := do
  let bsE ← mkSizedBytesArray inputs; return (bsE, mkApp (mkConst ``sizedInputs) bsE)

/-- Encode `(rc, outs)` as a canonical `NativeObs` literal expression over `SizedBytes`. -/
def mkObsExpr (rc : UInt64) (outs : Array ByteArray) : MetaM Lean.Expr := do
  return mkApp2 (mkConst ``NativeObs.mk) (mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64)
    (mkNatLit rc.toNat)) (mkApp (mkConst ``sizedOutputs) (← mkSizedBytesArray outs))

/-- Encode a runtime `NativeAbi` as a canonical `NativeAbi` expression for kernel round-trip. -/
def abiToExpr (abi : NativeAbi) : MetaM Lean.Expr := do
  let ap c e := mkApp (mkConst c) e
  let args ← mkArrayLit (mkConst ``NativeArg) <| abi.args.toList.map fun
    | .imm v => ap ``NativeArg.imm (toExpr v) | .ptr i => ap ``NativeArg.ptr (mkNatLit i)
    | .len i => ap ``NativeArg.len (mkNatLit i) | .scratchPtr j => ap ``NativeArg.scratchPtr
      (mkNatLit j) | .scratchLen j => ap ``NativeArg.scratchLen (mkNatLit j)
  return mkApp3 (mkConst ``NativeAbi.mk) args (toExpr abi.scratch) (toExpr abi.outs)

/-- Validate optional probe read slices against `abi.scratch`, defaulting to `abi.outs`. -/
def kCheckProbes (a : NativeAbi) (r? : Option ProbeSlices) (k : Bool) : MetaM ProbeSlices := do
  let defRs := a.outs.map fun (j, l) => (j, 0, l); let rs := r?.getD defRs
  for (j, o, l) in rs do
    if a.scratch.size ≤ j || a.scratch[j]! < o + l then throwError "attest: bad probe {j}"
  if k && !(r?.isNone || rs == defRs) then throwError "attest: .kernelOnly slice mismatch"
  return rs

/-- Try a trust-bearing `.interp` hook after verifying `unit ≡ mkConst uc` and ABI output shapes.
Returns `.inl res` (`mechanism := .interpHook`) on hit or `.inr flatNat` on miss. -/
def tryInterpHook (h? : Option InterpHookFn) (env : Environment) (unit : Lean.Expr) (uc : Name)
    (fnNatE : Lean.Expr) (fn : String) (abi : NativeAbi) (ins : Array ByteArray) :
    MetaM (Sum ExecResult Nat) := do
  let chk (r : UInt64 × Array ByteArray) : MetaM ExecResult := do
    unless r.2.size == abi.outs.size && (r.2.zip abi.outs).all fun (b, (_, l)) => b.size == l do
      throwError "attest: interp hook output shape mismatch"
    return { rc := r.1, outputs := r.2, mechanism := .interpHook }
  let ok := uc != .anonymous && (Kernel.isDefEq env {} unit (mkConst uc) matches .ok true)
  if ok then if let some r ← h?.elim (pure none) (· uc 0 fn abi ins) then return .inl (← chk r)
  let n ← kNatLit env fnNatE
  match ← h?.elim (pure none) (· (if ok then uc else .anonymous) n fn abi ins) with
  | some r => return .inl (← chk r) | none => return .inr n

-- END TCB_RUNTIME_ENCODE

/-- Kernel-reduce `e` to a `NativeArg`. -/
def kNativeArg (env : Environment) (e : Lean.Expr) : MetaM NativeArg := do
  let .app (.const c _) a ← kWhnf env e | throwError "attest: malformed ABI argument"
  let n ← kNatLit env (if c == ``NativeArg.imm then mkApp (mkConst ``UInt64.toNat) a else a)
  match c with
  | ``NativeArg.imm => pure (.imm n.toUInt64) | ``NativeArg.ptr => pure (.ptr n)
  | ``NativeArg.len => pure (.len n) | ``NativeArg.scratchPtr => pure (.scratchPtr n)
  | ``NativeArg.scratchLen => pure (.scratchLen n)
  | _ => throwError "attest: malformed ABI argument"

/-- Kernel-reduce `e` to a list of element expressions. -/
partial def kListElems (env : Environment) (e : Lean.Expr) (acc : Array Lean.Expr := #[]) :
    MetaM (Array Lean.Expr) := do
  match (← kWhnf env e).getAppFnArgs with
  | (``List.cons, #[_, x, xs]) => kListElems env xs (acc.push x)
  | (``List.nil, _) => pure acc
  | _ => throwError "attest: expected a list literal"

/-- Assert that `e` reduces to `Bool.true` in `env`. -/
def kBoolTrue (env : Environment) (what : String) (e : Lean.Expr) : MetaM Unit := do
  unless (← kWhnf env e).isConstOf ``Bool.true do throwError "attest: {what}"

/-- Kernel-reduce a `NativeAbi` expression to its concrete descriptor. -/
def kNativeAbi (env : Environment) (abiE : Lean.Expr) : MetaM NativeAbi := do
  let kL f := do kListElems env (← mkAppM ``Array.toList #[mkApp (mkConst f) abiE])
  let args ← (← kL ``NativeAbi.args).mapM (kNativeArg env)
  let scratch ← (← kL ``NativeAbi.scratch).mapM (kNatLit env)
  let outs ← (← kL ``NativeAbi.outs).mapM fun e => do
    let (``Prod.mk, #[_, _, jE, lE]) := (← kWhnf env e).getAppFnArgs | throwError "attest: bad out"
    let (j, len) := (← kNatLit env jE, ← kNatLit env lE)
    if j < scratch.size then pure (j, len) else throwError "attest: output slice {j} out of range"
  return ⟨args, scratch, outs⟩

/-- Assert `modE.externs = []` in the kernel and return its `Eq.refl` proof. -/
def kExternsEmpty (env : Environment) (modE : Lean.Expr) : MetaM Lean.Expr := do
  kBoolTrue env "the module has externs"
    (← mkAppM ``List.isEmpty #[mkApp (mkConst ``Module.externs) modE])
  mkEqRefl (mkApp (mkConst ``List.nil [Level.zero]) (mkConst ``Extern))

/-- Construct the kernel proof of `proc.dom (sizedInputs bsE) = true`. -/
def mkDomProof (abiE bsE : Lean.Expr) (lenOnly : Bool) : MetaM Lean.Expr := do
  let trueE := mkConst ``Bool.true
  if lenOnly then
    mkApp4 (mkConst ``nativeArenaDom_of_sized) abiE bsE (mkConst ``maxNativeArenaBytes) <$>
      mkEqRefl trueE
  else
    mkEqRefl trueE

/-- Build a candidate `InterpRealization unit` expression from `@[interp_realization]` / overrides
or `InterpRealization.ofUnit` (untrusted until checked by `Std3Guard.ensureStd3ClosedOfType`). -/
def kInterpTarget (env : Environment) (unit modE : Lean.Expr) (uc : Name)
    (overrides : Array Name) : MetaM Lean.Expr := do
  match findInterpRealization? env uc overrides with
  | some irC => return mkConst irC
  | none =>
    let hext ← kExternsEmpty env modE
    return mkApp2 (mkConst ``InterpRealization.ofUnit) unit hext

/-- Resolve active `ExecPolicy` and interpreter fuel in `MetaM`, throwing on invalid options. -/
def resolvePolicyFuel (cfg : ExecConfig := {}) : MetaM (ExecPolicy × Nat) := do
  let opts ← getOptions
  match resolvePolicy opts cfg with
  | .ok p => return (p, resolveFuel opts cfg)
  | .error msg => throwError "attest: {msg}"

/-- Resolve `(policy, fuel, maxJobs)` in `MetaM`, throwing on invalid options. -/
def resolveExecOpts (cfg : ExecConfig := {}) : MetaM (ExecPolicy × Nat × Nat) := do
  let opts ← getOptions
  match resolvePolicy opts cfg with
  | .ok p => return (p, resolveFuel opts cfg, resolveJobs opts cfg)
  | .error msg => throwError "attest: {msg}"

/-- Test whether `proc.dom` is definitionally `nativeArenaDom abiE maxNativeArenaBytes`. -/
def isLenOnlyDom (env : Environment) (proc abiE : Lean.Expr) : Bool :=
  let (dom, maxE) := (mkApp (mkConst ``NativeProc.dom) proc, mkConst ``maxNativeArenaBytes)
  (Kernel.isDefEq env {} dom (mkApp2 (mkConst ``nativeArenaDom) abiE maxE)) matches .ok true

/-- Fail-early domain check on pre-encoded `(bsE, insE)` using precomputed `lenOnly`.
Untrusted hint: `LeanQbeAttest` immediately checks `hdom` in the kernel via `Std3Guard`. -/
def kDomCheckWith (env : Environment) (proc abiE bsE insE : Lean.Expr) (lenOnly : Bool) :
    MetaM Lean.Expr := do
  let (dom, maxE) := (mkApp (mkConst ``NativeProc.dom) proc, mkConst ``maxNativeArenaBytes)
  kBoolTrue env "the input is outside the procedure's domain" <|
    if lenOnly then mkApp3 (mkConst ``nativeArenaDomSized) abiE bsE maxE else mkApp dom insE
  mkDomProof abiE bsE lenOnly

/-- Fail-early domain check on pre-encoded `(bsE, insE)` (using fast `nativeArenaDomSized` when
`proc.dom` is definitionally `nativeArenaDom abi maxNativeArenaBytes`) returning `(lenOnly, hdom)`.
Untrusted hint: `LeanQbeAttest` immediately checks `hdom` in the kernel via `Std3Guard`. -/
def kDomCheck (env : Environment) (proc abiE bsE insE : Lean.Expr) :
    MetaM (Bool × Lean.Expr) := do
  let lenOnly := isLenOnlyDom env proc abiE
  return (lenOnly, ← kDomCheckWith env proc abiE bsE insE lenOnly)

/-- Construct the zero-axiom `.kernelOnly` proof (`NativeProc.post_of_returns` over
`interpModule_returns`) for a closed `NativeProc`. Verified in `LeanQbeAttest` via `Kernel.check`
and `Std3Guard`. -/
def mkKernelExec (env : Environment) (proc unit abiE bsE insE : Lean.Expr) (lenOnly : Bool)
    (fuel : Nat) : MetaM (ExecResult × Lean.Expr × Lean.Expr) := do
  let env' := env.setExporting false
  let (fuelE, modE) := (mkNatLit fuel, mkApp (mkConst ``QbeUnit.mod) unit)
  let hext ← kExternsEmpty env' modE
  let callE := mkApp5 (mkConst ``interpFlatCallKernel)
    (mkApp (mkConst ``FlatModule.ofModule) modE)
    (mkApp (mkConst ``NativeProc.fn) proc) abiE insE fuelE
  let (``InterpCallResult.ok, #[obsK]) := (← kWhnf env' callE).getAppFnArgs
    | throwError "attest: kernel interpreter failed"
  let rc :=
    (← kNatLit env' (mkApp2 (mkConst ``BitVec.toNat) (mkNatLit 64)
      (mkApp (mkConst ``NativeObs.rc) obsK))).toUInt64
  let arrE ← mkAppM ``Array.toList #[mkApp (mkConst ``NativeObs.outs) obsK]
  let outs ← (← kListElems env' arrE).mapM fun l => do
    return ⟨← (← kListElems env' l).mapM fun b =>
      return (← kNatLit env' (mkApp (mkConst ``UInt8.toNat) b)).toUInt8⟩
  let obsE ← mkObsExpr rc outs
  let hdom ← mkDomProof abiE bsE lenOnly
  let prf := mkApp4 (mkConst ``NativeProc.post_of_returns) proc insE obsE
    (mkApp7 (mkConst ``interpModule_returns) proc insE fuelE obsE
      hext hdom (← mkEqRefl (mkApp (mkConst ``InterpCallResult.ok) obsE)))
  return ({ rc, outputs := outs, mechanism := .kernel }, obsE, prf)

/-- Run `jobs` concurrently across `min jobs.size maxJobs` dedicated `IO.asTask` workers via
atomic work stealing. Preserves exact index order and always joins every spawned worker before
rethrowing any error (so per-call `finally munmap` cleanup always runs cleanly). -/
def runParallelIO {α : Type} (maxJobs : Nat) (jobs : Array (IO α)) : IO (Array α) := do
  if jobs.size ≤ 1 || maxJobs ≤ 1 then
    return ← jobs.mapM id
  let nWorkers := min jobs.size maxJobs
  let nextIdx ← Std.Mutex.new (0 : Nat)
  let outRef ← Std.Mutex.new (Array.replicate jobs.size (none : Option α))
  let errRef ← Std.Mutex.new (none : Option IO.Error)
  let tasks ← (Array.range nWorkers).mapM fun _ =>
    IO.asTask (prio := .dedicated) do
      repeat do
        if (← errRef.atomically get).isSome then break
        let idx ← nextIdx.atomically do
          let i ← get
          if i < jobs.size then
            set (i + 1)
            pure (some i)
          else
            pure none
        let some i := idx | break
        try
          let v ← jobs[i]!
          outRef.atomically (modify (·.set! i (some v)))
        catch e =>
          errRef.atomically do
            if (← get).isNone then set (some e)
          break
  let mut waitErr : Option IO.Error := none
  for t in tasks do
    match ← IO.wait t with
    | .ok () => pure ()
    | .error e => if waitErr.isNone then waitErr := some e
  if let some e := ← errRef.atomically get then throw e
  if let some e := waitErr then throw e
  let out ← outRef.atomically get
  out.mapM fun
    | some v => pure v
    | none => throw (IO.userError "runParallelIO: missing worker result")

/-- Select an untrusted native `Realization` candidate expression for `(pol, hostArch?, real?)`.
Untrusted hint: `LeanQbeAttest.verifyReal` checks pin, `Realization`, export, and `CodeImage`. -/
def kSelectNativeCand (env : Environment) (uc : Name) (pol : ExecPolicy)
    (hostArch? : Option NativeArch) (real? : Option Lean.Expr) (overrides : Array Name) :
    MetaM (Option Lean.Expr) :=
  match real?, pol, hostArch? with
  | some r, _, some _ => some <$> instantiateMVars r
  | none, .auto, some a | none, .nativeOnly, some a =>
    pure <| (findNativeRealization? env uc a overrides).map mkConst
  | some _, _, none | none, .nativeOnly, none =>
    throwError "attest: unsupported host architecture"
  | _, _, _ => pure none

end LeanQbe.T.Native

end
