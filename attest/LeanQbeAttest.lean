module

public import LeanQbe.T.Native.Portable
public import LeanQbe.T.Native.Image
public meta import Lean
public meta import LeanQbeNative
public meta import LeanQbe.T.Native.NatBytes
public meta import LeanQbe.T.Native.Std3GuardElab

/-!
# The Attestation Hook (`LeanQbeAttest` / `LeanQbe.Attest.runAttested`)

The only code in the tree that mints observation axioms. `runAttested proc real inputs` runs the
verified native procedure `proc : NativeProc` on `inputs` through the host-architecture
certificate `real : Realization <pinned> proc.unit` and returns the `RunResult` (`rc` plus any
declared `abi.outs` scratch slices) together with a proof of `proc.post ins obs`.

Seven steps, in this order. Nothing is loaded or executed before step 6:

1. Host architecture (`hostArch?`) and the pinned family of machine semantics for it:
   `Amd64.Native.pinnedSem` / `Arm64.Native.pinnedSem`, accepted only if the constant of that
   name is the one defined in `LeanQbe.T.{Amd64,Arm64}.Native.Realize`. A same-named constant
   declared in the caller's file or in any other module is rejected.
2. `proc` and `real` are closed, kernel-valid and `std3`-only (`Std3Guard`): no `sorryAx`, no
   custom or minted axiom, no `unsafe` / `@[extern]` / `@[implemented_by]` in their closure.
3. One kernel `isDefEq`: the type of `real` is `Realization <pinned> (NativeProc.unit proc)`.
4. Kernel WHNF only, never compiled evaluation of a user term: `proc.fn ∈ real.exports`, the
   image architecture, the image text as the `Nat` literal `n` of `decodeByteArray n`
   (`CodeImage.ofNat`), the entry offset `real.image.entry? proc.fn`, and `proc.abi`.
5. The inputs as `SizedBytes` literals `insE := sizedInputs #[⟨len, n⟩, ..]`, and a kernel check
   of `proc.dom insE = true` (length-only through `nativeArenaDomSized` when `proc.dom` is the
   default `nativeArenaDom proc.abi`, by `nativeArenaDom_of_sized`; plain reduction otherwise).
6. `Code.load` through a process-wide cache keyed by `(arch, n)` with full equality on hit, so
   every entry point of one image shares one mapping; then `Code.run` passing `reads` for each
   `(j, len)` pair in `proc.abi.outs` (at scratch buffer `inputs.size + j`, offset `0`).
7. Encode `res.outputs` as `SizedBytes` literals (`outsE := sizedOutputs #[..]`), mint
   `<decl>._native_obs_<k> : NativeProc.Returns proc insE ⟨rcE, outsE⟩` (named by
   `mkAuxDeclName`, as `Lean.Meta.nativeEqTrue` names its axioms, so that minting works from a
   tactic under asynchronous elaboration), and return `NativeProc.post_of_returns` of it.

## Why the minted axiom is true (assumptions A1 to A3 of the plan)

By `Realization.returns`, `proc.Returns ins obs` follows from `proc.fn ∈ real.exports` (step 4),
`proc.dom ins = true` (step 5) and a machine-level run
`real.image.Returns (pinned real.host) proc.fn proc.abi ins obs`. Step 6 performs that run: the
mapped bytes are `real.image.text`, the entry is `real.image.entry? proc.fn`, the register
arguments follow `proc.abi`, the input buffers hold exactly `ins`, the scratch buffers are
zero-filled with the sizes in `proc.abi.scratch`, and `res.outputs` reads each declared
`proc.abi.outs` prefix before unmapping. That the pinned semantics describes this run is the ISA
and loader assumption; the pin is checked in step 3.

## Notes for callers

- `proc` and `real` are read by the kernel in the caller's environment, so their definitions
  must be visible there: `@[expose]` when they come from another module.
- The realization's image must be `CodeImage.ofNat arch n entries` (text `decodeByteArray n`).
- An observation axiom is rejected by step 2, so observations cannot be chained through `proc`.

`runAttestedWith` takes the pin table as an argument and exists for the tests under
`attest/Test/` only; its axioms are named `_native_obs_unpinned`, so an observation under a
foreign pin is visible in `#print axioms` (`native/check.sh` enforces the restriction for this
repository, together with the bans on `@[extern]`,
`evalExpr` / `evalConst`, `import all`, an import allowlist and a line cap for this file).
-/

set_option autoImplicit false

namespace LeanQbe.Attest

open LeanQbe.T LeanQbe.T.Native

/-- Kernel-evaluated membership test of step 4. Its `BEq String` instance is fixed here, not
resolved in the caller's environment. -/
@[expose] public def exported (fn : Sym) (exports : List Sym) : Bool :=
  exports.contains fn

public meta section

open Lean Meta LeanQbe.Native

/-- The pinned family of machine semantics per host architecture, with the module that defines
it. A realization is accepted only at type `Realization <this constant> proc.unit`, and only
if the constant of that name comes from that module (the two modules cannot both be imported
here: their instruction-set models declare clashing names). -/
def pinnedSems : Arch → Name × Name
  | .x86_64 => (`LeanQbe.T.Amd64.Native.pinnedSem, `LeanQbe.T.Amd64.Native.Realize)
  | .aarch64 => (`LeanQbe.T.Arm64.Native.pinnedSem, `LeanQbe.T.Arm64.Native.Realize)

/-- Loaded images, keyed by content: `(arch, image literal, mapping)`. Private, so a mapping can
only be paired with the literal it was loaded from. -/
private initialize loaded : IO.Ref (Array (Arch × Nat × Code)) ← IO.mkRef #[]

/-- Number of `Code.load` calls made by the hook in this process (one per cached image). -/
def loadedImages : IO Nat :=
  return (← loaded.get).size

/-- Type-check `e` in the kernel, then reduce it to weak head normal form in the kernel. -/
private def kwhnf (env : Environment) (e : Expr) : MetaM Expr := do
  match Kernel.check env {} e *> Kernel.whnf env {} e with
  | .ok v => pure v
  | .error ex => throwError "attest: kernel reduction failed: {ex.toMessageData (← getOptions)}"

private def kNat (env : Environment) (e : Expr) : MetaM Nat := do
  match ← kwhnf env e with
  | .lit (.natVal n) => pure n
  | .const ``Nat.zero _ => pure 0
  | v => throwError "attest: expected a Nat literal, got{indentExpr v}"

private partial def kList (env : Environment) (e : Expr) (acc : Array Expr := #[]) :
    MetaM (Array Expr) := do
  match (← kwhnf env e).getAppFnArgs with
  | (``List.cons, #[_, x, xs]) => kList env xs (acc.push x)
  | (``List.nil, _) => pure acc
  | _ => throwError "attest: expected a list literal"

private def kTrue (env : Environment) (what : String) (e : Expr) : MetaM Unit := do
  unless (← kwhnf env e).isConstOf ``Bool.true do
    throwError "attest: {what}"

/-- Loader argument for the ABI argument `e`. Buffers are laid out as the `nIn` inputs followed
by the scratch buffers. -/
private def kArg (env : Environment) (nIn : Nat) (e : Expr) : MetaM Arg := do
  let .app (.const c _) a ← kwhnf env e | throwError "attest: malformed ABI argument"
  let n ← kNat env (if c == ``NativeArg.imm then mkApp (mkConst ``UInt64.toNat) a else a)
  match c with
  | ``NativeArg.imm => pure (.imm n.toUInt64)
  | ``NativeArg.ptr => pure (.ptr n)
  | ``NativeArg.len => pure (.len n)
  | ``NativeArg.scratchPtr => pure (.ptr (nIn + n))
  | ``NativeArg.scratchLen => pure (.len (nIn + n))
  | _ => throwError "attest: malformed ABI argument"

private def mkSizedArray (bas : Array ByteArray) : MetaM Expr :=
  mkArrayLit (mkConst ``SizedBytes) (bas.toList.map fun b =>
    mkApp2 (mkConst ``SizedBytes.mk) (mkRawNatLit b.size) (mkRawNatLit (encodeByteArray b)))

private def kOutSlice (env : Environment) (nScr : Nat) (e : Expr) : MetaM (Nat × Nat) := do
  let (``Prod.mk, #[_, _, jE, lenE]) := (← kwhnf env e).getAppFnArgs
    | throwError "attest: malformed output slice"
  let (j, len) := (← kNat env jE, ← kNat env lenE)
  unless j < nScr do throwError "attest: output slice buffer {j} out of range"
  return (j, len)

/-- The seven steps. `pinOf` gives the pinned family for the host architecture; the observation
axiom is named with the infix `kind`. Private: callers get `runAttested` (the production pins,
kind `_native_obs`) or the test-only `runAttestedWith` (kind `_native_obs_unpinned`). -/
private def attest (pinOf : Arch → MetaM Name) (kind : Name) (proc real : Expr)
    (inputs : Array ByteArray) : MetaM (RunResult × Expr) := do
  -- 1. Host architecture and its pinned semantics.
  let some arch := hostArch? | throwError "attest: unsupported host architecture"
  let pin ← pinOf arch
  -- 2. `proc` and `real` are closed, kernel-valid and `std3`-only (`real`: within step 3).
  let (proc, real) := (← instantiateMVars proc, ← instantiateMVars real)
  Std3Guard.ensureStd3Closed proc
  -- 3. One kernel `isDefEq`: `real : Realization <pin> (NativeProc.unit proc)`.
  let unit := mkApp (mkConst ``NativeProc.unit) proc
  Std3Guard.ensureStd3ClosedOfType real (← mkAppM ``Realization #[mkConst pin, unit])
  -- 4. Kernel extraction of export membership, architecture, image, entry offset and ABI.
  let env := (← getEnv).setExporting false
  let fn := mkApp (mkConst ``NativeProc.fn) proc
  kTrue env "the procedure is not an export of the realization"
    (mkApp2 (mkConst ``exported) fn (← mkAppM ``Realization.exports #[real]))
  let img ← mkAppM ``Realization.image #[real]
  let (``CodeImage.mk, #[archE, textE, _]) := (← kwhnf env img).getAppFnArgs
    | throwError "attest: the image is not a `CodeImage` literal"
  let archC := match arch with | .x86_64 => ``NativeArch.x86_64 | .aarch64 => ``NativeArch.aarch64
  unless (← kwhnf env archE).isConstOf archC do
    throwError "attest: the image is not for the host architecture"
  let .app (.const ``decodeByteArray _) textN := textE.consumeMData
    | throwError "attest: the image text is not `decodeByteArray` of a literal (`CodeImage.ofNat`)"
  let text ← kNat env textN
  let (``Option.some, #[_, offE]) :=
      (← kwhnf env (mkApp2 (mkConst ``CodeImage.entry?) img fn)).getAppFnArgs
    | throwError "attest: the procedure has no entry point in the image"
  let entry ← kNat env offE
  let abi := mkApp (mkConst ``NativeProc.abi) proc
  let args ← (← kList env (← mkAppM ``Array.toList #[mkApp (mkConst ``NativeAbi.args) abi])).mapM
    (kArg env inputs.size)
  let scratch ← (← kList env (← mkAppM ``Array.toList
    #[mkApp (mkConst ``NativeAbi.scratch) abi])).mapM (kNat env)
  let outsSpec ← (← kList env (← mkAppM ``Array.toList
    #[mkApp (mkConst ``NativeAbi.outs) abi])).mapM (kOutSlice env scratch.size)
  -- 5. Inputs as `SizedBytes` literals; kernel check of the domain.
  let bsE ← mkSizedArray inputs
  let insE := mkApp (mkConst ``sizedInputs) bsE
  let dom := mkApp (mkConst ``NativeProc.dom) proc
  let maxE := mkConst ``maxNativeArenaBytes
  let lengthOnly :=
    Kernel.isDefEq env {} dom (mkApp2 (mkConst ``nativeArenaDom) abi maxE) matches .ok true
  kTrue env "the input is outside the procedure's domain" <|
    if lengthOnly then mkApp3 (mkConst ``nativeArenaDomSized) abi bsE maxE else mkApp dom insE
  -- 6. Load (once per image) and run, reading back any declared scratch output slices.
  let code ← match (← loaded.get).find? fun (a, n, _) => a == arch && n == text with
    | some (_, _, code) => pure code
    | none => do
      let code ← Code.load arch (decodeByteArray text)
      loaded.modify (·.push (arch, text, code))
      pure code
  let bufs := inputs.map (fun b => { init := b }) ++ scratch.map (fun z => { zeros := z })
  let reads := outsSpec.map fun (j, len) => (inputs.size + j, 0, len)
  let res ← code.run entry bufs args reads
  -- 7. Mint the observation and eliminate it.
  let rcE := mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) (mkNatLit res.rc.toNat)
  let outsE := mkApp (mkConst ``sizedOutputs) (← mkSizedArray res.outputs)
  let obsE := mkApp2 (mkConst ``NativeObs.mk) rcE outsE
  let ax ← mkAuxDeclName kind
  let type := mkApp3 (mkConst ``NativeProc.Returns) proc insE obsE
  addDecl (.axiomDecl { name := ax, levelParams := [], type, isUnsafe := false })
  return (res, mkApp4 (mkConst ``NativeProc.post_of_returns) proc insE obsE (mkConst ax))

/-- Run the verified native procedure `proc : NativeProc` on `inputs` through the host
realization `real : Realization <pinned> proc.unit`. Returns the `RunResult` (`rc` and read-back
`abi.outs` byte arrays) and a proof of `proc.post (sizedInputs #[..]) ⟨rc, sizedOutputs #[..]⟩`,
where the `SizedBytes` literals encode `inputs` and `outputs`. The only function in the tree that
mints observation axioms. -/
def runAttested (proc real : Expr) (inputs : Array ByteArray) : MetaM (RunResult × Expr) :=
  attest (kind := `_native_obs) (proc := proc) (real := real) (inputs := inputs) fun arch => do
    let (pin, mod) := pinnedSems arch
    let env ← getEnv
    unless (env.getModuleIdxFor? pin).bind (env.header.moduleNames[·]?) == some mod do
      throwError "attest: `{pin}` is not the constant defined in module `{mod}`"
    return pin

/-- `runAttested` with an explicit pin table, for the tests under `attest/Test/` only. Its
observations are named `_native_obs_unpinned`, never `_native_obs`. -/
def runAttestedWith (pins : Arch → Option Name) (proc real : Expr) (inputs : Array ByteArray) :
    MetaM (RunResult × Expr) :=
  attest (kind := `_native_obs_unpinned) (proc := proc) (real := real) (inputs := inputs)
    fun arch => do
      let some pin := pins arch
        | throwError "attest: no pinned semantics for the host architecture"
      return pin

end

end LeanQbe.Attest
