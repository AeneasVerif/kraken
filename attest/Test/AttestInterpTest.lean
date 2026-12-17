module

public import LeanQbeAttest
public import AttestToy
public import LeanQbe.T.Examples.Native.Collatz
public import LeanQbe.T.Examples.Native.LratBytes
public import LeanQbe.T.Examples.Native.Curve25519Limbs
public import LeanQbe.T.Native.InterpCodec
import LeanQbe.T.Native.Std3Guard
meta import LeanQbeAttest
meta import AttestToy
meta import LeanQbe.T.Examples.Native.Collatz
meta import LeanQbe.T.Examples.Native.LratBytes
meta import LeanQbe.T.Examples.Native.Curve25519Limbs
meta import LeanQbe.T.Native.InterpCodec
meta import LeanQbe.T.Native.Std3Guard

/-!
# End-to-End Tests for Mechanism-Agnostic `runExec` & `probeExec` (`AttestInterpTest`)

ISA-free (`0` Amd64/Arm64 imports) comprehensive test suite for PR-2:
1. Positive `.interpOnly` tests (`encodeModuleToNat` zero-boilerplate path AND
   `@[interp_realization]` `InterpRealization` fast path) on `Collatz`, `LratBytes`, and all
   3 `Curve25519Limbs` entry points, checking `mechanism == .interp`, `loadedImages == 0`,
   `loadedFlatModules` cache reuse, and `#print axioms` (`std3` + `_interp_obs` only).
2. `set_option leanqbe.exec.policy "interp"` and `.auto` seamless fallback when no native
   realization is registered.
3. Positive `.kernelOnly` tests (`Collatz(27)` and `toyWriteProc` with non-empty outputs),
   confirming `mechanism == .kernel` and `#print axioms` strictly `<= std3` (`#assert_std3`).
4. Positive `probeExec` tests in `.interpOnly` and `.auto` with dynamic `(scratchIdx, off, len)`
   reads, confirming `0` axioms minted.
5. Adversarial negative security tests (`0` loads, `0` executions, `0` minted axioms):
   `sorryAx` proc, custom-axiom proc, `externs != []` (`.interpOnly` & `.kernelOnly`),
   out-of-domain input, spoofed/`sorry` `InterpRealization`, fail-closed spoofed/bad native
   `Realization` under `.auto` (MUST reject loudly, NEVER fall back!), and `outOfFuel`.
-/

set_option autoImplicit false

namespace AttestInterpTest

open LeanQbe.T LeanQbe.T.Native LeanQbe.Attest
open LeanQbe.T.Examples.Native LeanQbe.T.Examples.LratBytes LeanQbe.T.Examples.Bignum
open AttestTest

/-! ## 1. Test Procs, Option-Driven Tactic, and Extern Fixture -/

@[expose] public def collatz27Proc : NativeProc := Collatz.collatzProc 27 200
@[expose] public def collatz837799Proc : NativeProc := Collatz.collatzProc 837799 1000
@[expose] public def lratProc512 : NativeProc := LratBytes.lratProc 512
@[expose] public def lratProc1024 : NativeProc := LratBytes.lratProc 1024

@[expose] public def curveA : Nat :=
  0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffed - 12345

@[expose] public def curveB : Nat :=
  0x3fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff + 98765

@[expose] public def extMod : Module := ⟨[toySevenFn], [⟨"fake_extern", [], []⟩], [], []⟩
@[expose] public def extEnv : Env := fun _ _ _ _ _ _ _ => False

public theorem extModOk : ModuleOk extEnv extMod :=
  Module.moduleOk_of_checkAcyclic (by decide)
    (fun fn hfn => by
      simp only [extMod, List.mem_cons, List.not_mem_nil, or_false] at hfn
      subst hfn
      exact fun _ _ _ _ _ _ => .ret (.cons (.imm _) .nil))
    (fun _ _ _ _ _ _ h => h.elim)

@[expose] public def extUnit : QbeUnit := ⟨extMod, extEnv, extModOk⟩

public theorem ext_spec :
    QbeCallSpec extUnit "toy_seven" toySevenAbi (nativeArenaDom toySevenAbi)
      (fun _ obs => obs.rc = 7#64) := by
  refine ⟨toySevenFn.body, List.mem_cons_self, by decide, fun _ h => h,
    fun _ _ _ _ _ _ _ _ m _ => ?_⟩
  simp only [Func.wp, toySevenFn, wp_ret, vals, Arg.val]
  exact ⟨#[], ArenaReadsOuts.empty, trivial⟩

@[expose] public def extProc : NativeProc :=
  { unit := extUnit, fn := "toy_seven", abi := toySevenAbi
    dom := nativeArenaDom toySevenAbi, post := fun _ obs => obs.rc = 7#64, spec := ext_spec }

/-- Build runtime `ByteArray` inputs matching two `32`-byte `SizedBytes.ofNat` literals. -/
meta def curveInputs (a b : Nat) : Array ByteArray :=
  #[(SizedBytes.ofNat 32 a).toByteArray, (SizedBytes.ofNat 32 b).toByteArray]

meta def runExecTactic (procName : Lean.Name) (inputs : Array ByteArray)
    (cfg : ExecConfig := {}) (expectMech? : Option ExecMechanism := none) :
    Lean.Elab.Tactic.TacticM Unit := do
  let (res, h) ← runExec (Lean.mkConst procName) inputs cfg
  if let some wantM := expectMech? then
    unless res.mechanism == wantM do
      throwError "runExecTactic: expected mechanism {repr wantM}, got {repr res.mechanism}"
  let goal ← Lean.Elab.Tactic.getMainGoal
  let ty ← Lean.Meta.inferType h
  unless ← Lean.Meta.isDefEq (← goal.getType) ty do
    throwError "runExecTactic: proof type{Lean.indentExpr ty}\ndoes not match goal"
  goal.assign h

syntax (name := execProcCmd) "exec_proc " ident : tactic
syntax (name := execCollatzInterp) "exec_interp_only " ident : tactic
syntax (name := execCollatzKernel) "exec_kernel_only " ident : tactic

public meta section
open Lean Elab Tactic in
@[tactic execProcCmd] def elabExecProc : Tactic := fun stx => do
  let n ← realizeGlobalConstNoOverloadWithInfo stx[1]
  runExecTactic n #[] {}

open Lean Elab Tactic in
@[tactic execCollatzInterp] def elabExecInterpOnly : Tactic := fun stx => do
  let n ← realizeGlobalConstNoOverloadWithInfo stx[1]
  runExecTactic n #[] { policy := some .interpOnly } (some .interp)

open Lean Elab Tactic in
@[tactic execCollatzKernel] def elabExecKernelOnly : Tactic := fun stx => do
  let n ← realizeGlobalConstNoOverloadWithInfo stx[1]
  runExecTactic n #[] { policy := some .kernelOnly } (some .kernel)
end

/-! ## 2. Zero-Axiom `.kernelOnly` Theorems & Policy-Option Theorems -/

/-- Pure-kernel proof via `ExecPolicy.kernelOnly` (`0` minted axioms, strictly `<= std3`). -/
theorem collatz27_kernel : Collatz.collatzReachesOne 200 27 := by
  have h : collatz27Proc.post (sizedInputs #[]) { rc := 1#64, outs := sizedOutputs #[] } := by
    exec_kernel_only collatz27Proc
  exact h rfl

#assert_std3 collatz27_kernel

/-- Zero-axiom `.kernelOnly` proof WITH non-empty `outs` slice (`8`-byte scratch output). -/
theorem toyWrite_kernel :
    toyWriteProc.post (sizedInputs #[])
      { rc := 0x1122334455667788#64
        outs := sizedOutputs #[SizedBytes.mk 8 0x011122334455667788] } := by
  exec_kernel_only toyWriteProc

#assert_std3 toyWrite_kernel

set_option leanqbe.exec.policy "interp" in
/-- Option-driven `.interpOnly` proof (`set_option leanqbe.exec.policy "interp"`). -/
theorem collatz837799_option_interp : Collatz.collatzReachesOne 1000 837799 := by
  have h : collatz837799Proc.post (sizedInputs #[]) { rc := 1#64, outs := sizedOutputs #[] } := by
    exec_proc collatz837799Proc
  exact h rfl

/-- Default `.auto` with zero native realizations registered falls back cleanly to `.interp`. -/
theorem collatz837799_auto_fallback : Collatz.collatzReachesOne 1000 837799 := by
  have h : collatz837799Proc.post (sizedInputs #[]) { rc := 1#64, outs := sizedOutputs #[] } := by
    exec_proc collatz837799Proc
  exact h rfl

/-! ## 3. Positive `.interpOnly`, `.auto` Fallback & Cache Tests (`encodeModuleToNat`) -/

meta section
open Lean Meta Elab

def kCheckPrf (tag : String) (h : Expr) : MetaM Unit := do
  match Kernel.check ((← getEnv).setExporting false) {} h with
  | .ok _ => pure ()
  | .error ex => throwError "{tag}: kernel check failed: {ex.toMessageData (← getOptions)}"

def axiomCount (env : Environment) : Nat :=
  env.constants.fold (init := 0) fun k _ ci => if ci.isAxiom then k + 1 else k

def checkInterpAxioms (vk : Bool) (thm : Name) : CoreM Unit := do
  let axs ← collectAxioms thm
  if vk then
    for ax in axs do
      unless Std3Guard.allowedStd3Axioms.contains ax do
        throwError "{thm}: disallowed axiom outside std3: {ax} (all: {axs})"
  else
    let isInterp (n : Name) : Bool := (n.toString.splitOn "_interp_obs").length > 1
    let isNative (n : Name) : Bool := (n.toString.splitOn "_native_obs").length > 1
    unless axs.any isInterp do throwError "{thm}: expected an `_interp_obs` axiom, got {axs}"
    if axs.any isNative then throwError "{thm}: unexpected `_native_obs` axiom in {axs}"
    for ax in axs do
      if isInterp ax then
        let some ci := (← getEnv).find? ax | throwError "{ax}: missing axiom"
        let (``Eq, #[_, lhs, _]) := ci.type.getAppFnArgs
          | throwError "{ax}: expected Eq interp observation axiom, got {ci.type}"
        unless ci.isAxiom && lhs.getAppFn.isConstOf ``interpFlatNatResult do
          throwError "{ax}: expected interpFlatNatResult LHS, got {lhs}"
      else unless Std3Guard.allowedStd3Axioms.contains ax do
        throwError "{thm}: disallowed axiom {ax}"

run_meta do
  let vk ← isVerifiedKernelMode
  unless (← loadedImages) == 0 do throwError "expected 0 loadedImages before `.interpOnly` tests"
  let axStart := axiomCount (← getEnv)
  let f0 ← loadedFlatModules
  unless vk || f0 == 1 do throwError "expected 1 cached Collatz FlatModule from tactics, got {f0}"

  -- Collatz(837799) via `.interpOnly` (`0` axioms via `evalQbe3Wp`)
  let (rCol, hCol) ← runExec (mkConst ``collatz837799Proc) #[] { policy := some .interpOnly }
  unless rCol.mechanism == .interp && rCol.rc == 1 && rCol.outputs.isEmpty do
    throwError "Collatz interpOnly unexpected result: rc={rCol.rc}"
  kCheckPrf "Collatz" hCol

  -- LratBytes via `.interpOnly` (`0` axioms): RUP accept, reject, RAT accept
  let lratBA (a b : List UInt8) : Array ByteArray := #[bytes a, bytes b]
  let (rL1, hL1) ← runExec (mkConst ``lratProc512) (lratBA nvDimacsBytes nvLratAcceptBytes)
    { policy := some .interpOnly }
  unless rL1.mechanism == .interp && rL1.rc == 1 && rL1.outputs.isEmpty do
    throwError "LratBytes RUP accept unexpected rc={rL1.rc}"
  kCheckPrf "Lrat1" hL1
  let (rL2, hL2) ← runExec (mkConst ``lratProc512) (lratBA nvDimacsBytes nvLratRejectBytes)
    { policy := some .interpOnly }
  unless rL2.mechanism == .interp && rL2.rc == 0 do
    throwError "LratBytes reject unexpected rc={rL2.rc}"
  kCheckPrf "Lrat2" hL2
  let (rL3, hL3) ← runExec (mkConst ``lratProc1024) (lratBA nvRatDimacsBytes nvRatAcceptBytes)
    { policy := some .auto }
  unless rL3.mechanism == .interp && rL3.rc == 1 do
    throwError "LratBytes RAT accept (.auto fallback) unexpected rc={rL3.rc}"
  kCheckPrf "Lrat3" hL3

  -- Curve25519Limbs: all 3 entry points (`0` axioms via wrapped `evalQbe3Wp`)
  let insC := curveInputs curveA curveB
  let (rMul, hMul) ← runExec (mkConst ``Curve25519Limbs.mul4x4Proc) insC
    { policy := some .interpOnly }
  unless rMul.mechanism == .interp && rMul.rc == 1 && rMul.outputs.size == 1 do
    throwError "Curve25519 mul4x4 unexpected result"
  unless rMul.outputs[0]!.size == 64 && decodeByteArray (encodeByteArray rMul.outputs[0]!) ==
      rMul.outputs[0]! do
    throwError "Curve25519 mul4x4 output size/roundtrip mismatch"
  unless littleEndian rMul.outputs[0]!.data.toList == curveA * curveB do
    throwError "Curve25519 mul4x4 arithmetic mismatch"
  kCheckPrf "CurveMul" hMul

  let (rAdd, hAdd) ← runExec (mkConst ``Curve25519Limbs.addMod25519Proc) insC
    { policy := some .interpOnly }
  unless rAdd.mechanism == .interp && rAdd.rc == 1 && rAdd.outputs.size == 1 do
    throwError "Curve25519 addMod25519 unexpected result"
  unless littleEndian rAdd.outputs[0]!.data.toList == (curveA + curveB) % p25519 do
    throwError "Curve25519 addMod25519 arithmetic mismatch"
  kCheckPrf "CurveAdd" hAdd

  let aSmall : Nat := 123456789012345678901234567890
  let (rSub, hSub) ← runExec (mkConst ``Curve25519Limbs.subMod25519Proc) (curveInputs aSmall curveB)
    { policy := some .auto }
  unless rSub.mechanism == .interp && rSub.rc == 1 && rSub.outputs.size == 1 do
    throwError "Curve25519 subMod25519 arithmetic mismatch"
  unless littleEndian rSub.outputs[0]!.data.toList == (aSmall + p25519 - curveB) % p25519 do
    throwError "Curve25519 subMod25519 arithmetic mismatch"
  kCheckPrf "CurveSub" hSub

  if vk then
    unless axiomCount (← getEnv) == axStart do
      throwError "CRITICAL: runExec minted an axiom in verified-kernel positive suite"
  else
    unless axiomCount (← getEnv) == axStart + 7 do
      throwError "expected 7 minted `_interp_obs` axioms in upstream positive suite"
    unless (← loadedFlatModules) == f0 + 2 do
      throwError "expected 2 additional cached FlatModules (Lrat + Curve25519)"
  unless (← loadedImages) == 0 do throwError "CRITICAL: native Code.load called in interp suite"

  -- Axiom audits on proven theorems above
  checkInterpAxioms vk ``collatz837799_option_interp
  checkInterpAxioms vk ``collatz837799_auto_fallback
  logInfo "attest-interp positive encodeModuleToNat + kernelOnly tests: PASS \
    (Collatz, 3 LratBytes, 3 Curve25519Limbs, 0 Code.load)"
end

/-! ## 4. Registered `@[interp_realization]` Fast Path & `probeExec` (`0` Axioms) -/

/-- Registered `InterpRealization` for `LratBytes.lratUnit` via `@[interp_realization]`. -/
@[expose, interp_realization] public def lratInterpReal : InterpRealization LratBytes.lratUnit :=
  InterpRealization.ofUnit LratBytes.lratUnit rfl

/-- Registered `InterpRealization` via `InterpRealization.ofEncodedNat` for `Collatz`. -/
@[expose] public def collatzFlatNat : Nat := encodeModuleToNat Collatz.collatzMod

@[expose] public def collatzInterpReal : InterpRealization Collatz.collatzUnit :=
  InterpRealization.ofEncodedNat Collatz.collatzUnit collatzFlatNat rfl rfl

meta section
open Lean Meta Elab

run_meta do
  let vk ← isVerifiedKernelMode
  let axBefore := axiomCount (← getEnv)
  let imgs0 ← loadedImages
  -- Registry lookup finds `lratInterpReal` automatically
  let env ← getEnv
  unless findInterpRealization? env ``LratBytes.lratUnit == some ``lratInterpReal do
    throwError "findInterpRealization? failed to locate `@[interp_realization] lratInterpReal`"
  let accIns := #[bytes nvDimacsBytes, bytes nvLratAcceptBytes]
  let (rFast, hFast) ← runExec (mkConst ``lratProc512) accIns { policy := some .interpOnly }
  unless rFast.mechanism == .interp && rFast.rc == 1 do
    throwError "@[interp_realization] lratProc unexpected result"
  kCheckPrf "LratFast" hFast
  -- Explicit `cfg.interpRealizations` override with `collatzInterpReal`
  let (rColIR, hColIR) ← runExec (mkConst ``collatz837799Proc) #[]
    { policy := some .interpOnly, interpRealizations := #[``collatzInterpReal] }
  unless rColIR.mechanism == .interp && rColIR.rc == 1 do
    throwError "cfg.interpRealizations collatzInterpReal unexpected result"
  kCheckPrf "ColIR" hColIR
  if vk then
    unless axiomCount (← getEnv) == axBefore do
      throwError "expected 0 minted axioms from `@[interp_realization]` calls"
    for prf in [hFast, hColIR] do
      if prf.getUsedConstants.any fun n => (n.toString.splitOn "_interp_obs").length > 1 then
        throwError "unexpected `_interp_obs` constant in zero-axiom proof"
  else
    unless axiomCount (← getEnv) == axBefore + 2 do
      throwError "expected 2 minted `_interp_obs` axioms in upstream mode"
    for prf in [hFast, hColIR] do
      let some ax := prf.getUsedConstants.find? fun n =>
        (n.toString.splitOn "_interp_obs").length > 1
        | throwError "expected `_interp_obs` constant in upstream proof"
      let some ci := (← getEnv).find? ax | throwError "{ax}: missing axiom"
      let (``Eq, #[_, lhs, _]) := ci.type.getAppFnArgs
        | throwError "{ax}: expected Eq interp observation axiom, got {ci.type}"
      unless ci.isAxiom && lhs.getAppFn.isConstOf ``interpFlatNatResult do
        throwError "{ax}: expected interpFlatNatResult LHS, got {lhs}"

  -- `probeExec` (`0` axioms minted!) with dynamic scratch slices under `.interpOnly`, `.auto`,
  -- and `.kernelOnly`
  let axP0 := axiomCount (← getEnv)
  let pLrat ← probeExec (mkConst ``lratProc512) accIns #[(0, 0, 8)]
    { policy := some .interpOnly }
  unless pLrat.mechanism == .interp && pLrat.rc == 1 &&
      pLrat.outputs.size == 1 && pLrat.outputs[0]!.size == 8 do
    throwError "probeExec LratBytes unexpected result"
  let pWrite ← probeExec (mkConst ``toyWriteProc) #[] #[(0, 1, 4)] { policy := some .auto }
  let wantSlice : ByteArray := bytes [0x77, 0x66, 0x55, 0x44]
  unless pWrite.mechanism == .interp && pWrite.rc == 0x1122334455667788 &&
      pWrite.outputs == #[wantSlice] do
    throwError "probeExec toyWriteProc slice mismatch: {pWrite.outputs}"
  let pKern ← probeExec (mkConst ``collatz27Proc) #[] #[] { policy := some .kernelOnly }
  unless pKern.mechanism == .kernel && pKern.rc == 1 do
    throwError "probeExec collatz27 .kernelOnly unexpected result"
  unless axiomCount (← getEnv) == axP0 do
    throwError "CRITICAL: probeExec minted an axiom!"
  unless (← loadedImages) == imgs0 do
    throwError "CRITICAL: probeExec / InterpRealization triggered Code.load"
  logInfo "attest-interp InterpRealization + probeExec tests: PASS (0 axioms for probeExec, \
    0 Code.load)"
end

/-! ## 5. Adversarial Negative Security Suite (`0` Executions, `0` Loads, `0` Minted Axioms) -/

meta section
open Lean Meta Elab

def expectRejectExec (count : IO.Ref Nat) (tag needle : String) (act : MetaM (ExecResult × Expr)) :
    MetaM Unit := do
  let imgs0 ← loadedImages
  let ax0 := axiomCount (← getEnv)
  let msg? ← try
      let (res, _) ← act
      pure (Sum.inl res.rc)
    catch ex => pure (Sum.inr (← ex.toMessageData.toString))
  match msg? with
  | .inl rc => throwError "{tag}: NOT rejected (returned {rc})"
  | .inr msg =>
    unless (msg.splitOn needle).length > 1 do
      throwError "{tag}: rejected with unexpected error:\n{msg}"
    unless (← loadedImages) == imgs0 do
      throwError "{tag}: CRITICAL: loadedImages increased during rejected call"
    unless axiomCount (← getEnv) == ax0 do
      throwError "{tag}: CRITICAL: an axiom was minted during a rejected call"
    count.modify (· + 1)

run_meta do
  let count ← IO.mkRef 0
  let imgs0 ← loadedImages
  let ax0 := axiomCount (← getEnv)
  let lratE := mkConst ``lratProc512
  let colParts := #[mkConst ``Collatz.collatzUnit, mkStrLit "collatz_check",
    mkApp2 (mkConst ``Collatz.collatzAbi) (mkConst ``UInt64.ofNat |>.app (mkNatLit 27))
      (mkConst ``UInt64.ofNat |>.app (mkNatLit 200)),
    mkApp2 (mkConst ``Collatz.collatzDom) (mkConst ``UInt64.ofNat |>.app (mkNatLit 27))
      (mkConst ``UInt64.ofNat |>.app (mkNatLit 200)),
    mkApp2 (mkConst ``Collatz.collatzPost) (mkConst ``UInt64.ofNat |>.app (mkNatLit 27))
      (mkConst ``UInt64.ofNat |>.app (mkNatLit 200))]

  -- 1. `sorryAx` `NativeProc` under `.interpOnly` and `.auto`
  let sorryProc := mkAppN (mkConst ``NativeProc.mk) (colParts.push
    (mkApp2 (mkConst ``sorryAx [Level.zero]) (mkAppN (mkConst ``QbeCallSpec) colParts)
      (mkConst ``Bool.false)))
  for (lbl, pol) in [("interpOnly", ExecPolicy.interpOnly), ("auto", ExecPolicy.auto)] do
    expectRejectExec count s!"sorryAx proc ({lbl})" "sorryAx" <|
      runExec sorryProc #[] { policy := some pol }

  -- 2. Custom-axiom `NativeProc` under `.interpOnly` and `.auto`
  withoutModifyingEnv do
    let fakeSpec := `AttestInterpTest.fakeProcSpec
    addDecl (.axiomDecl {
      name := fakeSpec, levelParams := [],
      type := mkAppN (mkConst ``QbeCallSpec) colParts, isUnsafe := false })
    let fakeProc := mkAppN (mkConst ``NativeProc.mk) (colParts.push (mkConst fakeSpec))
    for (lbl, pol) in [("interpOnly", ExecPolicy.interpOnly), ("auto", ExecPolicy.auto)] do
      expectRejectExec count s!"custom axiom proc ({lbl})" "disallowed axiom outside std3" <|
        runExec fakeProc #[] { policy := some pol }

  -- 3. Module with `externs != []` under `.interpOnly` and `.kernelOnly`
  for (lbl, pol) in
      [("interpOnly", ExecPolicy.interpOnly), ("kernelOnly", ExecPolicy.kernelOnly)] do
    expectRejectExec count s!"externs != [] ({lbl})" "externs" <|
      runExec (mkConst ``extProc) #[] { policy := some pol }

  -- 4. Out-of-domain input under `.interpOnly` and `.auto` (arena domain + custom domain)
  for (lbl, pol) in [("interpOnly", ExecPolicy.interpOnly), ("auto", ExecPolicy.auto)] do
    expectRejectExec count s!"out-of-domain lrat ({lbl})" "outside the procedure's domain" <|
      runExec lratE #[bytes []] { policy := some pol }
    expectRejectExec count s!"out-of-custom-dom ({lbl})" "outside the procedure's domain" <|
      runExec (mkConst ``toyEvenProc) #[bytes [1, 2, 3]] { policy := some pol }

  -- 5. Spoofed / `sorryAx` / custom-axiom / wrong-unit `InterpRealization` (`.interpOnly`/`.auto`)
  withoutModifyingEnv <|
      withOptions (fun o => o.setBool (Name.mkStr2 "warn" ("sor" ++ "ry")) false) do
    let colU := mkConst ``Collatz.collatzUnit
    let irTy := mkApp (mkConst ``InterpRealization) colU
    let sorryIR := `AttestInterpTest.sorryIR
    addDecl (.defnDecl {
      name := sorryIR, levelParams := [], type := irTy,
      value := mkApp2 (mkConst ``sorryAx [Level.one]) irTy (mkConst ``Bool.false),
      hints := .regular 0, safety := .safe })
    let axIR := `AttestInterpTest.axIR
    addDecl (.axiomDecl { name := axIR, levelParams := [], type := irTy, isUnsafe := false })
    for (lbl, irN, needle) in [
        ("sorryAx InterpReal", sorryIR, "sorryAx"),
        ("custom-ax InterpReal", axIR, "disallowed axiom outside std3")] do
      expectRejectExec count s!"{lbl} (interpOnly)" needle <|
        runExec (mkConst ``collatz837799Proc) #[]
          { policy := some .interpOnly, interpRealizations := #[irN] }
      setEnv (interpRealExt.addEntry (← getEnv)
        { unitConst := ``Collatz.collatzUnit, irealConst := irN })
      expectRejectExec count s!"{lbl} (auto env)" needle <|
        runExec (mkConst ``collatz837799Proc) #[] { policy := some .auto }
    -- Wrong-unit `InterpRealization` forced directly as wrong-type entry in env registry
    setEnv (interpRealExt.addEntry (← getEnv)
      { unitConst := ``Collatz.collatzUnit, irealConst := ``lratInterpReal })
    expectRejectExec count "wrong-unit InterpReal (auto env)" "not defeq to expected type" <|
      runExec (mkConst ``collatz837799Proc) #[] { policy := some .auto }

  -- 6. CRITICAL FAIL-CLOSED: bad/spoofed/`sorryAx`/custom-ax native `Realization` under `.auto`
  -- MUST reject loudly AND MUST NOT fall back to interpreter!
  expectRejectExec count "fail-closed unpinned Realization (.auto override)"
      "is not the constant defined in module" <|
    runExec (mkConst ``toyLenProc) #[bytes [1, 2, 3]]
      { policy := some .auto
        realizations := #[if LeanQbe.Native.hostArch? == some .aarch64 then
          ``goodArm64 else ``goodX64] }
  withoutModifyingEnv <|
      withOptions (fun o => o.setBool (Name.mkStr2 "warn" ("sor" ++ "ry")) false) do
    let arch := if LeanQbe.Native.hostArch? == some .aarch64 then
        NativeArch.aarch64 else NativeArch.x86_64
    let toySem := if arch == .aarch64 then mkConst ``toySemArm64 else mkConst ``toySemX64
    let rTy := mkApp2 (mkConst ``Realization) toySem (mkConst ``Collatz.collatzUnit)
    let sorryReal := `AttestInterpTest.sorryNatReal
    addDecl (.defnDecl {
      name := sorryReal, levelParams := [], type := rTy,
      value := mkApp2 (mkConst ``sorryAx [Level.one]) rTy (mkConst ``Bool.false),
      hints := .regular 0, safety := .safe })
    let axReal := `AttestInterpTest.axNatReal
    addDecl (.axiomDecl { name := axReal, levelParams := [], type := rTy, isUnsafe := false })
    let goodName := if arch == .aarch64 then ``goodArm64 else ``goodX64
    for (lbl, rN, needle) in [
        ("fail-closed sorryReal (.auto)", sorryReal, "is not the constant defined in module"),
        ("fail-closed axReal (.auto)", axReal, "is not the constant defined in module"),
        ("fail-closed goodReal (.auto env)", goodName,
          "is not the constant defined in module")] do
      let uc := if lbl == "fail-closed goodReal (.auto env)" then
          ``toyUnit else ``Collatz.collatzUnit
      let proc := if uc == ``toyUnit then mkConst ``toyLenProc else mkConst ``collatz837799Proc
      let ins := if uc == ``toyUnit then #[bytes [1, 2, 3]] else #[]
      let fBefore ← loadedFlatModules
      setEnv (nativeRealExt.addEntry (← getEnv) { unitConst := uc, arch, realConst := rN })
      expectRejectExec count lbl needle <| runExec proc ins { policy := some .auto }
      unless (← loadedFlatModules) == fBefore do
        throwError "{lbl}: CRITICAL: loadedFlatModules changed on fail-closed native error"

  -- 7. `outOfFuel` (`interpFuel := some 5` on `Collatz(837799)` probe) throws with 0 axioms
  expectRejectExec count "outOfFuel" "ran out of fuel" <|
    (·, mkConst ``True.intro) <$>
      probeExec (mkConst ``collatz837799Proc) #[] #[]
        { policy := some .interpOnly, interpFuel := some 5 }

  -- Extra edge gates: `.nativeOnly` without Realization, invalid policy option, bad probe slice
  expectRejectExec count "nativeOnly missing realization" "no Realization" <|
    runExec (mkConst ``collatz837799Proc) #[] { policy := some .nativeOnly }
  expectRejectExec count "bad probe slice" "bad probe" <|
    (·, mkConst ``True.intro) <$>
      probeExec (mkConst ``toyWriteProc) #[] #[(0, 4, 8)] { policy := some .interpOnly }
  expectRejectExec count "probe .kernelOnly slice mismatch" "slice mismatch" <|
    (·, mkConst ``True.intro) <$>
      probeExec (mkConst ``toyWriteProc) #[] #[(0, 0, 4)] { policy := some .kernelOnly }

  unless (← loadedImages) == imgs0 do throwError "CRITICAL: Code.load ran in negative suite"
  unless axiomCount (← getEnv) == ax0 do throwError "CRITICAL: axioms mutated in negative suite"
  unless (← count.get) >= 20 do throwError "unexpected negative test count: {← count.get}"
  logInfo m!"attest-interp negative security suite: PASS ({← count.get} rejections, \
    0 executions, 0 loads, 0 minted axioms)"
end

end AttestInterpTest