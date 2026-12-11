module

public import Tier1.PostKit
public import Tier1.Host.None
public import Tier1.Host.QbeCompiler
public import LeanQbe.T.Examples.Native.Curve25519Limbs
public import LeanQbeAttest
public meta import Lean
public meta import Tier1.PostKit
public meta import Tier1.Host.None
public meta import Tier1.Host.QbeCompiler
public meta import LeanQbe.T.Examples.Native.Curve25519Limbs
public meta import LeanQbeAttest

/-!
# Arch-Free Unit Tests for `Tier1.PostKit`, `Tier1.Host.None`, and `Tier1.Host.QbeCompiler`
-/

set_option autoImplicit false

namespace Tier1Test

open LeanQbe.T.Native
open LeanQbe.T.Examples.Native.Curve25519Limbs
open Tier1.PostKit

/-- Direct unit check for `sizedInputs_getElem_zero` and `sizedInputs_getElem_one`. -/
public theorem sizedInputs_getElem_zero_one_unit (a b : SizedBytes) :
    (sizedInputs #[a, b])[0]'(by simp [sizedInputs]) = a.toList ∧
      (sizedInputs #[a, b])[1]'(by simp [sizedInputs]) = b.toList :=
  ⟨sizedInputs_getElem_zero a [b] (by simp [sizedInputs]),
   sizedInputs_getElem_one a b [] (by simp [sizedInputs])⟩

/-- Direct unit check for `mem_cons_elim`. -/
public theorem mem_cons_elim_unit {x a : Nat} {xs : List Nat} (h : x ∈ a :: xs) :
    x = a ∨ x ∈ xs :=
  mem_cons_elim h

public meta section

open Lean Meta

def mkLe32Bytes (lo : UInt8) : ByteArray := Id.run do
  let mut ba := ByteArray.emptyWithCapacity 32
  ba := ba.push lo
  for _ in [1:32] do
    ba := ba.push 0
  return ba

def runPostKitAutoTest (arch : LeanQbe.Native.Arch) (hostMod : String)
    (a b : UInt8) (nm : Name) : Elab.Term.TermElabM Unit := do
  let hasArch ← Tier1.Host.hostHasNativeRealization ``curve25519Unit
  if LeanQbe.Native.hostArch? == some arch && !hasArch then
    throwError "expected {hostMod} to register curve25519Unit realization on {repr arch}"
  let aBA := mkLe32Bytes a
  let bBA := mkLe32Bytes b
  let (res, hPost) ← LeanQbe.Attest.runExec (mkConst ``addMod25519Proc) #[aBA, bBA]
    { policy := some .auto }
  unless res.rc == 1 do
    throwError "expected rc=1, got rc={res.rc}"
  let nArch : NativeArch := match arch with | .x86_64 => .x86_64 | .aarch64 => .aarch64
  if hasArch && res.mechanism != .native nArch then
    throwError "expected .native {repr arch} on {repr arch} host, got {repr res.mechanism}"
  let parts ← destructNativePost hPost 2 (some 1)
  unless parts.inSbs.size == 2 && parts.outSbs?.map Array.size == some 1 do
    throwError "unexpected destructNativePost sizes"
  let postTy ← inferType hPost
  addDecl <| .thmDecl {
    name := (← getCurrNamespace) ++ nm
    levelParams := []
    type := postTy
    value := hPost
  }

end

meta section

open Lean Meta

private def checkKernelExpr (e expectedTy : Expr) : MetaM Unit := do
  let env := (← getEnv).setExporting false
  match Kernel.check env {} e with
  | .error err => throwError "Kernel.check failed: {err.toMessageData {}}"
  | .ok actualTy =>
    unless (Kernel.isDefEq env {} actualTy expectedTy) matches .ok true do
      throwError "Kernel.isDefEq failed:\n  got:  {actualTy}\n  want: {expectedTy}"

elab "emit_postkit_interp_test " nm:ident : command => Elab.Command.liftTermElabM do
  let aBA := mkLe32Bytes 5
  let bBA := mkLe32Bytes 7
  let (res, hPost) ← LeanQbe.Attest.runExec (mkConst ``addMod25519Proc) #[aBA, bBA]
    { policy := some .interpOnly }
  unless res.rc == 1 && res.mechanism == .interp do
    throwError "expected rc=1 via .interp, got rc={res.rc} ({repr res.mechanism})"
  let parts ← destructNativePost hPost 2 (some 1)
  unless parts.inSbs.size == 2 do
    throwError "expected 2 input SizedBytes, got {parts.inSbs.size}"
  let some outSbs := parts.outSbs?
    | throwError "expected some outSbs"
  unless outSbs.size == 1 do
    throwError "expected 1 output SizedBytes, got {outSbs.size}"

  -- Verify `mkSbLit`, `mkSbValidProof`, `mkDefEqRefl`, and `mkSbToListEqOfList` in the kernel.
  let sb0Lit := mkSbLit aBA
  checkKernelExpr (mkDefEqRefl (mkConst ``SizedBytes) parts.inSbs[0]! sb0Lit)
    (← mkEq parts.inSbs[0]! sb0Lit)
  checkKernelExpr (mkSbValidProof sb0Lit) (mkApp (mkConst ``SizedBytes.Valid) sb0Lit)
  let bytesListE := toExpr aBA.toList
  checkKernelExpr (mkSbToListEqOfList sb0Lit bytesListE)
    (← mkEq (mkApp (mkConst ``SizedBytes.toList) sb0Lit) bytesListE)

  -- Verify `buildListForallGen` in the kernel over the two input `SizedBytes` literals.
  let sbTy := mkConst ``SizedBytes
  let validPrfs := #[mkSbValidProof parts.inSbs[0]!, mkSbValidProof parts.inSbs[1]!]
  let (listE, forallPrf) ← buildListForallGen sbTy parts.inSbs validPrfs fun x =>
    return mkApp (mkConst ``SizedBytes.Valid) x
  let forallTy ← withLocalDeclD `x sbTy fun xF => do
    withLocalDeclD `hx (← mkAppM ``Membership.mem #[listE, xF]) fun hxF => do
      mkForallFVars #[xF, hxF] (mkApp (mkConst ``SizedBytes.Valid) xF)
  checkKernelExpr forallPrf forallTy

  -- Negative check: requesting 3 inputs on a 2-input call must fail loudly.
  let rejected ←
    try
      let _ ← destructNativePost hPost 3 none
      pure false
    catch _ =>
      pure true
  unless rejected do
    throwError "destructNativePost unexpectedly accepted out-of-range nIns=3"

  -- Verify `Tier1.Host` and `Tier1.Host.QbeCompiler` under `Tier1.Host.None` (0 realizations).
  if ← Tier1.Host.hostHasNativeRealization ``curve25519Unit then
    throwError "unexpected native realization under Tier1.Host.None"
  let _ ← Tier1.Host.effectiveNativeArch?
  let _ ← Tier1.Host.QbeCompiler.effectiveHostPin? .x86_64
  unless (QbeCompiler.hostPin? .x86_64).isSome && (QbeCompiler.hostPin? .aarch64).isSome do
    throwError "expected QbeCompiler.hostPin? entries for x86_64 and aarch64"

  let postTy ← inferType hPost
  addDecl <| .thmDecl {
    name := (← getCurrNamespace) ++ nm.getId
    levelParams := []
    type := postTy
    value := hPost
  }

end

public section

emit_postkit_interp_test postkit_addMod25519_interp_ok

end

end Tier1Test
