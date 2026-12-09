module

public import Tier1.PostKit
public import Tier1.Host.Arm64
public import LeanQbe.T.Examples.Native.Curve25519Limbs
public import LeanQbeAttest
public meta import Lean
public meta import Tier1.PostKit
public meta import Tier1.Host.Arm64
public meta import LeanQbe.T.Examples.Native.Curve25519Limbs
public meta import LeanQbeAttest

/-!
# Static `Tier1.Host.Arm64` + `Tier1.PostKit` Attested Execution Test (`Tier1HostArm64Test`)
-/

set_option autoImplicit false

namespace Tier1HostArm64Test

open LeanQbe.T.Native
open LeanQbe.T.Examples.Native.Curve25519Limbs
open Tier1.PostKit

meta section

open Lean Meta

private def mkLe32Bytes (lo : UInt8) : ByteArray := Id.run do
  let mut ba := ByteArray.emptyWithCapacity 32
  ba := ba.push lo
  for _ in [1:32] do
    ba := ba.push 0
  return ba

elab "emit_postkit_arm64_auto_test " nm:ident : command => Elab.Command.liftTermElabM do
  let hasArm ← Tier1.Host.hostHasNativeRealization ``curve25519Unit
  if LeanQbe.Native.hostArch? == some .aarch64 && !hasArm then
    throwError "expected Tier1.Host.Arm64 to register curve25519Unit realization on aarch64"
  let aBA := mkLe32Bytes 13
  let bBA := mkLe32Bytes 17
  let (res, hPost) ← LeanQbe.Attest.runExec (mkConst ``addMod25519Proc) #[aBA, bBA]
    { policy := some .auto }
  unless res.rc == 1 do
    throwError "expected rc=1, got rc={res.rc}"
  if hasArm && res.mechanism != .native .aarch64 then
    throwError "expected .native .aarch64 on aarch64 host, got {repr res.mechanism}"
  let parts ← destructNativePost hPost 2 (some 1)
  unless parts.inSbs.size == 2 && parts.outSbs?.map Array.size == some 1 do
    throwError "unexpected destructNativePost sizes"
  let postTy ← inferType hPost
  addDecl <| .thmDecl {
    name := (← getCurrNamespace) ++ nm.getId
    levelParams := []
    type := postTy
    value := hPost
  }

end

public section

emit_postkit_arm64_auto_test postkit_addMod25519_arm64_auto_ok

end

end Tier1HostArm64Test
