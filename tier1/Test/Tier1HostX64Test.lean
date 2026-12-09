module

public import Tier1.PostKit
public import Tier1.Host.X64
public import LeanQbe.T.Examples.Native.Curve25519Limbs
public import LeanQbeAttest
public meta import Lean
public meta import Tier1.PostKit
public meta import Tier1.Host.X64
public meta import LeanQbe.T.Examples.Native.Curve25519Limbs
public meta import LeanQbeAttest

/-!
# Static `Tier1.Host.X64` + `Tier1.PostKit` Attested Execution Test (`Tier1HostX64Test`)
-/

set_option autoImplicit false

namespace Tier1HostX64Test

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

elab "emit_postkit_x64_auto_test " nm:ident : command => Elab.Command.liftTermElabM do
  let hasX64 ← Tier1.Host.hostHasNativeRealization ``curve25519Unit
  if LeanQbe.Native.hostArch? == some .x86_64 && !hasX64 then
    throwError "expected Tier1.Host.X64 to register curve25519Unit realization on x86-64"
  let aBA := mkLe32Bytes 9
  let bBA := mkLe32Bytes 11
  let (res, hPost) ← LeanQbe.Attest.runExec (mkConst ``addMod25519Proc) #[aBA, bBA]
    { policy := some .auto }
  unless res.rc == 1 do
    throwError "expected rc=1, got rc={res.rc}"
  if hasX64 && res.mechanism != .native .x86_64 then
    throwError "expected .native .x86_64 on x86-64 host, got {repr res.mechanism}"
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

emit_postkit_x64_auto_test postkit_addMod25519_auto_ok

end

end Tier1HostX64Test
