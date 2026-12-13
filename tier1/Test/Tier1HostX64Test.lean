module

public import Tier1Test
public import Tier1.Host.X64
public meta import Lean
public meta import Tier1Test
public meta import Tier1.Host.X64

/-!
# Static `Tier1.Host.X64` + `Tier1.PostKit` Attested Execution Test (`Tier1HostX64Test`)
-/

set_option autoImplicit false

namespace Tier1HostX64Test

meta section
elab "emit_postkit_x64_auto_test " nm:ident : command =>
  Lean.Elab.Command.liftTermElabM <|
    Tier1Test.runPostKitAutoTest .x86_64 "Tier1.Host.X64" 9 11 nm.getId
end

public section

set_option maxHeartbeats 400000 in
emit_postkit_x64_auto_test postkit_addMod25519_auto_ok

end

end Tier1HostX64Test
