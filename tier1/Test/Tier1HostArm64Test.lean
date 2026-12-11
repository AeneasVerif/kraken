module

public import Tier1Test
public import Tier1.Host.Arm64
public meta import Lean
public meta import Tier1Test
public meta import Tier1.Host.Arm64

/-!
# Static `Tier1.Host.Arm64` + `Tier1.PostKit` Attested Execution Test (`Tier1HostArm64Test`)
-/

set_option autoImplicit false

namespace Tier1HostArm64Test

meta section
elab "emit_postkit_arm64_auto_test " nm:ident : command =>
  Lean.Elab.Command.liftTermElabM <|
    Tier1Test.runPostKitAutoTest .aarch64 "Tier1.Host.Arm64" 13 17 nm.getId
end

public section

emit_postkit_arm64_auto_test postkit_addMod25519_arm64_auto_ok

end

end Tier1HostArm64Test
