module

public import LeanQbeAttest
public import AttestCommon
import LeanQbe.T.Arm64.Native.ByteSem
meta import AttestCommon

/-!
# The Genuine Arm64 Pin (`AttestPinArm64Test`)
-/

set_option autoImplicit false

run_meta AttestCommon.runAttestPinTest .aarch64 "Arm64" ``LeanQbe.T.Arm64.Native.byteSem
