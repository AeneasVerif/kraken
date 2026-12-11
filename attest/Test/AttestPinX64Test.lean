module

public import LeanQbeAttest
public import AttestCommon
import LeanQbe.T.Amd64.Native.ByteSem
meta import AttestCommon

/-!
# The Genuine Amd64 Pin (`AttestPinX64Test`)
-/

set_option autoImplicit false

run_meta AttestCommon.runAttestPinTest .x86_64 "Amd64" ``LeanQbe.T.Amd64.Native.byteSem
