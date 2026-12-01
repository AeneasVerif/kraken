module

public import LeanQbe.T.Arm64.Examples.NativeCollatz
meta import LeanQbe.T.Arm64.Examples.NativeCollatz

set_option autoImplicit false

namespace CollatzDemo

/-- Host-architecture closed realization of `collatzUnit` (AArch64). -/
@[expose] public noncomputable def hostCollatzReal :
    LeanQbe.T.Native.Realization LeanQbe.T.Arm64.Native.pinnedSem
      LeanQbe.T.Examples.Native.Collatz.collatzUnit :=
  LeanQbe.T.Arm64.Examples.NativeCollatz.collatzReal

end CollatzDemo
