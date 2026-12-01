module

public import LeanQbe.T.Amd64.Examples.NativeCollatz
meta import LeanQbe.T.Amd64.Examples.NativeCollatz

set_option autoImplicit false

namespace CollatzDemo

/-- Host-architecture closed realization of `collatzUnit` (x86-64). -/
@[expose] public noncomputable def hostCollatzReal :
    LeanQbe.T.Native.Realization LeanQbe.T.Amd64.Native.pinnedSem
      LeanQbe.T.Examples.Native.Collatz.collatzUnit :=
  LeanQbe.T.Amd64.Examples.NativeCollatz.collatzReal

end CollatzDemo
