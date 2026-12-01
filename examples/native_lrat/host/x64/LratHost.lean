module

public import LeanQbe.T.Amd64.Examples.NativeLratBytes
meta import LeanQbe.T.Amd64.Examples.NativeLratBytes

set_option autoImplicit false

namespace LratDemo

/-- Host-architecture closed realization of `lratUnit` (x86-64). -/
@[expose] public noncomputable def hostLratReal :
    LeanQbe.T.Native.Realization LeanQbe.T.Amd64.Native.pinnedSem
      LeanQbe.T.Examples.Native.LratBytes.lratUnit :=
  LeanQbe.T.Amd64.Examples.NativeLratBytes.lratReal

end LratDemo
