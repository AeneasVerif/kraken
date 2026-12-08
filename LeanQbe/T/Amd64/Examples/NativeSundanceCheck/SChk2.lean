/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.AsmV2.ImageCheck
import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
public import LeanQbe.T.Amd64.Examples.NativeSundanceCheck.SCert
public import LeanQbe.T.Amd64.Examples.NativeSundanceCheck.SMeta
public import LeanQbe.T.Amd64.Examples.NativeSundanceCheck.SEnc1
public import LeanQbe.T.Amd64.Examples.NativeSundanceCheck.SLit
meta import Lean
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Amd64.Examples.NativeSundanceCheck.SCert
meta import LeanQbe.T.Amd64.Examples.NativeSundanceCheck.SMeta
meta import LeanQbe.T.Amd64.Examples.NativeSundanceCheck.SEnc1
meta import LeanQbe.T.Amd64.Examples.NativeSundanceCheck.SLit

/-!
# Pass-3 Kernel Validation Shard 2/4 (Amd64 `NativeSundanceCheck`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Examples.NativeSundanceCheck

open LeanQbe.T.Amd64.AsmV2.ImageCheck

x64_check_shard chk4 := ds4 with enc4 on sundanceImg using sundanceMeta at 4
x64_check_shard chk5 := ds5 with enc5 on sundanceImg using sundanceMeta at 5

end LeanQbe.T.Amd64.Examples.NativeSundanceCheck
