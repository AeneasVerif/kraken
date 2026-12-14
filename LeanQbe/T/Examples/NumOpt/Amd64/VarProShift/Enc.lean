/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.AsmV2.ImageCheck
import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
import LeanQbe.T.Examples.NumOpt.Amd64.VarProShift.Cert
import LeanQbe.T.Examples.NumOpt.Amd64.VarProShift.Meta
meta import Lean
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Examples.NumOpt.Amd64.VarProShift.Cert
meta import LeanQbe.T.Examples.NumOpt.Amd64.VarProShift.Meta

/-! # Pass-2 Encode Shards for `bwenVarProShiftImg` (`0..1`) -/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Amd64.VarProShift

open LeanQbe.T.Amd64.AsmV2.ImageCheck

x64_encode_shard enc0 := ds0 from bwenVarProShiftMeta at 0
x64_encode_shard enc1 := ds1 from bwenVarProShiftMeta at 1

end LeanQbe.T.Examples.NumOpt.Amd64.VarProShift
