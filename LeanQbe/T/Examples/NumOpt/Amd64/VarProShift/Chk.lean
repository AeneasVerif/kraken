/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.AsmV2.ImageCheck
import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
public import LeanQbe.T.Examples.NumOpt.Amd64.VarProShift.Cert
public import LeanQbe.T.Examples.NumOpt.Amd64.VarProShift.Meta
public import LeanQbe.T.Examples.NumOpt.Amd64.VarProShift.Enc
public import LeanQbe.T.Examples.NumOpt.Amd64.VarProShift.Lit
meta import Lean
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Examples.NumOpt.Amd64.VarProShift.Cert
meta import LeanQbe.T.Examples.NumOpt.Amd64.VarProShift.Meta
meta import LeanQbe.T.Examples.NumOpt.Amd64.VarProShift.Enc
meta import LeanQbe.T.Examples.NumOpt.Amd64.VarProShift.Lit

/-! # Pass-3 Kernel Validation Shards for `bwenVarProShiftImg` (`0..1`) -/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Amd64.VarProShift

open LeanQbe.T.Amd64.AsmV2.ImageCheck

x64_check_shard chk0 := ds0 with enc0 on bwenVarProShiftImg using bwenVarProShiftMeta at 0
x64_check_shard chk1 := ds1 with enc1 on bwenVarProShiftImg using bwenVarProShiftMeta at 1

end LeanQbe.T.Examples.NumOpt.Amd64.VarProShift
