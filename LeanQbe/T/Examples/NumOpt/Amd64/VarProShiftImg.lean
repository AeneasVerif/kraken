/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.Native.Realize
public import LeanQbe.T.Amd64.AsmV2.ImageCheck
public import LeanQbe.T.Examples.NumOpt.Amd64.VarProShift.Cert
import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Examples.NumOpt.Amd64.VarProShift.Cert

/-!
# Closed x86-64 `CodeImage` of `NumOpt.Src.Spectral.VarProShift` (`21` fns, `1` export)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Amd64.VarProShift

open LeanQbe.T LeanQbe.T.Amd64 LeanQbe.T.Amd64.AsmV2 LeanQbe.T.Amd64.AsmV2.ImageCheck
open LeanQbe.T.Amd64.Native

public section

open scoped LeanQbe.T.Amd64.AsmV2.ImageCheck in
x64_auto_chain_image bwenVarProShiftImg := LeanQbe.T.LinkedCert.code bwenVarProShiftCert
  exports ["bwen_varpro_shift_apply_bytes"]

public theorem bwenVarProShift_abiClean :
    abiClean bwenVarProShiftCert.code = true :=
  bwenVarProShiftImg.shards.abiClean_prog

public theorem bwenVarProShift_noBareRelLabel :
    ∀ base : Int64, base.toUInt64.toNat + bwenVarProShiftImg.text.size < 2 ^ 64 →
      noBareRelLabelProg (bwenVarProShiftImg.hostOf base).prog = true := by
  intro base _
  exact bwenVarProShiftImg.shards.noBareRel_prog

end

end LeanQbe.T.Examples.NumOpt.Amd64.VarProShift

namespace LeanQbe.T.Examples.NumOpt.Amd64.VarProShiftImg

public abbrev bwenVarProShiftImg :=
  LeanQbe.T.Examples.NumOpt.Amd64.VarProShift.bwenVarProShiftImg

public noncomputable abbrev bwenVarProShiftCert :=
  LeanQbe.T.Examples.NumOpt.Amd64.VarProShift.bwenVarProShiftCert

end LeanQbe.T.Examples.NumOpt.Amd64.VarProShiftImg
