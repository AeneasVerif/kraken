/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.Native.Realize
public import LeanQbe.T.Amd64.AsmV2.ImageCheck
public import LeanQbe.T.Examples.NumOpt.Amd64.VarProShift.Cert
public import LeanQbe.T.Examples.NumOpt.Amd64.VarProShift.Meta
public import LeanQbe.T.Examples.NumOpt.Amd64.VarProShift.Lit
import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
import LeanQbe.T.Examples.NumOpt.Amd64.VarProShift.Sk
import LeanQbe.T.Examples.NumOpt.Amd64.VarProShift.Chk
meta import Lean
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Examples.NumOpt.Amd64.VarProShift.Cert
meta import LeanQbe.T.Examples.NumOpt.Amd64.VarProShift.Meta
meta import LeanQbe.T.Examples.NumOpt.Amd64.VarProShift.Lit
meta import LeanQbe.T.Examples.NumOpt.Amd64.VarProShift.Chk

/-!
# Closed x86-64 `CodeImage` of `NumOpt.Src.Spectral.VarProShift` (`21` fns, `1` export)

Exports:
- `bwen_varpro_shift_apply_bytes`
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Amd64.VarProShift

open LeanQbe.T LeanQbe.T.Amd64 LeanQbe.T.Amd64.AsmV2 LeanQbe.T.Amd64.AsmV2.ImageCheck
open LeanQbe.T.Amd64.Native

open LeanQbe.T.Amd64.AsmV2.ImageCheck in
x64_chain_image bwenVarProShiftImg := bwenVarProShiftCert.code
  from [ds0, ds1]
  with [chk0, chk1]
  using bwenVarProShiftMeta
  proof bwenVarProShiftCode_eq_flatten

public theorem bwenVarProShift_abiClean : abiClean bwenVarProShiftCert.code = true := by
  rw [bwenVarProShiftCode_eq_flatten]
  simp only [List.flatten_cons, List.flatten_nil, List.append_nil, abiClean_append,
    abiClean_ds0, abiClean_ds1, Bool.and_self]

public theorem bwenVarProShift_noBareRelLabel :
    ∀ base : Int64, base.toUInt64.toNat + bwenVarProShiftImg.text.size < 2 ^ 64 →
      noBareRelLabelProg (bwenVarProShiftImg.hostOf base).prog = true := by
  intro base _
  change noBareRelLabelProg bwenVarProShiftCert.code = true
  rw [bwenVarProShiftCode_eq_flatten]
  simp only [List.flatten_cons, List.flatten_nil, List.append_nil, noBareRelLabelProg_append,
    noBareRel_ds0, noBareRel_ds1, Bool.and_self]

end LeanQbe.T.Examples.NumOpt.Amd64.VarProShift

namespace LeanQbe.T.Examples.NumOpt.Amd64.VarProShiftImg

public abbrev bwenVarProShiftImg :=
  LeanQbe.T.Examples.NumOpt.Amd64.VarProShift.bwenVarProShiftImg

public noncomputable abbrev bwenVarProShiftCert :=
  LeanQbe.T.Examples.NumOpt.Amd64.VarProShift.bwenVarProShiftCert

end LeanQbe.T.Examples.NumOpt.Amd64.VarProShiftImg
