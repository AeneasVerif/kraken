/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.Native.Realize
public import LeanQbe.T.Amd64.AsmV2.ImageCheck
public import LeanQbe.T.Examples.BRep.Proofs.ProfilesCertWp
public import LeanQbe.T.Native.ExecConfig
public import LeanQbe.T.MainCertSegApi
import LeanQbe.T.Amd64.Native.RealizeElab
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Amd64.Native.RealizeElab
meta import LeanQbe.T.Examples.BRep.Proofs.ProfilesCertWp
meta import LeanQbe.T.Native.Std3Guard

/-!
# Closed Host-Free SysV x86-64 `byteSem` Realization (`NativeBRepProfilesCert`)

Zero `hbuild` hypotheses, `0` Arm64 imports, `<= std3`, `0` `sorry`, `0` `unsafe`:
* Compiles all `9` pure-GPR functions of `brepProfilesCertUnit` to relocation-free SysV x86-64
  machine code (`brepProfilesCertImg`) and proves `abiClean` + `noBareRelLabelProg`.
* Registers `@[native_realization] brepProfilesCertReal : Realization byteSem brepProfilesCertUnit`
  (guarded by `#assert_std3`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Amd64.NativeBRepProfilesCert

open LeanQbe.T.Examples.BRep.Proofs
open LeanQbe.T.Amd64.Native

qbe_realize brepProfilesCertUnit exports
  [ "brep_prof_basis3_bounded"
  , "brep_prof_basis3_det"
  , "brep_prof_basis3_householder_ok"
  , "brep_prof_basis3_restore_ok"
  , "brep_prof_check_arc2d_exact"
  , "brep_prof_check_revolve_bounds"
  , "brep_prof_check_mirror_det_flip"
  , "brep_toponame_edge_key_cmp"
  , "brep_toponame_check_edge_lineage"
  ] (name := brepProfilesCert)

#assert_std3 brepProfilesCertReal

end LeanQbe.T.Examples.BRep.Amd64.NativeBRepProfilesCert
