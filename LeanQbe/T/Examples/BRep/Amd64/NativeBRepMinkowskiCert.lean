/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.Native.Realize
public import LeanQbe.T.Amd64.AsmV2.ImageCheck
public import LeanQbe.T.Examples.BRep.Proofs.MinkowskiCertWp
public import LeanQbe.T.Native.ExecConfig
public import LeanQbe.T.MainCertSegApi
import LeanQbe.T.Amd64.Native.RealizeElab
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Amd64.Native.RealizeElab
meta import LeanQbe.T.Examples.BRep.Proofs.MinkowskiCertWp
meta import LeanQbe.T.Native.Std3Guard

/-!
# Closed Host-Free SysV x86-64 `byteSem` Realization (`NativeBRepMinkowskiCert`)

Zero `hbuild` hypotheses, `0` Arm64 imports, `<= std3`, `0` `sorry`, `0` `unsafe`:
* Compiles all `5` pure-GPR functions of `brepMinkowskiCertUnit` to relocation-free SysV x86-64
  machine code (`brepMinkowskiCertImg`) and proves `abiClean` + `noBareRelLabelProg`.
* Registers `@[native_realization] brepMinkowskiCertReal : Realization byteSem
  brepMinkowskiCertUnit` (guarded by `#assert_std3`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Amd64.NativeBRepMinkowskiCert

open LeanQbe.T.Examples.BRep.Proofs
open LeanQbe.T.Amd64.Native

qbe_realize brepMinkowskiCertUnit exports
  [ "brep_mink_check_offset_plane"
  , "brep_mink_check_cyl_edge"
  , "brep_mink_check_sphere_corner"
  , "brep_check_minkowski_offset"
  , "brep_mink_check_bounds_monotone"
  ] (name := brepMinkowskiCert)

#assert_std3 brepMinkowskiCertReal

end LeanQbe.T.Examples.BRep.Amd64.NativeBRepMinkowskiCert
