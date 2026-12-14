/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Arm64.Native.Realize
public import LeanQbe.T.Arm64.AsmV2.ImageCheck
public import LeanQbe.T.Examples.BRep.Proofs.BezierCertWp
public import LeanQbe.T.Native.ExecConfig
public import LeanQbe.T.MainCertSegApi
import LeanQbe.T.Arm64.Native.RealizeElab
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Arm64.Native.RealizeElab
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Examples.BRep.Proofs.BezierCertWp

/-!
# Closed Host-Free AAPCS64 Arm64 `byteSem` Realization (`NativeBRepBezierCert`)

Zero `hbuild` hypotheses, `0` x86-64 imports, `<= std3`, `0` `sorry`, `0` `unsafe`:
* `brepBezierCertCert`: verified AAPCS64 Arm64 compiler certificate for all `5` pure-GPR functions
  of `brepBezierCertUnit.mod`.
* `brepBezierCertImg`: kernel-validated `Nat`-literal relocation-free `ImageLit` exporting all
  `5` Phase-2 `BezierCert` entrypoints (`brep_bezier_check_ctrl_net_box`,
  `brep_bezier_check_de_casteljau_mid`, `brep_bezier_check_c1_join`,
  `brep_lathe_check_pinch_guard`, `brep_helix_check_rational_guard`).
* `@[native_realization] brepBezierCertReal : Realization byteSem brepBezierCertUnit`
  (guarded by `#assert_std3`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Arm64.NativeBRepBezierCert

open LeanQbe.T LeanQbe.T.Native LeanQbe.T.Examples.BRep.Proofs
open LeanQbe.T.Arm64 LeanQbe.T.Arm64.AsmV2 LeanQbe.T.Arm64.AsmV2.ImageCheck
open LeanQbe.T.Arm64.Native

qbe_realize brepBezierCertUnit exports
  [ "brep_bezier_check_ctrl_net_box",
    "brep_bezier_check_de_casteljau_mid",
    "brep_bezier_check_c1_join",
    "brep_lathe_check_pinch_guard",
    "brep_helix_check_rational_guard" ]
  (name := brepBezierCert)

#assert_std3 brepBezierCertReal

end LeanQbe.T.Examples.BRep.Arm64.NativeBRepBezierCert
