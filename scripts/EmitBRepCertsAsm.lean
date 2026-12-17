/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LeanQbe.T.Examples.BRep.Amd64.NativeBRepMinkowskiCert
import LeanQbe.T.Examples.BRep.Amd64.NativeBRepProfilesCert
import LeanQbe.T.Examples.BRep.Amd64.NativeBRepBezierCert
import LeanQbe.T.Examples.BRep.Amd64.NativeBRepDcel2D
import LeanQbe.T.Examples.BRep.Query.Amd64.NativeCad2DCert
import LeanQbe.T.Examples.BRep.Amd64.NativeBRepBsp3D
import scripts.EmitAsmCommon

/-!
Standalone emitter invoked via `lake env lean --run scripts/EmitBRepCertsAsm.lean`:
emits kernel-verified SysV x86-64 `.byte` machine-code assembly directly from the
B-Rep `Realization byteSem` `CodeImage`s:
* `minkowski_cert`: `NativeBRepMinkowskiCert.brepMinkowskiCertImg` (5 exported pure-GPR fns)
* `profiles_cert`:  `NativeBRepProfilesCert.brepProfilesCertImg` (9 exported pure-GPR fns)
* `bezier_cert`:    `NativeBRepBezierCert.brepBezierCertImg` (5 exported pure-GPR fns)
* `dcel2d_cert`:    `NativeBRepDcel2D.brepDcel2DImg` (11 exported pure-GPR fns)
* `cad2d_cert`:     `NativeCad2DCert.bqCad2DCertImg` (22 exported pure-GPR fns)
* `bsp3d`:          `NativeBRepBsp3D.brepBsp3DImg` (10 exported pure-GPR fns; 12 verified fns total)

Usage:
  lake env lean --run scripts/EmitBRepCertsAsm.lean \
    --target minkowski_cert|profiles_cert|bezier_cert|dcel2d_cert|cad2d_cert|bsp3d [--out <file.S>]
-/

def main (args : List String) : IO UInt32 :=
  let imgMink := LeanQbe.T.Examples.BRep.Amd64.NativeBRepMinkowskiCert.brepMinkowskiCertImg
  let imgProf := LeanQbe.T.Examples.BRep.Amd64.NativeBRepProfilesCert.brepProfilesCertImg
  let imgBez := LeanQbe.T.Examples.BRep.Amd64.NativeBRepBezierCert.brepBezierCertImg
  let imgDcel := LeanQbe.T.Examples.BRep.Amd64.NativeBRepDcel2D.brepDcel2DImg
  let imgCad := LeanQbe.T.Examples.BRep.Query.Amd64.NativeCad2DCert.bqCad2DCertImg
  let imgBsp := LeanQbe.T.Examples.BRep.Amd64.NativeBRepBsp3D.brepBsp3DImg
  EmitAsmCommon.runMulti "EmitBRepCertsAsm"
    [ { name := "minkowski_cert"
        thmName := "LeanQbe.T.Examples.BRep.Amd64.NativeBRepMinkowskiCert.brepMinkowskiCertReal"
        baseSym := "brep_minkowski_cert_img_base"
        bytes := imgMink.text
        entries := imgMink.entries }
    , { name := "profiles_cert"
        thmName := "LeanQbe.T.Examples.BRep.Amd64.NativeBRepProfilesCert.brepProfilesCertReal"
        baseSym := "brep_profiles_cert_img_base"
        bytes := imgProf.text
        entries := imgProf.entries }
    , { name := "bezier_cert"
        thmName := "LeanQbe.T.Examples.BRep.Amd64.NativeBRepBezierCert.brepBezierCertReal"
        baseSym := "brep_bezier_cert_img_base"
        bytes := imgBez.text
        entries := imgBez.entries }
    , { name := "dcel2d_cert"
        thmName := "LeanQbe.T.Examples.BRep.Amd64.NativeBRepDcel2D.brepDcel2DReal"
        baseSym := "brep_dcel2d_cert_img_base"
        bytes := imgDcel.text
        entries := imgDcel.entries }
    , { name := "cad2d_cert"
        thmName := "LeanQbe.T.Examples.BRep.Query.Amd64.NativeCad2DCert.bqCad2DCertReal"
        baseSym := "bq_cad2d_cert_img_base"
        bytes := imgCad.text
        entries := imgCad.entries }
    , { name := "bsp3d"
        thmName := "LeanQbe.T.Examples.BRep.Amd64.NativeBRepBsp3D.brepBsp3DReal"
        baseSym := "brep_bsp3d_img_base"
        bytes := imgBsp.text
        entries := imgBsp.entries }
    ]
    args (showTarget := true)
