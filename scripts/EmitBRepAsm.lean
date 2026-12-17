/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LeanQbe.T.Examples.BRep.Amd64.NativeBRepPureGprFull
import LeanQbe.T.Examples.BRep.Amd64.NativeBRepExactRat
import LeanQbe.T.Examples.BRep.Amd64.NativeBRepStepExport
import LeanQbe.T.Examples.BRep.Query.Amd64.NativeConstraintsSolve
import LeanQbe.T.Examples.BRep.Amd64.NativeValidMap2DCert
import LeanQbe.T.Examples.BRep.Amd64.NativeBRepMinkowskiCert
import LeanQbe.T.Examples.BRep.Amd64.NativeBRepProfilesCert
import LeanQbe.T.Examples.BRep.Amd64.NativeBRepBezierCert
import LeanQbe.T.Examples.BRep.Amd64.NativeBRepRurNfp
import LeanQbe.T.Examples.BRep.Amd64.NativeBRepBsp3D
import LeanQbe.T.Examples.NumOpt.Amd64.NativeSlvs1Krawczyk
import LeanQbe.T.Examples.NumOpt.Amd64.NativeSlvs2Krawczyk
import scripts.EmitAsmCommon

/-!
Standalone unified emitter invoked via `lake env lean --run scripts/EmitBRepAsm.lean`:
emits kernel-verified SysV x86-64 `.byte` machine-code assembly directly from ALL 12
closed host-free `Realization byteSem` `CodeImage`s (`<= std3`, `0 sorry`, `0` relocations):
* `pure_gpr_full`     (`NativeBRepPureGprFull.brepPureGprFullImg`, 43 exported fns)
* `exact_rat`         (`NativeBRepExactRat.brepExactRatImg`, 21 exported fns)
* `step_export`       (`NativeBRepStepExport.brepStepExportImg`, 12 exported fns)
* `constraints_solve` (`NativeConstraintsSolve.bqSolveImg`, 26 exported fns)
* `validmap2d_cert`   (`NativeValidMap2DCert.validMap2DCertImg`, 3 exported fns)
* `minkowski_cert`    (`NativeBRepMinkowskiCert.brepMinkowskiCertImg`, 5 exported fns)
* `profiles_cert`     (`NativeBRepProfilesCert.brepProfilesCertImg`, 9 exported fns)
* `bezier_cert`       (`NativeBRepBezierCert.brepBezierCertImg`, 5 exported fns)
* `rur_nfp`           (`NativeBRepRurNfp.brepRurNfpImg`, 23 exported fns / 349 total)
* `bsp3d`             (`NativeBRepBsp3D.brepBsp3DImg`, 10 exported fns / 12 total)
* `slvs1_krawczyk`    (`NativeSlvs1Krawczyk.slvs1KrawczykImg`, 3 exported fns)
* `slvs2_krawczyk`    (`NativeSlvs2Krawczyk.slvs2KrawczykImg`, 6 exported fns / 56 total)

Usage:
  lake env lean --run scripts/EmitBRepAsm.lean [--target <name>|all] [--out <file.S>]
  lake env lean --run scripts/EmitBRepAsm.lean --targets t1,t2,... --out-dir <dir>
  lake env lean --run scripts/EmitBRepAsm.lean --target all --out-dir <dir> [--stats]
  lake env lean --run scripts/EmitBRepAsm.lean --list
-/

private def directTargets : List EmitAsmCommon.TargetDesc :=
  let imgPure := LeanQbe.T.Examples.BRep.Amd64.NativeBRepPureGprFull.brepPureGprFullImg
  let imgRat := LeanQbe.T.Examples.BRep.Amd64.NativeBRepExactRat.brepExactRatImg
  let imgStep := LeanQbe.T.Examples.BRep.Amd64.NativeBRepStepExport.brepStepExportImg
  let imgCs := LeanQbe.T.Examples.BRep.Query.Amd64.NativeConstraintsSolve.bqSolveImg
  let imgVm2d := LeanQbe.T.Examples.BRep.Amd64.NativeValidMap2DCert.validMap2DCertImg
  let imgMink := LeanQbe.T.Examples.BRep.Amd64.NativeBRepMinkowskiCert.brepMinkowskiCertImg
  let imgProf := LeanQbe.T.Examples.BRep.Amd64.NativeBRepProfilesCert.brepProfilesCertImg
  let imgBez := LeanQbe.T.Examples.BRep.Amd64.NativeBRepBezierCert.brepBezierCertImg
  let imgRurNfp := LeanQbe.T.Examples.BRep.Amd64.NativeBRepRurNfp.brepRurNfpImg
  let imgBsp3d := LeanQbe.T.Examples.BRep.Amd64.NativeBRepBsp3D.brepBsp3DImg
  let imgSlvs := LeanQbe.T.Examples.NumOpt.Amd64.NativeSlvs1Krawczyk.slvs1KrawczykImg
  let imgSlvs2 := LeanQbe.T.Examples.NumOpt.Amd64.NativeSlvs2Krawczyk.slvs2KrawczykImg
  [ { name := "pure_gpr_full"
      thmName := "LeanQbe.T.Examples.BRep.Amd64.NativeBRepPureGprFull.brepPureGprFullReal"
      baseSym := "brep_pure_gpr_full_img_base"
      defaultFile := "verified_brep_pure_gpr_full_x64.S"
      bytes := imgPure.text
      entries := imgPure.entries }
  , { name := "exact_rat"
      thmName := "LeanQbe.T.Examples.BRep.Amd64.NativeBRepExactRat.brepExactRatReal"
      baseSym := "brep_exact_rat_img_base"
      defaultFile := "verified_brep_exact_rat_x64.S"
      bytes := imgRat.text
      entries := imgRat.entries }
  , { name := "step_export"
      thmName := "LeanQbe.T.Examples.BRep.Amd64.NativeBRepStepExport.brepStepExportReal"
      baseSym := "brep_step_export_img_base"
      defaultFile := "verified_brep_step_export_x64.S"
      bytes := imgStep.text
      entries := imgStep.entries }
  , { name := "constraints_solve"
      thmName := "LeanQbe.T.Examples.BRep.Query.Amd64.NativeConstraintsSolve.bqSolveReal"
      baseSym := "brep_constraints_solve_img_base"
      defaultFile := "verified_brep_constraints_solve_x64.S"
      bytes := imgCs.text
      entries := imgCs.entries }
  , { name := "validmap2d_cert"
      thmName := "LeanQbe.T.Examples.BRep.Amd64.NativeValidMap2DCert.validMap2DCertReal"
      baseSym := "brep_validmap2d_cert_img_base"
      defaultFile := "verified_brep_validmap2d_cert_x64.S"
      bytes := imgVm2d.text
      entries := imgVm2d.entries }
  , { name := "minkowski_cert"
      thmName := "LeanQbe.T.Examples.BRep.Amd64.NativeBRepMinkowskiCert.brepMinkowskiCertReal"
      baseSym := "brep_minkowski_cert_img_base"
      defaultFile := "verified_brep_minkowski_cert_x64.S"
      bytes := imgMink.text
      entries := imgMink.entries }
  , { name := "profiles_cert"
      thmName := "LeanQbe.T.Examples.BRep.Amd64.NativeBRepProfilesCert.brepProfilesCertReal"
      baseSym := "brep_profiles_cert_img_base"
      defaultFile := "verified_brep_profiles_cert_x64.S"
      bytes := imgProf.text
      entries := imgProf.entries }
  , { name := "bezier_cert"
      thmName := "LeanQbe.T.Examples.BRep.Amd64.NativeBRepBezierCert.brepBezierCertReal"
      baseSym := "brep_bezier_cert_img_base"
      defaultFile := "verified_brep_bezier_cert_x64.S"
      bytes := imgBez.text
      entries := imgBez.entries }
  , { name := "rur_nfp"
      thmName := "LeanQbe.T.Examples.BRep.Amd64.NativeBRepRurNfp.brepRurNfpReal"
      baseSym := "brep_rur_nfp_img_base"
      defaultFile := "verified_brep_rur_nfp_x64.S"
      bytes := imgRurNfp.text
      entries := imgRurNfp.entries }
  , { name := "bsp3d"
      thmName := "LeanQbe.T.Examples.BRep.Amd64.NativeBRepBsp3D.brepBsp3DReal"
      baseSym := "brep_bsp3d_img_base"
      defaultFile := "verified_brep_bsp3d_x64.S"
      bytes := imgBsp3d.text
      entries := imgBsp3d.entries }
  , { name := "slvs1_krawczyk"
      thmName := "LeanQbe.T.Examples.NumOpt.Amd64.NativeSlvs1Krawczyk.slvs1KrawczykReal"
      baseSym := "slvs1_krawczyk_img_base"
      defaultFile := "verified_slvs1_krawczyk_x64.S"
      bytes := imgSlvs.text
      entries := imgSlvs.entries }
  , { name := "slvs2_krawczyk"
      thmName := "LeanQbe.T.Examples.NumOpt.Amd64.NativeSlvs2Krawczyk.slvs2KrawczykReal"
      baseSym := "slvs2_krawczyk_img_base"
      defaultFile := "verified_slvs2_krawczyk_x64.S"
      bytes := imgSlvs2.text
      entries := imgSlvs2.entries }
  ]

def main (args : List String) : IO UInt32 :=
  EmitAsmCommon.runUnified "EmitBRepAsm" directTargets args
