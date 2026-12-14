/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbeTest.T.Lk3cFullKernelArm64AdPlan
import LeanQbe.T.Examples.LeanKernel.FullKernelElf

/-! Arm64 `Ad` kernel-check shard `1/10` (`18` fns). -/

set_option autoImplicit false

public section

namespace LeanQbeTest.T.Lk3cFullKernelArm64AdS1

open LeanQbe.T LeanQbe.T.Arm64 LeanQbe.T.Examples.LeanKernel.FullKernelElf
open LeanQbeTest.T.Lk3cFullKernelArm64AdPlan

theorem lkFkAdArm64_cm1 :
    compileModuleGenDirectAux lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext1 [] 0
      [lkFkAdArm64Mat.fn.f1] [lkFkAdArm64_h1] =
    .ok (lkFkAdArm64_c1, [(lkFkAdArm64Mat.fn.f1.name, lkFkAdArm64_b1)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext1 [] 0
    lkFkAdArm64Mat.fn.f1 lkFkAdArm64Mat.flat.f1 rfl
    lkFkAdArm64_h1 lkFkAdArm64_c1 lkFkAdArm64_b1 (by t_kernel_rfl)

theorem lkFkAdArm64_cm9 :
    compileModuleGenDirectAux lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext9 [] 0
      [lkFkAdArm64Mat.fn.f9] [lkFkAdArm64_h9] =
    .ok (lkFkAdArm64_c9, [(lkFkAdArm64Mat.fn.f9.name, lkFkAdArm64_b9)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext9 [] 0
    lkFkAdArm64Mat.fn.f9 lkFkAdArm64Mat.flat.f9 rfl
    lkFkAdArm64_h9 lkFkAdArm64_c9 lkFkAdArm64_b9 (by t_kernel_rfl)

theorem lkFkAdArm64_cm17 :
    compileModuleGenDirectAux lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext17 [] 0
      [lkFkAdArm64Mat.fn.f17] [lkFkAdArm64_h17] =
    .ok (lkFkAdArm64_c17, [(lkFkAdArm64Mat.fn.f17.name, lkFkAdArm64_b17)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext17 [] 0
    lkFkAdArm64Mat.fn.f17 lkFkAdArm64Mat.flat.f17 rfl
    lkFkAdArm64_h17 lkFkAdArm64_c17 lkFkAdArm64_b17 (by t_kernel_rfl)

theorem lkFkAdArm64_cm25 :
    compileModuleGenDirectAux lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext25 [] 0
      [lkFkAdArm64Mat.fn.f25] [lkFkAdArm64_h25] =
    .ok (lkFkAdArm64_c25, [(lkFkAdArm64Mat.fn.f25.name, lkFkAdArm64_b25)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext25 [] 0
    lkFkAdArm64Mat.fn.f25 lkFkAdArm64Mat.flat.f25 rfl
    lkFkAdArm64_h25 lkFkAdArm64_c25 lkFkAdArm64_b25 (by t_kernel_rfl)

theorem lkFkAdArm64_cm33 :
    compileModuleGenDirectAux lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext33 [] 0
      [lkFkAdArm64Mat.fn.f33] [lkFkAdArm64_h33] =
    .ok (lkFkAdArm64_c33, [(lkFkAdArm64Mat.fn.f33.name, lkFkAdArm64_b33)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext33 [] 0
    lkFkAdArm64Mat.fn.f33 lkFkAdArm64Mat.flat.f33 rfl
    lkFkAdArm64_h33 lkFkAdArm64_c33 lkFkAdArm64_b33 (by t_kernel_rfl)

theorem lkFkAdArm64_cm41 :
    compileModuleGenDirectAux lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext41 [] 0
      [lkFkAdArm64Mat.fn.f41] [lkFkAdArm64_h41] =
    .ok (lkFkAdArm64_c41, [(lkFkAdArm64Mat.fn.f41.name, lkFkAdArm64_b41)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext41 [] 0
    lkFkAdArm64Mat.fn.f41 lkFkAdArm64Mat.flat.f41 rfl
    lkFkAdArm64_h41 lkFkAdArm64_c41 lkFkAdArm64_b41 (by t_kernel_rfl)

theorem lkFkAdArm64_cm49 :
    compileModuleGenDirectAux lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext49 [] 0
      [lkFkAdArm64Mat.fn.f49] [lkFkAdArm64_h49] =
    .ok (lkFkAdArm64_c49, [(lkFkAdArm64Mat.fn.f49.name, lkFkAdArm64_b49)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext49 [] 0
    lkFkAdArm64Mat.fn.f49 lkFkAdArm64Mat.flat.f49 rfl
    lkFkAdArm64_h49 lkFkAdArm64_c49 lkFkAdArm64_b49 (by t_kernel_rfl)

theorem lkFkAdArm64_cm57 :
    compileModuleGenDirectAux lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext57 [] 0
      [lkFkAdArm64Mat.fn.f57] [lkFkAdArm64_h57] =
    .ok (lkFkAdArm64_c57, [(lkFkAdArm64Mat.fn.f57.name, lkFkAdArm64_b57)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext57 [] 0
    lkFkAdArm64Mat.fn.f57 lkFkAdArm64Mat.flat.f57 rfl
    lkFkAdArm64_h57 lkFkAdArm64_c57 lkFkAdArm64_b57 (by t_kernel_rfl)

theorem lkFkAdArm64_cm65 :
    compileModuleGenDirectAux lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext65 [] 0
      [lkFkAdArm64Mat.fn.f65] [lkFkAdArm64_h65] =
    .ok (lkFkAdArm64_c65, [(lkFkAdArm64Mat.fn.f65.name, lkFkAdArm64_b65)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext65 [] 0
    lkFkAdArm64Mat.fn.f65 lkFkAdArm64Mat.flat.f65 rfl
    lkFkAdArm64_h65 lkFkAdArm64_c65 lkFkAdArm64_b65 (by t_kernel_rfl)

theorem lkFkAdArm64_cm73 :
    compileModuleGenDirectAux lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext73 [] 0
      [lkFkAdArm64Mat.fn.f73] [lkFkAdArm64_h73] =
    .ok (lkFkAdArm64_c73, [(lkFkAdArm64Mat.fn.f73.name, lkFkAdArm64_b73)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext73 [] 0
    lkFkAdArm64Mat.fn.f73 lkFkAdArm64Mat.flat.f73 rfl
    lkFkAdArm64_h73 lkFkAdArm64_c73 lkFkAdArm64_b73 (by t_kernel_rfl)

theorem lkFkAdArm64_cm89 :
    compileModuleGenDirectAux lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext89 [] 0
      [lkFkAdArm64Mat.fn.f89] [lkFkAdArm64_h89] =
    .ok (lkFkAdArm64_c89, [(lkFkAdArm64Mat.fn.f89.name, lkFkAdArm64_b89)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext89 [] 0
    lkFkAdArm64Mat.fn.f89 lkFkAdArm64Mat.flat.f89 rfl
    lkFkAdArm64_h89 lkFkAdArm64_c89 lkFkAdArm64_b89 (by t_kernel_rfl)

theorem lkFkAdArm64_cm97 :
    compileModuleGenDirectAux lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext97 [] 0
      [lkFkAdArm64Mat.fn.f97] [lkFkAdArm64_h97] =
    .ok (lkFkAdArm64_c97, [(lkFkAdArm64Mat.fn.f97.name, lkFkAdArm64_b97)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext97 [] 0
    lkFkAdArm64Mat.fn.f97 lkFkAdArm64Mat.flat.f97 rfl
    lkFkAdArm64_h97 lkFkAdArm64_c97 lkFkAdArm64_b97 (by t_kernel_rfl)

theorem lkFkAdArm64_cm105 :
    compileModuleGenDirectAux lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext105 [] 0
      [lkFkAdArm64Mat.fn.f105] [lkFkAdArm64_h105] =
    .ok (lkFkAdArm64_c105, [(lkFkAdArm64Mat.fn.f105.name, lkFkAdArm64_b105)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext105 [] 0
    lkFkAdArm64Mat.fn.f105 lkFkAdArm64Mat.flat.f105 rfl
    lkFkAdArm64_h105 lkFkAdArm64_c105 lkFkAdArm64_b105 (by t_kernel_rfl)

theorem lkFkAdArm64_cm113 :
    compileModuleGenDirectAux lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext113 [] 0
      [lkFkAdArm64Mat.fn.f113] [lkFkAdArm64_h113] =
    .ok (lkFkAdArm64_c113, [(lkFkAdArm64Mat.fn.f113.name, lkFkAdArm64_b113)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext113 [] 0
    lkFkAdArm64Mat.fn.f113 lkFkAdArm64Mat.flat.f113 rfl
    lkFkAdArm64_h113 lkFkAdArm64_c113 lkFkAdArm64_b113 (by t_kernel_rfl)

theorem lkFkAdArm64_cm121 :
    compileModuleGenDirectAux lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext121 [] 0
      [lkFkAdArm64Mat.fn.f121] [lkFkAdArm64_h121] =
    .ok (lkFkAdArm64_c121, [(lkFkAdArm64Mat.fn.f121.name, lkFkAdArm64_b121)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext121 [] 0
    lkFkAdArm64Mat.fn.f121 lkFkAdArm64Mat.flat.f121 rfl
    lkFkAdArm64_h121 lkFkAdArm64_c121 lkFkAdArm64_b121 (by t_kernel_rfl)

theorem lkFkAdArm64_cm129 :
    compileModuleGenDirectAux lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext129 [] 0
      [lkFkAdArm64Mat.fn.f129] [lkFkAdArm64_h129] =
    .ok (lkFkAdArm64_c129, [(lkFkAdArm64Mat.fn.f129.name, lkFkAdArm64_b129)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext129 [] 0
    lkFkAdArm64Mat.fn.f129 lkFkAdArm64Mat.flat.f129 rfl
    lkFkAdArm64_h129 lkFkAdArm64_c129 lkFkAdArm64_b129 (by t_kernel_rfl)

theorem lkFkAdArm64_cm137 :
    compileModuleGenDirectAux lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext137 [] 0
      [lkFkAdArm64Mat.fn.f137] [lkFkAdArm64_h137] =
    .ok (lkFkAdArm64_c137, [(lkFkAdArm64Mat.fn.f137.name, lkFkAdArm64_b137)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext137 [] 0
    lkFkAdArm64Mat.fn.f137 lkFkAdArm64Mat.flat.f137 rfl
    lkFkAdArm64_h137 lkFkAdArm64_c137 lkFkAdArm64_b137 (by t_kernel_rfl)

theorem lkFkAdArm64_cm145 :
    compileModuleGenDirectAux lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext145 [] 0
      [lkFkAdArm64Mat.fn.f145] [lkFkAdArm64_h145] =
    .ok (lkFkAdArm64_c145, [(lkFkAdArm64Mat.fn.f145.name, lkFkAdArm64_b145)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext145 [] 0
    lkFkAdArm64Mat.fn.f145 lkFkAdArm64Mat.flat.f145 rfl
    lkFkAdArm64_h145 lkFkAdArm64_c145 lkFkAdArm64_b145 (by t_kernel_rfl)

end LeanQbeTest.T.Lk3cFullKernelArm64AdS1
