/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbeTest.T.Lk3cFullKernelX64AdPlan
import LeanQbe.T.Examples.LeanKernel.FullKernelElf

/-! X64 `Ad` kernel-check shard `1/10` (`18` fns). -/

set_option autoImplicit false

public section

namespace LeanQbeTest.T.Lk3cFullKernelX64AdS1

open LeanQbe.T LeanQbe.T.Amd64 LeanQbe.T.Examples.LeanKernel.FullKernelElf
open LeanQbeTest.T.Lk3cFullKernelX64AdPlan

theorem lkFkAdX64_cm1 :
    compileModuleGenDirectAux lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext1 [] 0
      [lkFkAdX64Mat.fn.f1] [lkFkAdX64_h1] =
    .ok (lkFkAdX64_c1, [(lkFkAdX64Mat.fn.f1.name, lkFkAdX64_b1)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext1 [] 0
    lkFkAdX64Mat.fn.f1 lkFkAdX64Mat.flat.f1 rfl
    lkFkAdX64_h1 lkFkAdX64_c1 lkFkAdX64_b1 (by t_kernel_rfl)

theorem lkFkAdX64_cm9 :
    compileModuleGenDirectAux lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext9 [] 0
      [lkFkAdX64Mat.fn.f9] [lkFkAdX64_h9] =
    .ok (lkFkAdX64_c9, [(lkFkAdX64Mat.fn.f9.name, lkFkAdX64_b9)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext9 [] 0
    lkFkAdX64Mat.fn.f9 lkFkAdX64Mat.flat.f9 rfl
    lkFkAdX64_h9 lkFkAdX64_c9 lkFkAdX64_b9 (by t_kernel_rfl)

theorem lkFkAdX64_cm17 :
    compileModuleGenDirectAux lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext17 [] 0
      [lkFkAdX64Mat.fn.f17] [lkFkAdX64_h17] =
    .ok (lkFkAdX64_c17, [(lkFkAdX64Mat.fn.f17.name, lkFkAdX64_b17)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext17 [] 0
    lkFkAdX64Mat.fn.f17 lkFkAdX64Mat.flat.f17 rfl
    lkFkAdX64_h17 lkFkAdX64_c17 lkFkAdX64_b17 (by t_kernel_rfl)

theorem lkFkAdX64_cm25 :
    compileModuleGenDirectAux lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext25 [] 0
      [lkFkAdX64Mat.fn.f25] [lkFkAdX64_h25] =
    .ok (lkFkAdX64_c25, [(lkFkAdX64Mat.fn.f25.name, lkFkAdX64_b25)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext25 [] 0
    lkFkAdX64Mat.fn.f25 lkFkAdX64Mat.flat.f25 rfl
    lkFkAdX64_h25 lkFkAdX64_c25 lkFkAdX64_b25 (by t_kernel_rfl)

theorem lkFkAdX64_cm33 :
    compileModuleGenDirectAux lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext33 [] 0
      [lkFkAdX64Mat.fn.f33] [lkFkAdX64_h33] =
    .ok (lkFkAdX64_c33, [(lkFkAdX64Mat.fn.f33.name, lkFkAdX64_b33)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext33 [] 0
    lkFkAdX64Mat.fn.f33 lkFkAdX64Mat.flat.f33 rfl
    lkFkAdX64_h33 lkFkAdX64_c33 lkFkAdX64_b33 (by t_kernel_rfl)

theorem lkFkAdX64_cm41 :
    compileModuleGenDirectAux lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext41 [] 0
      [lkFkAdX64Mat.fn.f41] [lkFkAdX64_h41] =
    .ok (lkFkAdX64_c41, [(lkFkAdX64Mat.fn.f41.name, lkFkAdX64_b41)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext41 [] 0
    lkFkAdX64Mat.fn.f41 lkFkAdX64Mat.flat.f41 rfl
    lkFkAdX64_h41 lkFkAdX64_c41 lkFkAdX64_b41 (by t_kernel_rfl)

theorem lkFkAdX64_cm49 :
    compileModuleGenDirectAux lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext49 [] 0
      [lkFkAdX64Mat.fn.f49] [lkFkAdX64_h49] =
    .ok (lkFkAdX64_c49, [(lkFkAdX64Mat.fn.f49.name, lkFkAdX64_b49)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext49 [] 0
    lkFkAdX64Mat.fn.f49 lkFkAdX64Mat.flat.f49 rfl
    lkFkAdX64_h49 lkFkAdX64_c49 lkFkAdX64_b49 (by t_kernel_rfl)

theorem lkFkAdX64_cm57 :
    compileModuleGenDirectAux lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext57 [] 0
      [lkFkAdX64Mat.fn.f57] [lkFkAdX64_h57] =
    .ok (lkFkAdX64_c57, [(lkFkAdX64Mat.fn.f57.name, lkFkAdX64_b57)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext57 [] 0
    lkFkAdX64Mat.fn.f57 lkFkAdX64Mat.flat.f57 rfl
    lkFkAdX64_h57 lkFkAdX64_c57 lkFkAdX64_b57 (by t_kernel_rfl)

theorem lkFkAdX64_cm65 :
    compileModuleGenDirectAux lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext65 [] 0
      [lkFkAdX64Mat.fn.f65] [lkFkAdX64_h65] =
    .ok (lkFkAdX64_c65, [(lkFkAdX64Mat.fn.f65.name, lkFkAdX64_b65)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext65 [] 0
    lkFkAdX64Mat.fn.f65 lkFkAdX64Mat.flat.f65 rfl
    lkFkAdX64_h65 lkFkAdX64_c65 lkFkAdX64_b65 (by t_kernel_rfl)

theorem lkFkAdX64_cm73 :
    compileModuleGenDirectAux lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext73 [] 0
      [lkFkAdX64Mat.fn.f73] [lkFkAdX64_h73] =
    .ok (lkFkAdX64_c73, [(lkFkAdX64Mat.fn.f73.name, lkFkAdX64_b73)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext73 [] 0
    lkFkAdX64Mat.fn.f73 lkFkAdX64Mat.flat.f73 rfl
    lkFkAdX64_h73 lkFkAdX64_c73 lkFkAdX64_b73 (by t_kernel_rfl)

theorem lkFkAdX64_cm89 :
    compileModuleGenDirectAux lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext89 [] 0
      [lkFkAdX64Mat.fn.f89] [lkFkAdX64_h89] =
    .ok (lkFkAdX64_c89, [(lkFkAdX64Mat.fn.f89.name, lkFkAdX64_b89)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext89 [] 0
    lkFkAdX64Mat.fn.f89 lkFkAdX64Mat.flat.f89 rfl
    lkFkAdX64_h89 lkFkAdX64_c89 lkFkAdX64_b89 (by t_kernel_rfl)

theorem lkFkAdX64_cm97 :
    compileModuleGenDirectAux lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext97 [] 0
      [lkFkAdX64Mat.fn.f97] [lkFkAdX64_h97] =
    .ok (lkFkAdX64_c97, [(lkFkAdX64Mat.fn.f97.name, lkFkAdX64_b97)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext97 [] 0
    lkFkAdX64Mat.fn.f97 lkFkAdX64Mat.flat.f97 rfl
    lkFkAdX64_h97 lkFkAdX64_c97 lkFkAdX64_b97 (by t_kernel_rfl)

theorem lkFkAdX64_cm105 :
    compileModuleGenDirectAux lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext105 [] 0
      [lkFkAdX64Mat.fn.f105] [lkFkAdX64_h105] =
    .ok (lkFkAdX64_c105, [(lkFkAdX64Mat.fn.f105.name, lkFkAdX64_b105)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext105 [] 0
    lkFkAdX64Mat.fn.f105 lkFkAdX64Mat.flat.f105 rfl
    lkFkAdX64_h105 lkFkAdX64_c105 lkFkAdX64_b105 (by t_kernel_rfl)

theorem lkFkAdX64_cm113 :
    compileModuleGenDirectAux lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext113 [] 0
      [lkFkAdX64Mat.fn.f113] [lkFkAdX64_h113] =
    .ok (lkFkAdX64_c113, [(lkFkAdX64Mat.fn.f113.name, lkFkAdX64_b113)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext113 [] 0
    lkFkAdX64Mat.fn.f113 lkFkAdX64Mat.flat.f113 rfl
    lkFkAdX64_h113 lkFkAdX64_c113 lkFkAdX64_b113 (by t_kernel_rfl)

theorem lkFkAdX64_cm121 :
    compileModuleGenDirectAux lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext121 [] 0
      [lkFkAdX64Mat.fn.f121] [lkFkAdX64_h121] =
    .ok (lkFkAdX64_c121, [(lkFkAdX64Mat.fn.f121.name, lkFkAdX64_b121)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext121 [] 0
    lkFkAdX64Mat.fn.f121 lkFkAdX64Mat.flat.f121 rfl
    lkFkAdX64_h121 lkFkAdX64_c121 lkFkAdX64_b121 (by t_kernel_rfl)

theorem lkFkAdX64_cm129 :
    compileModuleGenDirectAux lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext129 [] 0
      [lkFkAdX64Mat.fn.f129] [lkFkAdX64_h129] =
    .ok (lkFkAdX64_c129, [(lkFkAdX64Mat.fn.f129.name, lkFkAdX64_b129)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext129 [] 0
    lkFkAdX64Mat.fn.f129 lkFkAdX64Mat.flat.f129 rfl
    lkFkAdX64_h129 lkFkAdX64_c129 lkFkAdX64_b129 (by t_kernel_rfl)

theorem lkFkAdX64_cm137 :
    compileModuleGenDirectAux lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext137 [] 0
      [lkFkAdX64Mat.fn.f137] [lkFkAdX64_h137] =
    .ok (lkFkAdX64_c137, [(lkFkAdX64Mat.fn.f137.name, lkFkAdX64_b137)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext137 [] 0
    lkFkAdX64Mat.fn.f137 lkFkAdX64Mat.flat.f137 rfl
    lkFkAdX64_h137 lkFkAdX64_c137 lkFkAdX64_b137 (by t_kernel_rfl)

theorem lkFkAdX64_cm145 :
    compileModuleGenDirectAux lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext145 [] 0
      [lkFkAdX64Mat.fn.f145] [lkFkAdX64_h145] =
    .ok (lkFkAdX64_c145, [(lkFkAdX64Mat.fn.f145.name, lkFkAdX64_b145)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext145 [] 0
    lkFkAdX64Mat.fn.f145 lkFkAdX64Mat.flat.f145 rfl
    lkFkAdX64_h145 lkFkAdX64_c145 lkFkAdX64_b145 (by t_kernel_rfl)

end LeanQbeTest.T.Lk3cFullKernelX64AdS1
