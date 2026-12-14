/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbeTest.T.Lk3cFullKernelArm64AdPlan
import LeanQbe.T.Examples.LeanKernel.FullKernelElf

/-! Arm64 `Ad` kernel-check shard `6/10` (`18` fns). -/

set_option autoImplicit false

public section

namespace LeanQbeTest.T.Lk3cFullKernelArm64AdS6

open LeanQbe.T LeanQbe.T.Arm64 LeanQbe.T.Examples.LeanKernel.FullKernelElf
open LeanQbeTest.T.Lk3cFullKernelArm64AdPlan

theorem lkFkAdArm64_cm6 :
    compileModuleGenDirectAux lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext6 [] 0
      [lkFkAdArm64Mat.fn.f6] [lkFkAdArm64_h6] =
    .ok (lkFkAdArm64_c6, [(lkFkAdArm64Mat.fn.f6.name, lkFkAdArm64_b6)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext6 [] 0
    lkFkAdArm64Mat.fn.f6 lkFkAdArm64Mat.flat.f6 rfl
    lkFkAdArm64_h6 lkFkAdArm64_c6 lkFkAdArm64_b6 (by t_kernel_rfl)

theorem lkFkAdArm64_cm14 :
    compileModuleGenDirectAux lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext14 [] 0
      [lkFkAdArm64Mat.fn.f14] [lkFkAdArm64_h14] =
    .ok (lkFkAdArm64_c14, [(lkFkAdArm64Mat.fn.f14.name, lkFkAdArm64_b14)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext14 [] 0
    lkFkAdArm64Mat.fn.f14 lkFkAdArm64Mat.flat.f14 rfl
    lkFkAdArm64_h14 lkFkAdArm64_c14 lkFkAdArm64_b14 (by t_kernel_rfl)

theorem lkFkAdArm64_cm22 :
    compileModuleGenDirectAux lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext22 [] 0
      [lkFkAdArm64Mat.fn.f22] [lkFkAdArm64_h22] =
    .ok (lkFkAdArm64_c22, [(lkFkAdArm64Mat.fn.f22.name, lkFkAdArm64_b22)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext22 [] 0
    lkFkAdArm64Mat.fn.f22 lkFkAdArm64Mat.flat.f22 rfl
    lkFkAdArm64_h22 lkFkAdArm64_c22 lkFkAdArm64_b22 (by t_kernel_rfl)

theorem lkFkAdArm64_cm30 :
    compileModuleGenDirectAux lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext30 [] 0
      [lkFkAdArm64Mat.fn.f30] [lkFkAdArm64_h30] =
    .ok (lkFkAdArm64_c30, [(lkFkAdArm64Mat.fn.f30.name, lkFkAdArm64_b30)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext30 [] 0
    lkFkAdArm64Mat.fn.f30 lkFkAdArm64Mat.flat.f30 rfl
    lkFkAdArm64_h30 lkFkAdArm64_c30 lkFkAdArm64_b30 (by t_kernel_rfl)

theorem lkFkAdArm64_cm38 :
    compileModuleGenDirectAux lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext38 [] 0
      [lkFkAdArm64Mat.fn.f38] [lkFkAdArm64_h38] =
    .ok (lkFkAdArm64_c38, [(lkFkAdArm64Mat.fn.f38.name, lkFkAdArm64_b38)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext38 [] 0
    lkFkAdArm64Mat.fn.f38 lkFkAdArm64Mat.flat.f38 rfl
    lkFkAdArm64_h38 lkFkAdArm64_c38 lkFkAdArm64_b38 (by t_kernel_rfl)

theorem lkFkAdArm64_cm46 :
    compileModuleGenDirectAux lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext46 [] 0
      [lkFkAdArm64Mat.fn.f46] [lkFkAdArm64_h46] =
    .ok (lkFkAdArm64_c46, [(lkFkAdArm64Mat.fn.f46.name, lkFkAdArm64_b46)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext46 [] 0
    lkFkAdArm64Mat.fn.f46 lkFkAdArm64Mat.flat.f46 rfl
    lkFkAdArm64_h46 lkFkAdArm64_c46 lkFkAdArm64_b46 (by t_kernel_rfl)

theorem lkFkAdArm64_cm54 :
    compileModuleGenDirectAux lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext54 [] 0
      [lkFkAdArm64Mat.fn.f54] [lkFkAdArm64_h54] =
    .ok (lkFkAdArm64_c54, [(lkFkAdArm64Mat.fn.f54.name, lkFkAdArm64_b54)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext54 [] 0
    lkFkAdArm64Mat.fn.f54 lkFkAdArm64Mat.flat.f54 rfl
    lkFkAdArm64_h54 lkFkAdArm64_c54 lkFkAdArm64_b54 (by t_kernel_rfl)

theorem lkFkAdArm64_cm62 :
    compileModuleGenDirectAux lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext62 [] 0
      [lkFkAdArm64Mat.fn.f62] [lkFkAdArm64_h62] =
    .ok (lkFkAdArm64_c62, [(lkFkAdArm64Mat.fn.f62.name, lkFkAdArm64_b62)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext62 [] 0
    lkFkAdArm64Mat.fn.f62 lkFkAdArm64Mat.flat.f62 rfl
    lkFkAdArm64_h62 lkFkAdArm64_c62 lkFkAdArm64_b62 (by t_kernel_rfl)

theorem lkFkAdArm64_cm70 :
    compileModuleGenDirectAux lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext70 [] 0
      [lkFkAdArm64Mat.fn.f70] [lkFkAdArm64_h70] =
    .ok (lkFkAdArm64_c70, [(lkFkAdArm64Mat.fn.f70.name, lkFkAdArm64_b70)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext70 [] 0
    lkFkAdArm64Mat.fn.f70 lkFkAdArm64Mat.flat.f70 rfl
    lkFkAdArm64_h70 lkFkAdArm64_c70 lkFkAdArm64_b70 (by t_kernel_rfl)

theorem lkFkAdArm64_cm78 :
    compileModuleGenDirectAux lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext78 [] 0
      [lkFkAdArm64Mat.fn.f78] [lkFkAdArm64_h78] =
    .ok (lkFkAdArm64_c78, [(lkFkAdArm64Mat.fn.f78.name, lkFkAdArm64_b78)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext78 [] 0
    lkFkAdArm64Mat.fn.f78 lkFkAdArm64Mat.flat.f78 rfl
    lkFkAdArm64_h78 lkFkAdArm64_c78 lkFkAdArm64_b78 (by t_kernel_rfl)

theorem lkFkAdArm64_cm86 :
    compileModuleGenDirectAux lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext86 [] 0
      [lkFkAdArm64Mat.fn.f86] [lkFkAdArm64_h86] =
    .ok (lkFkAdArm64_c86, [(lkFkAdArm64Mat.fn.f86.name, lkFkAdArm64_b86)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext86 [] 0
    lkFkAdArm64Mat.fn.f86 lkFkAdArm64Mat.flat.f86 rfl
    lkFkAdArm64_h86 lkFkAdArm64_c86 lkFkAdArm64_b86 (by t_kernel_rfl)

theorem lkFkAdArm64_cm94 :
    compileModuleGenDirectAux lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext94 [] 0
      [lkFkAdArm64Mat.fn.f94] [lkFkAdArm64_h94] =
    .ok (lkFkAdArm64_c94, [(lkFkAdArm64Mat.fn.f94.name, lkFkAdArm64_b94)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext94 [] 0
    lkFkAdArm64Mat.fn.f94 lkFkAdArm64Mat.flat.f94 rfl
    lkFkAdArm64_h94 lkFkAdArm64_c94 lkFkAdArm64_b94 (by t_kernel_rfl)

theorem lkFkAdArm64_cm102 :
    compileModuleGenDirectAux lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext102 [] 0
      [lkFkAdArm64Mat.fn.f102] [lkFkAdArm64_h102] =
    .ok (lkFkAdArm64_c102, [(lkFkAdArm64Mat.fn.f102.name, lkFkAdArm64_b102)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext102 [] 0
    lkFkAdArm64Mat.fn.f102 lkFkAdArm64Mat.flat.f102 rfl
    lkFkAdArm64_h102 lkFkAdArm64_c102 lkFkAdArm64_b102 (by t_kernel_rfl)

theorem lkFkAdArm64_cm110 :
    compileModuleGenDirectAux lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext110 [] 0
      [lkFkAdArm64Mat.fn.f110] [lkFkAdArm64_h110] =
    .ok (lkFkAdArm64_c110, [(lkFkAdArm64Mat.fn.f110.name, lkFkAdArm64_b110)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext110 [] 0
    lkFkAdArm64Mat.fn.f110 lkFkAdArm64Mat.flat.f110 rfl
    lkFkAdArm64_h110 lkFkAdArm64_c110 lkFkAdArm64_b110 (by t_kernel_rfl)

theorem lkFkAdArm64_cm118 :
    compileModuleGenDirectAux lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext118 [] 0
      [lkFkAdArm64Mat.fn.f118] [lkFkAdArm64_h118] =
    .ok (lkFkAdArm64_c118, [(lkFkAdArm64Mat.fn.f118.name, lkFkAdArm64_b118)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext118 [] 0
    lkFkAdArm64Mat.fn.f118 lkFkAdArm64Mat.flat.f118 rfl
    lkFkAdArm64_h118 lkFkAdArm64_c118 lkFkAdArm64_b118 (by t_kernel_rfl)

theorem lkFkAdArm64_cm126 :
    compileModuleGenDirectAux lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext126 [] 0
      [lkFkAdArm64Mat.fn.f126] [lkFkAdArm64_h126] =
    .ok (lkFkAdArm64_c126, [(lkFkAdArm64Mat.fn.f126.name, lkFkAdArm64_b126)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext126 [] 0
    lkFkAdArm64Mat.fn.f126 lkFkAdArm64Mat.flat.f126 rfl
    lkFkAdArm64_h126 lkFkAdArm64_c126 lkFkAdArm64_b126 (by t_kernel_rfl)

theorem lkFkAdArm64_cm134 :
    compileModuleGenDirectAux lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext134 [] 0
      [lkFkAdArm64Mat.fn.f134] [lkFkAdArm64_h134] =
    .ok (lkFkAdArm64_c134, [(lkFkAdArm64Mat.fn.f134.name, lkFkAdArm64_b134)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext134 [] 0
    lkFkAdArm64Mat.fn.f134 lkFkAdArm64Mat.flat.f134 rfl
    lkFkAdArm64_h134 lkFkAdArm64_c134 lkFkAdArm64_b134 (by t_kernel_rfl)

theorem lkFkAdArm64_cm142 :
    compileModuleGenDirectAux lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext142 [] 0
      [lkFkAdArm64Mat.fn.f142] [lkFkAdArm64_h142] =
    .ok (lkFkAdArm64_c142, [(lkFkAdArm64Mat.fn.f142.name, lkFkAdArm64_b142)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext142 [] 0
    lkFkAdArm64Mat.fn.f142 lkFkAdArm64Mat.flat.f142 rfl
    lkFkAdArm64_h142 lkFkAdArm64_c142 lkFkAdArm64_b142 (by t_kernel_rfl)

end LeanQbeTest.T.Lk3cFullKernelArm64AdS6
