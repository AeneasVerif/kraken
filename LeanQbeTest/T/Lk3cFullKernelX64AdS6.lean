/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbeTest.T.Lk3cFullKernelX64AdPlan
import LeanQbe.T.Examples.LeanKernel.FullKernelElf

/-! X64 `Ad` kernel-check shard `6/10` (`18` fns). -/

set_option autoImplicit false

public section

namespace LeanQbeTest.T.Lk3cFullKernelX64AdS6

open LeanQbe.T LeanQbe.T.Amd64 LeanQbe.T.Examples.LeanKernel.FullKernelElf
open LeanQbeTest.T.Lk3cFullKernelX64AdPlan

theorem lkFkAdX64_cm6 :
    compileModuleGenDirectAux lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext6 [] 0
      [lkFkAdX64Mat.fn.f6] [lkFkAdX64_h6] =
    .ok (lkFkAdX64_c6, [(lkFkAdX64Mat.fn.f6.name, lkFkAdX64_b6)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext6 [] 0
    lkFkAdX64Mat.fn.f6 lkFkAdX64Mat.flat.f6 rfl
    lkFkAdX64_h6 lkFkAdX64_c6 lkFkAdX64_b6 (by t_kernel_rfl)

theorem lkFkAdX64_cm14 :
    compileModuleGenDirectAux lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext14 [] 0
      [lkFkAdX64Mat.fn.f14] [lkFkAdX64_h14] =
    .ok (lkFkAdX64_c14, [(lkFkAdX64Mat.fn.f14.name, lkFkAdX64_b14)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext14 [] 0
    lkFkAdX64Mat.fn.f14 lkFkAdX64Mat.flat.f14 rfl
    lkFkAdX64_h14 lkFkAdX64_c14 lkFkAdX64_b14 (by t_kernel_rfl)

theorem lkFkAdX64_cm22 :
    compileModuleGenDirectAux lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext22 [] 0
      [lkFkAdX64Mat.fn.f22] [lkFkAdX64_h22] =
    .ok (lkFkAdX64_c22, [(lkFkAdX64Mat.fn.f22.name, lkFkAdX64_b22)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext22 [] 0
    lkFkAdX64Mat.fn.f22 lkFkAdX64Mat.flat.f22 rfl
    lkFkAdX64_h22 lkFkAdX64_c22 lkFkAdX64_b22 (by t_kernel_rfl)

theorem lkFkAdX64_cm30 :
    compileModuleGenDirectAux lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext30 [] 0
      [lkFkAdX64Mat.fn.f30] [lkFkAdX64_h30] =
    .ok (lkFkAdX64_c30, [(lkFkAdX64Mat.fn.f30.name, lkFkAdX64_b30)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext30 [] 0
    lkFkAdX64Mat.fn.f30 lkFkAdX64Mat.flat.f30 rfl
    lkFkAdX64_h30 lkFkAdX64_c30 lkFkAdX64_b30 (by t_kernel_rfl)

theorem lkFkAdX64_cm38 :
    compileModuleGenDirectAux lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext38 [] 0
      [lkFkAdX64Mat.fn.f38] [lkFkAdX64_h38] =
    .ok (lkFkAdX64_c38, [(lkFkAdX64Mat.fn.f38.name, lkFkAdX64_b38)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext38 [] 0
    lkFkAdX64Mat.fn.f38 lkFkAdX64Mat.flat.f38 rfl
    lkFkAdX64_h38 lkFkAdX64_c38 lkFkAdX64_b38 (by t_kernel_rfl)

theorem lkFkAdX64_cm46 :
    compileModuleGenDirectAux lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext46 [] 0
      [lkFkAdX64Mat.fn.f46] [lkFkAdX64_h46] =
    .ok (lkFkAdX64_c46, [(lkFkAdX64Mat.fn.f46.name, lkFkAdX64_b46)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext46 [] 0
    lkFkAdX64Mat.fn.f46 lkFkAdX64Mat.flat.f46 rfl
    lkFkAdX64_h46 lkFkAdX64_c46 lkFkAdX64_b46 (by t_kernel_rfl)

theorem lkFkAdX64_cm54 :
    compileModuleGenDirectAux lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext54 [] 0
      [lkFkAdX64Mat.fn.f54] [lkFkAdX64_h54] =
    .ok (lkFkAdX64_c54, [(lkFkAdX64Mat.fn.f54.name, lkFkAdX64_b54)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext54 [] 0
    lkFkAdX64Mat.fn.f54 lkFkAdX64Mat.flat.f54 rfl
    lkFkAdX64_h54 lkFkAdX64_c54 lkFkAdX64_b54 (by t_kernel_rfl)

theorem lkFkAdX64_cm62 :
    compileModuleGenDirectAux lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext62 [] 0
      [lkFkAdX64Mat.fn.f62] [lkFkAdX64_h62] =
    .ok (lkFkAdX64_c62, [(lkFkAdX64Mat.fn.f62.name, lkFkAdX64_b62)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext62 [] 0
    lkFkAdX64Mat.fn.f62 lkFkAdX64Mat.flat.f62 rfl
    lkFkAdX64_h62 lkFkAdX64_c62 lkFkAdX64_b62 (by t_kernel_rfl)

theorem lkFkAdX64_cm70 :
    compileModuleGenDirectAux lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext70 [] 0
      [lkFkAdX64Mat.fn.f70] [lkFkAdX64_h70] =
    .ok (lkFkAdX64_c70, [(lkFkAdX64Mat.fn.f70.name, lkFkAdX64_b70)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext70 [] 0
    lkFkAdX64Mat.fn.f70 lkFkAdX64Mat.flat.f70 rfl
    lkFkAdX64_h70 lkFkAdX64_c70 lkFkAdX64_b70 (by t_kernel_rfl)

theorem lkFkAdX64_cm78 :
    compileModuleGenDirectAux lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext78 [] 0
      [lkFkAdX64Mat.fn.f78] [lkFkAdX64_h78] =
    .ok (lkFkAdX64_c78, [(lkFkAdX64Mat.fn.f78.name, lkFkAdX64_b78)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext78 [] 0
    lkFkAdX64Mat.fn.f78 lkFkAdX64Mat.flat.f78 rfl
    lkFkAdX64_h78 lkFkAdX64_c78 lkFkAdX64_b78 (by t_kernel_rfl)

theorem lkFkAdX64_cm86 :
    compileModuleGenDirectAux lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext86 [] 0
      [lkFkAdX64Mat.fn.f86] [lkFkAdX64_h86] =
    .ok (lkFkAdX64_c86, [(lkFkAdX64Mat.fn.f86.name, lkFkAdX64_b86)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext86 [] 0
    lkFkAdX64Mat.fn.f86 lkFkAdX64Mat.flat.f86 rfl
    lkFkAdX64_h86 lkFkAdX64_c86 lkFkAdX64_b86 (by t_kernel_rfl)

theorem lkFkAdX64_cm94 :
    compileModuleGenDirectAux lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext94 [] 0
      [lkFkAdX64Mat.fn.f94] [lkFkAdX64_h94] =
    .ok (lkFkAdX64_c94, [(lkFkAdX64Mat.fn.f94.name, lkFkAdX64_b94)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext94 [] 0
    lkFkAdX64Mat.fn.f94 lkFkAdX64Mat.flat.f94 rfl
    lkFkAdX64_h94 lkFkAdX64_c94 lkFkAdX64_b94 (by t_kernel_rfl)

theorem lkFkAdX64_cm102 :
    compileModuleGenDirectAux lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext102 [] 0
      [lkFkAdX64Mat.fn.f102] [lkFkAdX64_h102] =
    .ok (lkFkAdX64_c102, [(lkFkAdX64Mat.fn.f102.name, lkFkAdX64_b102)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext102 [] 0
    lkFkAdX64Mat.fn.f102 lkFkAdX64Mat.flat.f102 rfl
    lkFkAdX64_h102 lkFkAdX64_c102 lkFkAdX64_b102 (by t_kernel_rfl)

theorem lkFkAdX64_cm110 :
    compileModuleGenDirectAux lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext110 [] 0
      [lkFkAdX64Mat.fn.f110] [lkFkAdX64_h110] =
    .ok (lkFkAdX64_c110, [(lkFkAdX64Mat.fn.f110.name, lkFkAdX64_b110)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext110 [] 0
    lkFkAdX64Mat.fn.f110 lkFkAdX64Mat.flat.f110 rfl
    lkFkAdX64_h110 lkFkAdX64_c110 lkFkAdX64_b110 (by t_kernel_rfl)

theorem lkFkAdX64_cm118 :
    compileModuleGenDirectAux lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext118 [] 0
      [lkFkAdX64Mat.fn.f118] [lkFkAdX64_h118] =
    .ok (lkFkAdX64_c118, [(lkFkAdX64Mat.fn.f118.name, lkFkAdX64_b118)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext118 [] 0
    lkFkAdX64Mat.fn.f118 lkFkAdX64Mat.flat.f118 rfl
    lkFkAdX64_h118 lkFkAdX64_c118 lkFkAdX64_b118 (by t_kernel_rfl)

theorem lkFkAdX64_cm126 :
    compileModuleGenDirectAux lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext126 [] 0
      [lkFkAdX64Mat.fn.f126] [lkFkAdX64_h126] =
    .ok (lkFkAdX64_c126, [(lkFkAdX64Mat.fn.f126.name, lkFkAdX64_b126)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext126 [] 0
    lkFkAdX64Mat.fn.f126 lkFkAdX64Mat.flat.f126 rfl
    lkFkAdX64_h126 lkFkAdX64_c126 lkFkAdX64_b126 (by t_kernel_rfl)

theorem lkFkAdX64_cm134 :
    compileModuleGenDirectAux lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext134 [] 0
      [lkFkAdX64Mat.fn.f134] [lkFkAdX64_h134] =
    .ok (lkFkAdX64_c134, [(lkFkAdX64Mat.fn.f134.name, lkFkAdX64_b134)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext134 [] 0
    lkFkAdX64Mat.fn.f134 lkFkAdX64Mat.flat.f134 rfl
    lkFkAdX64_h134 lkFkAdX64_c134 lkFkAdX64_b134 (by t_kernel_rfl)

theorem lkFkAdX64_cm142 :
    compileModuleGenDirectAux lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext142 [] 0
      [lkFkAdX64Mat.fn.f142] [lkFkAdX64_h142] =
    .ok (lkFkAdX64_c142, [(lkFkAdX64Mat.fn.f142.name, lkFkAdX64_b142)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext142 [] 0
    lkFkAdX64Mat.fn.f142 lkFkAdX64Mat.flat.f142 rfl
    lkFkAdX64_h142 lkFkAdX64_c142 lkFkAdX64_b142 (by t_kernel_rfl)

end LeanQbeTest.T.Lk3cFullKernelX64AdS6
