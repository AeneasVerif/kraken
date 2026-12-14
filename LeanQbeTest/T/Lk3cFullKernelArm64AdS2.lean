/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbeTest.T.Lk3cFullKernelArm64AdPlan
import LeanQbe.T.Examples.LeanKernel.FullKernelElf

/-! Arm64 `Ad` kernel-check shard `2/10` (`18` fns). -/

set_option autoImplicit false

public section

namespace LeanQbeTest.T.Lk3cFullKernelArm64AdS2

open LeanQbe.T LeanQbe.T.Arm64 LeanQbe.T.Examples.LeanKernel.FullKernelElf
open LeanQbeTest.T.Lk3cFullKernelArm64AdPlan

theorem lkFkAdArm64_cm2 :
    compileModuleGenDirectAux lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext2 [] 0
      [lkFkAdArm64Mat.fn.f2] [lkFkAdArm64_h2] =
    .ok (lkFkAdArm64_c2, [(lkFkAdArm64Mat.fn.f2.name, lkFkAdArm64_b2)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext2 [] 0
    lkFkAdArm64Mat.fn.f2 lkFkAdArm64Mat.flat.f2 rfl
    lkFkAdArm64_h2 lkFkAdArm64_c2 lkFkAdArm64_b2 (by t_kernel_rfl)

theorem lkFkAdArm64_cm10 :
    compileModuleGenDirectAux lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext10 [] 0
      [lkFkAdArm64Mat.fn.f10] [lkFkAdArm64_h10] =
    .ok (lkFkAdArm64_c10, [(lkFkAdArm64Mat.fn.f10.name, lkFkAdArm64_b10)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext10 [] 0
    lkFkAdArm64Mat.fn.f10 lkFkAdArm64Mat.flat.f10 rfl
    lkFkAdArm64_h10 lkFkAdArm64_c10 lkFkAdArm64_b10 (by t_kernel_rfl)

theorem lkFkAdArm64_cm18 :
    compileModuleGenDirectAux lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext18 [] 0
      [lkFkAdArm64Mat.fn.f18] [lkFkAdArm64_h18] =
    .ok (lkFkAdArm64_c18, [(lkFkAdArm64Mat.fn.f18.name, lkFkAdArm64_b18)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext18 [] 0
    lkFkAdArm64Mat.fn.f18 lkFkAdArm64Mat.flat.f18 rfl
    lkFkAdArm64_h18 lkFkAdArm64_c18 lkFkAdArm64_b18 (by t_kernel_rfl)

theorem lkFkAdArm64_cm26 :
    compileModuleGenDirectAux lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext26 [] 0
      [lkFkAdArm64Mat.fn.f26] [lkFkAdArm64_h26] =
    .ok (lkFkAdArm64_c26, [(lkFkAdArm64Mat.fn.f26.name, lkFkAdArm64_b26)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext26 [] 0
    lkFkAdArm64Mat.fn.f26 lkFkAdArm64Mat.flat.f26 rfl
    lkFkAdArm64_h26 lkFkAdArm64_c26 lkFkAdArm64_b26 (by t_kernel_rfl)

theorem lkFkAdArm64_cm34 :
    compileModuleGenDirectAux lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext34 [] 0
      [lkFkAdArm64Mat.fn.f34] [lkFkAdArm64_h34] =
    .ok (lkFkAdArm64_c34, [(lkFkAdArm64Mat.fn.f34.name, lkFkAdArm64_b34)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext34 [] 0
    lkFkAdArm64Mat.fn.f34 lkFkAdArm64Mat.flat.f34 rfl
    lkFkAdArm64_h34 lkFkAdArm64_c34 lkFkAdArm64_b34 (by t_kernel_rfl)

theorem lkFkAdArm64_cm42 :
    compileModuleGenDirectAux lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext42 [] 0
      [lkFkAdArm64Mat.fn.f42] [lkFkAdArm64_h42] =
    .ok (lkFkAdArm64_c42, [(lkFkAdArm64Mat.fn.f42.name, lkFkAdArm64_b42)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext42 [] 0
    lkFkAdArm64Mat.fn.f42 lkFkAdArm64Mat.flat.f42 rfl
    lkFkAdArm64_h42 lkFkAdArm64_c42 lkFkAdArm64_b42 (by t_kernel_rfl)

theorem lkFkAdArm64_cm50 :
    compileModuleGenDirectAux lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext50 [] 0
      [lkFkAdArm64Mat.fn.f50] [lkFkAdArm64_h50] =
    .ok (lkFkAdArm64_c50, [(lkFkAdArm64Mat.fn.f50.name, lkFkAdArm64_b50)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext50 [] 0
    lkFkAdArm64Mat.fn.f50 lkFkAdArm64Mat.flat.f50 rfl
    lkFkAdArm64_h50 lkFkAdArm64_c50 lkFkAdArm64_b50 (by t_kernel_rfl)

theorem lkFkAdArm64_cm58 :
    compileModuleGenDirectAux lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext58 [] 0
      [lkFkAdArm64Mat.fn.f58] [lkFkAdArm64_h58] =
    .ok (lkFkAdArm64_c58, [(lkFkAdArm64Mat.fn.f58.name, lkFkAdArm64_b58)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext58 [] 0
    lkFkAdArm64Mat.fn.f58 lkFkAdArm64Mat.flat.f58 rfl
    lkFkAdArm64_h58 lkFkAdArm64_c58 lkFkAdArm64_b58 (by t_kernel_rfl)

theorem lkFkAdArm64_cm66 :
    compileModuleGenDirectAux lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext66 [] 0
      [lkFkAdArm64Mat.fn.f66] [lkFkAdArm64_h66] =
    .ok (lkFkAdArm64_c66, [(lkFkAdArm64Mat.fn.f66.name, lkFkAdArm64_b66)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext66 [] 0
    lkFkAdArm64Mat.fn.f66 lkFkAdArm64Mat.flat.f66 rfl
    lkFkAdArm64_h66 lkFkAdArm64_c66 lkFkAdArm64_b66 (by t_kernel_rfl)

theorem lkFkAdArm64_cm74 :
    compileModuleGenDirectAux lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext74 [] 0
      [lkFkAdArm64Mat.fn.f74] [lkFkAdArm64_h74] =
    .ok (lkFkAdArm64_c74, [(lkFkAdArm64Mat.fn.f74.name, lkFkAdArm64_b74)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext74 [] 0
    lkFkAdArm64Mat.fn.f74 lkFkAdArm64Mat.flat.f74 rfl
    lkFkAdArm64_h74 lkFkAdArm64_c74 lkFkAdArm64_b74 (by t_kernel_rfl)

theorem lkFkAdArm64_cm90 :
    compileModuleGenDirectAux lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext90 [] 0
      [lkFkAdArm64Mat.fn.f90] [lkFkAdArm64_h90] =
    .ok (lkFkAdArm64_c90, [(lkFkAdArm64Mat.fn.f90.name, lkFkAdArm64_b90)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext90 [] 0
    lkFkAdArm64Mat.fn.f90 lkFkAdArm64Mat.flat.f90 rfl
    lkFkAdArm64_h90 lkFkAdArm64_c90 lkFkAdArm64_b90 (by t_kernel_rfl)

theorem lkFkAdArm64_cm98 :
    compileModuleGenDirectAux lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext98 [] 0
      [lkFkAdArm64Mat.fn.f98] [lkFkAdArm64_h98] =
    .ok (lkFkAdArm64_c98, [(lkFkAdArm64Mat.fn.f98.name, lkFkAdArm64_b98)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext98 [] 0
    lkFkAdArm64Mat.fn.f98 lkFkAdArm64Mat.flat.f98 rfl
    lkFkAdArm64_h98 lkFkAdArm64_c98 lkFkAdArm64_b98 (by t_kernel_rfl)

theorem lkFkAdArm64_cm106 :
    compileModuleGenDirectAux lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext106 [] 0
      [lkFkAdArm64Mat.fn.f106] [lkFkAdArm64_h106] =
    .ok (lkFkAdArm64_c106, [(lkFkAdArm64Mat.fn.f106.name, lkFkAdArm64_b106)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext106 [] 0
    lkFkAdArm64Mat.fn.f106 lkFkAdArm64Mat.flat.f106 rfl
    lkFkAdArm64_h106 lkFkAdArm64_c106 lkFkAdArm64_b106 (by t_kernel_rfl)

theorem lkFkAdArm64_cm114 :
    compileModuleGenDirectAux lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext114 [] 0
      [lkFkAdArm64Mat.fn.f114] [lkFkAdArm64_h114] =
    .ok (lkFkAdArm64_c114, [(lkFkAdArm64Mat.fn.f114.name, lkFkAdArm64_b114)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext114 [] 0
    lkFkAdArm64Mat.fn.f114 lkFkAdArm64Mat.flat.f114 rfl
    lkFkAdArm64_h114 lkFkAdArm64_c114 lkFkAdArm64_b114 (by t_kernel_rfl)

theorem lkFkAdArm64_cm122 :
    compileModuleGenDirectAux lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext122 [] 0
      [lkFkAdArm64Mat.fn.f122] [lkFkAdArm64_h122] =
    .ok (lkFkAdArm64_c122, [(lkFkAdArm64Mat.fn.f122.name, lkFkAdArm64_b122)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext122 [] 0
    lkFkAdArm64Mat.fn.f122 lkFkAdArm64Mat.flat.f122 rfl
    lkFkAdArm64_h122 lkFkAdArm64_c122 lkFkAdArm64_b122 (by t_kernel_rfl)

theorem lkFkAdArm64_cm130 :
    compileModuleGenDirectAux lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext130 [] 0
      [lkFkAdArm64Mat.fn.f130] [lkFkAdArm64_h130] =
    .ok (lkFkAdArm64_c130, [(lkFkAdArm64Mat.fn.f130.name, lkFkAdArm64_b130)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext130 [] 0
    lkFkAdArm64Mat.fn.f130 lkFkAdArm64Mat.flat.f130 rfl
    lkFkAdArm64_h130 lkFkAdArm64_c130 lkFkAdArm64_b130 (by t_kernel_rfl)

theorem lkFkAdArm64_cm138 :
    compileModuleGenDirectAux lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext138 [] 0
      [lkFkAdArm64Mat.fn.f138] [lkFkAdArm64_h138] =
    .ok (lkFkAdArm64_c138, [(lkFkAdArm64Mat.fn.f138.name, lkFkAdArm64_b138)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext138 [] 0
    lkFkAdArm64Mat.fn.f138 lkFkAdArm64Mat.flat.f138 rfl
    lkFkAdArm64_h138 lkFkAdArm64_c138 lkFkAdArm64_b138 (by t_kernel_rfl)

theorem lkFkAdArm64_cm146 :
    compileModuleGenDirectAux lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext146 [] 0
      [lkFkAdArm64Mat.fn.f146] [lkFkAdArm64_h146] =
    .ok (lkFkAdArm64_c146, [(lkFkAdArm64Mat.fn.f146.name, lkFkAdArm64_b146)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext146 [] 0
    lkFkAdArm64Mat.fn.f146 lkFkAdArm64Mat.flat.f146 rfl
    lkFkAdArm64_h146 lkFkAdArm64_c146 lkFkAdArm64_b146 (by t_kernel_rfl)

end LeanQbeTest.T.Lk3cFullKernelArm64AdS2
