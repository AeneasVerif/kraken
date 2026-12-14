/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbeTest.T.Lk3cFullKernelX64AdPlan
import LeanQbe.T.Examples.LeanKernel.FullKernelElf

/-! X64 `Ad` kernel-check shard `2/10` (`18` fns). -/

set_option autoImplicit false

public section

namespace LeanQbeTest.T.Lk3cFullKernelX64AdS2

open LeanQbe.T LeanQbe.T.Amd64 LeanQbe.T.Examples.LeanKernel.FullKernelElf
open LeanQbeTest.T.Lk3cFullKernelX64AdPlan

theorem lkFkAdX64_cm2 :
    compileModuleGenDirectAux lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext2 [] 0
      [lkFkAdX64Mat.fn.f2] [lkFkAdX64_h2] =
    .ok (lkFkAdX64_c2, [(lkFkAdX64Mat.fn.f2.name, lkFkAdX64_b2)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext2 [] 0
    lkFkAdX64Mat.fn.f2 lkFkAdX64Mat.flat.f2 rfl
    lkFkAdX64_h2 lkFkAdX64_c2 lkFkAdX64_b2 (by t_kernel_rfl)

theorem lkFkAdX64_cm10 :
    compileModuleGenDirectAux lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext10 [] 0
      [lkFkAdX64Mat.fn.f10] [lkFkAdX64_h10] =
    .ok (lkFkAdX64_c10, [(lkFkAdX64Mat.fn.f10.name, lkFkAdX64_b10)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext10 [] 0
    lkFkAdX64Mat.fn.f10 lkFkAdX64Mat.flat.f10 rfl
    lkFkAdX64_h10 lkFkAdX64_c10 lkFkAdX64_b10 (by t_kernel_rfl)

theorem lkFkAdX64_cm18 :
    compileModuleGenDirectAux lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext18 [] 0
      [lkFkAdX64Mat.fn.f18] [lkFkAdX64_h18] =
    .ok (lkFkAdX64_c18, [(lkFkAdX64Mat.fn.f18.name, lkFkAdX64_b18)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext18 [] 0
    lkFkAdX64Mat.fn.f18 lkFkAdX64Mat.flat.f18 rfl
    lkFkAdX64_h18 lkFkAdX64_c18 lkFkAdX64_b18 (by t_kernel_rfl)

theorem lkFkAdX64_cm26 :
    compileModuleGenDirectAux lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext26 [] 0
      [lkFkAdX64Mat.fn.f26] [lkFkAdX64_h26] =
    .ok (lkFkAdX64_c26, [(lkFkAdX64Mat.fn.f26.name, lkFkAdX64_b26)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext26 [] 0
    lkFkAdX64Mat.fn.f26 lkFkAdX64Mat.flat.f26 rfl
    lkFkAdX64_h26 lkFkAdX64_c26 lkFkAdX64_b26 (by t_kernel_rfl)

theorem lkFkAdX64_cm34 :
    compileModuleGenDirectAux lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext34 [] 0
      [lkFkAdX64Mat.fn.f34] [lkFkAdX64_h34] =
    .ok (lkFkAdX64_c34, [(lkFkAdX64Mat.fn.f34.name, lkFkAdX64_b34)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext34 [] 0
    lkFkAdX64Mat.fn.f34 lkFkAdX64Mat.flat.f34 rfl
    lkFkAdX64_h34 lkFkAdX64_c34 lkFkAdX64_b34 (by t_kernel_rfl)

theorem lkFkAdX64_cm42 :
    compileModuleGenDirectAux lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext42 [] 0
      [lkFkAdX64Mat.fn.f42] [lkFkAdX64_h42] =
    .ok (lkFkAdX64_c42, [(lkFkAdX64Mat.fn.f42.name, lkFkAdX64_b42)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext42 [] 0
    lkFkAdX64Mat.fn.f42 lkFkAdX64Mat.flat.f42 rfl
    lkFkAdX64_h42 lkFkAdX64_c42 lkFkAdX64_b42 (by t_kernel_rfl)

theorem lkFkAdX64_cm50 :
    compileModuleGenDirectAux lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext50 [] 0
      [lkFkAdX64Mat.fn.f50] [lkFkAdX64_h50] =
    .ok (lkFkAdX64_c50, [(lkFkAdX64Mat.fn.f50.name, lkFkAdX64_b50)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext50 [] 0
    lkFkAdX64Mat.fn.f50 lkFkAdX64Mat.flat.f50 rfl
    lkFkAdX64_h50 lkFkAdX64_c50 lkFkAdX64_b50 (by t_kernel_rfl)

theorem lkFkAdX64_cm58 :
    compileModuleGenDirectAux lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext58 [] 0
      [lkFkAdX64Mat.fn.f58] [lkFkAdX64_h58] =
    .ok (lkFkAdX64_c58, [(lkFkAdX64Mat.fn.f58.name, lkFkAdX64_b58)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext58 [] 0
    lkFkAdX64Mat.fn.f58 lkFkAdX64Mat.flat.f58 rfl
    lkFkAdX64_h58 lkFkAdX64_c58 lkFkAdX64_b58 (by t_kernel_rfl)

theorem lkFkAdX64_cm66 :
    compileModuleGenDirectAux lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext66 [] 0
      [lkFkAdX64Mat.fn.f66] [lkFkAdX64_h66] =
    .ok (lkFkAdX64_c66, [(lkFkAdX64Mat.fn.f66.name, lkFkAdX64_b66)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext66 [] 0
    lkFkAdX64Mat.fn.f66 lkFkAdX64Mat.flat.f66 rfl
    lkFkAdX64_h66 lkFkAdX64_c66 lkFkAdX64_b66 (by t_kernel_rfl)

theorem lkFkAdX64_cm74 :
    compileModuleGenDirectAux lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext74 [] 0
      [lkFkAdX64Mat.fn.f74] [lkFkAdX64_h74] =
    .ok (lkFkAdX64_c74, [(lkFkAdX64Mat.fn.f74.name, lkFkAdX64_b74)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext74 [] 0
    lkFkAdX64Mat.fn.f74 lkFkAdX64Mat.flat.f74 rfl
    lkFkAdX64_h74 lkFkAdX64_c74 lkFkAdX64_b74 (by t_kernel_rfl)

theorem lkFkAdX64_cm90 :
    compileModuleGenDirectAux lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext90 [] 0
      [lkFkAdX64Mat.fn.f90] [lkFkAdX64_h90] =
    .ok (lkFkAdX64_c90, [(lkFkAdX64Mat.fn.f90.name, lkFkAdX64_b90)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext90 [] 0
    lkFkAdX64Mat.fn.f90 lkFkAdX64Mat.flat.f90 rfl
    lkFkAdX64_h90 lkFkAdX64_c90 lkFkAdX64_b90 (by t_kernel_rfl)

theorem lkFkAdX64_cm98 :
    compileModuleGenDirectAux lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext98 [] 0
      [lkFkAdX64Mat.fn.f98] [lkFkAdX64_h98] =
    .ok (lkFkAdX64_c98, [(lkFkAdX64Mat.fn.f98.name, lkFkAdX64_b98)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext98 [] 0
    lkFkAdX64Mat.fn.f98 lkFkAdX64Mat.flat.f98 rfl
    lkFkAdX64_h98 lkFkAdX64_c98 lkFkAdX64_b98 (by t_kernel_rfl)

theorem lkFkAdX64_cm106 :
    compileModuleGenDirectAux lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext106 [] 0
      [lkFkAdX64Mat.fn.f106] [lkFkAdX64_h106] =
    .ok (lkFkAdX64_c106, [(lkFkAdX64Mat.fn.f106.name, lkFkAdX64_b106)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext106 [] 0
    lkFkAdX64Mat.fn.f106 lkFkAdX64Mat.flat.f106 rfl
    lkFkAdX64_h106 lkFkAdX64_c106 lkFkAdX64_b106 (by t_kernel_rfl)

theorem lkFkAdX64_cm114 :
    compileModuleGenDirectAux lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext114 [] 0
      [lkFkAdX64Mat.fn.f114] [lkFkAdX64_h114] =
    .ok (lkFkAdX64_c114, [(lkFkAdX64Mat.fn.f114.name, lkFkAdX64_b114)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext114 [] 0
    lkFkAdX64Mat.fn.f114 lkFkAdX64Mat.flat.f114 rfl
    lkFkAdX64_h114 lkFkAdX64_c114 lkFkAdX64_b114 (by t_kernel_rfl)

theorem lkFkAdX64_cm122 :
    compileModuleGenDirectAux lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext122 [] 0
      [lkFkAdX64Mat.fn.f122] [lkFkAdX64_h122] =
    .ok (lkFkAdX64_c122, [(lkFkAdX64Mat.fn.f122.name, lkFkAdX64_b122)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext122 [] 0
    lkFkAdX64Mat.fn.f122 lkFkAdX64Mat.flat.f122 rfl
    lkFkAdX64_h122 lkFkAdX64_c122 lkFkAdX64_b122 (by t_kernel_rfl)

theorem lkFkAdX64_cm130 :
    compileModuleGenDirectAux lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext130 [] 0
      [lkFkAdX64Mat.fn.f130] [lkFkAdX64_h130] =
    .ok (lkFkAdX64_c130, [(lkFkAdX64Mat.fn.f130.name, lkFkAdX64_b130)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext130 [] 0
    lkFkAdX64Mat.fn.f130 lkFkAdX64Mat.flat.f130 rfl
    lkFkAdX64_h130 lkFkAdX64_c130 lkFkAdX64_b130 (by t_kernel_rfl)

theorem lkFkAdX64_cm138 :
    compileModuleGenDirectAux lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext138 [] 0
      [lkFkAdX64Mat.fn.f138] [lkFkAdX64_h138] =
    .ok (lkFkAdX64_c138, [(lkFkAdX64Mat.fn.f138.name, lkFkAdX64_b138)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext138 [] 0
    lkFkAdX64Mat.fn.f138 lkFkAdX64Mat.flat.f138 rfl
    lkFkAdX64_h138 lkFkAdX64_c138 lkFkAdX64_b138 (by t_kernel_rfl)

theorem lkFkAdX64_cm146 :
    compileModuleGenDirectAux lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext146 [] 0
      [lkFkAdX64Mat.fn.f146] [lkFkAdX64_h146] =
    .ok (lkFkAdX64_c146, [(lkFkAdX64Mat.fn.f146.name, lkFkAdX64_b146)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext146 [] 0
    lkFkAdX64Mat.fn.f146 lkFkAdX64Mat.flat.f146 rfl
    lkFkAdX64_h146 lkFkAdX64_c146 lkFkAdX64_b146 (by t_kernel_rfl)

end LeanQbeTest.T.Lk3cFullKernelX64AdS2
