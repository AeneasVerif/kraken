/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbeTest.T.Lk3cFullKernelX64AdPlan
import LeanQbe.T.Examples.LeanKernel.FullKernelElf

/-! X64 `Ad` kernel-check shard `3/10` (`19` fns). -/

set_option autoImplicit false

public section

namespace LeanQbeTest.T.Lk3cFullKernelX64AdS3

open LeanQbe.T LeanQbe.T.Amd64 LeanQbe.T.Examples.LeanKernel.FullKernelElf
open LeanQbeTest.T.Lk3cFullKernelX64AdPlan

theorem lkFkAdX64_cm3 :
    compileModuleGenDirectAux lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext3 [] 0
      [lkFkAdX64Mat.fn.f3] [lkFkAdX64_h3] =
    .ok (lkFkAdX64_c3, [(lkFkAdX64Mat.fn.f3.name, lkFkAdX64_b3)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext3 [] 0
    lkFkAdX64Mat.fn.f3 lkFkAdX64Mat.flat.f3 rfl
    lkFkAdX64_h3 lkFkAdX64_c3 lkFkAdX64_b3 (by t_kernel_rfl)

theorem lkFkAdX64_cm11 :
    compileModuleGenDirectAux lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext11 [] 0
      [lkFkAdX64Mat.fn.f11] [lkFkAdX64_h11] =
    .ok (lkFkAdX64_c11, [(lkFkAdX64Mat.fn.f11.name, lkFkAdX64_b11)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext11 [] 0
    lkFkAdX64Mat.fn.f11 lkFkAdX64Mat.flat.f11 rfl
    lkFkAdX64_h11 lkFkAdX64_c11 lkFkAdX64_b11 (by t_kernel_rfl)

theorem lkFkAdX64_cm19 :
    compileModuleGenDirectAux lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext19 [] 0
      [lkFkAdX64Mat.fn.f19] [lkFkAdX64_h19] =
    .ok (lkFkAdX64_c19, [(lkFkAdX64Mat.fn.f19.name, lkFkAdX64_b19)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext19 [] 0
    lkFkAdX64Mat.fn.f19 lkFkAdX64Mat.flat.f19 rfl
    lkFkAdX64_h19 lkFkAdX64_c19 lkFkAdX64_b19 (by t_kernel_rfl)

theorem lkFkAdX64_cm27 :
    compileModuleGenDirectAux lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext27 [] 0
      [lkFkAdX64Mat.fn.f27] [lkFkAdX64_h27] =
    .ok (lkFkAdX64_c27, [(lkFkAdX64Mat.fn.f27.name, lkFkAdX64_b27)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext27 [] 0
    lkFkAdX64Mat.fn.f27 lkFkAdX64Mat.flat.f27 rfl
    lkFkAdX64_h27 lkFkAdX64_c27 lkFkAdX64_b27 (by t_kernel_rfl)

theorem lkFkAdX64_cm35 :
    compileModuleGenDirectAux lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext35 [] 0
      [lkFkAdX64Mat.fn.f35] [lkFkAdX64_h35] =
    .ok (lkFkAdX64_c35, [(lkFkAdX64Mat.fn.f35.name, lkFkAdX64_b35)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext35 [] 0
    lkFkAdX64Mat.fn.f35 lkFkAdX64Mat.flat.f35 rfl
    lkFkAdX64_h35 lkFkAdX64_c35 lkFkAdX64_b35 (by t_kernel_rfl)

theorem lkFkAdX64_cm43 :
    compileModuleGenDirectAux lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext43 [] 0
      [lkFkAdX64Mat.fn.f43] [lkFkAdX64_h43] =
    .ok (lkFkAdX64_c43, [(lkFkAdX64Mat.fn.f43.name, lkFkAdX64_b43)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext43 [] 0
    lkFkAdX64Mat.fn.f43 lkFkAdX64Mat.flat.f43 rfl
    lkFkAdX64_h43 lkFkAdX64_c43 lkFkAdX64_b43 (by t_kernel_rfl)

theorem lkFkAdX64_cm51 :
    compileModuleGenDirectAux lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext51 [] 0
      [lkFkAdX64Mat.fn.f51] [lkFkAdX64_h51] =
    .ok (lkFkAdX64_c51, [(lkFkAdX64Mat.fn.f51.name, lkFkAdX64_b51)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext51 [] 0
    lkFkAdX64Mat.fn.f51 lkFkAdX64Mat.flat.f51 rfl
    lkFkAdX64_h51 lkFkAdX64_c51 lkFkAdX64_b51 (by t_kernel_rfl)

theorem lkFkAdX64_cm59 :
    compileModuleGenDirectAux lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext59 [] 0
      [lkFkAdX64Mat.fn.f59] [lkFkAdX64_h59] =
    .ok (lkFkAdX64_c59, [(lkFkAdX64Mat.fn.f59.name, lkFkAdX64_b59)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext59 [] 0
    lkFkAdX64Mat.fn.f59 lkFkAdX64Mat.flat.f59 rfl
    lkFkAdX64_h59 lkFkAdX64_c59 lkFkAdX64_b59 (by t_kernel_rfl)

theorem lkFkAdX64_cm67 :
    compileModuleGenDirectAux lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext67 [] 0
      [lkFkAdX64Mat.fn.f67] [lkFkAdX64_h67] =
    .ok (lkFkAdX64_c67, [(lkFkAdX64Mat.fn.f67.name, lkFkAdX64_b67)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext67 [] 0
    lkFkAdX64Mat.fn.f67 lkFkAdX64Mat.flat.f67 rfl
    lkFkAdX64_h67 lkFkAdX64_c67 lkFkAdX64_b67 (by t_kernel_rfl)

theorem lkFkAdX64_cm75 :
    compileModuleGenDirectAux lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext75 [] 0
      [lkFkAdX64Mat.fn.f75] [lkFkAdX64_h75] =
    .ok (lkFkAdX64_c75, [(lkFkAdX64Mat.fn.f75.name, lkFkAdX64_b75)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext75 [] 0
    lkFkAdX64Mat.fn.f75 lkFkAdX64Mat.flat.f75 rfl
    lkFkAdX64_h75 lkFkAdX64_c75 lkFkAdX64_b75 (by t_kernel_rfl)

theorem lkFkAdX64_cm83 :
    compileModuleGenDirectAux lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext83 [] 0
      [lkFkAdX64Mat.fn.f83] [lkFkAdX64_h83] =
    .ok (lkFkAdX64_c83, [(lkFkAdX64Mat.fn.f83.name, lkFkAdX64_b83)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext83 [] 0
    lkFkAdX64Mat.fn.f83 lkFkAdX64Mat.flat.f83 rfl
    lkFkAdX64_h83 lkFkAdX64_c83 lkFkAdX64_b83 (by t_kernel_rfl)

theorem lkFkAdX64_cm91 :
    compileModuleGenDirectAux lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext91 [] 0
      [lkFkAdX64Mat.fn.f91] [lkFkAdX64_h91] =
    .ok (lkFkAdX64_c91, [(lkFkAdX64Mat.fn.f91.name, lkFkAdX64_b91)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext91 [] 0
    lkFkAdX64Mat.fn.f91 lkFkAdX64Mat.flat.f91 rfl
    lkFkAdX64_h91 lkFkAdX64_c91 lkFkAdX64_b91 (by t_kernel_rfl)

theorem lkFkAdX64_cm99 :
    compileModuleGenDirectAux lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext99 [] 0
      [lkFkAdX64Mat.fn.f99] [lkFkAdX64_h99] =
    .ok (lkFkAdX64_c99, [(lkFkAdX64Mat.fn.f99.name, lkFkAdX64_b99)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext99 [] 0
    lkFkAdX64Mat.fn.f99 lkFkAdX64Mat.flat.f99 rfl
    lkFkAdX64_h99 lkFkAdX64_c99 lkFkAdX64_b99 (by t_kernel_rfl)

theorem lkFkAdX64_cm107 :
    compileModuleGenDirectAux lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext107 [] 0
      [lkFkAdX64Mat.fn.f107] [lkFkAdX64_h107] =
    .ok (lkFkAdX64_c107, [(lkFkAdX64Mat.fn.f107.name, lkFkAdX64_b107)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext107 [] 0
    lkFkAdX64Mat.fn.f107 lkFkAdX64Mat.flat.f107 rfl
    lkFkAdX64_h107 lkFkAdX64_c107 lkFkAdX64_b107 (by t_kernel_rfl)

theorem lkFkAdX64_cm115 :
    compileModuleGenDirectAux lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext115 [] 0
      [lkFkAdX64Mat.fn.f115] [lkFkAdX64_h115] =
    .ok (lkFkAdX64_c115, [(lkFkAdX64Mat.fn.f115.name, lkFkAdX64_b115)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext115 [] 0
    lkFkAdX64Mat.fn.f115 lkFkAdX64Mat.flat.f115 rfl
    lkFkAdX64_h115 lkFkAdX64_c115 lkFkAdX64_b115 (by t_kernel_rfl)

theorem lkFkAdX64_cm123 :
    compileModuleGenDirectAux lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext123 [] 0
      [lkFkAdX64Mat.fn.f123] [lkFkAdX64_h123] =
    .ok (lkFkAdX64_c123, [(lkFkAdX64Mat.fn.f123.name, lkFkAdX64_b123)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext123 [] 0
    lkFkAdX64Mat.fn.f123 lkFkAdX64Mat.flat.f123 rfl
    lkFkAdX64_h123 lkFkAdX64_c123 lkFkAdX64_b123 (by t_kernel_rfl)

theorem lkFkAdX64_cm131 :
    compileModuleGenDirectAux lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext131 [] 0
      [lkFkAdX64Mat.fn.f131] [lkFkAdX64_h131] =
    .ok (lkFkAdX64_c131, [(lkFkAdX64Mat.fn.f131.name, lkFkAdX64_b131)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext131 [] 0
    lkFkAdX64Mat.fn.f131 lkFkAdX64Mat.flat.f131 rfl
    lkFkAdX64_h131 lkFkAdX64_c131 lkFkAdX64_b131 (by t_kernel_rfl)

theorem lkFkAdX64_cm139 :
    compileModuleGenDirectAux lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext139 [] 0
      [lkFkAdX64Mat.fn.f139] [lkFkAdX64_h139] =
    .ok (lkFkAdX64_c139, [(lkFkAdX64Mat.fn.f139.name, lkFkAdX64_b139)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext139 [] 0
    lkFkAdX64Mat.fn.f139 lkFkAdX64Mat.flat.f139 rfl
    lkFkAdX64_h139 lkFkAdX64_c139 lkFkAdX64_b139 (by t_kernel_rfl)

theorem lkFkAdX64_cm147 :
    compileModuleGenDirectAux lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext147 [] 0
      [lkFkAdX64Mat.fn.f147] [lkFkAdX64_h147] =
    .ok (lkFkAdX64_c147, [(lkFkAdX64Mat.fn.f147.name, lkFkAdX64_b147)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext147 [] 0
    lkFkAdX64Mat.fn.f147 lkFkAdX64Mat.flat.f147 rfl
    lkFkAdX64_h147 lkFkAdX64_c147 lkFkAdX64_b147 (by t_kernel_rfl)

end LeanQbeTest.T.Lk3cFullKernelX64AdS3
