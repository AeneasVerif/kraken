/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbeTest.T.Lk3cFullKernelArm64AdPlan
import LeanQbe.T.Examples.LeanKernel.FullKernelElf

/-! Arm64 `Ad` kernel-check shard `3/10` (`19` fns). -/

set_option autoImplicit false

public section

namespace LeanQbeTest.T.Lk3cFullKernelArm64AdS3

open LeanQbe.T LeanQbe.T.Arm64 LeanQbe.T.Examples.LeanKernel.FullKernelElf
open LeanQbeTest.T.Lk3cFullKernelArm64AdPlan

theorem lkFkAdArm64_cm3 :
    compileModuleGenDirectAux lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext3 [] 0
      [lkFkAdArm64Mat.fn.f3] [lkFkAdArm64_h3] =
    .ok (lkFkAdArm64_c3, [(lkFkAdArm64Mat.fn.f3.name, lkFkAdArm64_b3)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext3 [] 0
    lkFkAdArm64Mat.fn.f3 lkFkAdArm64Mat.flat.f3 rfl
    lkFkAdArm64_h3 lkFkAdArm64_c3 lkFkAdArm64_b3 (by t_kernel_rfl)

theorem lkFkAdArm64_cm11 :
    compileModuleGenDirectAux lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext11 [] 0
      [lkFkAdArm64Mat.fn.f11] [lkFkAdArm64_h11] =
    .ok (lkFkAdArm64_c11, [(lkFkAdArm64Mat.fn.f11.name, lkFkAdArm64_b11)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext11 [] 0
    lkFkAdArm64Mat.fn.f11 lkFkAdArm64Mat.flat.f11 rfl
    lkFkAdArm64_h11 lkFkAdArm64_c11 lkFkAdArm64_b11 (by t_kernel_rfl)

theorem lkFkAdArm64_cm19 :
    compileModuleGenDirectAux lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext19 [] 0
      [lkFkAdArm64Mat.fn.f19] [lkFkAdArm64_h19] =
    .ok (lkFkAdArm64_c19, [(lkFkAdArm64Mat.fn.f19.name, lkFkAdArm64_b19)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext19 [] 0
    lkFkAdArm64Mat.fn.f19 lkFkAdArm64Mat.flat.f19 rfl
    lkFkAdArm64_h19 lkFkAdArm64_c19 lkFkAdArm64_b19 (by t_kernel_rfl)

theorem lkFkAdArm64_cm27 :
    compileModuleGenDirectAux lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext27 [] 0
      [lkFkAdArm64Mat.fn.f27] [lkFkAdArm64_h27] =
    .ok (lkFkAdArm64_c27, [(lkFkAdArm64Mat.fn.f27.name, lkFkAdArm64_b27)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext27 [] 0
    lkFkAdArm64Mat.fn.f27 lkFkAdArm64Mat.flat.f27 rfl
    lkFkAdArm64_h27 lkFkAdArm64_c27 lkFkAdArm64_b27 (by t_kernel_rfl)

theorem lkFkAdArm64_cm35 :
    compileModuleGenDirectAux lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext35 [] 0
      [lkFkAdArm64Mat.fn.f35] [lkFkAdArm64_h35] =
    .ok (lkFkAdArm64_c35, [(lkFkAdArm64Mat.fn.f35.name, lkFkAdArm64_b35)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext35 [] 0
    lkFkAdArm64Mat.fn.f35 lkFkAdArm64Mat.flat.f35 rfl
    lkFkAdArm64_h35 lkFkAdArm64_c35 lkFkAdArm64_b35 (by t_kernel_rfl)

theorem lkFkAdArm64_cm43 :
    compileModuleGenDirectAux lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext43 [] 0
      [lkFkAdArm64Mat.fn.f43] [lkFkAdArm64_h43] =
    .ok (lkFkAdArm64_c43, [(lkFkAdArm64Mat.fn.f43.name, lkFkAdArm64_b43)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext43 [] 0
    lkFkAdArm64Mat.fn.f43 lkFkAdArm64Mat.flat.f43 rfl
    lkFkAdArm64_h43 lkFkAdArm64_c43 lkFkAdArm64_b43 (by t_kernel_rfl)

theorem lkFkAdArm64_cm51 :
    compileModuleGenDirectAux lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext51 [] 0
      [lkFkAdArm64Mat.fn.f51] [lkFkAdArm64_h51] =
    .ok (lkFkAdArm64_c51, [(lkFkAdArm64Mat.fn.f51.name, lkFkAdArm64_b51)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext51 [] 0
    lkFkAdArm64Mat.fn.f51 lkFkAdArm64Mat.flat.f51 rfl
    lkFkAdArm64_h51 lkFkAdArm64_c51 lkFkAdArm64_b51 (by t_kernel_rfl)

theorem lkFkAdArm64_cm59 :
    compileModuleGenDirectAux lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext59 [] 0
      [lkFkAdArm64Mat.fn.f59] [lkFkAdArm64_h59] =
    .ok (lkFkAdArm64_c59, [(lkFkAdArm64Mat.fn.f59.name, lkFkAdArm64_b59)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext59 [] 0
    lkFkAdArm64Mat.fn.f59 lkFkAdArm64Mat.flat.f59 rfl
    lkFkAdArm64_h59 lkFkAdArm64_c59 lkFkAdArm64_b59 (by t_kernel_rfl)

theorem lkFkAdArm64_cm67 :
    compileModuleGenDirectAux lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext67 [] 0
      [lkFkAdArm64Mat.fn.f67] [lkFkAdArm64_h67] =
    .ok (lkFkAdArm64_c67, [(lkFkAdArm64Mat.fn.f67.name, lkFkAdArm64_b67)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext67 [] 0
    lkFkAdArm64Mat.fn.f67 lkFkAdArm64Mat.flat.f67 rfl
    lkFkAdArm64_h67 lkFkAdArm64_c67 lkFkAdArm64_b67 (by t_kernel_rfl)

theorem lkFkAdArm64_cm75 :
    compileModuleGenDirectAux lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext75 [] 0
      [lkFkAdArm64Mat.fn.f75] [lkFkAdArm64_h75] =
    .ok (lkFkAdArm64_c75, [(lkFkAdArm64Mat.fn.f75.name, lkFkAdArm64_b75)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext75 [] 0
    lkFkAdArm64Mat.fn.f75 lkFkAdArm64Mat.flat.f75 rfl
    lkFkAdArm64_h75 lkFkAdArm64_c75 lkFkAdArm64_b75 (by t_kernel_rfl)

theorem lkFkAdArm64_cm83 :
    compileModuleGenDirectAux lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext83 [] 0
      [lkFkAdArm64Mat.fn.f83] [lkFkAdArm64_h83] =
    .ok (lkFkAdArm64_c83, [(lkFkAdArm64Mat.fn.f83.name, lkFkAdArm64_b83)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext83 [] 0
    lkFkAdArm64Mat.fn.f83 lkFkAdArm64Mat.flat.f83 rfl
    lkFkAdArm64_h83 lkFkAdArm64_c83 lkFkAdArm64_b83 (by t_kernel_rfl)

theorem lkFkAdArm64_cm91 :
    compileModuleGenDirectAux lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext91 [] 0
      [lkFkAdArm64Mat.fn.f91] [lkFkAdArm64_h91] =
    .ok (lkFkAdArm64_c91, [(lkFkAdArm64Mat.fn.f91.name, lkFkAdArm64_b91)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext91 [] 0
    lkFkAdArm64Mat.fn.f91 lkFkAdArm64Mat.flat.f91 rfl
    lkFkAdArm64_h91 lkFkAdArm64_c91 lkFkAdArm64_b91 (by t_kernel_rfl)

theorem lkFkAdArm64_cm99 :
    compileModuleGenDirectAux lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext99 [] 0
      [lkFkAdArm64Mat.fn.f99] [lkFkAdArm64_h99] =
    .ok (lkFkAdArm64_c99, [(lkFkAdArm64Mat.fn.f99.name, lkFkAdArm64_b99)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext99 [] 0
    lkFkAdArm64Mat.fn.f99 lkFkAdArm64Mat.flat.f99 rfl
    lkFkAdArm64_h99 lkFkAdArm64_c99 lkFkAdArm64_b99 (by t_kernel_rfl)

theorem lkFkAdArm64_cm107 :
    compileModuleGenDirectAux lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext107 [] 0
      [lkFkAdArm64Mat.fn.f107] [lkFkAdArm64_h107] =
    .ok (lkFkAdArm64_c107, [(lkFkAdArm64Mat.fn.f107.name, lkFkAdArm64_b107)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext107 [] 0
    lkFkAdArm64Mat.fn.f107 lkFkAdArm64Mat.flat.f107 rfl
    lkFkAdArm64_h107 lkFkAdArm64_c107 lkFkAdArm64_b107 (by t_kernel_rfl)

theorem lkFkAdArm64_cm115 :
    compileModuleGenDirectAux lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext115 [] 0
      [lkFkAdArm64Mat.fn.f115] [lkFkAdArm64_h115] =
    .ok (lkFkAdArm64_c115, [(lkFkAdArm64Mat.fn.f115.name, lkFkAdArm64_b115)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext115 [] 0
    lkFkAdArm64Mat.fn.f115 lkFkAdArm64Mat.flat.f115 rfl
    lkFkAdArm64_h115 lkFkAdArm64_c115 lkFkAdArm64_b115 (by t_kernel_rfl)

theorem lkFkAdArm64_cm123 :
    compileModuleGenDirectAux lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext123 [] 0
      [lkFkAdArm64Mat.fn.f123] [lkFkAdArm64_h123] =
    .ok (lkFkAdArm64_c123, [(lkFkAdArm64Mat.fn.f123.name, lkFkAdArm64_b123)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext123 [] 0
    lkFkAdArm64Mat.fn.f123 lkFkAdArm64Mat.flat.f123 rfl
    lkFkAdArm64_h123 lkFkAdArm64_c123 lkFkAdArm64_b123 (by t_kernel_rfl)

theorem lkFkAdArm64_cm131 :
    compileModuleGenDirectAux lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext131 [] 0
      [lkFkAdArm64Mat.fn.f131] [lkFkAdArm64_h131] =
    .ok (lkFkAdArm64_c131, [(lkFkAdArm64Mat.fn.f131.name, lkFkAdArm64_b131)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext131 [] 0
    lkFkAdArm64Mat.fn.f131 lkFkAdArm64Mat.flat.f131 rfl
    lkFkAdArm64_h131 lkFkAdArm64_c131 lkFkAdArm64_b131 (by t_kernel_rfl)

theorem lkFkAdArm64_cm139 :
    compileModuleGenDirectAux lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext139 [] 0
      [lkFkAdArm64Mat.fn.f139] [lkFkAdArm64_h139] =
    .ok (lkFkAdArm64_c139, [(lkFkAdArm64Mat.fn.f139.name, lkFkAdArm64_b139)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext139 [] 0
    lkFkAdArm64Mat.fn.f139 lkFkAdArm64Mat.flat.f139 rfl
    lkFkAdArm64_h139 lkFkAdArm64_c139 lkFkAdArm64_b139 (by t_kernel_rfl)

theorem lkFkAdArm64_cm147 :
    compileModuleGenDirectAux lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext147 [] 0
      [lkFkAdArm64Mat.fn.f147] [lkFkAdArm64_h147] =
    .ok (lkFkAdArm64_c147, [(lkFkAdArm64Mat.fn.f147.name, lkFkAdArm64_b147)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext147 [] 0
    lkFkAdArm64Mat.fn.f147 lkFkAdArm64Mat.flat.f147 rfl
    lkFkAdArm64_h147 lkFkAdArm64_c147 lkFkAdArm64_b147 (by t_kernel_rfl)

end LeanQbeTest.T.Lk3cFullKernelArm64AdS3
