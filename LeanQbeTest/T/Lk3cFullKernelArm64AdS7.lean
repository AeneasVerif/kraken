/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbeTest.T.Lk3cFullKernelArm64AdPlan
import LeanQbe.T.Examples.LeanKernel.FullKernelElf

/-! Arm64 `Ad` kernel-check shard `7/10` (`18` fns). -/

set_option autoImplicit false

public section

namespace LeanQbeTest.T.Lk3cFullKernelArm64AdS7

open LeanQbe.T LeanQbe.T.Arm64 LeanQbe.T.Examples.LeanKernel.FullKernelElf
open LeanQbeTest.T.Lk3cFullKernelArm64AdPlan

theorem lkFkAdArm64_cm7 :
    compileModuleGenDirectAux lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext7 [] 0
      [lkFkAdArm64Mat.fn.f7] [lkFkAdArm64_h7] =
    .ok (lkFkAdArm64_c7, [(lkFkAdArm64Mat.fn.f7.name, lkFkAdArm64_b7)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext7 [] 0
    lkFkAdArm64Mat.fn.f7 lkFkAdArm64Mat.flat.f7 rfl
    lkFkAdArm64_h7 lkFkAdArm64_c7 lkFkAdArm64_b7 (by t_kernel_rfl)

theorem lkFkAdArm64_cm15 :
    compileModuleGenDirectAux lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext15 [] 0
      [lkFkAdArm64Mat.fn.f15] [lkFkAdArm64_h15] =
    .ok (lkFkAdArm64_c15, [(lkFkAdArm64Mat.fn.f15.name, lkFkAdArm64_b15)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext15 [] 0
    lkFkAdArm64Mat.fn.f15 lkFkAdArm64Mat.flat.f15 rfl
    lkFkAdArm64_h15 lkFkAdArm64_c15 lkFkAdArm64_b15 (by t_kernel_rfl)

theorem lkFkAdArm64_cm23 :
    compileModuleGenDirectAux lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext23 [] 0
      [lkFkAdArm64Mat.fn.f23] [lkFkAdArm64_h23] =
    .ok (lkFkAdArm64_c23, [(lkFkAdArm64Mat.fn.f23.name, lkFkAdArm64_b23)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext23 [] 0
    lkFkAdArm64Mat.fn.f23 lkFkAdArm64Mat.flat.f23 rfl
    lkFkAdArm64_h23 lkFkAdArm64_c23 lkFkAdArm64_b23 (by t_kernel_rfl)

theorem lkFkAdArm64_cm31 :
    compileModuleGenDirectAux lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext31 [] 0
      [lkFkAdArm64Mat.fn.f31] [lkFkAdArm64_h31] =
    .ok (lkFkAdArm64_c31, [(lkFkAdArm64Mat.fn.f31.name, lkFkAdArm64_b31)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext31 [] 0
    lkFkAdArm64Mat.fn.f31 lkFkAdArm64Mat.flat.f31 rfl
    lkFkAdArm64_h31 lkFkAdArm64_c31 lkFkAdArm64_b31 (by t_kernel_rfl)

theorem lkFkAdArm64_cm39 :
    compileModuleGenDirectAux lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext39 [] 0
      [lkFkAdArm64Mat.fn.f39] [lkFkAdArm64_h39] =
    .ok (lkFkAdArm64_c39, [(lkFkAdArm64Mat.fn.f39.name, lkFkAdArm64_b39)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext39 [] 0
    lkFkAdArm64Mat.fn.f39 lkFkAdArm64Mat.flat.f39 rfl
    lkFkAdArm64_h39 lkFkAdArm64_c39 lkFkAdArm64_b39 (by t_kernel_rfl)

theorem lkFkAdArm64_cm47 :
    compileModuleGenDirectAux lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext47 [] 0
      [lkFkAdArm64Mat.fn.f47] [lkFkAdArm64_h47] =
    .ok (lkFkAdArm64_c47, [(lkFkAdArm64Mat.fn.f47.name, lkFkAdArm64_b47)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext47 [] 0
    lkFkAdArm64Mat.fn.f47 lkFkAdArm64Mat.flat.f47 rfl
    lkFkAdArm64_h47 lkFkAdArm64_c47 lkFkAdArm64_b47 (by t_kernel_rfl)

theorem lkFkAdArm64_cm55 :
    compileModuleGenDirectAux lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext55 [] 0
      [lkFkAdArm64Mat.fn.f55] [lkFkAdArm64_h55] =
    .ok (lkFkAdArm64_c55, [(lkFkAdArm64Mat.fn.f55.name, lkFkAdArm64_b55)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext55 [] 0
    lkFkAdArm64Mat.fn.f55 lkFkAdArm64Mat.flat.f55 rfl
    lkFkAdArm64_h55 lkFkAdArm64_c55 lkFkAdArm64_b55 (by t_kernel_rfl)

theorem lkFkAdArm64_cm63 :
    compileModuleGenDirectAux lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext63 [] 0
      [lkFkAdArm64Mat.fn.f63] [lkFkAdArm64_h63] =
    .ok (lkFkAdArm64_c63, [(lkFkAdArm64Mat.fn.f63.name, lkFkAdArm64_b63)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext63 [] 0
    lkFkAdArm64Mat.fn.f63 lkFkAdArm64Mat.flat.f63 rfl
    lkFkAdArm64_h63 lkFkAdArm64_c63 lkFkAdArm64_b63 (by t_kernel_rfl)

theorem lkFkAdArm64_cm71 :
    compileModuleGenDirectAux lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext71 [] 0
      [lkFkAdArm64Mat.fn.f71] [lkFkAdArm64_h71] =
    .ok (lkFkAdArm64_c71, [(lkFkAdArm64Mat.fn.f71.name, lkFkAdArm64_b71)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext71 [] 0
    lkFkAdArm64Mat.fn.f71 lkFkAdArm64Mat.flat.f71 rfl
    lkFkAdArm64_h71 lkFkAdArm64_c71 lkFkAdArm64_b71 (by t_kernel_rfl)

theorem lkFkAdArm64_cm79 :
    compileModuleGenDirectAux lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext79 [] 0
      [lkFkAdArm64Mat.fn.f79] [lkFkAdArm64_h79] =
    .ok (lkFkAdArm64_c79, [(lkFkAdArm64Mat.fn.f79.name, lkFkAdArm64_b79)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext79 [] 0
    lkFkAdArm64Mat.fn.f79 lkFkAdArm64Mat.flat.f79 rfl
    lkFkAdArm64_h79 lkFkAdArm64_c79 lkFkAdArm64_b79 (by t_kernel_rfl)

theorem lkFkAdArm64_cm87 :
    compileModuleGenDirectAux lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext87 [] 0
      [lkFkAdArm64Mat.fn.f87] [lkFkAdArm64_h87] =
    .ok (lkFkAdArm64_c87, [(lkFkAdArm64Mat.fn.f87.name, lkFkAdArm64_b87)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext87 [] 0
    lkFkAdArm64Mat.fn.f87 lkFkAdArm64Mat.flat.f87 rfl
    lkFkAdArm64_h87 lkFkAdArm64_c87 lkFkAdArm64_b87 (by t_kernel_rfl)

theorem lkFkAdArm64_cm95 :
    compileModuleGenDirectAux lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext95 [] 0
      [lkFkAdArm64Mat.fn.f95] [lkFkAdArm64_h95] =
    .ok (lkFkAdArm64_c95, [(lkFkAdArm64Mat.fn.f95.name, lkFkAdArm64_b95)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext95 [] 0
    lkFkAdArm64Mat.fn.f95 lkFkAdArm64Mat.flat.f95 rfl
    lkFkAdArm64_h95 lkFkAdArm64_c95 lkFkAdArm64_b95 (by t_kernel_rfl)

theorem lkFkAdArm64_cm103 :
    compileModuleGenDirectAux lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext103 [] 0
      [lkFkAdArm64Mat.fn.f103] [lkFkAdArm64_h103] =
    .ok (lkFkAdArm64_c103, [(lkFkAdArm64Mat.fn.f103.name, lkFkAdArm64_b103)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext103 [] 0
    lkFkAdArm64Mat.fn.f103 lkFkAdArm64Mat.flat.f103 rfl
    lkFkAdArm64_h103 lkFkAdArm64_c103 lkFkAdArm64_b103 (by t_kernel_rfl)

theorem lkFkAdArm64_cm111 :
    compileModuleGenDirectAux lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext111 [] 0
      [lkFkAdArm64Mat.fn.f111] [lkFkAdArm64_h111] =
    .ok (lkFkAdArm64_c111, [(lkFkAdArm64Mat.fn.f111.name, lkFkAdArm64_b111)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext111 [] 0
    lkFkAdArm64Mat.fn.f111 lkFkAdArm64Mat.flat.f111 rfl
    lkFkAdArm64_h111 lkFkAdArm64_c111 lkFkAdArm64_b111 (by t_kernel_rfl)

theorem lkFkAdArm64_cm119 :
    compileModuleGenDirectAux lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext119 [] 0
      [lkFkAdArm64Mat.fn.f119] [lkFkAdArm64_h119] =
    .ok (lkFkAdArm64_c119, [(lkFkAdArm64Mat.fn.f119.name, lkFkAdArm64_b119)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext119 [] 0
    lkFkAdArm64Mat.fn.f119 lkFkAdArm64Mat.flat.f119 rfl
    lkFkAdArm64_h119 lkFkAdArm64_c119 lkFkAdArm64_b119 (by t_kernel_rfl)

theorem lkFkAdArm64_cm127 :
    compileModuleGenDirectAux lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext127 [] 0
      [lkFkAdArm64Mat.fn.f127] [lkFkAdArm64_h127] =
    .ok (lkFkAdArm64_c127, [(lkFkAdArm64Mat.fn.f127.name, lkFkAdArm64_b127)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext127 [] 0
    lkFkAdArm64Mat.fn.f127 lkFkAdArm64Mat.flat.f127 rfl
    lkFkAdArm64_h127 lkFkAdArm64_c127 lkFkAdArm64_b127 (by t_kernel_rfl)

theorem lkFkAdArm64_cm135 :
    compileModuleGenDirectAux lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext135 [] 0
      [lkFkAdArm64Mat.fn.f135] [lkFkAdArm64_h135] =
    .ok (lkFkAdArm64_c135, [(lkFkAdArm64Mat.fn.f135.name, lkFkAdArm64_b135)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext135 [] 0
    lkFkAdArm64Mat.fn.f135 lkFkAdArm64Mat.flat.f135 rfl
    lkFkAdArm64_h135 lkFkAdArm64_c135 lkFkAdArm64_b135 (by t_kernel_rfl)

theorem lkFkAdArm64_cm143 :
    compileModuleGenDirectAux lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext143 [] 0
      [lkFkAdArm64Mat.fn.f143] [lkFkAdArm64_h143] =
    .ok (lkFkAdArm64_c143, [(lkFkAdArm64Mat.fn.f143.name, lkFkAdArm64_b143)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext143 [] 0
    lkFkAdArm64Mat.fn.f143 lkFkAdArm64Mat.flat.f143 rfl
    lkFkAdArm64_h143 lkFkAdArm64_c143 lkFkAdArm64_b143 (by t_kernel_rfl)

end LeanQbeTest.T.Lk3cFullKernelArm64AdS7
