/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbeTest.T.Lk3cFullKernelArm64AdPlan
import LeanQbe.T.Examples.LeanKernel.FullKernelElf

/-! Arm64 `Ad` kernel-check shard `4/10` (`18` fns). -/

set_option autoImplicit false

public section

namespace LeanQbeTest.T.Lk3cFullKernelArm64AdS4

open LeanQbe.T LeanQbe.T.Arm64 LeanQbe.T.Examples.LeanKernel.FullKernelElf
open LeanQbeTest.T.Lk3cFullKernelArm64AdPlan

theorem lkFkAdArm64_cm4 :
    compileModuleGenDirectAux lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext4 [] 0
      [lkFkAdArm64Mat.fn.f4] [lkFkAdArm64_h4] =
    .ok (lkFkAdArm64_c4, [(lkFkAdArm64Mat.fn.f4.name, lkFkAdArm64_b4)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext4 [] 0
    lkFkAdArm64Mat.fn.f4 lkFkAdArm64Mat.flat.f4 rfl
    lkFkAdArm64_h4 lkFkAdArm64_c4 lkFkAdArm64_b4 (by t_kernel_rfl)

theorem lkFkAdArm64_cm12 :
    compileModuleGenDirectAux lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext12 [] 0
      [lkFkAdArm64Mat.fn.f12] [lkFkAdArm64_h12] =
    .ok (lkFkAdArm64_c12, [(lkFkAdArm64Mat.fn.f12.name, lkFkAdArm64_b12)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext12 [] 0
    lkFkAdArm64Mat.fn.f12 lkFkAdArm64Mat.flat.f12 rfl
    lkFkAdArm64_h12 lkFkAdArm64_c12 lkFkAdArm64_b12 (by t_kernel_rfl)

theorem lkFkAdArm64_cm20 :
    compileModuleGenDirectAux lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext20 [] 0
      [lkFkAdArm64Mat.fn.f20] [lkFkAdArm64_h20] =
    .ok (lkFkAdArm64_c20, [(lkFkAdArm64Mat.fn.f20.name, lkFkAdArm64_b20)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext20 [] 0
    lkFkAdArm64Mat.fn.f20 lkFkAdArm64Mat.flat.f20 rfl
    lkFkAdArm64_h20 lkFkAdArm64_c20 lkFkAdArm64_b20 (by t_kernel_rfl)

theorem lkFkAdArm64_cm28 :
    compileModuleGenDirectAux lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext28 [] 0
      [lkFkAdArm64Mat.fn.f28] [lkFkAdArm64_h28] =
    .ok (lkFkAdArm64_c28, [(lkFkAdArm64Mat.fn.f28.name, lkFkAdArm64_b28)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext28 [] 0
    lkFkAdArm64Mat.fn.f28 lkFkAdArm64Mat.flat.f28 rfl
    lkFkAdArm64_h28 lkFkAdArm64_c28 lkFkAdArm64_b28 (by t_kernel_rfl)

theorem lkFkAdArm64_cm36 :
    compileModuleGenDirectAux lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext36 [] 0
      [lkFkAdArm64Mat.fn.f36] [lkFkAdArm64_h36] =
    .ok (lkFkAdArm64_c36, [(lkFkAdArm64Mat.fn.f36.name, lkFkAdArm64_b36)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext36 [] 0
    lkFkAdArm64Mat.fn.f36 lkFkAdArm64Mat.flat.f36 rfl
    lkFkAdArm64_h36 lkFkAdArm64_c36 lkFkAdArm64_b36 (by t_kernel_rfl)

theorem lkFkAdArm64_cm44 :
    compileModuleGenDirectAux lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext44 [] 0
      [lkFkAdArm64Mat.fn.f44] [lkFkAdArm64_h44] =
    .ok (lkFkAdArm64_c44, [(lkFkAdArm64Mat.fn.f44.name, lkFkAdArm64_b44)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext44 [] 0
    lkFkAdArm64Mat.fn.f44 lkFkAdArm64Mat.flat.f44 rfl
    lkFkAdArm64_h44 lkFkAdArm64_c44 lkFkAdArm64_b44 (by t_kernel_rfl)

theorem lkFkAdArm64_cm52 :
    compileModuleGenDirectAux lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext52 [] 0
      [lkFkAdArm64Mat.fn.f52] [lkFkAdArm64_h52] =
    .ok (lkFkAdArm64_c52, [(lkFkAdArm64Mat.fn.f52.name, lkFkAdArm64_b52)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext52 [] 0
    lkFkAdArm64Mat.fn.f52 lkFkAdArm64Mat.flat.f52 rfl
    lkFkAdArm64_h52 lkFkAdArm64_c52 lkFkAdArm64_b52 (by t_kernel_rfl)

theorem lkFkAdArm64_cm60 :
    compileModuleGenDirectAux lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext60 [] 0
      [lkFkAdArm64Mat.fn.f60] [lkFkAdArm64_h60] =
    .ok (lkFkAdArm64_c60, [(lkFkAdArm64Mat.fn.f60.name, lkFkAdArm64_b60)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext60 [] 0
    lkFkAdArm64Mat.fn.f60 lkFkAdArm64Mat.flat.f60 rfl
    lkFkAdArm64_h60 lkFkAdArm64_c60 lkFkAdArm64_b60 (by t_kernel_rfl)

theorem lkFkAdArm64_cm68 :
    compileModuleGenDirectAux lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext68 [] 0
      [lkFkAdArm64Mat.fn.f68] [lkFkAdArm64_h68] =
    .ok (lkFkAdArm64_c68, [(lkFkAdArm64Mat.fn.f68.name, lkFkAdArm64_b68)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext68 [] 0
    lkFkAdArm64Mat.fn.f68 lkFkAdArm64Mat.flat.f68 rfl
    lkFkAdArm64_h68 lkFkAdArm64_c68 lkFkAdArm64_b68 (by t_kernel_rfl)

theorem lkFkAdArm64_cm76 :
    compileModuleGenDirectAux lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext76 [] 0
      [lkFkAdArm64Mat.fn.f76] [lkFkAdArm64_h76] =
    .ok (lkFkAdArm64_c76, [(lkFkAdArm64Mat.fn.f76.name, lkFkAdArm64_b76)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext76 [] 0
    lkFkAdArm64Mat.fn.f76 lkFkAdArm64Mat.flat.f76 rfl
    lkFkAdArm64_h76 lkFkAdArm64_c76 lkFkAdArm64_b76 (by t_kernel_rfl)

theorem lkFkAdArm64_cm84 :
    compileModuleGenDirectAux lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext84 [] 0
      [lkFkAdArm64Mat.fn.f84] [lkFkAdArm64_h84] =
    .ok (lkFkAdArm64_c84, [(lkFkAdArm64Mat.fn.f84.name, lkFkAdArm64_b84)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext84 [] 0
    lkFkAdArm64Mat.fn.f84 lkFkAdArm64Mat.flat.f84 rfl
    lkFkAdArm64_h84 lkFkAdArm64_c84 lkFkAdArm64_b84 (by t_kernel_rfl)

theorem lkFkAdArm64_cm92 :
    compileModuleGenDirectAux lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext92 [] 0
      [lkFkAdArm64Mat.fn.f92] [lkFkAdArm64_h92] =
    .ok (lkFkAdArm64_c92, [(lkFkAdArm64Mat.fn.f92.name, lkFkAdArm64_b92)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext92 [] 0
    lkFkAdArm64Mat.fn.f92 lkFkAdArm64Mat.flat.f92 rfl
    lkFkAdArm64_h92 lkFkAdArm64_c92 lkFkAdArm64_b92 (by t_kernel_rfl)

theorem lkFkAdArm64_cm100 :
    compileModuleGenDirectAux lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext100 [] 0
      [lkFkAdArm64Mat.fn.f100] [lkFkAdArm64_h100] =
    .ok (lkFkAdArm64_c100, [(lkFkAdArm64Mat.fn.f100.name, lkFkAdArm64_b100)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext100 [] 0
    lkFkAdArm64Mat.fn.f100 lkFkAdArm64Mat.flat.f100 rfl
    lkFkAdArm64_h100 lkFkAdArm64_c100 lkFkAdArm64_b100 (by t_kernel_rfl)

theorem lkFkAdArm64_cm108 :
    compileModuleGenDirectAux lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext108 [] 0
      [lkFkAdArm64Mat.fn.f108] [lkFkAdArm64_h108] =
    .ok (lkFkAdArm64_c108, [(lkFkAdArm64Mat.fn.f108.name, lkFkAdArm64_b108)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext108 [] 0
    lkFkAdArm64Mat.fn.f108 lkFkAdArm64Mat.flat.f108 rfl
    lkFkAdArm64_h108 lkFkAdArm64_c108 lkFkAdArm64_b108 (by t_kernel_rfl)

theorem lkFkAdArm64_cm116 :
    compileModuleGenDirectAux lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext116 [] 0
      [lkFkAdArm64Mat.fn.f116] [lkFkAdArm64_h116] =
    .ok (lkFkAdArm64_c116, [(lkFkAdArm64Mat.fn.f116.name, lkFkAdArm64_b116)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext116 [] 0
    lkFkAdArm64Mat.fn.f116 lkFkAdArm64Mat.flat.f116 rfl
    lkFkAdArm64_h116 lkFkAdArm64_c116 lkFkAdArm64_b116 (by t_kernel_rfl)

theorem lkFkAdArm64_cm124 :
    compileModuleGenDirectAux lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext124 [] 0
      [lkFkAdArm64Mat.fn.f124] [lkFkAdArm64_h124] =
    .ok (lkFkAdArm64_c124, [(lkFkAdArm64Mat.fn.f124.name, lkFkAdArm64_b124)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext124 [] 0
    lkFkAdArm64Mat.fn.f124 lkFkAdArm64Mat.flat.f124 rfl
    lkFkAdArm64_h124 lkFkAdArm64_c124 lkFkAdArm64_b124 (by t_kernel_rfl)

theorem lkFkAdArm64_cm132 :
    compileModuleGenDirectAux lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext132 [] 0
      [lkFkAdArm64Mat.fn.f132] [lkFkAdArm64_h132] =
    .ok (lkFkAdArm64_c132, [(lkFkAdArm64Mat.fn.f132.name, lkFkAdArm64_b132)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext132 [] 0
    lkFkAdArm64Mat.fn.f132 lkFkAdArm64Mat.flat.f132 rfl
    lkFkAdArm64_h132 lkFkAdArm64_c132 lkFkAdArm64_b132 (by t_kernel_rfl)

theorem lkFkAdArm64_cm140 :
    compileModuleGenDirectAux lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext140 [] 0
      [lkFkAdArm64Mat.fn.f140] [lkFkAdArm64_h140] =
    .ok (lkFkAdArm64_c140, [(lkFkAdArm64Mat.fn.f140.name, lkFkAdArm64_b140)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext140 [] 0
    lkFkAdArm64Mat.fn.f140 lkFkAdArm64Mat.flat.f140 rfl
    lkFkAdArm64_h140 lkFkAdArm64_c140 lkFkAdArm64_b140 (by t_kernel_rfl)

end LeanQbeTest.T.Lk3cFullKernelArm64AdS4
