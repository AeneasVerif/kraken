/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbeTest.T.Lk3cFullKernelX64AdPlan
import LeanQbe.T.Examples.LeanKernel.FullKernelElf

/-! X64 `Ad` kernel-check shard `4/10` (`18` fns). -/

set_option autoImplicit false

public section

namespace LeanQbeTest.T.Lk3cFullKernelX64AdS4

open LeanQbe.T LeanQbe.T.Amd64 LeanQbe.T.Examples.LeanKernel.FullKernelElf
open LeanQbeTest.T.Lk3cFullKernelX64AdPlan

theorem lkFkAdX64_cm4 :
    compileModuleGenDirectAux lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext4 [] 0
      [lkFkAdX64Mat.fn.f4] [lkFkAdX64_h4] =
    .ok (lkFkAdX64_c4, [(lkFkAdX64Mat.fn.f4.name, lkFkAdX64_b4)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext4 [] 0
    lkFkAdX64Mat.fn.f4 lkFkAdX64Mat.flat.f4 rfl
    lkFkAdX64_h4 lkFkAdX64_c4 lkFkAdX64_b4 (by t_kernel_rfl)

theorem lkFkAdX64_cm12 :
    compileModuleGenDirectAux lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext12 [] 0
      [lkFkAdX64Mat.fn.f12] [lkFkAdX64_h12] =
    .ok (lkFkAdX64_c12, [(lkFkAdX64Mat.fn.f12.name, lkFkAdX64_b12)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext12 [] 0
    lkFkAdX64Mat.fn.f12 lkFkAdX64Mat.flat.f12 rfl
    lkFkAdX64_h12 lkFkAdX64_c12 lkFkAdX64_b12 (by t_kernel_rfl)

theorem lkFkAdX64_cm20 :
    compileModuleGenDirectAux lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext20 [] 0
      [lkFkAdX64Mat.fn.f20] [lkFkAdX64_h20] =
    .ok (lkFkAdX64_c20, [(lkFkAdX64Mat.fn.f20.name, lkFkAdX64_b20)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext20 [] 0
    lkFkAdX64Mat.fn.f20 lkFkAdX64Mat.flat.f20 rfl
    lkFkAdX64_h20 lkFkAdX64_c20 lkFkAdX64_b20 (by t_kernel_rfl)

theorem lkFkAdX64_cm28 :
    compileModuleGenDirectAux lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext28 [] 0
      [lkFkAdX64Mat.fn.f28] [lkFkAdX64_h28] =
    .ok (lkFkAdX64_c28, [(lkFkAdX64Mat.fn.f28.name, lkFkAdX64_b28)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext28 [] 0
    lkFkAdX64Mat.fn.f28 lkFkAdX64Mat.flat.f28 rfl
    lkFkAdX64_h28 lkFkAdX64_c28 lkFkAdX64_b28 (by t_kernel_rfl)

theorem lkFkAdX64_cm36 :
    compileModuleGenDirectAux lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext36 [] 0
      [lkFkAdX64Mat.fn.f36] [lkFkAdX64_h36] =
    .ok (lkFkAdX64_c36, [(lkFkAdX64Mat.fn.f36.name, lkFkAdX64_b36)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext36 [] 0
    lkFkAdX64Mat.fn.f36 lkFkAdX64Mat.flat.f36 rfl
    lkFkAdX64_h36 lkFkAdX64_c36 lkFkAdX64_b36 (by t_kernel_rfl)

theorem lkFkAdX64_cm44 :
    compileModuleGenDirectAux lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext44 [] 0
      [lkFkAdX64Mat.fn.f44] [lkFkAdX64_h44] =
    .ok (lkFkAdX64_c44, [(lkFkAdX64Mat.fn.f44.name, lkFkAdX64_b44)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext44 [] 0
    lkFkAdX64Mat.fn.f44 lkFkAdX64Mat.flat.f44 rfl
    lkFkAdX64_h44 lkFkAdX64_c44 lkFkAdX64_b44 (by t_kernel_rfl)

theorem lkFkAdX64_cm52 :
    compileModuleGenDirectAux lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext52 [] 0
      [lkFkAdX64Mat.fn.f52] [lkFkAdX64_h52] =
    .ok (lkFkAdX64_c52, [(lkFkAdX64Mat.fn.f52.name, lkFkAdX64_b52)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext52 [] 0
    lkFkAdX64Mat.fn.f52 lkFkAdX64Mat.flat.f52 rfl
    lkFkAdX64_h52 lkFkAdX64_c52 lkFkAdX64_b52 (by t_kernel_rfl)

theorem lkFkAdX64_cm60 :
    compileModuleGenDirectAux lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext60 [] 0
      [lkFkAdX64Mat.fn.f60] [lkFkAdX64_h60] =
    .ok (lkFkAdX64_c60, [(lkFkAdX64Mat.fn.f60.name, lkFkAdX64_b60)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext60 [] 0
    lkFkAdX64Mat.fn.f60 lkFkAdX64Mat.flat.f60 rfl
    lkFkAdX64_h60 lkFkAdX64_c60 lkFkAdX64_b60 (by t_kernel_rfl)

theorem lkFkAdX64_cm68 :
    compileModuleGenDirectAux lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext68 [] 0
      [lkFkAdX64Mat.fn.f68] [lkFkAdX64_h68] =
    .ok (lkFkAdX64_c68, [(lkFkAdX64Mat.fn.f68.name, lkFkAdX64_b68)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext68 [] 0
    lkFkAdX64Mat.fn.f68 lkFkAdX64Mat.flat.f68 rfl
    lkFkAdX64_h68 lkFkAdX64_c68 lkFkAdX64_b68 (by t_kernel_rfl)

theorem lkFkAdX64_cm76 :
    compileModuleGenDirectAux lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext76 [] 0
      [lkFkAdX64Mat.fn.f76] [lkFkAdX64_h76] =
    .ok (lkFkAdX64_c76, [(lkFkAdX64Mat.fn.f76.name, lkFkAdX64_b76)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext76 [] 0
    lkFkAdX64Mat.fn.f76 lkFkAdX64Mat.flat.f76 rfl
    lkFkAdX64_h76 lkFkAdX64_c76 lkFkAdX64_b76 (by t_kernel_rfl)

theorem lkFkAdX64_cm84 :
    compileModuleGenDirectAux lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext84 [] 0
      [lkFkAdX64Mat.fn.f84] [lkFkAdX64_h84] =
    .ok (lkFkAdX64_c84, [(lkFkAdX64Mat.fn.f84.name, lkFkAdX64_b84)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext84 [] 0
    lkFkAdX64Mat.fn.f84 lkFkAdX64Mat.flat.f84 rfl
    lkFkAdX64_h84 lkFkAdX64_c84 lkFkAdX64_b84 (by t_kernel_rfl)

theorem lkFkAdX64_cm92 :
    compileModuleGenDirectAux lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext92 [] 0
      [lkFkAdX64Mat.fn.f92] [lkFkAdX64_h92] =
    .ok (lkFkAdX64_c92, [(lkFkAdX64Mat.fn.f92.name, lkFkAdX64_b92)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext92 [] 0
    lkFkAdX64Mat.fn.f92 lkFkAdX64Mat.flat.f92 rfl
    lkFkAdX64_h92 lkFkAdX64_c92 lkFkAdX64_b92 (by t_kernel_rfl)

theorem lkFkAdX64_cm100 :
    compileModuleGenDirectAux lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext100 [] 0
      [lkFkAdX64Mat.fn.f100] [lkFkAdX64_h100] =
    .ok (lkFkAdX64_c100, [(lkFkAdX64Mat.fn.f100.name, lkFkAdX64_b100)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext100 [] 0
    lkFkAdX64Mat.fn.f100 lkFkAdX64Mat.flat.f100 rfl
    lkFkAdX64_h100 lkFkAdX64_c100 lkFkAdX64_b100 (by t_kernel_rfl)

theorem lkFkAdX64_cm108 :
    compileModuleGenDirectAux lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext108 [] 0
      [lkFkAdX64Mat.fn.f108] [lkFkAdX64_h108] =
    .ok (lkFkAdX64_c108, [(lkFkAdX64Mat.fn.f108.name, lkFkAdX64_b108)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext108 [] 0
    lkFkAdX64Mat.fn.f108 lkFkAdX64Mat.flat.f108 rfl
    lkFkAdX64_h108 lkFkAdX64_c108 lkFkAdX64_b108 (by t_kernel_rfl)

theorem lkFkAdX64_cm116 :
    compileModuleGenDirectAux lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext116 [] 0
      [lkFkAdX64Mat.fn.f116] [lkFkAdX64_h116] =
    .ok (lkFkAdX64_c116, [(lkFkAdX64Mat.fn.f116.name, lkFkAdX64_b116)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext116 [] 0
    lkFkAdX64Mat.fn.f116 lkFkAdX64Mat.flat.f116 rfl
    lkFkAdX64_h116 lkFkAdX64_c116 lkFkAdX64_b116 (by t_kernel_rfl)

theorem lkFkAdX64_cm124 :
    compileModuleGenDirectAux lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext124 [] 0
      [lkFkAdX64Mat.fn.f124] [lkFkAdX64_h124] =
    .ok (lkFkAdX64_c124, [(lkFkAdX64Mat.fn.f124.name, lkFkAdX64_b124)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext124 [] 0
    lkFkAdX64Mat.fn.f124 lkFkAdX64Mat.flat.f124 rfl
    lkFkAdX64_h124 lkFkAdX64_c124 lkFkAdX64_b124 (by t_kernel_rfl)

theorem lkFkAdX64_cm132 :
    compileModuleGenDirectAux lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext132 [] 0
      [lkFkAdX64Mat.fn.f132] [lkFkAdX64_h132] =
    .ok (lkFkAdX64_c132, [(lkFkAdX64Mat.fn.f132.name, lkFkAdX64_b132)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext132 [] 0
    lkFkAdX64Mat.fn.f132 lkFkAdX64Mat.flat.f132 rfl
    lkFkAdX64_h132 lkFkAdX64_c132 lkFkAdX64_b132 (by t_kernel_rfl)

theorem lkFkAdX64_cm140 :
    compileModuleGenDirectAux lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext140 [] 0
      [lkFkAdX64Mat.fn.f140] [lkFkAdX64_h140] =
    .ok (lkFkAdX64_c140, [(lkFkAdX64Mat.fn.f140.name, lkFkAdX64_b140)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext140 [] 0
    lkFkAdX64Mat.fn.f140 lkFkAdX64Mat.flat.f140 rfl
    lkFkAdX64_h140 lkFkAdX64_c140 lkFkAdX64_b140 (by t_kernel_rfl)

end LeanQbeTest.T.Lk3cFullKernelX64AdS4
