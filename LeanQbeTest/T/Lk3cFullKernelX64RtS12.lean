/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbeTest.T.Lk3cFullKernelX64RtPlan
import LeanQbe.T.Examples.LeanKernel.FullKernelElf

/-! X64 `Rt` kernel-check shard `12/16` (`27` fns). -/

set_option autoImplicit false

public section

namespace LeanQbeTest.T.Lk3cFullKernelX64RtS12

open LeanQbe.T LeanQbe.T.Amd64 LeanQbe.T.Examples.LeanKernel.FullKernelElf
open LeanQbeTest.T.Lk3cFullKernelX64RtPlan

theorem lkFkRtX64_cm12 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext12 [] 0
      [lkFkRtX64Mat.fn.f12] [lkFkRtX64_h12] =
    .ok (lkFkRtX64_c12, [(lkFkRtX64Mat.fn.f12.name, lkFkRtX64_b12)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext12 [] 0
    lkFkRtX64Mat.fn.f12 lkFkRtX64Mat.flat.f12 rfl
    lkFkRtX64_h12 lkFkRtX64_c12 lkFkRtX64_b12 (by t_kernel_rfl)

theorem lkFkRtX64_cm28 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext28 [] 0
      [lkFkRtX64Mat.fn.f28] [lkFkRtX64_h28] =
    .ok (lkFkRtX64_c28, [(lkFkRtX64Mat.fn.f28.name, lkFkRtX64_b28)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext28 [] 0
    lkFkRtX64Mat.fn.f28 lkFkRtX64Mat.flat.f28 rfl
    lkFkRtX64_h28 lkFkRtX64_c28 lkFkRtX64_b28 (by t_kernel_rfl)

theorem lkFkRtX64_cm44 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext44 [] 0
      [lkFkRtX64Mat.fn.f44] [lkFkRtX64_h44] =
    .ok (lkFkRtX64_c44, [(lkFkRtX64Mat.fn.f44.name, lkFkRtX64_b44)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext44 [] 0
    lkFkRtX64Mat.fn.f44 lkFkRtX64Mat.flat.f44 rfl
    lkFkRtX64_h44 lkFkRtX64_c44 lkFkRtX64_b44 (by t_kernel_rfl)

theorem lkFkRtX64_cm60 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext60 [] 0
      [lkFkRtX64Mat.fn.f60] [lkFkRtX64_h60] =
    .ok (lkFkRtX64_c60, [(lkFkRtX64Mat.fn.f60.name, lkFkRtX64_b60)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext60 [] 0
    lkFkRtX64Mat.fn.f60 lkFkRtX64Mat.flat.f60 rfl
    lkFkRtX64_h60 lkFkRtX64_c60 lkFkRtX64_b60 (by t_kernel_rfl)

theorem lkFkRtX64_cm76 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext76 [] 0
      [lkFkRtX64Mat.fn.f76] [lkFkRtX64_h76] =
    .ok (lkFkRtX64_c76, [(lkFkRtX64Mat.fn.f76.name, lkFkRtX64_b76)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext76 [] 0
    lkFkRtX64Mat.fn.f76 lkFkRtX64Mat.flat.f76 rfl
    lkFkRtX64_h76 lkFkRtX64_c76 lkFkRtX64_b76 (by t_kernel_rfl)

theorem lkFkRtX64_cm92 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext92 [] 0
      [lkFkRtX64Mat.fn.f92] [lkFkRtX64_h92] =
    .ok (lkFkRtX64_c92, [(lkFkRtX64Mat.fn.f92.name, lkFkRtX64_b92)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext92 [] 0
    lkFkRtX64Mat.fn.f92 lkFkRtX64Mat.flat.f92 rfl
    lkFkRtX64_h92 lkFkRtX64_c92 lkFkRtX64_b92 (by t_kernel_rfl)

theorem lkFkRtX64_cm108 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext108 [] 0
      [lkFkRtX64Mat.fn.f108] [lkFkRtX64_h108] =
    .ok (lkFkRtX64_c108, [(lkFkRtX64Mat.fn.f108.name, lkFkRtX64_b108)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext108 [] 0
    lkFkRtX64Mat.fn.f108 lkFkRtX64Mat.flat.f108 rfl
    lkFkRtX64_h108 lkFkRtX64_c108 lkFkRtX64_b108 (by t_kernel_rfl)

theorem lkFkRtX64_cm124 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext124 [] 0
      [lkFkRtX64Mat.fn.f124] [lkFkRtX64_h124] =
    .ok (lkFkRtX64_c124, [(lkFkRtX64Mat.fn.f124.name, lkFkRtX64_b124)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext124 [] 0
    lkFkRtX64Mat.fn.f124 lkFkRtX64Mat.flat.f124 rfl
    lkFkRtX64_h124 lkFkRtX64_c124 lkFkRtX64_b124 (by t_kernel_rfl)

theorem lkFkRtX64_cm140 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext140 [] 0
      [lkFkRtX64Mat.fn.f140] [lkFkRtX64_h140] =
    .ok (lkFkRtX64_c140, [(lkFkRtX64Mat.fn.f140.name, lkFkRtX64_b140)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext140 [] 0
    lkFkRtX64Mat.fn.f140 lkFkRtX64Mat.flat.f140 rfl
    lkFkRtX64_h140 lkFkRtX64_c140 lkFkRtX64_b140 (by t_kernel_rfl)

theorem lkFkRtX64_cm156 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext156 [] 0
      [lkFkRtX64Mat.fn.f156] [lkFkRtX64_h156] =
    .ok (lkFkRtX64_c156, [(lkFkRtX64Mat.fn.f156.name, lkFkRtX64_b156)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext156 [] 0
    lkFkRtX64Mat.fn.f156 lkFkRtX64Mat.flat.f156 rfl
    lkFkRtX64_h156 lkFkRtX64_c156 lkFkRtX64_b156 (by t_kernel_rfl)

theorem lkFkRtX64_cm172 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext172 [] 0
      [lkFkRtX64Mat.fn.f172] [lkFkRtX64_h172] =
    .ok (lkFkRtX64_c172, [(lkFkRtX64Mat.fn.f172.name, lkFkRtX64_b172)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext172 [] 0
    lkFkRtX64Mat.fn.f172 lkFkRtX64Mat.flat.f172 rfl
    lkFkRtX64_h172 lkFkRtX64_c172 lkFkRtX64_b172 (by t_kernel_rfl)

theorem lkFkRtX64_cm188 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext188 [] 0
      [lkFkRtX64Mat.fn.f188] [lkFkRtX64_h188] =
    .ok (lkFkRtX64_c188, [(lkFkRtX64Mat.fn.f188.name, lkFkRtX64_b188)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext188 [] 0
    lkFkRtX64Mat.fn.f188 lkFkRtX64Mat.flat.f188 rfl
    lkFkRtX64_h188 lkFkRtX64_c188 lkFkRtX64_b188 (by t_kernel_rfl)

theorem lkFkRtX64_cm204 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext204 [] 0
      [lkFkRtX64Mat.fn.f204] [lkFkRtX64_h204] =
    .ok (lkFkRtX64_c204, [(lkFkRtX64Mat.fn.f204.name, lkFkRtX64_b204)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext204 [] 0
    lkFkRtX64Mat.fn.f204 lkFkRtX64Mat.flat.f204 rfl
    lkFkRtX64_h204 lkFkRtX64_c204 lkFkRtX64_b204 (by t_kernel_rfl)

theorem lkFkRtX64_cm220 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext220 [] 0
      [lkFkRtX64Mat.fn.f220] [lkFkRtX64_h220] =
    .ok (lkFkRtX64_c220, [(lkFkRtX64Mat.fn.f220.name, lkFkRtX64_b220)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext220 [] 0
    lkFkRtX64Mat.fn.f220 lkFkRtX64Mat.flat.f220 rfl
    lkFkRtX64_h220 lkFkRtX64_c220 lkFkRtX64_b220 (by t_kernel_rfl)

theorem lkFkRtX64_cm236 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext236 [] 0
      [lkFkRtX64Mat.fn.f236] [lkFkRtX64_h236] =
    .ok (lkFkRtX64_c236, [(lkFkRtX64Mat.fn.f236.name, lkFkRtX64_b236)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext236 [] 0
    lkFkRtX64Mat.fn.f236 lkFkRtX64Mat.flat.f236 rfl
    lkFkRtX64_h236 lkFkRtX64_c236 lkFkRtX64_b236 (by t_kernel_rfl)

theorem lkFkRtX64_cm252 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext252 [] 0
      [lkFkRtX64Mat.fn.f252] [lkFkRtX64_h252] =
    .ok (lkFkRtX64_c252, [(lkFkRtX64Mat.fn.f252.name, lkFkRtX64_b252)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext252 [] 0
    lkFkRtX64Mat.fn.f252 lkFkRtX64Mat.flat.f252 rfl
    lkFkRtX64_h252 lkFkRtX64_c252 lkFkRtX64_b252 (by t_kernel_rfl)

theorem lkFkRtX64_cm268 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext268 [] 0
      [lkFkRtX64Mat.fn.f268] [lkFkRtX64_h268] =
    .ok (lkFkRtX64_c268, [(lkFkRtX64Mat.fn.f268.name, lkFkRtX64_b268)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext268 [] 0
    lkFkRtX64Mat.fn.f268 lkFkRtX64Mat.flat.f268 rfl
    lkFkRtX64_h268 lkFkRtX64_c268 lkFkRtX64_b268 (by t_kernel_rfl)

theorem lkFkRtX64_cm284 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext284 [] 0
      [lkFkRtX64Mat.fn.f284] [lkFkRtX64_h284] =
    .ok (lkFkRtX64_c284, [(lkFkRtX64Mat.fn.f284.name, lkFkRtX64_b284)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext284 [] 0
    lkFkRtX64Mat.fn.f284 lkFkRtX64Mat.flat.f284 rfl
    lkFkRtX64_h284 lkFkRtX64_c284 lkFkRtX64_b284 (by t_kernel_rfl)

theorem lkFkRtX64_cm300 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext300 [] 0
      [lkFkRtX64Mat.fn.f300] [lkFkRtX64_h300] =
    .ok (lkFkRtX64_c300, [(lkFkRtX64Mat.fn.f300.name, lkFkRtX64_b300)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext300 [] 0
    lkFkRtX64Mat.fn.f300 lkFkRtX64Mat.flat.f300 rfl
    lkFkRtX64_h300 lkFkRtX64_c300 lkFkRtX64_b300 (by t_kernel_rfl)

theorem lkFkRtX64_cm316 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext316 [] 0
      [lkFkRtX64Mat.fn.f316] [lkFkRtX64_h316] =
    .ok (lkFkRtX64_c316, [(lkFkRtX64Mat.fn.f316.name, lkFkRtX64_b316)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext316 [] 0
    lkFkRtX64Mat.fn.f316 lkFkRtX64Mat.flat.f316 rfl
    lkFkRtX64_h316 lkFkRtX64_c316 lkFkRtX64_b316 (by t_kernel_rfl)

theorem lkFkRtX64_cm332 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext332 [] 0
      [lkFkRtX64Mat.fn.f332] [lkFkRtX64_h332] =
    .ok (lkFkRtX64_c332, [(lkFkRtX64Mat.fn.f332.name, lkFkRtX64_b332)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext332 [] 0
    lkFkRtX64Mat.fn.f332 lkFkRtX64Mat.flat.f332 rfl
    lkFkRtX64_h332 lkFkRtX64_c332 lkFkRtX64_b332 (by t_kernel_rfl)

theorem lkFkRtX64_cm348 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext348 [] 0
      [lkFkRtX64Mat.fn.f348] [lkFkRtX64_h348] =
    .ok (lkFkRtX64_c348, [(lkFkRtX64Mat.fn.f348.name, lkFkRtX64_b348)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext348 [] 0
    lkFkRtX64Mat.fn.f348 lkFkRtX64Mat.flat.f348 rfl
    lkFkRtX64_h348 lkFkRtX64_c348 lkFkRtX64_b348 (by t_kernel_rfl)

theorem lkFkRtX64_cm364 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext364 [] 0
      [lkFkRtX64Mat.fn.f364] [lkFkRtX64_h364] =
    .ok (lkFkRtX64_c364, [(lkFkRtX64Mat.fn.f364.name, lkFkRtX64_b364)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext364 [] 0
    lkFkRtX64Mat.fn.f364 lkFkRtX64Mat.flat.f364 rfl
    lkFkRtX64_h364 lkFkRtX64_c364 lkFkRtX64_b364 (by t_kernel_rfl)

theorem lkFkRtX64_cm380 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext380 [] 0
      [lkFkRtX64Mat.fn.f380] [lkFkRtX64_h380] =
    .ok (lkFkRtX64_c380, [(lkFkRtX64Mat.fn.f380.name, lkFkRtX64_b380)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext380 [] 0
    lkFkRtX64Mat.fn.f380 lkFkRtX64Mat.flat.f380 rfl
    lkFkRtX64_h380 lkFkRtX64_c380 lkFkRtX64_b380 (by t_kernel_rfl)

theorem lkFkRtX64_cm396 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext396 [] 0
      [lkFkRtX64Mat.fn.f396] [lkFkRtX64_h396] =
    .ok (lkFkRtX64_c396, [(lkFkRtX64Mat.fn.f396.name, lkFkRtX64_b396)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext396 [] 0
    lkFkRtX64Mat.fn.f396 lkFkRtX64Mat.flat.f396 rfl
    lkFkRtX64_h396 lkFkRtX64_c396 lkFkRtX64_b396 (by t_kernel_rfl)

theorem lkFkRtX64_cm412 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext412 [] 0
      [lkFkRtX64Mat.fn.f412] [lkFkRtX64_h412] =
    .ok (lkFkRtX64_c412, [(lkFkRtX64Mat.fn.f412.name, lkFkRtX64_b412)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext412 [] 0
    lkFkRtX64Mat.fn.f412 lkFkRtX64Mat.flat.f412 rfl
    lkFkRtX64_h412 lkFkRtX64_c412 lkFkRtX64_b412 (by t_kernel_rfl)

theorem lkFkRtX64_cm428 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext428 [] 0
      [lkFkRtX64Mat.fn.f428] [lkFkRtX64_h428] =
    .ok (lkFkRtX64_c428, [(lkFkRtX64Mat.fn.f428.name, lkFkRtX64_b428)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext428 [] 0
    lkFkRtX64Mat.fn.f428 lkFkRtX64Mat.flat.f428 rfl
    lkFkRtX64_h428 lkFkRtX64_c428 lkFkRtX64_b428 (by t_kernel_rfl)

end LeanQbeTest.T.Lk3cFullKernelX64RtS12
