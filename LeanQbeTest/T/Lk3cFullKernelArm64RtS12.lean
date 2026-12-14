/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbeTest.T.Lk3cFullKernelArm64RtPlan
import LeanQbe.T.Examples.LeanKernel.FullKernelElf

/-! Arm64 `Rt` kernel-check shard `12/16` (`27` fns). -/

set_option autoImplicit false

public section

namespace LeanQbeTest.T.Lk3cFullKernelArm64RtS12

open LeanQbe.T LeanQbe.T.Arm64 LeanQbe.T.Examples.LeanKernel.FullKernelElf
open LeanQbeTest.T.Lk3cFullKernelArm64RtPlan

theorem lkFkRtArm64_cm12 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext12 [] 0
      [lkFkRtArm64Mat.fn.f12] [lkFkRtArm64_h12] =
    .ok (lkFkRtArm64_c12, [(lkFkRtArm64Mat.fn.f12.name, lkFkRtArm64_b12)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext12 [] 0
    lkFkRtArm64Mat.fn.f12 lkFkRtArm64Mat.flat.f12 rfl
    lkFkRtArm64_h12 lkFkRtArm64_c12 lkFkRtArm64_b12 (by t_kernel_rfl)

theorem lkFkRtArm64_cm28 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext28 [] 0
      [lkFkRtArm64Mat.fn.f28] [lkFkRtArm64_h28] =
    .ok (lkFkRtArm64_c28, [(lkFkRtArm64Mat.fn.f28.name, lkFkRtArm64_b28)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext28 [] 0
    lkFkRtArm64Mat.fn.f28 lkFkRtArm64Mat.flat.f28 rfl
    lkFkRtArm64_h28 lkFkRtArm64_c28 lkFkRtArm64_b28 (by t_kernel_rfl)

theorem lkFkRtArm64_cm44 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext44 [] 0
      [lkFkRtArm64Mat.fn.f44] [lkFkRtArm64_h44] =
    .ok (lkFkRtArm64_c44, [(lkFkRtArm64Mat.fn.f44.name, lkFkRtArm64_b44)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext44 [] 0
    lkFkRtArm64Mat.fn.f44 lkFkRtArm64Mat.flat.f44 rfl
    lkFkRtArm64_h44 lkFkRtArm64_c44 lkFkRtArm64_b44 (by t_kernel_rfl)

theorem lkFkRtArm64_cm60 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext60 [] 0
      [lkFkRtArm64Mat.fn.f60] [lkFkRtArm64_h60] =
    .ok (lkFkRtArm64_c60, [(lkFkRtArm64Mat.fn.f60.name, lkFkRtArm64_b60)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext60 [] 0
    lkFkRtArm64Mat.fn.f60 lkFkRtArm64Mat.flat.f60 rfl
    lkFkRtArm64_h60 lkFkRtArm64_c60 lkFkRtArm64_b60 (by t_kernel_rfl)

theorem lkFkRtArm64_cm76 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext76 [] 0
      [lkFkRtArm64Mat.fn.f76] [lkFkRtArm64_h76] =
    .ok (lkFkRtArm64_c76, [(lkFkRtArm64Mat.fn.f76.name, lkFkRtArm64_b76)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext76 [] 0
    lkFkRtArm64Mat.fn.f76 lkFkRtArm64Mat.flat.f76 rfl
    lkFkRtArm64_h76 lkFkRtArm64_c76 lkFkRtArm64_b76 (by t_kernel_rfl)

theorem lkFkRtArm64_cm92 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext92 [] 0
      [lkFkRtArm64Mat.fn.f92] [lkFkRtArm64_h92] =
    .ok (lkFkRtArm64_c92, [(lkFkRtArm64Mat.fn.f92.name, lkFkRtArm64_b92)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext92 [] 0
    lkFkRtArm64Mat.fn.f92 lkFkRtArm64Mat.flat.f92 rfl
    lkFkRtArm64_h92 lkFkRtArm64_c92 lkFkRtArm64_b92 (by t_kernel_rfl)

theorem lkFkRtArm64_cm108 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext108 [] 0
      [lkFkRtArm64Mat.fn.f108] [lkFkRtArm64_h108] =
    .ok (lkFkRtArm64_c108, [(lkFkRtArm64Mat.fn.f108.name, lkFkRtArm64_b108)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext108 [] 0
    lkFkRtArm64Mat.fn.f108 lkFkRtArm64Mat.flat.f108 rfl
    lkFkRtArm64_h108 lkFkRtArm64_c108 lkFkRtArm64_b108 (by t_kernel_rfl)

theorem lkFkRtArm64_cm124 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext124 [] 0
      [lkFkRtArm64Mat.fn.f124] [lkFkRtArm64_h124] =
    .ok (lkFkRtArm64_c124, [(lkFkRtArm64Mat.fn.f124.name, lkFkRtArm64_b124)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext124 [] 0
    lkFkRtArm64Mat.fn.f124 lkFkRtArm64Mat.flat.f124 rfl
    lkFkRtArm64_h124 lkFkRtArm64_c124 lkFkRtArm64_b124 (by t_kernel_rfl)

theorem lkFkRtArm64_cm140 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext140 [] 0
      [lkFkRtArm64Mat.fn.f140] [lkFkRtArm64_h140] =
    .ok (lkFkRtArm64_c140, [(lkFkRtArm64Mat.fn.f140.name, lkFkRtArm64_b140)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext140 [] 0
    lkFkRtArm64Mat.fn.f140 lkFkRtArm64Mat.flat.f140 rfl
    lkFkRtArm64_h140 lkFkRtArm64_c140 lkFkRtArm64_b140 (by t_kernel_rfl)

theorem lkFkRtArm64_cm156 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext156 [] 0
      [lkFkRtArm64Mat.fn.f156] [lkFkRtArm64_h156] =
    .ok (lkFkRtArm64_c156, [(lkFkRtArm64Mat.fn.f156.name, lkFkRtArm64_b156)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext156 [] 0
    lkFkRtArm64Mat.fn.f156 lkFkRtArm64Mat.flat.f156 rfl
    lkFkRtArm64_h156 lkFkRtArm64_c156 lkFkRtArm64_b156 (by t_kernel_rfl)

theorem lkFkRtArm64_cm172 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext172 [] 0
      [lkFkRtArm64Mat.fn.f172] [lkFkRtArm64_h172] =
    .ok (lkFkRtArm64_c172, [(lkFkRtArm64Mat.fn.f172.name, lkFkRtArm64_b172)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext172 [] 0
    lkFkRtArm64Mat.fn.f172 lkFkRtArm64Mat.flat.f172 rfl
    lkFkRtArm64_h172 lkFkRtArm64_c172 lkFkRtArm64_b172 (by t_kernel_rfl)

theorem lkFkRtArm64_cm188 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext188 [] 0
      [lkFkRtArm64Mat.fn.f188] [lkFkRtArm64_h188] =
    .ok (lkFkRtArm64_c188, [(lkFkRtArm64Mat.fn.f188.name, lkFkRtArm64_b188)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext188 [] 0
    lkFkRtArm64Mat.fn.f188 lkFkRtArm64Mat.flat.f188 rfl
    lkFkRtArm64_h188 lkFkRtArm64_c188 lkFkRtArm64_b188 (by t_kernel_rfl)

theorem lkFkRtArm64_cm204 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext204 [] 0
      [lkFkRtArm64Mat.fn.f204] [lkFkRtArm64_h204] =
    .ok (lkFkRtArm64_c204, [(lkFkRtArm64Mat.fn.f204.name, lkFkRtArm64_b204)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext204 [] 0
    lkFkRtArm64Mat.fn.f204 lkFkRtArm64Mat.flat.f204 rfl
    lkFkRtArm64_h204 lkFkRtArm64_c204 lkFkRtArm64_b204 (by t_kernel_rfl)

theorem lkFkRtArm64_cm220 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext220 [] 0
      [lkFkRtArm64Mat.fn.f220] [lkFkRtArm64_h220] =
    .ok (lkFkRtArm64_c220, [(lkFkRtArm64Mat.fn.f220.name, lkFkRtArm64_b220)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext220 [] 0
    lkFkRtArm64Mat.fn.f220 lkFkRtArm64Mat.flat.f220 rfl
    lkFkRtArm64_h220 lkFkRtArm64_c220 lkFkRtArm64_b220 (by t_kernel_rfl)

theorem lkFkRtArm64_cm236 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext236 [] 0
      [lkFkRtArm64Mat.fn.f236] [lkFkRtArm64_h236] =
    .ok (lkFkRtArm64_c236, [(lkFkRtArm64Mat.fn.f236.name, lkFkRtArm64_b236)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext236 [] 0
    lkFkRtArm64Mat.fn.f236 lkFkRtArm64Mat.flat.f236 rfl
    lkFkRtArm64_h236 lkFkRtArm64_c236 lkFkRtArm64_b236 (by t_kernel_rfl)

theorem lkFkRtArm64_cm252 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext252 [] 0
      [lkFkRtArm64Mat.fn.f252] [lkFkRtArm64_h252] =
    .ok (lkFkRtArm64_c252, [(lkFkRtArm64Mat.fn.f252.name, lkFkRtArm64_b252)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext252 [] 0
    lkFkRtArm64Mat.fn.f252 lkFkRtArm64Mat.flat.f252 rfl
    lkFkRtArm64_h252 lkFkRtArm64_c252 lkFkRtArm64_b252 (by t_kernel_rfl)

theorem lkFkRtArm64_cm268 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext268 [] 0
      [lkFkRtArm64Mat.fn.f268] [lkFkRtArm64_h268] =
    .ok (lkFkRtArm64_c268, [(lkFkRtArm64Mat.fn.f268.name, lkFkRtArm64_b268)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext268 [] 0
    lkFkRtArm64Mat.fn.f268 lkFkRtArm64Mat.flat.f268 rfl
    lkFkRtArm64_h268 lkFkRtArm64_c268 lkFkRtArm64_b268 (by t_kernel_rfl)

theorem lkFkRtArm64_cm284 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext284 [] 0
      [lkFkRtArm64Mat.fn.f284] [lkFkRtArm64_h284] =
    .ok (lkFkRtArm64_c284, [(lkFkRtArm64Mat.fn.f284.name, lkFkRtArm64_b284)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext284 [] 0
    lkFkRtArm64Mat.fn.f284 lkFkRtArm64Mat.flat.f284 rfl
    lkFkRtArm64_h284 lkFkRtArm64_c284 lkFkRtArm64_b284 (by t_kernel_rfl)

theorem lkFkRtArm64_cm300 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext300 [] 0
      [lkFkRtArm64Mat.fn.f300] [lkFkRtArm64_h300] =
    .ok (lkFkRtArm64_c300, [(lkFkRtArm64Mat.fn.f300.name, lkFkRtArm64_b300)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext300 [] 0
    lkFkRtArm64Mat.fn.f300 lkFkRtArm64Mat.flat.f300 rfl
    lkFkRtArm64_h300 lkFkRtArm64_c300 lkFkRtArm64_b300 (by t_kernel_rfl)

theorem lkFkRtArm64_cm316 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext316 [] 0
      [lkFkRtArm64Mat.fn.f316] [lkFkRtArm64_h316] =
    .ok (lkFkRtArm64_c316, [(lkFkRtArm64Mat.fn.f316.name, lkFkRtArm64_b316)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext316 [] 0
    lkFkRtArm64Mat.fn.f316 lkFkRtArm64Mat.flat.f316 rfl
    lkFkRtArm64_h316 lkFkRtArm64_c316 lkFkRtArm64_b316 (by t_kernel_rfl)

theorem lkFkRtArm64_cm332 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext332 [] 0
      [lkFkRtArm64Mat.fn.f332] [lkFkRtArm64_h332] =
    .ok (lkFkRtArm64_c332, [(lkFkRtArm64Mat.fn.f332.name, lkFkRtArm64_b332)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext332 [] 0
    lkFkRtArm64Mat.fn.f332 lkFkRtArm64Mat.flat.f332 rfl
    lkFkRtArm64_h332 lkFkRtArm64_c332 lkFkRtArm64_b332 (by t_kernel_rfl)

theorem lkFkRtArm64_cm348 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext348 [] 0
      [lkFkRtArm64Mat.fn.f348] [lkFkRtArm64_h348] =
    .ok (lkFkRtArm64_c348, [(lkFkRtArm64Mat.fn.f348.name, lkFkRtArm64_b348)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext348 [] 0
    lkFkRtArm64Mat.fn.f348 lkFkRtArm64Mat.flat.f348 rfl
    lkFkRtArm64_h348 lkFkRtArm64_c348 lkFkRtArm64_b348 (by t_kernel_rfl)

theorem lkFkRtArm64_cm364 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext364 [] 0
      [lkFkRtArm64Mat.fn.f364] [lkFkRtArm64_h364] =
    .ok (lkFkRtArm64_c364, [(lkFkRtArm64Mat.fn.f364.name, lkFkRtArm64_b364)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext364 [] 0
    lkFkRtArm64Mat.fn.f364 lkFkRtArm64Mat.flat.f364 rfl
    lkFkRtArm64_h364 lkFkRtArm64_c364 lkFkRtArm64_b364 (by t_kernel_rfl)

theorem lkFkRtArm64_cm380 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext380 [] 0
      [lkFkRtArm64Mat.fn.f380] [lkFkRtArm64_h380] =
    .ok (lkFkRtArm64_c380, [(lkFkRtArm64Mat.fn.f380.name, lkFkRtArm64_b380)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext380 [] 0
    lkFkRtArm64Mat.fn.f380 lkFkRtArm64Mat.flat.f380 rfl
    lkFkRtArm64_h380 lkFkRtArm64_c380 lkFkRtArm64_b380 (by t_kernel_rfl)

theorem lkFkRtArm64_cm396 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext396 [] 0
      [lkFkRtArm64Mat.fn.f396] [lkFkRtArm64_h396] =
    .ok (lkFkRtArm64_c396, [(lkFkRtArm64Mat.fn.f396.name, lkFkRtArm64_b396)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext396 [] 0
    lkFkRtArm64Mat.fn.f396 lkFkRtArm64Mat.flat.f396 rfl
    lkFkRtArm64_h396 lkFkRtArm64_c396 lkFkRtArm64_b396 (by t_kernel_rfl)

theorem lkFkRtArm64_cm412 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext412 [] 0
      [lkFkRtArm64Mat.fn.f412] [lkFkRtArm64_h412] =
    .ok (lkFkRtArm64_c412, [(lkFkRtArm64Mat.fn.f412.name, lkFkRtArm64_b412)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext412 [] 0
    lkFkRtArm64Mat.fn.f412 lkFkRtArm64Mat.flat.f412 rfl
    lkFkRtArm64_h412 lkFkRtArm64_c412 lkFkRtArm64_b412 (by t_kernel_rfl)

theorem lkFkRtArm64_cm428 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext428 [] 0
      [lkFkRtArm64Mat.fn.f428] [lkFkRtArm64_h428] =
    .ok (lkFkRtArm64_c428, [(lkFkRtArm64Mat.fn.f428.name, lkFkRtArm64_b428)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext428 [] 0
    lkFkRtArm64Mat.fn.f428 lkFkRtArm64Mat.flat.f428 rfl
    lkFkRtArm64_h428 lkFkRtArm64_c428 lkFkRtArm64_b428 (by t_kernel_rfl)

end LeanQbeTest.T.Lk3cFullKernelArm64RtS12
