/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbeTest.T.Lk3cFullKernelArm64RtPlan
import LeanQbe.T.Examples.LeanKernel.FullKernelElf

/-! Arm64 `Rt` kernel-check shard `11/16` (`27` fns). -/

set_option autoImplicit false

public section

namespace LeanQbeTest.T.Lk3cFullKernelArm64RtS11

open LeanQbe.T LeanQbe.T.Arm64 LeanQbe.T.Examples.LeanKernel.FullKernelElf
open LeanQbeTest.T.Lk3cFullKernelArm64RtPlan

theorem lkFkRtArm64_cm11 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext11 [] 0
      [lkFkRtArm64Mat.fn.f11] [lkFkRtArm64_h11] =
    .ok (lkFkRtArm64_c11, [(lkFkRtArm64Mat.fn.f11.name, lkFkRtArm64_b11)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext11 [] 0
    lkFkRtArm64Mat.fn.f11 lkFkRtArm64Mat.flat.f11 rfl
    lkFkRtArm64_h11 lkFkRtArm64_c11 lkFkRtArm64_b11 (by t_kernel_rfl)

theorem lkFkRtArm64_cm27 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext27 [] 0
      [lkFkRtArm64Mat.fn.f27] [lkFkRtArm64_h27] =
    .ok (lkFkRtArm64_c27, [(lkFkRtArm64Mat.fn.f27.name, lkFkRtArm64_b27)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext27 [] 0
    lkFkRtArm64Mat.fn.f27 lkFkRtArm64Mat.flat.f27 rfl
    lkFkRtArm64_h27 lkFkRtArm64_c27 lkFkRtArm64_b27 (by t_kernel_rfl)

theorem lkFkRtArm64_cm43 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext43 [] 0
      [lkFkRtArm64Mat.fn.f43] [lkFkRtArm64_h43] =
    .ok (lkFkRtArm64_c43, [(lkFkRtArm64Mat.fn.f43.name, lkFkRtArm64_b43)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext43 [] 0
    lkFkRtArm64Mat.fn.f43 lkFkRtArm64Mat.flat.f43 rfl
    lkFkRtArm64_h43 lkFkRtArm64_c43 lkFkRtArm64_b43 (by t_kernel_rfl)

theorem lkFkRtArm64_cm59 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext59 [] 0
      [lkFkRtArm64Mat.fn.f59] [lkFkRtArm64_h59] =
    .ok (lkFkRtArm64_c59, [(lkFkRtArm64Mat.fn.f59.name, lkFkRtArm64_b59)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext59 [] 0
    lkFkRtArm64Mat.fn.f59 lkFkRtArm64Mat.flat.f59 rfl
    lkFkRtArm64_h59 lkFkRtArm64_c59 lkFkRtArm64_b59 (by t_kernel_rfl)

theorem lkFkRtArm64_cm75 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext75 [] 0
      [lkFkRtArm64Mat.fn.f75] [lkFkRtArm64_h75] =
    .ok (lkFkRtArm64_c75, [(lkFkRtArm64Mat.fn.f75.name, lkFkRtArm64_b75)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext75 [] 0
    lkFkRtArm64Mat.fn.f75 lkFkRtArm64Mat.flat.f75 rfl
    lkFkRtArm64_h75 lkFkRtArm64_c75 lkFkRtArm64_b75 (by t_kernel_rfl)

theorem lkFkRtArm64_cm91 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext91 [] 0
      [lkFkRtArm64Mat.fn.f91] [lkFkRtArm64_h91] =
    .ok (lkFkRtArm64_c91, [(lkFkRtArm64Mat.fn.f91.name, lkFkRtArm64_b91)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext91 [] 0
    lkFkRtArm64Mat.fn.f91 lkFkRtArm64Mat.flat.f91 rfl
    lkFkRtArm64_h91 lkFkRtArm64_c91 lkFkRtArm64_b91 (by t_kernel_rfl)

theorem lkFkRtArm64_cm107 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext107 [] 0
      [lkFkRtArm64Mat.fn.f107] [lkFkRtArm64_h107] =
    .ok (lkFkRtArm64_c107, [(lkFkRtArm64Mat.fn.f107.name, lkFkRtArm64_b107)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext107 [] 0
    lkFkRtArm64Mat.fn.f107 lkFkRtArm64Mat.flat.f107 rfl
    lkFkRtArm64_h107 lkFkRtArm64_c107 lkFkRtArm64_b107 (by t_kernel_rfl)

theorem lkFkRtArm64_cm123 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext123 [] 0
      [lkFkRtArm64Mat.fn.f123] [lkFkRtArm64_h123] =
    .ok (lkFkRtArm64_c123, [(lkFkRtArm64Mat.fn.f123.name, lkFkRtArm64_b123)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext123 [] 0
    lkFkRtArm64Mat.fn.f123 lkFkRtArm64Mat.flat.f123 rfl
    lkFkRtArm64_h123 lkFkRtArm64_c123 lkFkRtArm64_b123 (by t_kernel_rfl)

theorem lkFkRtArm64_cm139 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext139 [] 0
      [lkFkRtArm64Mat.fn.f139] [lkFkRtArm64_h139] =
    .ok (lkFkRtArm64_c139, [(lkFkRtArm64Mat.fn.f139.name, lkFkRtArm64_b139)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext139 [] 0
    lkFkRtArm64Mat.fn.f139 lkFkRtArm64Mat.flat.f139 rfl
    lkFkRtArm64_h139 lkFkRtArm64_c139 lkFkRtArm64_b139 (by t_kernel_rfl)

theorem lkFkRtArm64_cm155 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext155 [] 0
      [lkFkRtArm64Mat.fn.f155] [lkFkRtArm64_h155] =
    .ok (lkFkRtArm64_c155, [(lkFkRtArm64Mat.fn.f155.name, lkFkRtArm64_b155)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext155 [] 0
    lkFkRtArm64Mat.fn.f155 lkFkRtArm64Mat.flat.f155 rfl
    lkFkRtArm64_h155 lkFkRtArm64_c155 lkFkRtArm64_b155 (by t_kernel_rfl)

theorem lkFkRtArm64_cm171 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext171 [] 0
      [lkFkRtArm64Mat.fn.f171] [lkFkRtArm64_h171] =
    .ok (lkFkRtArm64_c171, [(lkFkRtArm64Mat.fn.f171.name, lkFkRtArm64_b171)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext171 [] 0
    lkFkRtArm64Mat.fn.f171 lkFkRtArm64Mat.flat.f171 rfl
    lkFkRtArm64_h171 lkFkRtArm64_c171 lkFkRtArm64_b171 (by t_kernel_rfl)

theorem lkFkRtArm64_cm187 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext187 [] 0
      [lkFkRtArm64Mat.fn.f187] [lkFkRtArm64_h187] =
    .ok (lkFkRtArm64_c187, [(lkFkRtArm64Mat.fn.f187.name, lkFkRtArm64_b187)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext187 [] 0
    lkFkRtArm64Mat.fn.f187 lkFkRtArm64Mat.flat.f187 rfl
    lkFkRtArm64_h187 lkFkRtArm64_c187 lkFkRtArm64_b187 (by t_kernel_rfl)

theorem lkFkRtArm64_cm203 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext203 [] 0
      [lkFkRtArm64Mat.fn.f203] [lkFkRtArm64_h203] =
    .ok (lkFkRtArm64_c203, [(lkFkRtArm64Mat.fn.f203.name, lkFkRtArm64_b203)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext203 [] 0
    lkFkRtArm64Mat.fn.f203 lkFkRtArm64Mat.flat.f203 rfl
    lkFkRtArm64_h203 lkFkRtArm64_c203 lkFkRtArm64_b203 (by t_kernel_rfl)

theorem lkFkRtArm64_cm219 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext219 [] 0
      [lkFkRtArm64Mat.fn.f219] [lkFkRtArm64_h219] =
    .ok (lkFkRtArm64_c219, [(lkFkRtArm64Mat.fn.f219.name, lkFkRtArm64_b219)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext219 [] 0
    lkFkRtArm64Mat.fn.f219 lkFkRtArm64Mat.flat.f219 rfl
    lkFkRtArm64_h219 lkFkRtArm64_c219 lkFkRtArm64_b219 (by t_kernel_rfl)

theorem lkFkRtArm64_cm235 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext235 [] 0
      [lkFkRtArm64Mat.fn.f235] [lkFkRtArm64_h235] =
    .ok (lkFkRtArm64_c235, [(lkFkRtArm64Mat.fn.f235.name, lkFkRtArm64_b235)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext235 [] 0
    lkFkRtArm64Mat.fn.f235 lkFkRtArm64Mat.flat.f235 rfl
    lkFkRtArm64_h235 lkFkRtArm64_c235 lkFkRtArm64_b235 (by t_kernel_rfl)

theorem lkFkRtArm64_cm251 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext251 [] 0
      [lkFkRtArm64Mat.fn.f251] [lkFkRtArm64_h251] =
    .ok (lkFkRtArm64_c251, [(lkFkRtArm64Mat.fn.f251.name, lkFkRtArm64_b251)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext251 [] 0
    lkFkRtArm64Mat.fn.f251 lkFkRtArm64Mat.flat.f251 rfl
    lkFkRtArm64_h251 lkFkRtArm64_c251 lkFkRtArm64_b251 (by t_kernel_rfl)

theorem lkFkRtArm64_cm267 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext267 [] 0
      [lkFkRtArm64Mat.fn.f267] [lkFkRtArm64_h267] =
    .ok (lkFkRtArm64_c267, [(lkFkRtArm64Mat.fn.f267.name, lkFkRtArm64_b267)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext267 [] 0
    lkFkRtArm64Mat.fn.f267 lkFkRtArm64Mat.flat.f267 rfl
    lkFkRtArm64_h267 lkFkRtArm64_c267 lkFkRtArm64_b267 (by t_kernel_rfl)

theorem lkFkRtArm64_cm283 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext283 [] 0
      [lkFkRtArm64Mat.fn.f283] [lkFkRtArm64_h283] =
    .ok (lkFkRtArm64_c283, [(lkFkRtArm64Mat.fn.f283.name, lkFkRtArm64_b283)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext283 [] 0
    lkFkRtArm64Mat.fn.f283 lkFkRtArm64Mat.flat.f283 rfl
    lkFkRtArm64_h283 lkFkRtArm64_c283 lkFkRtArm64_b283 (by t_kernel_rfl)

theorem lkFkRtArm64_cm299 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext299 [] 0
      [lkFkRtArm64Mat.fn.f299] [lkFkRtArm64_h299] =
    .ok (lkFkRtArm64_c299, [(lkFkRtArm64Mat.fn.f299.name, lkFkRtArm64_b299)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext299 [] 0
    lkFkRtArm64Mat.fn.f299 lkFkRtArm64Mat.flat.f299 rfl
    lkFkRtArm64_h299 lkFkRtArm64_c299 lkFkRtArm64_b299 (by t_kernel_rfl)

theorem lkFkRtArm64_cm315 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext315 [] 0
      [lkFkRtArm64Mat.fn.f315] [lkFkRtArm64_h315] =
    .ok (lkFkRtArm64_c315, [(lkFkRtArm64Mat.fn.f315.name, lkFkRtArm64_b315)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext315 [] 0
    lkFkRtArm64Mat.fn.f315 lkFkRtArm64Mat.flat.f315 rfl
    lkFkRtArm64_h315 lkFkRtArm64_c315 lkFkRtArm64_b315 (by t_kernel_rfl)

theorem lkFkRtArm64_cm331 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext331 [] 0
      [lkFkRtArm64Mat.fn.f331] [lkFkRtArm64_h331] =
    .ok (lkFkRtArm64_c331, [(lkFkRtArm64Mat.fn.f331.name, lkFkRtArm64_b331)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext331 [] 0
    lkFkRtArm64Mat.fn.f331 lkFkRtArm64Mat.flat.f331 rfl
    lkFkRtArm64_h331 lkFkRtArm64_c331 lkFkRtArm64_b331 (by t_kernel_rfl)

theorem lkFkRtArm64_cm347 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext347 [] 0
      [lkFkRtArm64Mat.fn.f347] [lkFkRtArm64_h347] =
    .ok (lkFkRtArm64_c347, [(lkFkRtArm64Mat.fn.f347.name, lkFkRtArm64_b347)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext347 [] 0
    lkFkRtArm64Mat.fn.f347 lkFkRtArm64Mat.flat.f347 rfl
    lkFkRtArm64_h347 lkFkRtArm64_c347 lkFkRtArm64_b347 (by t_kernel_rfl)

theorem lkFkRtArm64_cm363 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext363 [] 0
      [lkFkRtArm64Mat.fn.f363] [lkFkRtArm64_h363] =
    .ok (lkFkRtArm64_c363, [(lkFkRtArm64Mat.fn.f363.name, lkFkRtArm64_b363)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext363 [] 0
    lkFkRtArm64Mat.fn.f363 lkFkRtArm64Mat.flat.f363 rfl
    lkFkRtArm64_h363 lkFkRtArm64_c363 lkFkRtArm64_b363 (by t_kernel_rfl)

theorem lkFkRtArm64_cm379 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext379 [] 0
      [lkFkRtArm64Mat.fn.f379] [lkFkRtArm64_h379] =
    .ok (lkFkRtArm64_c379, [(lkFkRtArm64Mat.fn.f379.name, lkFkRtArm64_b379)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext379 [] 0
    lkFkRtArm64Mat.fn.f379 lkFkRtArm64Mat.flat.f379 rfl
    lkFkRtArm64_h379 lkFkRtArm64_c379 lkFkRtArm64_b379 (by t_kernel_rfl)

theorem lkFkRtArm64_cm395 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext395 [] 0
      [lkFkRtArm64Mat.fn.f395] [lkFkRtArm64_h395] =
    .ok (lkFkRtArm64_c395, [(lkFkRtArm64Mat.fn.f395.name, lkFkRtArm64_b395)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext395 [] 0
    lkFkRtArm64Mat.fn.f395 lkFkRtArm64Mat.flat.f395 rfl
    lkFkRtArm64_h395 lkFkRtArm64_c395 lkFkRtArm64_b395 (by t_kernel_rfl)

theorem lkFkRtArm64_cm411 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext411 [] 0
      [lkFkRtArm64Mat.fn.f411] [lkFkRtArm64_h411] =
    .ok (lkFkRtArm64_c411, [(lkFkRtArm64Mat.fn.f411.name, lkFkRtArm64_b411)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext411 [] 0
    lkFkRtArm64Mat.fn.f411 lkFkRtArm64Mat.flat.f411 rfl
    lkFkRtArm64_h411 lkFkRtArm64_c411 lkFkRtArm64_b411 (by t_kernel_rfl)

theorem lkFkRtArm64_cm427 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext427 [] 0
      [lkFkRtArm64Mat.fn.f427] [lkFkRtArm64_h427] =
    .ok (lkFkRtArm64_c427, [(lkFkRtArm64Mat.fn.f427.name, lkFkRtArm64_b427)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext427 [] 0
    lkFkRtArm64Mat.fn.f427 lkFkRtArm64Mat.flat.f427 rfl
    lkFkRtArm64_h427 lkFkRtArm64_c427 lkFkRtArm64_b427 (by t_kernel_rfl)

end LeanQbeTest.T.Lk3cFullKernelArm64RtS11
