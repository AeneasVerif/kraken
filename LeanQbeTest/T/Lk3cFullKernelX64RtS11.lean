/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbeTest.T.Lk3cFullKernelX64RtPlan
import LeanQbe.T.Examples.LeanKernel.FullKernelElf

/-! X64 `Rt` kernel-check shard `11/16` (`27` fns). -/

set_option autoImplicit false

public section

namespace LeanQbeTest.T.Lk3cFullKernelX64RtS11

open LeanQbe.T LeanQbe.T.Amd64 LeanQbe.T.Examples.LeanKernel.FullKernelElf
open LeanQbeTest.T.Lk3cFullKernelX64RtPlan

theorem lkFkRtX64_cm11 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext11 [] 0
      [lkFkRtX64Mat.fn.f11] [lkFkRtX64_h11] =
    .ok (lkFkRtX64_c11, [(lkFkRtX64Mat.fn.f11.name, lkFkRtX64_b11)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext11 [] 0
    lkFkRtX64Mat.fn.f11 lkFkRtX64Mat.flat.f11 rfl
    lkFkRtX64_h11 lkFkRtX64_c11 lkFkRtX64_b11 (by t_kernel_rfl)

theorem lkFkRtX64_cm27 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext27 [] 0
      [lkFkRtX64Mat.fn.f27] [lkFkRtX64_h27] =
    .ok (lkFkRtX64_c27, [(lkFkRtX64Mat.fn.f27.name, lkFkRtX64_b27)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext27 [] 0
    lkFkRtX64Mat.fn.f27 lkFkRtX64Mat.flat.f27 rfl
    lkFkRtX64_h27 lkFkRtX64_c27 lkFkRtX64_b27 (by t_kernel_rfl)

theorem lkFkRtX64_cm43 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext43 [] 0
      [lkFkRtX64Mat.fn.f43] [lkFkRtX64_h43] =
    .ok (lkFkRtX64_c43, [(lkFkRtX64Mat.fn.f43.name, lkFkRtX64_b43)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext43 [] 0
    lkFkRtX64Mat.fn.f43 lkFkRtX64Mat.flat.f43 rfl
    lkFkRtX64_h43 lkFkRtX64_c43 lkFkRtX64_b43 (by t_kernel_rfl)

theorem lkFkRtX64_cm59 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext59 [] 0
      [lkFkRtX64Mat.fn.f59] [lkFkRtX64_h59] =
    .ok (lkFkRtX64_c59, [(lkFkRtX64Mat.fn.f59.name, lkFkRtX64_b59)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext59 [] 0
    lkFkRtX64Mat.fn.f59 lkFkRtX64Mat.flat.f59 rfl
    lkFkRtX64_h59 lkFkRtX64_c59 lkFkRtX64_b59 (by t_kernel_rfl)

theorem lkFkRtX64_cm75 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext75 [] 0
      [lkFkRtX64Mat.fn.f75] [lkFkRtX64_h75] =
    .ok (lkFkRtX64_c75, [(lkFkRtX64Mat.fn.f75.name, lkFkRtX64_b75)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext75 [] 0
    lkFkRtX64Mat.fn.f75 lkFkRtX64Mat.flat.f75 rfl
    lkFkRtX64_h75 lkFkRtX64_c75 lkFkRtX64_b75 (by t_kernel_rfl)

theorem lkFkRtX64_cm91 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext91 [] 0
      [lkFkRtX64Mat.fn.f91] [lkFkRtX64_h91] =
    .ok (lkFkRtX64_c91, [(lkFkRtX64Mat.fn.f91.name, lkFkRtX64_b91)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext91 [] 0
    lkFkRtX64Mat.fn.f91 lkFkRtX64Mat.flat.f91 rfl
    lkFkRtX64_h91 lkFkRtX64_c91 lkFkRtX64_b91 (by t_kernel_rfl)

theorem lkFkRtX64_cm107 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext107 [] 0
      [lkFkRtX64Mat.fn.f107] [lkFkRtX64_h107] =
    .ok (lkFkRtX64_c107, [(lkFkRtX64Mat.fn.f107.name, lkFkRtX64_b107)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext107 [] 0
    lkFkRtX64Mat.fn.f107 lkFkRtX64Mat.flat.f107 rfl
    lkFkRtX64_h107 lkFkRtX64_c107 lkFkRtX64_b107 (by t_kernel_rfl)

theorem lkFkRtX64_cm123 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext123 [] 0
      [lkFkRtX64Mat.fn.f123] [lkFkRtX64_h123] =
    .ok (lkFkRtX64_c123, [(lkFkRtX64Mat.fn.f123.name, lkFkRtX64_b123)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext123 [] 0
    lkFkRtX64Mat.fn.f123 lkFkRtX64Mat.flat.f123 rfl
    lkFkRtX64_h123 lkFkRtX64_c123 lkFkRtX64_b123 (by t_kernel_rfl)

theorem lkFkRtX64_cm139 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext139 [] 0
      [lkFkRtX64Mat.fn.f139] [lkFkRtX64_h139] =
    .ok (lkFkRtX64_c139, [(lkFkRtX64Mat.fn.f139.name, lkFkRtX64_b139)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext139 [] 0
    lkFkRtX64Mat.fn.f139 lkFkRtX64Mat.flat.f139 rfl
    lkFkRtX64_h139 lkFkRtX64_c139 lkFkRtX64_b139 (by t_kernel_rfl)

theorem lkFkRtX64_cm155 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext155 [] 0
      [lkFkRtX64Mat.fn.f155] [lkFkRtX64_h155] =
    .ok (lkFkRtX64_c155, [(lkFkRtX64Mat.fn.f155.name, lkFkRtX64_b155)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext155 [] 0
    lkFkRtX64Mat.fn.f155 lkFkRtX64Mat.flat.f155 rfl
    lkFkRtX64_h155 lkFkRtX64_c155 lkFkRtX64_b155 (by t_kernel_rfl)

theorem lkFkRtX64_cm171 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext171 [] 0
      [lkFkRtX64Mat.fn.f171] [lkFkRtX64_h171] =
    .ok (lkFkRtX64_c171, [(lkFkRtX64Mat.fn.f171.name, lkFkRtX64_b171)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext171 [] 0
    lkFkRtX64Mat.fn.f171 lkFkRtX64Mat.flat.f171 rfl
    lkFkRtX64_h171 lkFkRtX64_c171 lkFkRtX64_b171 (by t_kernel_rfl)

theorem lkFkRtX64_cm187 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext187 [] 0
      [lkFkRtX64Mat.fn.f187] [lkFkRtX64_h187] =
    .ok (lkFkRtX64_c187, [(lkFkRtX64Mat.fn.f187.name, lkFkRtX64_b187)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext187 [] 0
    lkFkRtX64Mat.fn.f187 lkFkRtX64Mat.flat.f187 rfl
    lkFkRtX64_h187 lkFkRtX64_c187 lkFkRtX64_b187 (by t_kernel_rfl)

theorem lkFkRtX64_cm203 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext203 [] 0
      [lkFkRtX64Mat.fn.f203] [lkFkRtX64_h203] =
    .ok (lkFkRtX64_c203, [(lkFkRtX64Mat.fn.f203.name, lkFkRtX64_b203)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext203 [] 0
    lkFkRtX64Mat.fn.f203 lkFkRtX64Mat.flat.f203 rfl
    lkFkRtX64_h203 lkFkRtX64_c203 lkFkRtX64_b203 (by t_kernel_rfl)

theorem lkFkRtX64_cm219 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext219 [] 0
      [lkFkRtX64Mat.fn.f219] [lkFkRtX64_h219] =
    .ok (lkFkRtX64_c219, [(lkFkRtX64Mat.fn.f219.name, lkFkRtX64_b219)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext219 [] 0
    lkFkRtX64Mat.fn.f219 lkFkRtX64Mat.flat.f219 rfl
    lkFkRtX64_h219 lkFkRtX64_c219 lkFkRtX64_b219 (by t_kernel_rfl)

theorem lkFkRtX64_cm235 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext235 [] 0
      [lkFkRtX64Mat.fn.f235] [lkFkRtX64_h235] =
    .ok (lkFkRtX64_c235, [(lkFkRtX64Mat.fn.f235.name, lkFkRtX64_b235)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext235 [] 0
    lkFkRtX64Mat.fn.f235 lkFkRtX64Mat.flat.f235 rfl
    lkFkRtX64_h235 lkFkRtX64_c235 lkFkRtX64_b235 (by t_kernel_rfl)

theorem lkFkRtX64_cm251 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext251 [] 0
      [lkFkRtX64Mat.fn.f251] [lkFkRtX64_h251] =
    .ok (lkFkRtX64_c251, [(lkFkRtX64Mat.fn.f251.name, lkFkRtX64_b251)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext251 [] 0
    lkFkRtX64Mat.fn.f251 lkFkRtX64Mat.flat.f251 rfl
    lkFkRtX64_h251 lkFkRtX64_c251 lkFkRtX64_b251 (by t_kernel_rfl)

theorem lkFkRtX64_cm267 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext267 [] 0
      [lkFkRtX64Mat.fn.f267] [lkFkRtX64_h267] =
    .ok (lkFkRtX64_c267, [(lkFkRtX64Mat.fn.f267.name, lkFkRtX64_b267)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext267 [] 0
    lkFkRtX64Mat.fn.f267 lkFkRtX64Mat.flat.f267 rfl
    lkFkRtX64_h267 lkFkRtX64_c267 lkFkRtX64_b267 (by t_kernel_rfl)

theorem lkFkRtX64_cm283 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext283 [] 0
      [lkFkRtX64Mat.fn.f283] [lkFkRtX64_h283] =
    .ok (lkFkRtX64_c283, [(lkFkRtX64Mat.fn.f283.name, lkFkRtX64_b283)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext283 [] 0
    lkFkRtX64Mat.fn.f283 lkFkRtX64Mat.flat.f283 rfl
    lkFkRtX64_h283 lkFkRtX64_c283 lkFkRtX64_b283 (by t_kernel_rfl)

theorem lkFkRtX64_cm299 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext299 [] 0
      [lkFkRtX64Mat.fn.f299] [lkFkRtX64_h299] =
    .ok (lkFkRtX64_c299, [(lkFkRtX64Mat.fn.f299.name, lkFkRtX64_b299)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext299 [] 0
    lkFkRtX64Mat.fn.f299 lkFkRtX64Mat.flat.f299 rfl
    lkFkRtX64_h299 lkFkRtX64_c299 lkFkRtX64_b299 (by t_kernel_rfl)

theorem lkFkRtX64_cm315 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext315 [] 0
      [lkFkRtX64Mat.fn.f315] [lkFkRtX64_h315] =
    .ok (lkFkRtX64_c315, [(lkFkRtX64Mat.fn.f315.name, lkFkRtX64_b315)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext315 [] 0
    lkFkRtX64Mat.fn.f315 lkFkRtX64Mat.flat.f315 rfl
    lkFkRtX64_h315 lkFkRtX64_c315 lkFkRtX64_b315 (by t_kernel_rfl)

theorem lkFkRtX64_cm331 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext331 [] 0
      [lkFkRtX64Mat.fn.f331] [lkFkRtX64_h331] =
    .ok (lkFkRtX64_c331, [(lkFkRtX64Mat.fn.f331.name, lkFkRtX64_b331)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext331 [] 0
    lkFkRtX64Mat.fn.f331 lkFkRtX64Mat.flat.f331 rfl
    lkFkRtX64_h331 lkFkRtX64_c331 lkFkRtX64_b331 (by t_kernel_rfl)

theorem lkFkRtX64_cm347 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext347 [] 0
      [lkFkRtX64Mat.fn.f347] [lkFkRtX64_h347] =
    .ok (lkFkRtX64_c347, [(lkFkRtX64Mat.fn.f347.name, lkFkRtX64_b347)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext347 [] 0
    lkFkRtX64Mat.fn.f347 lkFkRtX64Mat.flat.f347 rfl
    lkFkRtX64_h347 lkFkRtX64_c347 lkFkRtX64_b347 (by t_kernel_rfl)

theorem lkFkRtX64_cm363 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext363 [] 0
      [lkFkRtX64Mat.fn.f363] [lkFkRtX64_h363] =
    .ok (lkFkRtX64_c363, [(lkFkRtX64Mat.fn.f363.name, lkFkRtX64_b363)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext363 [] 0
    lkFkRtX64Mat.fn.f363 lkFkRtX64Mat.flat.f363 rfl
    lkFkRtX64_h363 lkFkRtX64_c363 lkFkRtX64_b363 (by t_kernel_rfl)

theorem lkFkRtX64_cm379 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext379 [] 0
      [lkFkRtX64Mat.fn.f379] [lkFkRtX64_h379] =
    .ok (lkFkRtX64_c379, [(lkFkRtX64Mat.fn.f379.name, lkFkRtX64_b379)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext379 [] 0
    lkFkRtX64Mat.fn.f379 lkFkRtX64Mat.flat.f379 rfl
    lkFkRtX64_h379 lkFkRtX64_c379 lkFkRtX64_b379 (by t_kernel_rfl)

theorem lkFkRtX64_cm395 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext395 [] 0
      [lkFkRtX64Mat.fn.f395] [lkFkRtX64_h395] =
    .ok (lkFkRtX64_c395, [(lkFkRtX64Mat.fn.f395.name, lkFkRtX64_b395)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext395 [] 0
    lkFkRtX64Mat.fn.f395 lkFkRtX64Mat.flat.f395 rfl
    lkFkRtX64_h395 lkFkRtX64_c395 lkFkRtX64_b395 (by t_kernel_rfl)

theorem lkFkRtX64_cm411 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext411 [] 0
      [lkFkRtX64Mat.fn.f411] [lkFkRtX64_h411] =
    .ok (lkFkRtX64_c411, [(lkFkRtX64Mat.fn.f411.name, lkFkRtX64_b411)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext411 [] 0
    lkFkRtX64Mat.fn.f411 lkFkRtX64Mat.flat.f411 rfl
    lkFkRtX64_h411 lkFkRtX64_c411 lkFkRtX64_b411 (by t_kernel_rfl)

theorem lkFkRtX64_cm427 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext427 [] 0
      [lkFkRtX64Mat.fn.f427] [lkFkRtX64_h427] =
    .ok (lkFkRtX64_c427, [(lkFkRtX64Mat.fn.f427.name, lkFkRtX64_b427)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext427 [] 0
    lkFkRtX64Mat.fn.f427 lkFkRtX64Mat.flat.f427 rfl
    lkFkRtX64_h427 lkFkRtX64_c427 lkFkRtX64_b427 (by t_kernel_rfl)

end LeanQbeTest.T.Lk3cFullKernelX64RtS11
