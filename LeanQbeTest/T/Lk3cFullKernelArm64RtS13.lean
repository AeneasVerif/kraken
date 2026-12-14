/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbeTest.T.Lk3cFullKernelArm64RtPlan
import LeanQbe.T.Examples.LeanKernel.FullKernelElf

/-! Arm64 `Rt` kernel-check shard `13/16` (`27` fns). -/

set_option autoImplicit false

public section

namespace LeanQbeTest.T.Lk3cFullKernelArm64RtS13

open LeanQbe.T LeanQbe.T.Arm64 LeanQbe.T.Examples.LeanKernel.FullKernelElf
open LeanQbeTest.T.Lk3cFullKernelArm64RtPlan

theorem lkFkRtArm64_cm13 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext13 [] 0
      [lkFkRtArm64Mat.fn.f13] [lkFkRtArm64_h13] =
    .ok (lkFkRtArm64_c13, [(lkFkRtArm64Mat.fn.f13.name, lkFkRtArm64_b13)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext13 [] 0
    lkFkRtArm64Mat.fn.f13 lkFkRtArm64Mat.flat.f13 rfl
    lkFkRtArm64_h13 lkFkRtArm64_c13 lkFkRtArm64_b13 (by t_kernel_rfl)

theorem lkFkRtArm64_cm29 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext29 [] 0
      [lkFkRtArm64Mat.fn.f29] [lkFkRtArm64_h29] =
    .ok (lkFkRtArm64_c29, [(lkFkRtArm64Mat.fn.f29.name, lkFkRtArm64_b29)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext29 [] 0
    lkFkRtArm64Mat.fn.f29 lkFkRtArm64Mat.flat.f29 rfl
    lkFkRtArm64_h29 lkFkRtArm64_c29 lkFkRtArm64_b29 (by t_kernel_rfl)

theorem lkFkRtArm64_cm45 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext45 [] 0
      [lkFkRtArm64Mat.fn.f45] [lkFkRtArm64_h45] =
    .ok (lkFkRtArm64_c45, [(lkFkRtArm64Mat.fn.f45.name, lkFkRtArm64_b45)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext45 [] 0
    lkFkRtArm64Mat.fn.f45 lkFkRtArm64Mat.flat.f45 rfl
    lkFkRtArm64_h45 lkFkRtArm64_c45 lkFkRtArm64_b45 (by t_kernel_rfl)

theorem lkFkRtArm64_cm61 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext61 [] 0
      [lkFkRtArm64Mat.fn.f61] [lkFkRtArm64_h61] =
    .ok (lkFkRtArm64_c61, [(lkFkRtArm64Mat.fn.f61.name, lkFkRtArm64_b61)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext61 [] 0
    lkFkRtArm64Mat.fn.f61 lkFkRtArm64Mat.flat.f61 rfl
    lkFkRtArm64_h61 lkFkRtArm64_c61 lkFkRtArm64_b61 (by t_kernel_rfl)

theorem lkFkRtArm64_cm77 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext77 [] 0
      [lkFkRtArm64Mat.fn.f77] [lkFkRtArm64_h77] =
    .ok (lkFkRtArm64_c77, [(lkFkRtArm64Mat.fn.f77.name, lkFkRtArm64_b77)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext77 [] 0
    lkFkRtArm64Mat.fn.f77 lkFkRtArm64Mat.flat.f77 rfl
    lkFkRtArm64_h77 lkFkRtArm64_c77 lkFkRtArm64_b77 (by t_kernel_rfl)

theorem lkFkRtArm64_cm93 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext93 [] 0
      [lkFkRtArm64Mat.fn.f93] [lkFkRtArm64_h93] =
    .ok (lkFkRtArm64_c93, [(lkFkRtArm64Mat.fn.f93.name, lkFkRtArm64_b93)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext93 [] 0
    lkFkRtArm64Mat.fn.f93 lkFkRtArm64Mat.flat.f93 rfl
    lkFkRtArm64_h93 lkFkRtArm64_c93 lkFkRtArm64_b93 (by t_kernel_rfl)

theorem lkFkRtArm64_cm109 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext109 [] 0
      [lkFkRtArm64Mat.fn.f109] [lkFkRtArm64_h109] =
    .ok (lkFkRtArm64_c109, [(lkFkRtArm64Mat.fn.f109.name, lkFkRtArm64_b109)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext109 [] 0
    lkFkRtArm64Mat.fn.f109 lkFkRtArm64Mat.flat.f109 rfl
    lkFkRtArm64_h109 lkFkRtArm64_c109 lkFkRtArm64_b109 (by t_kernel_rfl)

theorem lkFkRtArm64_cm125 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext125 [] 0
      [lkFkRtArm64Mat.fn.f125] [lkFkRtArm64_h125] =
    .ok (lkFkRtArm64_c125, [(lkFkRtArm64Mat.fn.f125.name, lkFkRtArm64_b125)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext125 [] 0
    lkFkRtArm64Mat.fn.f125 lkFkRtArm64Mat.flat.f125 rfl
    lkFkRtArm64_h125 lkFkRtArm64_c125 lkFkRtArm64_b125 (by t_kernel_rfl)

theorem lkFkRtArm64_cm141 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext141 [] 0
      [lkFkRtArm64Mat.fn.f141] [lkFkRtArm64_h141] =
    .ok (lkFkRtArm64_c141, [(lkFkRtArm64Mat.fn.f141.name, lkFkRtArm64_b141)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext141 [] 0
    lkFkRtArm64Mat.fn.f141 lkFkRtArm64Mat.flat.f141 rfl
    lkFkRtArm64_h141 lkFkRtArm64_c141 lkFkRtArm64_b141 (by t_kernel_rfl)

theorem lkFkRtArm64_cm157 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext157 [] 0
      [lkFkRtArm64Mat.fn.f157] [lkFkRtArm64_h157] =
    .ok (lkFkRtArm64_c157, [(lkFkRtArm64Mat.fn.f157.name, lkFkRtArm64_b157)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext157 [] 0
    lkFkRtArm64Mat.fn.f157 lkFkRtArm64Mat.flat.f157 rfl
    lkFkRtArm64_h157 lkFkRtArm64_c157 lkFkRtArm64_b157 (by t_kernel_rfl)

theorem lkFkRtArm64_cm173 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext173 [] 0
      [lkFkRtArm64Mat.fn.f173] [lkFkRtArm64_h173] =
    .ok (lkFkRtArm64_c173, [(lkFkRtArm64Mat.fn.f173.name, lkFkRtArm64_b173)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext173 [] 0
    lkFkRtArm64Mat.fn.f173 lkFkRtArm64Mat.flat.f173 rfl
    lkFkRtArm64_h173 lkFkRtArm64_c173 lkFkRtArm64_b173 (by t_kernel_rfl)

theorem lkFkRtArm64_cm189 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext189 [] 0
      [lkFkRtArm64Mat.fn.f189] [lkFkRtArm64_h189] =
    .ok (lkFkRtArm64_c189, [(lkFkRtArm64Mat.fn.f189.name, lkFkRtArm64_b189)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext189 [] 0
    lkFkRtArm64Mat.fn.f189 lkFkRtArm64Mat.flat.f189 rfl
    lkFkRtArm64_h189 lkFkRtArm64_c189 lkFkRtArm64_b189 (by t_kernel_rfl)

theorem lkFkRtArm64_cm205 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext205 [] 0
      [lkFkRtArm64Mat.fn.f205] [lkFkRtArm64_h205] =
    .ok (lkFkRtArm64_c205, [(lkFkRtArm64Mat.fn.f205.name, lkFkRtArm64_b205)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext205 [] 0
    lkFkRtArm64Mat.fn.f205 lkFkRtArm64Mat.flat.f205 rfl
    lkFkRtArm64_h205 lkFkRtArm64_c205 lkFkRtArm64_b205 (by t_kernel_rfl)

theorem lkFkRtArm64_cm221 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext221 [] 0
      [lkFkRtArm64Mat.fn.f221] [lkFkRtArm64_h221] =
    .ok (lkFkRtArm64_c221, [(lkFkRtArm64Mat.fn.f221.name, lkFkRtArm64_b221)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext221 [] 0
    lkFkRtArm64Mat.fn.f221 lkFkRtArm64Mat.flat.f221 rfl
    lkFkRtArm64_h221 lkFkRtArm64_c221 lkFkRtArm64_b221 (by t_kernel_rfl)

theorem lkFkRtArm64_cm237 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext237 [] 0
      [lkFkRtArm64Mat.fn.f237] [lkFkRtArm64_h237] =
    .ok (lkFkRtArm64_c237, [(lkFkRtArm64Mat.fn.f237.name, lkFkRtArm64_b237)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext237 [] 0
    lkFkRtArm64Mat.fn.f237 lkFkRtArm64Mat.flat.f237 rfl
    lkFkRtArm64_h237 lkFkRtArm64_c237 lkFkRtArm64_b237 (by t_kernel_rfl)

theorem lkFkRtArm64_cm253 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext253 [] 0
      [lkFkRtArm64Mat.fn.f253] [lkFkRtArm64_h253] =
    .ok (lkFkRtArm64_c253, [(lkFkRtArm64Mat.fn.f253.name, lkFkRtArm64_b253)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext253 [] 0
    lkFkRtArm64Mat.fn.f253 lkFkRtArm64Mat.flat.f253 rfl
    lkFkRtArm64_h253 lkFkRtArm64_c253 lkFkRtArm64_b253 (by t_kernel_rfl)

theorem lkFkRtArm64_cm269 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext269 [] 0
      [lkFkRtArm64Mat.fn.f269] [lkFkRtArm64_h269] =
    .ok (lkFkRtArm64_c269, [(lkFkRtArm64Mat.fn.f269.name, lkFkRtArm64_b269)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext269 [] 0
    lkFkRtArm64Mat.fn.f269 lkFkRtArm64Mat.flat.f269 rfl
    lkFkRtArm64_h269 lkFkRtArm64_c269 lkFkRtArm64_b269 (by t_kernel_rfl)

theorem lkFkRtArm64_cm285 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext285 [] 0
      [lkFkRtArm64Mat.fn.f285] [lkFkRtArm64_h285] =
    .ok (lkFkRtArm64_c285, [(lkFkRtArm64Mat.fn.f285.name, lkFkRtArm64_b285)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext285 [] 0
    lkFkRtArm64Mat.fn.f285 lkFkRtArm64Mat.flat.f285 rfl
    lkFkRtArm64_h285 lkFkRtArm64_c285 lkFkRtArm64_b285 (by t_kernel_rfl)

theorem lkFkRtArm64_cm301 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext301 [] 0
      [lkFkRtArm64Mat.fn.f301] [lkFkRtArm64_h301] =
    .ok (lkFkRtArm64_c301, [(lkFkRtArm64Mat.fn.f301.name, lkFkRtArm64_b301)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext301 [] 0
    lkFkRtArm64Mat.fn.f301 lkFkRtArm64Mat.flat.f301 rfl
    lkFkRtArm64_h301 lkFkRtArm64_c301 lkFkRtArm64_b301 (by t_kernel_rfl)

theorem lkFkRtArm64_cm317 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext317 [] 0
      [lkFkRtArm64Mat.fn.f317] [lkFkRtArm64_h317] =
    .ok (lkFkRtArm64_c317, [(lkFkRtArm64Mat.fn.f317.name, lkFkRtArm64_b317)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext317 [] 0
    lkFkRtArm64Mat.fn.f317 lkFkRtArm64Mat.flat.f317 rfl
    lkFkRtArm64_h317 lkFkRtArm64_c317 lkFkRtArm64_b317 (by t_kernel_rfl)

theorem lkFkRtArm64_cm333 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext333 [] 0
      [lkFkRtArm64Mat.fn.f333] [lkFkRtArm64_h333] =
    .ok (lkFkRtArm64_c333, [(lkFkRtArm64Mat.fn.f333.name, lkFkRtArm64_b333)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext333 [] 0
    lkFkRtArm64Mat.fn.f333 lkFkRtArm64Mat.flat.f333 rfl
    lkFkRtArm64_h333 lkFkRtArm64_c333 lkFkRtArm64_b333 (by t_kernel_rfl)

theorem lkFkRtArm64_cm349 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext349 [] 0
      [lkFkRtArm64Mat.fn.f349] [lkFkRtArm64_h349] =
    .ok (lkFkRtArm64_c349, [(lkFkRtArm64Mat.fn.f349.name, lkFkRtArm64_b349)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext349 [] 0
    lkFkRtArm64Mat.fn.f349 lkFkRtArm64Mat.flat.f349 rfl
    lkFkRtArm64_h349 lkFkRtArm64_c349 lkFkRtArm64_b349 (by t_kernel_rfl)

theorem lkFkRtArm64_cm365 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext365 [] 0
      [lkFkRtArm64Mat.fn.f365] [lkFkRtArm64_h365] =
    .ok (lkFkRtArm64_c365, [(lkFkRtArm64Mat.fn.f365.name, lkFkRtArm64_b365)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext365 [] 0
    lkFkRtArm64Mat.fn.f365 lkFkRtArm64Mat.flat.f365 rfl
    lkFkRtArm64_h365 lkFkRtArm64_c365 lkFkRtArm64_b365 (by t_kernel_rfl)

theorem lkFkRtArm64_cm381 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext381 [] 0
      [lkFkRtArm64Mat.fn.f381] [lkFkRtArm64_h381] =
    .ok (lkFkRtArm64_c381, [(lkFkRtArm64Mat.fn.f381.name, lkFkRtArm64_b381)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext381 [] 0
    lkFkRtArm64Mat.fn.f381 lkFkRtArm64Mat.flat.f381 rfl
    lkFkRtArm64_h381 lkFkRtArm64_c381 lkFkRtArm64_b381 (by t_kernel_rfl)

theorem lkFkRtArm64_cm397 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext397 [] 0
      [lkFkRtArm64Mat.fn.f397] [lkFkRtArm64_h397] =
    .ok (lkFkRtArm64_c397, [(lkFkRtArm64Mat.fn.f397.name, lkFkRtArm64_b397)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext397 [] 0
    lkFkRtArm64Mat.fn.f397 lkFkRtArm64Mat.flat.f397 rfl
    lkFkRtArm64_h397 lkFkRtArm64_c397 lkFkRtArm64_b397 (by t_kernel_rfl)

theorem lkFkRtArm64_cm413 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext413 [] 0
      [lkFkRtArm64Mat.fn.f413] [lkFkRtArm64_h413] =
    .ok (lkFkRtArm64_c413, [(lkFkRtArm64Mat.fn.f413.name, lkFkRtArm64_b413)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext413 [] 0
    lkFkRtArm64Mat.fn.f413 lkFkRtArm64Mat.flat.f413 rfl
    lkFkRtArm64_h413 lkFkRtArm64_c413 lkFkRtArm64_b413 (by t_kernel_rfl)

theorem lkFkRtArm64_cm429 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext429 [] 0
      [lkFkRtArm64Mat.fn.f429] [lkFkRtArm64_h429] =
    .ok (lkFkRtArm64_c429, [(lkFkRtArm64Mat.fn.f429.name, lkFkRtArm64_b429)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext429 [] 0
    lkFkRtArm64Mat.fn.f429 lkFkRtArm64Mat.flat.f429 rfl
    lkFkRtArm64_h429 lkFkRtArm64_c429 lkFkRtArm64_b429 (by t_kernel_rfl)

end LeanQbeTest.T.Lk3cFullKernelArm64RtS13
