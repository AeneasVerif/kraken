/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbeTest.T.Lk3cFullKernelX64RtPlan
import LeanQbe.T.Examples.LeanKernel.FullKernelElf

/-! X64 `Rt` kernel-check shard `13/16` (`27` fns). -/

set_option autoImplicit false

public section

namespace LeanQbeTest.T.Lk3cFullKernelX64RtS13

open LeanQbe.T LeanQbe.T.Amd64 LeanQbe.T.Examples.LeanKernel.FullKernelElf
open LeanQbeTest.T.Lk3cFullKernelX64RtPlan

theorem lkFkRtX64_cm13 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext13 [] 0
      [lkFkRtX64Mat.fn.f13] [lkFkRtX64_h13] =
    .ok (lkFkRtX64_c13, [(lkFkRtX64Mat.fn.f13.name, lkFkRtX64_b13)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext13 [] 0
    lkFkRtX64Mat.fn.f13 lkFkRtX64Mat.flat.f13 rfl
    lkFkRtX64_h13 lkFkRtX64_c13 lkFkRtX64_b13 (by t_kernel_rfl)

theorem lkFkRtX64_cm29 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext29 [] 0
      [lkFkRtX64Mat.fn.f29] [lkFkRtX64_h29] =
    .ok (lkFkRtX64_c29, [(lkFkRtX64Mat.fn.f29.name, lkFkRtX64_b29)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext29 [] 0
    lkFkRtX64Mat.fn.f29 lkFkRtX64Mat.flat.f29 rfl
    lkFkRtX64_h29 lkFkRtX64_c29 lkFkRtX64_b29 (by t_kernel_rfl)

theorem lkFkRtX64_cm45 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext45 [] 0
      [lkFkRtX64Mat.fn.f45] [lkFkRtX64_h45] =
    .ok (lkFkRtX64_c45, [(lkFkRtX64Mat.fn.f45.name, lkFkRtX64_b45)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext45 [] 0
    lkFkRtX64Mat.fn.f45 lkFkRtX64Mat.flat.f45 rfl
    lkFkRtX64_h45 lkFkRtX64_c45 lkFkRtX64_b45 (by t_kernel_rfl)

theorem lkFkRtX64_cm61 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext61 [] 0
      [lkFkRtX64Mat.fn.f61] [lkFkRtX64_h61] =
    .ok (lkFkRtX64_c61, [(lkFkRtX64Mat.fn.f61.name, lkFkRtX64_b61)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext61 [] 0
    lkFkRtX64Mat.fn.f61 lkFkRtX64Mat.flat.f61 rfl
    lkFkRtX64_h61 lkFkRtX64_c61 lkFkRtX64_b61 (by t_kernel_rfl)

theorem lkFkRtX64_cm77 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext77 [] 0
      [lkFkRtX64Mat.fn.f77] [lkFkRtX64_h77] =
    .ok (lkFkRtX64_c77, [(lkFkRtX64Mat.fn.f77.name, lkFkRtX64_b77)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext77 [] 0
    lkFkRtX64Mat.fn.f77 lkFkRtX64Mat.flat.f77 rfl
    lkFkRtX64_h77 lkFkRtX64_c77 lkFkRtX64_b77 (by t_kernel_rfl)

theorem lkFkRtX64_cm93 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext93 [] 0
      [lkFkRtX64Mat.fn.f93] [lkFkRtX64_h93] =
    .ok (lkFkRtX64_c93, [(lkFkRtX64Mat.fn.f93.name, lkFkRtX64_b93)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext93 [] 0
    lkFkRtX64Mat.fn.f93 lkFkRtX64Mat.flat.f93 rfl
    lkFkRtX64_h93 lkFkRtX64_c93 lkFkRtX64_b93 (by t_kernel_rfl)

theorem lkFkRtX64_cm109 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext109 [] 0
      [lkFkRtX64Mat.fn.f109] [lkFkRtX64_h109] =
    .ok (lkFkRtX64_c109, [(lkFkRtX64Mat.fn.f109.name, lkFkRtX64_b109)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext109 [] 0
    lkFkRtX64Mat.fn.f109 lkFkRtX64Mat.flat.f109 rfl
    lkFkRtX64_h109 lkFkRtX64_c109 lkFkRtX64_b109 (by t_kernel_rfl)

theorem lkFkRtX64_cm125 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext125 [] 0
      [lkFkRtX64Mat.fn.f125] [lkFkRtX64_h125] =
    .ok (lkFkRtX64_c125, [(lkFkRtX64Mat.fn.f125.name, lkFkRtX64_b125)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext125 [] 0
    lkFkRtX64Mat.fn.f125 lkFkRtX64Mat.flat.f125 rfl
    lkFkRtX64_h125 lkFkRtX64_c125 lkFkRtX64_b125 (by t_kernel_rfl)

theorem lkFkRtX64_cm141 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext141 [] 0
      [lkFkRtX64Mat.fn.f141] [lkFkRtX64_h141] =
    .ok (lkFkRtX64_c141, [(lkFkRtX64Mat.fn.f141.name, lkFkRtX64_b141)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext141 [] 0
    lkFkRtX64Mat.fn.f141 lkFkRtX64Mat.flat.f141 rfl
    lkFkRtX64_h141 lkFkRtX64_c141 lkFkRtX64_b141 (by t_kernel_rfl)

theorem lkFkRtX64_cm157 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext157 [] 0
      [lkFkRtX64Mat.fn.f157] [lkFkRtX64_h157] =
    .ok (lkFkRtX64_c157, [(lkFkRtX64Mat.fn.f157.name, lkFkRtX64_b157)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext157 [] 0
    lkFkRtX64Mat.fn.f157 lkFkRtX64Mat.flat.f157 rfl
    lkFkRtX64_h157 lkFkRtX64_c157 lkFkRtX64_b157 (by t_kernel_rfl)

theorem lkFkRtX64_cm173 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext173 [] 0
      [lkFkRtX64Mat.fn.f173] [lkFkRtX64_h173] =
    .ok (lkFkRtX64_c173, [(lkFkRtX64Mat.fn.f173.name, lkFkRtX64_b173)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext173 [] 0
    lkFkRtX64Mat.fn.f173 lkFkRtX64Mat.flat.f173 rfl
    lkFkRtX64_h173 lkFkRtX64_c173 lkFkRtX64_b173 (by t_kernel_rfl)

theorem lkFkRtX64_cm189 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext189 [] 0
      [lkFkRtX64Mat.fn.f189] [lkFkRtX64_h189] =
    .ok (lkFkRtX64_c189, [(lkFkRtX64Mat.fn.f189.name, lkFkRtX64_b189)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext189 [] 0
    lkFkRtX64Mat.fn.f189 lkFkRtX64Mat.flat.f189 rfl
    lkFkRtX64_h189 lkFkRtX64_c189 lkFkRtX64_b189 (by t_kernel_rfl)

theorem lkFkRtX64_cm205 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext205 [] 0
      [lkFkRtX64Mat.fn.f205] [lkFkRtX64_h205] =
    .ok (lkFkRtX64_c205, [(lkFkRtX64Mat.fn.f205.name, lkFkRtX64_b205)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext205 [] 0
    lkFkRtX64Mat.fn.f205 lkFkRtX64Mat.flat.f205 rfl
    lkFkRtX64_h205 lkFkRtX64_c205 lkFkRtX64_b205 (by t_kernel_rfl)

theorem lkFkRtX64_cm221 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext221 [] 0
      [lkFkRtX64Mat.fn.f221] [lkFkRtX64_h221] =
    .ok (lkFkRtX64_c221, [(lkFkRtX64Mat.fn.f221.name, lkFkRtX64_b221)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext221 [] 0
    lkFkRtX64Mat.fn.f221 lkFkRtX64Mat.flat.f221 rfl
    lkFkRtX64_h221 lkFkRtX64_c221 lkFkRtX64_b221 (by t_kernel_rfl)

theorem lkFkRtX64_cm237 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext237 [] 0
      [lkFkRtX64Mat.fn.f237] [lkFkRtX64_h237] =
    .ok (lkFkRtX64_c237, [(lkFkRtX64Mat.fn.f237.name, lkFkRtX64_b237)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext237 [] 0
    lkFkRtX64Mat.fn.f237 lkFkRtX64Mat.flat.f237 rfl
    lkFkRtX64_h237 lkFkRtX64_c237 lkFkRtX64_b237 (by t_kernel_rfl)

theorem lkFkRtX64_cm253 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext253 [] 0
      [lkFkRtX64Mat.fn.f253] [lkFkRtX64_h253] =
    .ok (lkFkRtX64_c253, [(lkFkRtX64Mat.fn.f253.name, lkFkRtX64_b253)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext253 [] 0
    lkFkRtX64Mat.fn.f253 lkFkRtX64Mat.flat.f253 rfl
    lkFkRtX64_h253 lkFkRtX64_c253 lkFkRtX64_b253 (by t_kernel_rfl)

theorem lkFkRtX64_cm269 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext269 [] 0
      [lkFkRtX64Mat.fn.f269] [lkFkRtX64_h269] =
    .ok (lkFkRtX64_c269, [(lkFkRtX64Mat.fn.f269.name, lkFkRtX64_b269)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext269 [] 0
    lkFkRtX64Mat.fn.f269 lkFkRtX64Mat.flat.f269 rfl
    lkFkRtX64_h269 lkFkRtX64_c269 lkFkRtX64_b269 (by t_kernel_rfl)

theorem lkFkRtX64_cm285 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext285 [] 0
      [lkFkRtX64Mat.fn.f285] [lkFkRtX64_h285] =
    .ok (lkFkRtX64_c285, [(lkFkRtX64Mat.fn.f285.name, lkFkRtX64_b285)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext285 [] 0
    lkFkRtX64Mat.fn.f285 lkFkRtX64Mat.flat.f285 rfl
    lkFkRtX64_h285 lkFkRtX64_c285 lkFkRtX64_b285 (by t_kernel_rfl)

theorem lkFkRtX64_cm301 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext301 [] 0
      [lkFkRtX64Mat.fn.f301] [lkFkRtX64_h301] =
    .ok (lkFkRtX64_c301, [(lkFkRtX64Mat.fn.f301.name, lkFkRtX64_b301)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext301 [] 0
    lkFkRtX64Mat.fn.f301 lkFkRtX64Mat.flat.f301 rfl
    lkFkRtX64_h301 lkFkRtX64_c301 lkFkRtX64_b301 (by t_kernel_rfl)

theorem lkFkRtX64_cm317 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext317 [] 0
      [lkFkRtX64Mat.fn.f317] [lkFkRtX64_h317] =
    .ok (lkFkRtX64_c317, [(lkFkRtX64Mat.fn.f317.name, lkFkRtX64_b317)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext317 [] 0
    lkFkRtX64Mat.fn.f317 lkFkRtX64Mat.flat.f317 rfl
    lkFkRtX64_h317 lkFkRtX64_c317 lkFkRtX64_b317 (by t_kernel_rfl)

theorem lkFkRtX64_cm333 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext333 [] 0
      [lkFkRtX64Mat.fn.f333] [lkFkRtX64_h333] =
    .ok (lkFkRtX64_c333, [(lkFkRtX64Mat.fn.f333.name, lkFkRtX64_b333)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext333 [] 0
    lkFkRtX64Mat.fn.f333 lkFkRtX64Mat.flat.f333 rfl
    lkFkRtX64_h333 lkFkRtX64_c333 lkFkRtX64_b333 (by t_kernel_rfl)

theorem lkFkRtX64_cm349 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext349 [] 0
      [lkFkRtX64Mat.fn.f349] [lkFkRtX64_h349] =
    .ok (lkFkRtX64_c349, [(lkFkRtX64Mat.fn.f349.name, lkFkRtX64_b349)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext349 [] 0
    lkFkRtX64Mat.fn.f349 lkFkRtX64Mat.flat.f349 rfl
    lkFkRtX64_h349 lkFkRtX64_c349 lkFkRtX64_b349 (by t_kernel_rfl)

theorem lkFkRtX64_cm365 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext365 [] 0
      [lkFkRtX64Mat.fn.f365] [lkFkRtX64_h365] =
    .ok (lkFkRtX64_c365, [(lkFkRtX64Mat.fn.f365.name, lkFkRtX64_b365)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext365 [] 0
    lkFkRtX64Mat.fn.f365 lkFkRtX64Mat.flat.f365 rfl
    lkFkRtX64_h365 lkFkRtX64_c365 lkFkRtX64_b365 (by t_kernel_rfl)

theorem lkFkRtX64_cm381 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext381 [] 0
      [lkFkRtX64Mat.fn.f381] [lkFkRtX64_h381] =
    .ok (lkFkRtX64_c381, [(lkFkRtX64Mat.fn.f381.name, lkFkRtX64_b381)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext381 [] 0
    lkFkRtX64Mat.fn.f381 lkFkRtX64Mat.flat.f381 rfl
    lkFkRtX64_h381 lkFkRtX64_c381 lkFkRtX64_b381 (by t_kernel_rfl)

theorem lkFkRtX64_cm397 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext397 [] 0
      [lkFkRtX64Mat.fn.f397] [lkFkRtX64_h397] =
    .ok (lkFkRtX64_c397, [(lkFkRtX64Mat.fn.f397.name, lkFkRtX64_b397)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext397 [] 0
    lkFkRtX64Mat.fn.f397 lkFkRtX64Mat.flat.f397 rfl
    lkFkRtX64_h397 lkFkRtX64_c397 lkFkRtX64_b397 (by t_kernel_rfl)

theorem lkFkRtX64_cm413 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext413 [] 0
      [lkFkRtX64Mat.fn.f413] [lkFkRtX64_h413] =
    .ok (lkFkRtX64_c413, [(lkFkRtX64Mat.fn.f413.name, lkFkRtX64_b413)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext413 [] 0
    lkFkRtX64Mat.fn.f413 lkFkRtX64Mat.flat.f413 rfl
    lkFkRtX64_h413 lkFkRtX64_c413 lkFkRtX64_b413 (by t_kernel_rfl)

theorem lkFkRtX64_cm429 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext429 [] 0
      [lkFkRtX64Mat.fn.f429] [lkFkRtX64_h429] =
    .ok (lkFkRtX64_c429, [(lkFkRtX64Mat.fn.f429.name, lkFkRtX64_b429)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext429 [] 0
    lkFkRtX64Mat.fn.f429 lkFkRtX64Mat.flat.f429 rfl
    lkFkRtX64_h429 lkFkRtX64_c429 lkFkRtX64_b429 (by t_kernel_rfl)

end LeanQbeTest.T.Lk3cFullKernelX64RtS13
