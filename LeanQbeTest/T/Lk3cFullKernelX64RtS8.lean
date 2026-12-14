/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbeTest.T.Lk3cFullKernelX64RtPlan
import LeanQbe.T.Examples.LeanKernel.FullKernelElf

/-! X64 `Rt` kernel-check shard `8/16` (`27` fns). -/

set_option autoImplicit false

public section

namespace LeanQbeTest.T.Lk3cFullKernelX64RtS8

open LeanQbe.T LeanQbe.T.Amd64 LeanQbe.T.Examples.LeanKernel.FullKernelElf
open LeanQbeTest.T.Lk3cFullKernelX64RtPlan

theorem lkFkRtX64_cm8 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext8 [] 0
      [lkFkRtX64Mat.fn.f8] [lkFkRtX64_h8] =
    .ok (lkFkRtX64_c8, [(lkFkRtX64Mat.fn.f8.name, lkFkRtX64_b8)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext8 [] 0
    lkFkRtX64Mat.fn.f8 lkFkRtX64Mat.flat.f8 rfl
    lkFkRtX64_h8 lkFkRtX64_c8 lkFkRtX64_b8 (by t_kernel_rfl)

theorem lkFkRtX64_cm24 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext24 [] 0
      [lkFkRtX64Mat.fn.f24] [lkFkRtX64_h24] =
    .ok (lkFkRtX64_c24, [(lkFkRtX64Mat.fn.f24.name, lkFkRtX64_b24)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext24 [] 0
    lkFkRtX64Mat.fn.f24 lkFkRtX64Mat.flat.f24 rfl
    lkFkRtX64_h24 lkFkRtX64_c24 lkFkRtX64_b24 (by t_kernel_rfl)

theorem lkFkRtX64_cm40 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext40 [] 0
      [lkFkRtX64Mat.fn.f40] [lkFkRtX64_h40] =
    .ok (lkFkRtX64_c40, [(lkFkRtX64Mat.fn.f40.name, lkFkRtX64_b40)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext40 [] 0
    lkFkRtX64Mat.fn.f40 lkFkRtX64Mat.flat.f40 rfl
    lkFkRtX64_h40 lkFkRtX64_c40 lkFkRtX64_b40 (by t_kernel_rfl)

theorem lkFkRtX64_cm56 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext56 [] 0
      [lkFkRtX64Mat.fn.f56] [lkFkRtX64_h56] =
    .ok (lkFkRtX64_c56, [(lkFkRtX64Mat.fn.f56.name, lkFkRtX64_b56)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext56 [] 0
    lkFkRtX64Mat.fn.f56 lkFkRtX64Mat.flat.f56 rfl
    lkFkRtX64_h56 lkFkRtX64_c56 lkFkRtX64_b56 (by t_kernel_rfl)

theorem lkFkRtX64_cm72 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext72 [] 0
      [lkFkRtX64Mat.fn.f72] [lkFkRtX64_h72] =
    .ok (lkFkRtX64_c72, [(lkFkRtX64Mat.fn.f72.name, lkFkRtX64_b72)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext72 [] 0
    lkFkRtX64Mat.fn.f72 lkFkRtX64Mat.flat.f72 rfl
    lkFkRtX64_h72 lkFkRtX64_c72 lkFkRtX64_b72 (by t_kernel_rfl)

theorem lkFkRtX64_cm88 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext88 [] 0
      [lkFkRtX64Mat.fn.f88] [lkFkRtX64_h88] =
    .ok (lkFkRtX64_c88, [(lkFkRtX64Mat.fn.f88.name, lkFkRtX64_b88)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext88 [] 0
    lkFkRtX64Mat.fn.f88 lkFkRtX64Mat.flat.f88 rfl
    lkFkRtX64_h88 lkFkRtX64_c88 lkFkRtX64_b88 (by t_kernel_rfl)

theorem lkFkRtX64_cm104 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext104 [] 0
      [lkFkRtX64Mat.fn.f104] [lkFkRtX64_h104] =
    .ok (lkFkRtX64_c104, [(lkFkRtX64Mat.fn.f104.name, lkFkRtX64_b104)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext104 [] 0
    lkFkRtX64Mat.fn.f104 lkFkRtX64Mat.flat.f104 rfl
    lkFkRtX64_h104 lkFkRtX64_c104 lkFkRtX64_b104 (by t_kernel_rfl)

theorem lkFkRtX64_cm120 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext120 [] 0
      [lkFkRtX64Mat.fn.f120] [lkFkRtX64_h120] =
    .ok (lkFkRtX64_c120, [(lkFkRtX64Mat.fn.f120.name, lkFkRtX64_b120)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext120 [] 0
    lkFkRtX64Mat.fn.f120 lkFkRtX64Mat.flat.f120 rfl
    lkFkRtX64_h120 lkFkRtX64_c120 lkFkRtX64_b120 (by t_kernel_rfl)

theorem lkFkRtX64_cm136 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext136 [] 0
      [lkFkRtX64Mat.fn.f136] [lkFkRtX64_h136] =
    .ok (lkFkRtX64_c136, [(lkFkRtX64Mat.fn.f136.name, lkFkRtX64_b136)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext136 [] 0
    lkFkRtX64Mat.fn.f136 lkFkRtX64Mat.flat.f136 rfl
    lkFkRtX64_h136 lkFkRtX64_c136 lkFkRtX64_b136 (by t_kernel_rfl)

theorem lkFkRtX64_cm152 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext152 [] 0
      [lkFkRtX64Mat.fn.f152] [lkFkRtX64_h152] =
    .ok (lkFkRtX64_c152, [(lkFkRtX64Mat.fn.f152.name, lkFkRtX64_b152)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext152 [] 0
    lkFkRtX64Mat.fn.f152 lkFkRtX64Mat.flat.f152 rfl
    lkFkRtX64_h152 lkFkRtX64_c152 lkFkRtX64_b152 (by t_kernel_rfl)

theorem lkFkRtX64_cm168 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext168 [] 0
      [lkFkRtX64Mat.fn.f168] [lkFkRtX64_h168] =
    .ok (lkFkRtX64_c168, [(lkFkRtX64Mat.fn.f168.name, lkFkRtX64_b168)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext168 [] 0
    lkFkRtX64Mat.fn.f168 lkFkRtX64Mat.flat.f168 rfl
    lkFkRtX64_h168 lkFkRtX64_c168 lkFkRtX64_b168 (by t_kernel_rfl)

theorem lkFkRtX64_cm184 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext184 [] 0
      [lkFkRtX64Mat.fn.f184] [lkFkRtX64_h184] =
    .ok (lkFkRtX64_c184, [(lkFkRtX64Mat.fn.f184.name, lkFkRtX64_b184)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext184 [] 0
    lkFkRtX64Mat.fn.f184 lkFkRtX64Mat.flat.f184 rfl
    lkFkRtX64_h184 lkFkRtX64_c184 lkFkRtX64_b184 (by t_kernel_rfl)

theorem lkFkRtX64_cm200 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext200 [] 0
      [lkFkRtX64Mat.fn.f200] [lkFkRtX64_h200] =
    .ok (lkFkRtX64_c200, [(lkFkRtX64Mat.fn.f200.name, lkFkRtX64_b200)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext200 [] 0
    lkFkRtX64Mat.fn.f200 lkFkRtX64Mat.flat.f200 rfl
    lkFkRtX64_h200 lkFkRtX64_c200 lkFkRtX64_b200 (by t_kernel_rfl)

theorem lkFkRtX64_cm216 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext216 [] 0
      [lkFkRtX64Mat.fn.f216] [lkFkRtX64_h216] =
    .ok (lkFkRtX64_c216, [(lkFkRtX64Mat.fn.f216.name, lkFkRtX64_b216)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext216 [] 0
    lkFkRtX64Mat.fn.f216 lkFkRtX64Mat.flat.f216 rfl
    lkFkRtX64_h216 lkFkRtX64_c216 lkFkRtX64_b216 (by t_kernel_rfl)

theorem lkFkRtX64_cm232 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext232 [] 0
      [lkFkRtX64Mat.fn.f232] [lkFkRtX64_h232] =
    .ok (lkFkRtX64_c232, [(lkFkRtX64Mat.fn.f232.name, lkFkRtX64_b232)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext232 [] 0
    lkFkRtX64Mat.fn.f232 lkFkRtX64Mat.flat.f232 rfl
    lkFkRtX64_h232 lkFkRtX64_c232 lkFkRtX64_b232 (by t_kernel_rfl)

theorem lkFkRtX64_cm248 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext248 [] 0
      [lkFkRtX64Mat.fn.f248] [lkFkRtX64_h248] =
    .ok (lkFkRtX64_c248, [(lkFkRtX64Mat.fn.f248.name, lkFkRtX64_b248)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext248 [] 0
    lkFkRtX64Mat.fn.f248 lkFkRtX64Mat.flat.f248 rfl
    lkFkRtX64_h248 lkFkRtX64_c248 lkFkRtX64_b248 (by t_kernel_rfl)

theorem lkFkRtX64_cm264 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext264 [] 0
      [lkFkRtX64Mat.fn.f264] [lkFkRtX64_h264] =
    .ok (lkFkRtX64_c264, [(lkFkRtX64Mat.fn.f264.name, lkFkRtX64_b264)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext264 [] 0
    lkFkRtX64Mat.fn.f264 lkFkRtX64Mat.flat.f264 rfl
    lkFkRtX64_h264 lkFkRtX64_c264 lkFkRtX64_b264 (by t_kernel_rfl)

theorem lkFkRtX64_cm280 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext280 [] 0
      [lkFkRtX64Mat.fn.f280] [lkFkRtX64_h280] =
    .ok (lkFkRtX64_c280, [(lkFkRtX64Mat.fn.f280.name, lkFkRtX64_b280)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext280 [] 0
    lkFkRtX64Mat.fn.f280 lkFkRtX64Mat.flat.f280 rfl
    lkFkRtX64_h280 lkFkRtX64_c280 lkFkRtX64_b280 (by t_kernel_rfl)

theorem lkFkRtX64_cm296 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext296 [] 0
      [lkFkRtX64Mat.fn.f296] [lkFkRtX64_h296] =
    .ok (lkFkRtX64_c296, [(lkFkRtX64Mat.fn.f296.name, lkFkRtX64_b296)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext296 [] 0
    lkFkRtX64Mat.fn.f296 lkFkRtX64Mat.flat.f296 rfl
    lkFkRtX64_h296 lkFkRtX64_c296 lkFkRtX64_b296 (by t_kernel_rfl)

theorem lkFkRtX64_cm312 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext312 [] 0
      [lkFkRtX64Mat.fn.f312] [lkFkRtX64_h312] =
    .ok (lkFkRtX64_c312, [(lkFkRtX64Mat.fn.f312.name, lkFkRtX64_b312)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext312 [] 0
    lkFkRtX64Mat.fn.f312 lkFkRtX64Mat.flat.f312 rfl
    lkFkRtX64_h312 lkFkRtX64_c312 lkFkRtX64_b312 (by t_kernel_rfl)

theorem lkFkRtX64_cm328 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext328 [] 0
      [lkFkRtX64Mat.fn.f328] [lkFkRtX64_h328] =
    .ok (lkFkRtX64_c328, [(lkFkRtX64Mat.fn.f328.name, lkFkRtX64_b328)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext328 [] 0
    lkFkRtX64Mat.fn.f328 lkFkRtX64Mat.flat.f328 rfl
    lkFkRtX64_h328 lkFkRtX64_c328 lkFkRtX64_b328 (by t_kernel_rfl)

theorem lkFkRtX64_cm344 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext344 [] 0
      [lkFkRtX64Mat.fn.f344] [lkFkRtX64_h344] =
    .ok (lkFkRtX64_c344, [(lkFkRtX64Mat.fn.f344.name, lkFkRtX64_b344)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext344 [] 0
    lkFkRtX64Mat.fn.f344 lkFkRtX64Mat.flat.f344 rfl
    lkFkRtX64_h344 lkFkRtX64_c344 lkFkRtX64_b344 (by t_kernel_rfl)

theorem lkFkRtX64_cm360 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext360 [] 0
      [lkFkRtX64Mat.fn.f360] [lkFkRtX64_h360] =
    .ok (lkFkRtX64_c360, [(lkFkRtX64Mat.fn.f360.name, lkFkRtX64_b360)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext360 [] 0
    lkFkRtX64Mat.fn.f360 lkFkRtX64Mat.flat.f360 rfl
    lkFkRtX64_h360 lkFkRtX64_c360 lkFkRtX64_b360 (by t_kernel_rfl)

theorem lkFkRtX64_cm376 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext376 [] 0
      [lkFkRtX64Mat.fn.f376] [lkFkRtX64_h376] =
    .ok (lkFkRtX64_c376, [(lkFkRtX64Mat.fn.f376.name, lkFkRtX64_b376)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext376 [] 0
    lkFkRtX64Mat.fn.f376 lkFkRtX64Mat.flat.f376 rfl
    lkFkRtX64_h376 lkFkRtX64_c376 lkFkRtX64_b376 (by t_kernel_rfl)

theorem lkFkRtX64_cm392 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext392 [] 0
      [lkFkRtX64Mat.fn.f392] [lkFkRtX64_h392] =
    .ok (lkFkRtX64_c392, [(lkFkRtX64Mat.fn.f392.name, lkFkRtX64_b392)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext392 [] 0
    lkFkRtX64Mat.fn.f392 lkFkRtX64Mat.flat.f392 rfl
    lkFkRtX64_h392 lkFkRtX64_c392 lkFkRtX64_b392 (by t_kernel_rfl)

theorem lkFkRtX64_cm408 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext408 [] 0
      [lkFkRtX64Mat.fn.f408] [lkFkRtX64_h408] =
    .ok (lkFkRtX64_c408, [(lkFkRtX64Mat.fn.f408.name, lkFkRtX64_b408)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext408 [] 0
    lkFkRtX64Mat.fn.f408 lkFkRtX64Mat.flat.f408 rfl
    lkFkRtX64_h408 lkFkRtX64_c408 lkFkRtX64_b408 (by t_kernel_rfl)

theorem lkFkRtX64_cm424 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext424 [] 0
      [lkFkRtX64Mat.fn.f424] [lkFkRtX64_h424] =
    .ok (lkFkRtX64_c424, [(lkFkRtX64Mat.fn.f424.name, lkFkRtX64_b424)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext424 [] 0
    lkFkRtX64Mat.fn.f424 lkFkRtX64Mat.flat.f424 rfl
    lkFkRtX64_h424 lkFkRtX64_c424 lkFkRtX64_b424 (by t_kernel_rfl)

end LeanQbeTest.T.Lk3cFullKernelX64RtS8
