/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbeTest.T.Lk3cFullKernelArm64RtPlan
import LeanQbe.T.Examples.LeanKernel.FullKernelElf

/-! Arm64 `Rt` kernel-check shard `8/16` (`27` fns). -/

set_option autoImplicit false

public section

namespace LeanQbeTest.T.Lk3cFullKernelArm64RtS8

open LeanQbe.T LeanQbe.T.Arm64 LeanQbe.T.Examples.LeanKernel.FullKernelElf
open LeanQbeTest.T.Lk3cFullKernelArm64RtPlan

theorem lkFkRtArm64_cm8 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext8 [] 0
      [lkFkRtArm64Mat.fn.f8] [lkFkRtArm64_h8] =
    .ok (lkFkRtArm64_c8, [(lkFkRtArm64Mat.fn.f8.name, lkFkRtArm64_b8)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext8 [] 0
    lkFkRtArm64Mat.fn.f8 lkFkRtArm64Mat.flat.f8 rfl
    lkFkRtArm64_h8 lkFkRtArm64_c8 lkFkRtArm64_b8 (by t_kernel_rfl)

theorem lkFkRtArm64_cm24 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext24 [] 0
      [lkFkRtArm64Mat.fn.f24] [lkFkRtArm64_h24] =
    .ok (lkFkRtArm64_c24, [(lkFkRtArm64Mat.fn.f24.name, lkFkRtArm64_b24)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext24 [] 0
    lkFkRtArm64Mat.fn.f24 lkFkRtArm64Mat.flat.f24 rfl
    lkFkRtArm64_h24 lkFkRtArm64_c24 lkFkRtArm64_b24 (by t_kernel_rfl)

theorem lkFkRtArm64_cm40 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext40 [] 0
      [lkFkRtArm64Mat.fn.f40] [lkFkRtArm64_h40] =
    .ok (lkFkRtArm64_c40, [(lkFkRtArm64Mat.fn.f40.name, lkFkRtArm64_b40)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext40 [] 0
    lkFkRtArm64Mat.fn.f40 lkFkRtArm64Mat.flat.f40 rfl
    lkFkRtArm64_h40 lkFkRtArm64_c40 lkFkRtArm64_b40 (by t_kernel_rfl)

theorem lkFkRtArm64_cm56 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext56 [] 0
      [lkFkRtArm64Mat.fn.f56] [lkFkRtArm64_h56] =
    .ok (lkFkRtArm64_c56, [(lkFkRtArm64Mat.fn.f56.name, lkFkRtArm64_b56)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext56 [] 0
    lkFkRtArm64Mat.fn.f56 lkFkRtArm64Mat.flat.f56 rfl
    lkFkRtArm64_h56 lkFkRtArm64_c56 lkFkRtArm64_b56 (by t_kernel_rfl)

theorem lkFkRtArm64_cm72 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext72 [] 0
      [lkFkRtArm64Mat.fn.f72] [lkFkRtArm64_h72] =
    .ok (lkFkRtArm64_c72, [(lkFkRtArm64Mat.fn.f72.name, lkFkRtArm64_b72)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext72 [] 0
    lkFkRtArm64Mat.fn.f72 lkFkRtArm64Mat.flat.f72 rfl
    lkFkRtArm64_h72 lkFkRtArm64_c72 lkFkRtArm64_b72 (by t_kernel_rfl)

theorem lkFkRtArm64_cm88 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext88 [] 0
      [lkFkRtArm64Mat.fn.f88] [lkFkRtArm64_h88] =
    .ok (lkFkRtArm64_c88, [(lkFkRtArm64Mat.fn.f88.name, lkFkRtArm64_b88)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext88 [] 0
    lkFkRtArm64Mat.fn.f88 lkFkRtArm64Mat.flat.f88 rfl
    lkFkRtArm64_h88 lkFkRtArm64_c88 lkFkRtArm64_b88 (by t_kernel_rfl)

theorem lkFkRtArm64_cm104 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext104 [] 0
      [lkFkRtArm64Mat.fn.f104] [lkFkRtArm64_h104] =
    .ok (lkFkRtArm64_c104, [(lkFkRtArm64Mat.fn.f104.name, lkFkRtArm64_b104)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext104 [] 0
    lkFkRtArm64Mat.fn.f104 lkFkRtArm64Mat.flat.f104 rfl
    lkFkRtArm64_h104 lkFkRtArm64_c104 lkFkRtArm64_b104 (by t_kernel_rfl)

theorem lkFkRtArm64_cm120 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext120 [] 0
      [lkFkRtArm64Mat.fn.f120] [lkFkRtArm64_h120] =
    .ok (lkFkRtArm64_c120, [(lkFkRtArm64Mat.fn.f120.name, lkFkRtArm64_b120)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext120 [] 0
    lkFkRtArm64Mat.fn.f120 lkFkRtArm64Mat.flat.f120 rfl
    lkFkRtArm64_h120 lkFkRtArm64_c120 lkFkRtArm64_b120 (by t_kernel_rfl)

theorem lkFkRtArm64_cm136 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext136 [] 0
      [lkFkRtArm64Mat.fn.f136] [lkFkRtArm64_h136] =
    .ok (lkFkRtArm64_c136, [(lkFkRtArm64Mat.fn.f136.name, lkFkRtArm64_b136)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext136 [] 0
    lkFkRtArm64Mat.fn.f136 lkFkRtArm64Mat.flat.f136 rfl
    lkFkRtArm64_h136 lkFkRtArm64_c136 lkFkRtArm64_b136 (by t_kernel_rfl)

theorem lkFkRtArm64_cm152 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext152 [] 0
      [lkFkRtArm64Mat.fn.f152] [lkFkRtArm64_h152] =
    .ok (lkFkRtArm64_c152, [(lkFkRtArm64Mat.fn.f152.name, lkFkRtArm64_b152)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext152 [] 0
    lkFkRtArm64Mat.fn.f152 lkFkRtArm64Mat.flat.f152 rfl
    lkFkRtArm64_h152 lkFkRtArm64_c152 lkFkRtArm64_b152 (by t_kernel_rfl)

theorem lkFkRtArm64_cm168 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext168 [] 0
      [lkFkRtArm64Mat.fn.f168] [lkFkRtArm64_h168] =
    .ok (lkFkRtArm64_c168, [(lkFkRtArm64Mat.fn.f168.name, lkFkRtArm64_b168)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext168 [] 0
    lkFkRtArm64Mat.fn.f168 lkFkRtArm64Mat.flat.f168 rfl
    lkFkRtArm64_h168 lkFkRtArm64_c168 lkFkRtArm64_b168 (by t_kernel_rfl)

theorem lkFkRtArm64_cm184 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext184 [] 0
      [lkFkRtArm64Mat.fn.f184] [lkFkRtArm64_h184] =
    .ok (lkFkRtArm64_c184, [(lkFkRtArm64Mat.fn.f184.name, lkFkRtArm64_b184)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext184 [] 0
    lkFkRtArm64Mat.fn.f184 lkFkRtArm64Mat.flat.f184 rfl
    lkFkRtArm64_h184 lkFkRtArm64_c184 lkFkRtArm64_b184 (by t_kernel_rfl)

theorem lkFkRtArm64_cm200 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext200 [] 0
      [lkFkRtArm64Mat.fn.f200] [lkFkRtArm64_h200] =
    .ok (lkFkRtArm64_c200, [(lkFkRtArm64Mat.fn.f200.name, lkFkRtArm64_b200)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext200 [] 0
    lkFkRtArm64Mat.fn.f200 lkFkRtArm64Mat.flat.f200 rfl
    lkFkRtArm64_h200 lkFkRtArm64_c200 lkFkRtArm64_b200 (by t_kernel_rfl)

theorem lkFkRtArm64_cm216 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext216 [] 0
      [lkFkRtArm64Mat.fn.f216] [lkFkRtArm64_h216] =
    .ok (lkFkRtArm64_c216, [(lkFkRtArm64Mat.fn.f216.name, lkFkRtArm64_b216)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext216 [] 0
    lkFkRtArm64Mat.fn.f216 lkFkRtArm64Mat.flat.f216 rfl
    lkFkRtArm64_h216 lkFkRtArm64_c216 lkFkRtArm64_b216 (by t_kernel_rfl)

theorem lkFkRtArm64_cm232 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext232 [] 0
      [lkFkRtArm64Mat.fn.f232] [lkFkRtArm64_h232] =
    .ok (lkFkRtArm64_c232, [(lkFkRtArm64Mat.fn.f232.name, lkFkRtArm64_b232)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext232 [] 0
    lkFkRtArm64Mat.fn.f232 lkFkRtArm64Mat.flat.f232 rfl
    lkFkRtArm64_h232 lkFkRtArm64_c232 lkFkRtArm64_b232 (by t_kernel_rfl)

theorem lkFkRtArm64_cm248 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext248 [] 0
      [lkFkRtArm64Mat.fn.f248] [lkFkRtArm64_h248] =
    .ok (lkFkRtArm64_c248, [(lkFkRtArm64Mat.fn.f248.name, lkFkRtArm64_b248)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext248 [] 0
    lkFkRtArm64Mat.fn.f248 lkFkRtArm64Mat.flat.f248 rfl
    lkFkRtArm64_h248 lkFkRtArm64_c248 lkFkRtArm64_b248 (by t_kernel_rfl)

theorem lkFkRtArm64_cm264 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext264 [] 0
      [lkFkRtArm64Mat.fn.f264] [lkFkRtArm64_h264] =
    .ok (lkFkRtArm64_c264, [(lkFkRtArm64Mat.fn.f264.name, lkFkRtArm64_b264)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext264 [] 0
    lkFkRtArm64Mat.fn.f264 lkFkRtArm64Mat.flat.f264 rfl
    lkFkRtArm64_h264 lkFkRtArm64_c264 lkFkRtArm64_b264 (by t_kernel_rfl)

theorem lkFkRtArm64_cm280 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext280 [] 0
      [lkFkRtArm64Mat.fn.f280] [lkFkRtArm64_h280] =
    .ok (lkFkRtArm64_c280, [(lkFkRtArm64Mat.fn.f280.name, lkFkRtArm64_b280)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext280 [] 0
    lkFkRtArm64Mat.fn.f280 lkFkRtArm64Mat.flat.f280 rfl
    lkFkRtArm64_h280 lkFkRtArm64_c280 lkFkRtArm64_b280 (by t_kernel_rfl)

theorem lkFkRtArm64_cm296 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext296 [] 0
      [lkFkRtArm64Mat.fn.f296] [lkFkRtArm64_h296] =
    .ok (lkFkRtArm64_c296, [(lkFkRtArm64Mat.fn.f296.name, lkFkRtArm64_b296)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext296 [] 0
    lkFkRtArm64Mat.fn.f296 lkFkRtArm64Mat.flat.f296 rfl
    lkFkRtArm64_h296 lkFkRtArm64_c296 lkFkRtArm64_b296 (by t_kernel_rfl)

theorem lkFkRtArm64_cm312 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext312 [] 0
      [lkFkRtArm64Mat.fn.f312] [lkFkRtArm64_h312] =
    .ok (lkFkRtArm64_c312, [(lkFkRtArm64Mat.fn.f312.name, lkFkRtArm64_b312)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext312 [] 0
    lkFkRtArm64Mat.fn.f312 lkFkRtArm64Mat.flat.f312 rfl
    lkFkRtArm64_h312 lkFkRtArm64_c312 lkFkRtArm64_b312 (by t_kernel_rfl)

theorem lkFkRtArm64_cm328 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext328 [] 0
      [lkFkRtArm64Mat.fn.f328] [lkFkRtArm64_h328] =
    .ok (lkFkRtArm64_c328, [(lkFkRtArm64Mat.fn.f328.name, lkFkRtArm64_b328)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext328 [] 0
    lkFkRtArm64Mat.fn.f328 lkFkRtArm64Mat.flat.f328 rfl
    lkFkRtArm64_h328 lkFkRtArm64_c328 lkFkRtArm64_b328 (by t_kernel_rfl)

theorem lkFkRtArm64_cm344 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext344 [] 0
      [lkFkRtArm64Mat.fn.f344] [lkFkRtArm64_h344] =
    .ok (lkFkRtArm64_c344, [(lkFkRtArm64Mat.fn.f344.name, lkFkRtArm64_b344)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext344 [] 0
    lkFkRtArm64Mat.fn.f344 lkFkRtArm64Mat.flat.f344 rfl
    lkFkRtArm64_h344 lkFkRtArm64_c344 lkFkRtArm64_b344 (by t_kernel_rfl)

theorem lkFkRtArm64_cm360 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext360 [] 0
      [lkFkRtArm64Mat.fn.f360] [lkFkRtArm64_h360] =
    .ok (lkFkRtArm64_c360, [(lkFkRtArm64Mat.fn.f360.name, lkFkRtArm64_b360)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext360 [] 0
    lkFkRtArm64Mat.fn.f360 lkFkRtArm64Mat.flat.f360 rfl
    lkFkRtArm64_h360 lkFkRtArm64_c360 lkFkRtArm64_b360 (by t_kernel_rfl)

theorem lkFkRtArm64_cm376 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext376 [] 0
      [lkFkRtArm64Mat.fn.f376] [lkFkRtArm64_h376] =
    .ok (lkFkRtArm64_c376, [(lkFkRtArm64Mat.fn.f376.name, lkFkRtArm64_b376)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext376 [] 0
    lkFkRtArm64Mat.fn.f376 lkFkRtArm64Mat.flat.f376 rfl
    lkFkRtArm64_h376 lkFkRtArm64_c376 lkFkRtArm64_b376 (by t_kernel_rfl)

theorem lkFkRtArm64_cm392 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext392 [] 0
      [lkFkRtArm64Mat.fn.f392] [lkFkRtArm64_h392] =
    .ok (lkFkRtArm64_c392, [(lkFkRtArm64Mat.fn.f392.name, lkFkRtArm64_b392)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext392 [] 0
    lkFkRtArm64Mat.fn.f392 lkFkRtArm64Mat.flat.f392 rfl
    lkFkRtArm64_h392 lkFkRtArm64_c392 lkFkRtArm64_b392 (by t_kernel_rfl)

theorem lkFkRtArm64_cm408 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext408 [] 0
      [lkFkRtArm64Mat.fn.f408] [lkFkRtArm64_h408] =
    .ok (lkFkRtArm64_c408, [(lkFkRtArm64Mat.fn.f408.name, lkFkRtArm64_b408)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext408 [] 0
    lkFkRtArm64Mat.fn.f408 lkFkRtArm64Mat.flat.f408 rfl
    lkFkRtArm64_h408 lkFkRtArm64_c408 lkFkRtArm64_b408 (by t_kernel_rfl)

theorem lkFkRtArm64_cm424 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext424 [] 0
      [lkFkRtArm64Mat.fn.f424] [lkFkRtArm64_h424] =
    .ok (lkFkRtArm64_c424, [(lkFkRtArm64Mat.fn.f424.name, lkFkRtArm64_b424)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext424 [] 0
    lkFkRtArm64Mat.fn.f424 lkFkRtArm64Mat.flat.f424 rfl
    lkFkRtArm64_h424 lkFkRtArm64_c424 lkFkRtArm64_b424 (by t_kernel_rfl)

end LeanQbeTest.T.Lk3cFullKernelArm64RtS8
