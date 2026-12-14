/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbeTest.T.Lk3cFullKernelArm64RtPlan
import LeanQbe.T.Examples.LeanKernel.FullKernelElf

/-! Arm64 `Rt` kernel-check shard `15/16` (`27` fns). -/

set_option autoImplicit false

public section

namespace LeanQbeTest.T.Lk3cFullKernelArm64RtS15

open LeanQbe.T LeanQbe.T.Arm64 LeanQbe.T.Examples.LeanKernel.FullKernelElf
open LeanQbeTest.T.Lk3cFullKernelArm64RtPlan

theorem lkFkRtArm64_cm15 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext15 [] 0
      [lkFkRtArm64Mat.fn.f15] [lkFkRtArm64_h15] =
    .ok (lkFkRtArm64_c15, [(lkFkRtArm64Mat.fn.f15.name, lkFkRtArm64_b15)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext15 [] 0
    lkFkRtArm64Mat.fn.f15 lkFkRtArm64Mat.flat.f15 rfl
    lkFkRtArm64_h15 lkFkRtArm64_c15 lkFkRtArm64_b15 (by t_kernel_rfl)

theorem lkFkRtArm64_cm31 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext31 [] 0
      [lkFkRtArm64Mat.fn.f31] [lkFkRtArm64_h31] =
    .ok (lkFkRtArm64_c31, [(lkFkRtArm64Mat.fn.f31.name, lkFkRtArm64_b31)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext31 [] 0
    lkFkRtArm64Mat.fn.f31 lkFkRtArm64Mat.flat.f31 rfl
    lkFkRtArm64_h31 lkFkRtArm64_c31 lkFkRtArm64_b31 (by t_kernel_rfl)

theorem lkFkRtArm64_cm47 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext47 [] 0
      [lkFkRtArm64Mat.fn.f47] [lkFkRtArm64_h47] =
    .ok (lkFkRtArm64_c47, [(lkFkRtArm64Mat.fn.f47.name, lkFkRtArm64_b47)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext47 [] 0
    lkFkRtArm64Mat.fn.f47 lkFkRtArm64Mat.flat.f47 rfl
    lkFkRtArm64_h47 lkFkRtArm64_c47 lkFkRtArm64_b47 (by t_kernel_rfl)

theorem lkFkRtArm64_cm63 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext63 [] 0
      [lkFkRtArm64Mat.fn.f63] [lkFkRtArm64_h63] =
    .ok (lkFkRtArm64_c63, [(lkFkRtArm64Mat.fn.f63.name, lkFkRtArm64_b63)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext63 [] 0
    lkFkRtArm64Mat.fn.f63 lkFkRtArm64Mat.flat.f63 rfl
    lkFkRtArm64_h63 lkFkRtArm64_c63 lkFkRtArm64_b63 (by t_kernel_rfl)

theorem lkFkRtArm64_cm79 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext79 [] 0
      [lkFkRtArm64Mat.fn.f79] [lkFkRtArm64_h79] =
    .ok (lkFkRtArm64_c79, [(lkFkRtArm64Mat.fn.f79.name, lkFkRtArm64_b79)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext79 [] 0
    lkFkRtArm64Mat.fn.f79 lkFkRtArm64Mat.flat.f79 rfl
    lkFkRtArm64_h79 lkFkRtArm64_c79 lkFkRtArm64_b79 (by t_kernel_rfl)

theorem lkFkRtArm64_cm95 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext95 [] 0
      [lkFkRtArm64Mat.fn.f95] [lkFkRtArm64_h95] =
    .ok (lkFkRtArm64_c95, [(lkFkRtArm64Mat.fn.f95.name, lkFkRtArm64_b95)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext95 [] 0
    lkFkRtArm64Mat.fn.f95 lkFkRtArm64Mat.flat.f95 rfl
    lkFkRtArm64_h95 lkFkRtArm64_c95 lkFkRtArm64_b95 (by t_kernel_rfl)

theorem lkFkRtArm64_cm111 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext111 [] 0
      [lkFkRtArm64Mat.fn.f111] [lkFkRtArm64_h111] =
    .ok (lkFkRtArm64_c111, [(lkFkRtArm64Mat.fn.f111.name, lkFkRtArm64_b111)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext111 [] 0
    lkFkRtArm64Mat.fn.f111 lkFkRtArm64Mat.flat.f111 rfl
    lkFkRtArm64_h111 lkFkRtArm64_c111 lkFkRtArm64_b111 (by t_kernel_rfl)

theorem lkFkRtArm64_cm127 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext127 [] 0
      [lkFkRtArm64Mat.fn.f127] [lkFkRtArm64_h127] =
    .ok (lkFkRtArm64_c127, [(lkFkRtArm64Mat.fn.f127.name, lkFkRtArm64_b127)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext127 [] 0
    lkFkRtArm64Mat.fn.f127 lkFkRtArm64Mat.flat.f127 rfl
    lkFkRtArm64_h127 lkFkRtArm64_c127 lkFkRtArm64_b127 (by t_kernel_rfl)

theorem lkFkRtArm64_cm143 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext143 [] 0
      [lkFkRtArm64Mat.fn.f143] [lkFkRtArm64_h143] =
    .ok (lkFkRtArm64_c143, [(lkFkRtArm64Mat.fn.f143.name, lkFkRtArm64_b143)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext143 [] 0
    lkFkRtArm64Mat.fn.f143 lkFkRtArm64Mat.flat.f143 rfl
    lkFkRtArm64_h143 lkFkRtArm64_c143 lkFkRtArm64_b143 (by t_kernel_rfl)

theorem lkFkRtArm64_cm159 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext159 [] 0
      [lkFkRtArm64Mat.fn.f159] [lkFkRtArm64_h159] =
    .ok (lkFkRtArm64_c159, [(lkFkRtArm64Mat.fn.f159.name, lkFkRtArm64_b159)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext159 [] 0
    lkFkRtArm64Mat.fn.f159 lkFkRtArm64Mat.flat.f159 rfl
    lkFkRtArm64_h159 lkFkRtArm64_c159 lkFkRtArm64_b159 (by t_kernel_rfl)

theorem lkFkRtArm64_cm175 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext175 [] 0
      [lkFkRtArm64Mat.fn.f175] [lkFkRtArm64_h175] =
    .ok (lkFkRtArm64_c175, [(lkFkRtArm64Mat.fn.f175.name, lkFkRtArm64_b175)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext175 [] 0
    lkFkRtArm64Mat.fn.f175 lkFkRtArm64Mat.flat.f175 rfl
    lkFkRtArm64_h175 lkFkRtArm64_c175 lkFkRtArm64_b175 (by t_kernel_rfl)

theorem lkFkRtArm64_cm191 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext191 [] 0
      [lkFkRtArm64Mat.fn.f191] [lkFkRtArm64_h191] =
    .ok (lkFkRtArm64_c191, [(lkFkRtArm64Mat.fn.f191.name, lkFkRtArm64_b191)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext191 [] 0
    lkFkRtArm64Mat.fn.f191 lkFkRtArm64Mat.flat.f191 rfl
    lkFkRtArm64_h191 lkFkRtArm64_c191 lkFkRtArm64_b191 (by t_kernel_rfl)

theorem lkFkRtArm64_cm207 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext207 [] 0
      [lkFkRtArm64Mat.fn.f207] [lkFkRtArm64_h207] =
    .ok (lkFkRtArm64_c207, [(lkFkRtArm64Mat.fn.f207.name, lkFkRtArm64_b207)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext207 [] 0
    lkFkRtArm64Mat.fn.f207 lkFkRtArm64Mat.flat.f207 rfl
    lkFkRtArm64_h207 lkFkRtArm64_c207 lkFkRtArm64_b207 (by t_kernel_rfl)

theorem lkFkRtArm64_cm223 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext223 [] 0
      [lkFkRtArm64Mat.fn.f223] [lkFkRtArm64_h223] =
    .ok (lkFkRtArm64_c223, [(lkFkRtArm64Mat.fn.f223.name, lkFkRtArm64_b223)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext223 [] 0
    lkFkRtArm64Mat.fn.f223 lkFkRtArm64Mat.flat.f223 rfl
    lkFkRtArm64_h223 lkFkRtArm64_c223 lkFkRtArm64_b223 (by t_kernel_rfl)

theorem lkFkRtArm64_cm239 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext239 [] 0
      [lkFkRtArm64Mat.fn.f239] [lkFkRtArm64_h239] =
    .ok (lkFkRtArm64_c239, [(lkFkRtArm64Mat.fn.f239.name, lkFkRtArm64_b239)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext239 [] 0
    lkFkRtArm64Mat.fn.f239 lkFkRtArm64Mat.flat.f239 rfl
    lkFkRtArm64_h239 lkFkRtArm64_c239 lkFkRtArm64_b239 (by t_kernel_rfl)

theorem lkFkRtArm64_cm255 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext255 [] 0
      [lkFkRtArm64Mat.fn.f255] [lkFkRtArm64_h255] =
    .ok (lkFkRtArm64_c255, [(lkFkRtArm64Mat.fn.f255.name, lkFkRtArm64_b255)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext255 [] 0
    lkFkRtArm64Mat.fn.f255 lkFkRtArm64Mat.flat.f255 rfl
    lkFkRtArm64_h255 lkFkRtArm64_c255 lkFkRtArm64_b255 (by t_kernel_rfl)

theorem lkFkRtArm64_cm271 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext271 [] 0
      [lkFkRtArm64Mat.fn.f271] [lkFkRtArm64_h271] =
    .ok (lkFkRtArm64_c271, [(lkFkRtArm64Mat.fn.f271.name, lkFkRtArm64_b271)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext271 [] 0
    lkFkRtArm64Mat.fn.f271 lkFkRtArm64Mat.flat.f271 rfl
    lkFkRtArm64_h271 lkFkRtArm64_c271 lkFkRtArm64_b271 (by t_kernel_rfl)

theorem lkFkRtArm64_cm287 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext287 [] 0
      [lkFkRtArm64Mat.fn.f287] [lkFkRtArm64_h287] =
    .ok (lkFkRtArm64_c287, [(lkFkRtArm64Mat.fn.f287.name, lkFkRtArm64_b287)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext287 [] 0
    lkFkRtArm64Mat.fn.f287 lkFkRtArm64Mat.flat.f287 rfl
    lkFkRtArm64_h287 lkFkRtArm64_c287 lkFkRtArm64_b287 (by t_kernel_rfl)

theorem lkFkRtArm64_cm303 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext303 [] 0
      [lkFkRtArm64Mat.fn.f303] [lkFkRtArm64_h303] =
    .ok (lkFkRtArm64_c303, [(lkFkRtArm64Mat.fn.f303.name, lkFkRtArm64_b303)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext303 [] 0
    lkFkRtArm64Mat.fn.f303 lkFkRtArm64Mat.flat.f303 rfl
    lkFkRtArm64_h303 lkFkRtArm64_c303 lkFkRtArm64_b303 (by t_kernel_rfl)

theorem lkFkRtArm64_cm319 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext319 [] 0
      [lkFkRtArm64Mat.fn.f319] [lkFkRtArm64_h319] =
    .ok (lkFkRtArm64_c319, [(lkFkRtArm64Mat.fn.f319.name, lkFkRtArm64_b319)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext319 [] 0
    lkFkRtArm64Mat.fn.f319 lkFkRtArm64Mat.flat.f319 rfl
    lkFkRtArm64_h319 lkFkRtArm64_c319 lkFkRtArm64_b319 (by t_kernel_rfl)

theorem lkFkRtArm64_cm335 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext335 [] 0
      [lkFkRtArm64Mat.fn.f335] [lkFkRtArm64_h335] =
    .ok (lkFkRtArm64_c335, [(lkFkRtArm64Mat.fn.f335.name, lkFkRtArm64_b335)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext335 [] 0
    lkFkRtArm64Mat.fn.f335 lkFkRtArm64Mat.flat.f335 rfl
    lkFkRtArm64_h335 lkFkRtArm64_c335 lkFkRtArm64_b335 (by t_kernel_rfl)

theorem lkFkRtArm64_cm351 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext351 [] 0
      [lkFkRtArm64Mat.fn.f351] [lkFkRtArm64_h351] =
    .ok (lkFkRtArm64_c351, [(lkFkRtArm64Mat.fn.f351.name, lkFkRtArm64_b351)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext351 [] 0
    lkFkRtArm64Mat.fn.f351 lkFkRtArm64Mat.flat.f351 rfl
    lkFkRtArm64_h351 lkFkRtArm64_c351 lkFkRtArm64_b351 (by t_kernel_rfl)

theorem lkFkRtArm64_cm367 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext367 [] 0
      [lkFkRtArm64Mat.fn.f367] [lkFkRtArm64_h367] =
    .ok (lkFkRtArm64_c367, [(lkFkRtArm64Mat.fn.f367.name, lkFkRtArm64_b367)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext367 [] 0
    lkFkRtArm64Mat.fn.f367 lkFkRtArm64Mat.flat.f367 rfl
    lkFkRtArm64_h367 lkFkRtArm64_c367 lkFkRtArm64_b367 (by t_kernel_rfl)

theorem lkFkRtArm64_cm383 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext383 [] 0
      [lkFkRtArm64Mat.fn.f383] [lkFkRtArm64_h383] =
    .ok (lkFkRtArm64_c383, [(lkFkRtArm64Mat.fn.f383.name, lkFkRtArm64_b383)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext383 [] 0
    lkFkRtArm64Mat.fn.f383 lkFkRtArm64Mat.flat.f383 rfl
    lkFkRtArm64_h383 lkFkRtArm64_c383 lkFkRtArm64_b383 (by t_kernel_rfl)

theorem lkFkRtArm64_cm399 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext399 [] 0
      [lkFkRtArm64Mat.fn.f399] [lkFkRtArm64_h399] =
    .ok (lkFkRtArm64_c399, [(lkFkRtArm64Mat.fn.f399.name, lkFkRtArm64_b399)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext399 [] 0
    lkFkRtArm64Mat.fn.f399 lkFkRtArm64Mat.flat.f399 rfl
    lkFkRtArm64_h399 lkFkRtArm64_c399 lkFkRtArm64_b399 (by t_kernel_rfl)

theorem lkFkRtArm64_cm415 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext415 [] 0
      [lkFkRtArm64Mat.fn.f415] [lkFkRtArm64_h415] =
    .ok (lkFkRtArm64_c415, [(lkFkRtArm64Mat.fn.f415.name, lkFkRtArm64_b415)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext415 [] 0
    lkFkRtArm64Mat.fn.f415 lkFkRtArm64Mat.flat.f415 rfl
    lkFkRtArm64_h415 lkFkRtArm64_c415 lkFkRtArm64_b415 (by t_kernel_rfl)

theorem lkFkRtArm64_cm431 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext431 [] 0
      [lkFkRtArm64Mat.fn.f431] [lkFkRtArm64_h431] =
    .ok (lkFkRtArm64_c431, [(lkFkRtArm64Mat.fn.f431.name, lkFkRtArm64_b431)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext431 [] 0
    lkFkRtArm64Mat.fn.f431 lkFkRtArm64Mat.flat.f431 rfl
    lkFkRtArm64_h431 lkFkRtArm64_c431 lkFkRtArm64_b431 (by t_kernel_rfl)

end LeanQbeTest.T.Lk3cFullKernelArm64RtS15
