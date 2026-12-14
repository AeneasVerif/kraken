/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbeTest.T.Lk3cFullKernelX64RtPlan
import LeanQbe.T.Examples.LeanKernel.FullKernelElf

/-! X64 `Rt` kernel-check shard `15/16` (`27` fns). -/

set_option autoImplicit false

public section

namespace LeanQbeTest.T.Lk3cFullKernelX64RtS15

open LeanQbe.T LeanQbe.T.Amd64 LeanQbe.T.Examples.LeanKernel.FullKernelElf
open LeanQbeTest.T.Lk3cFullKernelX64RtPlan

theorem lkFkRtX64_cm15 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext15 [] 0
      [lkFkRtX64Mat.fn.f15] [lkFkRtX64_h15] =
    .ok (lkFkRtX64_c15, [(lkFkRtX64Mat.fn.f15.name, lkFkRtX64_b15)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext15 [] 0
    lkFkRtX64Mat.fn.f15 lkFkRtX64Mat.flat.f15 rfl
    lkFkRtX64_h15 lkFkRtX64_c15 lkFkRtX64_b15 (by t_kernel_rfl)

theorem lkFkRtX64_cm31 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext31 [] 0
      [lkFkRtX64Mat.fn.f31] [lkFkRtX64_h31] =
    .ok (lkFkRtX64_c31, [(lkFkRtX64Mat.fn.f31.name, lkFkRtX64_b31)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext31 [] 0
    lkFkRtX64Mat.fn.f31 lkFkRtX64Mat.flat.f31 rfl
    lkFkRtX64_h31 lkFkRtX64_c31 lkFkRtX64_b31 (by t_kernel_rfl)

theorem lkFkRtX64_cm47 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext47 [] 0
      [lkFkRtX64Mat.fn.f47] [lkFkRtX64_h47] =
    .ok (lkFkRtX64_c47, [(lkFkRtX64Mat.fn.f47.name, lkFkRtX64_b47)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext47 [] 0
    lkFkRtX64Mat.fn.f47 lkFkRtX64Mat.flat.f47 rfl
    lkFkRtX64_h47 lkFkRtX64_c47 lkFkRtX64_b47 (by t_kernel_rfl)

theorem lkFkRtX64_cm63 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext63 [] 0
      [lkFkRtX64Mat.fn.f63] [lkFkRtX64_h63] =
    .ok (lkFkRtX64_c63, [(lkFkRtX64Mat.fn.f63.name, lkFkRtX64_b63)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext63 [] 0
    lkFkRtX64Mat.fn.f63 lkFkRtX64Mat.flat.f63 rfl
    lkFkRtX64_h63 lkFkRtX64_c63 lkFkRtX64_b63 (by t_kernel_rfl)

theorem lkFkRtX64_cm79 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext79 [] 0
      [lkFkRtX64Mat.fn.f79] [lkFkRtX64_h79] =
    .ok (lkFkRtX64_c79, [(lkFkRtX64Mat.fn.f79.name, lkFkRtX64_b79)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext79 [] 0
    lkFkRtX64Mat.fn.f79 lkFkRtX64Mat.flat.f79 rfl
    lkFkRtX64_h79 lkFkRtX64_c79 lkFkRtX64_b79 (by t_kernel_rfl)

theorem lkFkRtX64_cm95 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext95 [] 0
      [lkFkRtX64Mat.fn.f95] [lkFkRtX64_h95] =
    .ok (lkFkRtX64_c95, [(lkFkRtX64Mat.fn.f95.name, lkFkRtX64_b95)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext95 [] 0
    lkFkRtX64Mat.fn.f95 lkFkRtX64Mat.flat.f95 rfl
    lkFkRtX64_h95 lkFkRtX64_c95 lkFkRtX64_b95 (by t_kernel_rfl)

theorem lkFkRtX64_cm111 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext111 [] 0
      [lkFkRtX64Mat.fn.f111] [lkFkRtX64_h111] =
    .ok (lkFkRtX64_c111, [(lkFkRtX64Mat.fn.f111.name, lkFkRtX64_b111)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext111 [] 0
    lkFkRtX64Mat.fn.f111 lkFkRtX64Mat.flat.f111 rfl
    lkFkRtX64_h111 lkFkRtX64_c111 lkFkRtX64_b111 (by t_kernel_rfl)

theorem lkFkRtX64_cm127 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext127 [] 0
      [lkFkRtX64Mat.fn.f127] [lkFkRtX64_h127] =
    .ok (lkFkRtX64_c127, [(lkFkRtX64Mat.fn.f127.name, lkFkRtX64_b127)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext127 [] 0
    lkFkRtX64Mat.fn.f127 lkFkRtX64Mat.flat.f127 rfl
    lkFkRtX64_h127 lkFkRtX64_c127 lkFkRtX64_b127 (by t_kernel_rfl)

theorem lkFkRtX64_cm143 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext143 [] 0
      [lkFkRtX64Mat.fn.f143] [lkFkRtX64_h143] =
    .ok (lkFkRtX64_c143, [(lkFkRtX64Mat.fn.f143.name, lkFkRtX64_b143)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext143 [] 0
    lkFkRtX64Mat.fn.f143 lkFkRtX64Mat.flat.f143 rfl
    lkFkRtX64_h143 lkFkRtX64_c143 lkFkRtX64_b143 (by t_kernel_rfl)

theorem lkFkRtX64_cm159 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext159 [] 0
      [lkFkRtX64Mat.fn.f159] [lkFkRtX64_h159] =
    .ok (lkFkRtX64_c159, [(lkFkRtX64Mat.fn.f159.name, lkFkRtX64_b159)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext159 [] 0
    lkFkRtX64Mat.fn.f159 lkFkRtX64Mat.flat.f159 rfl
    lkFkRtX64_h159 lkFkRtX64_c159 lkFkRtX64_b159 (by t_kernel_rfl)

theorem lkFkRtX64_cm175 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext175 [] 0
      [lkFkRtX64Mat.fn.f175] [lkFkRtX64_h175] =
    .ok (lkFkRtX64_c175, [(lkFkRtX64Mat.fn.f175.name, lkFkRtX64_b175)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext175 [] 0
    lkFkRtX64Mat.fn.f175 lkFkRtX64Mat.flat.f175 rfl
    lkFkRtX64_h175 lkFkRtX64_c175 lkFkRtX64_b175 (by t_kernel_rfl)

theorem lkFkRtX64_cm191 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext191 [] 0
      [lkFkRtX64Mat.fn.f191] [lkFkRtX64_h191] =
    .ok (lkFkRtX64_c191, [(lkFkRtX64Mat.fn.f191.name, lkFkRtX64_b191)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext191 [] 0
    lkFkRtX64Mat.fn.f191 lkFkRtX64Mat.flat.f191 rfl
    lkFkRtX64_h191 lkFkRtX64_c191 lkFkRtX64_b191 (by t_kernel_rfl)

theorem lkFkRtX64_cm207 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext207 [] 0
      [lkFkRtX64Mat.fn.f207] [lkFkRtX64_h207] =
    .ok (lkFkRtX64_c207, [(lkFkRtX64Mat.fn.f207.name, lkFkRtX64_b207)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext207 [] 0
    lkFkRtX64Mat.fn.f207 lkFkRtX64Mat.flat.f207 rfl
    lkFkRtX64_h207 lkFkRtX64_c207 lkFkRtX64_b207 (by t_kernel_rfl)

theorem lkFkRtX64_cm223 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext223 [] 0
      [lkFkRtX64Mat.fn.f223] [lkFkRtX64_h223] =
    .ok (lkFkRtX64_c223, [(lkFkRtX64Mat.fn.f223.name, lkFkRtX64_b223)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext223 [] 0
    lkFkRtX64Mat.fn.f223 lkFkRtX64Mat.flat.f223 rfl
    lkFkRtX64_h223 lkFkRtX64_c223 lkFkRtX64_b223 (by t_kernel_rfl)

theorem lkFkRtX64_cm239 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext239 [] 0
      [lkFkRtX64Mat.fn.f239] [lkFkRtX64_h239] =
    .ok (lkFkRtX64_c239, [(lkFkRtX64Mat.fn.f239.name, lkFkRtX64_b239)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext239 [] 0
    lkFkRtX64Mat.fn.f239 lkFkRtX64Mat.flat.f239 rfl
    lkFkRtX64_h239 lkFkRtX64_c239 lkFkRtX64_b239 (by t_kernel_rfl)

theorem lkFkRtX64_cm255 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext255 [] 0
      [lkFkRtX64Mat.fn.f255] [lkFkRtX64_h255] =
    .ok (lkFkRtX64_c255, [(lkFkRtX64Mat.fn.f255.name, lkFkRtX64_b255)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext255 [] 0
    lkFkRtX64Mat.fn.f255 lkFkRtX64Mat.flat.f255 rfl
    lkFkRtX64_h255 lkFkRtX64_c255 lkFkRtX64_b255 (by t_kernel_rfl)

theorem lkFkRtX64_cm271 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext271 [] 0
      [lkFkRtX64Mat.fn.f271] [lkFkRtX64_h271] =
    .ok (lkFkRtX64_c271, [(lkFkRtX64Mat.fn.f271.name, lkFkRtX64_b271)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext271 [] 0
    lkFkRtX64Mat.fn.f271 lkFkRtX64Mat.flat.f271 rfl
    lkFkRtX64_h271 lkFkRtX64_c271 lkFkRtX64_b271 (by t_kernel_rfl)

theorem lkFkRtX64_cm287 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext287 [] 0
      [lkFkRtX64Mat.fn.f287] [lkFkRtX64_h287] =
    .ok (lkFkRtX64_c287, [(lkFkRtX64Mat.fn.f287.name, lkFkRtX64_b287)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext287 [] 0
    lkFkRtX64Mat.fn.f287 lkFkRtX64Mat.flat.f287 rfl
    lkFkRtX64_h287 lkFkRtX64_c287 lkFkRtX64_b287 (by t_kernel_rfl)

theorem lkFkRtX64_cm303 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext303 [] 0
      [lkFkRtX64Mat.fn.f303] [lkFkRtX64_h303] =
    .ok (lkFkRtX64_c303, [(lkFkRtX64Mat.fn.f303.name, lkFkRtX64_b303)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext303 [] 0
    lkFkRtX64Mat.fn.f303 lkFkRtX64Mat.flat.f303 rfl
    lkFkRtX64_h303 lkFkRtX64_c303 lkFkRtX64_b303 (by t_kernel_rfl)

theorem lkFkRtX64_cm319 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext319 [] 0
      [lkFkRtX64Mat.fn.f319] [lkFkRtX64_h319] =
    .ok (lkFkRtX64_c319, [(lkFkRtX64Mat.fn.f319.name, lkFkRtX64_b319)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext319 [] 0
    lkFkRtX64Mat.fn.f319 lkFkRtX64Mat.flat.f319 rfl
    lkFkRtX64_h319 lkFkRtX64_c319 lkFkRtX64_b319 (by t_kernel_rfl)

theorem lkFkRtX64_cm335 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext335 [] 0
      [lkFkRtX64Mat.fn.f335] [lkFkRtX64_h335] =
    .ok (lkFkRtX64_c335, [(lkFkRtX64Mat.fn.f335.name, lkFkRtX64_b335)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext335 [] 0
    lkFkRtX64Mat.fn.f335 lkFkRtX64Mat.flat.f335 rfl
    lkFkRtX64_h335 lkFkRtX64_c335 lkFkRtX64_b335 (by t_kernel_rfl)

theorem lkFkRtX64_cm351 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext351 [] 0
      [lkFkRtX64Mat.fn.f351] [lkFkRtX64_h351] =
    .ok (lkFkRtX64_c351, [(lkFkRtX64Mat.fn.f351.name, lkFkRtX64_b351)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext351 [] 0
    lkFkRtX64Mat.fn.f351 lkFkRtX64Mat.flat.f351 rfl
    lkFkRtX64_h351 lkFkRtX64_c351 lkFkRtX64_b351 (by t_kernel_rfl)

theorem lkFkRtX64_cm367 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext367 [] 0
      [lkFkRtX64Mat.fn.f367] [lkFkRtX64_h367] =
    .ok (lkFkRtX64_c367, [(lkFkRtX64Mat.fn.f367.name, lkFkRtX64_b367)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext367 [] 0
    lkFkRtX64Mat.fn.f367 lkFkRtX64Mat.flat.f367 rfl
    lkFkRtX64_h367 lkFkRtX64_c367 lkFkRtX64_b367 (by t_kernel_rfl)

theorem lkFkRtX64_cm383 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext383 [] 0
      [lkFkRtX64Mat.fn.f383] [lkFkRtX64_h383] =
    .ok (lkFkRtX64_c383, [(lkFkRtX64Mat.fn.f383.name, lkFkRtX64_b383)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext383 [] 0
    lkFkRtX64Mat.fn.f383 lkFkRtX64Mat.flat.f383 rfl
    lkFkRtX64_h383 lkFkRtX64_c383 lkFkRtX64_b383 (by t_kernel_rfl)

theorem lkFkRtX64_cm399 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext399 [] 0
      [lkFkRtX64Mat.fn.f399] [lkFkRtX64_h399] =
    .ok (lkFkRtX64_c399, [(lkFkRtX64Mat.fn.f399.name, lkFkRtX64_b399)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext399 [] 0
    lkFkRtX64Mat.fn.f399 lkFkRtX64Mat.flat.f399 rfl
    lkFkRtX64_h399 lkFkRtX64_c399 lkFkRtX64_b399 (by t_kernel_rfl)

theorem lkFkRtX64_cm415 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext415 [] 0
      [lkFkRtX64Mat.fn.f415] [lkFkRtX64_h415] =
    .ok (lkFkRtX64_c415, [(lkFkRtX64Mat.fn.f415.name, lkFkRtX64_b415)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext415 [] 0
    lkFkRtX64Mat.fn.f415 lkFkRtX64Mat.flat.f415 rfl
    lkFkRtX64_h415 lkFkRtX64_c415 lkFkRtX64_b415 (by t_kernel_rfl)

theorem lkFkRtX64_cm431 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext431 [] 0
      [lkFkRtX64Mat.fn.f431] [lkFkRtX64_h431] =
    .ok (lkFkRtX64_c431, [(lkFkRtX64Mat.fn.f431.name, lkFkRtX64_b431)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext431 [] 0
    lkFkRtX64Mat.fn.f431 lkFkRtX64Mat.flat.f431 rfl
    lkFkRtX64_h431 lkFkRtX64_c431 lkFkRtX64_b431 (by t_kernel_rfl)

end LeanQbeTest.T.Lk3cFullKernelX64RtS15
