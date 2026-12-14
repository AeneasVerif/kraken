/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbeTest.T.Lk3cFullKernelArm64RtPlan
import LeanQbe.T.Examples.LeanKernel.FullKernelElf

/-! Arm64 `Rt` kernel-check shard `9/16` (`27` fns). -/

set_option autoImplicit false

public section

namespace LeanQbeTest.T.Lk3cFullKernelArm64RtS9

open LeanQbe.T LeanQbe.T.Arm64 LeanQbe.T.Examples.LeanKernel.FullKernelElf
open LeanQbeTest.T.Lk3cFullKernelArm64RtPlan

theorem lkFkRtArm64_cm9 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext9 [] 0
      [lkFkRtArm64Mat.fn.f9] [lkFkRtArm64_h9] =
    .ok (lkFkRtArm64_c9, [(lkFkRtArm64Mat.fn.f9.name, lkFkRtArm64_b9)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext9 [] 0
    lkFkRtArm64Mat.fn.f9 lkFkRtArm64Mat.flat.f9 rfl
    lkFkRtArm64_h9 lkFkRtArm64_c9 lkFkRtArm64_b9 (by t_kernel_rfl)

theorem lkFkRtArm64_cm25 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext25 [] 0
      [lkFkRtArm64Mat.fn.f25] [lkFkRtArm64_h25] =
    .ok (lkFkRtArm64_c25, [(lkFkRtArm64Mat.fn.f25.name, lkFkRtArm64_b25)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext25 [] 0
    lkFkRtArm64Mat.fn.f25 lkFkRtArm64Mat.flat.f25 rfl
    lkFkRtArm64_h25 lkFkRtArm64_c25 lkFkRtArm64_b25 (by t_kernel_rfl)

theorem lkFkRtArm64_cm41 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext41 [] 0
      [lkFkRtArm64Mat.fn.f41] [lkFkRtArm64_h41] =
    .ok (lkFkRtArm64_c41, [(lkFkRtArm64Mat.fn.f41.name, lkFkRtArm64_b41)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext41 [] 0
    lkFkRtArm64Mat.fn.f41 lkFkRtArm64Mat.flat.f41 rfl
    lkFkRtArm64_h41 lkFkRtArm64_c41 lkFkRtArm64_b41 (by t_kernel_rfl)

theorem lkFkRtArm64_cm57 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext57 [] 0
      [lkFkRtArm64Mat.fn.f57] [lkFkRtArm64_h57] =
    .ok (lkFkRtArm64_c57, [(lkFkRtArm64Mat.fn.f57.name, lkFkRtArm64_b57)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext57 [] 0
    lkFkRtArm64Mat.fn.f57 lkFkRtArm64Mat.flat.f57 rfl
    lkFkRtArm64_h57 lkFkRtArm64_c57 lkFkRtArm64_b57 (by t_kernel_rfl)

theorem lkFkRtArm64_cm73 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext73 [] 0
      [lkFkRtArm64Mat.fn.f73] [lkFkRtArm64_h73] =
    .ok (lkFkRtArm64_c73, [(lkFkRtArm64Mat.fn.f73.name, lkFkRtArm64_b73)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext73 [] 0
    lkFkRtArm64Mat.fn.f73 lkFkRtArm64Mat.flat.f73 rfl
    lkFkRtArm64_h73 lkFkRtArm64_c73 lkFkRtArm64_b73 (by t_kernel_rfl)

theorem lkFkRtArm64_cm89 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext89 [] 0
      [lkFkRtArm64Mat.fn.f89] [lkFkRtArm64_h89] =
    .ok (lkFkRtArm64_c89, [(lkFkRtArm64Mat.fn.f89.name, lkFkRtArm64_b89)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext89 [] 0
    lkFkRtArm64Mat.fn.f89 lkFkRtArm64Mat.flat.f89 rfl
    lkFkRtArm64_h89 lkFkRtArm64_c89 lkFkRtArm64_b89 (by t_kernel_rfl)

theorem lkFkRtArm64_cm105 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext105 [] 0
      [lkFkRtArm64Mat.fn.f105] [lkFkRtArm64_h105] =
    .ok (lkFkRtArm64_c105, [(lkFkRtArm64Mat.fn.f105.name, lkFkRtArm64_b105)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext105 [] 0
    lkFkRtArm64Mat.fn.f105 lkFkRtArm64Mat.flat.f105 rfl
    lkFkRtArm64_h105 lkFkRtArm64_c105 lkFkRtArm64_b105 (by t_kernel_rfl)

theorem lkFkRtArm64_cm121 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext121 [] 0
      [lkFkRtArm64Mat.fn.f121] [lkFkRtArm64_h121] =
    .ok (lkFkRtArm64_c121, [(lkFkRtArm64Mat.fn.f121.name, lkFkRtArm64_b121)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext121 [] 0
    lkFkRtArm64Mat.fn.f121 lkFkRtArm64Mat.flat.f121 rfl
    lkFkRtArm64_h121 lkFkRtArm64_c121 lkFkRtArm64_b121 (by t_kernel_rfl)

theorem lkFkRtArm64_cm137 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext137 [] 0
      [lkFkRtArm64Mat.fn.f137] [lkFkRtArm64_h137] =
    .ok (lkFkRtArm64_c137, [(lkFkRtArm64Mat.fn.f137.name, lkFkRtArm64_b137)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext137 [] 0
    lkFkRtArm64Mat.fn.f137 lkFkRtArm64Mat.flat.f137 rfl
    lkFkRtArm64_h137 lkFkRtArm64_c137 lkFkRtArm64_b137 (by t_kernel_rfl)

theorem lkFkRtArm64_cm153 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext153 [] 0
      [lkFkRtArm64Mat.fn.f153] [lkFkRtArm64_h153] =
    .ok (lkFkRtArm64_c153, [(lkFkRtArm64Mat.fn.f153.name, lkFkRtArm64_b153)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext153 [] 0
    lkFkRtArm64Mat.fn.f153 lkFkRtArm64Mat.flat.f153 rfl
    lkFkRtArm64_h153 lkFkRtArm64_c153 lkFkRtArm64_b153 (by t_kernel_rfl)

theorem lkFkRtArm64_cm169 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext169 [] 0
      [lkFkRtArm64Mat.fn.f169] [lkFkRtArm64_h169] =
    .ok (lkFkRtArm64_c169, [(lkFkRtArm64Mat.fn.f169.name, lkFkRtArm64_b169)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext169 [] 0
    lkFkRtArm64Mat.fn.f169 lkFkRtArm64Mat.flat.f169 rfl
    lkFkRtArm64_h169 lkFkRtArm64_c169 lkFkRtArm64_b169 (by t_kernel_rfl)

theorem lkFkRtArm64_cm185 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext185 [] 0
      [lkFkRtArm64Mat.fn.f185] [lkFkRtArm64_h185] =
    .ok (lkFkRtArm64_c185, [(lkFkRtArm64Mat.fn.f185.name, lkFkRtArm64_b185)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext185 [] 0
    lkFkRtArm64Mat.fn.f185 lkFkRtArm64Mat.flat.f185 rfl
    lkFkRtArm64_h185 lkFkRtArm64_c185 lkFkRtArm64_b185 (by t_kernel_rfl)

theorem lkFkRtArm64_cm201 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext201 [] 0
      [lkFkRtArm64Mat.fn.f201] [lkFkRtArm64_h201] =
    .ok (lkFkRtArm64_c201, [(lkFkRtArm64Mat.fn.f201.name, lkFkRtArm64_b201)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext201 [] 0
    lkFkRtArm64Mat.fn.f201 lkFkRtArm64Mat.flat.f201 rfl
    lkFkRtArm64_h201 lkFkRtArm64_c201 lkFkRtArm64_b201 (by t_kernel_rfl)

theorem lkFkRtArm64_cm217 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext217 [] 0
      [lkFkRtArm64Mat.fn.f217] [lkFkRtArm64_h217] =
    .ok (lkFkRtArm64_c217, [(lkFkRtArm64Mat.fn.f217.name, lkFkRtArm64_b217)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext217 [] 0
    lkFkRtArm64Mat.fn.f217 lkFkRtArm64Mat.flat.f217 rfl
    lkFkRtArm64_h217 lkFkRtArm64_c217 lkFkRtArm64_b217 (by t_kernel_rfl)

theorem lkFkRtArm64_cm233 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext233 [] 0
      [lkFkRtArm64Mat.fn.f233] [lkFkRtArm64_h233] =
    .ok (lkFkRtArm64_c233, [(lkFkRtArm64Mat.fn.f233.name, lkFkRtArm64_b233)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext233 [] 0
    lkFkRtArm64Mat.fn.f233 lkFkRtArm64Mat.flat.f233 rfl
    lkFkRtArm64_h233 lkFkRtArm64_c233 lkFkRtArm64_b233 (by t_kernel_rfl)

theorem lkFkRtArm64_cm249 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext249 [] 0
      [lkFkRtArm64Mat.fn.f249] [lkFkRtArm64_h249] =
    .ok (lkFkRtArm64_c249, [(lkFkRtArm64Mat.fn.f249.name, lkFkRtArm64_b249)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext249 [] 0
    lkFkRtArm64Mat.fn.f249 lkFkRtArm64Mat.flat.f249 rfl
    lkFkRtArm64_h249 lkFkRtArm64_c249 lkFkRtArm64_b249 (by t_kernel_rfl)

theorem lkFkRtArm64_cm265 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext265 [] 0
      [lkFkRtArm64Mat.fn.f265] [lkFkRtArm64_h265] =
    .ok (lkFkRtArm64_c265, [(lkFkRtArm64Mat.fn.f265.name, lkFkRtArm64_b265)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext265 [] 0
    lkFkRtArm64Mat.fn.f265 lkFkRtArm64Mat.flat.f265 rfl
    lkFkRtArm64_h265 lkFkRtArm64_c265 lkFkRtArm64_b265 (by t_kernel_rfl)

theorem lkFkRtArm64_cm281 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext281 [] 0
      [lkFkRtArm64Mat.fn.f281] [lkFkRtArm64_h281] =
    .ok (lkFkRtArm64_c281, [(lkFkRtArm64Mat.fn.f281.name, lkFkRtArm64_b281)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext281 [] 0
    lkFkRtArm64Mat.fn.f281 lkFkRtArm64Mat.flat.f281 rfl
    lkFkRtArm64_h281 lkFkRtArm64_c281 lkFkRtArm64_b281 (by t_kernel_rfl)

theorem lkFkRtArm64_cm297 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext297 [] 0
      [lkFkRtArm64Mat.fn.f297] [lkFkRtArm64_h297] =
    .ok (lkFkRtArm64_c297, [(lkFkRtArm64Mat.fn.f297.name, lkFkRtArm64_b297)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext297 [] 0
    lkFkRtArm64Mat.fn.f297 lkFkRtArm64Mat.flat.f297 rfl
    lkFkRtArm64_h297 lkFkRtArm64_c297 lkFkRtArm64_b297 (by t_kernel_rfl)

theorem lkFkRtArm64_cm313 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext313 [] 0
      [lkFkRtArm64Mat.fn.f313] [lkFkRtArm64_h313] =
    .ok (lkFkRtArm64_c313, [(lkFkRtArm64Mat.fn.f313.name, lkFkRtArm64_b313)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext313 [] 0
    lkFkRtArm64Mat.fn.f313 lkFkRtArm64Mat.flat.f313 rfl
    lkFkRtArm64_h313 lkFkRtArm64_c313 lkFkRtArm64_b313 (by t_kernel_rfl)

theorem lkFkRtArm64_cm329 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext329 [] 0
      [lkFkRtArm64Mat.fn.f329] [lkFkRtArm64_h329] =
    .ok (lkFkRtArm64_c329, [(lkFkRtArm64Mat.fn.f329.name, lkFkRtArm64_b329)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext329 [] 0
    lkFkRtArm64Mat.fn.f329 lkFkRtArm64Mat.flat.f329 rfl
    lkFkRtArm64_h329 lkFkRtArm64_c329 lkFkRtArm64_b329 (by t_kernel_rfl)

theorem lkFkRtArm64_cm345 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext345 [] 0
      [lkFkRtArm64Mat.fn.f345] [lkFkRtArm64_h345] =
    .ok (lkFkRtArm64_c345, [(lkFkRtArm64Mat.fn.f345.name, lkFkRtArm64_b345)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext345 [] 0
    lkFkRtArm64Mat.fn.f345 lkFkRtArm64Mat.flat.f345 rfl
    lkFkRtArm64_h345 lkFkRtArm64_c345 lkFkRtArm64_b345 (by t_kernel_rfl)

theorem lkFkRtArm64_cm361 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext361 [] 0
      [lkFkRtArm64Mat.fn.f361] [lkFkRtArm64_h361] =
    .ok (lkFkRtArm64_c361, [(lkFkRtArm64Mat.fn.f361.name, lkFkRtArm64_b361)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext361 [] 0
    lkFkRtArm64Mat.fn.f361 lkFkRtArm64Mat.flat.f361 rfl
    lkFkRtArm64_h361 lkFkRtArm64_c361 lkFkRtArm64_b361 (by t_kernel_rfl)

theorem lkFkRtArm64_cm377 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext377 [] 0
      [lkFkRtArm64Mat.fn.f377] [lkFkRtArm64_h377] =
    .ok (lkFkRtArm64_c377, [(lkFkRtArm64Mat.fn.f377.name, lkFkRtArm64_b377)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext377 [] 0
    lkFkRtArm64Mat.fn.f377 lkFkRtArm64Mat.flat.f377 rfl
    lkFkRtArm64_h377 lkFkRtArm64_c377 lkFkRtArm64_b377 (by t_kernel_rfl)

theorem lkFkRtArm64_cm393 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext393 [] 0
      [lkFkRtArm64Mat.fn.f393] [lkFkRtArm64_h393] =
    .ok (lkFkRtArm64_c393, [(lkFkRtArm64Mat.fn.f393.name, lkFkRtArm64_b393)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext393 [] 0
    lkFkRtArm64Mat.fn.f393 lkFkRtArm64Mat.flat.f393 rfl
    lkFkRtArm64_h393 lkFkRtArm64_c393 lkFkRtArm64_b393 (by t_kernel_rfl)

theorem lkFkRtArm64_cm409 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext409 [] 0
      [lkFkRtArm64Mat.fn.f409] [lkFkRtArm64_h409] =
    .ok (lkFkRtArm64_c409, [(lkFkRtArm64Mat.fn.f409.name, lkFkRtArm64_b409)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext409 [] 0
    lkFkRtArm64Mat.fn.f409 lkFkRtArm64Mat.flat.f409 rfl
    lkFkRtArm64_h409 lkFkRtArm64_c409 lkFkRtArm64_b409 (by t_kernel_rfl)

theorem lkFkRtArm64_cm425 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext425 [] 0
      [lkFkRtArm64Mat.fn.f425] [lkFkRtArm64_h425] =
    .ok (lkFkRtArm64_c425, [(lkFkRtArm64Mat.fn.f425.name, lkFkRtArm64_b425)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext425 [] 0
    lkFkRtArm64Mat.fn.f425 lkFkRtArm64Mat.flat.f425 rfl
    lkFkRtArm64_h425 lkFkRtArm64_c425 lkFkRtArm64_b425 (by t_kernel_rfl)

end LeanQbeTest.T.Lk3cFullKernelArm64RtS9
