/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbeTest.T.Lk3cFullKernelX64RtPlan
import LeanQbe.T.Examples.LeanKernel.FullKernelElf

/-! X64 `Rt` kernel-check shard `9/16` (`27` fns). -/

set_option autoImplicit false

public section

namespace LeanQbeTest.T.Lk3cFullKernelX64RtS9

open LeanQbe.T LeanQbe.T.Amd64 LeanQbe.T.Examples.LeanKernel.FullKernelElf
open LeanQbeTest.T.Lk3cFullKernelX64RtPlan

theorem lkFkRtX64_cm9 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext9 [] 0
      [lkFkRtX64Mat.fn.f9] [lkFkRtX64_h9] =
    .ok (lkFkRtX64_c9, [(lkFkRtX64Mat.fn.f9.name, lkFkRtX64_b9)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext9 [] 0
    lkFkRtX64Mat.fn.f9 lkFkRtX64Mat.flat.f9 rfl
    lkFkRtX64_h9 lkFkRtX64_c9 lkFkRtX64_b9 (by t_kernel_rfl)

theorem lkFkRtX64_cm25 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext25 [] 0
      [lkFkRtX64Mat.fn.f25] [lkFkRtX64_h25] =
    .ok (lkFkRtX64_c25, [(lkFkRtX64Mat.fn.f25.name, lkFkRtX64_b25)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext25 [] 0
    lkFkRtX64Mat.fn.f25 lkFkRtX64Mat.flat.f25 rfl
    lkFkRtX64_h25 lkFkRtX64_c25 lkFkRtX64_b25 (by t_kernel_rfl)

theorem lkFkRtX64_cm41 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext41 [] 0
      [lkFkRtX64Mat.fn.f41] [lkFkRtX64_h41] =
    .ok (lkFkRtX64_c41, [(lkFkRtX64Mat.fn.f41.name, lkFkRtX64_b41)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext41 [] 0
    lkFkRtX64Mat.fn.f41 lkFkRtX64Mat.flat.f41 rfl
    lkFkRtX64_h41 lkFkRtX64_c41 lkFkRtX64_b41 (by t_kernel_rfl)

theorem lkFkRtX64_cm57 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext57 [] 0
      [lkFkRtX64Mat.fn.f57] [lkFkRtX64_h57] =
    .ok (lkFkRtX64_c57, [(lkFkRtX64Mat.fn.f57.name, lkFkRtX64_b57)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext57 [] 0
    lkFkRtX64Mat.fn.f57 lkFkRtX64Mat.flat.f57 rfl
    lkFkRtX64_h57 lkFkRtX64_c57 lkFkRtX64_b57 (by t_kernel_rfl)

theorem lkFkRtX64_cm73 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext73 [] 0
      [lkFkRtX64Mat.fn.f73] [lkFkRtX64_h73] =
    .ok (lkFkRtX64_c73, [(lkFkRtX64Mat.fn.f73.name, lkFkRtX64_b73)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext73 [] 0
    lkFkRtX64Mat.fn.f73 lkFkRtX64Mat.flat.f73 rfl
    lkFkRtX64_h73 lkFkRtX64_c73 lkFkRtX64_b73 (by t_kernel_rfl)

theorem lkFkRtX64_cm89 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext89 [] 0
      [lkFkRtX64Mat.fn.f89] [lkFkRtX64_h89] =
    .ok (lkFkRtX64_c89, [(lkFkRtX64Mat.fn.f89.name, lkFkRtX64_b89)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext89 [] 0
    lkFkRtX64Mat.fn.f89 lkFkRtX64Mat.flat.f89 rfl
    lkFkRtX64_h89 lkFkRtX64_c89 lkFkRtX64_b89 (by t_kernel_rfl)

theorem lkFkRtX64_cm105 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext105 [] 0
      [lkFkRtX64Mat.fn.f105] [lkFkRtX64_h105] =
    .ok (lkFkRtX64_c105, [(lkFkRtX64Mat.fn.f105.name, lkFkRtX64_b105)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext105 [] 0
    lkFkRtX64Mat.fn.f105 lkFkRtX64Mat.flat.f105 rfl
    lkFkRtX64_h105 lkFkRtX64_c105 lkFkRtX64_b105 (by t_kernel_rfl)

theorem lkFkRtX64_cm121 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext121 [] 0
      [lkFkRtX64Mat.fn.f121] [lkFkRtX64_h121] =
    .ok (lkFkRtX64_c121, [(lkFkRtX64Mat.fn.f121.name, lkFkRtX64_b121)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext121 [] 0
    lkFkRtX64Mat.fn.f121 lkFkRtX64Mat.flat.f121 rfl
    lkFkRtX64_h121 lkFkRtX64_c121 lkFkRtX64_b121 (by t_kernel_rfl)

theorem lkFkRtX64_cm137 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext137 [] 0
      [lkFkRtX64Mat.fn.f137] [lkFkRtX64_h137] =
    .ok (lkFkRtX64_c137, [(lkFkRtX64Mat.fn.f137.name, lkFkRtX64_b137)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext137 [] 0
    lkFkRtX64Mat.fn.f137 lkFkRtX64Mat.flat.f137 rfl
    lkFkRtX64_h137 lkFkRtX64_c137 lkFkRtX64_b137 (by t_kernel_rfl)

theorem lkFkRtX64_cm153 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext153 [] 0
      [lkFkRtX64Mat.fn.f153] [lkFkRtX64_h153] =
    .ok (lkFkRtX64_c153, [(lkFkRtX64Mat.fn.f153.name, lkFkRtX64_b153)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext153 [] 0
    lkFkRtX64Mat.fn.f153 lkFkRtX64Mat.flat.f153 rfl
    lkFkRtX64_h153 lkFkRtX64_c153 lkFkRtX64_b153 (by t_kernel_rfl)

theorem lkFkRtX64_cm169 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext169 [] 0
      [lkFkRtX64Mat.fn.f169] [lkFkRtX64_h169] =
    .ok (lkFkRtX64_c169, [(lkFkRtX64Mat.fn.f169.name, lkFkRtX64_b169)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext169 [] 0
    lkFkRtX64Mat.fn.f169 lkFkRtX64Mat.flat.f169 rfl
    lkFkRtX64_h169 lkFkRtX64_c169 lkFkRtX64_b169 (by t_kernel_rfl)

theorem lkFkRtX64_cm185 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext185 [] 0
      [lkFkRtX64Mat.fn.f185] [lkFkRtX64_h185] =
    .ok (lkFkRtX64_c185, [(lkFkRtX64Mat.fn.f185.name, lkFkRtX64_b185)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext185 [] 0
    lkFkRtX64Mat.fn.f185 lkFkRtX64Mat.flat.f185 rfl
    lkFkRtX64_h185 lkFkRtX64_c185 lkFkRtX64_b185 (by t_kernel_rfl)

theorem lkFkRtX64_cm201 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext201 [] 0
      [lkFkRtX64Mat.fn.f201] [lkFkRtX64_h201] =
    .ok (lkFkRtX64_c201, [(lkFkRtX64Mat.fn.f201.name, lkFkRtX64_b201)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext201 [] 0
    lkFkRtX64Mat.fn.f201 lkFkRtX64Mat.flat.f201 rfl
    lkFkRtX64_h201 lkFkRtX64_c201 lkFkRtX64_b201 (by t_kernel_rfl)

theorem lkFkRtX64_cm217 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext217 [] 0
      [lkFkRtX64Mat.fn.f217] [lkFkRtX64_h217] =
    .ok (lkFkRtX64_c217, [(lkFkRtX64Mat.fn.f217.name, lkFkRtX64_b217)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext217 [] 0
    lkFkRtX64Mat.fn.f217 lkFkRtX64Mat.flat.f217 rfl
    lkFkRtX64_h217 lkFkRtX64_c217 lkFkRtX64_b217 (by t_kernel_rfl)

theorem lkFkRtX64_cm233 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext233 [] 0
      [lkFkRtX64Mat.fn.f233] [lkFkRtX64_h233] =
    .ok (lkFkRtX64_c233, [(lkFkRtX64Mat.fn.f233.name, lkFkRtX64_b233)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext233 [] 0
    lkFkRtX64Mat.fn.f233 lkFkRtX64Mat.flat.f233 rfl
    lkFkRtX64_h233 lkFkRtX64_c233 lkFkRtX64_b233 (by t_kernel_rfl)

theorem lkFkRtX64_cm249 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext249 [] 0
      [lkFkRtX64Mat.fn.f249] [lkFkRtX64_h249] =
    .ok (lkFkRtX64_c249, [(lkFkRtX64Mat.fn.f249.name, lkFkRtX64_b249)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext249 [] 0
    lkFkRtX64Mat.fn.f249 lkFkRtX64Mat.flat.f249 rfl
    lkFkRtX64_h249 lkFkRtX64_c249 lkFkRtX64_b249 (by t_kernel_rfl)

theorem lkFkRtX64_cm265 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext265 [] 0
      [lkFkRtX64Mat.fn.f265] [lkFkRtX64_h265] =
    .ok (lkFkRtX64_c265, [(lkFkRtX64Mat.fn.f265.name, lkFkRtX64_b265)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext265 [] 0
    lkFkRtX64Mat.fn.f265 lkFkRtX64Mat.flat.f265 rfl
    lkFkRtX64_h265 lkFkRtX64_c265 lkFkRtX64_b265 (by t_kernel_rfl)

theorem lkFkRtX64_cm281 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext281 [] 0
      [lkFkRtX64Mat.fn.f281] [lkFkRtX64_h281] =
    .ok (lkFkRtX64_c281, [(lkFkRtX64Mat.fn.f281.name, lkFkRtX64_b281)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext281 [] 0
    lkFkRtX64Mat.fn.f281 lkFkRtX64Mat.flat.f281 rfl
    lkFkRtX64_h281 lkFkRtX64_c281 lkFkRtX64_b281 (by t_kernel_rfl)

theorem lkFkRtX64_cm297 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext297 [] 0
      [lkFkRtX64Mat.fn.f297] [lkFkRtX64_h297] =
    .ok (lkFkRtX64_c297, [(lkFkRtX64Mat.fn.f297.name, lkFkRtX64_b297)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext297 [] 0
    lkFkRtX64Mat.fn.f297 lkFkRtX64Mat.flat.f297 rfl
    lkFkRtX64_h297 lkFkRtX64_c297 lkFkRtX64_b297 (by t_kernel_rfl)

theorem lkFkRtX64_cm313 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext313 [] 0
      [lkFkRtX64Mat.fn.f313] [lkFkRtX64_h313] =
    .ok (lkFkRtX64_c313, [(lkFkRtX64Mat.fn.f313.name, lkFkRtX64_b313)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext313 [] 0
    lkFkRtX64Mat.fn.f313 lkFkRtX64Mat.flat.f313 rfl
    lkFkRtX64_h313 lkFkRtX64_c313 lkFkRtX64_b313 (by t_kernel_rfl)

theorem lkFkRtX64_cm329 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext329 [] 0
      [lkFkRtX64Mat.fn.f329] [lkFkRtX64_h329] =
    .ok (lkFkRtX64_c329, [(lkFkRtX64Mat.fn.f329.name, lkFkRtX64_b329)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext329 [] 0
    lkFkRtX64Mat.fn.f329 lkFkRtX64Mat.flat.f329 rfl
    lkFkRtX64_h329 lkFkRtX64_c329 lkFkRtX64_b329 (by t_kernel_rfl)

theorem lkFkRtX64_cm345 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext345 [] 0
      [lkFkRtX64Mat.fn.f345] [lkFkRtX64_h345] =
    .ok (lkFkRtX64_c345, [(lkFkRtX64Mat.fn.f345.name, lkFkRtX64_b345)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext345 [] 0
    lkFkRtX64Mat.fn.f345 lkFkRtX64Mat.flat.f345 rfl
    lkFkRtX64_h345 lkFkRtX64_c345 lkFkRtX64_b345 (by t_kernel_rfl)

theorem lkFkRtX64_cm361 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext361 [] 0
      [lkFkRtX64Mat.fn.f361] [lkFkRtX64_h361] =
    .ok (lkFkRtX64_c361, [(lkFkRtX64Mat.fn.f361.name, lkFkRtX64_b361)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext361 [] 0
    lkFkRtX64Mat.fn.f361 lkFkRtX64Mat.flat.f361 rfl
    lkFkRtX64_h361 lkFkRtX64_c361 lkFkRtX64_b361 (by t_kernel_rfl)

theorem lkFkRtX64_cm377 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext377 [] 0
      [lkFkRtX64Mat.fn.f377] [lkFkRtX64_h377] =
    .ok (lkFkRtX64_c377, [(lkFkRtX64Mat.fn.f377.name, lkFkRtX64_b377)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext377 [] 0
    lkFkRtX64Mat.fn.f377 lkFkRtX64Mat.flat.f377 rfl
    lkFkRtX64_h377 lkFkRtX64_c377 lkFkRtX64_b377 (by t_kernel_rfl)

theorem lkFkRtX64_cm393 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext393 [] 0
      [lkFkRtX64Mat.fn.f393] [lkFkRtX64_h393] =
    .ok (lkFkRtX64_c393, [(lkFkRtX64Mat.fn.f393.name, lkFkRtX64_b393)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext393 [] 0
    lkFkRtX64Mat.fn.f393 lkFkRtX64Mat.flat.f393 rfl
    lkFkRtX64_h393 lkFkRtX64_c393 lkFkRtX64_b393 (by t_kernel_rfl)

theorem lkFkRtX64_cm409 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext409 [] 0
      [lkFkRtX64Mat.fn.f409] [lkFkRtX64_h409] =
    .ok (lkFkRtX64_c409, [(lkFkRtX64Mat.fn.f409.name, lkFkRtX64_b409)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext409 [] 0
    lkFkRtX64Mat.fn.f409 lkFkRtX64Mat.flat.f409 rfl
    lkFkRtX64_h409 lkFkRtX64_c409 lkFkRtX64_b409 (by t_kernel_rfl)

theorem lkFkRtX64_cm425 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext425 [] 0
      [lkFkRtX64Mat.fn.f425] [lkFkRtX64_h425] =
    .ok (lkFkRtX64_c425, [(lkFkRtX64Mat.fn.f425.name, lkFkRtX64_b425)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext425 [] 0
    lkFkRtX64Mat.fn.f425 lkFkRtX64Mat.flat.f425 rfl
    lkFkRtX64_h425 lkFkRtX64_c425 lkFkRtX64_b425 (by t_kernel_rfl)

end LeanQbeTest.T.Lk3cFullKernelX64RtS9
