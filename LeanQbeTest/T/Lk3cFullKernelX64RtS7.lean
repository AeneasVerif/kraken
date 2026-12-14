/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbeTest.T.Lk3cFullKernelX64RtPlan
import LeanQbe.T.Examples.LeanKernel.FullKernelElf

/-! X64 `Rt` kernel-check shard `7/16` (`27` fns). -/

set_option autoImplicit false

public section

namespace LeanQbeTest.T.Lk3cFullKernelX64RtS7

open LeanQbe.T LeanQbe.T.Amd64 LeanQbe.T.Examples.LeanKernel.FullKernelElf
open LeanQbeTest.T.Lk3cFullKernelX64RtPlan

theorem lkFkRtX64_cm7 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext7 [] 0
      [lkFkRtX64Mat.fn.f7] [lkFkRtX64_h7] =
    .ok (lkFkRtX64_c7, [(lkFkRtX64Mat.fn.f7.name, lkFkRtX64_b7)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext7 [] 0
    lkFkRtX64Mat.fn.f7 lkFkRtX64Mat.flat.f7 rfl
    lkFkRtX64_h7 lkFkRtX64_c7 lkFkRtX64_b7 (by t_kernel_rfl)

theorem lkFkRtX64_cm23 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext23 [] 0
      [lkFkRtX64Mat.fn.f23] [lkFkRtX64_h23] =
    .ok (lkFkRtX64_c23, [(lkFkRtX64Mat.fn.f23.name, lkFkRtX64_b23)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext23 [] 0
    lkFkRtX64Mat.fn.f23 lkFkRtX64Mat.flat.f23 rfl
    lkFkRtX64_h23 lkFkRtX64_c23 lkFkRtX64_b23 (by t_kernel_rfl)

theorem lkFkRtX64_cm39 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext39 [] 0
      [lkFkRtX64Mat.fn.f39] [lkFkRtX64_h39] =
    .ok (lkFkRtX64_c39, [(lkFkRtX64Mat.fn.f39.name, lkFkRtX64_b39)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext39 [] 0
    lkFkRtX64Mat.fn.f39 lkFkRtX64Mat.flat.f39 rfl
    lkFkRtX64_h39 lkFkRtX64_c39 lkFkRtX64_b39 (by t_kernel_rfl)

theorem lkFkRtX64_cm55 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext55 [] 0
      [lkFkRtX64Mat.fn.f55] [lkFkRtX64_h55] =
    .ok (lkFkRtX64_c55, [(lkFkRtX64Mat.fn.f55.name, lkFkRtX64_b55)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext55 [] 0
    lkFkRtX64Mat.fn.f55 lkFkRtX64Mat.flat.f55 rfl
    lkFkRtX64_h55 lkFkRtX64_c55 lkFkRtX64_b55 (by t_kernel_rfl)

theorem lkFkRtX64_cm71 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext71 [] 0
      [lkFkRtX64Mat.fn.f71] [lkFkRtX64_h71] =
    .ok (lkFkRtX64_c71, [(lkFkRtX64Mat.fn.f71.name, lkFkRtX64_b71)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext71 [] 0
    lkFkRtX64Mat.fn.f71 lkFkRtX64Mat.flat.f71 rfl
    lkFkRtX64_h71 lkFkRtX64_c71 lkFkRtX64_b71 (by t_kernel_rfl)

theorem lkFkRtX64_cm87 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext87 [] 0
      [lkFkRtX64Mat.fn.f87] [lkFkRtX64_h87] =
    .ok (lkFkRtX64_c87, [(lkFkRtX64Mat.fn.f87.name, lkFkRtX64_b87)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext87 [] 0
    lkFkRtX64Mat.fn.f87 lkFkRtX64Mat.flat.f87 rfl
    lkFkRtX64_h87 lkFkRtX64_c87 lkFkRtX64_b87 (by t_kernel_rfl)

theorem lkFkRtX64_cm103 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext103 [] 0
      [lkFkRtX64Mat.fn.f103] [lkFkRtX64_h103] =
    .ok (lkFkRtX64_c103, [(lkFkRtX64Mat.fn.f103.name, lkFkRtX64_b103)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext103 [] 0
    lkFkRtX64Mat.fn.f103 lkFkRtX64Mat.flat.f103 rfl
    lkFkRtX64_h103 lkFkRtX64_c103 lkFkRtX64_b103 (by t_kernel_rfl)

theorem lkFkRtX64_cm119 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext119 [] 0
      [lkFkRtX64Mat.fn.f119] [lkFkRtX64_h119] =
    .ok (lkFkRtX64_c119, [(lkFkRtX64Mat.fn.f119.name, lkFkRtX64_b119)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext119 [] 0
    lkFkRtX64Mat.fn.f119 lkFkRtX64Mat.flat.f119 rfl
    lkFkRtX64_h119 lkFkRtX64_c119 lkFkRtX64_b119 (by t_kernel_rfl)

theorem lkFkRtX64_cm135 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext135 [] 0
      [lkFkRtX64Mat.fn.f135] [lkFkRtX64_h135] =
    .ok (lkFkRtX64_c135, [(lkFkRtX64Mat.fn.f135.name, lkFkRtX64_b135)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext135 [] 0
    lkFkRtX64Mat.fn.f135 lkFkRtX64Mat.flat.f135 rfl
    lkFkRtX64_h135 lkFkRtX64_c135 lkFkRtX64_b135 (by t_kernel_rfl)

theorem lkFkRtX64_cm151 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext151 [] 0
      [lkFkRtX64Mat.fn.f151] [lkFkRtX64_h151] =
    .ok (lkFkRtX64_c151, [(lkFkRtX64Mat.fn.f151.name, lkFkRtX64_b151)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext151 [] 0
    lkFkRtX64Mat.fn.f151 lkFkRtX64Mat.flat.f151 rfl
    lkFkRtX64_h151 lkFkRtX64_c151 lkFkRtX64_b151 (by t_kernel_rfl)

theorem lkFkRtX64_cm167 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext167 [] 0
      [lkFkRtX64Mat.fn.f167] [lkFkRtX64_h167] =
    .ok (lkFkRtX64_c167, [(lkFkRtX64Mat.fn.f167.name, lkFkRtX64_b167)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext167 [] 0
    lkFkRtX64Mat.fn.f167 lkFkRtX64Mat.flat.f167 rfl
    lkFkRtX64_h167 lkFkRtX64_c167 lkFkRtX64_b167 (by t_kernel_rfl)

theorem lkFkRtX64_cm183 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext183 [] 0
      [lkFkRtX64Mat.fn.f183] [lkFkRtX64_h183] =
    .ok (lkFkRtX64_c183, [(lkFkRtX64Mat.fn.f183.name, lkFkRtX64_b183)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext183 [] 0
    lkFkRtX64Mat.fn.f183 lkFkRtX64Mat.flat.f183 rfl
    lkFkRtX64_h183 lkFkRtX64_c183 lkFkRtX64_b183 (by t_kernel_rfl)

theorem lkFkRtX64_cm199 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext199 [] 0
      [lkFkRtX64Mat.fn.f199] [lkFkRtX64_h199] =
    .ok (lkFkRtX64_c199, [(lkFkRtX64Mat.fn.f199.name, lkFkRtX64_b199)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext199 [] 0
    lkFkRtX64Mat.fn.f199 lkFkRtX64Mat.flat.f199 rfl
    lkFkRtX64_h199 lkFkRtX64_c199 lkFkRtX64_b199 (by t_kernel_rfl)

theorem lkFkRtX64_cm215 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext215 [] 0
      [lkFkRtX64Mat.fn.f215] [lkFkRtX64_h215] =
    .ok (lkFkRtX64_c215, [(lkFkRtX64Mat.fn.f215.name, lkFkRtX64_b215)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext215 [] 0
    lkFkRtX64Mat.fn.f215 lkFkRtX64Mat.flat.f215 rfl
    lkFkRtX64_h215 lkFkRtX64_c215 lkFkRtX64_b215 (by t_kernel_rfl)

theorem lkFkRtX64_cm231 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext231 [] 0
      [lkFkRtX64Mat.fn.f231] [lkFkRtX64_h231] =
    .ok (lkFkRtX64_c231, [(lkFkRtX64Mat.fn.f231.name, lkFkRtX64_b231)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext231 [] 0
    lkFkRtX64Mat.fn.f231 lkFkRtX64Mat.flat.f231 rfl
    lkFkRtX64_h231 lkFkRtX64_c231 lkFkRtX64_b231 (by t_kernel_rfl)

theorem lkFkRtX64_cm247 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext247 [] 0
      [lkFkRtX64Mat.fn.f247] [lkFkRtX64_h247] =
    .ok (lkFkRtX64_c247, [(lkFkRtX64Mat.fn.f247.name, lkFkRtX64_b247)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext247 [] 0
    lkFkRtX64Mat.fn.f247 lkFkRtX64Mat.flat.f247 rfl
    lkFkRtX64_h247 lkFkRtX64_c247 lkFkRtX64_b247 (by t_kernel_rfl)

theorem lkFkRtX64_cm263 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext263 [] 0
      [lkFkRtX64Mat.fn.f263] [lkFkRtX64_h263] =
    .ok (lkFkRtX64_c263, [(lkFkRtX64Mat.fn.f263.name, lkFkRtX64_b263)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext263 [] 0
    lkFkRtX64Mat.fn.f263 lkFkRtX64Mat.flat.f263 rfl
    lkFkRtX64_h263 lkFkRtX64_c263 lkFkRtX64_b263 (by t_kernel_rfl)

theorem lkFkRtX64_cm279 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext279 [] 0
      [lkFkRtX64Mat.fn.f279] [lkFkRtX64_h279] =
    .ok (lkFkRtX64_c279, [(lkFkRtX64Mat.fn.f279.name, lkFkRtX64_b279)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext279 [] 0
    lkFkRtX64Mat.fn.f279 lkFkRtX64Mat.flat.f279 rfl
    lkFkRtX64_h279 lkFkRtX64_c279 lkFkRtX64_b279 (by t_kernel_rfl)

theorem lkFkRtX64_cm295 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext295 [] 0
      [lkFkRtX64Mat.fn.f295] [lkFkRtX64_h295] =
    .ok (lkFkRtX64_c295, [(lkFkRtX64Mat.fn.f295.name, lkFkRtX64_b295)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext295 [] 0
    lkFkRtX64Mat.fn.f295 lkFkRtX64Mat.flat.f295 rfl
    lkFkRtX64_h295 lkFkRtX64_c295 lkFkRtX64_b295 (by t_kernel_rfl)

theorem lkFkRtX64_cm311 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext311 [] 0
      [lkFkRtX64Mat.fn.f311] [lkFkRtX64_h311] =
    .ok (lkFkRtX64_c311, [(lkFkRtX64Mat.fn.f311.name, lkFkRtX64_b311)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext311 [] 0
    lkFkRtX64Mat.fn.f311 lkFkRtX64Mat.flat.f311 rfl
    lkFkRtX64_h311 lkFkRtX64_c311 lkFkRtX64_b311 (by t_kernel_rfl)

theorem lkFkRtX64_cm327 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext327 [] 0
      [lkFkRtX64Mat.fn.f327] [lkFkRtX64_h327] =
    .ok (lkFkRtX64_c327, [(lkFkRtX64Mat.fn.f327.name, lkFkRtX64_b327)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext327 [] 0
    lkFkRtX64Mat.fn.f327 lkFkRtX64Mat.flat.f327 rfl
    lkFkRtX64_h327 lkFkRtX64_c327 lkFkRtX64_b327 (by t_kernel_rfl)

theorem lkFkRtX64_cm343 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext343 [] 0
      [lkFkRtX64Mat.fn.f343] [lkFkRtX64_h343] =
    .ok (lkFkRtX64_c343, [(lkFkRtX64Mat.fn.f343.name, lkFkRtX64_b343)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext343 [] 0
    lkFkRtX64Mat.fn.f343 lkFkRtX64Mat.flat.f343 rfl
    lkFkRtX64_h343 lkFkRtX64_c343 lkFkRtX64_b343 (by t_kernel_rfl)

theorem lkFkRtX64_cm359 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext359 [] 0
      [lkFkRtX64Mat.fn.f359] [lkFkRtX64_h359] =
    .ok (lkFkRtX64_c359, [(lkFkRtX64Mat.fn.f359.name, lkFkRtX64_b359)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext359 [] 0
    lkFkRtX64Mat.fn.f359 lkFkRtX64Mat.flat.f359 rfl
    lkFkRtX64_h359 lkFkRtX64_c359 lkFkRtX64_b359 (by t_kernel_rfl)

theorem lkFkRtX64_cm375 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext375 [] 0
      [lkFkRtX64Mat.fn.f375] [lkFkRtX64_h375] =
    .ok (lkFkRtX64_c375, [(lkFkRtX64Mat.fn.f375.name, lkFkRtX64_b375)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext375 [] 0
    lkFkRtX64Mat.fn.f375 lkFkRtX64Mat.flat.f375 rfl
    lkFkRtX64_h375 lkFkRtX64_c375 lkFkRtX64_b375 (by t_kernel_rfl)

theorem lkFkRtX64_cm391 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext391 [] 0
      [lkFkRtX64Mat.fn.f391] [lkFkRtX64_h391] =
    .ok (lkFkRtX64_c391, [(lkFkRtX64Mat.fn.f391.name, lkFkRtX64_b391)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext391 [] 0
    lkFkRtX64Mat.fn.f391 lkFkRtX64Mat.flat.f391 rfl
    lkFkRtX64_h391 lkFkRtX64_c391 lkFkRtX64_b391 (by t_kernel_rfl)

theorem lkFkRtX64_cm407 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext407 [] 0
      [lkFkRtX64Mat.fn.f407] [lkFkRtX64_h407] =
    .ok (lkFkRtX64_c407, [(lkFkRtX64Mat.fn.f407.name, lkFkRtX64_b407)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext407 [] 0
    lkFkRtX64Mat.fn.f407 lkFkRtX64Mat.flat.f407 rfl
    lkFkRtX64_h407 lkFkRtX64_c407 lkFkRtX64_b407 (by t_kernel_rfl)

theorem lkFkRtX64_cm423 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext423 [] 0
      [lkFkRtX64Mat.fn.f423] [lkFkRtX64_h423] =
    .ok (lkFkRtX64_c423, [(lkFkRtX64Mat.fn.f423.name, lkFkRtX64_b423)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext423 [] 0
    lkFkRtX64Mat.fn.f423 lkFkRtX64Mat.flat.f423 rfl
    lkFkRtX64_h423 lkFkRtX64_c423 lkFkRtX64_b423 (by t_kernel_rfl)

end LeanQbeTest.T.Lk3cFullKernelX64RtS7
