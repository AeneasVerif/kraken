/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbeTest.T.Lk3cFullKernelArm64RtPlan
import LeanQbe.T.Examples.LeanKernel.FullKernelElf

/-! Arm64 `Rt` kernel-check shard `7/16` (`27` fns). -/

set_option autoImplicit false

public section

namespace LeanQbeTest.T.Lk3cFullKernelArm64RtS7

open LeanQbe.T LeanQbe.T.Arm64 LeanQbe.T.Examples.LeanKernel.FullKernelElf
open LeanQbeTest.T.Lk3cFullKernelArm64RtPlan

theorem lkFkRtArm64_cm7 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext7 [] 0
      [lkFkRtArm64Mat.fn.f7] [lkFkRtArm64_h7] =
    .ok (lkFkRtArm64_c7, [(lkFkRtArm64Mat.fn.f7.name, lkFkRtArm64_b7)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext7 [] 0
    lkFkRtArm64Mat.fn.f7 lkFkRtArm64Mat.flat.f7 rfl
    lkFkRtArm64_h7 lkFkRtArm64_c7 lkFkRtArm64_b7 (by t_kernel_rfl)

theorem lkFkRtArm64_cm23 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext23 [] 0
      [lkFkRtArm64Mat.fn.f23] [lkFkRtArm64_h23] =
    .ok (lkFkRtArm64_c23, [(lkFkRtArm64Mat.fn.f23.name, lkFkRtArm64_b23)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext23 [] 0
    lkFkRtArm64Mat.fn.f23 lkFkRtArm64Mat.flat.f23 rfl
    lkFkRtArm64_h23 lkFkRtArm64_c23 lkFkRtArm64_b23 (by t_kernel_rfl)

theorem lkFkRtArm64_cm39 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext39 [] 0
      [lkFkRtArm64Mat.fn.f39] [lkFkRtArm64_h39] =
    .ok (lkFkRtArm64_c39, [(lkFkRtArm64Mat.fn.f39.name, lkFkRtArm64_b39)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext39 [] 0
    lkFkRtArm64Mat.fn.f39 lkFkRtArm64Mat.flat.f39 rfl
    lkFkRtArm64_h39 lkFkRtArm64_c39 lkFkRtArm64_b39 (by t_kernel_rfl)

theorem lkFkRtArm64_cm55 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext55 [] 0
      [lkFkRtArm64Mat.fn.f55] [lkFkRtArm64_h55] =
    .ok (lkFkRtArm64_c55, [(lkFkRtArm64Mat.fn.f55.name, lkFkRtArm64_b55)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext55 [] 0
    lkFkRtArm64Mat.fn.f55 lkFkRtArm64Mat.flat.f55 rfl
    lkFkRtArm64_h55 lkFkRtArm64_c55 lkFkRtArm64_b55 (by t_kernel_rfl)

theorem lkFkRtArm64_cm71 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext71 [] 0
      [lkFkRtArm64Mat.fn.f71] [lkFkRtArm64_h71] =
    .ok (lkFkRtArm64_c71, [(lkFkRtArm64Mat.fn.f71.name, lkFkRtArm64_b71)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext71 [] 0
    lkFkRtArm64Mat.fn.f71 lkFkRtArm64Mat.flat.f71 rfl
    lkFkRtArm64_h71 lkFkRtArm64_c71 lkFkRtArm64_b71 (by t_kernel_rfl)

theorem lkFkRtArm64_cm87 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext87 [] 0
      [lkFkRtArm64Mat.fn.f87] [lkFkRtArm64_h87] =
    .ok (lkFkRtArm64_c87, [(lkFkRtArm64Mat.fn.f87.name, lkFkRtArm64_b87)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext87 [] 0
    lkFkRtArm64Mat.fn.f87 lkFkRtArm64Mat.flat.f87 rfl
    lkFkRtArm64_h87 lkFkRtArm64_c87 lkFkRtArm64_b87 (by t_kernel_rfl)

theorem lkFkRtArm64_cm103 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext103 [] 0
      [lkFkRtArm64Mat.fn.f103] [lkFkRtArm64_h103] =
    .ok (lkFkRtArm64_c103, [(lkFkRtArm64Mat.fn.f103.name, lkFkRtArm64_b103)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext103 [] 0
    lkFkRtArm64Mat.fn.f103 lkFkRtArm64Mat.flat.f103 rfl
    lkFkRtArm64_h103 lkFkRtArm64_c103 lkFkRtArm64_b103 (by t_kernel_rfl)

theorem lkFkRtArm64_cm119 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext119 [] 0
      [lkFkRtArm64Mat.fn.f119] [lkFkRtArm64_h119] =
    .ok (lkFkRtArm64_c119, [(lkFkRtArm64Mat.fn.f119.name, lkFkRtArm64_b119)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext119 [] 0
    lkFkRtArm64Mat.fn.f119 lkFkRtArm64Mat.flat.f119 rfl
    lkFkRtArm64_h119 lkFkRtArm64_c119 lkFkRtArm64_b119 (by t_kernel_rfl)

theorem lkFkRtArm64_cm135 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext135 [] 0
      [lkFkRtArm64Mat.fn.f135] [lkFkRtArm64_h135] =
    .ok (lkFkRtArm64_c135, [(lkFkRtArm64Mat.fn.f135.name, lkFkRtArm64_b135)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext135 [] 0
    lkFkRtArm64Mat.fn.f135 lkFkRtArm64Mat.flat.f135 rfl
    lkFkRtArm64_h135 lkFkRtArm64_c135 lkFkRtArm64_b135 (by t_kernel_rfl)

theorem lkFkRtArm64_cm151 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext151 [] 0
      [lkFkRtArm64Mat.fn.f151] [lkFkRtArm64_h151] =
    .ok (lkFkRtArm64_c151, [(lkFkRtArm64Mat.fn.f151.name, lkFkRtArm64_b151)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext151 [] 0
    lkFkRtArm64Mat.fn.f151 lkFkRtArm64Mat.flat.f151 rfl
    lkFkRtArm64_h151 lkFkRtArm64_c151 lkFkRtArm64_b151 (by t_kernel_rfl)

theorem lkFkRtArm64_cm167 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext167 [] 0
      [lkFkRtArm64Mat.fn.f167] [lkFkRtArm64_h167] =
    .ok (lkFkRtArm64_c167, [(lkFkRtArm64Mat.fn.f167.name, lkFkRtArm64_b167)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext167 [] 0
    lkFkRtArm64Mat.fn.f167 lkFkRtArm64Mat.flat.f167 rfl
    lkFkRtArm64_h167 lkFkRtArm64_c167 lkFkRtArm64_b167 (by t_kernel_rfl)

theorem lkFkRtArm64_cm183 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext183 [] 0
      [lkFkRtArm64Mat.fn.f183] [lkFkRtArm64_h183] =
    .ok (lkFkRtArm64_c183, [(lkFkRtArm64Mat.fn.f183.name, lkFkRtArm64_b183)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext183 [] 0
    lkFkRtArm64Mat.fn.f183 lkFkRtArm64Mat.flat.f183 rfl
    lkFkRtArm64_h183 lkFkRtArm64_c183 lkFkRtArm64_b183 (by t_kernel_rfl)

theorem lkFkRtArm64_cm199 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext199 [] 0
      [lkFkRtArm64Mat.fn.f199] [lkFkRtArm64_h199] =
    .ok (lkFkRtArm64_c199, [(lkFkRtArm64Mat.fn.f199.name, lkFkRtArm64_b199)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext199 [] 0
    lkFkRtArm64Mat.fn.f199 lkFkRtArm64Mat.flat.f199 rfl
    lkFkRtArm64_h199 lkFkRtArm64_c199 lkFkRtArm64_b199 (by t_kernel_rfl)

theorem lkFkRtArm64_cm215 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext215 [] 0
      [lkFkRtArm64Mat.fn.f215] [lkFkRtArm64_h215] =
    .ok (lkFkRtArm64_c215, [(lkFkRtArm64Mat.fn.f215.name, lkFkRtArm64_b215)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext215 [] 0
    lkFkRtArm64Mat.fn.f215 lkFkRtArm64Mat.flat.f215 rfl
    lkFkRtArm64_h215 lkFkRtArm64_c215 lkFkRtArm64_b215 (by t_kernel_rfl)

theorem lkFkRtArm64_cm231 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext231 [] 0
      [lkFkRtArm64Mat.fn.f231] [lkFkRtArm64_h231] =
    .ok (lkFkRtArm64_c231, [(lkFkRtArm64Mat.fn.f231.name, lkFkRtArm64_b231)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext231 [] 0
    lkFkRtArm64Mat.fn.f231 lkFkRtArm64Mat.flat.f231 rfl
    lkFkRtArm64_h231 lkFkRtArm64_c231 lkFkRtArm64_b231 (by t_kernel_rfl)

theorem lkFkRtArm64_cm247 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext247 [] 0
      [lkFkRtArm64Mat.fn.f247] [lkFkRtArm64_h247] =
    .ok (lkFkRtArm64_c247, [(lkFkRtArm64Mat.fn.f247.name, lkFkRtArm64_b247)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext247 [] 0
    lkFkRtArm64Mat.fn.f247 lkFkRtArm64Mat.flat.f247 rfl
    lkFkRtArm64_h247 lkFkRtArm64_c247 lkFkRtArm64_b247 (by t_kernel_rfl)

theorem lkFkRtArm64_cm263 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext263 [] 0
      [lkFkRtArm64Mat.fn.f263] [lkFkRtArm64_h263] =
    .ok (lkFkRtArm64_c263, [(lkFkRtArm64Mat.fn.f263.name, lkFkRtArm64_b263)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext263 [] 0
    lkFkRtArm64Mat.fn.f263 lkFkRtArm64Mat.flat.f263 rfl
    lkFkRtArm64_h263 lkFkRtArm64_c263 lkFkRtArm64_b263 (by t_kernel_rfl)

theorem lkFkRtArm64_cm279 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext279 [] 0
      [lkFkRtArm64Mat.fn.f279] [lkFkRtArm64_h279] =
    .ok (lkFkRtArm64_c279, [(lkFkRtArm64Mat.fn.f279.name, lkFkRtArm64_b279)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext279 [] 0
    lkFkRtArm64Mat.fn.f279 lkFkRtArm64Mat.flat.f279 rfl
    lkFkRtArm64_h279 lkFkRtArm64_c279 lkFkRtArm64_b279 (by t_kernel_rfl)

theorem lkFkRtArm64_cm295 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext295 [] 0
      [lkFkRtArm64Mat.fn.f295] [lkFkRtArm64_h295] =
    .ok (lkFkRtArm64_c295, [(lkFkRtArm64Mat.fn.f295.name, lkFkRtArm64_b295)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext295 [] 0
    lkFkRtArm64Mat.fn.f295 lkFkRtArm64Mat.flat.f295 rfl
    lkFkRtArm64_h295 lkFkRtArm64_c295 lkFkRtArm64_b295 (by t_kernel_rfl)

theorem lkFkRtArm64_cm311 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext311 [] 0
      [lkFkRtArm64Mat.fn.f311] [lkFkRtArm64_h311] =
    .ok (lkFkRtArm64_c311, [(lkFkRtArm64Mat.fn.f311.name, lkFkRtArm64_b311)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext311 [] 0
    lkFkRtArm64Mat.fn.f311 lkFkRtArm64Mat.flat.f311 rfl
    lkFkRtArm64_h311 lkFkRtArm64_c311 lkFkRtArm64_b311 (by t_kernel_rfl)

theorem lkFkRtArm64_cm327 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext327 [] 0
      [lkFkRtArm64Mat.fn.f327] [lkFkRtArm64_h327] =
    .ok (lkFkRtArm64_c327, [(lkFkRtArm64Mat.fn.f327.name, lkFkRtArm64_b327)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext327 [] 0
    lkFkRtArm64Mat.fn.f327 lkFkRtArm64Mat.flat.f327 rfl
    lkFkRtArm64_h327 lkFkRtArm64_c327 lkFkRtArm64_b327 (by t_kernel_rfl)

theorem lkFkRtArm64_cm343 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext343 [] 0
      [lkFkRtArm64Mat.fn.f343] [lkFkRtArm64_h343] =
    .ok (lkFkRtArm64_c343, [(lkFkRtArm64Mat.fn.f343.name, lkFkRtArm64_b343)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext343 [] 0
    lkFkRtArm64Mat.fn.f343 lkFkRtArm64Mat.flat.f343 rfl
    lkFkRtArm64_h343 lkFkRtArm64_c343 lkFkRtArm64_b343 (by t_kernel_rfl)

theorem lkFkRtArm64_cm359 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext359 [] 0
      [lkFkRtArm64Mat.fn.f359] [lkFkRtArm64_h359] =
    .ok (lkFkRtArm64_c359, [(lkFkRtArm64Mat.fn.f359.name, lkFkRtArm64_b359)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext359 [] 0
    lkFkRtArm64Mat.fn.f359 lkFkRtArm64Mat.flat.f359 rfl
    lkFkRtArm64_h359 lkFkRtArm64_c359 lkFkRtArm64_b359 (by t_kernel_rfl)

theorem lkFkRtArm64_cm375 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext375 [] 0
      [lkFkRtArm64Mat.fn.f375] [lkFkRtArm64_h375] =
    .ok (lkFkRtArm64_c375, [(lkFkRtArm64Mat.fn.f375.name, lkFkRtArm64_b375)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext375 [] 0
    lkFkRtArm64Mat.fn.f375 lkFkRtArm64Mat.flat.f375 rfl
    lkFkRtArm64_h375 lkFkRtArm64_c375 lkFkRtArm64_b375 (by t_kernel_rfl)

theorem lkFkRtArm64_cm391 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext391 [] 0
      [lkFkRtArm64Mat.fn.f391] [lkFkRtArm64_h391] =
    .ok (lkFkRtArm64_c391, [(lkFkRtArm64Mat.fn.f391.name, lkFkRtArm64_b391)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext391 [] 0
    lkFkRtArm64Mat.fn.f391 lkFkRtArm64Mat.flat.f391 rfl
    lkFkRtArm64_h391 lkFkRtArm64_c391 lkFkRtArm64_b391 (by t_kernel_rfl)

theorem lkFkRtArm64_cm407 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext407 [] 0
      [lkFkRtArm64Mat.fn.f407] [lkFkRtArm64_h407] =
    .ok (lkFkRtArm64_c407, [(lkFkRtArm64Mat.fn.f407.name, lkFkRtArm64_b407)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext407 [] 0
    lkFkRtArm64Mat.fn.f407 lkFkRtArm64Mat.flat.f407 rfl
    lkFkRtArm64_h407 lkFkRtArm64_c407 lkFkRtArm64_b407 (by t_kernel_rfl)

theorem lkFkRtArm64_cm423 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext423 [] 0
      [lkFkRtArm64Mat.fn.f423] [lkFkRtArm64_h423] =
    .ok (lkFkRtArm64_c423, [(lkFkRtArm64Mat.fn.f423.name, lkFkRtArm64_b423)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext423 [] 0
    lkFkRtArm64Mat.fn.f423 lkFkRtArm64Mat.flat.f423 rfl
    lkFkRtArm64_h423 lkFkRtArm64_c423 lkFkRtArm64_b423 (by t_kernel_rfl)

end LeanQbeTest.T.Lk3cFullKernelArm64RtS7
