/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbeTest.T.Lk3cFullKernelArm64RtPlan
import LeanQbe.T.Examples.LeanKernel.FullKernelElf

/-! Arm64 `Rt` kernel-check shard `4/16` (`28` fns). -/

set_option autoImplicit false

public section

namespace LeanQbeTest.T.Lk3cFullKernelArm64RtS4

open LeanQbe.T LeanQbe.T.Arm64 LeanQbe.T.Examples.LeanKernel.FullKernelElf
open LeanQbeTest.T.Lk3cFullKernelArm64RtPlan

theorem lkFkRtArm64_cm4 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext4 [] 0
      [lkFkRtArm64Mat.fn.f4] [lkFkRtArm64_h4] =
    .ok (lkFkRtArm64_c4, [(lkFkRtArm64Mat.fn.f4.name, lkFkRtArm64_b4)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext4 [] 0
    lkFkRtArm64Mat.fn.f4 lkFkRtArm64Mat.flat.f4 rfl
    lkFkRtArm64_h4 lkFkRtArm64_c4 lkFkRtArm64_b4 (by t_kernel_rfl)

theorem lkFkRtArm64_cm20 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext20 [] 0
      [lkFkRtArm64Mat.fn.f20] [lkFkRtArm64_h20] =
    .ok (lkFkRtArm64_c20, [(lkFkRtArm64Mat.fn.f20.name, lkFkRtArm64_b20)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext20 [] 0
    lkFkRtArm64Mat.fn.f20 lkFkRtArm64Mat.flat.f20 rfl
    lkFkRtArm64_h20 lkFkRtArm64_c20 lkFkRtArm64_b20 (by t_kernel_rfl)

theorem lkFkRtArm64_cm36 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext36 [] 0
      [lkFkRtArm64Mat.fn.f36] [lkFkRtArm64_h36] =
    .ok (lkFkRtArm64_c36, [(lkFkRtArm64Mat.fn.f36.name, lkFkRtArm64_b36)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext36 [] 0
    lkFkRtArm64Mat.fn.f36 lkFkRtArm64Mat.flat.f36 rfl
    lkFkRtArm64_h36 lkFkRtArm64_c36 lkFkRtArm64_b36 (by t_kernel_rfl)

theorem lkFkRtArm64_cm52 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext52 [] 0
      [lkFkRtArm64Mat.fn.f52] [lkFkRtArm64_h52] =
    .ok (lkFkRtArm64_c52, [(lkFkRtArm64Mat.fn.f52.name, lkFkRtArm64_b52)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext52 [] 0
    lkFkRtArm64Mat.fn.f52 lkFkRtArm64Mat.flat.f52 rfl
    lkFkRtArm64_h52 lkFkRtArm64_c52 lkFkRtArm64_b52 (by t_kernel_rfl)

theorem lkFkRtArm64_cm68 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext68 [] 0
      [lkFkRtArm64Mat.fn.f68] [lkFkRtArm64_h68] =
    .ok (lkFkRtArm64_c68, [(lkFkRtArm64Mat.fn.f68.name, lkFkRtArm64_b68)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext68 [] 0
    lkFkRtArm64Mat.fn.f68 lkFkRtArm64Mat.flat.f68 rfl
    lkFkRtArm64_h68 lkFkRtArm64_c68 lkFkRtArm64_b68 (by t_kernel_rfl)

theorem lkFkRtArm64_cm84 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext84 [] 0
      [lkFkRtArm64Mat.fn.f84] [lkFkRtArm64_h84] =
    .ok (lkFkRtArm64_c84, [(lkFkRtArm64Mat.fn.f84.name, lkFkRtArm64_b84)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext84 [] 0
    lkFkRtArm64Mat.fn.f84 lkFkRtArm64Mat.flat.f84 rfl
    lkFkRtArm64_h84 lkFkRtArm64_c84 lkFkRtArm64_b84 (by t_kernel_rfl)

theorem lkFkRtArm64_cm100 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext100 [] 0
      [lkFkRtArm64Mat.fn.f100] [lkFkRtArm64_h100] =
    .ok (lkFkRtArm64_c100, [(lkFkRtArm64Mat.fn.f100.name, lkFkRtArm64_b100)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext100 [] 0
    lkFkRtArm64Mat.fn.f100 lkFkRtArm64Mat.flat.f100 rfl
    lkFkRtArm64_h100 lkFkRtArm64_c100 lkFkRtArm64_b100 (by t_kernel_rfl)

theorem lkFkRtArm64_cm116 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext116 [] 0
      [lkFkRtArm64Mat.fn.f116] [lkFkRtArm64_h116] =
    .ok (lkFkRtArm64_c116, [(lkFkRtArm64Mat.fn.f116.name, lkFkRtArm64_b116)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext116 [] 0
    lkFkRtArm64Mat.fn.f116 lkFkRtArm64Mat.flat.f116 rfl
    lkFkRtArm64_h116 lkFkRtArm64_c116 lkFkRtArm64_b116 (by t_kernel_rfl)

theorem lkFkRtArm64_cm132 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext132 [] 0
      [lkFkRtArm64Mat.fn.f132] [lkFkRtArm64_h132] =
    .ok (lkFkRtArm64_c132, [(lkFkRtArm64Mat.fn.f132.name, lkFkRtArm64_b132)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext132 [] 0
    lkFkRtArm64Mat.fn.f132 lkFkRtArm64Mat.flat.f132 rfl
    lkFkRtArm64_h132 lkFkRtArm64_c132 lkFkRtArm64_b132 (by t_kernel_rfl)

theorem lkFkRtArm64_cm148 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext148 [] 0
      [lkFkRtArm64Mat.fn.f148] [lkFkRtArm64_h148] =
    .ok (lkFkRtArm64_c148, [(lkFkRtArm64Mat.fn.f148.name, lkFkRtArm64_b148)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext148 [] 0
    lkFkRtArm64Mat.fn.f148 lkFkRtArm64Mat.flat.f148 rfl
    lkFkRtArm64_h148 lkFkRtArm64_c148 lkFkRtArm64_b148 (by t_kernel_rfl)

theorem lkFkRtArm64_cm164 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext164 [] 0
      [lkFkRtArm64Mat.fn.f164] [lkFkRtArm64_h164] =
    .ok (lkFkRtArm64_c164, [(lkFkRtArm64Mat.fn.f164.name, lkFkRtArm64_b164)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext164 [] 0
    lkFkRtArm64Mat.fn.f164 lkFkRtArm64Mat.flat.f164 rfl
    lkFkRtArm64_h164 lkFkRtArm64_c164 lkFkRtArm64_b164 (by t_kernel_rfl)

theorem lkFkRtArm64_cm180 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext180 [] 0
      [lkFkRtArm64Mat.fn.f180] [lkFkRtArm64_h180] =
    .ok (lkFkRtArm64_c180, [(lkFkRtArm64Mat.fn.f180.name, lkFkRtArm64_b180)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext180 [] 0
    lkFkRtArm64Mat.fn.f180 lkFkRtArm64Mat.flat.f180 rfl
    lkFkRtArm64_h180 lkFkRtArm64_c180 lkFkRtArm64_b180 (by t_kernel_rfl)

theorem lkFkRtArm64_cm196 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext196 [] 0
      [lkFkRtArm64Mat.fn.f196] [lkFkRtArm64_h196] =
    .ok (lkFkRtArm64_c196, [(lkFkRtArm64Mat.fn.f196.name, lkFkRtArm64_b196)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext196 [] 0
    lkFkRtArm64Mat.fn.f196 lkFkRtArm64Mat.flat.f196 rfl
    lkFkRtArm64_h196 lkFkRtArm64_c196 lkFkRtArm64_b196 (by t_kernel_rfl)

theorem lkFkRtArm64_cm212 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext212 [] 0
      [lkFkRtArm64Mat.fn.f212] [lkFkRtArm64_h212] =
    .ok (lkFkRtArm64_c212, [(lkFkRtArm64Mat.fn.f212.name, lkFkRtArm64_b212)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext212 [] 0
    lkFkRtArm64Mat.fn.f212 lkFkRtArm64Mat.flat.f212 rfl
    lkFkRtArm64_h212 lkFkRtArm64_c212 lkFkRtArm64_b212 (by t_kernel_rfl)

theorem lkFkRtArm64_cm228 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext228 [] 0
      [lkFkRtArm64Mat.fn.f228] [lkFkRtArm64_h228] =
    .ok (lkFkRtArm64_c228, [(lkFkRtArm64Mat.fn.f228.name, lkFkRtArm64_b228)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext228 [] 0
    lkFkRtArm64Mat.fn.f228 lkFkRtArm64Mat.flat.f228 rfl
    lkFkRtArm64_h228 lkFkRtArm64_c228 lkFkRtArm64_b228 (by t_kernel_rfl)

theorem lkFkRtArm64_cm244 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext244 [] 0
      [lkFkRtArm64Mat.fn.f244] [lkFkRtArm64_h244] =
    .ok (lkFkRtArm64_c244, [(lkFkRtArm64Mat.fn.f244.name, lkFkRtArm64_b244)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext244 [] 0
    lkFkRtArm64Mat.fn.f244 lkFkRtArm64Mat.flat.f244 rfl
    lkFkRtArm64_h244 lkFkRtArm64_c244 lkFkRtArm64_b244 (by t_kernel_rfl)

theorem lkFkRtArm64_cm260 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext260 [] 0
      [lkFkRtArm64Mat.fn.f260] [lkFkRtArm64_h260] =
    .ok (lkFkRtArm64_c260, [(lkFkRtArm64Mat.fn.f260.name, lkFkRtArm64_b260)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext260 [] 0
    lkFkRtArm64Mat.fn.f260 lkFkRtArm64Mat.flat.f260 rfl
    lkFkRtArm64_h260 lkFkRtArm64_c260 lkFkRtArm64_b260 (by t_kernel_rfl)

theorem lkFkRtArm64_cm276 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext276 [] 0
      [lkFkRtArm64Mat.fn.f276] [lkFkRtArm64_h276] =
    .ok (lkFkRtArm64_c276, [(lkFkRtArm64Mat.fn.f276.name, lkFkRtArm64_b276)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext276 [] 0
    lkFkRtArm64Mat.fn.f276 lkFkRtArm64Mat.flat.f276 rfl
    lkFkRtArm64_h276 lkFkRtArm64_c276 lkFkRtArm64_b276 (by t_kernel_rfl)

theorem lkFkRtArm64_cm292 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext292 [] 0
      [lkFkRtArm64Mat.fn.f292] [lkFkRtArm64_h292] =
    .ok (lkFkRtArm64_c292, [(lkFkRtArm64Mat.fn.f292.name, lkFkRtArm64_b292)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext292 [] 0
    lkFkRtArm64Mat.fn.f292 lkFkRtArm64Mat.flat.f292 rfl
    lkFkRtArm64_h292 lkFkRtArm64_c292 lkFkRtArm64_b292 (by t_kernel_rfl)

theorem lkFkRtArm64_cm308 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext308 [] 0
      [lkFkRtArm64Mat.fn.f308] [lkFkRtArm64_h308] =
    .ok (lkFkRtArm64_c308, [(lkFkRtArm64Mat.fn.f308.name, lkFkRtArm64_b308)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext308 [] 0
    lkFkRtArm64Mat.fn.f308 lkFkRtArm64Mat.flat.f308 rfl
    lkFkRtArm64_h308 lkFkRtArm64_c308 lkFkRtArm64_b308 (by t_kernel_rfl)

theorem lkFkRtArm64_cm324 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext324 [] 0
      [lkFkRtArm64Mat.fn.f324] [lkFkRtArm64_h324] =
    .ok (lkFkRtArm64_c324, [(lkFkRtArm64Mat.fn.f324.name, lkFkRtArm64_b324)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext324 [] 0
    lkFkRtArm64Mat.fn.f324 lkFkRtArm64Mat.flat.f324 rfl
    lkFkRtArm64_h324 lkFkRtArm64_c324 lkFkRtArm64_b324 (by t_kernel_rfl)

theorem lkFkRtArm64_cm340 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext340 [] 0
      [lkFkRtArm64Mat.fn.f340] [lkFkRtArm64_h340] =
    .ok (lkFkRtArm64_c340, [(lkFkRtArm64Mat.fn.f340.name, lkFkRtArm64_b340)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext340 [] 0
    lkFkRtArm64Mat.fn.f340 lkFkRtArm64Mat.flat.f340 rfl
    lkFkRtArm64_h340 lkFkRtArm64_c340 lkFkRtArm64_b340 (by t_kernel_rfl)

theorem lkFkRtArm64_cm356 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext356 [] 0
      [lkFkRtArm64Mat.fn.f356] [lkFkRtArm64_h356] =
    .ok (lkFkRtArm64_c356, [(lkFkRtArm64Mat.fn.f356.name, lkFkRtArm64_b356)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext356 [] 0
    lkFkRtArm64Mat.fn.f356 lkFkRtArm64Mat.flat.f356 rfl
    lkFkRtArm64_h356 lkFkRtArm64_c356 lkFkRtArm64_b356 (by t_kernel_rfl)

theorem lkFkRtArm64_cm372 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext372 [] 0
      [lkFkRtArm64Mat.fn.f372] [lkFkRtArm64_h372] =
    .ok (lkFkRtArm64_c372, [(lkFkRtArm64Mat.fn.f372.name, lkFkRtArm64_b372)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext372 [] 0
    lkFkRtArm64Mat.fn.f372 lkFkRtArm64Mat.flat.f372 rfl
    lkFkRtArm64_h372 lkFkRtArm64_c372 lkFkRtArm64_b372 (by t_kernel_rfl)

theorem lkFkRtArm64_cm388 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext388 [] 0
      [lkFkRtArm64Mat.fn.f388] [lkFkRtArm64_h388] =
    .ok (lkFkRtArm64_c388, [(lkFkRtArm64Mat.fn.f388.name, lkFkRtArm64_b388)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext388 [] 0
    lkFkRtArm64Mat.fn.f388 lkFkRtArm64Mat.flat.f388 rfl
    lkFkRtArm64_h388 lkFkRtArm64_c388 lkFkRtArm64_b388 (by t_kernel_rfl)

theorem lkFkRtArm64_cm404 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext404 [] 0
      [lkFkRtArm64Mat.fn.f404] [lkFkRtArm64_h404] =
    .ok (lkFkRtArm64_c404, [(lkFkRtArm64Mat.fn.f404.name, lkFkRtArm64_b404)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext404 [] 0
    lkFkRtArm64Mat.fn.f404 lkFkRtArm64Mat.flat.f404 rfl
    lkFkRtArm64_h404 lkFkRtArm64_c404 lkFkRtArm64_b404 (by t_kernel_rfl)

theorem lkFkRtArm64_cm420 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext420 [] 0
      [lkFkRtArm64Mat.fn.f420] [lkFkRtArm64_h420] =
    .ok (lkFkRtArm64_c420, [(lkFkRtArm64Mat.fn.f420.name, lkFkRtArm64_b420)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext420 [] 0
    lkFkRtArm64Mat.fn.f420 lkFkRtArm64Mat.flat.f420 rfl
    lkFkRtArm64_h420 lkFkRtArm64_c420 lkFkRtArm64_b420 (by t_kernel_rfl)

theorem lkFkRtArm64_cm436 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext436 [] 0
      [lkFkRtArm64Mat.fn.f436] [lkFkRtArm64_h436] =
    .ok (lkFkRtArm64_c436, [(lkFkRtArm64Mat.fn.f436.name, lkFkRtArm64_b436)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext436 [] 0
    lkFkRtArm64Mat.fn.f436 lkFkRtArm64Mat.flat.f436 rfl
    lkFkRtArm64_h436 lkFkRtArm64_c436 lkFkRtArm64_b436 (by t_kernel_rfl)

end LeanQbeTest.T.Lk3cFullKernelArm64RtS4
