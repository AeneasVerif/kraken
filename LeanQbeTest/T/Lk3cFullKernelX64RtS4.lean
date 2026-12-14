/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbeTest.T.Lk3cFullKernelX64RtPlan
import LeanQbe.T.Examples.LeanKernel.FullKernelElf

/-! X64 `Rt` kernel-check shard `4/16` (`28` fns). -/

set_option autoImplicit false

public section

namespace LeanQbeTest.T.Lk3cFullKernelX64RtS4

open LeanQbe.T LeanQbe.T.Amd64 LeanQbe.T.Examples.LeanKernel.FullKernelElf
open LeanQbeTest.T.Lk3cFullKernelX64RtPlan

theorem lkFkRtX64_cm4 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext4 [] 0
      [lkFkRtX64Mat.fn.f4] [lkFkRtX64_h4] =
    .ok (lkFkRtX64_c4, [(lkFkRtX64Mat.fn.f4.name, lkFkRtX64_b4)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext4 [] 0
    lkFkRtX64Mat.fn.f4 lkFkRtX64Mat.flat.f4 rfl
    lkFkRtX64_h4 lkFkRtX64_c4 lkFkRtX64_b4 (by t_kernel_rfl)

theorem lkFkRtX64_cm20 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext20 [] 0
      [lkFkRtX64Mat.fn.f20] [lkFkRtX64_h20] =
    .ok (lkFkRtX64_c20, [(lkFkRtX64Mat.fn.f20.name, lkFkRtX64_b20)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext20 [] 0
    lkFkRtX64Mat.fn.f20 lkFkRtX64Mat.flat.f20 rfl
    lkFkRtX64_h20 lkFkRtX64_c20 lkFkRtX64_b20 (by t_kernel_rfl)

theorem lkFkRtX64_cm36 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext36 [] 0
      [lkFkRtX64Mat.fn.f36] [lkFkRtX64_h36] =
    .ok (lkFkRtX64_c36, [(lkFkRtX64Mat.fn.f36.name, lkFkRtX64_b36)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext36 [] 0
    lkFkRtX64Mat.fn.f36 lkFkRtX64Mat.flat.f36 rfl
    lkFkRtX64_h36 lkFkRtX64_c36 lkFkRtX64_b36 (by t_kernel_rfl)

theorem lkFkRtX64_cm52 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext52 [] 0
      [lkFkRtX64Mat.fn.f52] [lkFkRtX64_h52] =
    .ok (lkFkRtX64_c52, [(lkFkRtX64Mat.fn.f52.name, lkFkRtX64_b52)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext52 [] 0
    lkFkRtX64Mat.fn.f52 lkFkRtX64Mat.flat.f52 rfl
    lkFkRtX64_h52 lkFkRtX64_c52 lkFkRtX64_b52 (by t_kernel_rfl)

theorem lkFkRtX64_cm68 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext68 [] 0
      [lkFkRtX64Mat.fn.f68] [lkFkRtX64_h68] =
    .ok (lkFkRtX64_c68, [(lkFkRtX64Mat.fn.f68.name, lkFkRtX64_b68)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext68 [] 0
    lkFkRtX64Mat.fn.f68 lkFkRtX64Mat.flat.f68 rfl
    lkFkRtX64_h68 lkFkRtX64_c68 lkFkRtX64_b68 (by t_kernel_rfl)

theorem lkFkRtX64_cm84 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext84 [] 0
      [lkFkRtX64Mat.fn.f84] [lkFkRtX64_h84] =
    .ok (lkFkRtX64_c84, [(lkFkRtX64Mat.fn.f84.name, lkFkRtX64_b84)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext84 [] 0
    lkFkRtX64Mat.fn.f84 lkFkRtX64Mat.flat.f84 rfl
    lkFkRtX64_h84 lkFkRtX64_c84 lkFkRtX64_b84 (by t_kernel_rfl)

theorem lkFkRtX64_cm100 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext100 [] 0
      [lkFkRtX64Mat.fn.f100] [lkFkRtX64_h100] =
    .ok (lkFkRtX64_c100, [(lkFkRtX64Mat.fn.f100.name, lkFkRtX64_b100)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext100 [] 0
    lkFkRtX64Mat.fn.f100 lkFkRtX64Mat.flat.f100 rfl
    lkFkRtX64_h100 lkFkRtX64_c100 lkFkRtX64_b100 (by t_kernel_rfl)

theorem lkFkRtX64_cm116 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext116 [] 0
      [lkFkRtX64Mat.fn.f116] [lkFkRtX64_h116] =
    .ok (lkFkRtX64_c116, [(lkFkRtX64Mat.fn.f116.name, lkFkRtX64_b116)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext116 [] 0
    lkFkRtX64Mat.fn.f116 lkFkRtX64Mat.flat.f116 rfl
    lkFkRtX64_h116 lkFkRtX64_c116 lkFkRtX64_b116 (by t_kernel_rfl)

theorem lkFkRtX64_cm132 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext132 [] 0
      [lkFkRtX64Mat.fn.f132] [lkFkRtX64_h132] =
    .ok (lkFkRtX64_c132, [(lkFkRtX64Mat.fn.f132.name, lkFkRtX64_b132)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext132 [] 0
    lkFkRtX64Mat.fn.f132 lkFkRtX64Mat.flat.f132 rfl
    lkFkRtX64_h132 lkFkRtX64_c132 lkFkRtX64_b132 (by t_kernel_rfl)

theorem lkFkRtX64_cm148 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext148 [] 0
      [lkFkRtX64Mat.fn.f148] [lkFkRtX64_h148] =
    .ok (lkFkRtX64_c148, [(lkFkRtX64Mat.fn.f148.name, lkFkRtX64_b148)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext148 [] 0
    lkFkRtX64Mat.fn.f148 lkFkRtX64Mat.flat.f148 rfl
    lkFkRtX64_h148 lkFkRtX64_c148 lkFkRtX64_b148 (by t_kernel_rfl)

theorem lkFkRtX64_cm164 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext164 [] 0
      [lkFkRtX64Mat.fn.f164] [lkFkRtX64_h164] =
    .ok (lkFkRtX64_c164, [(lkFkRtX64Mat.fn.f164.name, lkFkRtX64_b164)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext164 [] 0
    lkFkRtX64Mat.fn.f164 lkFkRtX64Mat.flat.f164 rfl
    lkFkRtX64_h164 lkFkRtX64_c164 lkFkRtX64_b164 (by t_kernel_rfl)

theorem lkFkRtX64_cm180 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext180 [] 0
      [lkFkRtX64Mat.fn.f180] [lkFkRtX64_h180] =
    .ok (lkFkRtX64_c180, [(lkFkRtX64Mat.fn.f180.name, lkFkRtX64_b180)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext180 [] 0
    lkFkRtX64Mat.fn.f180 lkFkRtX64Mat.flat.f180 rfl
    lkFkRtX64_h180 lkFkRtX64_c180 lkFkRtX64_b180 (by t_kernel_rfl)

theorem lkFkRtX64_cm196 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext196 [] 0
      [lkFkRtX64Mat.fn.f196] [lkFkRtX64_h196] =
    .ok (lkFkRtX64_c196, [(lkFkRtX64Mat.fn.f196.name, lkFkRtX64_b196)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext196 [] 0
    lkFkRtX64Mat.fn.f196 lkFkRtX64Mat.flat.f196 rfl
    lkFkRtX64_h196 lkFkRtX64_c196 lkFkRtX64_b196 (by t_kernel_rfl)

theorem lkFkRtX64_cm212 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext212 [] 0
      [lkFkRtX64Mat.fn.f212] [lkFkRtX64_h212] =
    .ok (lkFkRtX64_c212, [(lkFkRtX64Mat.fn.f212.name, lkFkRtX64_b212)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext212 [] 0
    lkFkRtX64Mat.fn.f212 lkFkRtX64Mat.flat.f212 rfl
    lkFkRtX64_h212 lkFkRtX64_c212 lkFkRtX64_b212 (by t_kernel_rfl)

theorem lkFkRtX64_cm228 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext228 [] 0
      [lkFkRtX64Mat.fn.f228] [lkFkRtX64_h228] =
    .ok (lkFkRtX64_c228, [(lkFkRtX64Mat.fn.f228.name, lkFkRtX64_b228)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext228 [] 0
    lkFkRtX64Mat.fn.f228 lkFkRtX64Mat.flat.f228 rfl
    lkFkRtX64_h228 lkFkRtX64_c228 lkFkRtX64_b228 (by t_kernel_rfl)

theorem lkFkRtX64_cm244 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext244 [] 0
      [lkFkRtX64Mat.fn.f244] [lkFkRtX64_h244] =
    .ok (lkFkRtX64_c244, [(lkFkRtX64Mat.fn.f244.name, lkFkRtX64_b244)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext244 [] 0
    lkFkRtX64Mat.fn.f244 lkFkRtX64Mat.flat.f244 rfl
    lkFkRtX64_h244 lkFkRtX64_c244 lkFkRtX64_b244 (by t_kernel_rfl)

theorem lkFkRtX64_cm260 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext260 [] 0
      [lkFkRtX64Mat.fn.f260] [lkFkRtX64_h260] =
    .ok (lkFkRtX64_c260, [(lkFkRtX64Mat.fn.f260.name, lkFkRtX64_b260)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext260 [] 0
    lkFkRtX64Mat.fn.f260 lkFkRtX64Mat.flat.f260 rfl
    lkFkRtX64_h260 lkFkRtX64_c260 lkFkRtX64_b260 (by t_kernel_rfl)

theorem lkFkRtX64_cm276 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext276 [] 0
      [lkFkRtX64Mat.fn.f276] [lkFkRtX64_h276] =
    .ok (lkFkRtX64_c276, [(lkFkRtX64Mat.fn.f276.name, lkFkRtX64_b276)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext276 [] 0
    lkFkRtX64Mat.fn.f276 lkFkRtX64Mat.flat.f276 rfl
    lkFkRtX64_h276 lkFkRtX64_c276 lkFkRtX64_b276 (by t_kernel_rfl)

theorem lkFkRtX64_cm292 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext292 [] 0
      [lkFkRtX64Mat.fn.f292] [lkFkRtX64_h292] =
    .ok (lkFkRtX64_c292, [(lkFkRtX64Mat.fn.f292.name, lkFkRtX64_b292)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext292 [] 0
    lkFkRtX64Mat.fn.f292 lkFkRtX64Mat.flat.f292 rfl
    lkFkRtX64_h292 lkFkRtX64_c292 lkFkRtX64_b292 (by t_kernel_rfl)

theorem lkFkRtX64_cm308 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext308 [] 0
      [lkFkRtX64Mat.fn.f308] [lkFkRtX64_h308] =
    .ok (lkFkRtX64_c308, [(lkFkRtX64Mat.fn.f308.name, lkFkRtX64_b308)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext308 [] 0
    lkFkRtX64Mat.fn.f308 lkFkRtX64Mat.flat.f308 rfl
    lkFkRtX64_h308 lkFkRtX64_c308 lkFkRtX64_b308 (by t_kernel_rfl)

theorem lkFkRtX64_cm324 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext324 [] 0
      [lkFkRtX64Mat.fn.f324] [lkFkRtX64_h324] =
    .ok (lkFkRtX64_c324, [(lkFkRtX64Mat.fn.f324.name, lkFkRtX64_b324)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext324 [] 0
    lkFkRtX64Mat.fn.f324 lkFkRtX64Mat.flat.f324 rfl
    lkFkRtX64_h324 lkFkRtX64_c324 lkFkRtX64_b324 (by t_kernel_rfl)

theorem lkFkRtX64_cm340 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext340 [] 0
      [lkFkRtX64Mat.fn.f340] [lkFkRtX64_h340] =
    .ok (lkFkRtX64_c340, [(lkFkRtX64Mat.fn.f340.name, lkFkRtX64_b340)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext340 [] 0
    lkFkRtX64Mat.fn.f340 lkFkRtX64Mat.flat.f340 rfl
    lkFkRtX64_h340 lkFkRtX64_c340 lkFkRtX64_b340 (by t_kernel_rfl)

theorem lkFkRtX64_cm356 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext356 [] 0
      [lkFkRtX64Mat.fn.f356] [lkFkRtX64_h356] =
    .ok (lkFkRtX64_c356, [(lkFkRtX64Mat.fn.f356.name, lkFkRtX64_b356)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext356 [] 0
    lkFkRtX64Mat.fn.f356 lkFkRtX64Mat.flat.f356 rfl
    lkFkRtX64_h356 lkFkRtX64_c356 lkFkRtX64_b356 (by t_kernel_rfl)

theorem lkFkRtX64_cm372 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext372 [] 0
      [lkFkRtX64Mat.fn.f372] [lkFkRtX64_h372] =
    .ok (lkFkRtX64_c372, [(lkFkRtX64Mat.fn.f372.name, lkFkRtX64_b372)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext372 [] 0
    lkFkRtX64Mat.fn.f372 lkFkRtX64Mat.flat.f372 rfl
    lkFkRtX64_h372 lkFkRtX64_c372 lkFkRtX64_b372 (by t_kernel_rfl)

theorem lkFkRtX64_cm388 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext388 [] 0
      [lkFkRtX64Mat.fn.f388] [lkFkRtX64_h388] =
    .ok (lkFkRtX64_c388, [(lkFkRtX64Mat.fn.f388.name, lkFkRtX64_b388)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext388 [] 0
    lkFkRtX64Mat.fn.f388 lkFkRtX64Mat.flat.f388 rfl
    lkFkRtX64_h388 lkFkRtX64_c388 lkFkRtX64_b388 (by t_kernel_rfl)

theorem lkFkRtX64_cm404 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext404 [] 0
      [lkFkRtX64Mat.fn.f404] [lkFkRtX64_h404] =
    .ok (lkFkRtX64_c404, [(lkFkRtX64Mat.fn.f404.name, lkFkRtX64_b404)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext404 [] 0
    lkFkRtX64Mat.fn.f404 lkFkRtX64Mat.flat.f404 rfl
    lkFkRtX64_h404 lkFkRtX64_c404 lkFkRtX64_b404 (by t_kernel_rfl)

theorem lkFkRtX64_cm420 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext420 [] 0
      [lkFkRtX64Mat.fn.f420] [lkFkRtX64_h420] =
    .ok (lkFkRtX64_c420, [(lkFkRtX64Mat.fn.f420.name, lkFkRtX64_b420)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext420 [] 0
    lkFkRtX64Mat.fn.f420 lkFkRtX64Mat.flat.f420 rfl
    lkFkRtX64_h420 lkFkRtX64_c420 lkFkRtX64_b420 (by t_kernel_rfl)

theorem lkFkRtX64_cm436 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext436 [] 0
      [lkFkRtX64Mat.fn.f436] [lkFkRtX64_h436] =
    .ok (lkFkRtX64_c436, [(lkFkRtX64Mat.fn.f436.name, lkFkRtX64_b436)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext436 [] 0
    lkFkRtX64Mat.fn.f436 lkFkRtX64Mat.flat.f436 rfl
    lkFkRtX64_h436 lkFkRtX64_c436 lkFkRtX64_b436 (by t_kernel_rfl)

end LeanQbeTest.T.Lk3cFullKernelX64RtS4
