/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbeTest.T.Lk3cFullKernelArm64RtPlan
import LeanQbe.T.Examples.LeanKernel.FullKernelElf

/-! Arm64 `Rt` kernel-check shard `2/16` (`28` fns). -/

set_option autoImplicit false

public section

namespace LeanQbeTest.T.Lk3cFullKernelArm64RtS2

open LeanQbe.T LeanQbe.T.Arm64 LeanQbe.T.Examples.LeanKernel.FullKernelElf
open LeanQbeTest.T.Lk3cFullKernelArm64RtPlan

theorem lkFkRtArm64_cm2 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext2 [] 0
      [lkFkRtArm64Mat.fn.f2] [lkFkRtArm64_h2] =
    .ok (lkFkRtArm64_c2, [(lkFkRtArm64Mat.fn.f2.name, lkFkRtArm64_b2)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext2 [] 0
    lkFkRtArm64Mat.fn.f2 lkFkRtArm64Mat.flat.f2 rfl
    lkFkRtArm64_h2 lkFkRtArm64_c2 lkFkRtArm64_b2 (by t_kernel_rfl)

theorem lkFkRtArm64_cm18 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext18 [] 0
      [lkFkRtArm64Mat.fn.f18] [lkFkRtArm64_h18] =
    .ok (lkFkRtArm64_c18, [(lkFkRtArm64Mat.fn.f18.name, lkFkRtArm64_b18)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext18 [] 0
    lkFkRtArm64Mat.fn.f18 lkFkRtArm64Mat.flat.f18 rfl
    lkFkRtArm64_h18 lkFkRtArm64_c18 lkFkRtArm64_b18 (by t_kernel_rfl)

theorem lkFkRtArm64_cm34 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext34 [] 0
      [lkFkRtArm64Mat.fn.f34] [lkFkRtArm64_h34] =
    .ok (lkFkRtArm64_c34, [(lkFkRtArm64Mat.fn.f34.name, lkFkRtArm64_b34)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext34 [] 0
    lkFkRtArm64Mat.fn.f34 lkFkRtArm64Mat.flat.f34 rfl
    lkFkRtArm64_h34 lkFkRtArm64_c34 lkFkRtArm64_b34 (by t_kernel_rfl)

theorem lkFkRtArm64_cm50 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext50 [] 0
      [lkFkRtArm64Mat.fn.f50] [lkFkRtArm64_h50] =
    .ok (lkFkRtArm64_c50, [(lkFkRtArm64Mat.fn.f50.name, lkFkRtArm64_b50)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext50 [] 0
    lkFkRtArm64Mat.fn.f50 lkFkRtArm64Mat.flat.f50 rfl
    lkFkRtArm64_h50 lkFkRtArm64_c50 lkFkRtArm64_b50 (by t_kernel_rfl)

theorem lkFkRtArm64_cm66 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext66 [] 0
      [lkFkRtArm64Mat.fn.f66] [lkFkRtArm64_h66] =
    .ok (lkFkRtArm64_c66, [(lkFkRtArm64Mat.fn.f66.name, lkFkRtArm64_b66)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext66 [] 0
    lkFkRtArm64Mat.fn.f66 lkFkRtArm64Mat.flat.f66 rfl
    lkFkRtArm64_h66 lkFkRtArm64_c66 lkFkRtArm64_b66 (by t_kernel_rfl)

theorem lkFkRtArm64_cm82 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext82 [] 0
      [lkFkRtArm64Mat.fn.f82] [lkFkRtArm64_h82] =
    .ok (lkFkRtArm64_c82, [(lkFkRtArm64Mat.fn.f82.name, lkFkRtArm64_b82)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext82 [] 0
    lkFkRtArm64Mat.fn.f82 lkFkRtArm64Mat.flat.f82 rfl
    lkFkRtArm64_h82 lkFkRtArm64_c82 lkFkRtArm64_b82 (by t_kernel_rfl)

theorem lkFkRtArm64_cm98 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext98 [] 0
      [lkFkRtArm64Mat.fn.f98] [lkFkRtArm64_h98] =
    .ok (lkFkRtArm64_c98, [(lkFkRtArm64Mat.fn.f98.name, lkFkRtArm64_b98)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext98 [] 0
    lkFkRtArm64Mat.fn.f98 lkFkRtArm64Mat.flat.f98 rfl
    lkFkRtArm64_h98 lkFkRtArm64_c98 lkFkRtArm64_b98 (by t_kernel_rfl)

theorem lkFkRtArm64_cm114 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext114 [] 0
      [lkFkRtArm64Mat.fn.f114] [lkFkRtArm64_h114] =
    .ok (lkFkRtArm64_c114, [(lkFkRtArm64Mat.fn.f114.name, lkFkRtArm64_b114)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext114 [] 0
    lkFkRtArm64Mat.fn.f114 lkFkRtArm64Mat.flat.f114 rfl
    lkFkRtArm64_h114 lkFkRtArm64_c114 lkFkRtArm64_b114 (by t_kernel_rfl)

theorem lkFkRtArm64_cm130 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext130 [] 0
      [lkFkRtArm64Mat.fn.f130] [lkFkRtArm64_h130] =
    .ok (lkFkRtArm64_c130, [(lkFkRtArm64Mat.fn.f130.name, lkFkRtArm64_b130)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext130 [] 0
    lkFkRtArm64Mat.fn.f130 lkFkRtArm64Mat.flat.f130 rfl
    lkFkRtArm64_h130 lkFkRtArm64_c130 lkFkRtArm64_b130 (by t_kernel_rfl)

theorem lkFkRtArm64_cm146 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext146 [] 0
      [lkFkRtArm64Mat.fn.f146] [lkFkRtArm64_h146] =
    .ok (lkFkRtArm64_c146, [(lkFkRtArm64Mat.fn.f146.name, lkFkRtArm64_b146)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext146 [] 0
    lkFkRtArm64Mat.fn.f146 lkFkRtArm64Mat.flat.f146 rfl
    lkFkRtArm64_h146 lkFkRtArm64_c146 lkFkRtArm64_b146 (by t_kernel_rfl)

theorem lkFkRtArm64_cm162 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext162 [] 0
      [lkFkRtArm64Mat.fn.f162] [lkFkRtArm64_h162] =
    .ok (lkFkRtArm64_c162, [(lkFkRtArm64Mat.fn.f162.name, lkFkRtArm64_b162)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext162 [] 0
    lkFkRtArm64Mat.fn.f162 lkFkRtArm64Mat.flat.f162 rfl
    lkFkRtArm64_h162 lkFkRtArm64_c162 lkFkRtArm64_b162 (by t_kernel_rfl)

theorem lkFkRtArm64_cm178 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext178 [] 0
      [lkFkRtArm64Mat.fn.f178] [lkFkRtArm64_h178] =
    .ok (lkFkRtArm64_c178, [(lkFkRtArm64Mat.fn.f178.name, lkFkRtArm64_b178)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext178 [] 0
    lkFkRtArm64Mat.fn.f178 lkFkRtArm64Mat.flat.f178 rfl
    lkFkRtArm64_h178 lkFkRtArm64_c178 lkFkRtArm64_b178 (by t_kernel_rfl)

theorem lkFkRtArm64_cm194 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext194 [] 0
      [lkFkRtArm64Mat.fn.f194] [lkFkRtArm64_h194] =
    .ok (lkFkRtArm64_c194, [(lkFkRtArm64Mat.fn.f194.name, lkFkRtArm64_b194)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext194 [] 0
    lkFkRtArm64Mat.fn.f194 lkFkRtArm64Mat.flat.f194 rfl
    lkFkRtArm64_h194 lkFkRtArm64_c194 lkFkRtArm64_b194 (by t_kernel_rfl)

theorem lkFkRtArm64_cm210 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext210 [] 0
      [lkFkRtArm64Mat.fn.f210] [lkFkRtArm64_h210] =
    .ok (lkFkRtArm64_c210, [(lkFkRtArm64Mat.fn.f210.name, lkFkRtArm64_b210)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext210 [] 0
    lkFkRtArm64Mat.fn.f210 lkFkRtArm64Mat.flat.f210 rfl
    lkFkRtArm64_h210 lkFkRtArm64_c210 lkFkRtArm64_b210 (by t_kernel_rfl)

theorem lkFkRtArm64_cm226 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext226 [] 0
      [lkFkRtArm64Mat.fn.f226] [lkFkRtArm64_h226] =
    .ok (lkFkRtArm64_c226, [(lkFkRtArm64Mat.fn.f226.name, lkFkRtArm64_b226)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext226 [] 0
    lkFkRtArm64Mat.fn.f226 lkFkRtArm64Mat.flat.f226 rfl
    lkFkRtArm64_h226 lkFkRtArm64_c226 lkFkRtArm64_b226 (by t_kernel_rfl)

theorem lkFkRtArm64_cm242 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext242 [] 0
      [lkFkRtArm64Mat.fn.f242] [lkFkRtArm64_h242] =
    .ok (lkFkRtArm64_c242, [(lkFkRtArm64Mat.fn.f242.name, lkFkRtArm64_b242)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext242 [] 0
    lkFkRtArm64Mat.fn.f242 lkFkRtArm64Mat.flat.f242 rfl
    lkFkRtArm64_h242 lkFkRtArm64_c242 lkFkRtArm64_b242 (by t_kernel_rfl)

theorem lkFkRtArm64_cm258 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext258 [] 0
      [lkFkRtArm64Mat.fn.f258] [lkFkRtArm64_h258] =
    .ok (lkFkRtArm64_c258, [(lkFkRtArm64Mat.fn.f258.name, lkFkRtArm64_b258)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext258 [] 0
    lkFkRtArm64Mat.fn.f258 lkFkRtArm64Mat.flat.f258 rfl
    lkFkRtArm64_h258 lkFkRtArm64_c258 lkFkRtArm64_b258 (by t_kernel_rfl)

theorem lkFkRtArm64_cm274 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext274 [] 0
      [lkFkRtArm64Mat.fn.f274] [lkFkRtArm64_h274] =
    .ok (lkFkRtArm64_c274, [(lkFkRtArm64Mat.fn.f274.name, lkFkRtArm64_b274)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext274 [] 0
    lkFkRtArm64Mat.fn.f274 lkFkRtArm64Mat.flat.f274 rfl
    lkFkRtArm64_h274 lkFkRtArm64_c274 lkFkRtArm64_b274 (by t_kernel_rfl)

theorem lkFkRtArm64_cm290 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext290 [] 0
      [lkFkRtArm64Mat.fn.f290] [lkFkRtArm64_h290] =
    .ok (lkFkRtArm64_c290, [(lkFkRtArm64Mat.fn.f290.name, lkFkRtArm64_b290)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext290 [] 0
    lkFkRtArm64Mat.fn.f290 lkFkRtArm64Mat.flat.f290 rfl
    lkFkRtArm64_h290 lkFkRtArm64_c290 lkFkRtArm64_b290 (by t_kernel_rfl)

theorem lkFkRtArm64_cm306 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext306 [] 0
      [lkFkRtArm64Mat.fn.f306] [lkFkRtArm64_h306] =
    .ok (lkFkRtArm64_c306, [(lkFkRtArm64Mat.fn.f306.name, lkFkRtArm64_b306)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext306 [] 0
    lkFkRtArm64Mat.fn.f306 lkFkRtArm64Mat.flat.f306 rfl
    lkFkRtArm64_h306 lkFkRtArm64_c306 lkFkRtArm64_b306 (by t_kernel_rfl)

theorem lkFkRtArm64_cm322 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext322 [] 0
      [lkFkRtArm64Mat.fn.f322] [lkFkRtArm64_h322] =
    .ok (lkFkRtArm64_c322, [(lkFkRtArm64Mat.fn.f322.name, lkFkRtArm64_b322)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext322 [] 0
    lkFkRtArm64Mat.fn.f322 lkFkRtArm64Mat.flat.f322 rfl
    lkFkRtArm64_h322 lkFkRtArm64_c322 lkFkRtArm64_b322 (by t_kernel_rfl)

theorem lkFkRtArm64_cm338 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext338 [] 0
      [lkFkRtArm64Mat.fn.f338] [lkFkRtArm64_h338] =
    .ok (lkFkRtArm64_c338, [(lkFkRtArm64Mat.fn.f338.name, lkFkRtArm64_b338)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext338 [] 0
    lkFkRtArm64Mat.fn.f338 lkFkRtArm64Mat.flat.f338 rfl
    lkFkRtArm64_h338 lkFkRtArm64_c338 lkFkRtArm64_b338 (by t_kernel_rfl)

theorem lkFkRtArm64_cm354 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext354 [] 0
      [lkFkRtArm64Mat.fn.f354] [lkFkRtArm64_h354] =
    .ok (lkFkRtArm64_c354, [(lkFkRtArm64Mat.fn.f354.name, lkFkRtArm64_b354)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext354 [] 0
    lkFkRtArm64Mat.fn.f354 lkFkRtArm64Mat.flat.f354 rfl
    lkFkRtArm64_h354 lkFkRtArm64_c354 lkFkRtArm64_b354 (by t_kernel_rfl)

theorem lkFkRtArm64_cm370 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext370 [] 0
      [lkFkRtArm64Mat.fn.f370] [lkFkRtArm64_h370] =
    .ok (lkFkRtArm64_c370, [(lkFkRtArm64Mat.fn.f370.name, lkFkRtArm64_b370)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext370 [] 0
    lkFkRtArm64Mat.fn.f370 lkFkRtArm64Mat.flat.f370 rfl
    lkFkRtArm64_h370 lkFkRtArm64_c370 lkFkRtArm64_b370 (by t_kernel_rfl)

theorem lkFkRtArm64_cm386 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext386 [] 0
      [lkFkRtArm64Mat.fn.f386] [lkFkRtArm64_h386] =
    .ok (lkFkRtArm64_c386, [(lkFkRtArm64Mat.fn.f386.name, lkFkRtArm64_b386)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext386 [] 0
    lkFkRtArm64Mat.fn.f386 lkFkRtArm64Mat.flat.f386 rfl
    lkFkRtArm64_h386 lkFkRtArm64_c386 lkFkRtArm64_b386 (by t_kernel_rfl)

theorem lkFkRtArm64_cm402 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext402 [] 0
      [lkFkRtArm64Mat.fn.f402] [lkFkRtArm64_h402] =
    .ok (lkFkRtArm64_c402, [(lkFkRtArm64Mat.fn.f402.name, lkFkRtArm64_b402)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext402 [] 0
    lkFkRtArm64Mat.fn.f402 lkFkRtArm64Mat.flat.f402 rfl
    lkFkRtArm64_h402 lkFkRtArm64_c402 lkFkRtArm64_b402 (by t_kernel_rfl)

theorem lkFkRtArm64_cm418 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext418 [] 0
      [lkFkRtArm64Mat.fn.f418] [lkFkRtArm64_h418] =
    .ok (lkFkRtArm64_c418, [(lkFkRtArm64Mat.fn.f418.name, lkFkRtArm64_b418)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext418 [] 0
    lkFkRtArm64Mat.fn.f418 lkFkRtArm64Mat.flat.f418 rfl
    lkFkRtArm64_h418 lkFkRtArm64_c418 lkFkRtArm64_b418 (by t_kernel_rfl)

theorem lkFkRtArm64_cm434 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext434 [] 0
      [lkFkRtArm64Mat.fn.f434] [lkFkRtArm64_h434] =
    .ok (lkFkRtArm64_c434, [(lkFkRtArm64Mat.fn.f434.name, lkFkRtArm64_b434)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext434 [] 0
    lkFkRtArm64Mat.fn.f434 lkFkRtArm64Mat.flat.f434 rfl
    lkFkRtArm64_h434 lkFkRtArm64_c434 lkFkRtArm64_b434 (by t_kernel_rfl)

end LeanQbeTest.T.Lk3cFullKernelArm64RtS2
