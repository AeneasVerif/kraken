/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbeTest.T.Lk3cFullKernelX64RtPlan
import LeanQbe.T.Examples.LeanKernel.FullKernelElf

/-! X64 `Rt` kernel-check shard `2/16` (`28` fns). -/

set_option autoImplicit false

public section

namespace LeanQbeTest.T.Lk3cFullKernelX64RtS2

open LeanQbe.T LeanQbe.T.Amd64 LeanQbe.T.Examples.LeanKernel.FullKernelElf
open LeanQbeTest.T.Lk3cFullKernelX64RtPlan

theorem lkFkRtX64_cm2 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext2 [] 0
      [lkFkRtX64Mat.fn.f2] [lkFkRtX64_h2] =
    .ok (lkFkRtX64_c2, [(lkFkRtX64Mat.fn.f2.name, lkFkRtX64_b2)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext2 [] 0
    lkFkRtX64Mat.fn.f2 lkFkRtX64Mat.flat.f2 rfl
    lkFkRtX64_h2 lkFkRtX64_c2 lkFkRtX64_b2 (by t_kernel_rfl)

theorem lkFkRtX64_cm18 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext18 [] 0
      [lkFkRtX64Mat.fn.f18] [lkFkRtX64_h18] =
    .ok (lkFkRtX64_c18, [(lkFkRtX64Mat.fn.f18.name, lkFkRtX64_b18)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext18 [] 0
    lkFkRtX64Mat.fn.f18 lkFkRtX64Mat.flat.f18 rfl
    lkFkRtX64_h18 lkFkRtX64_c18 lkFkRtX64_b18 (by t_kernel_rfl)

theorem lkFkRtX64_cm34 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext34 [] 0
      [lkFkRtX64Mat.fn.f34] [lkFkRtX64_h34] =
    .ok (lkFkRtX64_c34, [(lkFkRtX64Mat.fn.f34.name, lkFkRtX64_b34)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext34 [] 0
    lkFkRtX64Mat.fn.f34 lkFkRtX64Mat.flat.f34 rfl
    lkFkRtX64_h34 lkFkRtX64_c34 lkFkRtX64_b34 (by t_kernel_rfl)

theorem lkFkRtX64_cm50 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext50 [] 0
      [lkFkRtX64Mat.fn.f50] [lkFkRtX64_h50] =
    .ok (lkFkRtX64_c50, [(lkFkRtX64Mat.fn.f50.name, lkFkRtX64_b50)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext50 [] 0
    lkFkRtX64Mat.fn.f50 lkFkRtX64Mat.flat.f50 rfl
    lkFkRtX64_h50 lkFkRtX64_c50 lkFkRtX64_b50 (by t_kernel_rfl)

theorem lkFkRtX64_cm66 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext66 [] 0
      [lkFkRtX64Mat.fn.f66] [lkFkRtX64_h66] =
    .ok (lkFkRtX64_c66, [(lkFkRtX64Mat.fn.f66.name, lkFkRtX64_b66)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext66 [] 0
    lkFkRtX64Mat.fn.f66 lkFkRtX64Mat.flat.f66 rfl
    lkFkRtX64_h66 lkFkRtX64_c66 lkFkRtX64_b66 (by t_kernel_rfl)

theorem lkFkRtX64_cm82 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext82 [] 0
      [lkFkRtX64Mat.fn.f82] [lkFkRtX64_h82] =
    .ok (lkFkRtX64_c82, [(lkFkRtX64Mat.fn.f82.name, lkFkRtX64_b82)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext82 [] 0
    lkFkRtX64Mat.fn.f82 lkFkRtX64Mat.flat.f82 rfl
    lkFkRtX64_h82 lkFkRtX64_c82 lkFkRtX64_b82 (by t_kernel_rfl)

theorem lkFkRtX64_cm98 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext98 [] 0
      [lkFkRtX64Mat.fn.f98] [lkFkRtX64_h98] =
    .ok (lkFkRtX64_c98, [(lkFkRtX64Mat.fn.f98.name, lkFkRtX64_b98)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext98 [] 0
    lkFkRtX64Mat.fn.f98 lkFkRtX64Mat.flat.f98 rfl
    lkFkRtX64_h98 lkFkRtX64_c98 lkFkRtX64_b98 (by t_kernel_rfl)

theorem lkFkRtX64_cm114 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext114 [] 0
      [lkFkRtX64Mat.fn.f114] [lkFkRtX64_h114] =
    .ok (lkFkRtX64_c114, [(lkFkRtX64Mat.fn.f114.name, lkFkRtX64_b114)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext114 [] 0
    lkFkRtX64Mat.fn.f114 lkFkRtX64Mat.flat.f114 rfl
    lkFkRtX64_h114 lkFkRtX64_c114 lkFkRtX64_b114 (by t_kernel_rfl)

theorem lkFkRtX64_cm130 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext130 [] 0
      [lkFkRtX64Mat.fn.f130] [lkFkRtX64_h130] =
    .ok (lkFkRtX64_c130, [(lkFkRtX64Mat.fn.f130.name, lkFkRtX64_b130)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext130 [] 0
    lkFkRtX64Mat.fn.f130 lkFkRtX64Mat.flat.f130 rfl
    lkFkRtX64_h130 lkFkRtX64_c130 lkFkRtX64_b130 (by t_kernel_rfl)

theorem lkFkRtX64_cm146 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext146 [] 0
      [lkFkRtX64Mat.fn.f146] [lkFkRtX64_h146] =
    .ok (lkFkRtX64_c146, [(lkFkRtX64Mat.fn.f146.name, lkFkRtX64_b146)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext146 [] 0
    lkFkRtX64Mat.fn.f146 lkFkRtX64Mat.flat.f146 rfl
    lkFkRtX64_h146 lkFkRtX64_c146 lkFkRtX64_b146 (by t_kernel_rfl)

theorem lkFkRtX64_cm162 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext162 [] 0
      [lkFkRtX64Mat.fn.f162] [lkFkRtX64_h162] =
    .ok (lkFkRtX64_c162, [(lkFkRtX64Mat.fn.f162.name, lkFkRtX64_b162)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext162 [] 0
    lkFkRtX64Mat.fn.f162 lkFkRtX64Mat.flat.f162 rfl
    lkFkRtX64_h162 lkFkRtX64_c162 lkFkRtX64_b162 (by t_kernel_rfl)

theorem lkFkRtX64_cm178 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext178 [] 0
      [lkFkRtX64Mat.fn.f178] [lkFkRtX64_h178] =
    .ok (lkFkRtX64_c178, [(lkFkRtX64Mat.fn.f178.name, lkFkRtX64_b178)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext178 [] 0
    lkFkRtX64Mat.fn.f178 lkFkRtX64Mat.flat.f178 rfl
    lkFkRtX64_h178 lkFkRtX64_c178 lkFkRtX64_b178 (by t_kernel_rfl)

theorem lkFkRtX64_cm194 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext194 [] 0
      [lkFkRtX64Mat.fn.f194] [lkFkRtX64_h194] =
    .ok (lkFkRtX64_c194, [(lkFkRtX64Mat.fn.f194.name, lkFkRtX64_b194)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext194 [] 0
    lkFkRtX64Mat.fn.f194 lkFkRtX64Mat.flat.f194 rfl
    lkFkRtX64_h194 lkFkRtX64_c194 lkFkRtX64_b194 (by t_kernel_rfl)

theorem lkFkRtX64_cm210 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext210 [] 0
      [lkFkRtX64Mat.fn.f210] [lkFkRtX64_h210] =
    .ok (lkFkRtX64_c210, [(lkFkRtX64Mat.fn.f210.name, lkFkRtX64_b210)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext210 [] 0
    lkFkRtX64Mat.fn.f210 lkFkRtX64Mat.flat.f210 rfl
    lkFkRtX64_h210 lkFkRtX64_c210 lkFkRtX64_b210 (by t_kernel_rfl)

theorem lkFkRtX64_cm226 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext226 [] 0
      [lkFkRtX64Mat.fn.f226] [lkFkRtX64_h226] =
    .ok (lkFkRtX64_c226, [(lkFkRtX64Mat.fn.f226.name, lkFkRtX64_b226)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext226 [] 0
    lkFkRtX64Mat.fn.f226 lkFkRtX64Mat.flat.f226 rfl
    lkFkRtX64_h226 lkFkRtX64_c226 lkFkRtX64_b226 (by t_kernel_rfl)

theorem lkFkRtX64_cm242 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext242 [] 0
      [lkFkRtX64Mat.fn.f242] [lkFkRtX64_h242] =
    .ok (lkFkRtX64_c242, [(lkFkRtX64Mat.fn.f242.name, lkFkRtX64_b242)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext242 [] 0
    lkFkRtX64Mat.fn.f242 lkFkRtX64Mat.flat.f242 rfl
    lkFkRtX64_h242 lkFkRtX64_c242 lkFkRtX64_b242 (by t_kernel_rfl)

theorem lkFkRtX64_cm258 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext258 [] 0
      [lkFkRtX64Mat.fn.f258] [lkFkRtX64_h258] =
    .ok (lkFkRtX64_c258, [(lkFkRtX64Mat.fn.f258.name, lkFkRtX64_b258)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext258 [] 0
    lkFkRtX64Mat.fn.f258 lkFkRtX64Mat.flat.f258 rfl
    lkFkRtX64_h258 lkFkRtX64_c258 lkFkRtX64_b258 (by t_kernel_rfl)

theorem lkFkRtX64_cm274 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext274 [] 0
      [lkFkRtX64Mat.fn.f274] [lkFkRtX64_h274] =
    .ok (lkFkRtX64_c274, [(lkFkRtX64Mat.fn.f274.name, lkFkRtX64_b274)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext274 [] 0
    lkFkRtX64Mat.fn.f274 lkFkRtX64Mat.flat.f274 rfl
    lkFkRtX64_h274 lkFkRtX64_c274 lkFkRtX64_b274 (by t_kernel_rfl)

theorem lkFkRtX64_cm290 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext290 [] 0
      [lkFkRtX64Mat.fn.f290] [lkFkRtX64_h290] =
    .ok (lkFkRtX64_c290, [(lkFkRtX64Mat.fn.f290.name, lkFkRtX64_b290)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext290 [] 0
    lkFkRtX64Mat.fn.f290 lkFkRtX64Mat.flat.f290 rfl
    lkFkRtX64_h290 lkFkRtX64_c290 lkFkRtX64_b290 (by t_kernel_rfl)

theorem lkFkRtX64_cm306 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext306 [] 0
      [lkFkRtX64Mat.fn.f306] [lkFkRtX64_h306] =
    .ok (lkFkRtX64_c306, [(lkFkRtX64Mat.fn.f306.name, lkFkRtX64_b306)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext306 [] 0
    lkFkRtX64Mat.fn.f306 lkFkRtX64Mat.flat.f306 rfl
    lkFkRtX64_h306 lkFkRtX64_c306 lkFkRtX64_b306 (by t_kernel_rfl)

theorem lkFkRtX64_cm322 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext322 [] 0
      [lkFkRtX64Mat.fn.f322] [lkFkRtX64_h322] =
    .ok (lkFkRtX64_c322, [(lkFkRtX64Mat.fn.f322.name, lkFkRtX64_b322)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext322 [] 0
    lkFkRtX64Mat.fn.f322 lkFkRtX64Mat.flat.f322 rfl
    lkFkRtX64_h322 lkFkRtX64_c322 lkFkRtX64_b322 (by t_kernel_rfl)

theorem lkFkRtX64_cm338 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext338 [] 0
      [lkFkRtX64Mat.fn.f338] [lkFkRtX64_h338] =
    .ok (lkFkRtX64_c338, [(lkFkRtX64Mat.fn.f338.name, lkFkRtX64_b338)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext338 [] 0
    lkFkRtX64Mat.fn.f338 lkFkRtX64Mat.flat.f338 rfl
    lkFkRtX64_h338 lkFkRtX64_c338 lkFkRtX64_b338 (by t_kernel_rfl)

theorem lkFkRtX64_cm354 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext354 [] 0
      [lkFkRtX64Mat.fn.f354] [lkFkRtX64_h354] =
    .ok (lkFkRtX64_c354, [(lkFkRtX64Mat.fn.f354.name, lkFkRtX64_b354)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext354 [] 0
    lkFkRtX64Mat.fn.f354 lkFkRtX64Mat.flat.f354 rfl
    lkFkRtX64_h354 lkFkRtX64_c354 lkFkRtX64_b354 (by t_kernel_rfl)

theorem lkFkRtX64_cm370 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext370 [] 0
      [lkFkRtX64Mat.fn.f370] [lkFkRtX64_h370] =
    .ok (lkFkRtX64_c370, [(lkFkRtX64Mat.fn.f370.name, lkFkRtX64_b370)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext370 [] 0
    lkFkRtX64Mat.fn.f370 lkFkRtX64Mat.flat.f370 rfl
    lkFkRtX64_h370 lkFkRtX64_c370 lkFkRtX64_b370 (by t_kernel_rfl)

theorem lkFkRtX64_cm386 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext386 [] 0
      [lkFkRtX64Mat.fn.f386] [lkFkRtX64_h386] =
    .ok (lkFkRtX64_c386, [(lkFkRtX64Mat.fn.f386.name, lkFkRtX64_b386)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext386 [] 0
    lkFkRtX64Mat.fn.f386 lkFkRtX64Mat.flat.f386 rfl
    lkFkRtX64_h386 lkFkRtX64_c386 lkFkRtX64_b386 (by t_kernel_rfl)

theorem lkFkRtX64_cm402 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext402 [] 0
      [lkFkRtX64Mat.fn.f402] [lkFkRtX64_h402] =
    .ok (lkFkRtX64_c402, [(lkFkRtX64Mat.fn.f402.name, lkFkRtX64_b402)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext402 [] 0
    lkFkRtX64Mat.fn.f402 lkFkRtX64Mat.flat.f402 rfl
    lkFkRtX64_h402 lkFkRtX64_c402 lkFkRtX64_b402 (by t_kernel_rfl)

theorem lkFkRtX64_cm418 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext418 [] 0
      [lkFkRtX64Mat.fn.f418] [lkFkRtX64_h418] =
    .ok (lkFkRtX64_c418, [(lkFkRtX64Mat.fn.f418.name, lkFkRtX64_b418)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext418 [] 0
    lkFkRtX64Mat.fn.f418 lkFkRtX64Mat.flat.f418 rfl
    lkFkRtX64_h418 lkFkRtX64_c418 lkFkRtX64_b418 (by t_kernel_rfl)

theorem lkFkRtX64_cm434 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext434 [] 0
      [lkFkRtX64Mat.fn.f434] [lkFkRtX64_h434] =
    .ok (lkFkRtX64_c434, [(lkFkRtX64Mat.fn.f434.name, lkFkRtX64_b434)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext434 [] 0
    lkFkRtX64Mat.fn.f434 lkFkRtX64Mat.flat.f434 rfl
    lkFkRtX64_h434 lkFkRtX64_c434 lkFkRtX64_b434 (by t_kernel_rfl)

end LeanQbeTest.T.Lk3cFullKernelX64RtS2
