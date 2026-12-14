/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbeTest.T.Lk3cFullKernelArm64RtPlan
import LeanQbe.T.Examples.LeanKernel.FullKernelElf

/-! Arm64 `Rt` kernel-check shard `10/16` (`27` fns). -/

set_option autoImplicit false

public section

namespace LeanQbeTest.T.Lk3cFullKernelArm64RtS10

open LeanQbe.T LeanQbe.T.Arm64 LeanQbe.T.Examples.LeanKernel.FullKernelElf
open LeanQbeTest.T.Lk3cFullKernelArm64RtPlan

theorem lkFkRtArm64_cm10 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext10 [] 0
      [lkFkRtArm64Mat.fn.f10] [lkFkRtArm64_h10] =
    .ok (lkFkRtArm64_c10, [(lkFkRtArm64Mat.fn.f10.name, lkFkRtArm64_b10)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext10 [] 0
    lkFkRtArm64Mat.fn.f10 lkFkRtArm64Mat.flat.f10 rfl
    lkFkRtArm64_h10 lkFkRtArm64_c10 lkFkRtArm64_b10 (by t_kernel_rfl)

theorem lkFkRtArm64_cm26 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext26 [] 0
      [lkFkRtArm64Mat.fn.f26] [lkFkRtArm64_h26] =
    .ok (lkFkRtArm64_c26, [(lkFkRtArm64Mat.fn.f26.name, lkFkRtArm64_b26)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext26 [] 0
    lkFkRtArm64Mat.fn.f26 lkFkRtArm64Mat.flat.f26 rfl
    lkFkRtArm64_h26 lkFkRtArm64_c26 lkFkRtArm64_b26 (by t_kernel_rfl)

theorem lkFkRtArm64_cm42 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext42 [] 0
      [lkFkRtArm64Mat.fn.f42] [lkFkRtArm64_h42] =
    .ok (lkFkRtArm64_c42, [(lkFkRtArm64Mat.fn.f42.name, lkFkRtArm64_b42)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext42 [] 0
    lkFkRtArm64Mat.fn.f42 lkFkRtArm64Mat.flat.f42 rfl
    lkFkRtArm64_h42 lkFkRtArm64_c42 lkFkRtArm64_b42 (by t_kernel_rfl)

theorem lkFkRtArm64_cm58 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext58 [] 0
      [lkFkRtArm64Mat.fn.f58] [lkFkRtArm64_h58] =
    .ok (lkFkRtArm64_c58, [(lkFkRtArm64Mat.fn.f58.name, lkFkRtArm64_b58)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext58 [] 0
    lkFkRtArm64Mat.fn.f58 lkFkRtArm64Mat.flat.f58 rfl
    lkFkRtArm64_h58 lkFkRtArm64_c58 lkFkRtArm64_b58 (by t_kernel_rfl)

theorem lkFkRtArm64_cm74 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext74 [] 0
      [lkFkRtArm64Mat.fn.f74] [lkFkRtArm64_h74] =
    .ok (lkFkRtArm64_c74, [(lkFkRtArm64Mat.fn.f74.name, lkFkRtArm64_b74)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext74 [] 0
    lkFkRtArm64Mat.fn.f74 lkFkRtArm64Mat.flat.f74 rfl
    lkFkRtArm64_h74 lkFkRtArm64_c74 lkFkRtArm64_b74 (by t_kernel_rfl)

theorem lkFkRtArm64_cm90 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext90 [] 0
      [lkFkRtArm64Mat.fn.f90] [lkFkRtArm64_h90] =
    .ok (lkFkRtArm64_c90, [(lkFkRtArm64Mat.fn.f90.name, lkFkRtArm64_b90)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext90 [] 0
    lkFkRtArm64Mat.fn.f90 lkFkRtArm64Mat.flat.f90 rfl
    lkFkRtArm64_h90 lkFkRtArm64_c90 lkFkRtArm64_b90 (by t_kernel_rfl)

theorem lkFkRtArm64_cm106 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext106 [] 0
      [lkFkRtArm64Mat.fn.f106] [lkFkRtArm64_h106] =
    .ok (lkFkRtArm64_c106, [(lkFkRtArm64Mat.fn.f106.name, lkFkRtArm64_b106)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext106 [] 0
    lkFkRtArm64Mat.fn.f106 lkFkRtArm64Mat.flat.f106 rfl
    lkFkRtArm64_h106 lkFkRtArm64_c106 lkFkRtArm64_b106 (by t_kernel_rfl)

theorem lkFkRtArm64_cm122 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext122 [] 0
      [lkFkRtArm64Mat.fn.f122] [lkFkRtArm64_h122] =
    .ok (lkFkRtArm64_c122, [(lkFkRtArm64Mat.fn.f122.name, lkFkRtArm64_b122)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext122 [] 0
    lkFkRtArm64Mat.fn.f122 lkFkRtArm64Mat.flat.f122 rfl
    lkFkRtArm64_h122 lkFkRtArm64_c122 lkFkRtArm64_b122 (by t_kernel_rfl)

theorem lkFkRtArm64_cm138 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext138 [] 0
      [lkFkRtArm64Mat.fn.f138] [lkFkRtArm64_h138] =
    .ok (lkFkRtArm64_c138, [(lkFkRtArm64Mat.fn.f138.name, lkFkRtArm64_b138)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext138 [] 0
    lkFkRtArm64Mat.fn.f138 lkFkRtArm64Mat.flat.f138 rfl
    lkFkRtArm64_h138 lkFkRtArm64_c138 lkFkRtArm64_b138 (by t_kernel_rfl)

theorem lkFkRtArm64_cm154 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext154 [] 0
      [lkFkRtArm64Mat.fn.f154] [lkFkRtArm64_h154] =
    .ok (lkFkRtArm64_c154, [(lkFkRtArm64Mat.fn.f154.name, lkFkRtArm64_b154)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext154 [] 0
    lkFkRtArm64Mat.fn.f154 lkFkRtArm64Mat.flat.f154 rfl
    lkFkRtArm64_h154 lkFkRtArm64_c154 lkFkRtArm64_b154 (by t_kernel_rfl)

theorem lkFkRtArm64_cm170 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext170 [] 0
      [lkFkRtArm64Mat.fn.f170] [lkFkRtArm64_h170] =
    .ok (lkFkRtArm64_c170, [(lkFkRtArm64Mat.fn.f170.name, lkFkRtArm64_b170)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext170 [] 0
    lkFkRtArm64Mat.fn.f170 lkFkRtArm64Mat.flat.f170 rfl
    lkFkRtArm64_h170 lkFkRtArm64_c170 lkFkRtArm64_b170 (by t_kernel_rfl)

theorem lkFkRtArm64_cm186 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext186 [] 0
      [lkFkRtArm64Mat.fn.f186] [lkFkRtArm64_h186] =
    .ok (lkFkRtArm64_c186, [(lkFkRtArm64Mat.fn.f186.name, lkFkRtArm64_b186)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext186 [] 0
    lkFkRtArm64Mat.fn.f186 lkFkRtArm64Mat.flat.f186 rfl
    lkFkRtArm64_h186 lkFkRtArm64_c186 lkFkRtArm64_b186 (by t_kernel_rfl)

theorem lkFkRtArm64_cm202 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext202 [] 0
      [lkFkRtArm64Mat.fn.f202] [lkFkRtArm64_h202] =
    .ok (lkFkRtArm64_c202, [(lkFkRtArm64Mat.fn.f202.name, lkFkRtArm64_b202)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext202 [] 0
    lkFkRtArm64Mat.fn.f202 lkFkRtArm64Mat.flat.f202 rfl
    lkFkRtArm64_h202 lkFkRtArm64_c202 lkFkRtArm64_b202 (by t_kernel_rfl)

theorem lkFkRtArm64_cm218 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext218 [] 0
      [lkFkRtArm64Mat.fn.f218] [lkFkRtArm64_h218] =
    .ok (lkFkRtArm64_c218, [(lkFkRtArm64Mat.fn.f218.name, lkFkRtArm64_b218)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext218 [] 0
    lkFkRtArm64Mat.fn.f218 lkFkRtArm64Mat.flat.f218 rfl
    lkFkRtArm64_h218 lkFkRtArm64_c218 lkFkRtArm64_b218 (by t_kernel_rfl)

theorem lkFkRtArm64_cm234 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext234 [] 0
      [lkFkRtArm64Mat.fn.f234] [lkFkRtArm64_h234] =
    .ok (lkFkRtArm64_c234, [(lkFkRtArm64Mat.fn.f234.name, lkFkRtArm64_b234)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext234 [] 0
    lkFkRtArm64Mat.fn.f234 lkFkRtArm64Mat.flat.f234 rfl
    lkFkRtArm64_h234 lkFkRtArm64_c234 lkFkRtArm64_b234 (by t_kernel_rfl)

theorem lkFkRtArm64_cm250 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext250 [] 0
      [lkFkRtArm64Mat.fn.f250] [lkFkRtArm64_h250] =
    .ok (lkFkRtArm64_c250, [(lkFkRtArm64Mat.fn.f250.name, lkFkRtArm64_b250)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext250 [] 0
    lkFkRtArm64Mat.fn.f250 lkFkRtArm64Mat.flat.f250 rfl
    lkFkRtArm64_h250 lkFkRtArm64_c250 lkFkRtArm64_b250 (by t_kernel_rfl)

theorem lkFkRtArm64_cm266 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext266 [] 0
      [lkFkRtArm64Mat.fn.f266] [lkFkRtArm64_h266] =
    .ok (lkFkRtArm64_c266, [(lkFkRtArm64Mat.fn.f266.name, lkFkRtArm64_b266)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext266 [] 0
    lkFkRtArm64Mat.fn.f266 lkFkRtArm64Mat.flat.f266 rfl
    lkFkRtArm64_h266 lkFkRtArm64_c266 lkFkRtArm64_b266 (by t_kernel_rfl)

theorem lkFkRtArm64_cm282 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext282 [] 0
      [lkFkRtArm64Mat.fn.f282] [lkFkRtArm64_h282] =
    .ok (lkFkRtArm64_c282, [(lkFkRtArm64Mat.fn.f282.name, lkFkRtArm64_b282)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext282 [] 0
    lkFkRtArm64Mat.fn.f282 lkFkRtArm64Mat.flat.f282 rfl
    lkFkRtArm64_h282 lkFkRtArm64_c282 lkFkRtArm64_b282 (by t_kernel_rfl)

theorem lkFkRtArm64_cm298 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext298 [] 0
      [lkFkRtArm64Mat.fn.f298] [lkFkRtArm64_h298] =
    .ok (lkFkRtArm64_c298, [(lkFkRtArm64Mat.fn.f298.name, lkFkRtArm64_b298)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext298 [] 0
    lkFkRtArm64Mat.fn.f298 lkFkRtArm64Mat.flat.f298 rfl
    lkFkRtArm64_h298 lkFkRtArm64_c298 lkFkRtArm64_b298 (by t_kernel_rfl)

theorem lkFkRtArm64_cm314 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext314 [] 0
      [lkFkRtArm64Mat.fn.f314] [lkFkRtArm64_h314] =
    .ok (lkFkRtArm64_c314, [(lkFkRtArm64Mat.fn.f314.name, lkFkRtArm64_b314)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext314 [] 0
    lkFkRtArm64Mat.fn.f314 lkFkRtArm64Mat.flat.f314 rfl
    lkFkRtArm64_h314 lkFkRtArm64_c314 lkFkRtArm64_b314 (by t_kernel_rfl)

theorem lkFkRtArm64_cm330 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext330 [] 0
      [lkFkRtArm64Mat.fn.f330] [lkFkRtArm64_h330] =
    .ok (lkFkRtArm64_c330, [(lkFkRtArm64Mat.fn.f330.name, lkFkRtArm64_b330)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext330 [] 0
    lkFkRtArm64Mat.fn.f330 lkFkRtArm64Mat.flat.f330 rfl
    lkFkRtArm64_h330 lkFkRtArm64_c330 lkFkRtArm64_b330 (by t_kernel_rfl)

theorem lkFkRtArm64_cm346 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext346 [] 0
      [lkFkRtArm64Mat.fn.f346] [lkFkRtArm64_h346] =
    .ok (lkFkRtArm64_c346, [(lkFkRtArm64Mat.fn.f346.name, lkFkRtArm64_b346)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext346 [] 0
    lkFkRtArm64Mat.fn.f346 lkFkRtArm64Mat.flat.f346 rfl
    lkFkRtArm64_h346 lkFkRtArm64_c346 lkFkRtArm64_b346 (by t_kernel_rfl)

theorem lkFkRtArm64_cm362 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext362 [] 0
      [lkFkRtArm64Mat.fn.f362] [lkFkRtArm64_h362] =
    .ok (lkFkRtArm64_c362, [(lkFkRtArm64Mat.fn.f362.name, lkFkRtArm64_b362)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext362 [] 0
    lkFkRtArm64Mat.fn.f362 lkFkRtArm64Mat.flat.f362 rfl
    lkFkRtArm64_h362 lkFkRtArm64_c362 lkFkRtArm64_b362 (by t_kernel_rfl)

theorem lkFkRtArm64_cm378 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext378 [] 0
      [lkFkRtArm64Mat.fn.f378] [lkFkRtArm64_h378] =
    .ok (lkFkRtArm64_c378, [(lkFkRtArm64Mat.fn.f378.name, lkFkRtArm64_b378)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext378 [] 0
    lkFkRtArm64Mat.fn.f378 lkFkRtArm64Mat.flat.f378 rfl
    lkFkRtArm64_h378 lkFkRtArm64_c378 lkFkRtArm64_b378 (by t_kernel_rfl)

theorem lkFkRtArm64_cm394 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext394 [] 0
      [lkFkRtArm64Mat.fn.f394] [lkFkRtArm64_h394] =
    .ok (lkFkRtArm64_c394, [(lkFkRtArm64Mat.fn.f394.name, lkFkRtArm64_b394)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext394 [] 0
    lkFkRtArm64Mat.fn.f394 lkFkRtArm64Mat.flat.f394 rfl
    lkFkRtArm64_h394 lkFkRtArm64_c394 lkFkRtArm64_b394 (by t_kernel_rfl)

theorem lkFkRtArm64_cm410 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext410 [] 0
      [lkFkRtArm64Mat.fn.f410] [lkFkRtArm64_h410] =
    .ok (lkFkRtArm64_c410, [(lkFkRtArm64Mat.fn.f410.name, lkFkRtArm64_b410)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext410 [] 0
    lkFkRtArm64Mat.fn.f410 lkFkRtArm64Mat.flat.f410 rfl
    lkFkRtArm64_h410 lkFkRtArm64_c410 lkFkRtArm64_b410 (by t_kernel_rfl)

theorem lkFkRtArm64_cm426 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext426 [] 0
      [lkFkRtArm64Mat.fn.f426] [lkFkRtArm64_h426] =
    .ok (lkFkRtArm64_c426, [(lkFkRtArm64Mat.fn.f426.name, lkFkRtArm64_b426)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext426 [] 0
    lkFkRtArm64Mat.fn.f426 lkFkRtArm64Mat.flat.f426 rfl
    lkFkRtArm64_h426 lkFkRtArm64_c426 lkFkRtArm64_b426 (by t_kernel_rfl)

end LeanQbeTest.T.Lk3cFullKernelArm64RtS10
