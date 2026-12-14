/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbeTest.T.Lk3cFullKernelX64RtPlan
import LeanQbe.T.Examples.LeanKernel.FullKernelElf

/-! X64 `Rt` kernel-check shard `10/16` (`27` fns). -/

set_option autoImplicit false

public section

namespace LeanQbeTest.T.Lk3cFullKernelX64RtS10

open LeanQbe.T LeanQbe.T.Amd64 LeanQbe.T.Examples.LeanKernel.FullKernelElf
open LeanQbeTest.T.Lk3cFullKernelX64RtPlan

theorem lkFkRtX64_cm10 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext10 [] 0
      [lkFkRtX64Mat.fn.f10] [lkFkRtX64_h10] =
    .ok (lkFkRtX64_c10, [(lkFkRtX64Mat.fn.f10.name, lkFkRtX64_b10)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext10 [] 0
    lkFkRtX64Mat.fn.f10 lkFkRtX64Mat.flat.f10 rfl
    lkFkRtX64_h10 lkFkRtX64_c10 lkFkRtX64_b10 (by t_kernel_rfl)

theorem lkFkRtX64_cm26 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext26 [] 0
      [lkFkRtX64Mat.fn.f26] [lkFkRtX64_h26] =
    .ok (lkFkRtX64_c26, [(lkFkRtX64Mat.fn.f26.name, lkFkRtX64_b26)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext26 [] 0
    lkFkRtX64Mat.fn.f26 lkFkRtX64Mat.flat.f26 rfl
    lkFkRtX64_h26 lkFkRtX64_c26 lkFkRtX64_b26 (by t_kernel_rfl)

theorem lkFkRtX64_cm42 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext42 [] 0
      [lkFkRtX64Mat.fn.f42] [lkFkRtX64_h42] =
    .ok (lkFkRtX64_c42, [(lkFkRtX64Mat.fn.f42.name, lkFkRtX64_b42)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext42 [] 0
    lkFkRtX64Mat.fn.f42 lkFkRtX64Mat.flat.f42 rfl
    lkFkRtX64_h42 lkFkRtX64_c42 lkFkRtX64_b42 (by t_kernel_rfl)

theorem lkFkRtX64_cm58 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext58 [] 0
      [lkFkRtX64Mat.fn.f58] [lkFkRtX64_h58] =
    .ok (lkFkRtX64_c58, [(lkFkRtX64Mat.fn.f58.name, lkFkRtX64_b58)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext58 [] 0
    lkFkRtX64Mat.fn.f58 lkFkRtX64Mat.flat.f58 rfl
    lkFkRtX64_h58 lkFkRtX64_c58 lkFkRtX64_b58 (by t_kernel_rfl)

theorem lkFkRtX64_cm74 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext74 [] 0
      [lkFkRtX64Mat.fn.f74] [lkFkRtX64_h74] =
    .ok (lkFkRtX64_c74, [(lkFkRtX64Mat.fn.f74.name, lkFkRtX64_b74)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext74 [] 0
    lkFkRtX64Mat.fn.f74 lkFkRtX64Mat.flat.f74 rfl
    lkFkRtX64_h74 lkFkRtX64_c74 lkFkRtX64_b74 (by t_kernel_rfl)

theorem lkFkRtX64_cm90 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext90 [] 0
      [lkFkRtX64Mat.fn.f90] [lkFkRtX64_h90] =
    .ok (lkFkRtX64_c90, [(lkFkRtX64Mat.fn.f90.name, lkFkRtX64_b90)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext90 [] 0
    lkFkRtX64Mat.fn.f90 lkFkRtX64Mat.flat.f90 rfl
    lkFkRtX64_h90 lkFkRtX64_c90 lkFkRtX64_b90 (by t_kernel_rfl)

theorem lkFkRtX64_cm106 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext106 [] 0
      [lkFkRtX64Mat.fn.f106] [lkFkRtX64_h106] =
    .ok (lkFkRtX64_c106, [(lkFkRtX64Mat.fn.f106.name, lkFkRtX64_b106)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext106 [] 0
    lkFkRtX64Mat.fn.f106 lkFkRtX64Mat.flat.f106 rfl
    lkFkRtX64_h106 lkFkRtX64_c106 lkFkRtX64_b106 (by t_kernel_rfl)

theorem lkFkRtX64_cm122 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext122 [] 0
      [lkFkRtX64Mat.fn.f122] [lkFkRtX64_h122] =
    .ok (lkFkRtX64_c122, [(lkFkRtX64Mat.fn.f122.name, lkFkRtX64_b122)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext122 [] 0
    lkFkRtX64Mat.fn.f122 lkFkRtX64Mat.flat.f122 rfl
    lkFkRtX64_h122 lkFkRtX64_c122 lkFkRtX64_b122 (by t_kernel_rfl)

theorem lkFkRtX64_cm138 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext138 [] 0
      [lkFkRtX64Mat.fn.f138] [lkFkRtX64_h138] =
    .ok (lkFkRtX64_c138, [(lkFkRtX64Mat.fn.f138.name, lkFkRtX64_b138)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext138 [] 0
    lkFkRtX64Mat.fn.f138 lkFkRtX64Mat.flat.f138 rfl
    lkFkRtX64_h138 lkFkRtX64_c138 lkFkRtX64_b138 (by t_kernel_rfl)

theorem lkFkRtX64_cm154 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext154 [] 0
      [lkFkRtX64Mat.fn.f154] [lkFkRtX64_h154] =
    .ok (lkFkRtX64_c154, [(lkFkRtX64Mat.fn.f154.name, lkFkRtX64_b154)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext154 [] 0
    lkFkRtX64Mat.fn.f154 lkFkRtX64Mat.flat.f154 rfl
    lkFkRtX64_h154 lkFkRtX64_c154 lkFkRtX64_b154 (by t_kernel_rfl)

theorem lkFkRtX64_cm170 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext170 [] 0
      [lkFkRtX64Mat.fn.f170] [lkFkRtX64_h170] =
    .ok (lkFkRtX64_c170, [(lkFkRtX64Mat.fn.f170.name, lkFkRtX64_b170)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext170 [] 0
    lkFkRtX64Mat.fn.f170 lkFkRtX64Mat.flat.f170 rfl
    lkFkRtX64_h170 lkFkRtX64_c170 lkFkRtX64_b170 (by t_kernel_rfl)

theorem lkFkRtX64_cm186 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext186 [] 0
      [lkFkRtX64Mat.fn.f186] [lkFkRtX64_h186] =
    .ok (lkFkRtX64_c186, [(lkFkRtX64Mat.fn.f186.name, lkFkRtX64_b186)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext186 [] 0
    lkFkRtX64Mat.fn.f186 lkFkRtX64Mat.flat.f186 rfl
    lkFkRtX64_h186 lkFkRtX64_c186 lkFkRtX64_b186 (by t_kernel_rfl)

theorem lkFkRtX64_cm202 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext202 [] 0
      [lkFkRtX64Mat.fn.f202] [lkFkRtX64_h202] =
    .ok (lkFkRtX64_c202, [(lkFkRtX64Mat.fn.f202.name, lkFkRtX64_b202)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext202 [] 0
    lkFkRtX64Mat.fn.f202 lkFkRtX64Mat.flat.f202 rfl
    lkFkRtX64_h202 lkFkRtX64_c202 lkFkRtX64_b202 (by t_kernel_rfl)

theorem lkFkRtX64_cm218 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext218 [] 0
      [lkFkRtX64Mat.fn.f218] [lkFkRtX64_h218] =
    .ok (lkFkRtX64_c218, [(lkFkRtX64Mat.fn.f218.name, lkFkRtX64_b218)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext218 [] 0
    lkFkRtX64Mat.fn.f218 lkFkRtX64Mat.flat.f218 rfl
    lkFkRtX64_h218 lkFkRtX64_c218 lkFkRtX64_b218 (by t_kernel_rfl)

theorem lkFkRtX64_cm234 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext234 [] 0
      [lkFkRtX64Mat.fn.f234] [lkFkRtX64_h234] =
    .ok (lkFkRtX64_c234, [(lkFkRtX64Mat.fn.f234.name, lkFkRtX64_b234)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext234 [] 0
    lkFkRtX64Mat.fn.f234 lkFkRtX64Mat.flat.f234 rfl
    lkFkRtX64_h234 lkFkRtX64_c234 lkFkRtX64_b234 (by t_kernel_rfl)

theorem lkFkRtX64_cm250 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext250 [] 0
      [lkFkRtX64Mat.fn.f250] [lkFkRtX64_h250] =
    .ok (lkFkRtX64_c250, [(lkFkRtX64Mat.fn.f250.name, lkFkRtX64_b250)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext250 [] 0
    lkFkRtX64Mat.fn.f250 lkFkRtX64Mat.flat.f250 rfl
    lkFkRtX64_h250 lkFkRtX64_c250 lkFkRtX64_b250 (by t_kernel_rfl)

theorem lkFkRtX64_cm266 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext266 [] 0
      [lkFkRtX64Mat.fn.f266] [lkFkRtX64_h266] =
    .ok (lkFkRtX64_c266, [(lkFkRtX64Mat.fn.f266.name, lkFkRtX64_b266)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext266 [] 0
    lkFkRtX64Mat.fn.f266 lkFkRtX64Mat.flat.f266 rfl
    lkFkRtX64_h266 lkFkRtX64_c266 lkFkRtX64_b266 (by t_kernel_rfl)

theorem lkFkRtX64_cm282 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext282 [] 0
      [lkFkRtX64Mat.fn.f282] [lkFkRtX64_h282] =
    .ok (lkFkRtX64_c282, [(lkFkRtX64Mat.fn.f282.name, lkFkRtX64_b282)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext282 [] 0
    lkFkRtX64Mat.fn.f282 lkFkRtX64Mat.flat.f282 rfl
    lkFkRtX64_h282 lkFkRtX64_c282 lkFkRtX64_b282 (by t_kernel_rfl)

theorem lkFkRtX64_cm298 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext298 [] 0
      [lkFkRtX64Mat.fn.f298] [lkFkRtX64_h298] =
    .ok (lkFkRtX64_c298, [(lkFkRtX64Mat.fn.f298.name, lkFkRtX64_b298)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext298 [] 0
    lkFkRtX64Mat.fn.f298 lkFkRtX64Mat.flat.f298 rfl
    lkFkRtX64_h298 lkFkRtX64_c298 lkFkRtX64_b298 (by t_kernel_rfl)

theorem lkFkRtX64_cm314 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext314 [] 0
      [lkFkRtX64Mat.fn.f314] [lkFkRtX64_h314] =
    .ok (lkFkRtX64_c314, [(lkFkRtX64Mat.fn.f314.name, lkFkRtX64_b314)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext314 [] 0
    lkFkRtX64Mat.fn.f314 lkFkRtX64Mat.flat.f314 rfl
    lkFkRtX64_h314 lkFkRtX64_c314 lkFkRtX64_b314 (by t_kernel_rfl)

theorem lkFkRtX64_cm330 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext330 [] 0
      [lkFkRtX64Mat.fn.f330] [lkFkRtX64_h330] =
    .ok (lkFkRtX64_c330, [(lkFkRtX64Mat.fn.f330.name, lkFkRtX64_b330)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext330 [] 0
    lkFkRtX64Mat.fn.f330 lkFkRtX64Mat.flat.f330 rfl
    lkFkRtX64_h330 lkFkRtX64_c330 lkFkRtX64_b330 (by t_kernel_rfl)

theorem lkFkRtX64_cm346 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext346 [] 0
      [lkFkRtX64Mat.fn.f346] [lkFkRtX64_h346] =
    .ok (lkFkRtX64_c346, [(lkFkRtX64Mat.fn.f346.name, lkFkRtX64_b346)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext346 [] 0
    lkFkRtX64Mat.fn.f346 lkFkRtX64Mat.flat.f346 rfl
    lkFkRtX64_h346 lkFkRtX64_c346 lkFkRtX64_b346 (by t_kernel_rfl)

theorem lkFkRtX64_cm362 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext362 [] 0
      [lkFkRtX64Mat.fn.f362] [lkFkRtX64_h362] =
    .ok (lkFkRtX64_c362, [(lkFkRtX64Mat.fn.f362.name, lkFkRtX64_b362)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext362 [] 0
    lkFkRtX64Mat.fn.f362 lkFkRtX64Mat.flat.f362 rfl
    lkFkRtX64_h362 lkFkRtX64_c362 lkFkRtX64_b362 (by t_kernel_rfl)

theorem lkFkRtX64_cm378 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext378 [] 0
      [lkFkRtX64Mat.fn.f378] [lkFkRtX64_h378] =
    .ok (lkFkRtX64_c378, [(lkFkRtX64Mat.fn.f378.name, lkFkRtX64_b378)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext378 [] 0
    lkFkRtX64Mat.fn.f378 lkFkRtX64Mat.flat.f378 rfl
    lkFkRtX64_h378 lkFkRtX64_c378 lkFkRtX64_b378 (by t_kernel_rfl)

theorem lkFkRtX64_cm394 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext394 [] 0
      [lkFkRtX64Mat.fn.f394] [lkFkRtX64_h394] =
    .ok (lkFkRtX64_c394, [(lkFkRtX64Mat.fn.f394.name, lkFkRtX64_b394)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext394 [] 0
    lkFkRtX64Mat.fn.f394 lkFkRtX64Mat.flat.f394 rfl
    lkFkRtX64_h394 lkFkRtX64_c394 lkFkRtX64_b394 (by t_kernel_rfl)

theorem lkFkRtX64_cm410 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext410 [] 0
      [lkFkRtX64Mat.fn.f410] [lkFkRtX64_h410] =
    .ok (lkFkRtX64_c410, [(lkFkRtX64Mat.fn.f410.name, lkFkRtX64_b410)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext410 [] 0
    lkFkRtX64Mat.fn.f410 lkFkRtX64Mat.flat.f410 rfl
    lkFkRtX64_h410 lkFkRtX64_c410 lkFkRtX64_b410 (by t_kernel_rfl)

theorem lkFkRtX64_cm426 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext426 [] 0
      [lkFkRtX64Mat.fn.f426] [lkFkRtX64_h426] =
    .ok (lkFkRtX64_c426, [(lkFkRtX64Mat.fn.f426.name, lkFkRtX64_b426)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext426 [] 0
    lkFkRtX64Mat.fn.f426 lkFkRtX64Mat.flat.f426 rfl
    lkFkRtX64_h426 lkFkRtX64_c426 lkFkRtX64_b426 (by t_kernel_rfl)

end LeanQbeTest.T.Lk3cFullKernelX64RtS10
