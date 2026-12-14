/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbeTest.T.Lk3cFullKernelX64AdPlan
import LeanQbe.T.Examples.LeanKernel.FullKernelElf

/-! X64 `Ad` kernel-check shard `0/10` (`19` fns). -/

set_option autoImplicit false

public section

namespace LeanQbeTest.T.Lk3cFullKernelX64AdS0

open LeanQbe.T LeanQbe.T.Amd64 LeanQbe.T.Examples.LeanKernel.FullKernelElf
open LeanQbeTest.T.Lk3cFullKernelX64AdPlan

theorem lkFkAdX64_cm0 :
    compileModuleGenDirectAux lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext0 [] 0
      [lkFkAdX64Mat.fn.f0] [lkFkAdX64_h0] =
    .ok (lkFkAdX64_c0, [(lkFkAdX64Mat.fn.f0.name, lkFkAdX64_b0)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext0 [] 0
    lkFkAdX64Mat.fn.f0 lkFkAdX64Mat.flat.f0 rfl
    lkFkAdX64_h0 lkFkAdX64_c0 lkFkAdX64_b0 (by t_kernel_rfl)

theorem lkFkAdX64_cm8 :
    compileModuleGenDirectAux lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext8 [] 0
      [lkFkAdX64Mat.fn.f8] [lkFkAdX64_h8] =
    .ok (lkFkAdX64_c8, [(lkFkAdX64Mat.fn.f8.name, lkFkAdX64_b8)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext8 [] 0
    lkFkAdX64Mat.fn.f8 lkFkAdX64Mat.flat.f8 rfl
    lkFkAdX64_h8 lkFkAdX64_c8 lkFkAdX64_b8 (by t_kernel_rfl)

theorem lkFkAdX64_cm16 :
    compileModuleGenDirectAux lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext16 [] 0
      [lkFkAdX64Mat.fn.f16] [lkFkAdX64_h16] =
    .ok (lkFkAdX64_c16, [(lkFkAdX64Mat.fn.f16.name, lkFkAdX64_b16)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext16 [] 0
    lkFkAdX64Mat.fn.f16 lkFkAdX64Mat.flat.f16 rfl
    lkFkAdX64_h16 lkFkAdX64_c16 lkFkAdX64_b16 (by t_kernel_rfl)

theorem lkFkAdX64_cm24 :
    compileModuleGenDirectAux lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext24 [] 0
      [lkFkAdX64Mat.fn.f24] [lkFkAdX64_h24] =
    .ok (lkFkAdX64_c24, [(lkFkAdX64Mat.fn.f24.name, lkFkAdX64_b24)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext24 [] 0
    lkFkAdX64Mat.fn.f24 lkFkAdX64Mat.flat.f24 rfl
    lkFkAdX64_h24 lkFkAdX64_c24 lkFkAdX64_b24 (by t_kernel_rfl)

theorem lkFkAdX64_cm32 :
    compileModuleGenDirectAux lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext32 [] 0
      [lkFkAdX64Mat.fn.f32] [lkFkAdX64_h32] =
    .ok (lkFkAdX64_c32, [(lkFkAdX64Mat.fn.f32.name, lkFkAdX64_b32)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext32 [] 0
    lkFkAdX64Mat.fn.f32 lkFkAdX64Mat.flat.f32 rfl
    lkFkAdX64_h32 lkFkAdX64_c32 lkFkAdX64_b32 (by t_kernel_rfl)

theorem lkFkAdX64_cm40 :
    compileModuleGenDirectAux lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext40 [] 0
      [lkFkAdX64Mat.fn.f40] [lkFkAdX64_h40] =
    .ok (lkFkAdX64_c40, [(lkFkAdX64Mat.fn.f40.name, lkFkAdX64_b40)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext40 [] 0
    lkFkAdX64Mat.fn.f40 lkFkAdX64Mat.flat.f40 rfl
    lkFkAdX64_h40 lkFkAdX64_c40 lkFkAdX64_b40 (by t_kernel_rfl)

theorem lkFkAdX64_cm48 :
    compileModuleGenDirectAux lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext48 [] 0
      [lkFkAdX64Mat.fn.f48] [lkFkAdX64_h48] =
    .ok (lkFkAdX64_c48, [(lkFkAdX64Mat.fn.f48.name, lkFkAdX64_b48)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext48 [] 0
    lkFkAdX64Mat.fn.f48 lkFkAdX64Mat.flat.f48 rfl
    lkFkAdX64_h48 lkFkAdX64_c48 lkFkAdX64_b48 (by t_kernel_rfl)

theorem lkFkAdX64_cm56 :
    compileModuleGenDirectAux lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext56 [] 0
      [lkFkAdX64Mat.fn.f56] [lkFkAdX64_h56] =
    .ok (lkFkAdX64_c56, [(lkFkAdX64Mat.fn.f56.name, lkFkAdX64_b56)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext56 [] 0
    lkFkAdX64Mat.fn.f56 lkFkAdX64Mat.flat.f56 rfl
    lkFkAdX64_h56 lkFkAdX64_c56 lkFkAdX64_b56 (by t_kernel_rfl)

theorem lkFkAdX64_cm64 :
    compileModuleGenDirectAux lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext64 [] 0
      [lkFkAdX64Mat.fn.f64] [lkFkAdX64_h64] =
    .ok (lkFkAdX64_c64, [(lkFkAdX64Mat.fn.f64.name, lkFkAdX64_b64)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext64 [] 0
    lkFkAdX64Mat.fn.f64 lkFkAdX64Mat.flat.f64 rfl
    lkFkAdX64_h64 lkFkAdX64_c64 lkFkAdX64_b64 (by t_kernel_rfl)

theorem lkFkAdX64_cm72 :
    compileModuleGenDirectAux lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext72 [] 0
      [lkFkAdX64Mat.fn.f72] [lkFkAdX64_h72] =
    .ok (lkFkAdX64_c72, [(lkFkAdX64Mat.fn.f72.name, lkFkAdX64_b72)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext72 [] 0
    lkFkAdX64Mat.fn.f72 lkFkAdX64Mat.flat.f72 rfl
    lkFkAdX64_h72 lkFkAdX64_c72 lkFkAdX64_b72 (by t_kernel_rfl)

theorem lkFkAdX64_cm80 :
    compileModuleGenDirectAux lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext80 [] 0
      [lkFkAdX64Mat.fn.f80] [lkFkAdX64_h80] =
    .ok (lkFkAdX64_c80, [(lkFkAdX64Mat.fn.f80.name, lkFkAdX64_b80)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext80 [] 0
    lkFkAdX64Mat.fn.f80 lkFkAdX64Mat.flat.f80 rfl
    lkFkAdX64_h80 lkFkAdX64_c80 lkFkAdX64_b80 (by t_kernel_rfl)

theorem lkFkAdX64_cm88 :
    compileModuleGenDirectAux lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext88 [] 0
      [lkFkAdX64Mat.fn.f88] [lkFkAdX64_h88] =
    .ok (lkFkAdX64_c88, [(lkFkAdX64Mat.fn.f88.name, lkFkAdX64_b88)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext88 [] 0
    lkFkAdX64Mat.fn.f88 lkFkAdX64Mat.flat.f88 rfl
    lkFkAdX64_h88 lkFkAdX64_c88 lkFkAdX64_b88 (by t_kernel_rfl)

theorem lkFkAdX64_cm96 :
    compileModuleGenDirectAux lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext96 [] 0
      [lkFkAdX64Mat.fn.f96] [lkFkAdX64_h96] =
    .ok (lkFkAdX64_c96, [(lkFkAdX64Mat.fn.f96.name, lkFkAdX64_b96)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext96 [] 0
    lkFkAdX64Mat.fn.f96 lkFkAdX64Mat.flat.f96 rfl
    lkFkAdX64_h96 lkFkAdX64_c96 lkFkAdX64_b96 (by t_kernel_rfl)

theorem lkFkAdX64_cm104 :
    compileModuleGenDirectAux lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext104 [] 0
      [lkFkAdX64Mat.fn.f104] [lkFkAdX64_h104] =
    .ok (lkFkAdX64_c104, [(lkFkAdX64Mat.fn.f104.name, lkFkAdX64_b104)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext104 [] 0
    lkFkAdX64Mat.fn.f104 lkFkAdX64Mat.flat.f104 rfl
    lkFkAdX64_h104 lkFkAdX64_c104 lkFkAdX64_b104 (by t_kernel_rfl)

theorem lkFkAdX64_cm112 :
    compileModuleGenDirectAux lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext112 [] 0
      [lkFkAdX64Mat.fn.f112] [lkFkAdX64_h112] =
    .ok (lkFkAdX64_c112, [(lkFkAdX64Mat.fn.f112.name, lkFkAdX64_b112)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext112 [] 0
    lkFkAdX64Mat.fn.f112 lkFkAdX64Mat.flat.f112 rfl
    lkFkAdX64_h112 lkFkAdX64_c112 lkFkAdX64_b112 (by t_kernel_rfl)

theorem lkFkAdX64_cm120 :
    compileModuleGenDirectAux lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext120 [] 0
      [lkFkAdX64Mat.fn.f120] [lkFkAdX64_h120] =
    .ok (lkFkAdX64_c120, [(lkFkAdX64Mat.fn.f120.name, lkFkAdX64_b120)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext120 [] 0
    lkFkAdX64Mat.fn.f120 lkFkAdX64Mat.flat.f120 rfl
    lkFkAdX64_h120 lkFkAdX64_c120 lkFkAdX64_b120 (by t_kernel_rfl)

theorem lkFkAdX64_cm128 :
    compileModuleGenDirectAux lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext128 [] 0
      [lkFkAdX64Mat.fn.f128] [lkFkAdX64_h128] =
    .ok (lkFkAdX64_c128, [(lkFkAdX64Mat.fn.f128.name, lkFkAdX64_b128)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext128 [] 0
    lkFkAdX64Mat.fn.f128 lkFkAdX64Mat.flat.f128 rfl
    lkFkAdX64_h128 lkFkAdX64_c128 lkFkAdX64_b128 (by t_kernel_rfl)

theorem lkFkAdX64_cm136 :
    compileModuleGenDirectAux lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext136 [] 0
      [lkFkAdX64Mat.fn.f136] [lkFkAdX64_h136] =
    .ok (lkFkAdX64_c136, [(lkFkAdX64Mat.fn.f136.name, lkFkAdX64_b136)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext136 [] 0
    lkFkAdX64Mat.fn.f136 lkFkAdX64Mat.flat.f136 rfl
    lkFkAdX64_h136 lkFkAdX64_c136 lkFkAdX64_b136 (by t_kernel_rfl)

theorem lkFkAdX64_cm144 :
    compileModuleGenDirectAux lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext144 [] 0
      [lkFkAdX64Mat.fn.f144] [lkFkAdX64_h144] =
    .ok (lkFkAdX64_c144, [(lkFkAdX64Mat.fn.f144.name, lkFkAdX64_b144)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext144 [] 0
    lkFkAdX64Mat.fn.f144 lkFkAdX64Mat.flat.f144 rfl
    lkFkAdX64_h144 lkFkAdX64_c144 lkFkAdX64_b144 (by t_kernel_rfl)

end LeanQbeTest.T.Lk3cFullKernelX64AdS0
