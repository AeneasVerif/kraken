/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbeTest.T.Lk3cFullKernelArm64AdPlan
import LeanQbe.T.Examples.LeanKernel.FullKernelElf

/-! Arm64 `Ad` kernel-check shard `0/10` (`19` fns). -/

set_option autoImplicit false

public section

namespace LeanQbeTest.T.Lk3cFullKernelArm64AdS0

open LeanQbe.T LeanQbe.T.Arm64 LeanQbe.T.Examples.LeanKernel.FullKernelElf
open LeanQbeTest.T.Lk3cFullKernelArm64AdPlan

theorem lkFkAdArm64_cm0 :
    compileModuleGenDirectAux lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext0 [] 0
      [lkFkAdArm64Mat.fn.f0] [lkFkAdArm64_h0] =
    .ok (lkFkAdArm64_c0, [(lkFkAdArm64Mat.fn.f0.name, lkFkAdArm64_b0)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext0 [] 0
    lkFkAdArm64Mat.fn.f0 lkFkAdArm64Mat.flat.f0 rfl
    lkFkAdArm64_h0 lkFkAdArm64_c0 lkFkAdArm64_b0 (by t_kernel_rfl)

theorem lkFkAdArm64_cm8 :
    compileModuleGenDirectAux lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext8 [] 0
      [lkFkAdArm64Mat.fn.f8] [lkFkAdArm64_h8] =
    .ok (lkFkAdArm64_c8, [(lkFkAdArm64Mat.fn.f8.name, lkFkAdArm64_b8)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext8 [] 0
    lkFkAdArm64Mat.fn.f8 lkFkAdArm64Mat.flat.f8 rfl
    lkFkAdArm64_h8 lkFkAdArm64_c8 lkFkAdArm64_b8 (by t_kernel_rfl)

theorem lkFkAdArm64_cm16 :
    compileModuleGenDirectAux lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext16 [] 0
      [lkFkAdArm64Mat.fn.f16] [lkFkAdArm64_h16] =
    .ok (lkFkAdArm64_c16, [(lkFkAdArm64Mat.fn.f16.name, lkFkAdArm64_b16)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext16 [] 0
    lkFkAdArm64Mat.fn.f16 lkFkAdArm64Mat.flat.f16 rfl
    lkFkAdArm64_h16 lkFkAdArm64_c16 lkFkAdArm64_b16 (by t_kernel_rfl)

theorem lkFkAdArm64_cm24 :
    compileModuleGenDirectAux lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext24 [] 0
      [lkFkAdArm64Mat.fn.f24] [lkFkAdArm64_h24] =
    .ok (lkFkAdArm64_c24, [(lkFkAdArm64Mat.fn.f24.name, lkFkAdArm64_b24)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext24 [] 0
    lkFkAdArm64Mat.fn.f24 lkFkAdArm64Mat.flat.f24 rfl
    lkFkAdArm64_h24 lkFkAdArm64_c24 lkFkAdArm64_b24 (by t_kernel_rfl)

theorem lkFkAdArm64_cm32 :
    compileModuleGenDirectAux lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext32 [] 0
      [lkFkAdArm64Mat.fn.f32] [lkFkAdArm64_h32] =
    .ok (lkFkAdArm64_c32, [(lkFkAdArm64Mat.fn.f32.name, lkFkAdArm64_b32)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext32 [] 0
    lkFkAdArm64Mat.fn.f32 lkFkAdArm64Mat.flat.f32 rfl
    lkFkAdArm64_h32 lkFkAdArm64_c32 lkFkAdArm64_b32 (by t_kernel_rfl)

theorem lkFkAdArm64_cm40 :
    compileModuleGenDirectAux lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext40 [] 0
      [lkFkAdArm64Mat.fn.f40] [lkFkAdArm64_h40] =
    .ok (lkFkAdArm64_c40, [(lkFkAdArm64Mat.fn.f40.name, lkFkAdArm64_b40)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext40 [] 0
    lkFkAdArm64Mat.fn.f40 lkFkAdArm64Mat.flat.f40 rfl
    lkFkAdArm64_h40 lkFkAdArm64_c40 lkFkAdArm64_b40 (by t_kernel_rfl)

theorem lkFkAdArm64_cm48 :
    compileModuleGenDirectAux lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext48 [] 0
      [lkFkAdArm64Mat.fn.f48] [lkFkAdArm64_h48] =
    .ok (lkFkAdArm64_c48, [(lkFkAdArm64Mat.fn.f48.name, lkFkAdArm64_b48)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext48 [] 0
    lkFkAdArm64Mat.fn.f48 lkFkAdArm64Mat.flat.f48 rfl
    lkFkAdArm64_h48 lkFkAdArm64_c48 lkFkAdArm64_b48 (by t_kernel_rfl)

theorem lkFkAdArm64_cm56 :
    compileModuleGenDirectAux lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext56 [] 0
      [lkFkAdArm64Mat.fn.f56] [lkFkAdArm64_h56] =
    .ok (lkFkAdArm64_c56, [(lkFkAdArm64Mat.fn.f56.name, lkFkAdArm64_b56)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext56 [] 0
    lkFkAdArm64Mat.fn.f56 lkFkAdArm64Mat.flat.f56 rfl
    lkFkAdArm64_h56 lkFkAdArm64_c56 lkFkAdArm64_b56 (by t_kernel_rfl)

theorem lkFkAdArm64_cm64 :
    compileModuleGenDirectAux lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext64 [] 0
      [lkFkAdArm64Mat.fn.f64] [lkFkAdArm64_h64] =
    .ok (lkFkAdArm64_c64, [(lkFkAdArm64Mat.fn.f64.name, lkFkAdArm64_b64)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext64 [] 0
    lkFkAdArm64Mat.fn.f64 lkFkAdArm64Mat.flat.f64 rfl
    lkFkAdArm64_h64 lkFkAdArm64_c64 lkFkAdArm64_b64 (by t_kernel_rfl)

theorem lkFkAdArm64_cm72 :
    compileModuleGenDirectAux lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext72 [] 0
      [lkFkAdArm64Mat.fn.f72] [lkFkAdArm64_h72] =
    .ok (lkFkAdArm64_c72, [(lkFkAdArm64Mat.fn.f72.name, lkFkAdArm64_b72)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext72 [] 0
    lkFkAdArm64Mat.fn.f72 lkFkAdArm64Mat.flat.f72 rfl
    lkFkAdArm64_h72 lkFkAdArm64_c72 lkFkAdArm64_b72 (by t_kernel_rfl)

theorem lkFkAdArm64_cm80 :
    compileModuleGenDirectAux lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext80 [] 0
      [lkFkAdArm64Mat.fn.f80] [lkFkAdArm64_h80] =
    .ok (lkFkAdArm64_c80, [(lkFkAdArm64Mat.fn.f80.name, lkFkAdArm64_b80)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext80 [] 0
    lkFkAdArm64Mat.fn.f80 lkFkAdArm64Mat.flat.f80 rfl
    lkFkAdArm64_h80 lkFkAdArm64_c80 lkFkAdArm64_b80 (by t_kernel_rfl)

theorem lkFkAdArm64_cm88 :
    compileModuleGenDirectAux lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext88 [] 0
      [lkFkAdArm64Mat.fn.f88] [lkFkAdArm64_h88] =
    .ok (lkFkAdArm64_c88, [(lkFkAdArm64Mat.fn.f88.name, lkFkAdArm64_b88)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext88 [] 0
    lkFkAdArm64Mat.fn.f88 lkFkAdArm64Mat.flat.f88 rfl
    lkFkAdArm64_h88 lkFkAdArm64_c88 lkFkAdArm64_b88 (by t_kernel_rfl)

theorem lkFkAdArm64_cm96 :
    compileModuleGenDirectAux lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext96 [] 0
      [lkFkAdArm64Mat.fn.f96] [lkFkAdArm64_h96] =
    .ok (lkFkAdArm64_c96, [(lkFkAdArm64Mat.fn.f96.name, lkFkAdArm64_b96)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext96 [] 0
    lkFkAdArm64Mat.fn.f96 lkFkAdArm64Mat.flat.f96 rfl
    lkFkAdArm64_h96 lkFkAdArm64_c96 lkFkAdArm64_b96 (by t_kernel_rfl)

theorem lkFkAdArm64_cm104 :
    compileModuleGenDirectAux lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext104 [] 0
      [lkFkAdArm64Mat.fn.f104] [lkFkAdArm64_h104] =
    .ok (lkFkAdArm64_c104, [(lkFkAdArm64Mat.fn.f104.name, lkFkAdArm64_b104)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext104 [] 0
    lkFkAdArm64Mat.fn.f104 lkFkAdArm64Mat.flat.f104 rfl
    lkFkAdArm64_h104 lkFkAdArm64_c104 lkFkAdArm64_b104 (by t_kernel_rfl)

theorem lkFkAdArm64_cm112 :
    compileModuleGenDirectAux lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext112 [] 0
      [lkFkAdArm64Mat.fn.f112] [lkFkAdArm64_h112] =
    .ok (lkFkAdArm64_c112, [(lkFkAdArm64Mat.fn.f112.name, lkFkAdArm64_b112)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext112 [] 0
    lkFkAdArm64Mat.fn.f112 lkFkAdArm64Mat.flat.f112 rfl
    lkFkAdArm64_h112 lkFkAdArm64_c112 lkFkAdArm64_b112 (by t_kernel_rfl)

theorem lkFkAdArm64_cm120 :
    compileModuleGenDirectAux lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext120 [] 0
      [lkFkAdArm64Mat.fn.f120] [lkFkAdArm64_h120] =
    .ok (lkFkAdArm64_c120, [(lkFkAdArm64Mat.fn.f120.name, lkFkAdArm64_b120)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext120 [] 0
    lkFkAdArm64Mat.fn.f120 lkFkAdArm64Mat.flat.f120 rfl
    lkFkAdArm64_h120 lkFkAdArm64_c120 lkFkAdArm64_b120 (by t_kernel_rfl)

theorem lkFkAdArm64_cm128 :
    compileModuleGenDirectAux lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext128 [] 0
      [lkFkAdArm64Mat.fn.f128] [lkFkAdArm64_h128] =
    .ok (lkFkAdArm64_c128, [(lkFkAdArm64Mat.fn.f128.name, lkFkAdArm64_b128)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext128 [] 0
    lkFkAdArm64Mat.fn.f128 lkFkAdArm64Mat.flat.f128 rfl
    lkFkAdArm64_h128 lkFkAdArm64_c128 lkFkAdArm64_b128 (by t_kernel_rfl)

theorem lkFkAdArm64_cm136 :
    compileModuleGenDirectAux lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext136 [] 0
      [lkFkAdArm64Mat.fn.f136] [lkFkAdArm64_h136] =
    .ok (lkFkAdArm64_c136, [(lkFkAdArm64Mat.fn.f136.name, lkFkAdArm64_b136)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext136 [] 0
    lkFkAdArm64Mat.fn.f136 lkFkAdArm64Mat.flat.f136 rfl
    lkFkAdArm64_h136 lkFkAdArm64_c136 lkFkAdArm64_b136 (by t_kernel_rfl)

theorem lkFkAdArm64_cm144 :
    compileModuleGenDirectAux lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext144 [] 0
      [lkFkAdArm64Mat.fn.f144] [lkFkAdArm64_h144] =
    .ok (lkFkAdArm64_c144, [(lkFkAdArm64Mat.fn.f144.name, lkFkAdArm64_b144)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext144 [] 0
    lkFkAdArm64Mat.fn.f144 lkFkAdArm64Mat.flat.f144 rfl
    lkFkAdArm64_h144 lkFkAdArm64_c144 lkFkAdArm64_b144 (by t_kernel_rfl)

end LeanQbeTest.T.Lk3cFullKernelArm64AdS0
