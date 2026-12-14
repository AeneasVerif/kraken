/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbeTest.T.Lk3cFullKernelArm64RtPlan
import LeanQbe.T.Examples.LeanKernel.FullKernelElf

/-! Arm64 `Rt` kernel-check shard `0/16` (`28` fns). -/

set_option autoImplicit false

public section

namespace LeanQbeTest.T.Lk3cFullKernelArm64RtS0

open LeanQbe.T LeanQbe.T.Arm64 LeanQbe.T.Examples.LeanKernel.FullKernelElf
open LeanQbeTest.T.Lk3cFullKernelArm64RtPlan

theorem lkFkRtArm64_cm0 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext0 [] 0
      [lkFkRtArm64Mat.fn.f0] [lkFkRtArm64_h0] =
    .ok (lkFkRtArm64_c0, [(lkFkRtArm64Mat.fn.f0.name, lkFkRtArm64_b0)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext0 [] 0
    lkFkRtArm64Mat.fn.f0 lkFkRtArm64Mat.flat.f0 rfl
    lkFkRtArm64_h0 lkFkRtArm64_c0 lkFkRtArm64_b0 (by t_kernel_rfl)

theorem lkFkRtArm64_cm16 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext16 [] 0
      [lkFkRtArm64Mat.fn.f16] [lkFkRtArm64_h16] =
    .ok (lkFkRtArm64_c16, [(lkFkRtArm64Mat.fn.f16.name, lkFkRtArm64_b16)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext16 [] 0
    lkFkRtArm64Mat.fn.f16 lkFkRtArm64Mat.flat.f16 rfl
    lkFkRtArm64_h16 lkFkRtArm64_c16 lkFkRtArm64_b16 (by t_kernel_rfl)

theorem lkFkRtArm64_cm32 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext32 [] 0
      [lkFkRtArm64Mat.fn.f32] [lkFkRtArm64_h32] =
    .ok (lkFkRtArm64_c32, [(lkFkRtArm64Mat.fn.f32.name, lkFkRtArm64_b32)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext32 [] 0
    lkFkRtArm64Mat.fn.f32 lkFkRtArm64Mat.flat.f32 rfl
    lkFkRtArm64_h32 lkFkRtArm64_c32 lkFkRtArm64_b32 (by t_kernel_rfl)

theorem lkFkRtArm64_cm48 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext48 [] 0
      [lkFkRtArm64Mat.fn.f48] [lkFkRtArm64_h48] =
    .ok (lkFkRtArm64_c48, [(lkFkRtArm64Mat.fn.f48.name, lkFkRtArm64_b48)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext48 [] 0
    lkFkRtArm64Mat.fn.f48 lkFkRtArm64Mat.flat.f48 rfl
    lkFkRtArm64_h48 lkFkRtArm64_c48 lkFkRtArm64_b48 (by t_kernel_rfl)

theorem lkFkRtArm64_cm64 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext64 [] 0
      [lkFkRtArm64Mat.fn.f64] [lkFkRtArm64_h64] =
    .ok (lkFkRtArm64_c64, [(lkFkRtArm64Mat.fn.f64.name, lkFkRtArm64_b64)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext64 [] 0
    lkFkRtArm64Mat.fn.f64 lkFkRtArm64Mat.flat.f64 rfl
    lkFkRtArm64_h64 lkFkRtArm64_c64 lkFkRtArm64_b64 (by t_kernel_rfl)

theorem lkFkRtArm64_cm80 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext80 [] 0
      [lkFkRtArm64Mat.fn.f80] [lkFkRtArm64_h80] =
    .ok (lkFkRtArm64_c80, [(lkFkRtArm64Mat.fn.f80.name, lkFkRtArm64_b80)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext80 [] 0
    lkFkRtArm64Mat.fn.f80 lkFkRtArm64Mat.flat.f80 rfl
    lkFkRtArm64_h80 lkFkRtArm64_c80 lkFkRtArm64_b80 (by t_kernel_rfl)

theorem lkFkRtArm64_cm96 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext96 [] 0
      [lkFkRtArm64Mat.fn.f96] [lkFkRtArm64_h96] =
    .ok (lkFkRtArm64_c96, [(lkFkRtArm64Mat.fn.f96.name, lkFkRtArm64_b96)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext96 [] 0
    lkFkRtArm64Mat.fn.f96 lkFkRtArm64Mat.flat.f96 rfl
    lkFkRtArm64_h96 lkFkRtArm64_c96 lkFkRtArm64_b96 (by t_kernel_rfl)

theorem lkFkRtArm64_cm112 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext112 [] 0
      [lkFkRtArm64Mat.fn.f112] [lkFkRtArm64_h112] =
    .ok (lkFkRtArm64_c112, [(lkFkRtArm64Mat.fn.f112.name, lkFkRtArm64_b112)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext112 [] 0
    lkFkRtArm64Mat.fn.f112 lkFkRtArm64Mat.flat.f112 rfl
    lkFkRtArm64_h112 lkFkRtArm64_c112 lkFkRtArm64_b112 (by t_kernel_rfl)

theorem lkFkRtArm64_cm128 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext128 [] 0
      [lkFkRtArm64Mat.fn.f128] [lkFkRtArm64_h128] =
    .ok (lkFkRtArm64_c128, [(lkFkRtArm64Mat.fn.f128.name, lkFkRtArm64_b128)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext128 [] 0
    lkFkRtArm64Mat.fn.f128 lkFkRtArm64Mat.flat.f128 rfl
    lkFkRtArm64_h128 lkFkRtArm64_c128 lkFkRtArm64_b128 (by t_kernel_rfl)

theorem lkFkRtArm64_cm144 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext144 [] 0
      [lkFkRtArm64Mat.fn.f144] [lkFkRtArm64_h144] =
    .ok (lkFkRtArm64_c144, [(lkFkRtArm64Mat.fn.f144.name, lkFkRtArm64_b144)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext144 [] 0
    lkFkRtArm64Mat.fn.f144 lkFkRtArm64Mat.flat.f144 rfl
    lkFkRtArm64_h144 lkFkRtArm64_c144 lkFkRtArm64_b144 (by t_kernel_rfl)

theorem lkFkRtArm64_cm160 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext160 [] 0
      [lkFkRtArm64Mat.fn.f160] [lkFkRtArm64_h160] =
    .ok (lkFkRtArm64_c160, [(lkFkRtArm64Mat.fn.f160.name, lkFkRtArm64_b160)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext160 [] 0
    lkFkRtArm64Mat.fn.f160 lkFkRtArm64Mat.flat.f160 rfl
    lkFkRtArm64_h160 lkFkRtArm64_c160 lkFkRtArm64_b160 (by t_kernel_rfl)

theorem lkFkRtArm64_cm176 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext176 [] 0
      [lkFkRtArm64Mat.fn.f176] [lkFkRtArm64_h176] =
    .ok (lkFkRtArm64_c176, [(lkFkRtArm64Mat.fn.f176.name, lkFkRtArm64_b176)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext176 [] 0
    lkFkRtArm64Mat.fn.f176 lkFkRtArm64Mat.flat.f176 rfl
    lkFkRtArm64_h176 lkFkRtArm64_c176 lkFkRtArm64_b176 (by t_kernel_rfl)

theorem lkFkRtArm64_cm192 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext192 [] 0
      [lkFkRtArm64Mat.fn.f192] [lkFkRtArm64_h192] =
    .ok (lkFkRtArm64_c192, [(lkFkRtArm64Mat.fn.f192.name, lkFkRtArm64_b192)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext192 [] 0
    lkFkRtArm64Mat.fn.f192 lkFkRtArm64Mat.flat.f192 rfl
    lkFkRtArm64_h192 lkFkRtArm64_c192 lkFkRtArm64_b192 (by t_kernel_rfl)

theorem lkFkRtArm64_cm208 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext208 [] 0
      [lkFkRtArm64Mat.fn.f208] [lkFkRtArm64_h208] =
    .ok (lkFkRtArm64_c208, [(lkFkRtArm64Mat.fn.f208.name, lkFkRtArm64_b208)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext208 [] 0
    lkFkRtArm64Mat.fn.f208 lkFkRtArm64Mat.flat.f208 rfl
    lkFkRtArm64_h208 lkFkRtArm64_c208 lkFkRtArm64_b208 (by t_kernel_rfl)

theorem lkFkRtArm64_cm224 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext224 [] 0
      [lkFkRtArm64Mat.fn.f224] [lkFkRtArm64_h224] =
    .ok (lkFkRtArm64_c224, [(lkFkRtArm64Mat.fn.f224.name, lkFkRtArm64_b224)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext224 [] 0
    lkFkRtArm64Mat.fn.f224 lkFkRtArm64Mat.flat.f224 rfl
    lkFkRtArm64_h224 lkFkRtArm64_c224 lkFkRtArm64_b224 (by t_kernel_rfl)

theorem lkFkRtArm64_cm240 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext240 [] 0
      [lkFkRtArm64Mat.fn.f240] [lkFkRtArm64_h240] =
    .ok (lkFkRtArm64_c240, [(lkFkRtArm64Mat.fn.f240.name, lkFkRtArm64_b240)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext240 [] 0
    lkFkRtArm64Mat.fn.f240 lkFkRtArm64Mat.flat.f240 rfl
    lkFkRtArm64_h240 lkFkRtArm64_c240 lkFkRtArm64_b240 (by t_kernel_rfl)

theorem lkFkRtArm64_cm256 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext256 [] 0
      [lkFkRtArm64Mat.fn.f256] [lkFkRtArm64_h256] =
    .ok (lkFkRtArm64_c256, [(lkFkRtArm64Mat.fn.f256.name, lkFkRtArm64_b256)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext256 [] 0
    lkFkRtArm64Mat.fn.f256 lkFkRtArm64Mat.flat.f256 rfl
    lkFkRtArm64_h256 lkFkRtArm64_c256 lkFkRtArm64_b256 (by t_kernel_rfl)

theorem lkFkRtArm64_cm272 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext272 [] 0
      [lkFkRtArm64Mat.fn.f272] [lkFkRtArm64_h272] =
    .ok (lkFkRtArm64_c272, [(lkFkRtArm64Mat.fn.f272.name, lkFkRtArm64_b272)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext272 [] 0
    lkFkRtArm64Mat.fn.f272 lkFkRtArm64Mat.flat.f272 rfl
    lkFkRtArm64_h272 lkFkRtArm64_c272 lkFkRtArm64_b272 (by t_kernel_rfl)

theorem lkFkRtArm64_cm288 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext288 [] 0
      [lkFkRtArm64Mat.fn.f288] [lkFkRtArm64_h288] =
    .ok (lkFkRtArm64_c288, [(lkFkRtArm64Mat.fn.f288.name, lkFkRtArm64_b288)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext288 [] 0
    lkFkRtArm64Mat.fn.f288 lkFkRtArm64Mat.flat.f288 rfl
    lkFkRtArm64_h288 lkFkRtArm64_c288 lkFkRtArm64_b288 (by t_kernel_rfl)

theorem lkFkRtArm64_cm304 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext304 [] 0
      [lkFkRtArm64Mat.fn.f304] [lkFkRtArm64_h304] =
    .ok (lkFkRtArm64_c304, [(lkFkRtArm64Mat.fn.f304.name, lkFkRtArm64_b304)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext304 [] 0
    lkFkRtArm64Mat.fn.f304 lkFkRtArm64Mat.flat.f304 rfl
    lkFkRtArm64_h304 lkFkRtArm64_c304 lkFkRtArm64_b304 (by t_kernel_rfl)

theorem lkFkRtArm64_cm320 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext320 [] 0
      [lkFkRtArm64Mat.fn.f320] [lkFkRtArm64_h320] =
    .ok (lkFkRtArm64_c320, [(lkFkRtArm64Mat.fn.f320.name, lkFkRtArm64_b320)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext320 [] 0
    lkFkRtArm64Mat.fn.f320 lkFkRtArm64Mat.flat.f320 rfl
    lkFkRtArm64_h320 lkFkRtArm64_c320 lkFkRtArm64_b320 (by t_kernel_rfl)

theorem lkFkRtArm64_cm336 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext336 [] 0
      [lkFkRtArm64Mat.fn.f336] [lkFkRtArm64_h336] =
    .ok (lkFkRtArm64_c336, [(lkFkRtArm64Mat.fn.f336.name, lkFkRtArm64_b336)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext336 [] 0
    lkFkRtArm64Mat.fn.f336 lkFkRtArm64Mat.flat.f336 rfl
    lkFkRtArm64_h336 lkFkRtArm64_c336 lkFkRtArm64_b336 (by t_kernel_rfl)

theorem lkFkRtArm64_cm352 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext352 [] 0
      [lkFkRtArm64Mat.fn.f352] [lkFkRtArm64_h352] =
    .ok (lkFkRtArm64_c352, [(lkFkRtArm64Mat.fn.f352.name, lkFkRtArm64_b352)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext352 [] 0
    lkFkRtArm64Mat.fn.f352 lkFkRtArm64Mat.flat.f352 rfl
    lkFkRtArm64_h352 lkFkRtArm64_c352 lkFkRtArm64_b352 (by t_kernel_rfl)

theorem lkFkRtArm64_cm368 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext368 [] 0
      [lkFkRtArm64Mat.fn.f368] [lkFkRtArm64_h368] =
    .ok (lkFkRtArm64_c368, [(lkFkRtArm64Mat.fn.f368.name, lkFkRtArm64_b368)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext368 [] 0
    lkFkRtArm64Mat.fn.f368 lkFkRtArm64Mat.flat.f368 rfl
    lkFkRtArm64_h368 lkFkRtArm64_c368 lkFkRtArm64_b368 (by t_kernel_rfl)

theorem lkFkRtArm64_cm384 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext384 [] 0
      [lkFkRtArm64Mat.fn.f384] [lkFkRtArm64_h384] =
    .ok (lkFkRtArm64_c384, [(lkFkRtArm64Mat.fn.f384.name, lkFkRtArm64_b384)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext384 [] 0
    lkFkRtArm64Mat.fn.f384 lkFkRtArm64Mat.flat.f384 rfl
    lkFkRtArm64_h384 lkFkRtArm64_c384 lkFkRtArm64_b384 (by t_kernel_rfl)

theorem lkFkRtArm64_cm400 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext400 [] 0
      [lkFkRtArm64Mat.fn.f400] [lkFkRtArm64_h400] =
    .ok (lkFkRtArm64_c400, [(lkFkRtArm64Mat.fn.f400.name, lkFkRtArm64_b400)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext400 [] 0
    lkFkRtArm64Mat.fn.f400 lkFkRtArm64Mat.flat.f400 rfl
    lkFkRtArm64_h400 lkFkRtArm64_c400 lkFkRtArm64_b400 (by t_kernel_rfl)

theorem lkFkRtArm64_cm416 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext416 [] 0
      [lkFkRtArm64Mat.fn.f416] [lkFkRtArm64_h416] =
    .ok (lkFkRtArm64_c416, [(lkFkRtArm64Mat.fn.f416.name, lkFkRtArm64_b416)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext416 [] 0
    lkFkRtArm64Mat.fn.f416 lkFkRtArm64Mat.flat.f416 rfl
    lkFkRtArm64_h416 lkFkRtArm64_c416 lkFkRtArm64_b416 (by t_kernel_rfl)

theorem lkFkRtArm64_cm432 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext432 [] 0
      [lkFkRtArm64Mat.fn.f432] [lkFkRtArm64_h432] =
    .ok (lkFkRtArm64_c432, [(lkFkRtArm64Mat.fn.f432.name, lkFkRtArm64_b432)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext432 [] 0
    lkFkRtArm64Mat.fn.f432 lkFkRtArm64Mat.flat.f432 rfl
    lkFkRtArm64_h432 lkFkRtArm64_c432 lkFkRtArm64_b432 (by t_kernel_rfl)

end LeanQbeTest.T.Lk3cFullKernelArm64RtS0
