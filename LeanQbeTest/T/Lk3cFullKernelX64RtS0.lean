/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbeTest.T.Lk3cFullKernelX64RtPlan
import LeanQbe.T.Examples.LeanKernel.FullKernelElf

/-! X64 `Rt` kernel-check shard `0/16` (`28` fns). -/

set_option autoImplicit false

public section

namespace LeanQbeTest.T.Lk3cFullKernelX64RtS0

open LeanQbe.T LeanQbe.T.Amd64 LeanQbe.T.Examples.LeanKernel.FullKernelElf
open LeanQbeTest.T.Lk3cFullKernelX64RtPlan

theorem lkFkRtX64_cm0 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext0 [] 0
      [lkFkRtX64Mat.fn.f0] [lkFkRtX64_h0] =
    .ok (lkFkRtX64_c0, [(lkFkRtX64Mat.fn.f0.name, lkFkRtX64_b0)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext0 [] 0
    lkFkRtX64Mat.fn.f0 lkFkRtX64Mat.flat.f0 rfl
    lkFkRtX64_h0 lkFkRtX64_c0 lkFkRtX64_b0 (by t_kernel_rfl)

theorem lkFkRtX64_cm16 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext16 [] 0
      [lkFkRtX64Mat.fn.f16] [lkFkRtX64_h16] =
    .ok (lkFkRtX64_c16, [(lkFkRtX64Mat.fn.f16.name, lkFkRtX64_b16)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext16 [] 0
    lkFkRtX64Mat.fn.f16 lkFkRtX64Mat.flat.f16 rfl
    lkFkRtX64_h16 lkFkRtX64_c16 lkFkRtX64_b16 (by t_kernel_rfl)

theorem lkFkRtX64_cm32 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext32 [] 0
      [lkFkRtX64Mat.fn.f32] [lkFkRtX64_h32] =
    .ok (lkFkRtX64_c32, [(lkFkRtX64Mat.fn.f32.name, lkFkRtX64_b32)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext32 [] 0
    lkFkRtX64Mat.fn.f32 lkFkRtX64Mat.flat.f32 rfl
    lkFkRtX64_h32 lkFkRtX64_c32 lkFkRtX64_b32 (by t_kernel_rfl)

theorem lkFkRtX64_cm48 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext48 [] 0
      [lkFkRtX64Mat.fn.f48] [lkFkRtX64_h48] =
    .ok (lkFkRtX64_c48, [(lkFkRtX64Mat.fn.f48.name, lkFkRtX64_b48)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext48 [] 0
    lkFkRtX64Mat.fn.f48 lkFkRtX64Mat.flat.f48 rfl
    lkFkRtX64_h48 lkFkRtX64_c48 lkFkRtX64_b48 (by t_kernel_rfl)

theorem lkFkRtX64_cm64 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext64 [] 0
      [lkFkRtX64Mat.fn.f64] [lkFkRtX64_h64] =
    .ok (lkFkRtX64_c64, [(lkFkRtX64Mat.fn.f64.name, lkFkRtX64_b64)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext64 [] 0
    lkFkRtX64Mat.fn.f64 lkFkRtX64Mat.flat.f64 rfl
    lkFkRtX64_h64 lkFkRtX64_c64 lkFkRtX64_b64 (by t_kernel_rfl)

theorem lkFkRtX64_cm80 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext80 [] 0
      [lkFkRtX64Mat.fn.f80] [lkFkRtX64_h80] =
    .ok (lkFkRtX64_c80, [(lkFkRtX64Mat.fn.f80.name, lkFkRtX64_b80)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext80 [] 0
    lkFkRtX64Mat.fn.f80 lkFkRtX64Mat.flat.f80 rfl
    lkFkRtX64_h80 lkFkRtX64_c80 lkFkRtX64_b80 (by t_kernel_rfl)

theorem lkFkRtX64_cm96 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext96 [] 0
      [lkFkRtX64Mat.fn.f96] [lkFkRtX64_h96] =
    .ok (lkFkRtX64_c96, [(lkFkRtX64Mat.fn.f96.name, lkFkRtX64_b96)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext96 [] 0
    lkFkRtX64Mat.fn.f96 lkFkRtX64Mat.flat.f96 rfl
    lkFkRtX64_h96 lkFkRtX64_c96 lkFkRtX64_b96 (by t_kernel_rfl)

theorem lkFkRtX64_cm112 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext112 [] 0
      [lkFkRtX64Mat.fn.f112] [lkFkRtX64_h112] =
    .ok (lkFkRtX64_c112, [(lkFkRtX64Mat.fn.f112.name, lkFkRtX64_b112)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext112 [] 0
    lkFkRtX64Mat.fn.f112 lkFkRtX64Mat.flat.f112 rfl
    lkFkRtX64_h112 lkFkRtX64_c112 lkFkRtX64_b112 (by t_kernel_rfl)

theorem lkFkRtX64_cm128 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext128 [] 0
      [lkFkRtX64Mat.fn.f128] [lkFkRtX64_h128] =
    .ok (lkFkRtX64_c128, [(lkFkRtX64Mat.fn.f128.name, lkFkRtX64_b128)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext128 [] 0
    lkFkRtX64Mat.fn.f128 lkFkRtX64Mat.flat.f128 rfl
    lkFkRtX64_h128 lkFkRtX64_c128 lkFkRtX64_b128 (by t_kernel_rfl)

theorem lkFkRtX64_cm144 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext144 [] 0
      [lkFkRtX64Mat.fn.f144] [lkFkRtX64_h144] =
    .ok (lkFkRtX64_c144, [(lkFkRtX64Mat.fn.f144.name, lkFkRtX64_b144)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext144 [] 0
    lkFkRtX64Mat.fn.f144 lkFkRtX64Mat.flat.f144 rfl
    lkFkRtX64_h144 lkFkRtX64_c144 lkFkRtX64_b144 (by t_kernel_rfl)

theorem lkFkRtX64_cm160 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext160 [] 0
      [lkFkRtX64Mat.fn.f160] [lkFkRtX64_h160] =
    .ok (lkFkRtX64_c160, [(lkFkRtX64Mat.fn.f160.name, lkFkRtX64_b160)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext160 [] 0
    lkFkRtX64Mat.fn.f160 lkFkRtX64Mat.flat.f160 rfl
    lkFkRtX64_h160 lkFkRtX64_c160 lkFkRtX64_b160 (by t_kernel_rfl)

theorem lkFkRtX64_cm176 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext176 [] 0
      [lkFkRtX64Mat.fn.f176] [lkFkRtX64_h176] =
    .ok (lkFkRtX64_c176, [(lkFkRtX64Mat.fn.f176.name, lkFkRtX64_b176)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext176 [] 0
    lkFkRtX64Mat.fn.f176 lkFkRtX64Mat.flat.f176 rfl
    lkFkRtX64_h176 lkFkRtX64_c176 lkFkRtX64_b176 (by t_kernel_rfl)

theorem lkFkRtX64_cm192 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext192 [] 0
      [lkFkRtX64Mat.fn.f192] [lkFkRtX64_h192] =
    .ok (lkFkRtX64_c192, [(lkFkRtX64Mat.fn.f192.name, lkFkRtX64_b192)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext192 [] 0
    lkFkRtX64Mat.fn.f192 lkFkRtX64Mat.flat.f192 rfl
    lkFkRtX64_h192 lkFkRtX64_c192 lkFkRtX64_b192 (by t_kernel_rfl)

theorem lkFkRtX64_cm208 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext208 [] 0
      [lkFkRtX64Mat.fn.f208] [lkFkRtX64_h208] =
    .ok (lkFkRtX64_c208, [(lkFkRtX64Mat.fn.f208.name, lkFkRtX64_b208)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext208 [] 0
    lkFkRtX64Mat.fn.f208 lkFkRtX64Mat.flat.f208 rfl
    lkFkRtX64_h208 lkFkRtX64_c208 lkFkRtX64_b208 (by t_kernel_rfl)

theorem lkFkRtX64_cm224 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext224 [] 0
      [lkFkRtX64Mat.fn.f224] [lkFkRtX64_h224] =
    .ok (lkFkRtX64_c224, [(lkFkRtX64Mat.fn.f224.name, lkFkRtX64_b224)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext224 [] 0
    lkFkRtX64Mat.fn.f224 lkFkRtX64Mat.flat.f224 rfl
    lkFkRtX64_h224 lkFkRtX64_c224 lkFkRtX64_b224 (by t_kernel_rfl)

theorem lkFkRtX64_cm240 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext240 [] 0
      [lkFkRtX64Mat.fn.f240] [lkFkRtX64_h240] =
    .ok (lkFkRtX64_c240, [(lkFkRtX64Mat.fn.f240.name, lkFkRtX64_b240)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext240 [] 0
    lkFkRtX64Mat.fn.f240 lkFkRtX64Mat.flat.f240 rfl
    lkFkRtX64_h240 lkFkRtX64_c240 lkFkRtX64_b240 (by t_kernel_rfl)

theorem lkFkRtX64_cm256 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext256 [] 0
      [lkFkRtX64Mat.fn.f256] [lkFkRtX64_h256] =
    .ok (lkFkRtX64_c256, [(lkFkRtX64Mat.fn.f256.name, lkFkRtX64_b256)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext256 [] 0
    lkFkRtX64Mat.fn.f256 lkFkRtX64Mat.flat.f256 rfl
    lkFkRtX64_h256 lkFkRtX64_c256 lkFkRtX64_b256 (by t_kernel_rfl)

theorem lkFkRtX64_cm272 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext272 [] 0
      [lkFkRtX64Mat.fn.f272] [lkFkRtX64_h272] =
    .ok (lkFkRtX64_c272, [(lkFkRtX64Mat.fn.f272.name, lkFkRtX64_b272)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext272 [] 0
    lkFkRtX64Mat.fn.f272 lkFkRtX64Mat.flat.f272 rfl
    lkFkRtX64_h272 lkFkRtX64_c272 lkFkRtX64_b272 (by t_kernel_rfl)

theorem lkFkRtX64_cm288 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext288 [] 0
      [lkFkRtX64Mat.fn.f288] [lkFkRtX64_h288] =
    .ok (lkFkRtX64_c288, [(lkFkRtX64Mat.fn.f288.name, lkFkRtX64_b288)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext288 [] 0
    lkFkRtX64Mat.fn.f288 lkFkRtX64Mat.flat.f288 rfl
    lkFkRtX64_h288 lkFkRtX64_c288 lkFkRtX64_b288 (by t_kernel_rfl)

theorem lkFkRtX64_cm304 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext304 [] 0
      [lkFkRtX64Mat.fn.f304] [lkFkRtX64_h304] =
    .ok (lkFkRtX64_c304, [(lkFkRtX64Mat.fn.f304.name, lkFkRtX64_b304)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext304 [] 0
    lkFkRtX64Mat.fn.f304 lkFkRtX64Mat.flat.f304 rfl
    lkFkRtX64_h304 lkFkRtX64_c304 lkFkRtX64_b304 (by t_kernel_rfl)

theorem lkFkRtX64_cm320 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext320 [] 0
      [lkFkRtX64Mat.fn.f320] [lkFkRtX64_h320] =
    .ok (lkFkRtX64_c320, [(lkFkRtX64Mat.fn.f320.name, lkFkRtX64_b320)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext320 [] 0
    lkFkRtX64Mat.fn.f320 lkFkRtX64Mat.flat.f320 rfl
    lkFkRtX64_h320 lkFkRtX64_c320 lkFkRtX64_b320 (by t_kernel_rfl)

theorem lkFkRtX64_cm336 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext336 [] 0
      [lkFkRtX64Mat.fn.f336] [lkFkRtX64_h336] =
    .ok (lkFkRtX64_c336, [(lkFkRtX64Mat.fn.f336.name, lkFkRtX64_b336)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext336 [] 0
    lkFkRtX64Mat.fn.f336 lkFkRtX64Mat.flat.f336 rfl
    lkFkRtX64_h336 lkFkRtX64_c336 lkFkRtX64_b336 (by t_kernel_rfl)

theorem lkFkRtX64_cm352 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext352 [] 0
      [lkFkRtX64Mat.fn.f352] [lkFkRtX64_h352] =
    .ok (lkFkRtX64_c352, [(lkFkRtX64Mat.fn.f352.name, lkFkRtX64_b352)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext352 [] 0
    lkFkRtX64Mat.fn.f352 lkFkRtX64Mat.flat.f352 rfl
    lkFkRtX64_h352 lkFkRtX64_c352 lkFkRtX64_b352 (by t_kernel_rfl)

theorem lkFkRtX64_cm368 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext368 [] 0
      [lkFkRtX64Mat.fn.f368] [lkFkRtX64_h368] =
    .ok (lkFkRtX64_c368, [(lkFkRtX64Mat.fn.f368.name, lkFkRtX64_b368)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext368 [] 0
    lkFkRtX64Mat.fn.f368 lkFkRtX64Mat.flat.f368 rfl
    lkFkRtX64_h368 lkFkRtX64_c368 lkFkRtX64_b368 (by t_kernel_rfl)

theorem lkFkRtX64_cm384 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext384 [] 0
      [lkFkRtX64Mat.fn.f384] [lkFkRtX64_h384] =
    .ok (lkFkRtX64_c384, [(lkFkRtX64Mat.fn.f384.name, lkFkRtX64_b384)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext384 [] 0
    lkFkRtX64Mat.fn.f384 lkFkRtX64Mat.flat.f384 rfl
    lkFkRtX64_h384 lkFkRtX64_c384 lkFkRtX64_b384 (by t_kernel_rfl)

theorem lkFkRtX64_cm400 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext400 [] 0
      [lkFkRtX64Mat.fn.f400] [lkFkRtX64_h400] =
    .ok (lkFkRtX64_c400, [(lkFkRtX64Mat.fn.f400.name, lkFkRtX64_b400)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext400 [] 0
    lkFkRtX64Mat.fn.f400 lkFkRtX64Mat.flat.f400 rfl
    lkFkRtX64_h400 lkFkRtX64_c400 lkFkRtX64_b400 (by t_kernel_rfl)

theorem lkFkRtX64_cm416 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext416 [] 0
      [lkFkRtX64Mat.fn.f416] [lkFkRtX64_h416] =
    .ok (lkFkRtX64_c416, [(lkFkRtX64Mat.fn.f416.name, lkFkRtX64_b416)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext416 [] 0
    lkFkRtX64Mat.fn.f416 lkFkRtX64Mat.flat.f416 rfl
    lkFkRtX64_h416 lkFkRtX64_c416 lkFkRtX64_b416 (by t_kernel_rfl)

theorem lkFkRtX64_cm432 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext432 [] 0
      [lkFkRtX64Mat.fn.f432] [lkFkRtX64_h432] =
    .ok (lkFkRtX64_c432, [(lkFkRtX64Mat.fn.f432.name, lkFkRtX64_b432)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext432 [] 0
    lkFkRtX64Mat.fn.f432 lkFkRtX64Mat.flat.f432 rfl
    lkFkRtX64_h432 lkFkRtX64_c432 lkFkRtX64_b432 (by t_kernel_rfl)

end LeanQbeTest.T.Lk3cFullKernelX64RtS0
