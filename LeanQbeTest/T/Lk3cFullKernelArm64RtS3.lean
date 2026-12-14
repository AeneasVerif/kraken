/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbeTest.T.Lk3cFullKernelArm64RtPlan
import LeanQbe.T.Examples.LeanKernel.FullKernelElf

/-! Arm64 `Rt` kernel-check shard `3/16` (`28` fns). -/

set_option autoImplicit false

public section

namespace LeanQbeTest.T.Lk3cFullKernelArm64RtS3

open LeanQbe.T LeanQbe.T.Arm64 LeanQbe.T.Examples.LeanKernel.FullKernelElf
open LeanQbeTest.T.Lk3cFullKernelArm64RtPlan

theorem lkFkRtArm64_cm3 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext3 [] 0
      [lkFkRtArm64Mat.fn.f3] [lkFkRtArm64_h3] =
    .ok (lkFkRtArm64_c3, [(lkFkRtArm64Mat.fn.f3.name, lkFkRtArm64_b3)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext3 [] 0
    lkFkRtArm64Mat.fn.f3 lkFkRtArm64Mat.flat.f3 rfl
    lkFkRtArm64_h3 lkFkRtArm64_c3 lkFkRtArm64_b3 (by t_kernel_rfl)

theorem lkFkRtArm64_cm19 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext19 [] 0
      [lkFkRtArm64Mat.fn.f19] [lkFkRtArm64_h19] =
    .ok (lkFkRtArm64_c19, [(lkFkRtArm64Mat.fn.f19.name, lkFkRtArm64_b19)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext19 [] 0
    lkFkRtArm64Mat.fn.f19 lkFkRtArm64Mat.flat.f19 rfl
    lkFkRtArm64_h19 lkFkRtArm64_c19 lkFkRtArm64_b19 (by t_kernel_rfl)

theorem lkFkRtArm64_cm35 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext35 [] 0
      [lkFkRtArm64Mat.fn.f35] [lkFkRtArm64_h35] =
    .ok (lkFkRtArm64_c35, [(lkFkRtArm64Mat.fn.f35.name, lkFkRtArm64_b35)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext35 [] 0
    lkFkRtArm64Mat.fn.f35 lkFkRtArm64Mat.flat.f35 rfl
    lkFkRtArm64_h35 lkFkRtArm64_c35 lkFkRtArm64_b35 (by t_kernel_rfl)

theorem lkFkRtArm64_cm51 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext51 [] 0
      [lkFkRtArm64Mat.fn.f51] [lkFkRtArm64_h51] =
    .ok (lkFkRtArm64_c51, [(lkFkRtArm64Mat.fn.f51.name, lkFkRtArm64_b51)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext51 [] 0
    lkFkRtArm64Mat.fn.f51 lkFkRtArm64Mat.flat.f51 rfl
    lkFkRtArm64_h51 lkFkRtArm64_c51 lkFkRtArm64_b51 (by t_kernel_rfl)

theorem lkFkRtArm64_cm67 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext67 [] 0
      [lkFkRtArm64Mat.fn.f67] [lkFkRtArm64_h67] =
    .ok (lkFkRtArm64_c67, [(lkFkRtArm64Mat.fn.f67.name, lkFkRtArm64_b67)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext67 [] 0
    lkFkRtArm64Mat.fn.f67 lkFkRtArm64Mat.flat.f67 rfl
    lkFkRtArm64_h67 lkFkRtArm64_c67 lkFkRtArm64_b67 (by t_kernel_rfl)

theorem lkFkRtArm64_cm83 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext83 [] 0
      [lkFkRtArm64Mat.fn.f83] [lkFkRtArm64_h83] =
    .ok (lkFkRtArm64_c83, [(lkFkRtArm64Mat.fn.f83.name, lkFkRtArm64_b83)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext83 [] 0
    lkFkRtArm64Mat.fn.f83 lkFkRtArm64Mat.flat.f83 rfl
    lkFkRtArm64_h83 lkFkRtArm64_c83 lkFkRtArm64_b83 (by t_kernel_rfl)

theorem lkFkRtArm64_cm99 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext99 [] 0
      [lkFkRtArm64Mat.fn.f99] [lkFkRtArm64_h99] =
    .ok (lkFkRtArm64_c99, [(lkFkRtArm64Mat.fn.f99.name, lkFkRtArm64_b99)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext99 [] 0
    lkFkRtArm64Mat.fn.f99 lkFkRtArm64Mat.flat.f99 rfl
    lkFkRtArm64_h99 lkFkRtArm64_c99 lkFkRtArm64_b99 (by t_kernel_rfl)

theorem lkFkRtArm64_cm115 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext115 [] 0
      [lkFkRtArm64Mat.fn.f115] [lkFkRtArm64_h115] =
    .ok (lkFkRtArm64_c115, [(lkFkRtArm64Mat.fn.f115.name, lkFkRtArm64_b115)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext115 [] 0
    lkFkRtArm64Mat.fn.f115 lkFkRtArm64Mat.flat.f115 rfl
    lkFkRtArm64_h115 lkFkRtArm64_c115 lkFkRtArm64_b115 (by t_kernel_rfl)

theorem lkFkRtArm64_cm131 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext131 [] 0
      [lkFkRtArm64Mat.fn.f131] [lkFkRtArm64_h131] =
    .ok (lkFkRtArm64_c131, [(lkFkRtArm64Mat.fn.f131.name, lkFkRtArm64_b131)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext131 [] 0
    lkFkRtArm64Mat.fn.f131 lkFkRtArm64Mat.flat.f131 rfl
    lkFkRtArm64_h131 lkFkRtArm64_c131 lkFkRtArm64_b131 (by t_kernel_rfl)

theorem lkFkRtArm64_cm147 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext147 [] 0
      [lkFkRtArm64Mat.fn.f147] [lkFkRtArm64_h147] =
    .ok (lkFkRtArm64_c147, [(lkFkRtArm64Mat.fn.f147.name, lkFkRtArm64_b147)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext147 [] 0
    lkFkRtArm64Mat.fn.f147 lkFkRtArm64Mat.flat.f147 rfl
    lkFkRtArm64_h147 lkFkRtArm64_c147 lkFkRtArm64_b147 (by t_kernel_rfl)

theorem lkFkRtArm64_cm163 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext163 [] 0
      [lkFkRtArm64Mat.fn.f163] [lkFkRtArm64_h163] =
    .ok (lkFkRtArm64_c163, [(lkFkRtArm64Mat.fn.f163.name, lkFkRtArm64_b163)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext163 [] 0
    lkFkRtArm64Mat.fn.f163 lkFkRtArm64Mat.flat.f163 rfl
    lkFkRtArm64_h163 lkFkRtArm64_c163 lkFkRtArm64_b163 (by t_kernel_rfl)

theorem lkFkRtArm64_cm179 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext179 [] 0
      [lkFkRtArm64Mat.fn.f179] [lkFkRtArm64_h179] =
    .ok (lkFkRtArm64_c179, [(lkFkRtArm64Mat.fn.f179.name, lkFkRtArm64_b179)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext179 [] 0
    lkFkRtArm64Mat.fn.f179 lkFkRtArm64Mat.flat.f179 rfl
    lkFkRtArm64_h179 lkFkRtArm64_c179 lkFkRtArm64_b179 (by t_kernel_rfl)

theorem lkFkRtArm64_cm195 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext195 [] 0
      [lkFkRtArm64Mat.fn.f195] [lkFkRtArm64_h195] =
    .ok (lkFkRtArm64_c195, [(lkFkRtArm64Mat.fn.f195.name, lkFkRtArm64_b195)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext195 [] 0
    lkFkRtArm64Mat.fn.f195 lkFkRtArm64Mat.flat.f195 rfl
    lkFkRtArm64_h195 lkFkRtArm64_c195 lkFkRtArm64_b195 (by t_kernel_rfl)

theorem lkFkRtArm64_cm211 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext211 [] 0
      [lkFkRtArm64Mat.fn.f211] [lkFkRtArm64_h211] =
    .ok (lkFkRtArm64_c211, [(lkFkRtArm64Mat.fn.f211.name, lkFkRtArm64_b211)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext211 [] 0
    lkFkRtArm64Mat.fn.f211 lkFkRtArm64Mat.flat.f211 rfl
    lkFkRtArm64_h211 lkFkRtArm64_c211 lkFkRtArm64_b211 (by t_kernel_rfl)

theorem lkFkRtArm64_cm227 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext227 [] 0
      [lkFkRtArm64Mat.fn.f227] [lkFkRtArm64_h227] =
    .ok (lkFkRtArm64_c227, [(lkFkRtArm64Mat.fn.f227.name, lkFkRtArm64_b227)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext227 [] 0
    lkFkRtArm64Mat.fn.f227 lkFkRtArm64Mat.flat.f227 rfl
    lkFkRtArm64_h227 lkFkRtArm64_c227 lkFkRtArm64_b227 (by t_kernel_rfl)

theorem lkFkRtArm64_cm243 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext243 [] 0
      [lkFkRtArm64Mat.fn.f243] [lkFkRtArm64_h243] =
    .ok (lkFkRtArm64_c243, [(lkFkRtArm64Mat.fn.f243.name, lkFkRtArm64_b243)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext243 [] 0
    lkFkRtArm64Mat.fn.f243 lkFkRtArm64Mat.flat.f243 rfl
    lkFkRtArm64_h243 lkFkRtArm64_c243 lkFkRtArm64_b243 (by t_kernel_rfl)

theorem lkFkRtArm64_cm259 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext259 [] 0
      [lkFkRtArm64Mat.fn.f259] [lkFkRtArm64_h259] =
    .ok (lkFkRtArm64_c259, [(lkFkRtArm64Mat.fn.f259.name, lkFkRtArm64_b259)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext259 [] 0
    lkFkRtArm64Mat.fn.f259 lkFkRtArm64Mat.flat.f259 rfl
    lkFkRtArm64_h259 lkFkRtArm64_c259 lkFkRtArm64_b259 (by t_kernel_rfl)

theorem lkFkRtArm64_cm275 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext275 [] 0
      [lkFkRtArm64Mat.fn.f275] [lkFkRtArm64_h275] =
    .ok (lkFkRtArm64_c275, [(lkFkRtArm64Mat.fn.f275.name, lkFkRtArm64_b275)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext275 [] 0
    lkFkRtArm64Mat.fn.f275 lkFkRtArm64Mat.flat.f275 rfl
    lkFkRtArm64_h275 lkFkRtArm64_c275 lkFkRtArm64_b275 (by t_kernel_rfl)

theorem lkFkRtArm64_cm291 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext291 [] 0
      [lkFkRtArm64Mat.fn.f291] [lkFkRtArm64_h291] =
    .ok (lkFkRtArm64_c291, [(lkFkRtArm64Mat.fn.f291.name, lkFkRtArm64_b291)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext291 [] 0
    lkFkRtArm64Mat.fn.f291 lkFkRtArm64Mat.flat.f291 rfl
    lkFkRtArm64_h291 lkFkRtArm64_c291 lkFkRtArm64_b291 (by t_kernel_rfl)

theorem lkFkRtArm64_cm307 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext307 [] 0
      [lkFkRtArm64Mat.fn.f307] [lkFkRtArm64_h307] =
    .ok (lkFkRtArm64_c307, [(lkFkRtArm64Mat.fn.f307.name, lkFkRtArm64_b307)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext307 [] 0
    lkFkRtArm64Mat.fn.f307 lkFkRtArm64Mat.flat.f307 rfl
    lkFkRtArm64_h307 lkFkRtArm64_c307 lkFkRtArm64_b307 (by t_kernel_rfl)

theorem lkFkRtArm64_cm323 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext323 [] 0
      [lkFkRtArm64Mat.fn.f323] [lkFkRtArm64_h323] =
    .ok (lkFkRtArm64_c323, [(lkFkRtArm64Mat.fn.f323.name, lkFkRtArm64_b323)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext323 [] 0
    lkFkRtArm64Mat.fn.f323 lkFkRtArm64Mat.flat.f323 rfl
    lkFkRtArm64_h323 lkFkRtArm64_c323 lkFkRtArm64_b323 (by t_kernel_rfl)

theorem lkFkRtArm64_cm339 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext339 [] 0
      [lkFkRtArm64Mat.fn.f339] [lkFkRtArm64_h339] =
    .ok (lkFkRtArm64_c339, [(lkFkRtArm64Mat.fn.f339.name, lkFkRtArm64_b339)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext339 [] 0
    lkFkRtArm64Mat.fn.f339 lkFkRtArm64Mat.flat.f339 rfl
    lkFkRtArm64_h339 lkFkRtArm64_c339 lkFkRtArm64_b339 (by t_kernel_rfl)

theorem lkFkRtArm64_cm355 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext355 [] 0
      [lkFkRtArm64Mat.fn.f355] [lkFkRtArm64_h355] =
    .ok (lkFkRtArm64_c355, [(lkFkRtArm64Mat.fn.f355.name, lkFkRtArm64_b355)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext355 [] 0
    lkFkRtArm64Mat.fn.f355 lkFkRtArm64Mat.flat.f355 rfl
    lkFkRtArm64_h355 lkFkRtArm64_c355 lkFkRtArm64_b355 (by t_kernel_rfl)

theorem lkFkRtArm64_cm371 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext371 [] 0
      [lkFkRtArm64Mat.fn.f371] [lkFkRtArm64_h371] =
    .ok (lkFkRtArm64_c371, [(lkFkRtArm64Mat.fn.f371.name, lkFkRtArm64_b371)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext371 [] 0
    lkFkRtArm64Mat.fn.f371 lkFkRtArm64Mat.flat.f371 rfl
    lkFkRtArm64_h371 lkFkRtArm64_c371 lkFkRtArm64_b371 (by t_kernel_rfl)

theorem lkFkRtArm64_cm387 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext387 [] 0
      [lkFkRtArm64Mat.fn.f387] [lkFkRtArm64_h387] =
    .ok (lkFkRtArm64_c387, [(lkFkRtArm64Mat.fn.f387.name, lkFkRtArm64_b387)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext387 [] 0
    lkFkRtArm64Mat.fn.f387 lkFkRtArm64Mat.flat.f387 rfl
    lkFkRtArm64_h387 lkFkRtArm64_c387 lkFkRtArm64_b387 (by t_kernel_rfl)

theorem lkFkRtArm64_cm403 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext403 [] 0
      [lkFkRtArm64Mat.fn.f403] [lkFkRtArm64_h403] =
    .ok (lkFkRtArm64_c403, [(lkFkRtArm64Mat.fn.f403.name, lkFkRtArm64_b403)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext403 [] 0
    lkFkRtArm64Mat.fn.f403 lkFkRtArm64Mat.flat.f403 rfl
    lkFkRtArm64_h403 lkFkRtArm64_c403 lkFkRtArm64_b403 (by t_kernel_rfl)

theorem lkFkRtArm64_cm419 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext419 [] 0
      [lkFkRtArm64Mat.fn.f419] [lkFkRtArm64_h419] =
    .ok (lkFkRtArm64_c419, [(lkFkRtArm64Mat.fn.f419.name, lkFkRtArm64_b419)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext419 [] 0
    lkFkRtArm64Mat.fn.f419 lkFkRtArm64Mat.flat.f419 rfl
    lkFkRtArm64_h419 lkFkRtArm64_c419 lkFkRtArm64_b419 (by t_kernel_rfl)

theorem lkFkRtArm64_cm435 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext435 [] 0
      [lkFkRtArm64Mat.fn.f435] [lkFkRtArm64_h435] =
    .ok (lkFkRtArm64_c435, [(lkFkRtArm64Mat.fn.f435.name, lkFkRtArm64_b435)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext435 [] 0
    lkFkRtArm64Mat.fn.f435 lkFkRtArm64Mat.flat.f435 rfl
    lkFkRtArm64_h435 lkFkRtArm64_c435 lkFkRtArm64_b435 (by t_kernel_rfl)

end LeanQbeTest.T.Lk3cFullKernelArm64RtS3
