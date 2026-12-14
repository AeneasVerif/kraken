/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbeTest.T.Lk3cFullKernelX64RtPlan
import LeanQbe.T.Examples.LeanKernel.FullKernelElf

/-! X64 `Rt` kernel-check shard `3/16` (`28` fns). -/

set_option autoImplicit false

public section

namespace LeanQbeTest.T.Lk3cFullKernelX64RtS3

open LeanQbe.T LeanQbe.T.Amd64 LeanQbe.T.Examples.LeanKernel.FullKernelElf
open LeanQbeTest.T.Lk3cFullKernelX64RtPlan

theorem lkFkRtX64_cm3 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext3 [] 0
      [lkFkRtX64Mat.fn.f3] [lkFkRtX64_h3] =
    .ok (lkFkRtX64_c3, [(lkFkRtX64Mat.fn.f3.name, lkFkRtX64_b3)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext3 [] 0
    lkFkRtX64Mat.fn.f3 lkFkRtX64Mat.flat.f3 rfl
    lkFkRtX64_h3 lkFkRtX64_c3 lkFkRtX64_b3 (by t_kernel_rfl)

theorem lkFkRtX64_cm19 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext19 [] 0
      [lkFkRtX64Mat.fn.f19] [lkFkRtX64_h19] =
    .ok (lkFkRtX64_c19, [(lkFkRtX64Mat.fn.f19.name, lkFkRtX64_b19)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext19 [] 0
    lkFkRtX64Mat.fn.f19 lkFkRtX64Mat.flat.f19 rfl
    lkFkRtX64_h19 lkFkRtX64_c19 lkFkRtX64_b19 (by t_kernel_rfl)

theorem lkFkRtX64_cm35 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext35 [] 0
      [lkFkRtX64Mat.fn.f35] [lkFkRtX64_h35] =
    .ok (lkFkRtX64_c35, [(lkFkRtX64Mat.fn.f35.name, lkFkRtX64_b35)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext35 [] 0
    lkFkRtX64Mat.fn.f35 lkFkRtX64Mat.flat.f35 rfl
    lkFkRtX64_h35 lkFkRtX64_c35 lkFkRtX64_b35 (by t_kernel_rfl)

theorem lkFkRtX64_cm51 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext51 [] 0
      [lkFkRtX64Mat.fn.f51] [lkFkRtX64_h51] =
    .ok (lkFkRtX64_c51, [(lkFkRtX64Mat.fn.f51.name, lkFkRtX64_b51)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext51 [] 0
    lkFkRtX64Mat.fn.f51 lkFkRtX64Mat.flat.f51 rfl
    lkFkRtX64_h51 lkFkRtX64_c51 lkFkRtX64_b51 (by t_kernel_rfl)

theorem lkFkRtX64_cm67 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext67 [] 0
      [lkFkRtX64Mat.fn.f67] [lkFkRtX64_h67] =
    .ok (lkFkRtX64_c67, [(lkFkRtX64Mat.fn.f67.name, lkFkRtX64_b67)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext67 [] 0
    lkFkRtX64Mat.fn.f67 lkFkRtX64Mat.flat.f67 rfl
    lkFkRtX64_h67 lkFkRtX64_c67 lkFkRtX64_b67 (by t_kernel_rfl)

theorem lkFkRtX64_cm83 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext83 [] 0
      [lkFkRtX64Mat.fn.f83] [lkFkRtX64_h83] =
    .ok (lkFkRtX64_c83, [(lkFkRtX64Mat.fn.f83.name, lkFkRtX64_b83)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext83 [] 0
    lkFkRtX64Mat.fn.f83 lkFkRtX64Mat.flat.f83 rfl
    lkFkRtX64_h83 lkFkRtX64_c83 lkFkRtX64_b83 (by t_kernel_rfl)

theorem lkFkRtX64_cm99 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext99 [] 0
      [lkFkRtX64Mat.fn.f99] [lkFkRtX64_h99] =
    .ok (lkFkRtX64_c99, [(lkFkRtX64Mat.fn.f99.name, lkFkRtX64_b99)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext99 [] 0
    lkFkRtX64Mat.fn.f99 lkFkRtX64Mat.flat.f99 rfl
    lkFkRtX64_h99 lkFkRtX64_c99 lkFkRtX64_b99 (by t_kernel_rfl)

theorem lkFkRtX64_cm115 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext115 [] 0
      [lkFkRtX64Mat.fn.f115] [lkFkRtX64_h115] =
    .ok (lkFkRtX64_c115, [(lkFkRtX64Mat.fn.f115.name, lkFkRtX64_b115)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext115 [] 0
    lkFkRtX64Mat.fn.f115 lkFkRtX64Mat.flat.f115 rfl
    lkFkRtX64_h115 lkFkRtX64_c115 lkFkRtX64_b115 (by t_kernel_rfl)

theorem lkFkRtX64_cm131 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext131 [] 0
      [lkFkRtX64Mat.fn.f131] [lkFkRtX64_h131] =
    .ok (lkFkRtX64_c131, [(lkFkRtX64Mat.fn.f131.name, lkFkRtX64_b131)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext131 [] 0
    lkFkRtX64Mat.fn.f131 lkFkRtX64Mat.flat.f131 rfl
    lkFkRtX64_h131 lkFkRtX64_c131 lkFkRtX64_b131 (by t_kernel_rfl)

theorem lkFkRtX64_cm147 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext147 [] 0
      [lkFkRtX64Mat.fn.f147] [lkFkRtX64_h147] =
    .ok (lkFkRtX64_c147, [(lkFkRtX64Mat.fn.f147.name, lkFkRtX64_b147)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext147 [] 0
    lkFkRtX64Mat.fn.f147 lkFkRtX64Mat.flat.f147 rfl
    lkFkRtX64_h147 lkFkRtX64_c147 lkFkRtX64_b147 (by t_kernel_rfl)

theorem lkFkRtX64_cm163 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext163 [] 0
      [lkFkRtX64Mat.fn.f163] [lkFkRtX64_h163] =
    .ok (lkFkRtX64_c163, [(lkFkRtX64Mat.fn.f163.name, lkFkRtX64_b163)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext163 [] 0
    lkFkRtX64Mat.fn.f163 lkFkRtX64Mat.flat.f163 rfl
    lkFkRtX64_h163 lkFkRtX64_c163 lkFkRtX64_b163 (by t_kernel_rfl)

theorem lkFkRtX64_cm179 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext179 [] 0
      [lkFkRtX64Mat.fn.f179] [lkFkRtX64_h179] =
    .ok (lkFkRtX64_c179, [(lkFkRtX64Mat.fn.f179.name, lkFkRtX64_b179)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext179 [] 0
    lkFkRtX64Mat.fn.f179 lkFkRtX64Mat.flat.f179 rfl
    lkFkRtX64_h179 lkFkRtX64_c179 lkFkRtX64_b179 (by t_kernel_rfl)

theorem lkFkRtX64_cm195 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext195 [] 0
      [lkFkRtX64Mat.fn.f195] [lkFkRtX64_h195] =
    .ok (lkFkRtX64_c195, [(lkFkRtX64Mat.fn.f195.name, lkFkRtX64_b195)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext195 [] 0
    lkFkRtX64Mat.fn.f195 lkFkRtX64Mat.flat.f195 rfl
    lkFkRtX64_h195 lkFkRtX64_c195 lkFkRtX64_b195 (by t_kernel_rfl)

theorem lkFkRtX64_cm211 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext211 [] 0
      [lkFkRtX64Mat.fn.f211] [lkFkRtX64_h211] =
    .ok (lkFkRtX64_c211, [(lkFkRtX64Mat.fn.f211.name, lkFkRtX64_b211)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext211 [] 0
    lkFkRtX64Mat.fn.f211 lkFkRtX64Mat.flat.f211 rfl
    lkFkRtX64_h211 lkFkRtX64_c211 lkFkRtX64_b211 (by t_kernel_rfl)

theorem lkFkRtX64_cm227 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext227 [] 0
      [lkFkRtX64Mat.fn.f227] [lkFkRtX64_h227] =
    .ok (lkFkRtX64_c227, [(lkFkRtX64Mat.fn.f227.name, lkFkRtX64_b227)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext227 [] 0
    lkFkRtX64Mat.fn.f227 lkFkRtX64Mat.flat.f227 rfl
    lkFkRtX64_h227 lkFkRtX64_c227 lkFkRtX64_b227 (by t_kernel_rfl)

theorem lkFkRtX64_cm243 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext243 [] 0
      [lkFkRtX64Mat.fn.f243] [lkFkRtX64_h243] =
    .ok (lkFkRtX64_c243, [(lkFkRtX64Mat.fn.f243.name, lkFkRtX64_b243)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext243 [] 0
    lkFkRtX64Mat.fn.f243 lkFkRtX64Mat.flat.f243 rfl
    lkFkRtX64_h243 lkFkRtX64_c243 lkFkRtX64_b243 (by t_kernel_rfl)

theorem lkFkRtX64_cm259 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext259 [] 0
      [lkFkRtX64Mat.fn.f259] [lkFkRtX64_h259] =
    .ok (lkFkRtX64_c259, [(lkFkRtX64Mat.fn.f259.name, lkFkRtX64_b259)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext259 [] 0
    lkFkRtX64Mat.fn.f259 lkFkRtX64Mat.flat.f259 rfl
    lkFkRtX64_h259 lkFkRtX64_c259 lkFkRtX64_b259 (by t_kernel_rfl)

theorem lkFkRtX64_cm275 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext275 [] 0
      [lkFkRtX64Mat.fn.f275] [lkFkRtX64_h275] =
    .ok (lkFkRtX64_c275, [(lkFkRtX64Mat.fn.f275.name, lkFkRtX64_b275)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext275 [] 0
    lkFkRtX64Mat.fn.f275 lkFkRtX64Mat.flat.f275 rfl
    lkFkRtX64_h275 lkFkRtX64_c275 lkFkRtX64_b275 (by t_kernel_rfl)

theorem lkFkRtX64_cm291 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext291 [] 0
      [lkFkRtX64Mat.fn.f291] [lkFkRtX64_h291] =
    .ok (lkFkRtX64_c291, [(lkFkRtX64Mat.fn.f291.name, lkFkRtX64_b291)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext291 [] 0
    lkFkRtX64Mat.fn.f291 lkFkRtX64Mat.flat.f291 rfl
    lkFkRtX64_h291 lkFkRtX64_c291 lkFkRtX64_b291 (by t_kernel_rfl)

theorem lkFkRtX64_cm307 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext307 [] 0
      [lkFkRtX64Mat.fn.f307] [lkFkRtX64_h307] =
    .ok (lkFkRtX64_c307, [(lkFkRtX64Mat.fn.f307.name, lkFkRtX64_b307)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext307 [] 0
    lkFkRtX64Mat.fn.f307 lkFkRtX64Mat.flat.f307 rfl
    lkFkRtX64_h307 lkFkRtX64_c307 lkFkRtX64_b307 (by t_kernel_rfl)

theorem lkFkRtX64_cm323 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext323 [] 0
      [lkFkRtX64Mat.fn.f323] [lkFkRtX64_h323] =
    .ok (lkFkRtX64_c323, [(lkFkRtX64Mat.fn.f323.name, lkFkRtX64_b323)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext323 [] 0
    lkFkRtX64Mat.fn.f323 lkFkRtX64Mat.flat.f323 rfl
    lkFkRtX64_h323 lkFkRtX64_c323 lkFkRtX64_b323 (by t_kernel_rfl)

theorem lkFkRtX64_cm339 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext339 [] 0
      [lkFkRtX64Mat.fn.f339] [lkFkRtX64_h339] =
    .ok (lkFkRtX64_c339, [(lkFkRtX64Mat.fn.f339.name, lkFkRtX64_b339)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext339 [] 0
    lkFkRtX64Mat.fn.f339 lkFkRtX64Mat.flat.f339 rfl
    lkFkRtX64_h339 lkFkRtX64_c339 lkFkRtX64_b339 (by t_kernel_rfl)

theorem lkFkRtX64_cm355 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext355 [] 0
      [lkFkRtX64Mat.fn.f355] [lkFkRtX64_h355] =
    .ok (lkFkRtX64_c355, [(lkFkRtX64Mat.fn.f355.name, lkFkRtX64_b355)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext355 [] 0
    lkFkRtX64Mat.fn.f355 lkFkRtX64Mat.flat.f355 rfl
    lkFkRtX64_h355 lkFkRtX64_c355 lkFkRtX64_b355 (by t_kernel_rfl)

theorem lkFkRtX64_cm371 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext371 [] 0
      [lkFkRtX64Mat.fn.f371] [lkFkRtX64_h371] =
    .ok (lkFkRtX64_c371, [(lkFkRtX64Mat.fn.f371.name, lkFkRtX64_b371)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext371 [] 0
    lkFkRtX64Mat.fn.f371 lkFkRtX64Mat.flat.f371 rfl
    lkFkRtX64_h371 lkFkRtX64_c371 lkFkRtX64_b371 (by t_kernel_rfl)

theorem lkFkRtX64_cm387 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext387 [] 0
      [lkFkRtX64Mat.fn.f387] [lkFkRtX64_h387] =
    .ok (lkFkRtX64_c387, [(lkFkRtX64Mat.fn.f387.name, lkFkRtX64_b387)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext387 [] 0
    lkFkRtX64Mat.fn.f387 lkFkRtX64Mat.flat.f387 rfl
    lkFkRtX64_h387 lkFkRtX64_c387 lkFkRtX64_b387 (by t_kernel_rfl)

theorem lkFkRtX64_cm403 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext403 [] 0
      [lkFkRtX64Mat.fn.f403] [lkFkRtX64_h403] =
    .ok (lkFkRtX64_c403, [(lkFkRtX64Mat.fn.f403.name, lkFkRtX64_b403)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext403 [] 0
    lkFkRtX64Mat.fn.f403 lkFkRtX64Mat.flat.f403 rfl
    lkFkRtX64_h403 lkFkRtX64_c403 lkFkRtX64_b403 (by t_kernel_rfl)

theorem lkFkRtX64_cm419 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext419 [] 0
      [lkFkRtX64Mat.fn.f419] [lkFkRtX64_h419] =
    .ok (lkFkRtX64_c419, [(lkFkRtX64Mat.fn.f419.name, lkFkRtX64_b419)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext419 [] 0
    lkFkRtX64Mat.fn.f419 lkFkRtX64Mat.flat.f419 rfl
    lkFkRtX64_h419 lkFkRtX64_c419 lkFkRtX64_b419 (by t_kernel_rfl)

theorem lkFkRtX64_cm435 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext435 [] 0
      [lkFkRtX64Mat.fn.f435] [lkFkRtX64_h435] =
    .ok (lkFkRtX64_c435, [(lkFkRtX64Mat.fn.f435.name, lkFkRtX64_b435)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext435 [] 0
    lkFkRtX64Mat.fn.f435 lkFkRtX64Mat.flat.f435 rfl
    lkFkRtX64_h435 lkFkRtX64_c435 lkFkRtX64_b435 (by t_kernel_rfl)

end LeanQbeTest.T.Lk3cFullKernelX64RtS3
