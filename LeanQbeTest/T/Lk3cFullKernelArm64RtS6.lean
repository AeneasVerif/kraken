/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbeTest.T.Lk3cFullKernelArm64RtPlan
import LeanQbe.T.Examples.LeanKernel.FullKernelElf

/-! Arm64 `Rt` kernel-check shard `6/16` (`28` fns). -/

set_option autoImplicit false

public section

namespace LeanQbeTest.T.Lk3cFullKernelArm64RtS6

open LeanQbe.T LeanQbe.T.Arm64 LeanQbe.T.Examples.LeanKernel.FullKernelElf
open LeanQbeTest.T.Lk3cFullKernelArm64RtPlan

theorem lkFkRtArm64_cm6 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext6 [] 0
      [lkFkRtArm64Mat.fn.f6] [lkFkRtArm64_h6] =
    .ok (lkFkRtArm64_c6, [(lkFkRtArm64Mat.fn.f6.name, lkFkRtArm64_b6)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext6 [] 0
    lkFkRtArm64Mat.fn.f6 lkFkRtArm64Mat.flat.f6 rfl
    lkFkRtArm64_h6 lkFkRtArm64_c6 lkFkRtArm64_b6 (by t_kernel_rfl)

theorem lkFkRtArm64_cm22 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext22 [] 0
      [lkFkRtArm64Mat.fn.f22] [lkFkRtArm64_h22] =
    .ok (lkFkRtArm64_c22, [(lkFkRtArm64Mat.fn.f22.name, lkFkRtArm64_b22)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext22 [] 0
    lkFkRtArm64Mat.fn.f22 lkFkRtArm64Mat.flat.f22 rfl
    lkFkRtArm64_h22 lkFkRtArm64_c22 lkFkRtArm64_b22 (by t_kernel_rfl)

theorem lkFkRtArm64_cm38 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext38 [] 0
      [lkFkRtArm64Mat.fn.f38] [lkFkRtArm64_h38] =
    .ok (lkFkRtArm64_c38, [(lkFkRtArm64Mat.fn.f38.name, lkFkRtArm64_b38)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext38 [] 0
    lkFkRtArm64Mat.fn.f38 lkFkRtArm64Mat.flat.f38 rfl
    lkFkRtArm64_h38 lkFkRtArm64_c38 lkFkRtArm64_b38 (by t_kernel_rfl)

theorem lkFkRtArm64_cm54 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext54 [] 0
      [lkFkRtArm64Mat.fn.f54] [lkFkRtArm64_h54] =
    .ok (lkFkRtArm64_c54, [(lkFkRtArm64Mat.fn.f54.name, lkFkRtArm64_b54)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext54 [] 0
    lkFkRtArm64Mat.fn.f54 lkFkRtArm64Mat.flat.f54 rfl
    lkFkRtArm64_h54 lkFkRtArm64_c54 lkFkRtArm64_b54 (by t_kernel_rfl)

theorem lkFkRtArm64_cm70 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext70 [] 0
      [lkFkRtArm64Mat.fn.f70] [lkFkRtArm64_h70] =
    .ok (lkFkRtArm64_c70, [(lkFkRtArm64Mat.fn.f70.name, lkFkRtArm64_b70)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext70 [] 0
    lkFkRtArm64Mat.fn.f70 lkFkRtArm64Mat.flat.f70 rfl
    lkFkRtArm64_h70 lkFkRtArm64_c70 lkFkRtArm64_b70 (by t_kernel_rfl)

theorem lkFkRtArm64_cm86 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext86 [] 0
      [lkFkRtArm64Mat.fn.f86] [lkFkRtArm64_h86] =
    .ok (lkFkRtArm64_c86, [(lkFkRtArm64Mat.fn.f86.name, lkFkRtArm64_b86)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext86 [] 0
    lkFkRtArm64Mat.fn.f86 lkFkRtArm64Mat.flat.f86 rfl
    lkFkRtArm64_h86 lkFkRtArm64_c86 lkFkRtArm64_b86 (by t_kernel_rfl)

theorem lkFkRtArm64_cm102 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext102 [] 0
      [lkFkRtArm64Mat.fn.f102] [lkFkRtArm64_h102] =
    .ok (lkFkRtArm64_c102, [(lkFkRtArm64Mat.fn.f102.name, lkFkRtArm64_b102)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext102 [] 0
    lkFkRtArm64Mat.fn.f102 lkFkRtArm64Mat.flat.f102 rfl
    lkFkRtArm64_h102 lkFkRtArm64_c102 lkFkRtArm64_b102 (by t_kernel_rfl)

theorem lkFkRtArm64_cm118 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext118 [] 0
      [lkFkRtArm64Mat.fn.f118] [lkFkRtArm64_h118] =
    .ok (lkFkRtArm64_c118, [(lkFkRtArm64Mat.fn.f118.name, lkFkRtArm64_b118)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext118 [] 0
    lkFkRtArm64Mat.fn.f118 lkFkRtArm64Mat.flat.f118 rfl
    lkFkRtArm64_h118 lkFkRtArm64_c118 lkFkRtArm64_b118 (by t_kernel_rfl)

theorem lkFkRtArm64_cm134 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext134 [] 0
      [lkFkRtArm64Mat.fn.f134] [lkFkRtArm64_h134] =
    .ok (lkFkRtArm64_c134, [(lkFkRtArm64Mat.fn.f134.name, lkFkRtArm64_b134)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext134 [] 0
    lkFkRtArm64Mat.fn.f134 lkFkRtArm64Mat.flat.f134 rfl
    lkFkRtArm64_h134 lkFkRtArm64_c134 lkFkRtArm64_b134 (by t_kernel_rfl)

theorem lkFkRtArm64_cm150 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext150 [] 0
      [lkFkRtArm64Mat.fn.f150] [lkFkRtArm64_h150] =
    .ok (lkFkRtArm64_c150, [(lkFkRtArm64Mat.fn.f150.name, lkFkRtArm64_b150)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext150 [] 0
    lkFkRtArm64Mat.fn.f150 lkFkRtArm64Mat.flat.f150 rfl
    lkFkRtArm64_h150 lkFkRtArm64_c150 lkFkRtArm64_b150 (by t_kernel_rfl)

theorem lkFkRtArm64_cm166 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext166 [] 0
      [lkFkRtArm64Mat.fn.f166] [lkFkRtArm64_h166] =
    .ok (lkFkRtArm64_c166, [(lkFkRtArm64Mat.fn.f166.name, lkFkRtArm64_b166)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext166 [] 0
    lkFkRtArm64Mat.fn.f166 lkFkRtArm64Mat.flat.f166 rfl
    lkFkRtArm64_h166 lkFkRtArm64_c166 lkFkRtArm64_b166 (by t_kernel_rfl)

theorem lkFkRtArm64_cm182 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext182 [] 0
      [lkFkRtArm64Mat.fn.f182] [lkFkRtArm64_h182] =
    .ok (lkFkRtArm64_c182, [(lkFkRtArm64Mat.fn.f182.name, lkFkRtArm64_b182)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext182 [] 0
    lkFkRtArm64Mat.fn.f182 lkFkRtArm64Mat.flat.f182 rfl
    lkFkRtArm64_h182 lkFkRtArm64_c182 lkFkRtArm64_b182 (by t_kernel_rfl)

theorem lkFkRtArm64_cm198 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext198 [] 0
      [lkFkRtArm64Mat.fn.f198] [lkFkRtArm64_h198] =
    .ok (lkFkRtArm64_c198, [(lkFkRtArm64Mat.fn.f198.name, lkFkRtArm64_b198)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext198 [] 0
    lkFkRtArm64Mat.fn.f198 lkFkRtArm64Mat.flat.f198 rfl
    lkFkRtArm64_h198 lkFkRtArm64_c198 lkFkRtArm64_b198 (by t_kernel_rfl)

theorem lkFkRtArm64_cm214 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext214 [] 0
      [lkFkRtArm64Mat.fn.f214] [lkFkRtArm64_h214] =
    .ok (lkFkRtArm64_c214, [(lkFkRtArm64Mat.fn.f214.name, lkFkRtArm64_b214)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext214 [] 0
    lkFkRtArm64Mat.fn.f214 lkFkRtArm64Mat.flat.f214 rfl
    lkFkRtArm64_h214 lkFkRtArm64_c214 lkFkRtArm64_b214 (by t_kernel_rfl)

theorem lkFkRtArm64_cm230 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext230 [] 0
      [lkFkRtArm64Mat.fn.f230] [lkFkRtArm64_h230] =
    .ok (lkFkRtArm64_c230, [(lkFkRtArm64Mat.fn.f230.name, lkFkRtArm64_b230)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext230 [] 0
    lkFkRtArm64Mat.fn.f230 lkFkRtArm64Mat.flat.f230 rfl
    lkFkRtArm64_h230 lkFkRtArm64_c230 lkFkRtArm64_b230 (by t_kernel_rfl)

theorem lkFkRtArm64_cm246 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext246 [] 0
      [lkFkRtArm64Mat.fn.f246] [lkFkRtArm64_h246] =
    .ok (lkFkRtArm64_c246, [(lkFkRtArm64Mat.fn.f246.name, lkFkRtArm64_b246)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext246 [] 0
    lkFkRtArm64Mat.fn.f246 lkFkRtArm64Mat.flat.f246 rfl
    lkFkRtArm64_h246 lkFkRtArm64_c246 lkFkRtArm64_b246 (by t_kernel_rfl)

theorem lkFkRtArm64_cm262 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext262 [] 0
      [lkFkRtArm64Mat.fn.f262] [lkFkRtArm64_h262] =
    .ok (lkFkRtArm64_c262, [(lkFkRtArm64Mat.fn.f262.name, lkFkRtArm64_b262)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext262 [] 0
    lkFkRtArm64Mat.fn.f262 lkFkRtArm64Mat.flat.f262 rfl
    lkFkRtArm64_h262 lkFkRtArm64_c262 lkFkRtArm64_b262 (by t_kernel_rfl)

theorem lkFkRtArm64_cm278 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext278 [] 0
      [lkFkRtArm64Mat.fn.f278] [lkFkRtArm64_h278] =
    .ok (lkFkRtArm64_c278, [(lkFkRtArm64Mat.fn.f278.name, lkFkRtArm64_b278)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext278 [] 0
    lkFkRtArm64Mat.fn.f278 lkFkRtArm64Mat.flat.f278 rfl
    lkFkRtArm64_h278 lkFkRtArm64_c278 lkFkRtArm64_b278 (by t_kernel_rfl)

theorem lkFkRtArm64_cm294 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext294 [] 0
      [lkFkRtArm64Mat.fn.f294] [lkFkRtArm64_h294] =
    .ok (lkFkRtArm64_c294, [(lkFkRtArm64Mat.fn.f294.name, lkFkRtArm64_b294)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext294 [] 0
    lkFkRtArm64Mat.fn.f294 lkFkRtArm64Mat.flat.f294 rfl
    lkFkRtArm64_h294 lkFkRtArm64_c294 lkFkRtArm64_b294 (by t_kernel_rfl)

theorem lkFkRtArm64_cm310 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext310 [] 0
      [lkFkRtArm64Mat.fn.f310] [lkFkRtArm64_h310] =
    .ok (lkFkRtArm64_c310, [(lkFkRtArm64Mat.fn.f310.name, lkFkRtArm64_b310)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext310 [] 0
    lkFkRtArm64Mat.fn.f310 lkFkRtArm64Mat.flat.f310 rfl
    lkFkRtArm64_h310 lkFkRtArm64_c310 lkFkRtArm64_b310 (by t_kernel_rfl)

theorem lkFkRtArm64_cm326 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext326 [] 0
      [lkFkRtArm64Mat.fn.f326] [lkFkRtArm64_h326] =
    .ok (lkFkRtArm64_c326, [(lkFkRtArm64Mat.fn.f326.name, lkFkRtArm64_b326)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext326 [] 0
    lkFkRtArm64Mat.fn.f326 lkFkRtArm64Mat.flat.f326 rfl
    lkFkRtArm64_h326 lkFkRtArm64_c326 lkFkRtArm64_b326 (by t_kernel_rfl)

theorem lkFkRtArm64_cm342 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext342 [] 0
      [lkFkRtArm64Mat.fn.f342] [lkFkRtArm64_h342] =
    .ok (lkFkRtArm64_c342, [(lkFkRtArm64Mat.fn.f342.name, lkFkRtArm64_b342)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext342 [] 0
    lkFkRtArm64Mat.fn.f342 lkFkRtArm64Mat.flat.f342 rfl
    lkFkRtArm64_h342 lkFkRtArm64_c342 lkFkRtArm64_b342 (by t_kernel_rfl)

theorem lkFkRtArm64_cm358 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext358 [] 0
      [lkFkRtArm64Mat.fn.f358] [lkFkRtArm64_h358] =
    .ok (lkFkRtArm64_c358, [(lkFkRtArm64Mat.fn.f358.name, lkFkRtArm64_b358)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext358 [] 0
    lkFkRtArm64Mat.fn.f358 lkFkRtArm64Mat.flat.f358 rfl
    lkFkRtArm64_h358 lkFkRtArm64_c358 lkFkRtArm64_b358 (by t_kernel_rfl)

theorem lkFkRtArm64_cm374 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext374 [] 0
      [lkFkRtArm64Mat.fn.f374] [lkFkRtArm64_h374] =
    .ok (lkFkRtArm64_c374, [(lkFkRtArm64Mat.fn.f374.name, lkFkRtArm64_b374)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext374 [] 0
    lkFkRtArm64Mat.fn.f374 lkFkRtArm64Mat.flat.f374 rfl
    lkFkRtArm64_h374 lkFkRtArm64_c374 lkFkRtArm64_b374 (by t_kernel_rfl)

theorem lkFkRtArm64_cm390 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext390 [] 0
      [lkFkRtArm64Mat.fn.f390] [lkFkRtArm64_h390] =
    .ok (lkFkRtArm64_c390, [(lkFkRtArm64Mat.fn.f390.name, lkFkRtArm64_b390)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext390 [] 0
    lkFkRtArm64Mat.fn.f390 lkFkRtArm64Mat.flat.f390 rfl
    lkFkRtArm64_h390 lkFkRtArm64_c390 lkFkRtArm64_b390 (by t_kernel_rfl)

theorem lkFkRtArm64_cm406 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext406 [] 0
      [lkFkRtArm64Mat.fn.f406] [lkFkRtArm64_h406] =
    .ok (lkFkRtArm64_c406, [(lkFkRtArm64Mat.fn.f406.name, lkFkRtArm64_b406)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext406 [] 0
    lkFkRtArm64Mat.fn.f406 lkFkRtArm64Mat.flat.f406 rfl
    lkFkRtArm64_h406 lkFkRtArm64_c406 lkFkRtArm64_b406 (by t_kernel_rfl)

theorem lkFkRtArm64_cm422 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext422 [] 0
      [lkFkRtArm64Mat.fn.f422] [lkFkRtArm64_h422] =
    .ok (lkFkRtArm64_c422, [(lkFkRtArm64Mat.fn.f422.name, lkFkRtArm64_b422)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext422 [] 0
    lkFkRtArm64Mat.fn.f422 lkFkRtArm64Mat.flat.f422 rfl
    lkFkRtArm64_h422 lkFkRtArm64_c422 lkFkRtArm64_b422 (by t_kernel_rfl)

theorem lkFkRtArm64_cm438 :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext438 [] 0
      [lkFkRtArm64Mat.fn.f438] [lkFkRtArm64_h438] =
    .ok (lkFkRtArm64_c438, [(lkFkRtArm64Mat.fn.f438.name, lkFkRtArm64_b438)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtArm64Ctx lkFkRtArm64Isa 0 lkFkRtArm64_ext438 [] 0
    lkFkRtArm64Mat.fn.f438 lkFkRtArm64Mat.flat.f438 rfl
    lkFkRtArm64_h438 lkFkRtArm64_c438 lkFkRtArm64_b438 (by t_kernel_rfl)

end LeanQbeTest.T.Lk3cFullKernelArm64RtS6
