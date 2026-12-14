/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbeTest.T.Lk3cFullKernelX64RtPlan
import LeanQbe.T.Examples.LeanKernel.FullKernelElf

/-! X64 `Rt` kernel-check shard `6/16` (`27` fns). -/

set_option autoImplicit false

public section

namespace LeanQbeTest.T.Lk3cFullKernelX64RtS6

open LeanQbe.T LeanQbe.T.Amd64 LeanQbe.T.Examples.LeanKernel.FullKernelElf
open LeanQbeTest.T.Lk3cFullKernelX64RtPlan

theorem lkFkRtX64_cm6 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext6 [] 0
      [lkFkRtX64Mat.fn.f6] [lkFkRtX64_h6] =
    .ok (lkFkRtX64_c6, [(lkFkRtX64Mat.fn.f6.name, lkFkRtX64_b6)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext6 [] 0
    lkFkRtX64Mat.fn.f6 lkFkRtX64Mat.flat.f6 rfl
    lkFkRtX64_h6 lkFkRtX64_c6 lkFkRtX64_b6 (by t_kernel_rfl)

theorem lkFkRtX64_cm22 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext22 [] 0
      [lkFkRtX64Mat.fn.f22] [lkFkRtX64_h22] =
    .ok (lkFkRtX64_c22, [(lkFkRtX64Mat.fn.f22.name, lkFkRtX64_b22)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext22 [] 0
    lkFkRtX64Mat.fn.f22 lkFkRtX64Mat.flat.f22 rfl
    lkFkRtX64_h22 lkFkRtX64_c22 lkFkRtX64_b22 (by t_kernel_rfl)

theorem lkFkRtX64_cm38 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext38 [] 0
      [lkFkRtX64Mat.fn.f38] [lkFkRtX64_h38] =
    .ok (lkFkRtX64_c38, [(lkFkRtX64Mat.fn.f38.name, lkFkRtX64_b38)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext38 [] 0
    lkFkRtX64Mat.fn.f38 lkFkRtX64Mat.flat.f38 rfl
    lkFkRtX64_h38 lkFkRtX64_c38 lkFkRtX64_b38 (by t_kernel_rfl)

theorem lkFkRtX64_cm54 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext54 [] 0
      [lkFkRtX64Mat.fn.f54] [lkFkRtX64_h54] =
    .ok (lkFkRtX64_c54, [(lkFkRtX64Mat.fn.f54.name, lkFkRtX64_b54)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext54 [] 0
    lkFkRtX64Mat.fn.f54 lkFkRtX64Mat.flat.f54 rfl
    lkFkRtX64_h54 lkFkRtX64_c54 lkFkRtX64_b54 (by t_kernel_rfl)

theorem lkFkRtX64_cm70 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext70 [] 0
      [lkFkRtX64Mat.fn.f70] [lkFkRtX64_h70] =
    .ok (lkFkRtX64_c70, [(lkFkRtX64Mat.fn.f70.name, lkFkRtX64_b70)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext70 [] 0
    lkFkRtX64Mat.fn.f70 lkFkRtX64Mat.flat.f70 rfl
    lkFkRtX64_h70 lkFkRtX64_c70 lkFkRtX64_b70 (by t_kernel_rfl)

theorem lkFkRtX64_cm86 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext86 [] 0
      [lkFkRtX64Mat.fn.f86] [lkFkRtX64_h86] =
    .ok (lkFkRtX64_c86, [(lkFkRtX64Mat.fn.f86.name, lkFkRtX64_b86)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext86 [] 0
    lkFkRtX64Mat.fn.f86 lkFkRtX64Mat.flat.f86 rfl
    lkFkRtX64_h86 lkFkRtX64_c86 lkFkRtX64_b86 (by t_kernel_rfl)

theorem lkFkRtX64_cm102 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext102 [] 0
      [lkFkRtX64Mat.fn.f102] [lkFkRtX64_h102] =
    .ok (lkFkRtX64_c102, [(lkFkRtX64Mat.fn.f102.name, lkFkRtX64_b102)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext102 [] 0
    lkFkRtX64Mat.fn.f102 lkFkRtX64Mat.flat.f102 rfl
    lkFkRtX64_h102 lkFkRtX64_c102 lkFkRtX64_b102 (by t_kernel_rfl)

theorem lkFkRtX64_cm118 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext118 [] 0
      [lkFkRtX64Mat.fn.f118] [lkFkRtX64_h118] =
    .ok (lkFkRtX64_c118, [(lkFkRtX64Mat.fn.f118.name, lkFkRtX64_b118)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext118 [] 0
    lkFkRtX64Mat.fn.f118 lkFkRtX64Mat.flat.f118 rfl
    lkFkRtX64_h118 lkFkRtX64_c118 lkFkRtX64_b118 (by t_kernel_rfl)

theorem lkFkRtX64_cm134 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext134 [] 0
      [lkFkRtX64Mat.fn.f134] [lkFkRtX64_h134] =
    .ok (lkFkRtX64_c134, [(lkFkRtX64Mat.fn.f134.name, lkFkRtX64_b134)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext134 [] 0
    lkFkRtX64Mat.fn.f134 lkFkRtX64Mat.flat.f134 rfl
    lkFkRtX64_h134 lkFkRtX64_c134 lkFkRtX64_b134 (by t_kernel_rfl)

theorem lkFkRtX64_cm150 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext150 [] 0
      [lkFkRtX64Mat.fn.f150] [lkFkRtX64_h150] =
    .ok (lkFkRtX64_c150, [(lkFkRtX64Mat.fn.f150.name, lkFkRtX64_b150)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext150 [] 0
    lkFkRtX64Mat.fn.f150 lkFkRtX64Mat.flat.f150 rfl
    lkFkRtX64_h150 lkFkRtX64_c150 lkFkRtX64_b150 (by t_kernel_rfl)

theorem lkFkRtX64_cm166 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext166 [] 0
      [lkFkRtX64Mat.fn.f166] [lkFkRtX64_h166] =
    .ok (lkFkRtX64_c166, [(lkFkRtX64Mat.fn.f166.name, lkFkRtX64_b166)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext166 [] 0
    lkFkRtX64Mat.fn.f166 lkFkRtX64Mat.flat.f166 rfl
    lkFkRtX64_h166 lkFkRtX64_c166 lkFkRtX64_b166 (by t_kernel_rfl)

theorem lkFkRtX64_cm182 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext182 [] 0
      [lkFkRtX64Mat.fn.f182] [lkFkRtX64_h182] =
    .ok (lkFkRtX64_c182, [(lkFkRtX64Mat.fn.f182.name, lkFkRtX64_b182)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext182 [] 0
    lkFkRtX64Mat.fn.f182 lkFkRtX64Mat.flat.f182 rfl
    lkFkRtX64_h182 lkFkRtX64_c182 lkFkRtX64_b182 (by t_kernel_rfl)

theorem lkFkRtX64_cm198 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext198 [] 0
      [lkFkRtX64Mat.fn.f198] [lkFkRtX64_h198] =
    .ok (lkFkRtX64_c198, [(lkFkRtX64Mat.fn.f198.name, lkFkRtX64_b198)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext198 [] 0
    lkFkRtX64Mat.fn.f198 lkFkRtX64Mat.flat.f198 rfl
    lkFkRtX64_h198 lkFkRtX64_c198 lkFkRtX64_b198 (by t_kernel_rfl)

theorem lkFkRtX64_cm214 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext214 [] 0
      [lkFkRtX64Mat.fn.f214] [lkFkRtX64_h214] =
    .ok (lkFkRtX64_c214, [(lkFkRtX64Mat.fn.f214.name, lkFkRtX64_b214)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext214 [] 0
    lkFkRtX64Mat.fn.f214 lkFkRtX64Mat.flat.f214 rfl
    lkFkRtX64_h214 lkFkRtX64_c214 lkFkRtX64_b214 (by t_kernel_rfl)

theorem lkFkRtX64_cm230 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext230 [] 0
      [lkFkRtX64Mat.fn.f230] [lkFkRtX64_h230] =
    .ok (lkFkRtX64_c230, [(lkFkRtX64Mat.fn.f230.name, lkFkRtX64_b230)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext230 [] 0
    lkFkRtX64Mat.fn.f230 lkFkRtX64Mat.flat.f230 rfl
    lkFkRtX64_h230 lkFkRtX64_c230 lkFkRtX64_b230 (by t_kernel_rfl)

theorem lkFkRtX64_cm246 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext246 [] 0
      [lkFkRtX64Mat.fn.f246] [lkFkRtX64_h246] =
    .ok (lkFkRtX64_c246, [(lkFkRtX64Mat.fn.f246.name, lkFkRtX64_b246)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext246 [] 0
    lkFkRtX64Mat.fn.f246 lkFkRtX64Mat.flat.f246 rfl
    lkFkRtX64_h246 lkFkRtX64_c246 lkFkRtX64_b246 (by t_kernel_rfl)

theorem lkFkRtX64_cm262 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext262 [] 0
      [lkFkRtX64Mat.fn.f262] [lkFkRtX64_h262] =
    .ok (lkFkRtX64_c262, [(lkFkRtX64Mat.fn.f262.name, lkFkRtX64_b262)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext262 [] 0
    lkFkRtX64Mat.fn.f262 lkFkRtX64Mat.flat.f262 rfl
    lkFkRtX64_h262 lkFkRtX64_c262 lkFkRtX64_b262 (by t_kernel_rfl)

theorem lkFkRtX64_cm278 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext278 [] 0
      [lkFkRtX64Mat.fn.f278] [lkFkRtX64_h278] =
    .ok (lkFkRtX64_c278, [(lkFkRtX64Mat.fn.f278.name, lkFkRtX64_b278)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext278 [] 0
    lkFkRtX64Mat.fn.f278 lkFkRtX64Mat.flat.f278 rfl
    lkFkRtX64_h278 lkFkRtX64_c278 lkFkRtX64_b278 (by t_kernel_rfl)

theorem lkFkRtX64_cm294 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext294 [] 0
      [lkFkRtX64Mat.fn.f294] [lkFkRtX64_h294] =
    .ok (lkFkRtX64_c294, [(lkFkRtX64Mat.fn.f294.name, lkFkRtX64_b294)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext294 [] 0
    lkFkRtX64Mat.fn.f294 lkFkRtX64Mat.flat.f294 rfl
    lkFkRtX64_h294 lkFkRtX64_c294 lkFkRtX64_b294 (by t_kernel_rfl)

theorem lkFkRtX64_cm310 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext310 [] 0
      [lkFkRtX64Mat.fn.f310] [lkFkRtX64_h310] =
    .ok (lkFkRtX64_c310, [(lkFkRtX64Mat.fn.f310.name, lkFkRtX64_b310)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext310 [] 0
    lkFkRtX64Mat.fn.f310 lkFkRtX64Mat.flat.f310 rfl
    lkFkRtX64_h310 lkFkRtX64_c310 lkFkRtX64_b310 (by t_kernel_rfl)

theorem lkFkRtX64_cm326 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext326 [] 0
      [lkFkRtX64Mat.fn.f326] [lkFkRtX64_h326] =
    .ok (lkFkRtX64_c326, [(lkFkRtX64Mat.fn.f326.name, lkFkRtX64_b326)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext326 [] 0
    lkFkRtX64Mat.fn.f326 lkFkRtX64Mat.flat.f326 rfl
    lkFkRtX64_h326 lkFkRtX64_c326 lkFkRtX64_b326 (by t_kernel_rfl)

theorem lkFkRtX64_cm342 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext342 [] 0
      [lkFkRtX64Mat.fn.f342] [lkFkRtX64_h342] =
    .ok (lkFkRtX64_c342, [(lkFkRtX64Mat.fn.f342.name, lkFkRtX64_b342)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext342 [] 0
    lkFkRtX64Mat.fn.f342 lkFkRtX64Mat.flat.f342 rfl
    lkFkRtX64_h342 lkFkRtX64_c342 lkFkRtX64_b342 (by t_kernel_rfl)

theorem lkFkRtX64_cm358 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext358 [] 0
      [lkFkRtX64Mat.fn.f358] [lkFkRtX64_h358] =
    .ok (lkFkRtX64_c358, [(lkFkRtX64Mat.fn.f358.name, lkFkRtX64_b358)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext358 [] 0
    lkFkRtX64Mat.fn.f358 lkFkRtX64Mat.flat.f358 rfl
    lkFkRtX64_h358 lkFkRtX64_c358 lkFkRtX64_b358 (by t_kernel_rfl)

theorem lkFkRtX64_cm374 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext374 [] 0
      [lkFkRtX64Mat.fn.f374] [lkFkRtX64_h374] =
    .ok (lkFkRtX64_c374, [(lkFkRtX64Mat.fn.f374.name, lkFkRtX64_b374)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext374 [] 0
    lkFkRtX64Mat.fn.f374 lkFkRtX64Mat.flat.f374 rfl
    lkFkRtX64_h374 lkFkRtX64_c374 lkFkRtX64_b374 (by t_kernel_rfl)

theorem lkFkRtX64_cm390 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext390 [] 0
      [lkFkRtX64Mat.fn.f390] [lkFkRtX64_h390] =
    .ok (lkFkRtX64_c390, [(lkFkRtX64Mat.fn.f390.name, lkFkRtX64_b390)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext390 [] 0
    lkFkRtX64Mat.fn.f390 lkFkRtX64Mat.flat.f390 rfl
    lkFkRtX64_h390 lkFkRtX64_c390 lkFkRtX64_b390 (by t_kernel_rfl)

theorem lkFkRtX64_cm406 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext406 [] 0
      [lkFkRtX64Mat.fn.f406] [lkFkRtX64_h406] =
    .ok (lkFkRtX64_c406, [(lkFkRtX64Mat.fn.f406.name, lkFkRtX64_b406)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext406 [] 0
    lkFkRtX64Mat.fn.f406 lkFkRtX64Mat.flat.f406 rfl
    lkFkRtX64_h406 lkFkRtX64_c406 lkFkRtX64_b406 (by t_kernel_rfl)

theorem lkFkRtX64_cm422 :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext422 [] 0
      [lkFkRtX64Mat.fn.f422] [lkFkRtX64_h422] =
    .ok (lkFkRtX64_c422, [(lkFkRtX64Mat.fn.f422.name, lkFkRtX64_b422)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkRtX64Ctx lkFkRtX64Isa 8 lkFkRtX64_ext422 [] 0
    lkFkRtX64Mat.fn.f422 lkFkRtX64Mat.flat.f422 rfl
    lkFkRtX64_h422 lkFkRtX64_c422 lkFkRtX64_b422 (by t_kernel_rfl)

end LeanQbeTest.T.Lk3cFullKernelX64RtS6
