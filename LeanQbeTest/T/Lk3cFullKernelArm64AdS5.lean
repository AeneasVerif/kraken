/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbeTest.T.Lk3cFullKernelArm64AdPlan
import LeanQbe.T.Examples.LeanKernel.FullKernelElf

/-! Arm64 `Ad` kernel-check shard `5/10` (`18` fns). -/

set_option autoImplicit false

public section

namespace LeanQbeTest.T.Lk3cFullKernelArm64AdS5

open LeanQbe.T LeanQbe.T.Arm64 LeanQbe.T.Examples.LeanKernel.FullKernelElf
open LeanQbeTest.T.Lk3cFullKernelArm64AdPlan

theorem lkFkAdArm64_cm5 :
    compileModuleGenDirectAux lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext5 [] 0
      [lkFkAdArm64Mat.fn.f5] [lkFkAdArm64_h5] =
    .ok (lkFkAdArm64_c5, [(lkFkAdArm64Mat.fn.f5.name, lkFkAdArm64_b5)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext5 [] 0
    lkFkAdArm64Mat.fn.f5 lkFkAdArm64Mat.flat.f5 rfl
    lkFkAdArm64_h5 lkFkAdArm64_c5 lkFkAdArm64_b5 (by t_kernel_rfl)

theorem lkFkAdArm64_cm13 :
    compileModuleGenDirectAux lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext13 [] 0
      [lkFkAdArm64Mat.fn.f13] [lkFkAdArm64_h13] =
    .ok (lkFkAdArm64_c13, [(lkFkAdArm64Mat.fn.f13.name, lkFkAdArm64_b13)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext13 [] 0
    lkFkAdArm64Mat.fn.f13 lkFkAdArm64Mat.flat.f13 rfl
    lkFkAdArm64_h13 lkFkAdArm64_c13 lkFkAdArm64_b13 (by t_kernel_rfl)

theorem lkFkAdArm64_cm21 :
    compileModuleGenDirectAux lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext21 [] 0
      [lkFkAdArm64Mat.fn.f21] [lkFkAdArm64_h21] =
    .ok (lkFkAdArm64_c21, [(lkFkAdArm64Mat.fn.f21.name, lkFkAdArm64_b21)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext21 [] 0
    lkFkAdArm64Mat.fn.f21 lkFkAdArm64Mat.flat.f21 rfl
    lkFkAdArm64_h21 lkFkAdArm64_c21 lkFkAdArm64_b21 (by t_kernel_rfl)

theorem lkFkAdArm64_cm29 :
    compileModuleGenDirectAux lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext29 [] 0
      [lkFkAdArm64Mat.fn.f29] [lkFkAdArm64_h29] =
    .ok (lkFkAdArm64_c29, [(lkFkAdArm64Mat.fn.f29.name, lkFkAdArm64_b29)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext29 [] 0
    lkFkAdArm64Mat.fn.f29 lkFkAdArm64Mat.flat.f29 rfl
    lkFkAdArm64_h29 lkFkAdArm64_c29 lkFkAdArm64_b29 (by t_kernel_rfl)

theorem lkFkAdArm64_cm37 :
    compileModuleGenDirectAux lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext37 [] 0
      [lkFkAdArm64Mat.fn.f37] [lkFkAdArm64_h37] =
    .ok (lkFkAdArm64_c37, [(lkFkAdArm64Mat.fn.f37.name, lkFkAdArm64_b37)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext37 [] 0
    lkFkAdArm64Mat.fn.f37 lkFkAdArm64Mat.flat.f37 rfl
    lkFkAdArm64_h37 lkFkAdArm64_c37 lkFkAdArm64_b37 (by t_kernel_rfl)

theorem lkFkAdArm64_cm45 :
    compileModuleGenDirectAux lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext45 [] 0
      [lkFkAdArm64Mat.fn.f45] [lkFkAdArm64_h45] =
    .ok (lkFkAdArm64_c45, [(lkFkAdArm64Mat.fn.f45.name, lkFkAdArm64_b45)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext45 [] 0
    lkFkAdArm64Mat.fn.f45 lkFkAdArm64Mat.flat.f45 rfl
    lkFkAdArm64_h45 lkFkAdArm64_c45 lkFkAdArm64_b45 (by t_kernel_rfl)

theorem lkFkAdArm64_cm53 :
    compileModuleGenDirectAux lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext53 [] 0
      [lkFkAdArm64Mat.fn.f53] [lkFkAdArm64_h53] =
    .ok (lkFkAdArm64_c53, [(lkFkAdArm64Mat.fn.f53.name, lkFkAdArm64_b53)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext53 [] 0
    lkFkAdArm64Mat.fn.f53 lkFkAdArm64Mat.flat.f53 rfl
    lkFkAdArm64_h53 lkFkAdArm64_c53 lkFkAdArm64_b53 (by t_kernel_rfl)

theorem lkFkAdArm64_cm61 :
    compileModuleGenDirectAux lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext61 [] 0
      [lkFkAdArm64Mat.fn.f61] [lkFkAdArm64_h61] =
    .ok (lkFkAdArm64_c61, [(lkFkAdArm64Mat.fn.f61.name, lkFkAdArm64_b61)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext61 [] 0
    lkFkAdArm64Mat.fn.f61 lkFkAdArm64Mat.flat.f61 rfl
    lkFkAdArm64_h61 lkFkAdArm64_c61 lkFkAdArm64_b61 (by t_kernel_rfl)

theorem lkFkAdArm64_cm69 :
    compileModuleGenDirectAux lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext69 [] 0
      [lkFkAdArm64Mat.fn.f69] [lkFkAdArm64_h69] =
    .ok (lkFkAdArm64_c69, [(lkFkAdArm64Mat.fn.f69.name, lkFkAdArm64_b69)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext69 [] 0
    lkFkAdArm64Mat.fn.f69 lkFkAdArm64Mat.flat.f69 rfl
    lkFkAdArm64_h69 lkFkAdArm64_c69 lkFkAdArm64_b69 (by t_kernel_rfl)

theorem lkFkAdArm64_cm77 :
    compileModuleGenDirectAux lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext77 [] 0
      [lkFkAdArm64Mat.fn.f77] [lkFkAdArm64_h77] =
    .ok (lkFkAdArm64_c77, [(lkFkAdArm64Mat.fn.f77.name, lkFkAdArm64_b77)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext77 [] 0
    lkFkAdArm64Mat.fn.f77 lkFkAdArm64Mat.flat.f77 rfl
    lkFkAdArm64_h77 lkFkAdArm64_c77 lkFkAdArm64_b77 (by t_kernel_rfl)

theorem lkFkAdArm64_cm85 :
    compileModuleGenDirectAux lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext85 [] 0
      [lkFkAdArm64Mat.fn.f85] [lkFkAdArm64_h85] =
    .ok (lkFkAdArm64_c85, [(lkFkAdArm64Mat.fn.f85.name, lkFkAdArm64_b85)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext85 [] 0
    lkFkAdArm64Mat.fn.f85 lkFkAdArm64Mat.flat.f85 rfl
    lkFkAdArm64_h85 lkFkAdArm64_c85 lkFkAdArm64_b85 (by t_kernel_rfl)

theorem lkFkAdArm64_cm93 :
    compileModuleGenDirectAux lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext93 [] 0
      [lkFkAdArm64Mat.fn.f93] [lkFkAdArm64_h93] =
    .ok (lkFkAdArm64_c93, [(lkFkAdArm64Mat.fn.f93.name, lkFkAdArm64_b93)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext93 [] 0
    lkFkAdArm64Mat.fn.f93 lkFkAdArm64Mat.flat.f93 rfl
    lkFkAdArm64_h93 lkFkAdArm64_c93 lkFkAdArm64_b93 (by t_kernel_rfl)

theorem lkFkAdArm64_cm101 :
    compileModuleGenDirectAux lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext101 [] 0
      [lkFkAdArm64Mat.fn.f101] [lkFkAdArm64_h101] =
    .ok (lkFkAdArm64_c101, [(lkFkAdArm64Mat.fn.f101.name, lkFkAdArm64_b101)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext101 [] 0
    lkFkAdArm64Mat.fn.f101 lkFkAdArm64Mat.flat.f101 rfl
    lkFkAdArm64_h101 lkFkAdArm64_c101 lkFkAdArm64_b101 (by t_kernel_rfl)

theorem lkFkAdArm64_cm109 :
    compileModuleGenDirectAux lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext109 [] 0
      [lkFkAdArm64Mat.fn.f109] [lkFkAdArm64_h109] =
    .ok (lkFkAdArm64_c109, [(lkFkAdArm64Mat.fn.f109.name, lkFkAdArm64_b109)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext109 [] 0
    lkFkAdArm64Mat.fn.f109 lkFkAdArm64Mat.flat.f109 rfl
    lkFkAdArm64_h109 lkFkAdArm64_c109 lkFkAdArm64_b109 (by t_kernel_rfl)

theorem lkFkAdArm64_cm117 :
    compileModuleGenDirectAux lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext117 [] 0
      [lkFkAdArm64Mat.fn.f117] [lkFkAdArm64_h117] =
    .ok (lkFkAdArm64_c117, [(lkFkAdArm64Mat.fn.f117.name, lkFkAdArm64_b117)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext117 [] 0
    lkFkAdArm64Mat.fn.f117 lkFkAdArm64Mat.flat.f117 rfl
    lkFkAdArm64_h117 lkFkAdArm64_c117 lkFkAdArm64_b117 (by t_kernel_rfl)

theorem lkFkAdArm64_cm125 :
    compileModuleGenDirectAux lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext125 [] 0
      [lkFkAdArm64Mat.fn.f125] [lkFkAdArm64_h125] =
    .ok (lkFkAdArm64_c125, [(lkFkAdArm64Mat.fn.f125.name, lkFkAdArm64_b125)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext125 [] 0
    lkFkAdArm64Mat.fn.f125 lkFkAdArm64Mat.flat.f125 rfl
    lkFkAdArm64_h125 lkFkAdArm64_c125 lkFkAdArm64_b125 (by t_kernel_rfl)

theorem lkFkAdArm64_cm133 :
    compileModuleGenDirectAux lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext133 [] 0
      [lkFkAdArm64Mat.fn.f133] [lkFkAdArm64_h133] =
    .ok (lkFkAdArm64_c133, [(lkFkAdArm64Mat.fn.f133.name, lkFkAdArm64_b133)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext133 [] 0
    lkFkAdArm64Mat.fn.f133 lkFkAdArm64Mat.flat.f133 rfl
    lkFkAdArm64_h133 lkFkAdArm64_c133 lkFkAdArm64_b133 (by t_kernel_rfl)

theorem lkFkAdArm64_cm141 :
    compileModuleGenDirectAux lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext141 [] 0
      [lkFkAdArm64Mat.fn.f141] [lkFkAdArm64_h141] =
    .ok (lkFkAdArm64_c141, [(lkFkAdArm64Mat.fn.f141.name, lkFkAdArm64_b141)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdArm64Ctx lkFkAdArm64Isa 0 lkFkAdArm64_ext141 [] 0
    lkFkAdArm64Mat.fn.f141 lkFkAdArm64Mat.flat.f141 rfl
    lkFkAdArm64_h141 lkFkAdArm64_c141 lkFkAdArm64_b141 (by t_kernel_rfl)

end LeanQbeTest.T.Lk3cFullKernelArm64AdS5
