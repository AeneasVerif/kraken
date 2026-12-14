/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbeTest.T.Lk3cFullKernelX64AdPlan
import LeanQbe.T.Examples.LeanKernel.FullKernelElf

/-! X64 `Ad` kernel-check shard `5/10` (`18` fns). -/

set_option autoImplicit false

public section

namespace LeanQbeTest.T.Lk3cFullKernelX64AdS5

open LeanQbe.T LeanQbe.T.Amd64 LeanQbe.T.Examples.LeanKernel.FullKernelElf
open LeanQbeTest.T.Lk3cFullKernelX64AdPlan

theorem lkFkAdX64_cm5 :
    compileModuleGenDirectAux lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext5 [] 0
      [lkFkAdX64Mat.fn.f5] [lkFkAdX64_h5] =
    .ok (lkFkAdX64_c5, [(lkFkAdX64Mat.fn.f5.name, lkFkAdX64_b5)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext5 [] 0
    lkFkAdX64Mat.fn.f5 lkFkAdX64Mat.flat.f5 rfl
    lkFkAdX64_h5 lkFkAdX64_c5 lkFkAdX64_b5 (by t_kernel_rfl)

theorem lkFkAdX64_cm13 :
    compileModuleGenDirectAux lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext13 [] 0
      [lkFkAdX64Mat.fn.f13] [lkFkAdX64_h13] =
    .ok (lkFkAdX64_c13, [(lkFkAdX64Mat.fn.f13.name, lkFkAdX64_b13)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext13 [] 0
    lkFkAdX64Mat.fn.f13 lkFkAdX64Mat.flat.f13 rfl
    lkFkAdX64_h13 lkFkAdX64_c13 lkFkAdX64_b13 (by t_kernel_rfl)

theorem lkFkAdX64_cm21 :
    compileModuleGenDirectAux lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext21 [] 0
      [lkFkAdX64Mat.fn.f21] [lkFkAdX64_h21] =
    .ok (lkFkAdX64_c21, [(lkFkAdX64Mat.fn.f21.name, lkFkAdX64_b21)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext21 [] 0
    lkFkAdX64Mat.fn.f21 lkFkAdX64Mat.flat.f21 rfl
    lkFkAdX64_h21 lkFkAdX64_c21 lkFkAdX64_b21 (by t_kernel_rfl)

theorem lkFkAdX64_cm29 :
    compileModuleGenDirectAux lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext29 [] 0
      [lkFkAdX64Mat.fn.f29] [lkFkAdX64_h29] =
    .ok (lkFkAdX64_c29, [(lkFkAdX64Mat.fn.f29.name, lkFkAdX64_b29)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext29 [] 0
    lkFkAdX64Mat.fn.f29 lkFkAdX64Mat.flat.f29 rfl
    lkFkAdX64_h29 lkFkAdX64_c29 lkFkAdX64_b29 (by t_kernel_rfl)

theorem lkFkAdX64_cm37 :
    compileModuleGenDirectAux lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext37 [] 0
      [lkFkAdX64Mat.fn.f37] [lkFkAdX64_h37] =
    .ok (lkFkAdX64_c37, [(lkFkAdX64Mat.fn.f37.name, lkFkAdX64_b37)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext37 [] 0
    lkFkAdX64Mat.fn.f37 lkFkAdX64Mat.flat.f37 rfl
    lkFkAdX64_h37 lkFkAdX64_c37 lkFkAdX64_b37 (by t_kernel_rfl)

theorem lkFkAdX64_cm45 :
    compileModuleGenDirectAux lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext45 [] 0
      [lkFkAdX64Mat.fn.f45] [lkFkAdX64_h45] =
    .ok (lkFkAdX64_c45, [(lkFkAdX64Mat.fn.f45.name, lkFkAdX64_b45)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext45 [] 0
    lkFkAdX64Mat.fn.f45 lkFkAdX64Mat.flat.f45 rfl
    lkFkAdX64_h45 lkFkAdX64_c45 lkFkAdX64_b45 (by t_kernel_rfl)

theorem lkFkAdX64_cm53 :
    compileModuleGenDirectAux lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext53 [] 0
      [lkFkAdX64Mat.fn.f53] [lkFkAdX64_h53] =
    .ok (lkFkAdX64_c53, [(lkFkAdX64Mat.fn.f53.name, lkFkAdX64_b53)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext53 [] 0
    lkFkAdX64Mat.fn.f53 lkFkAdX64Mat.flat.f53 rfl
    lkFkAdX64_h53 lkFkAdX64_c53 lkFkAdX64_b53 (by t_kernel_rfl)

theorem lkFkAdX64_cm61 :
    compileModuleGenDirectAux lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext61 [] 0
      [lkFkAdX64Mat.fn.f61] [lkFkAdX64_h61] =
    .ok (lkFkAdX64_c61, [(lkFkAdX64Mat.fn.f61.name, lkFkAdX64_b61)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext61 [] 0
    lkFkAdX64Mat.fn.f61 lkFkAdX64Mat.flat.f61 rfl
    lkFkAdX64_h61 lkFkAdX64_c61 lkFkAdX64_b61 (by t_kernel_rfl)

theorem lkFkAdX64_cm69 :
    compileModuleGenDirectAux lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext69 [] 0
      [lkFkAdX64Mat.fn.f69] [lkFkAdX64_h69] =
    .ok (lkFkAdX64_c69, [(lkFkAdX64Mat.fn.f69.name, lkFkAdX64_b69)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext69 [] 0
    lkFkAdX64Mat.fn.f69 lkFkAdX64Mat.flat.f69 rfl
    lkFkAdX64_h69 lkFkAdX64_c69 lkFkAdX64_b69 (by t_kernel_rfl)

theorem lkFkAdX64_cm77 :
    compileModuleGenDirectAux lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext77 [] 0
      [lkFkAdX64Mat.fn.f77] [lkFkAdX64_h77] =
    .ok (lkFkAdX64_c77, [(lkFkAdX64Mat.fn.f77.name, lkFkAdX64_b77)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext77 [] 0
    lkFkAdX64Mat.fn.f77 lkFkAdX64Mat.flat.f77 rfl
    lkFkAdX64_h77 lkFkAdX64_c77 lkFkAdX64_b77 (by t_kernel_rfl)

theorem lkFkAdX64_cm85 :
    compileModuleGenDirectAux lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext85 [] 0
      [lkFkAdX64Mat.fn.f85] [lkFkAdX64_h85] =
    .ok (lkFkAdX64_c85, [(lkFkAdX64Mat.fn.f85.name, lkFkAdX64_b85)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext85 [] 0
    lkFkAdX64Mat.fn.f85 lkFkAdX64Mat.flat.f85 rfl
    lkFkAdX64_h85 lkFkAdX64_c85 lkFkAdX64_b85 (by t_kernel_rfl)

theorem lkFkAdX64_cm93 :
    compileModuleGenDirectAux lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext93 [] 0
      [lkFkAdX64Mat.fn.f93] [lkFkAdX64_h93] =
    .ok (lkFkAdX64_c93, [(lkFkAdX64Mat.fn.f93.name, lkFkAdX64_b93)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext93 [] 0
    lkFkAdX64Mat.fn.f93 lkFkAdX64Mat.flat.f93 rfl
    lkFkAdX64_h93 lkFkAdX64_c93 lkFkAdX64_b93 (by t_kernel_rfl)

theorem lkFkAdX64_cm101 :
    compileModuleGenDirectAux lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext101 [] 0
      [lkFkAdX64Mat.fn.f101] [lkFkAdX64_h101] =
    .ok (lkFkAdX64_c101, [(lkFkAdX64Mat.fn.f101.name, lkFkAdX64_b101)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext101 [] 0
    lkFkAdX64Mat.fn.f101 lkFkAdX64Mat.flat.f101 rfl
    lkFkAdX64_h101 lkFkAdX64_c101 lkFkAdX64_b101 (by t_kernel_rfl)

theorem lkFkAdX64_cm109 :
    compileModuleGenDirectAux lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext109 [] 0
      [lkFkAdX64Mat.fn.f109] [lkFkAdX64_h109] =
    .ok (lkFkAdX64_c109, [(lkFkAdX64Mat.fn.f109.name, lkFkAdX64_b109)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext109 [] 0
    lkFkAdX64Mat.fn.f109 lkFkAdX64Mat.flat.f109 rfl
    lkFkAdX64_h109 lkFkAdX64_c109 lkFkAdX64_b109 (by t_kernel_rfl)

theorem lkFkAdX64_cm117 :
    compileModuleGenDirectAux lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext117 [] 0
      [lkFkAdX64Mat.fn.f117] [lkFkAdX64_h117] =
    .ok (lkFkAdX64_c117, [(lkFkAdX64Mat.fn.f117.name, lkFkAdX64_b117)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext117 [] 0
    lkFkAdX64Mat.fn.f117 lkFkAdX64Mat.flat.f117 rfl
    lkFkAdX64_h117 lkFkAdX64_c117 lkFkAdX64_b117 (by t_kernel_rfl)

theorem lkFkAdX64_cm125 :
    compileModuleGenDirectAux lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext125 [] 0
      [lkFkAdX64Mat.fn.f125] [lkFkAdX64_h125] =
    .ok (lkFkAdX64_c125, [(lkFkAdX64Mat.fn.f125.name, lkFkAdX64_b125)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext125 [] 0
    lkFkAdX64Mat.fn.f125 lkFkAdX64Mat.flat.f125 rfl
    lkFkAdX64_h125 lkFkAdX64_c125 lkFkAdX64_b125 (by t_kernel_rfl)

theorem lkFkAdX64_cm133 :
    compileModuleGenDirectAux lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext133 [] 0
      [lkFkAdX64Mat.fn.f133] [lkFkAdX64_h133] =
    .ok (lkFkAdX64_c133, [(lkFkAdX64Mat.fn.f133.name, lkFkAdX64_b133)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext133 [] 0
    lkFkAdX64Mat.fn.f133 lkFkAdX64Mat.flat.f133 rfl
    lkFkAdX64_h133 lkFkAdX64_c133 lkFkAdX64_b133 (by t_kernel_rfl)

theorem lkFkAdX64_cm141 :
    compileModuleGenDirectAux lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext141 [] 0
      [lkFkAdX64Mat.fn.f141] [lkFkAdX64_h141] =
    .ok (lkFkAdX64_c141, [(lkFkAdX64Mat.fn.f141.name, lkFkAdX64_b141)]) :=
  compileModuleGenDirectAux_one_of_flat_eq lkFkAdX64Ctx lkFkAdX64Isa 8 lkFkAdX64_ext141 [] 0
    lkFkAdX64Mat.fn.f141 lkFkAdX64Mat.flat.f141 rfl
    lkFkAdX64_h141 lkFkAdX64_c141 lkFkAdX64_b141 (by t_kernel_rfl)

end LeanQbeTest.T.Lk3cFullKernelX64AdS5
