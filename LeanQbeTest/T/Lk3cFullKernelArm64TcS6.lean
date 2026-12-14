/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbeTest.T.Lk3cFullKernelArm64TcPlan
import LeanQbe.T.MainCertSccElab
import LeanQbe.T.FlatLemmas

/-! Arm64 full-kernel `TypeChecker` shard `6/8` (`12` fns). -/

set_option autoImplicit false

public section

namespace LeanQbeTest.T.Lk3cFullKernelArm64TcS6

open LeanQbe.T LeanQbe.T.Arm64 LeanQbeTest.T.Lk3cFullKernelArm64TcPlan

theorem lkFkTcArm64_f6_cm :
    compileModuleTablesAux armIsa armLegalTarget 0 lkFkTcArm64_c6_ext [] 0 []
      lkFkTcArm64_f6_fns lkFkTcArm64_f6_hints =
    .ok (lkFkTcArm64_f6_code, lkFkTcArm64_f6_bnds) :=
  compileModuleTablesAux_of_flat_eq (ffs := lkFkTcArm64_f6_flat) rfl
    (by t_kernel_rfl)

theorem lkFkTcArm64_f14_cm :
    compileModuleTablesAux armIsa armLegalTarget 0 lkFkTcArm64_c14_ext [] 0 []
      lkFkTcArm64_f14_fns lkFkTcArm64_f14_hints =
    .ok (lkFkTcArm64_f14_code, lkFkTcArm64_f14_bnds) :=
  compileModuleTablesAux_of_flat_eq (ffs := lkFkTcArm64_f14_flat) rfl
    (by t_kernel_rfl)

theorem lkFkTcArm64_f22_cm :
    compileModuleTablesAux armIsa armLegalTarget 0 lkFkTcArm64_c22_ext [] 0 []
      lkFkTcArm64_f22_fns lkFkTcArm64_f22_hints =
    .ok (lkFkTcArm64_f22_code, lkFkTcArm64_f22_bnds) :=
  compileModuleTablesAux_of_flat_eq (ffs := lkFkTcArm64_f22_flat) rfl
    (by t_kernel_rfl)

theorem lkFkTcArm64_f30_cm :
    compileModuleTablesAux armIsa armLegalTarget 0 lkFkTcArm64_c30_ext [] 0 []
      lkFkTcArm64_f30_fns lkFkTcArm64_f30_hints =
    .ok (lkFkTcArm64_f30_code, lkFkTcArm64_f30_bnds) :=
  compileModuleTablesAux_of_flat_eq (ffs := lkFkTcArm64_f30_flat) rfl
    (by t_kernel_rfl)

theorem lkFkTcArm64_f38_cm :
    compileModuleTablesAux armIsa armLegalTarget 0 lkFkTcArm64_c38_ext [] 0 []
      lkFkTcArm64_f38_fns lkFkTcArm64_f38_hints =
    .ok (lkFkTcArm64_f38_code, lkFkTcArm64_f38_bnds) :=
  compileModuleTablesAux_of_flat_eq (ffs := lkFkTcArm64_f38_flat) rfl
    (by t_kernel_rfl)

theorem lkFkTcArm64_f46_cm :
    compileModuleBudgetRecTablesAuxSupp armIsa armLegalTarget 0
      lkFkTcArm64_c39_recSigs lkFkTcArm64_c39_ext [] 0 []
      lkFkTcArm64_f46_fns lkFkTcArm64_f46_hints = .ok lkFkTcArm64_f46_code :=
  compileModuleBudgetRecTablesAuxSupp_of_flat_eq
    (fbfs := [⟨lkFkTcArm64Mat.flat.f46, lkFkTcArm64_f46_mf, lkFkTcArm64_f46_me⟩])
    rfl (by t_kernel_rfl)

theorem lkFkTcArm64_f54_cm :
    compileModuleBudgetRecTablesAuxSupp armIsa armLegalTarget 0
      lkFkTcArm64_c39_recSigs lkFkTcArm64_c39_ext [] 0 []
      lkFkTcArm64_f54_fns lkFkTcArm64_f54_hints = .ok lkFkTcArm64_f54_code :=
  compileModuleBudgetRecTablesAuxSupp_of_flat_eq
    (fbfs := [⟨lkFkTcArm64Mat.flat.f54, lkFkTcArm64_f54_mf, lkFkTcArm64_f54_me⟩])
    rfl (by t_kernel_rfl)

theorem lkFkTcArm64_f62_cm :
    compileModuleBudgetRecTablesAuxSupp armIsa armLegalTarget 0
      lkFkTcArm64_c39_recSigs lkFkTcArm64_c39_ext [] 0 []
      lkFkTcArm64_f62_fns lkFkTcArm64_f62_hints = .ok lkFkTcArm64_f62_code :=
  compileModuleBudgetRecTablesAuxSupp_of_flat_eq
    (fbfs := [⟨lkFkTcArm64Mat.flat.f62, lkFkTcArm64_f62_mf, lkFkTcArm64_f62_me⟩])
    rfl (by t_kernel_rfl)

theorem lkFkTcArm64_f70_cm :
    compileModuleBudgetRecTablesAuxSupp armIsa armLegalTarget 0
      lkFkTcArm64_c39_recSigs lkFkTcArm64_c39_ext [] 0 []
      lkFkTcArm64_f70_fns lkFkTcArm64_f70_hints = .ok lkFkTcArm64_f70_code :=
  compileModuleBudgetRecTablesAuxSupp_of_flat_eq
    (fbfs := [⟨lkFkTcArm64Mat.flat.f70, lkFkTcArm64_f70_mf, lkFkTcArm64_f70_me⟩])
    rfl (by t_kernel_rfl)

theorem lkFkTcArm64_f78_cm :
    compileModuleBudgetRecTablesAuxSupp armIsa armLegalTarget 0
      lkFkTcArm64_c39_recSigs lkFkTcArm64_c39_ext [] 0 []
      lkFkTcArm64_f78_fns lkFkTcArm64_f78_hints = .ok lkFkTcArm64_f78_code :=
  compileModuleBudgetRecTablesAuxSupp_of_flat_eq
    (fbfs := [⟨lkFkTcArm64Mat.flat.f78, lkFkTcArm64_f78_mf, lkFkTcArm64_f78_me⟩])
    rfl (by t_kernel_rfl)

theorem lkFkTcArm64_f86_cm :
    compileModuleBudgetRecTablesAuxSupp armIsa armLegalTarget 0
      lkFkTcArm64_c39_recSigs lkFkTcArm64_c39_ext [] 0 []
      lkFkTcArm64_f86_fns lkFkTcArm64_f86_hints = .ok lkFkTcArm64_f86_code :=
  compileModuleBudgetRecTablesAuxSupp_of_flat_eq
    (fbfs := [⟨lkFkTcArm64Mat.flat.f86, lkFkTcArm64_f86_mf, lkFkTcArm64_f86_me⟩])
    rfl (by t_kernel_rfl)

theorem lkFkTcArm64_f94_cm :
    compileModuleTablesAux armIsa armLegalTarget 0 lkFkTcArm64_c41_ext [] 0 []
      lkFkTcArm64_f94_fns lkFkTcArm64_f94_hints =
    .ok (lkFkTcArm64_f94_code, lkFkTcArm64_f94_bnds) :=
  compileModuleTablesAux_of_flat_eq (ffs := lkFkTcArm64_f94_flat) rfl
    (by t_kernel_rfl)

end LeanQbeTest.T.Lk3cFullKernelArm64TcS6
