/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbeTest.T.Lk3aTypeCheckerArm64Plan
import LeanQbe.T.MainCertSccElab
import LeanQbe.T.FlatLemmas

/-! AAPCS64 AArch64 `TypeChecker` kernel-check shard `6/8` (`12` functions). -/

set_option autoImplicit false

public section

namespace LeanQbeTest.T.Lk3aTypeCheckerArm64S6

open LeanQbe.T LeanQbe.T.Arm64 LeanQbeTest.T.Lk3aTypeCheckerArm64Plan

theorem lkTcArm64_f6_cm :
    compileModuleTablesAux armIsa armLegalTarget 0 lkTcArm64_c6_ext [] 0 []
      lkTcArm64_f6_fns lkTcArm64_f6_hints =
    .ok (lkTcArm64_f6_code, lkTcArm64_f6_bnds) :=
  compileModuleTablesAux_of_flat_eq (ffs := lkTcArm64_f6_flat) rfl
    (by t_kernel_rfl)

theorem lkTcArm64_f14_cm :
    compileModuleTablesAux armIsa armLegalTarget 0 lkTcArm64_c14_ext [] 0 []
      lkTcArm64_f14_fns lkTcArm64_f14_hints =
    .ok (lkTcArm64_f14_code, lkTcArm64_f14_bnds) :=
  compileModuleTablesAux_of_flat_eq (ffs := lkTcArm64_f14_flat) rfl
    (by t_kernel_rfl)

theorem lkTcArm64_f22_cm :
    compileModuleTablesAux armIsa armLegalTarget 0 lkTcArm64_c22_ext [] 0 []
      lkTcArm64_f22_fns lkTcArm64_f22_hints =
    .ok (lkTcArm64_f22_code, lkTcArm64_f22_bnds) :=
  compileModuleTablesAux_of_flat_eq (ffs := lkTcArm64_f22_flat) rfl
    (by t_kernel_rfl)

theorem lkTcArm64_f30_cm :
    compileModuleTablesAux armIsa armLegalTarget 0 lkTcArm64_c30_ext [] 0 []
      lkTcArm64_f30_fns lkTcArm64_f30_hints =
    .ok (lkTcArm64_f30_code, lkTcArm64_f30_bnds) :=
  compileModuleTablesAux_of_flat_eq (ffs := lkTcArm64_f30_flat) rfl
    (by t_kernel_rfl)

theorem lkTcArm64_f38_cm :
    compileModuleTablesAux armIsa armLegalTarget 0 lkTcArm64_c38_ext [] 0 []
      lkTcArm64_f38_fns lkTcArm64_f38_hints =
    .ok (lkTcArm64_f38_code, lkTcArm64_f38_bnds) :=
  compileModuleTablesAux_of_flat_eq (ffs := lkTcArm64_f38_flat) rfl
    (by t_kernel_rfl)

theorem lkTcArm64_f46_cm :
    compileModuleBudgetRecTablesAuxSupp armIsa armLegalTarget 0
      lkTcArm64_c41_recSigs lkTcArm64_c41_ext [] 0 []
      lkTcArm64_f46_fns lkTcArm64_f46_hints = .ok lkTcArm64_f46_code :=
  compileModuleBudgetRecTablesAuxSupp_of_flat_eq
    (fbfs := [⟨lkTcArm64Mat.flat.f46, lkTcArm64_f46_mf, lkTcArm64_f46_me⟩])
    rfl (by t_kernel_rfl)

theorem lkTcArm64_f54_cm :
    compileModuleBudgetRecTablesAuxSupp armIsa armLegalTarget 0
      lkTcArm64_c41_recSigs lkTcArm64_c41_ext [] 0 []
      lkTcArm64_f54_fns lkTcArm64_f54_hints = .ok lkTcArm64_f54_code :=
  compileModuleBudgetRecTablesAuxSupp_of_flat_eq
    (fbfs := [⟨lkTcArm64Mat.flat.f54, lkTcArm64_f54_mf, lkTcArm64_f54_me⟩])
    rfl (by t_kernel_rfl)

theorem lkTcArm64_f62_cm :
    compileModuleBudgetRecTablesAuxSupp armIsa armLegalTarget 0
      lkTcArm64_c41_recSigs lkTcArm64_c41_ext [] 0 []
      lkTcArm64_f62_fns lkTcArm64_f62_hints = .ok lkTcArm64_f62_code :=
  compileModuleBudgetRecTablesAuxSupp_of_flat_eq
    (fbfs := [⟨lkTcArm64Mat.flat.f62, lkTcArm64_f62_mf, lkTcArm64_f62_me⟩])
    rfl (by t_kernel_rfl)

theorem lkTcArm64_f70_cm :
    compileModuleBudgetRecTablesAuxSupp armIsa armLegalTarget 0
      lkTcArm64_c41_recSigs lkTcArm64_c41_ext [] 0 []
      lkTcArm64_f70_fns lkTcArm64_f70_hints = .ok lkTcArm64_f70_code :=
  compileModuleBudgetRecTablesAuxSupp_of_flat_eq
    (fbfs := [⟨lkTcArm64Mat.flat.f70, lkTcArm64_f70_mf, lkTcArm64_f70_me⟩])
    rfl (by t_kernel_rfl)

theorem lkTcArm64_f78_cm :
    compileModuleBudgetRecTablesAuxSupp armIsa armLegalTarget 0
      lkTcArm64_c41_recSigs lkTcArm64_c41_ext [] 0 []
      lkTcArm64_f78_fns lkTcArm64_f78_hints = .ok lkTcArm64_f78_code :=
  compileModuleBudgetRecTablesAuxSupp_of_flat_eq
    (fbfs := [⟨lkTcArm64Mat.flat.f78, lkTcArm64_f78_mf, lkTcArm64_f78_me⟩])
    rfl (by t_kernel_rfl)

theorem lkTcArm64_f86_cm :
    compileModuleBudgetRecTablesAuxSupp armIsa armLegalTarget 0
      lkTcArm64_c41_recSigs lkTcArm64_c41_ext [] 0 []
      lkTcArm64_f86_fns lkTcArm64_f86_hints = .ok lkTcArm64_f86_code :=
  compileModuleBudgetRecTablesAuxSupp_of_flat_eq
    (fbfs := [⟨lkTcArm64Mat.flat.f86, lkTcArm64_f86_mf, lkTcArm64_f86_me⟩])
    rfl (by t_kernel_rfl)

theorem lkTcArm64_f94_cm :
    compileModuleBudgetRecTablesAuxSupp armIsa armLegalTarget 0
      lkTcArm64_c41_recSigs lkTcArm64_c41_ext [] 0 []
      lkTcArm64_f94_fns lkTcArm64_f94_hints = .ok lkTcArm64_f94_code :=
  compileModuleBudgetRecTablesAuxSupp_of_flat_eq
    (fbfs := [⟨lkTcArm64Mat.flat.f94, lkTcArm64_f94_mf, lkTcArm64_f94_me⟩])
    rfl (by t_kernel_rfl)

end LeanQbeTest.T.Lk3aTypeCheckerArm64S6
