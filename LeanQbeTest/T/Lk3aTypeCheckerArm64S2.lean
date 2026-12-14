/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbeTest.T.Lk3aTypeCheckerArm64Plan
import LeanQbe.T.MainCertSccElab
import LeanQbe.T.FlatLemmas

/-! AAPCS64 AArch64 `TypeChecker` kernel-check shard `2/8` (`13` functions). -/

set_option autoImplicit false

public section

namespace LeanQbeTest.T.Lk3aTypeCheckerArm64S2

open LeanQbe.T LeanQbe.T.Arm64 LeanQbeTest.T.Lk3aTypeCheckerArm64Plan

theorem lkTcArm64_f2_cm :
    compileModuleTablesAux armIsa armLegalTarget 0 lkTcArm64_c2_ext [] 0 []
      lkTcArm64_f2_fns lkTcArm64_f2_hints =
    .ok (lkTcArm64_f2_code, lkTcArm64_f2_bnds) :=
  compileModuleTablesAux_of_flat_eq (ffs := lkTcArm64_f2_flat) rfl
    (by t_kernel_rfl)

theorem lkTcArm64_f10_cm :
    compileModuleTablesAux armIsa armLegalTarget 0 lkTcArm64_c10_ext [] 0 []
      lkTcArm64_f10_fns lkTcArm64_f10_hints =
    .ok (lkTcArm64_f10_code, lkTcArm64_f10_bnds) :=
  compileModuleTablesAux_of_flat_eq (ffs := lkTcArm64_f10_flat) rfl
    (by t_kernel_rfl)

theorem lkTcArm64_f18_cm :
    compileModuleTablesAux armIsa armLegalTarget 0 lkTcArm64_c18_ext [] 0 []
      lkTcArm64_f18_fns lkTcArm64_f18_hints =
    .ok (lkTcArm64_f18_code, lkTcArm64_f18_bnds) :=
  compileModuleTablesAux_of_flat_eq (ffs := lkTcArm64_f18_flat) rfl
    (by t_kernel_rfl)

theorem lkTcArm64_f26_cm :
    compileModuleTablesAux armIsa armLegalTarget 0 lkTcArm64_c26_ext [] 0 []
      lkTcArm64_f26_fns lkTcArm64_f26_hints =
    .ok (lkTcArm64_f26_code, lkTcArm64_f26_bnds) :=
  compileModuleTablesAux_of_flat_eq (ffs := lkTcArm64_f26_flat) rfl
    (by t_kernel_rfl)

theorem lkTcArm64_f34_cm :
    compileModuleTablesAux armIsa armLegalTarget 0 lkTcArm64_c34_ext [] 0 []
      lkTcArm64_f34_fns lkTcArm64_f34_hints =
    .ok (lkTcArm64_f34_code, lkTcArm64_f34_bnds) :=
  compileModuleTablesAux_of_flat_eq (ffs := lkTcArm64_f34_flat) rfl
    (by t_kernel_rfl)

theorem lkTcArm64_f42_cm :
    compileModuleBudgetRecTablesAuxSupp armIsa armLegalTarget 0
      lkTcArm64_c41_recSigs lkTcArm64_c41_ext [] 0 []
      lkTcArm64_f42_fns lkTcArm64_f42_hints = .ok lkTcArm64_f42_code :=
  compileModuleBudgetRecTablesAuxSupp_of_flat_eq
    (fbfs := [⟨lkTcArm64Mat.flat.f42, lkTcArm64_f42_mf, lkTcArm64_f42_me⟩])
    rfl (by t_kernel_rfl)

theorem lkTcArm64_f50_cm :
    compileModuleBudgetRecTablesAuxSupp armIsa armLegalTarget 0
      lkTcArm64_c41_recSigs lkTcArm64_c41_ext [] 0 []
      lkTcArm64_f50_fns lkTcArm64_f50_hints = .ok lkTcArm64_f50_code :=
  compileModuleBudgetRecTablesAuxSupp_of_flat_eq
    (fbfs := [⟨lkTcArm64Mat.flat.f50, lkTcArm64_f50_mf, lkTcArm64_f50_me⟩])
    rfl (by t_kernel_rfl)

theorem lkTcArm64_f58_cm :
    compileModuleBudgetRecTablesAuxSupp armIsa armLegalTarget 0
      lkTcArm64_c41_recSigs lkTcArm64_c41_ext [] 0 []
      lkTcArm64_f58_fns lkTcArm64_f58_hints = .ok lkTcArm64_f58_code :=
  compileModuleBudgetRecTablesAuxSupp_of_flat_eq
    (fbfs := [⟨lkTcArm64Mat.flat.f58, lkTcArm64_f58_mf, lkTcArm64_f58_me⟩])
    rfl (by t_kernel_rfl)

theorem lkTcArm64_f66_cm :
    compileModuleBudgetRecTablesAuxSupp armIsa armLegalTarget 0
      lkTcArm64_c41_recSigs lkTcArm64_c41_ext [] 0 []
      lkTcArm64_f66_fns lkTcArm64_f66_hints = .ok lkTcArm64_f66_code :=
  compileModuleBudgetRecTablesAuxSupp_of_flat_eq
    (fbfs := [⟨lkTcArm64Mat.flat.f66, lkTcArm64_f66_mf, lkTcArm64_f66_me⟩])
    rfl (by t_kernel_rfl)

theorem lkTcArm64_f74_cm :
    compileModuleBudgetRecTablesAuxSupp armIsa armLegalTarget 0
      lkTcArm64_c41_recSigs lkTcArm64_c41_ext [] 0 []
      lkTcArm64_f74_fns lkTcArm64_f74_hints = .ok lkTcArm64_f74_code :=
  compileModuleBudgetRecTablesAuxSupp_of_flat_eq
    (fbfs := [⟨lkTcArm64Mat.flat.f74, lkTcArm64_f74_mf, lkTcArm64_f74_me⟩])
    rfl (by t_kernel_rfl)

theorem lkTcArm64_f82_cm :
    compileModuleBudgetRecTablesAuxSupp armIsa armLegalTarget 0
      lkTcArm64_c41_recSigs lkTcArm64_c41_ext [] 0 []
      lkTcArm64_f82_fns lkTcArm64_f82_hints = .ok lkTcArm64_f82_code :=
  compileModuleBudgetRecTablesAuxSupp_of_flat_eq
    (fbfs := [⟨lkTcArm64Mat.flat.f82, lkTcArm64_f82_mf, lkTcArm64_f82_me⟩])
    rfl (by t_kernel_rfl)

theorem lkTcArm64_f90_cm :
    compileModuleBudgetRecTablesAuxSupp armIsa armLegalTarget 0
      lkTcArm64_c41_recSigs lkTcArm64_c41_ext [] 0 []
      lkTcArm64_f90_fns lkTcArm64_f90_hints = .ok lkTcArm64_f90_code :=
  compileModuleBudgetRecTablesAuxSupp_of_flat_eq
    (fbfs := [⟨lkTcArm64Mat.flat.f90, lkTcArm64_f90_mf, lkTcArm64_f90_me⟩])
    rfl (by t_kernel_rfl)

theorem lkTcArm64_f98_cm :
    compileModuleTablesAux armIsa armLegalTarget 0 lkTcArm64_c45_ext [] 0 []
      lkTcArm64_f98_fns lkTcArm64_f98_hints =
    .ok (lkTcArm64_f98_code, lkTcArm64_f98_bnds) :=
  compileModuleTablesAux_of_flat_eq (ffs := lkTcArm64_f98_flat) rfl
    (by t_kernel_rfl)

end LeanQbeTest.T.Lk3aTypeCheckerArm64S2
