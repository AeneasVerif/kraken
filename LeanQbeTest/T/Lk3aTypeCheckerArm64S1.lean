/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbeTest.T.Lk3aTypeCheckerArm64Plan
import LeanQbe.T.MainCertSccElab
import LeanQbe.T.FlatLemmas

/-! AAPCS64 AArch64 `TypeChecker` kernel-check shard `1/8` (`13` functions). -/

set_option autoImplicit false

public section

namespace LeanQbeTest.T.Lk3aTypeCheckerArm64S1

open LeanQbe.T LeanQbe.T.Arm64 LeanQbeTest.T.Lk3aTypeCheckerArm64Plan

theorem lkTcArm64_f1_cm :
    compileModuleTablesAux armIsa armLegalTarget 0 lkTcArm64_c1_ext [] 0 []
      lkTcArm64_f1_fns lkTcArm64_f1_hints =
    .ok (lkTcArm64_f1_code, lkTcArm64_f1_bnds) :=
  compileModuleTablesAux_of_flat_eq (ffs := lkTcArm64_f1_flat) rfl
    (by t_kernel_rfl)

theorem lkTcArm64_f9_cm :
    compileModuleTablesAux armIsa armLegalTarget 0 lkTcArm64_c9_ext [] 0 []
      lkTcArm64_f9_fns lkTcArm64_f9_hints =
    .ok (lkTcArm64_f9_code, lkTcArm64_f9_bnds) :=
  compileModuleTablesAux_of_flat_eq (ffs := lkTcArm64_f9_flat) rfl
    (by t_kernel_rfl)

theorem lkTcArm64_f17_cm :
    compileModuleTablesAux armIsa armLegalTarget 0 lkTcArm64_c17_ext [] 0 []
      lkTcArm64_f17_fns lkTcArm64_f17_hints =
    .ok (lkTcArm64_f17_code, lkTcArm64_f17_bnds) :=
  compileModuleTablesAux_of_flat_eq (ffs := lkTcArm64_f17_flat) rfl
    (by t_kernel_rfl)

theorem lkTcArm64_f25_cm :
    compileModuleTablesAux armIsa armLegalTarget 0 lkTcArm64_c25_ext [] 0 []
      lkTcArm64_f25_fns lkTcArm64_f25_hints =
    .ok (lkTcArm64_f25_code, lkTcArm64_f25_bnds) :=
  compileModuleTablesAux_of_flat_eq (ffs := lkTcArm64_f25_flat) rfl
    (by t_kernel_rfl)

theorem lkTcArm64_f33_cm :
    compileModuleTablesAux armIsa armLegalTarget 0 lkTcArm64_c33_ext [] 0 []
      lkTcArm64_f33_fns lkTcArm64_f33_hints =
    .ok (lkTcArm64_f33_code, lkTcArm64_f33_bnds) :=
  compileModuleTablesAux_of_flat_eq (ffs := lkTcArm64_f33_flat) rfl
    (by t_kernel_rfl)

theorem lkTcArm64_f41_cm :
    compileModuleBudgetRecTablesAuxSupp armIsa armLegalTarget 0
      lkTcArm64_c41_recSigs lkTcArm64_c41_ext [] 0 []
      lkTcArm64_f41_fns lkTcArm64_f41_hints = .ok lkTcArm64_f41_code :=
  compileModuleBudgetRecTablesAuxSupp_of_flat_eq
    (fbfs := [⟨lkTcArm64Mat.flat.f41, lkTcArm64_f41_mf, lkTcArm64_f41_me⟩])
    rfl (by t_kernel_rfl)

theorem lkTcArm64_f49_cm :
    compileModuleBudgetRecTablesAuxSupp armIsa armLegalTarget 0
      lkTcArm64_c41_recSigs lkTcArm64_c41_ext [] 0 []
      lkTcArm64_f49_fns lkTcArm64_f49_hints = .ok lkTcArm64_f49_code :=
  compileModuleBudgetRecTablesAuxSupp_of_flat_eq
    (fbfs := [⟨lkTcArm64Mat.flat.f49, lkTcArm64_f49_mf, lkTcArm64_f49_me⟩])
    rfl (by t_kernel_rfl)

theorem lkTcArm64_f57_cm :
    compileModuleBudgetRecTablesAuxSupp armIsa armLegalTarget 0
      lkTcArm64_c41_recSigs lkTcArm64_c41_ext [] 0 []
      lkTcArm64_f57_fns lkTcArm64_f57_hints = .ok lkTcArm64_f57_code :=
  compileModuleBudgetRecTablesAuxSupp_of_flat_eq
    (fbfs := [⟨lkTcArm64Mat.flat.f57, lkTcArm64_f57_mf, lkTcArm64_f57_me⟩])
    rfl (by t_kernel_rfl)

theorem lkTcArm64_f65_cm :
    compileModuleBudgetRecTablesAuxSupp armIsa armLegalTarget 0
      lkTcArm64_c41_recSigs lkTcArm64_c41_ext [] 0 []
      lkTcArm64_f65_fns lkTcArm64_f65_hints = .ok lkTcArm64_f65_code :=
  compileModuleBudgetRecTablesAuxSupp_of_flat_eq
    (fbfs := [⟨lkTcArm64Mat.flat.f65, lkTcArm64_f65_mf, lkTcArm64_f65_me⟩])
    rfl (by t_kernel_rfl)

theorem lkTcArm64_f73_cm :
    compileModuleBudgetRecTablesAuxSupp armIsa armLegalTarget 0
      lkTcArm64_c41_recSigs lkTcArm64_c41_ext [] 0 []
      lkTcArm64_f73_fns lkTcArm64_f73_hints = .ok lkTcArm64_f73_code :=
  compileModuleBudgetRecTablesAuxSupp_of_flat_eq
    (fbfs := [⟨lkTcArm64Mat.flat.f73, lkTcArm64_f73_mf, lkTcArm64_f73_me⟩])
    rfl (by t_kernel_rfl)

theorem lkTcArm64_f81_cm :
    compileModuleBudgetRecTablesAuxSupp armIsa armLegalTarget 0
      lkTcArm64_c41_recSigs lkTcArm64_c41_ext [] 0 []
      lkTcArm64_f81_fns lkTcArm64_f81_hints = .ok lkTcArm64_f81_code :=
  compileModuleBudgetRecTablesAuxSupp_of_flat_eq
    (fbfs := [⟨lkTcArm64Mat.flat.f81, lkTcArm64_f81_mf, lkTcArm64_f81_me⟩])
    rfl (by t_kernel_rfl)

theorem lkTcArm64_f89_cm :
    compileModuleBudgetRecTablesAuxSupp armIsa armLegalTarget 0
      lkTcArm64_c41_recSigs lkTcArm64_c41_ext [] 0 []
      lkTcArm64_f89_fns lkTcArm64_f89_hints = .ok lkTcArm64_f89_code :=
  compileModuleBudgetRecTablesAuxSupp_of_flat_eq
    (fbfs := [⟨lkTcArm64Mat.flat.f89, lkTcArm64_f89_mf, lkTcArm64_f89_me⟩])
    rfl (by t_kernel_rfl)

theorem lkTcArm64_f97_cm :
    compileModuleTablesAux armIsa armLegalTarget 0 lkTcArm64_c42_ext [] 0 []
      lkTcArm64_f97_fns lkTcArm64_f97_hints =
    .ok (lkTcArm64_f97_code, lkTcArm64_f97_bnds) :=
  compileModuleTablesAux_of_flat_eq (ffs := lkTcArm64_f97_flat) rfl
    (by t_kernel_rfl)

end LeanQbeTest.T.Lk3aTypeCheckerArm64S1
