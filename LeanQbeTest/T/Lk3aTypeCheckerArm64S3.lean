/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbeTest.T.Lk3aTypeCheckerArm64Plan
import LeanQbe.T.MainCertSccElab
import LeanQbe.T.FlatLemmas

/-! AAPCS64 AArch64 `TypeChecker` kernel-check shard `3/8` (`13` functions). -/

set_option autoImplicit false

public section

namespace LeanQbeTest.T.Lk3aTypeCheckerArm64S3

open LeanQbe.T LeanQbe.T.Arm64 LeanQbeTest.T.Lk3aTypeCheckerArm64Plan

theorem lkTcArm64_f3_cm :
    compileModuleTablesAux armIsa armLegalTarget 0 lkTcArm64_c3_ext [] 0 []
      lkTcArm64_f3_fns lkTcArm64_f3_hints =
    .ok (lkTcArm64_f3_code, lkTcArm64_f3_bnds) :=
  compileModuleTablesAux_of_flat_eq (ffs := lkTcArm64_f3_flat) rfl
    (by t_kernel_rfl)

theorem lkTcArm64_f11_cm :
    compileModuleTablesAux armIsa armLegalTarget 0 lkTcArm64_c11_ext [] 0 []
      lkTcArm64_f11_fns lkTcArm64_f11_hints =
    .ok (lkTcArm64_f11_code, lkTcArm64_f11_bnds) :=
  compileModuleTablesAux_of_flat_eq (ffs := lkTcArm64_f11_flat) rfl
    (by t_kernel_rfl)

theorem lkTcArm64_f19_cm :
    compileModuleTablesAux armIsa armLegalTarget 0 lkTcArm64_c19_ext [] 0 []
      lkTcArm64_f19_fns lkTcArm64_f19_hints =
    .ok (lkTcArm64_f19_code, lkTcArm64_f19_bnds) :=
  compileModuleTablesAux_of_flat_eq (ffs := lkTcArm64_f19_flat) rfl
    (by t_kernel_rfl)

theorem lkTcArm64_f27_cm :
    compileModuleTablesAux armIsa armLegalTarget 0 lkTcArm64_c27_ext [] 0 []
      lkTcArm64_f27_fns lkTcArm64_f27_hints =
    .ok (lkTcArm64_f27_code, lkTcArm64_f27_bnds) :=
  compileModuleTablesAux_of_flat_eq (ffs := lkTcArm64_f27_flat) rfl
    (by t_kernel_rfl)

theorem lkTcArm64_f35_cm :
    compileModuleTablesAux armIsa armLegalTarget 0 lkTcArm64_c35_ext [] 0 []
      lkTcArm64_f35_fns lkTcArm64_f35_hints =
    .ok (lkTcArm64_f35_code, lkTcArm64_f35_bnds) :=
  compileModuleTablesAux_of_flat_eq (ffs := lkTcArm64_f35_flat) rfl
    (by t_kernel_rfl)

theorem lkTcArm64_f43_cm :
    compileModuleBudgetRecTablesAuxSupp armIsa armLegalTarget 0
      lkTcArm64_c41_recSigs lkTcArm64_c41_ext [] 0 []
      lkTcArm64_f43_fns lkTcArm64_f43_hints = .ok lkTcArm64_f43_code :=
  compileModuleBudgetRecTablesAuxSupp_of_flat_eq
    (fbfs := [⟨lkTcArm64Mat.flat.f43, lkTcArm64_f43_mf, lkTcArm64_f43_me⟩])
    rfl (by t_kernel_rfl)

theorem lkTcArm64_f51_cm :
    compileModuleBudgetRecTablesAuxSupp armIsa armLegalTarget 0
      lkTcArm64_c41_recSigs lkTcArm64_c41_ext [] 0 []
      lkTcArm64_f51_fns lkTcArm64_f51_hints = .ok lkTcArm64_f51_code :=
  compileModuleBudgetRecTablesAuxSupp_of_flat_eq
    (fbfs := [⟨lkTcArm64Mat.flat.f51, lkTcArm64_f51_mf, lkTcArm64_f51_me⟩])
    rfl (by t_kernel_rfl)

theorem lkTcArm64_f59_cm :
    compileModuleBudgetRecTablesAuxSupp armIsa armLegalTarget 0
      lkTcArm64_c41_recSigs lkTcArm64_c41_ext [] 0 []
      lkTcArm64_f59_fns lkTcArm64_f59_hints = .ok lkTcArm64_f59_code :=
  compileModuleBudgetRecTablesAuxSupp_of_flat_eq
    (fbfs := [⟨lkTcArm64Mat.flat.f59, lkTcArm64_f59_mf, lkTcArm64_f59_me⟩])
    rfl (by t_kernel_rfl)

theorem lkTcArm64_f67_cm :
    compileModuleBudgetRecTablesAuxSupp armIsa armLegalTarget 0
      lkTcArm64_c41_recSigs lkTcArm64_c41_ext [] 0 []
      lkTcArm64_f67_fns lkTcArm64_f67_hints = .ok lkTcArm64_f67_code :=
  compileModuleBudgetRecTablesAuxSupp_of_flat_eq
    (fbfs := [⟨lkTcArm64Mat.flat.f67, lkTcArm64_f67_mf, lkTcArm64_f67_me⟩])
    rfl (by t_kernel_rfl)

theorem lkTcArm64_f75_cm :
    compileModuleBudgetRecTablesAuxSupp armIsa armLegalTarget 0
      lkTcArm64_c41_recSigs lkTcArm64_c41_ext [] 0 []
      lkTcArm64_f75_fns lkTcArm64_f75_hints = .ok lkTcArm64_f75_code :=
  compileModuleBudgetRecTablesAuxSupp_of_flat_eq
    (fbfs := [⟨lkTcArm64Mat.flat.f75, lkTcArm64_f75_mf, lkTcArm64_f75_me⟩])
    rfl (by t_kernel_rfl)

theorem lkTcArm64_f83_cm :
    compileModuleBudgetRecTablesAuxSupp armIsa armLegalTarget 0
      lkTcArm64_c41_recSigs lkTcArm64_c41_ext [] 0 []
      lkTcArm64_f83_fns lkTcArm64_f83_hints = .ok lkTcArm64_f83_code :=
  compileModuleBudgetRecTablesAuxSupp_of_flat_eq
    (fbfs := [⟨lkTcArm64Mat.flat.f83, lkTcArm64_f83_mf, lkTcArm64_f83_me⟩])
    rfl (by t_kernel_rfl)

theorem lkTcArm64_f91_cm :
    compileModuleBudgetRecTablesAuxSupp armIsa armLegalTarget 0
      lkTcArm64_c41_recSigs lkTcArm64_c41_ext [] 0 []
      lkTcArm64_f91_fns lkTcArm64_f91_hints = .ok lkTcArm64_f91_code :=
  compileModuleBudgetRecTablesAuxSupp_of_flat_eq
    (fbfs := [⟨lkTcArm64Mat.flat.f91, lkTcArm64_f91_mf, lkTcArm64_f91_me⟩])
    rfl (by t_kernel_rfl)

theorem lkTcArm64_f99_cm :
    compileModuleTablesAux armIsa armLegalTarget 0 lkTcArm64_c44_ext [] 0 []
      lkTcArm64_f99_fns lkTcArm64_f99_hints =
    .ok (lkTcArm64_f99_code, lkTcArm64_f99_bnds) :=
  compileModuleTablesAux_of_flat_eq (ffs := lkTcArm64_f99_flat) rfl
    (by t_kernel_rfl)

end LeanQbeTest.T.Lk3aTypeCheckerArm64S3
