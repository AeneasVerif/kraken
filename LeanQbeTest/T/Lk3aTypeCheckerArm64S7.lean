/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbeTest.T.Lk3aTypeCheckerArm64Plan
import LeanQbe.T.MainCertSccElab
import LeanQbe.T.FlatLemmas

/-! AAPCS64 AArch64 `TypeChecker` kernel-check shard `7/8` (`12` functions). -/

set_option autoImplicit false

public section

namespace LeanQbeTest.T.Lk3aTypeCheckerArm64S7

open LeanQbe.T LeanQbe.T.Arm64 LeanQbeTest.T.Lk3aTypeCheckerArm64Plan

theorem lkTcArm64_f7_cm :
    compileModuleTablesAux armIsa armLegalTarget 0 lkTcArm64_c7_ext [] 0 []
      lkTcArm64_f7_fns lkTcArm64_f7_hints =
    .ok (lkTcArm64_f7_code, lkTcArm64_f7_bnds) :=
  compileModuleTablesAux_of_flat_eq (ffs := lkTcArm64_f7_flat) rfl
    (by t_kernel_rfl)

theorem lkTcArm64_f15_cm :
    compileModuleTablesAux armIsa armLegalTarget 0 lkTcArm64_c15_ext [] 0 []
      lkTcArm64_f15_fns lkTcArm64_f15_hints =
    .ok (lkTcArm64_f15_code, lkTcArm64_f15_bnds) :=
  compileModuleTablesAux_of_flat_eq (ffs := lkTcArm64_f15_flat) rfl
    (by t_kernel_rfl)

theorem lkTcArm64_f23_cm :
    compileModuleTablesAux armIsa armLegalTarget 0 lkTcArm64_c23_ext [] 0 []
      lkTcArm64_f23_fns lkTcArm64_f23_hints =
    .ok (lkTcArm64_f23_code, lkTcArm64_f23_bnds) :=
  compileModuleTablesAux_of_flat_eq (ffs := lkTcArm64_f23_flat) rfl
    (by t_kernel_rfl)

theorem lkTcArm64_f31_cm :
    compileModuleTablesAux armIsa armLegalTarget 0 lkTcArm64_c31_ext [] 0 []
      lkTcArm64_f31_fns lkTcArm64_f31_hints =
    .ok (lkTcArm64_f31_code, lkTcArm64_f31_bnds) :=
  compileModuleTablesAux_of_flat_eq (ffs := lkTcArm64_f31_flat) rfl
    (by t_kernel_rfl)

theorem lkTcArm64_f39_cm :
    compileModuleTablesAux armIsa armLegalTarget 0 lkTcArm64_c39_ext [] 0 []
      lkTcArm64_f39_fns lkTcArm64_f39_hints =
    .ok (lkTcArm64_f39_code, lkTcArm64_f39_bnds) :=
  compileModuleTablesAux_of_flat_eq (ffs := lkTcArm64_f39_flat) rfl
    (by t_kernel_rfl)

theorem lkTcArm64_f47_cm :
    compileModuleBudgetRecTablesAuxSupp armIsa armLegalTarget 0
      lkTcArm64_c41_recSigs lkTcArm64_c41_ext [] 0 []
      lkTcArm64_f47_fns lkTcArm64_f47_hints = .ok lkTcArm64_f47_code :=
  compileModuleBudgetRecTablesAuxSupp_of_flat_eq
    (fbfs := [⟨lkTcArm64Mat.flat.f47, lkTcArm64_f47_mf, lkTcArm64_f47_me⟩])
    rfl (by t_kernel_rfl)

theorem lkTcArm64_f55_cm :
    compileModuleBudgetRecTablesAuxSupp armIsa armLegalTarget 0
      lkTcArm64_c41_recSigs lkTcArm64_c41_ext [] 0 []
      lkTcArm64_f55_fns lkTcArm64_f55_hints = .ok lkTcArm64_f55_code :=
  compileModuleBudgetRecTablesAuxSupp_of_flat_eq
    (fbfs := [⟨lkTcArm64Mat.flat.f55, lkTcArm64_f55_mf, lkTcArm64_f55_me⟩])
    rfl (by t_kernel_rfl)

theorem lkTcArm64_f63_cm :
    compileModuleBudgetRecTablesAuxSupp armIsa armLegalTarget 0
      lkTcArm64_c41_recSigs lkTcArm64_c41_ext [] 0 []
      lkTcArm64_f63_fns lkTcArm64_f63_hints = .ok lkTcArm64_f63_code :=
  compileModuleBudgetRecTablesAuxSupp_of_flat_eq
    (fbfs := [⟨lkTcArm64Mat.flat.f63, lkTcArm64_f63_mf, lkTcArm64_f63_me⟩])
    rfl (by t_kernel_rfl)

theorem lkTcArm64_f71_cm :
    compileModuleBudgetRecTablesAuxSupp armIsa armLegalTarget 0
      lkTcArm64_c41_recSigs lkTcArm64_c41_ext [] 0 []
      lkTcArm64_f71_fns lkTcArm64_f71_hints = .ok lkTcArm64_f71_code :=
  compileModuleBudgetRecTablesAuxSupp_of_flat_eq
    (fbfs := [⟨lkTcArm64Mat.flat.f71, lkTcArm64_f71_mf, lkTcArm64_f71_me⟩])
    rfl (by t_kernel_rfl)

theorem lkTcArm64_f79_cm :
    compileModuleBudgetRecTablesAuxSupp armIsa armLegalTarget 0
      lkTcArm64_c41_recSigs lkTcArm64_c41_ext [] 0 []
      lkTcArm64_f79_fns lkTcArm64_f79_hints = .ok lkTcArm64_f79_code :=
  compileModuleBudgetRecTablesAuxSupp_of_flat_eq
    (fbfs := [⟨lkTcArm64Mat.flat.f79, lkTcArm64_f79_mf, lkTcArm64_f79_me⟩])
    rfl (by t_kernel_rfl)

theorem lkTcArm64_f87_cm :
    compileModuleBudgetRecTablesAuxSupp armIsa armLegalTarget 0
      lkTcArm64_c41_recSigs lkTcArm64_c41_ext [] 0 []
      lkTcArm64_f87_fns lkTcArm64_f87_hints = .ok lkTcArm64_f87_code :=
  compileModuleBudgetRecTablesAuxSupp_of_flat_eq
    (fbfs := [⟨lkTcArm64Mat.flat.f87, lkTcArm64_f87_mf, lkTcArm64_f87_me⟩])
    rfl (by t_kernel_rfl)

theorem lkTcArm64_f95_cm :
    compileModuleBudgetRecTablesAuxSupp armIsa armLegalTarget 0
      lkTcArm64_c41_recSigs lkTcArm64_c41_ext [] 0 []
      lkTcArm64_f95_fns lkTcArm64_f95_hints = .ok lkTcArm64_f95_code :=
  compileModuleBudgetRecTablesAuxSupp_of_flat_eq
    (fbfs := [⟨lkTcArm64Mat.flat.f95, lkTcArm64_f95_mf, lkTcArm64_f95_me⟩])
    rfl (by t_kernel_rfl)

end LeanQbeTest.T.Lk3aTypeCheckerArm64S7
