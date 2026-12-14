/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbeTest.T.Lk3cFullKernelArm64TcPlan
import LeanQbe.T.MainCertSccElab
import LeanQbe.T.FlatLemmas

/-! Arm64 full-kernel `TypeChecker` shard `7/8` (`12` fns). -/

set_option autoImplicit false

public section

namespace LeanQbeTest.T.Lk3cFullKernelArm64TcS7

open LeanQbe.T LeanQbe.T.Arm64 LeanQbeTest.T.Lk3cFullKernelArm64TcPlan

theorem lkFkTcArm64_f7_cm :
    compileModuleTablesAux armIsa armLegalTarget 0 lkFkTcArm64_c7_ext [] 0 []
      lkFkTcArm64_f7_fns lkFkTcArm64_f7_hints =
    .ok (lkFkTcArm64_f7_code, lkFkTcArm64_f7_bnds) :=
  compileModuleTablesAux_of_flat_eq (ffs := lkFkTcArm64_f7_flat) rfl
    (by t_kernel_rfl)

theorem lkFkTcArm64_f15_cm :
    compileModuleTablesAux armIsa armLegalTarget 0 lkFkTcArm64_c15_ext [] 0 []
      lkFkTcArm64_f15_fns lkFkTcArm64_f15_hints =
    .ok (lkFkTcArm64_f15_code, lkFkTcArm64_f15_bnds) :=
  compileModuleTablesAux_of_flat_eq (ffs := lkFkTcArm64_f15_flat) rfl
    (by t_kernel_rfl)

theorem lkFkTcArm64_f23_cm :
    compileModuleTablesAux armIsa armLegalTarget 0 lkFkTcArm64_c23_ext [] 0 []
      lkFkTcArm64_f23_fns lkFkTcArm64_f23_hints =
    .ok (lkFkTcArm64_f23_code, lkFkTcArm64_f23_bnds) :=
  compileModuleTablesAux_of_flat_eq (ffs := lkFkTcArm64_f23_flat) rfl
    (by t_kernel_rfl)

theorem lkFkTcArm64_f31_cm :
    compileModuleTablesAux armIsa armLegalTarget 0 lkFkTcArm64_c31_ext [] 0 []
      lkFkTcArm64_f31_fns lkFkTcArm64_f31_hints =
    .ok (lkFkTcArm64_f31_code, lkFkTcArm64_f31_bnds) :=
  compileModuleTablesAux_of_flat_eq (ffs := lkFkTcArm64_f31_flat) rfl
    (by t_kernel_rfl)

theorem lkFkTcArm64_f39_cm :
    compileModuleBudgetRecTablesAuxSupp armIsa armLegalTarget 0
      lkFkTcArm64_c39_recSigs lkFkTcArm64_c39_ext [] 0 []
      lkFkTcArm64_f39_fns lkFkTcArm64_f39_hints = .ok lkFkTcArm64_f39_code :=
  compileModuleBudgetRecTablesAuxSupp_of_flat_eq
    (fbfs := [⟨lkFkTcArm64Mat.flat.f39, lkFkTcArm64_f39_mf, lkFkTcArm64_f39_me⟩])
    rfl (by t_kernel_rfl)

theorem lkFkTcArm64_f47_cm :
    compileModuleBudgetRecTablesAuxSupp armIsa armLegalTarget 0
      lkFkTcArm64_c39_recSigs lkFkTcArm64_c39_ext [] 0 []
      lkFkTcArm64_f47_fns lkFkTcArm64_f47_hints = .ok lkFkTcArm64_f47_code :=
  compileModuleBudgetRecTablesAuxSupp_of_flat_eq
    (fbfs := [⟨lkFkTcArm64Mat.flat.f47, lkFkTcArm64_f47_mf, lkFkTcArm64_f47_me⟩])
    rfl (by t_kernel_rfl)

theorem lkFkTcArm64_f55_cm :
    compileModuleBudgetRecTablesAuxSupp armIsa armLegalTarget 0
      lkFkTcArm64_c39_recSigs lkFkTcArm64_c39_ext [] 0 []
      lkFkTcArm64_f55_fns lkFkTcArm64_f55_hints = .ok lkFkTcArm64_f55_code :=
  compileModuleBudgetRecTablesAuxSupp_of_flat_eq
    (fbfs := [⟨lkFkTcArm64Mat.flat.f55, lkFkTcArm64_f55_mf, lkFkTcArm64_f55_me⟩])
    rfl (by t_kernel_rfl)

theorem lkFkTcArm64_f63_cm :
    compileModuleBudgetRecTablesAuxSupp armIsa armLegalTarget 0
      lkFkTcArm64_c39_recSigs lkFkTcArm64_c39_ext [] 0 []
      lkFkTcArm64_f63_fns lkFkTcArm64_f63_hints = .ok lkFkTcArm64_f63_code :=
  compileModuleBudgetRecTablesAuxSupp_of_flat_eq
    (fbfs := [⟨lkFkTcArm64Mat.flat.f63, lkFkTcArm64_f63_mf, lkFkTcArm64_f63_me⟩])
    rfl (by t_kernel_rfl)

theorem lkFkTcArm64_f71_cm :
    compileModuleBudgetRecTablesAuxSupp armIsa armLegalTarget 0
      lkFkTcArm64_c39_recSigs lkFkTcArm64_c39_ext [] 0 []
      lkFkTcArm64_f71_fns lkFkTcArm64_f71_hints = .ok lkFkTcArm64_f71_code :=
  compileModuleBudgetRecTablesAuxSupp_of_flat_eq
    (fbfs := [⟨lkFkTcArm64Mat.flat.f71, lkFkTcArm64_f71_mf, lkFkTcArm64_f71_me⟩])
    rfl (by t_kernel_rfl)

theorem lkFkTcArm64_f79_cm :
    compileModuleBudgetRecTablesAuxSupp armIsa armLegalTarget 0
      lkFkTcArm64_c39_recSigs lkFkTcArm64_c39_ext [] 0 []
      lkFkTcArm64_f79_fns lkFkTcArm64_f79_hints = .ok lkFkTcArm64_f79_code :=
  compileModuleBudgetRecTablesAuxSupp_of_flat_eq
    (fbfs := [⟨lkFkTcArm64Mat.flat.f79, lkFkTcArm64_f79_mf, lkFkTcArm64_f79_me⟩])
    rfl (by t_kernel_rfl)

theorem lkFkTcArm64_f87_cm :
    compileModuleBudgetRecTablesAuxSupp armIsa armLegalTarget 0
      lkFkTcArm64_c39_recSigs lkFkTcArm64_c39_ext [] 0 []
      lkFkTcArm64_f87_fns lkFkTcArm64_f87_hints = .ok lkFkTcArm64_f87_code :=
  compileModuleBudgetRecTablesAuxSupp_of_flat_eq
    (fbfs := [⟨lkFkTcArm64Mat.flat.f87, lkFkTcArm64_f87_mf, lkFkTcArm64_f87_me⟩])
    rfl (by t_kernel_rfl)

theorem lkFkTcArm64_f95_cm :
    compileModuleTablesAux armIsa armLegalTarget 0 lkFkTcArm64_c42_ext [] 0 []
      lkFkTcArm64_f95_fns lkFkTcArm64_f95_hints =
    .ok (lkFkTcArm64_f95_code, lkFkTcArm64_f95_bnds) :=
  compileModuleTablesAux_of_flat_eq (ffs := lkFkTcArm64_f95_flat) rfl
    (by t_kernel_rfl)

end LeanQbeTest.T.Lk3cFullKernelArm64TcS7
