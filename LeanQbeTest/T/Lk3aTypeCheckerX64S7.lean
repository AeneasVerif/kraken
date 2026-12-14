/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbeTest.T.Lk3aTypeCheckerX64Plan
import LeanQbe.T.MainCertSccElab
import LeanQbe.T.FlatLemmas

/-! SysV x86-64 `TypeChecker` kernel-check shard `7/8` (`12` functions). -/

set_option autoImplicit false

public section

namespace LeanQbeTest.T.Lk3aTypeCheckerX64S7

open LeanQbe.T LeanQbe.T.Amd64 LeanQbeTest.T.Lk3aTypeCheckerX64Plan

theorem lkTcX64_f7_cm :
    compileModuleTablesAux x64Isa x64LegalTarget 8 lkTcX64_c7_ext [] 0 []
      lkTcX64_f7_fns lkTcX64_f7_hints =
    .ok (lkTcX64_f7_code, lkTcX64_f7_bnds) :=
  compileModuleTablesAux_of_flat_eq (ffs := lkTcX64_f7_flat) rfl
    (by t_kernel_rfl)

theorem lkTcX64_f15_cm :
    compileModuleTablesAux x64Isa x64LegalTarget 8 lkTcX64_c15_ext [] 0 []
      lkTcX64_f15_fns lkTcX64_f15_hints =
    .ok (lkTcX64_f15_code, lkTcX64_f15_bnds) :=
  compileModuleTablesAux_of_flat_eq (ffs := lkTcX64_f15_flat) rfl
    (by t_kernel_rfl)

theorem lkTcX64_f23_cm :
    compileModuleTablesAux x64Isa x64LegalTarget 8 lkTcX64_c23_ext [] 0 []
      lkTcX64_f23_fns lkTcX64_f23_hints =
    .ok (lkTcX64_f23_code, lkTcX64_f23_bnds) :=
  compileModuleTablesAux_of_flat_eq (ffs := lkTcX64_f23_flat) rfl
    (by t_kernel_rfl)

theorem lkTcX64_f31_cm :
    compileModuleTablesAux x64Isa x64LegalTarget 8 lkTcX64_c31_ext [] 0 []
      lkTcX64_f31_fns lkTcX64_f31_hints =
    .ok (lkTcX64_f31_code, lkTcX64_f31_bnds) :=
  compileModuleTablesAux_of_flat_eq (ffs := lkTcX64_f31_flat) rfl
    (by t_kernel_rfl)

theorem lkTcX64_f39_cm :
    compileModuleTablesAux x64Isa x64LegalTarget 8 lkTcX64_c39_ext [] 0 []
      lkTcX64_f39_fns lkTcX64_f39_hints =
    .ok (lkTcX64_f39_code, lkTcX64_f39_bnds) :=
  compileModuleTablesAux_of_flat_eq (ffs := lkTcX64_f39_flat) rfl
    (by t_kernel_rfl)

theorem lkTcX64_f47_cm :
    compileModuleBudgetRecTablesAuxSupp x64Isa x64LegalTarget 8
      lkTcX64_c41_recSigs lkTcX64_c41_ext [] 0 []
      lkTcX64_f47_fns lkTcX64_f47_hints = .ok lkTcX64_f47_code :=
  compileModuleBudgetRecTablesAuxSupp_of_flat_eq
    (fbfs := [⟨lkTcX64Mat.flat.f47, lkTcX64_f47_mf, lkTcX64_f47_me⟩])
    rfl (by t_kernel_rfl)

theorem lkTcX64_f55_cm :
    compileModuleBudgetRecTablesAuxSupp x64Isa x64LegalTarget 8
      lkTcX64_c41_recSigs lkTcX64_c41_ext [] 0 []
      lkTcX64_f55_fns lkTcX64_f55_hints = .ok lkTcX64_f55_code :=
  compileModuleBudgetRecTablesAuxSupp_of_flat_eq
    (fbfs := [⟨lkTcX64Mat.flat.f55, lkTcX64_f55_mf, lkTcX64_f55_me⟩])
    rfl (by t_kernel_rfl)

theorem lkTcX64_f63_cm :
    compileModuleBudgetRecTablesAuxSupp x64Isa x64LegalTarget 8
      lkTcX64_c41_recSigs lkTcX64_c41_ext [] 0 []
      lkTcX64_f63_fns lkTcX64_f63_hints = .ok lkTcX64_f63_code :=
  compileModuleBudgetRecTablesAuxSupp_of_flat_eq
    (fbfs := [⟨lkTcX64Mat.flat.f63, lkTcX64_f63_mf, lkTcX64_f63_me⟩])
    rfl (by t_kernel_rfl)

theorem lkTcX64_f71_cm :
    compileModuleBudgetRecTablesAuxSupp x64Isa x64LegalTarget 8
      lkTcX64_c41_recSigs lkTcX64_c41_ext [] 0 []
      lkTcX64_f71_fns lkTcX64_f71_hints = .ok lkTcX64_f71_code :=
  compileModuleBudgetRecTablesAuxSupp_of_flat_eq
    (fbfs := [⟨lkTcX64Mat.flat.f71, lkTcX64_f71_mf, lkTcX64_f71_me⟩])
    rfl (by t_kernel_rfl)

theorem lkTcX64_f79_cm :
    compileModuleBudgetRecTablesAuxSupp x64Isa x64LegalTarget 8
      lkTcX64_c41_recSigs lkTcX64_c41_ext [] 0 []
      lkTcX64_f79_fns lkTcX64_f79_hints = .ok lkTcX64_f79_code :=
  compileModuleBudgetRecTablesAuxSupp_of_flat_eq
    (fbfs := [⟨lkTcX64Mat.flat.f79, lkTcX64_f79_mf, lkTcX64_f79_me⟩])
    rfl (by t_kernel_rfl)

theorem lkTcX64_f87_cm :
    compileModuleBudgetRecTablesAuxSupp x64Isa x64LegalTarget 8
      lkTcX64_c41_recSigs lkTcX64_c41_ext [] 0 []
      lkTcX64_f87_fns lkTcX64_f87_hints = .ok lkTcX64_f87_code :=
  compileModuleBudgetRecTablesAuxSupp_of_flat_eq
    (fbfs := [⟨lkTcX64Mat.flat.f87, lkTcX64_f87_mf, lkTcX64_f87_me⟩])
    rfl (by t_kernel_rfl)

theorem lkTcX64_f95_cm :
    compileModuleBudgetRecTablesAuxSupp x64Isa x64LegalTarget 8
      lkTcX64_c41_recSigs lkTcX64_c41_ext [] 0 []
      lkTcX64_f95_fns lkTcX64_f95_hints = .ok lkTcX64_f95_code :=
  compileModuleBudgetRecTablesAuxSupp_of_flat_eq
    (fbfs := [⟨lkTcX64Mat.flat.f95, lkTcX64_f95_mf, lkTcX64_f95_me⟩])
    rfl (by t_kernel_rfl)

end LeanQbeTest.T.Lk3aTypeCheckerX64S7
