/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbeTest.T.Lk3aTypeCheckerX64Plan
import LeanQbe.T.MainCertSccElab
import LeanQbe.T.FlatLemmas

/-! SysV x86-64 `TypeChecker` kernel-check shard `6/8` (`12` functions). -/

set_option autoImplicit false

public section

namespace LeanQbeTest.T.Lk3aTypeCheckerX64S6

open LeanQbe.T LeanQbe.T.Amd64 LeanQbeTest.T.Lk3aTypeCheckerX64Plan

theorem lkTcX64_f6_cm :
    compileModuleTablesAux x64Isa x64LegalTarget 8 lkTcX64_c6_ext [] 0 []
      lkTcX64_f6_fns lkTcX64_f6_hints =
    .ok (lkTcX64_f6_code, lkTcX64_f6_bnds) :=
  compileModuleTablesAux_of_flat_eq (ffs := lkTcX64_f6_flat) rfl
    (by t_kernel_rfl)

theorem lkTcX64_f14_cm :
    compileModuleTablesAux x64Isa x64LegalTarget 8 lkTcX64_c14_ext [] 0 []
      lkTcX64_f14_fns lkTcX64_f14_hints =
    .ok (lkTcX64_f14_code, lkTcX64_f14_bnds) :=
  compileModuleTablesAux_of_flat_eq (ffs := lkTcX64_f14_flat) rfl
    (by t_kernel_rfl)

theorem lkTcX64_f22_cm :
    compileModuleTablesAux x64Isa x64LegalTarget 8 lkTcX64_c22_ext [] 0 []
      lkTcX64_f22_fns lkTcX64_f22_hints =
    .ok (lkTcX64_f22_code, lkTcX64_f22_bnds) :=
  compileModuleTablesAux_of_flat_eq (ffs := lkTcX64_f22_flat) rfl
    (by t_kernel_rfl)

theorem lkTcX64_f30_cm :
    compileModuleTablesAux x64Isa x64LegalTarget 8 lkTcX64_c30_ext [] 0 []
      lkTcX64_f30_fns lkTcX64_f30_hints =
    .ok (lkTcX64_f30_code, lkTcX64_f30_bnds) :=
  compileModuleTablesAux_of_flat_eq (ffs := lkTcX64_f30_flat) rfl
    (by t_kernel_rfl)

theorem lkTcX64_f38_cm :
    compileModuleTablesAux x64Isa x64LegalTarget 8 lkTcX64_c38_ext [] 0 []
      lkTcX64_f38_fns lkTcX64_f38_hints =
    .ok (lkTcX64_f38_code, lkTcX64_f38_bnds) :=
  compileModuleTablesAux_of_flat_eq (ffs := lkTcX64_f38_flat) rfl
    (by t_kernel_rfl)

theorem lkTcX64_f46_cm :
    compileModuleBudgetRecTablesAuxSupp x64Isa x64LegalTarget 8
      lkTcX64_c41_recSigs lkTcX64_c41_ext [] 0 []
      lkTcX64_f46_fns lkTcX64_f46_hints = .ok lkTcX64_f46_code :=
  compileModuleBudgetRecTablesAuxSupp_of_flat_eq
    (fbfs := [⟨lkTcX64Mat.flat.f46, lkTcX64_f46_mf, lkTcX64_f46_me⟩])
    rfl (by t_kernel_rfl)

theorem lkTcX64_f54_cm :
    compileModuleBudgetRecTablesAuxSupp x64Isa x64LegalTarget 8
      lkTcX64_c41_recSigs lkTcX64_c41_ext [] 0 []
      lkTcX64_f54_fns lkTcX64_f54_hints = .ok lkTcX64_f54_code :=
  compileModuleBudgetRecTablesAuxSupp_of_flat_eq
    (fbfs := [⟨lkTcX64Mat.flat.f54, lkTcX64_f54_mf, lkTcX64_f54_me⟩])
    rfl (by t_kernel_rfl)

theorem lkTcX64_f62_cm :
    compileModuleBudgetRecTablesAuxSupp x64Isa x64LegalTarget 8
      lkTcX64_c41_recSigs lkTcX64_c41_ext [] 0 []
      lkTcX64_f62_fns lkTcX64_f62_hints = .ok lkTcX64_f62_code :=
  compileModuleBudgetRecTablesAuxSupp_of_flat_eq
    (fbfs := [⟨lkTcX64Mat.flat.f62, lkTcX64_f62_mf, lkTcX64_f62_me⟩])
    rfl (by t_kernel_rfl)

theorem lkTcX64_f70_cm :
    compileModuleBudgetRecTablesAuxSupp x64Isa x64LegalTarget 8
      lkTcX64_c41_recSigs lkTcX64_c41_ext [] 0 []
      lkTcX64_f70_fns lkTcX64_f70_hints = .ok lkTcX64_f70_code :=
  compileModuleBudgetRecTablesAuxSupp_of_flat_eq
    (fbfs := [⟨lkTcX64Mat.flat.f70, lkTcX64_f70_mf, lkTcX64_f70_me⟩])
    rfl (by t_kernel_rfl)

theorem lkTcX64_f78_cm :
    compileModuleBudgetRecTablesAuxSupp x64Isa x64LegalTarget 8
      lkTcX64_c41_recSigs lkTcX64_c41_ext [] 0 []
      lkTcX64_f78_fns lkTcX64_f78_hints = .ok lkTcX64_f78_code :=
  compileModuleBudgetRecTablesAuxSupp_of_flat_eq
    (fbfs := [⟨lkTcX64Mat.flat.f78, lkTcX64_f78_mf, lkTcX64_f78_me⟩])
    rfl (by t_kernel_rfl)

theorem lkTcX64_f86_cm :
    compileModuleBudgetRecTablesAuxSupp x64Isa x64LegalTarget 8
      lkTcX64_c41_recSigs lkTcX64_c41_ext [] 0 []
      lkTcX64_f86_fns lkTcX64_f86_hints = .ok lkTcX64_f86_code :=
  compileModuleBudgetRecTablesAuxSupp_of_flat_eq
    (fbfs := [⟨lkTcX64Mat.flat.f86, lkTcX64_f86_mf, lkTcX64_f86_me⟩])
    rfl (by t_kernel_rfl)

theorem lkTcX64_f94_cm :
    compileModuleBudgetRecTablesAuxSupp x64Isa x64LegalTarget 8
      lkTcX64_c41_recSigs lkTcX64_c41_ext [] 0 []
      lkTcX64_f94_fns lkTcX64_f94_hints = .ok lkTcX64_f94_code :=
  compileModuleBudgetRecTablesAuxSupp_of_flat_eq
    (fbfs := [⟨lkTcX64Mat.flat.f94, lkTcX64_f94_mf, lkTcX64_f94_me⟩])
    rfl (by t_kernel_rfl)

end LeanQbeTest.T.Lk3aTypeCheckerX64S6
