/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbeTest.T.Lk3aTypeCheckerX64Plan
import LeanQbe.T.MainCertSccElab
import LeanQbe.T.FlatLemmas

/-! SysV x86-64 `TypeChecker` kernel-check shard `5/8` (`12` functions). -/

set_option autoImplicit false

public section

namespace LeanQbeTest.T.Lk3aTypeCheckerX64S5

open LeanQbe.T LeanQbe.T.Amd64 LeanQbeTest.T.Lk3aTypeCheckerX64Plan

theorem lkTcX64_f5_cm :
    compileModuleTablesAux x64Isa x64LegalTarget 8 lkTcX64_c5_ext [] 0 []
      lkTcX64_f5_fns lkTcX64_f5_hints =
    .ok (lkTcX64_f5_code, lkTcX64_f5_bnds) :=
  compileModuleTablesAux_of_flat_eq (ffs := lkTcX64_f5_flat) rfl
    (by t_kernel_rfl)

theorem lkTcX64_f13_cm :
    compileModuleTablesAux x64Isa x64LegalTarget 8 lkTcX64_c13_ext [] 0 []
      lkTcX64_f13_fns lkTcX64_f13_hints =
    .ok (lkTcX64_f13_code, lkTcX64_f13_bnds) :=
  compileModuleTablesAux_of_flat_eq (ffs := lkTcX64_f13_flat) rfl
    (by t_kernel_rfl)

theorem lkTcX64_f21_cm :
    compileModuleTablesAux x64Isa x64LegalTarget 8 lkTcX64_c21_ext [] 0 []
      lkTcX64_f21_fns lkTcX64_f21_hints =
    .ok (lkTcX64_f21_code, lkTcX64_f21_bnds) :=
  compileModuleTablesAux_of_flat_eq (ffs := lkTcX64_f21_flat) rfl
    (by t_kernel_rfl)

theorem lkTcX64_f29_cm :
    compileModuleTablesAux x64Isa x64LegalTarget 8 lkTcX64_c29_ext [] 0 []
      lkTcX64_f29_fns lkTcX64_f29_hints =
    .ok (lkTcX64_f29_code, lkTcX64_f29_bnds) :=
  compileModuleTablesAux_of_flat_eq (ffs := lkTcX64_f29_flat) rfl
    (by t_kernel_rfl)

theorem lkTcX64_f37_cm :
    compileModuleTablesAux x64Isa x64LegalTarget 8 lkTcX64_c37_ext [] 0 []
      lkTcX64_f37_fns lkTcX64_f37_hints =
    .ok (lkTcX64_f37_code, lkTcX64_f37_bnds) :=
  compileModuleTablesAux_of_flat_eq (ffs := lkTcX64_f37_flat) rfl
    (by t_kernel_rfl)

theorem lkTcX64_f45_cm :
    compileModuleBudgetRecTablesAuxSupp x64Isa x64LegalTarget 8
      lkTcX64_c41_recSigs lkTcX64_c41_ext [] 0 []
      lkTcX64_f45_fns lkTcX64_f45_hints = .ok lkTcX64_f45_code :=
  compileModuleBudgetRecTablesAuxSupp_of_flat_eq
    (fbfs := [⟨lkTcX64Mat.flat.f45, lkTcX64_f45_mf, lkTcX64_f45_me⟩])
    rfl (by t_kernel_rfl)

theorem lkTcX64_f53_cm :
    compileModuleBudgetRecTablesAuxSupp x64Isa x64LegalTarget 8
      lkTcX64_c41_recSigs lkTcX64_c41_ext [] 0 []
      lkTcX64_f53_fns lkTcX64_f53_hints = .ok lkTcX64_f53_code :=
  compileModuleBudgetRecTablesAuxSupp_of_flat_eq
    (fbfs := [⟨lkTcX64Mat.flat.f53, lkTcX64_f53_mf, lkTcX64_f53_me⟩])
    rfl (by t_kernel_rfl)

theorem lkTcX64_f61_cm :
    compileModuleBudgetRecTablesAuxSupp x64Isa x64LegalTarget 8
      lkTcX64_c41_recSigs lkTcX64_c41_ext [] 0 []
      lkTcX64_f61_fns lkTcX64_f61_hints = .ok lkTcX64_f61_code :=
  compileModuleBudgetRecTablesAuxSupp_of_flat_eq
    (fbfs := [⟨lkTcX64Mat.flat.f61, lkTcX64_f61_mf, lkTcX64_f61_me⟩])
    rfl (by t_kernel_rfl)

theorem lkTcX64_f69_cm :
    compileModuleBudgetRecTablesAuxSupp x64Isa x64LegalTarget 8
      lkTcX64_c41_recSigs lkTcX64_c41_ext [] 0 []
      lkTcX64_f69_fns lkTcX64_f69_hints = .ok lkTcX64_f69_code :=
  compileModuleBudgetRecTablesAuxSupp_of_flat_eq
    (fbfs := [⟨lkTcX64Mat.flat.f69, lkTcX64_f69_mf, lkTcX64_f69_me⟩])
    rfl (by t_kernel_rfl)

theorem lkTcX64_f77_cm :
    compileModuleBudgetRecTablesAuxSupp x64Isa x64LegalTarget 8
      lkTcX64_c41_recSigs lkTcX64_c41_ext [] 0 []
      lkTcX64_f77_fns lkTcX64_f77_hints = .ok lkTcX64_f77_code :=
  compileModuleBudgetRecTablesAuxSupp_of_flat_eq
    (fbfs := [⟨lkTcX64Mat.flat.f77, lkTcX64_f77_mf, lkTcX64_f77_me⟩])
    rfl (by t_kernel_rfl)

theorem lkTcX64_f85_cm :
    compileModuleBudgetRecTablesAuxSupp x64Isa x64LegalTarget 8
      lkTcX64_c41_recSigs lkTcX64_c41_ext [] 0 []
      lkTcX64_f85_fns lkTcX64_f85_hints = .ok lkTcX64_f85_code :=
  compileModuleBudgetRecTablesAuxSupp_of_flat_eq
    (fbfs := [⟨lkTcX64Mat.flat.f85, lkTcX64_f85_mf, lkTcX64_f85_me⟩])
    rfl (by t_kernel_rfl)

theorem lkTcX64_f93_cm :
    compileModuleBudgetRecTablesAuxSupp x64Isa x64LegalTarget 8
      lkTcX64_c41_recSigs lkTcX64_c41_ext [] 0 []
      lkTcX64_f93_fns lkTcX64_f93_hints = .ok lkTcX64_f93_code :=
  compileModuleBudgetRecTablesAuxSupp_of_flat_eq
    (fbfs := [⟨lkTcX64Mat.flat.f93, lkTcX64_f93_mf, lkTcX64_f93_me⟩])
    rfl (by t_kernel_rfl)

end LeanQbeTest.T.Lk3aTypeCheckerX64S5
