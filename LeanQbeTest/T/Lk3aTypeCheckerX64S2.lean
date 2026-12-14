/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbeTest.T.Lk3aTypeCheckerX64Plan
import LeanQbe.T.MainCertSccElab
import LeanQbe.T.FlatLemmas

/-! SysV x86-64 `TypeChecker` kernel-check shard `2/8` (`13` functions). -/

set_option autoImplicit false

public section

namespace LeanQbeTest.T.Lk3aTypeCheckerX64S2

open LeanQbe.T LeanQbe.T.Amd64 LeanQbeTest.T.Lk3aTypeCheckerX64Plan

theorem lkTcX64_f2_cm :
    compileModuleTablesAux x64Isa x64LegalTarget 8 lkTcX64_c2_ext [] 0 []
      lkTcX64_f2_fns lkTcX64_f2_hints =
    .ok (lkTcX64_f2_code, lkTcX64_f2_bnds) :=
  compileModuleTablesAux_of_flat_eq (ffs := lkTcX64_f2_flat) rfl
    (by t_kernel_rfl)

theorem lkTcX64_f10_cm :
    compileModuleTablesAux x64Isa x64LegalTarget 8 lkTcX64_c10_ext [] 0 []
      lkTcX64_f10_fns lkTcX64_f10_hints =
    .ok (lkTcX64_f10_code, lkTcX64_f10_bnds) :=
  compileModuleTablesAux_of_flat_eq (ffs := lkTcX64_f10_flat) rfl
    (by t_kernel_rfl)

theorem lkTcX64_f18_cm :
    compileModuleTablesAux x64Isa x64LegalTarget 8 lkTcX64_c18_ext [] 0 []
      lkTcX64_f18_fns lkTcX64_f18_hints =
    .ok (lkTcX64_f18_code, lkTcX64_f18_bnds) :=
  compileModuleTablesAux_of_flat_eq (ffs := lkTcX64_f18_flat) rfl
    (by t_kernel_rfl)

theorem lkTcX64_f26_cm :
    compileModuleTablesAux x64Isa x64LegalTarget 8 lkTcX64_c26_ext [] 0 []
      lkTcX64_f26_fns lkTcX64_f26_hints =
    .ok (lkTcX64_f26_code, lkTcX64_f26_bnds) :=
  compileModuleTablesAux_of_flat_eq (ffs := lkTcX64_f26_flat) rfl
    (by t_kernel_rfl)

theorem lkTcX64_f34_cm :
    compileModuleTablesAux x64Isa x64LegalTarget 8 lkTcX64_c34_ext [] 0 []
      lkTcX64_f34_fns lkTcX64_f34_hints =
    .ok (lkTcX64_f34_code, lkTcX64_f34_bnds) :=
  compileModuleTablesAux_of_flat_eq (ffs := lkTcX64_f34_flat) rfl
    (by t_kernel_rfl)

theorem lkTcX64_f42_cm :
    compileModuleBudgetRecTablesAuxSupp x64Isa x64LegalTarget 8
      lkTcX64_c41_recSigs lkTcX64_c41_ext [] 0 []
      lkTcX64_f42_fns lkTcX64_f42_hints = .ok lkTcX64_f42_code :=
  compileModuleBudgetRecTablesAuxSupp_of_flat_eq
    (fbfs := [⟨lkTcX64Mat.flat.f42, lkTcX64_f42_mf, lkTcX64_f42_me⟩])
    rfl (by t_kernel_rfl)

theorem lkTcX64_f50_cm :
    compileModuleBudgetRecTablesAuxSupp x64Isa x64LegalTarget 8
      lkTcX64_c41_recSigs lkTcX64_c41_ext [] 0 []
      lkTcX64_f50_fns lkTcX64_f50_hints = .ok lkTcX64_f50_code :=
  compileModuleBudgetRecTablesAuxSupp_of_flat_eq
    (fbfs := [⟨lkTcX64Mat.flat.f50, lkTcX64_f50_mf, lkTcX64_f50_me⟩])
    rfl (by t_kernel_rfl)

theorem lkTcX64_f58_cm :
    compileModuleBudgetRecTablesAuxSupp x64Isa x64LegalTarget 8
      lkTcX64_c41_recSigs lkTcX64_c41_ext [] 0 []
      lkTcX64_f58_fns lkTcX64_f58_hints = .ok lkTcX64_f58_code :=
  compileModuleBudgetRecTablesAuxSupp_of_flat_eq
    (fbfs := [⟨lkTcX64Mat.flat.f58, lkTcX64_f58_mf, lkTcX64_f58_me⟩])
    rfl (by t_kernel_rfl)

theorem lkTcX64_f66_cm :
    compileModuleBudgetRecTablesAuxSupp x64Isa x64LegalTarget 8
      lkTcX64_c41_recSigs lkTcX64_c41_ext [] 0 []
      lkTcX64_f66_fns lkTcX64_f66_hints = .ok lkTcX64_f66_code :=
  compileModuleBudgetRecTablesAuxSupp_of_flat_eq
    (fbfs := [⟨lkTcX64Mat.flat.f66, lkTcX64_f66_mf, lkTcX64_f66_me⟩])
    rfl (by t_kernel_rfl)

theorem lkTcX64_f74_cm :
    compileModuleBudgetRecTablesAuxSupp x64Isa x64LegalTarget 8
      lkTcX64_c41_recSigs lkTcX64_c41_ext [] 0 []
      lkTcX64_f74_fns lkTcX64_f74_hints = .ok lkTcX64_f74_code :=
  compileModuleBudgetRecTablesAuxSupp_of_flat_eq
    (fbfs := [⟨lkTcX64Mat.flat.f74, lkTcX64_f74_mf, lkTcX64_f74_me⟩])
    rfl (by t_kernel_rfl)

theorem lkTcX64_f82_cm :
    compileModuleBudgetRecTablesAuxSupp x64Isa x64LegalTarget 8
      lkTcX64_c41_recSigs lkTcX64_c41_ext [] 0 []
      lkTcX64_f82_fns lkTcX64_f82_hints = .ok lkTcX64_f82_code :=
  compileModuleBudgetRecTablesAuxSupp_of_flat_eq
    (fbfs := [⟨lkTcX64Mat.flat.f82, lkTcX64_f82_mf, lkTcX64_f82_me⟩])
    rfl (by t_kernel_rfl)

theorem lkTcX64_f90_cm :
    compileModuleBudgetRecTablesAuxSupp x64Isa x64LegalTarget 8
      lkTcX64_c41_recSigs lkTcX64_c41_ext [] 0 []
      lkTcX64_f90_fns lkTcX64_f90_hints = .ok lkTcX64_f90_code :=
  compileModuleBudgetRecTablesAuxSupp_of_flat_eq
    (fbfs := [⟨lkTcX64Mat.flat.f90, lkTcX64_f90_mf, lkTcX64_f90_me⟩])
    rfl (by t_kernel_rfl)

theorem lkTcX64_f98_cm :
    compileModuleTablesAux x64Isa x64LegalTarget 8 lkTcX64_c45_ext [] 0 []
      lkTcX64_f98_fns lkTcX64_f98_hints =
    .ok (lkTcX64_f98_code, lkTcX64_f98_bnds) :=
  compileModuleTablesAux_of_flat_eq (ffs := lkTcX64_f98_flat) rfl
    (by t_kernel_rfl)

end LeanQbeTest.T.Lk3aTypeCheckerX64S2
