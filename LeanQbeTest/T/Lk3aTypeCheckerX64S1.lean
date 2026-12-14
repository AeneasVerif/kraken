/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbeTest.T.Lk3aTypeCheckerX64Plan
import LeanQbe.T.MainCertSccElab
import LeanQbe.T.FlatLemmas

/-! SysV x86-64 `TypeChecker` kernel-check shard `1/8` (`13` functions). -/

set_option autoImplicit false

public section

namespace LeanQbeTest.T.Lk3aTypeCheckerX64S1

open LeanQbe.T LeanQbe.T.Amd64 LeanQbeTest.T.Lk3aTypeCheckerX64Plan

theorem lkTcX64_f1_cm :
    compileModuleTablesAux x64Isa x64LegalTarget 8 lkTcX64_c1_ext [] 0 []
      lkTcX64_f1_fns lkTcX64_f1_hints =
    .ok (lkTcX64_f1_code, lkTcX64_f1_bnds) :=
  compileModuleTablesAux_of_flat_eq (ffs := lkTcX64_f1_flat) rfl
    (by t_kernel_rfl)

theorem lkTcX64_f9_cm :
    compileModuleTablesAux x64Isa x64LegalTarget 8 lkTcX64_c9_ext [] 0 []
      lkTcX64_f9_fns lkTcX64_f9_hints =
    .ok (lkTcX64_f9_code, lkTcX64_f9_bnds) :=
  compileModuleTablesAux_of_flat_eq (ffs := lkTcX64_f9_flat) rfl
    (by t_kernel_rfl)

theorem lkTcX64_f17_cm :
    compileModuleTablesAux x64Isa x64LegalTarget 8 lkTcX64_c17_ext [] 0 []
      lkTcX64_f17_fns lkTcX64_f17_hints =
    .ok (lkTcX64_f17_code, lkTcX64_f17_bnds) :=
  compileModuleTablesAux_of_flat_eq (ffs := lkTcX64_f17_flat) rfl
    (by t_kernel_rfl)

theorem lkTcX64_f25_cm :
    compileModuleTablesAux x64Isa x64LegalTarget 8 lkTcX64_c25_ext [] 0 []
      lkTcX64_f25_fns lkTcX64_f25_hints =
    .ok (lkTcX64_f25_code, lkTcX64_f25_bnds) :=
  compileModuleTablesAux_of_flat_eq (ffs := lkTcX64_f25_flat) rfl
    (by t_kernel_rfl)

theorem lkTcX64_f33_cm :
    compileModuleTablesAux x64Isa x64LegalTarget 8 lkTcX64_c33_ext [] 0 []
      lkTcX64_f33_fns lkTcX64_f33_hints =
    .ok (lkTcX64_f33_code, lkTcX64_f33_bnds) :=
  compileModuleTablesAux_of_flat_eq (ffs := lkTcX64_f33_flat) rfl
    (by t_kernel_rfl)

theorem lkTcX64_f41_cm :
    compileModuleBudgetRecTablesAuxSupp x64Isa x64LegalTarget 8
      lkTcX64_c41_recSigs lkTcX64_c41_ext [] 0 []
      lkTcX64_f41_fns lkTcX64_f41_hints = .ok lkTcX64_f41_code :=
  compileModuleBudgetRecTablesAuxSupp_of_flat_eq
    (fbfs := [⟨lkTcX64Mat.flat.f41, lkTcX64_f41_mf, lkTcX64_f41_me⟩])
    rfl (by t_kernel_rfl)

theorem lkTcX64_f49_cm :
    compileModuleBudgetRecTablesAuxSupp x64Isa x64LegalTarget 8
      lkTcX64_c41_recSigs lkTcX64_c41_ext [] 0 []
      lkTcX64_f49_fns lkTcX64_f49_hints = .ok lkTcX64_f49_code :=
  compileModuleBudgetRecTablesAuxSupp_of_flat_eq
    (fbfs := [⟨lkTcX64Mat.flat.f49, lkTcX64_f49_mf, lkTcX64_f49_me⟩])
    rfl (by t_kernel_rfl)

theorem lkTcX64_f57_cm :
    compileModuleBudgetRecTablesAuxSupp x64Isa x64LegalTarget 8
      lkTcX64_c41_recSigs lkTcX64_c41_ext [] 0 []
      lkTcX64_f57_fns lkTcX64_f57_hints = .ok lkTcX64_f57_code :=
  compileModuleBudgetRecTablesAuxSupp_of_flat_eq
    (fbfs := [⟨lkTcX64Mat.flat.f57, lkTcX64_f57_mf, lkTcX64_f57_me⟩])
    rfl (by t_kernel_rfl)

theorem lkTcX64_f65_cm :
    compileModuleBudgetRecTablesAuxSupp x64Isa x64LegalTarget 8
      lkTcX64_c41_recSigs lkTcX64_c41_ext [] 0 []
      lkTcX64_f65_fns lkTcX64_f65_hints = .ok lkTcX64_f65_code :=
  compileModuleBudgetRecTablesAuxSupp_of_flat_eq
    (fbfs := [⟨lkTcX64Mat.flat.f65, lkTcX64_f65_mf, lkTcX64_f65_me⟩])
    rfl (by t_kernel_rfl)

theorem lkTcX64_f73_cm :
    compileModuleBudgetRecTablesAuxSupp x64Isa x64LegalTarget 8
      lkTcX64_c41_recSigs lkTcX64_c41_ext [] 0 []
      lkTcX64_f73_fns lkTcX64_f73_hints = .ok lkTcX64_f73_code :=
  compileModuleBudgetRecTablesAuxSupp_of_flat_eq
    (fbfs := [⟨lkTcX64Mat.flat.f73, lkTcX64_f73_mf, lkTcX64_f73_me⟩])
    rfl (by t_kernel_rfl)

theorem lkTcX64_f81_cm :
    compileModuleBudgetRecTablesAuxSupp x64Isa x64LegalTarget 8
      lkTcX64_c41_recSigs lkTcX64_c41_ext [] 0 []
      lkTcX64_f81_fns lkTcX64_f81_hints = .ok lkTcX64_f81_code :=
  compileModuleBudgetRecTablesAuxSupp_of_flat_eq
    (fbfs := [⟨lkTcX64Mat.flat.f81, lkTcX64_f81_mf, lkTcX64_f81_me⟩])
    rfl (by t_kernel_rfl)

theorem lkTcX64_f89_cm :
    compileModuleBudgetRecTablesAuxSupp x64Isa x64LegalTarget 8
      lkTcX64_c41_recSigs lkTcX64_c41_ext [] 0 []
      lkTcX64_f89_fns lkTcX64_f89_hints = .ok lkTcX64_f89_code :=
  compileModuleBudgetRecTablesAuxSupp_of_flat_eq
    (fbfs := [⟨lkTcX64Mat.flat.f89, lkTcX64_f89_mf, lkTcX64_f89_me⟩])
    rfl (by t_kernel_rfl)

theorem lkTcX64_f97_cm :
    compileModuleTablesAux x64Isa x64LegalTarget 8 lkTcX64_c42_ext [] 0 []
      lkTcX64_f97_fns lkTcX64_f97_hints =
    .ok (lkTcX64_f97_code, lkTcX64_f97_bnds) :=
  compileModuleTablesAux_of_flat_eq (ffs := lkTcX64_f97_flat) rfl
    (by t_kernel_rfl)

end LeanQbeTest.T.Lk3aTypeCheckerX64S1
