/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbeTest.T.Lk3aTypeCheckerX64Plan
import LeanQbe.T.MainCertSccElab
import LeanQbe.T.FlatLemmas

/-! SysV x86-64 `TypeChecker` kernel-check shard `3/8` (`13` functions). -/

set_option autoImplicit false

public section

namespace LeanQbeTest.T.Lk3aTypeCheckerX64S3

open LeanQbe.T LeanQbe.T.Amd64 LeanQbeTest.T.Lk3aTypeCheckerX64Plan

theorem lkTcX64_f3_cm :
    compileModuleTablesAux x64Isa x64LegalTarget 8 lkTcX64_c3_ext [] 0 []
      lkTcX64_f3_fns lkTcX64_f3_hints =
    .ok (lkTcX64_f3_code, lkTcX64_f3_bnds) :=
  compileModuleTablesAux_of_flat_eq (ffs := lkTcX64_f3_flat) rfl
    (by t_kernel_rfl)

theorem lkTcX64_f11_cm :
    compileModuleTablesAux x64Isa x64LegalTarget 8 lkTcX64_c11_ext [] 0 []
      lkTcX64_f11_fns lkTcX64_f11_hints =
    .ok (lkTcX64_f11_code, lkTcX64_f11_bnds) :=
  compileModuleTablesAux_of_flat_eq (ffs := lkTcX64_f11_flat) rfl
    (by t_kernel_rfl)

theorem lkTcX64_f19_cm :
    compileModuleTablesAux x64Isa x64LegalTarget 8 lkTcX64_c19_ext [] 0 []
      lkTcX64_f19_fns lkTcX64_f19_hints =
    .ok (lkTcX64_f19_code, lkTcX64_f19_bnds) :=
  compileModuleTablesAux_of_flat_eq (ffs := lkTcX64_f19_flat) rfl
    (by t_kernel_rfl)

theorem lkTcX64_f27_cm :
    compileModuleTablesAux x64Isa x64LegalTarget 8 lkTcX64_c27_ext [] 0 []
      lkTcX64_f27_fns lkTcX64_f27_hints =
    .ok (lkTcX64_f27_code, lkTcX64_f27_bnds) :=
  compileModuleTablesAux_of_flat_eq (ffs := lkTcX64_f27_flat) rfl
    (by t_kernel_rfl)

theorem lkTcX64_f35_cm :
    compileModuleTablesAux x64Isa x64LegalTarget 8 lkTcX64_c35_ext [] 0 []
      lkTcX64_f35_fns lkTcX64_f35_hints =
    .ok (lkTcX64_f35_code, lkTcX64_f35_bnds) :=
  compileModuleTablesAux_of_flat_eq (ffs := lkTcX64_f35_flat) rfl
    (by t_kernel_rfl)

theorem lkTcX64_f43_cm :
    compileModuleBudgetRecTablesAuxSupp x64Isa x64LegalTarget 8
      lkTcX64_c41_recSigs lkTcX64_c41_ext [] 0 []
      lkTcX64_f43_fns lkTcX64_f43_hints = .ok lkTcX64_f43_code :=
  compileModuleBudgetRecTablesAuxSupp_of_flat_eq
    (fbfs := [⟨lkTcX64Mat.flat.f43, lkTcX64_f43_mf, lkTcX64_f43_me⟩])
    rfl (by t_kernel_rfl)

theorem lkTcX64_f51_cm :
    compileModuleBudgetRecTablesAuxSupp x64Isa x64LegalTarget 8
      lkTcX64_c41_recSigs lkTcX64_c41_ext [] 0 []
      lkTcX64_f51_fns lkTcX64_f51_hints = .ok lkTcX64_f51_code :=
  compileModuleBudgetRecTablesAuxSupp_of_flat_eq
    (fbfs := [⟨lkTcX64Mat.flat.f51, lkTcX64_f51_mf, lkTcX64_f51_me⟩])
    rfl (by t_kernel_rfl)

theorem lkTcX64_f59_cm :
    compileModuleBudgetRecTablesAuxSupp x64Isa x64LegalTarget 8
      lkTcX64_c41_recSigs lkTcX64_c41_ext [] 0 []
      lkTcX64_f59_fns lkTcX64_f59_hints = .ok lkTcX64_f59_code :=
  compileModuleBudgetRecTablesAuxSupp_of_flat_eq
    (fbfs := [⟨lkTcX64Mat.flat.f59, lkTcX64_f59_mf, lkTcX64_f59_me⟩])
    rfl (by t_kernel_rfl)

theorem lkTcX64_f67_cm :
    compileModuleBudgetRecTablesAuxSupp x64Isa x64LegalTarget 8
      lkTcX64_c41_recSigs lkTcX64_c41_ext [] 0 []
      lkTcX64_f67_fns lkTcX64_f67_hints = .ok lkTcX64_f67_code :=
  compileModuleBudgetRecTablesAuxSupp_of_flat_eq
    (fbfs := [⟨lkTcX64Mat.flat.f67, lkTcX64_f67_mf, lkTcX64_f67_me⟩])
    rfl (by t_kernel_rfl)

theorem lkTcX64_f75_cm :
    compileModuleBudgetRecTablesAuxSupp x64Isa x64LegalTarget 8
      lkTcX64_c41_recSigs lkTcX64_c41_ext [] 0 []
      lkTcX64_f75_fns lkTcX64_f75_hints = .ok lkTcX64_f75_code :=
  compileModuleBudgetRecTablesAuxSupp_of_flat_eq
    (fbfs := [⟨lkTcX64Mat.flat.f75, lkTcX64_f75_mf, lkTcX64_f75_me⟩])
    rfl (by t_kernel_rfl)

theorem lkTcX64_f83_cm :
    compileModuleBudgetRecTablesAuxSupp x64Isa x64LegalTarget 8
      lkTcX64_c41_recSigs lkTcX64_c41_ext [] 0 []
      lkTcX64_f83_fns lkTcX64_f83_hints = .ok lkTcX64_f83_code :=
  compileModuleBudgetRecTablesAuxSupp_of_flat_eq
    (fbfs := [⟨lkTcX64Mat.flat.f83, lkTcX64_f83_mf, lkTcX64_f83_me⟩])
    rfl (by t_kernel_rfl)

theorem lkTcX64_f91_cm :
    compileModuleBudgetRecTablesAuxSupp x64Isa x64LegalTarget 8
      lkTcX64_c41_recSigs lkTcX64_c41_ext [] 0 []
      lkTcX64_f91_fns lkTcX64_f91_hints = .ok lkTcX64_f91_code :=
  compileModuleBudgetRecTablesAuxSupp_of_flat_eq
    (fbfs := [⟨lkTcX64Mat.flat.f91, lkTcX64_f91_mf, lkTcX64_f91_me⟩])
    rfl (by t_kernel_rfl)

theorem lkTcX64_f99_cm :
    compileModuleTablesAux x64Isa x64LegalTarget 8 lkTcX64_c44_ext [] 0 []
      lkTcX64_f99_fns lkTcX64_f99_hints =
    .ok (lkTcX64_f99_code, lkTcX64_f99_bnds) :=
  compileModuleTablesAux_of_flat_eq (ffs := lkTcX64_f99_flat) rfl
    (by t_kernel_rfl)

end LeanQbeTest.T.Lk3aTypeCheckerX64S3
