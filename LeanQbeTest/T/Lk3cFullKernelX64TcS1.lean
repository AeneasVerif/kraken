/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbeTest.T.Lk3cFullKernelX64TcPlan
import LeanQbe.T.MainCertSccElab
import LeanQbe.T.FlatLemmas

/-! X64 full-kernel `TypeChecker` shard `1/8` (`12` fns). -/

set_option autoImplicit false

public section

namespace LeanQbeTest.T.Lk3cFullKernelX64TcS1

open LeanQbe.T LeanQbe.T.Amd64 LeanQbeTest.T.Lk3cFullKernelX64TcPlan

theorem lkFkTcX64_f1_cm :
    compileModuleTablesAux x64Isa x64LegalTarget 8 lkFkTcX64_c1_ext [] 0 []
      lkFkTcX64_f1_fns lkFkTcX64_f1_hints =
    .ok (lkFkTcX64_f1_code, lkFkTcX64_f1_bnds) :=
  compileModuleTablesAux_of_flat_eq (ffs := lkFkTcX64_f1_flat) rfl
    (by t_kernel_rfl)

theorem lkFkTcX64_f9_cm :
    compileModuleTablesAux x64Isa x64LegalTarget 8 lkFkTcX64_c9_ext [] 0 []
      lkFkTcX64_f9_fns lkFkTcX64_f9_hints =
    .ok (lkFkTcX64_f9_code, lkFkTcX64_f9_bnds) :=
  compileModuleTablesAux_of_flat_eq (ffs := lkFkTcX64_f9_flat) rfl
    (by t_kernel_rfl)

theorem lkFkTcX64_f17_cm :
    compileModuleTablesAux x64Isa x64LegalTarget 8 lkFkTcX64_c17_ext [] 0 []
      lkFkTcX64_f17_fns lkFkTcX64_f17_hints =
    .ok (lkFkTcX64_f17_code, lkFkTcX64_f17_bnds) :=
  compileModuleTablesAux_of_flat_eq (ffs := lkFkTcX64_f17_flat) rfl
    (by t_kernel_rfl)

theorem lkFkTcX64_f25_cm :
    compileModuleTablesAux x64Isa x64LegalTarget 8 lkFkTcX64_c25_ext [] 0 []
      lkFkTcX64_f25_fns lkFkTcX64_f25_hints =
    .ok (lkFkTcX64_f25_code, lkFkTcX64_f25_bnds) :=
  compileModuleTablesAux_of_flat_eq (ffs := lkFkTcX64_f25_flat) rfl
    (by t_kernel_rfl)

theorem lkFkTcX64_f33_cm :
    compileModuleTablesAux x64Isa x64LegalTarget 8 lkFkTcX64_c33_ext [] 0 []
      lkFkTcX64_f33_fns lkFkTcX64_f33_hints =
    .ok (lkFkTcX64_f33_code, lkFkTcX64_f33_bnds) :=
  compileModuleTablesAux_of_flat_eq (ffs := lkFkTcX64_f33_flat) rfl
    (by t_kernel_rfl)

theorem lkFkTcX64_f41_cm :
    compileModuleBudgetRecTablesAuxSupp x64Isa x64LegalTarget 8
      lkFkTcX64_c39_recSigs lkFkTcX64_c39_ext [] 0 []
      lkFkTcX64_f41_fns lkFkTcX64_f41_hints = .ok lkFkTcX64_f41_code :=
  compileModuleBudgetRecTablesAuxSupp_of_flat_eq
    (fbfs := [⟨lkFkTcX64Mat.flat.f41, lkFkTcX64_f41_mf, lkFkTcX64_f41_me⟩])
    rfl (by t_kernel_rfl)

theorem lkFkTcX64_f49_cm :
    compileModuleBudgetRecTablesAuxSupp x64Isa x64LegalTarget 8
      lkFkTcX64_c39_recSigs lkFkTcX64_c39_ext [] 0 []
      lkFkTcX64_f49_fns lkFkTcX64_f49_hints = .ok lkFkTcX64_f49_code :=
  compileModuleBudgetRecTablesAuxSupp_of_flat_eq
    (fbfs := [⟨lkFkTcX64Mat.flat.f49, lkFkTcX64_f49_mf, lkFkTcX64_f49_me⟩])
    rfl (by t_kernel_rfl)

theorem lkFkTcX64_f57_cm :
    compileModuleBudgetRecTablesAuxSupp x64Isa x64LegalTarget 8
      lkFkTcX64_c39_recSigs lkFkTcX64_c39_ext [] 0 []
      lkFkTcX64_f57_fns lkFkTcX64_f57_hints = .ok lkFkTcX64_f57_code :=
  compileModuleBudgetRecTablesAuxSupp_of_flat_eq
    (fbfs := [⟨lkFkTcX64Mat.flat.f57, lkFkTcX64_f57_mf, lkFkTcX64_f57_me⟩])
    rfl (by t_kernel_rfl)

theorem lkFkTcX64_f65_cm :
    compileModuleBudgetRecTablesAuxSupp x64Isa x64LegalTarget 8
      lkFkTcX64_c39_recSigs lkFkTcX64_c39_ext [] 0 []
      lkFkTcX64_f65_fns lkFkTcX64_f65_hints = .ok lkFkTcX64_f65_code :=
  compileModuleBudgetRecTablesAuxSupp_of_flat_eq
    (fbfs := [⟨lkFkTcX64Mat.flat.f65, lkFkTcX64_f65_mf, lkFkTcX64_f65_me⟩])
    rfl (by t_kernel_rfl)

theorem lkFkTcX64_f73_cm :
    compileModuleBudgetRecTablesAuxSupp x64Isa x64LegalTarget 8
      lkFkTcX64_c39_recSigs lkFkTcX64_c39_ext [] 0 []
      lkFkTcX64_f73_fns lkFkTcX64_f73_hints = .ok lkFkTcX64_f73_code :=
  compileModuleBudgetRecTablesAuxSupp_of_flat_eq
    (fbfs := [⟨lkFkTcX64Mat.flat.f73, lkFkTcX64_f73_mf, lkFkTcX64_f73_me⟩])
    rfl (by t_kernel_rfl)

theorem lkFkTcX64_f81_cm :
    compileModuleBudgetRecTablesAuxSupp x64Isa x64LegalTarget 8
      lkFkTcX64_c39_recSigs lkFkTcX64_c39_ext [] 0 []
      lkFkTcX64_f81_fns lkFkTcX64_f81_hints = .ok lkFkTcX64_f81_code :=
  compileModuleBudgetRecTablesAuxSupp_of_flat_eq
    (fbfs := [⟨lkFkTcX64Mat.flat.f81, lkFkTcX64_f81_mf, lkFkTcX64_f81_me⟩])
    rfl (by t_kernel_rfl)

theorem lkFkTcX64_f89_cm :
    compileModuleBudgetRecTablesAuxSupp x64Isa x64LegalTarget 8
      lkFkTcX64_c39_recSigs lkFkTcX64_c39_ext [] 0 []
      lkFkTcX64_f89_fns lkFkTcX64_f89_hints = .ok lkFkTcX64_f89_code :=
  compileModuleBudgetRecTablesAuxSupp_of_flat_eq
    (fbfs := [⟨lkFkTcX64Mat.flat.f89, lkFkTcX64_f89_mf, lkFkTcX64_f89_me⟩])
    rfl (by t_kernel_rfl)

end LeanQbeTest.T.Lk3cFullKernelX64TcS1
