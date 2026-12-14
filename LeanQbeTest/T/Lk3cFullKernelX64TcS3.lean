/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbeTest.T.Lk3cFullKernelX64TcPlan
import LeanQbe.T.MainCertSccElab
import LeanQbe.T.FlatLemmas

/-! X64 full-kernel `TypeChecker` shard `3/8` (`12` fns). -/

set_option autoImplicit false

public section

namespace LeanQbeTest.T.Lk3cFullKernelX64TcS3

open LeanQbe.T LeanQbe.T.Amd64 LeanQbeTest.T.Lk3cFullKernelX64TcPlan

theorem lkFkTcX64_f3_cm :
    compileModuleTablesAux x64Isa x64LegalTarget 8 lkFkTcX64_c3_ext [] 0 []
      lkFkTcX64_f3_fns lkFkTcX64_f3_hints =
    .ok (lkFkTcX64_f3_code, lkFkTcX64_f3_bnds) :=
  compileModuleTablesAux_of_flat_eq (ffs := lkFkTcX64_f3_flat) rfl
    (by t_kernel_rfl)

theorem lkFkTcX64_f11_cm :
    compileModuleTablesAux x64Isa x64LegalTarget 8 lkFkTcX64_c11_ext [] 0 []
      lkFkTcX64_f11_fns lkFkTcX64_f11_hints =
    .ok (lkFkTcX64_f11_code, lkFkTcX64_f11_bnds) :=
  compileModuleTablesAux_of_flat_eq (ffs := lkFkTcX64_f11_flat) rfl
    (by t_kernel_rfl)

theorem lkFkTcX64_f19_cm :
    compileModuleTablesAux x64Isa x64LegalTarget 8 lkFkTcX64_c19_ext [] 0 []
      lkFkTcX64_f19_fns lkFkTcX64_f19_hints =
    .ok (lkFkTcX64_f19_code, lkFkTcX64_f19_bnds) :=
  compileModuleTablesAux_of_flat_eq (ffs := lkFkTcX64_f19_flat) rfl
    (by t_kernel_rfl)

theorem lkFkTcX64_f27_cm :
    compileModuleTablesAux x64Isa x64LegalTarget 8 lkFkTcX64_c27_ext [] 0 []
      lkFkTcX64_f27_fns lkFkTcX64_f27_hints =
    .ok (lkFkTcX64_f27_code, lkFkTcX64_f27_bnds) :=
  compileModuleTablesAux_of_flat_eq (ffs := lkFkTcX64_f27_flat) rfl
    (by t_kernel_rfl)

theorem lkFkTcX64_f35_cm :
    compileModuleTablesAux x64Isa x64LegalTarget 8 lkFkTcX64_c35_ext [] 0 []
      lkFkTcX64_f35_fns lkFkTcX64_f35_hints =
    .ok (lkFkTcX64_f35_code, lkFkTcX64_f35_bnds) :=
  compileModuleTablesAux_of_flat_eq (ffs := lkFkTcX64_f35_flat) rfl
    (by t_kernel_rfl)

theorem lkFkTcX64_f43_cm :
    compileModuleBudgetRecTablesAuxSupp x64Isa x64LegalTarget 8
      lkFkTcX64_c39_recSigs lkFkTcX64_c39_ext [] 0 []
      lkFkTcX64_f43_fns lkFkTcX64_f43_hints = .ok lkFkTcX64_f43_code :=
  compileModuleBudgetRecTablesAuxSupp_of_flat_eq
    (fbfs := [⟨lkFkTcX64Mat.flat.f43, lkFkTcX64_f43_mf, lkFkTcX64_f43_me⟩])
    rfl (by t_kernel_rfl)

theorem lkFkTcX64_f51_cm :
    compileModuleBudgetRecTablesAuxSupp x64Isa x64LegalTarget 8
      lkFkTcX64_c39_recSigs lkFkTcX64_c39_ext [] 0 []
      lkFkTcX64_f51_fns lkFkTcX64_f51_hints = .ok lkFkTcX64_f51_code :=
  compileModuleBudgetRecTablesAuxSupp_of_flat_eq
    (fbfs := [⟨lkFkTcX64Mat.flat.f51, lkFkTcX64_f51_mf, lkFkTcX64_f51_me⟩])
    rfl (by t_kernel_rfl)

theorem lkFkTcX64_f59_cm :
    compileModuleBudgetRecTablesAuxSupp x64Isa x64LegalTarget 8
      lkFkTcX64_c39_recSigs lkFkTcX64_c39_ext [] 0 []
      lkFkTcX64_f59_fns lkFkTcX64_f59_hints = .ok lkFkTcX64_f59_code :=
  compileModuleBudgetRecTablesAuxSupp_of_flat_eq
    (fbfs := [⟨lkFkTcX64Mat.flat.f59, lkFkTcX64_f59_mf, lkFkTcX64_f59_me⟩])
    rfl (by t_kernel_rfl)

theorem lkFkTcX64_f67_cm :
    compileModuleBudgetRecTablesAuxSupp x64Isa x64LegalTarget 8
      lkFkTcX64_c39_recSigs lkFkTcX64_c39_ext [] 0 []
      lkFkTcX64_f67_fns lkFkTcX64_f67_hints = .ok lkFkTcX64_f67_code :=
  compileModuleBudgetRecTablesAuxSupp_of_flat_eq
    (fbfs := [⟨lkFkTcX64Mat.flat.f67, lkFkTcX64_f67_mf, lkFkTcX64_f67_me⟩])
    rfl (by t_kernel_rfl)

theorem lkFkTcX64_f75_cm :
    compileModuleBudgetRecTablesAuxSupp x64Isa x64LegalTarget 8
      lkFkTcX64_c39_recSigs lkFkTcX64_c39_ext [] 0 []
      lkFkTcX64_f75_fns lkFkTcX64_f75_hints = .ok lkFkTcX64_f75_code :=
  compileModuleBudgetRecTablesAuxSupp_of_flat_eq
    (fbfs := [⟨lkFkTcX64Mat.flat.f75, lkFkTcX64_f75_mf, lkFkTcX64_f75_me⟩])
    rfl (by t_kernel_rfl)

theorem lkFkTcX64_f83_cm :
    compileModuleBudgetRecTablesAuxSupp x64Isa x64LegalTarget 8
      lkFkTcX64_c39_recSigs lkFkTcX64_c39_ext [] 0 []
      lkFkTcX64_f83_fns lkFkTcX64_f83_hints = .ok lkFkTcX64_f83_code :=
  compileModuleBudgetRecTablesAuxSupp_of_flat_eq
    (fbfs := [⟨lkFkTcX64Mat.flat.f83, lkFkTcX64_f83_mf, lkFkTcX64_f83_me⟩])
    rfl (by t_kernel_rfl)

theorem lkFkTcX64_f91_cm :
    compileModuleBudgetRecTablesAuxSupp x64Isa x64LegalTarget 8
      lkFkTcX64_c39_recSigs lkFkTcX64_c39_ext [] 0 []
      lkFkTcX64_f91_fns lkFkTcX64_f91_hints = .ok lkFkTcX64_f91_code :=
  compileModuleBudgetRecTablesAuxSupp_of_flat_eq
    (fbfs := [⟨lkFkTcX64Mat.flat.f91, lkFkTcX64_f91_mf, lkFkTcX64_f91_me⟩])
    rfl (by t_kernel_rfl)

end LeanQbeTest.T.Lk3cFullKernelX64TcS3
