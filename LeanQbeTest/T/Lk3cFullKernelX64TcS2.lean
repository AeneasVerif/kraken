/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbeTest.T.Lk3cFullKernelX64TcPlan
import LeanQbe.T.MainCertSccElab
import LeanQbe.T.FlatLemmas

/-! X64 full-kernel `TypeChecker` shard `2/8` (`12` fns). -/

set_option autoImplicit false

public section

namespace LeanQbeTest.T.Lk3cFullKernelX64TcS2

open LeanQbe.T LeanQbe.T.Amd64 LeanQbeTest.T.Lk3cFullKernelX64TcPlan

theorem lkFkTcX64_f2_cm :
    compileModuleTablesAux x64Isa x64LegalTarget 8 lkFkTcX64_c2_ext [] 0 []
      lkFkTcX64_f2_fns lkFkTcX64_f2_hints =
    .ok (lkFkTcX64_f2_code, lkFkTcX64_f2_bnds) :=
  compileModuleTablesAux_of_flat_eq (ffs := lkFkTcX64_f2_flat) rfl
    (by t_kernel_rfl)

theorem lkFkTcX64_f10_cm :
    compileModuleTablesAux x64Isa x64LegalTarget 8 lkFkTcX64_c10_ext [] 0 []
      lkFkTcX64_f10_fns lkFkTcX64_f10_hints =
    .ok (lkFkTcX64_f10_code, lkFkTcX64_f10_bnds) :=
  compileModuleTablesAux_of_flat_eq (ffs := lkFkTcX64_f10_flat) rfl
    (by t_kernel_rfl)

theorem lkFkTcX64_f18_cm :
    compileModuleTablesAux x64Isa x64LegalTarget 8 lkFkTcX64_c18_ext [] 0 []
      lkFkTcX64_f18_fns lkFkTcX64_f18_hints =
    .ok (lkFkTcX64_f18_code, lkFkTcX64_f18_bnds) :=
  compileModuleTablesAux_of_flat_eq (ffs := lkFkTcX64_f18_flat) rfl
    (by t_kernel_rfl)

theorem lkFkTcX64_f26_cm :
    compileModuleTablesAux x64Isa x64LegalTarget 8 lkFkTcX64_c26_ext [] 0 []
      lkFkTcX64_f26_fns lkFkTcX64_f26_hints =
    .ok (lkFkTcX64_f26_code, lkFkTcX64_f26_bnds) :=
  compileModuleTablesAux_of_flat_eq (ffs := lkFkTcX64_f26_flat) rfl
    (by t_kernel_rfl)

theorem lkFkTcX64_f34_cm :
    compileModuleTablesAux x64Isa x64LegalTarget 8 lkFkTcX64_c34_ext [] 0 []
      lkFkTcX64_f34_fns lkFkTcX64_f34_hints =
    .ok (lkFkTcX64_f34_code, lkFkTcX64_f34_bnds) :=
  compileModuleTablesAux_of_flat_eq (ffs := lkFkTcX64_f34_flat) rfl
    (by t_kernel_rfl)

theorem lkFkTcX64_f42_cm :
    compileModuleBudgetRecTablesAuxSupp x64Isa x64LegalTarget 8
      lkFkTcX64_c39_recSigs lkFkTcX64_c39_ext [] 0 []
      lkFkTcX64_f42_fns lkFkTcX64_f42_hints = .ok lkFkTcX64_f42_code :=
  compileModuleBudgetRecTablesAuxSupp_of_flat_eq
    (fbfs := [⟨lkFkTcX64Mat.flat.f42, lkFkTcX64_f42_mf, lkFkTcX64_f42_me⟩])
    rfl (by t_kernel_rfl)

theorem lkFkTcX64_f50_cm :
    compileModuleBudgetRecTablesAuxSupp x64Isa x64LegalTarget 8
      lkFkTcX64_c39_recSigs lkFkTcX64_c39_ext [] 0 []
      lkFkTcX64_f50_fns lkFkTcX64_f50_hints = .ok lkFkTcX64_f50_code :=
  compileModuleBudgetRecTablesAuxSupp_of_flat_eq
    (fbfs := [⟨lkFkTcX64Mat.flat.f50, lkFkTcX64_f50_mf, lkFkTcX64_f50_me⟩])
    rfl (by t_kernel_rfl)

theorem lkFkTcX64_f58_cm :
    compileModuleBudgetRecTablesAuxSupp x64Isa x64LegalTarget 8
      lkFkTcX64_c39_recSigs lkFkTcX64_c39_ext [] 0 []
      lkFkTcX64_f58_fns lkFkTcX64_f58_hints = .ok lkFkTcX64_f58_code :=
  compileModuleBudgetRecTablesAuxSupp_of_flat_eq
    (fbfs := [⟨lkFkTcX64Mat.flat.f58, lkFkTcX64_f58_mf, lkFkTcX64_f58_me⟩])
    rfl (by t_kernel_rfl)

theorem lkFkTcX64_f66_cm :
    compileModuleBudgetRecTablesAuxSupp x64Isa x64LegalTarget 8
      lkFkTcX64_c39_recSigs lkFkTcX64_c39_ext [] 0 []
      lkFkTcX64_f66_fns lkFkTcX64_f66_hints = .ok lkFkTcX64_f66_code :=
  compileModuleBudgetRecTablesAuxSupp_of_flat_eq
    (fbfs := [⟨lkFkTcX64Mat.flat.f66, lkFkTcX64_f66_mf, lkFkTcX64_f66_me⟩])
    rfl (by t_kernel_rfl)

theorem lkFkTcX64_f74_cm :
    compileModuleBudgetRecTablesAuxSupp x64Isa x64LegalTarget 8
      lkFkTcX64_c39_recSigs lkFkTcX64_c39_ext [] 0 []
      lkFkTcX64_f74_fns lkFkTcX64_f74_hints = .ok lkFkTcX64_f74_code :=
  compileModuleBudgetRecTablesAuxSupp_of_flat_eq
    (fbfs := [⟨lkFkTcX64Mat.flat.f74, lkFkTcX64_f74_mf, lkFkTcX64_f74_me⟩])
    rfl (by t_kernel_rfl)

theorem lkFkTcX64_f82_cm :
    compileModuleBudgetRecTablesAuxSupp x64Isa x64LegalTarget 8
      lkFkTcX64_c39_recSigs lkFkTcX64_c39_ext [] 0 []
      lkFkTcX64_f82_fns lkFkTcX64_f82_hints = .ok lkFkTcX64_f82_code :=
  compileModuleBudgetRecTablesAuxSupp_of_flat_eq
    (fbfs := [⟨lkFkTcX64Mat.flat.f82, lkFkTcX64_f82_mf, lkFkTcX64_f82_me⟩])
    rfl (by t_kernel_rfl)

theorem lkFkTcX64_f90_cm :
    compileModuleBudgetRecTablesAuxSupp x64Isa x64LegalTarget 8
      lkFkTcX64_c39_recSigs lkFkTcX64_c39_ext [] 0 []
      lkFkTcX64_f90_fns lkFkTcX64_f90_hints = .ok lkFkTcX64_f90_code :=
  compileModuleBudgetRecTablesAuxSupp_of_flat_eq
    (fbfs := [⟨lkFkTcX64Mat.flat.f90, lkFkTcX64_f90_mf, lkFkTcX64_f90_me⟩])
    rfl (by t_kernel_rfl)

end LeanQbeTest.T.Lk3cFullKernelX64TcS2
