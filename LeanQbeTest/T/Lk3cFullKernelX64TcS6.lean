/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbeTest.T.Lk3cFullKernelX64TcPlan
import LeanQbe.T.MainCertSccElab
import LeanQbe.T.FlatLemmas

/-! X64 full-kernel `TypeChecker` shard `6/8` (`12` fns). -/

set_option autoImplicit false

public section

namespace LeanQbeTest.T.Lk3cFullKernelX64TcS6

open LeanQbe.T LeanQbe.T.Amd64 LeanQbeTest.T.Lk3cFullKernelX64TcPlan

theorem lkFkTcX64_f6_cm :
    compileModuleTablesAux x64Isa x64LegalTarget 8 lkFkTcX64_c6_ext [] 0 []
      lkFkTcX64_f6_fns lkFkTcX64_f6_hints =
    .ok (lkFkTcX64_f6_code, lkFkTcX64_f6_bnds) :=
  compileModuleTablesAux_of_flat_eq (ffs := lkFkTcX64_f6_flat) rfl
    (by t_kernel_rfl)

theorem lkFkTcX64_f14_cm :
    compileModuleTablesAux x64Isa x64LegalTarget 8 lkFkTcX64_c14_ext [] 0 []
      lkFkTcX64_f14_fns lkFkTcX64_f14_hints =
    .ok (lkFkTcX64_f14_code, lkFkTcX64_f14_bnds) :=
  compileModuleTablesAux_of_flat_eq (ffs := lkFkTcX64_f14_flat) rfl
    (by t_kernel_rfl)

theorem lkFkTcX64_f22_cm :
    compileModuleTablesAux x64Isa x64LegalTarget 8 lkFkTcX64_c22_ext [] 0 []
      lkFkTcX64_f22_fns lkFkTcX64_f22_hints =
    .ok (lkFkTcX64_f22_code, lkFkTcX64_f22_bnds) :=
  compileModuleTablesAux_of_flat_eq (ffs := lkFkTcX64_f22_flat) rfl
    (by t_kernel_rfl)

theorem lkFkTcX64_f30_cm :
    compileModuleTablesAux x64Isa x64LegalTarget 8 lkFkTcX64_c30_ext [] 0 []
      lkFkTcX64_f30_fns lkFkTcX64_f30_hints =
    .ok (lkFkTcX64_f30_code, lkFkTcX64_f30_bnds) :=
  compileModuleTablesAux_of_flat_eq (ffs := lkFkTcX64_f30_flat) rfl
    (by t_kernel_rfl)

theorem lkFkTcX64_f38_cm :
    compileModuleTablesAux x64Isa x64LegalTarget 8 lkFkTcX64_c38_ext [] 0 []
      lkFkTcX64_f38_fns lkFkTcX64_f38_hints =
    .ok (lkFkTcX64_f38_code, lkFkTcX64_f38_bnds) :=
  compileModuleTablesAux_of_flat_eq (ffs := lkFkTcX64_f38_flat) rfl
    (by t_kernel_rfl)

theorem lkFkTcX64_f46_cm :
    compileModuleBudgetRecTablesAuxSupp x64Isa x64LegalTarget 8
      lkFkTcX64_c39_recSigs lkFkTcX64_c39_ext [] 0 []
      lkFkTcX64_f46_fns lkFkTcX64_f46_hints = .ok lkFkTcX64_f46_code :=
  compileModuleBudgetRecTablesAuxSupp_of_flat_eq
    (fbfs := [⟨lkFkTcX64Mat.flat.f46, lkFkTcX64_f46_mf, lkFkTcX64_f46_me⟩])
    rfl (by t_kernel_rfl)

theorem lkFkTcX64_f54_cm :
    compileModuleBudgetRecTablesAuxSupp x64Isa x64LegalTarget 8
      lkFkTcX64_c39_recSigs lkFkTcX64_c39_ext [] 0 []
      lkFkTcX64_f54_fns lkFkTcX64_f54_hints = .ok lkFkTcX64_f54_code :=
  compileModuleBudgetRecTablesAuxSupp_of_flat_eq
    (fbfs := [⟨lkFkTcX64Mat.flat.f54, lkFkTcX64_f54_mf, lkFkTcX64_f54_me⟩])
    rfl (by t_kernel_rfl)

theorem lkFkTcX64_f62_cm :
    compileModuleBudgetRecTablesAuxSupp x64Isa x64LegalTarget 8
      lkFkTcX64_c39_recSigs lkFkTcX64_c39_ext [] 0 []
      lkFkTcX64_f62_fns lkFkTcX64_f62_hints = .ok lkFkTcX64_f62_code :=
  compileModuleBudgetRecTablesAuxSupp_of_flat_eq
    (fbfs := [⟨lkFkTcX64Mat.flat.f62, lkFkTcX64_f62_mf, lkFkTcX64_f62_me⟩])
    rfl (by t_kernel_rfl)

theorem lkFkTcX64_f70_cm :
    compileModuleBudgetRecTablesAuxSupp x64Isa x64LegalTarget 8
      lkFkTcX64_c39_recSigs lkFkTcX64_c39_ext [] 0 []
      lkFkTcX64_f70_fns lkFkTcX64_f70_hints = .ok lkFkTcX64_f70_code :=
  compileModuleBudgetRecTablesAuxSupp_of_flat_eq
    (fbfs := [⟨lkFkTcX64Mat.flat.f70, lkFkTcX64_f70_mf, lkFkTcX64_f70_me⟩])
    rfl (by t_kernel_rfl)

theorem lkFkTcX64_f78_cm :
    compileModuleBudgetRecTablesAuxSupp x64Isa x64LegalTarget 8
      lkFkTcX64_c39_recSigs lkFkTcX64_c39_ext [] 0 []
      lkFkTcX64_f78_fns lkFkTcX64_f78_hints = .ok lkFkTcX64_f78_code :=
  compileModuleBudgetRecTablesAuxSupp_of_flat_eq
    (fbfs := [⟨lkFkTcX64Mat.flat.f78, lkFkTcX64_f78_mf, lkFkTcX64_f78_me⟩])
    rfl (by t_kernel_rfl)

theorem lkFkTcX64_f86_cm :
    compileModuleBudgetRecTablesAuxSupp x64Isa x64LegalTarget 8
      lkFkTcX64_c39_recSigs lkFkTcX64_c39_ext [] 0 []
      lkFkTcX64_f86_fns lkFkTcX64_f86_hints = .ok lkFkTcX64_f86_code :=
  compileModuleBudgetRecTablesAuxSupp_of_flat_eq
    (fbfs := [⟨lkFkTcX64Mat.flat.f86, lkFkTcX64_f86_mf, lkFkTcX64_f86_me⟩])
    rfl (by t_kernel_rfl)

theorem lkFkTcX64_f94_cm :
    compileModuleTablesAux x64Isa x64LegalTarget 8 lkFkTcX64_c41_ext [] 0 []
      lkFkTcX64_f94_fns lkFkTcX64_f94_hints =
    .ok (lkFkTcX64_f94_code, lkFkTcX64_f94_bnds) :=
  compileModuleTablesAux_of_flat_eq (ffs := lkFkTcX64_f94_flat) rfl
    (by t_kernel_rfl)

end LeanQbeTest.T.Lk3cFullKernelX64TcS6
