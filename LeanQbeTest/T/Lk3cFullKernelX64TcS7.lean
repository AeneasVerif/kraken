/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbeTest.T.Lk3cFullKernelX64TcPlan
import LeanQbe.T.MainCertSccElab
import LeanQbe.T.FlatLemmas

/-! X64 full-kernel `TypeChecker` shard `7/8` (`12` fns). -/

set_option autoImplicit false

public section

namespace LeanQbeTest.T.Lk3cFullKernelX64TcS7

open LeanQbe.T LeanQbe.T.Amd64 LeanQbeTest.T.Lk3cFullKernelX64TcPlan

theorem lkFkTcX64_f7_cm :
    compileModuleTablesAux x64Isa x64LegalTarget 8 lkFkTcX64_c7_ext [] 0 []
      lkFkTcX64_f7_fns lkFkTcX64_f7_hints =
    .ok (lkFkTcX64_f7_code, lkFkTcX64_f7_bnds) :=
  compileModuleTablesAux_of_flat_eq (ffs := lkFkTcX64_f7_flat) rfl
    (by t_kernel_rfl)

theorem lkFkTcX64_f15_cm :
    compileModuleTablesAux x64Isa x64LegalTarget 8 lkFkTcX64_c15_ext [] 0 []
      lkFkTcX64_f15_fns lkFkTcX64_f15_hints =
    .ok (lkFkTcX64_f15_code, lkFkTcX64_f15_bnds) :=
  compileModuleTablesAux_of_flat_eq (ffs := lkFkTcX64_f15_flat) rfl
    (by t_kernel_rfl)

theorem lkFkTcX64_f23_cm :
    compileModuleTablesAux x64Isa x64LegalTarget 8 lkFkTcX64_c23_ext [] 0 []
      lkFkTcX64_f23_fns lkFkTcX64_f23_hints =
    .ok (lkFkTcX64_f23_code, lkFkTcX64_f23_bnds) :=
  compileModuleTablesAux_of_flat_eq (ffs := lkFkTcX64_f23_flat) rfl
    (by t_kernel_rfl)

theorem lkFkTcX64_f31_cm :
    compileModuleTablesAux x64Isa x64LegalTarget 8 lkFkTcX64_c31_ext [] 0 []
      lkFkTcX64_f31_fns lkFkTcX64_f31_hints =
    .ok (lkFkTcX64_f31_code, lkFkTcX64_f31_bnds) :=
  compileModuleTablesAux_of_flat_eq (ffs := lkFkTcX64_f31_flat) rfl
    (by t_kernel_rfl)

theorem lkFkTcX64_f39_cm :
    compileModuleBudgetRecTablesAuxSupp x64Isa x64LegalTarget 8
      lkFkTcX64_c39_recSigs lkFkTcX64_c39_ext [] 0 []
      lkFkTcX64_f39_fns lkFkTcX64_f39_hints = .ok lkFkTcX64_f39_code :=
  compileModuleBudgetRecTablesAuxSupp_of_flat_eq
    (fbfs := [⟨lkFkTcX64Mat.flat.f39, lkFkTcX64_f39_mf, lkFkTcX64_f39_me⟩])
    rfl (by t_kernel_rfl)

theorem lkFkTcX64_f47_cm :
    compileModuleBudgetRecTablesAuxSupp x64Isa x64LegalTarget 8
      lkFkTcX64_c39_recSigs lkFkTcX64_c39_ext [] 0 []
      lkFkTcX64_f47_fns lkFkTcX64_f47_hints = .ok lkFkTcX64_f47_code :=
  compileModuleBudgetRecTablesAuxSupp_of_flat_eq
    (fbfs := [⟨lkFkTcX64Mat.flat.f47, lkFkTcX64_f47_mf, lkFkTcX64_f47_me⟩])
    rfl (by t_kernel_rfl)

theorem lkFkTcX64_f55_cm :
    compileModuleBudgetRecTablesAuxSupp x64Isa x64LegalTarget 8
      lkFkTcX64_c39_recSigs lkFkTcX64_c39_ext [] 0 []
      lkFkTcX64_f55_fns lkFkTcX64_f55_hints = .ok lkFkTcX64_f55_code :=
  compileModuleBudgetRecTablesAuxSupp_of_flat_eq
    (fbfs := [⟨lkFkTcX64Mat.flat.f55, lkFkTcX64_f55_mf, lkFkTcX64_f55_me⟩])
    rfl (by t_kernel_rfl)

theorem lkFkTcX64_f63_cm :
    compileModuleBudgetRecTablesAuxSupp x64Isa x64LegalTarget 8
      lkFkTcX64_c39_recSigs lkFkTcX64_c39_ext [] 0 []
      lkFkTcX64_f63_fns lkFkTcX64_f63_hints = .ok lkFkTcX64_f63_code :=
  compileModuleBudgetRecTablesAuxSupp_of_flat_eq
    (fbfs := [⟨lkFkTcX64Mat.flat.f63, lkFkTcX64_f63_mf, lkFkTcX64_f63_me⟩])
    rfl (by t_kernel_rfl)

theorem lkFkTcX64_f71_cm :
    compileModuleBudgetRecTablesAuxSupp x64Isa x64LegalTarget 8
      lkFkTcX64_c39_recSigs lkFkTcX64_c39_ext [] 0 []
      lkFkTcX64_f71_fns lkFkTcX64_f71_hints = .ok lkFkTcX64_f71_code :=
  compileModuleBudgetRecTablesAuxSupp_of_flat_eq
    (fbfs := [⟨lkFkTcX64Mat.flat.f71, lkFkTcX64_f71_mf, lkFkTcX64_f71_me⟩])
    rfl (by t_kernel_rfl)

theorem lkFkTcX64_f79_cm :
    compileModuleBudgetRecTablesAuxSupp x64Isa x64LegalTarget 8
      lkFkTcX64_c39_recSigs lkFkTcX64_c39_ext [] 0 []
      lkFkTcX64_f79_fns lkFkTcX64_f79_hints = .ok lkFkTcX64_f79_code :=
  compileModuleBudgetRecTablesAuxSupp_of_flat_eq
    (fbfs := [⟨lkFkTcX64Mat.flat.f79, lkFkTcX64_f79_mf, lkFkTcX64_f79_me⟩])
    rfl (by t_kernel_rfl)

theorem lkFkTcX64_f87_cm :
    compileModuleBudgetRecTablesAuxSupp x64Isa x64LegalTarget 8
      lkFkTcX64_c39_recSigs lkFkTcX64_c39_ext [] 0 []
      lkFkTcX64_f87_fns lkFkTcX64_f87_hints = .ok lkFkTcX64_f87_code :=
  compileModuleBudgetRecTablesAuxSupp_of_flat_eq
    (fbfs := [⟨lkFkTcX64Mat.flat.f87, lkFkTcX64_f87_mf, lkFkTcX64_f87_me⟩])
    rfl (by t_kernel_rfl)

theorem lkFkTcX64_f95_cm :
    compileModuleTablesAux x64Isa x64LegalTarget 8 lkFkTcX64_c42_ext [] 0 []
      lkFkTcX64_f95_fns lkFkTcX64_f95_hints =
    .ok (lkFkTcX64_f95_code, lkFkTcX64_f95_bnds) :=
  compileModuleTablesAux_of_flat_eq (ffs := lkFkTcX64_f95_flat) rfl
    (by t_kernel_rfl)

end LeanQbeTest.T.Lk3cFullKernelX64TcS7
