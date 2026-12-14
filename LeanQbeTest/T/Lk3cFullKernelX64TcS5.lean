/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbeTest.T.Lk3cFullKernelX64TcPlan
import LeanQbe.T.MainCertSccElab
import LeanQbe.T.FlatLemmas

/-! X64 full-kernel `TypeChecker` shard `5/8` (`12` fns). -/

set_option autoImplicit false

public section

namespace LeanQbeTest.T.Lk3cFullKernelX64TcS5

open LeanQbe.T LeanQbe.T.Amd64 LeanQbeTest.T.Lk3cFullKernelX64TcPlan

theorem lkFkTcX64_f5_cm :
    compileModuleTablesAux x64Isa x64LegalTarget 8 lkFkTcX64_c5_ext [] 0 []
      lkFkTcX64_f5_fns lkFkTcX64_f5_hints =
    .ok (lkFkTcX64_f5_code, lkFkTcX64_f5_bnds) :=
  compileModuleTablesAux_of_flat_eq (ffs := lkFkTcX64_f5_flat) rfl
    (by t_kernel_rfl)

theorem lkFkTcX64_f13_cm :
    compileModuleTablesAux x64Isa x64LegalTarget 8 lkFkTcX64_c13_ext [] 0 []
      lkFkTcX64_f13_fns lkFkTcX64_f13_hints =
    .ok (lkFkTcX64_f13_code, lkFkTcX64_f13_bnds) :=
  compileModuleTablesAux_of_flat_eq (ffs := lkFkTcX64_f13_flat) rfl
    (by t_kernel_rfl)

theorem lkFkTcX64_f21_cm :
    compileModuleTablesAux x64Isa x64LegalTarget 8 lkFkTcX64_c21_ext [] 0 []
      lkFkTcX64_f21_fns lkFkTcX64_f21_hints =
    .ok (lkFkTcX64_f21_code, lkFkTcX64_f21_bnds) :=
  compileModuleTablesAux_of_flat_eq (ffs := lkFkTcX64_f21_flat) rfl
    (by t_kernel_rfl)

theorem lkFkTcX64_f29_cm :
    compileModuleTablesAux x64Isa x64LegalTarget 8 lkFkTcX64_c29_ext [] 0 []
      lkFkTcX64_f29_fns lkFkTcX64_f29_hints =
    .ok (lkFkTcX64_f29_code, lkFkTcX64_f29_bnds) :=
  compileModuleTablesAux_of_flat_eq (ffs := lkFkTcX64_f29_flat) rfl
    (by t_kernel_rfl)

theorem lkFkTcX64_f37_cm :
    compileModuleTablesAux x64Isa x64LegalTarget 8 lkFkTcX64_c37_ext [] 0 []
      lkFkTcX64_f37_fns lkFkTcX64_f37_hints =
    .ok (lkFkTcX64_f37_code, lkFkTcX64_f37_bnds) :=
  compileModuleTablesAux_of_flat_eq (ffs := lkFkTcX64_f37_flat) rfl
    (by t_kernel_rfl)

theorem lkFkTcX64_f45_cm :
    compileModuleBudgetRecTablesAuxSupp x64Isa x64LegalTarget 8
      lkFkTcX64_c39_recSigs lkFkTcX64_c39_ext [] 0 []
      lkFkTcX64_f45_fns lkFkTcX64_f45_hints = .ok lkFkTcX64_f45_code :=
  compileModuleBudgetRecTablesAuxSupp_of_flat_eq
    (fbfs := [⟨lkFkTcX64Mat.flat.f45, lkFkTcX64_f45_mf, lkFkTcX64_f45_me⟩])
    rfl (by t_kernel_rfl)

theorem lkFkTcX64_f53_cm :
    compileModuleBudgetRecTablesAuxSupp x64Isa x64LegalTarget 8
      lkFkTcX64_c39_recSigs lkFkTcX64_c39_ext [] 0 []
      lkFkTcX64_f53_fns lkFkTcX64_f53_hints = .ok lkFkTcX64_f53_code :=
  compileModuleBudgetRecTablesAuxSupp_of_flat_eq
    (fbfs := [⟨lkFkTcX64Mat.flat.f53, lkFkTcX64_f53_mf, lkFkTcX64_f53_me⟩])
    rfl (by t_kernel_rfl)

theorem lkFkTcX64_f61_cm :
    compileModuleBudgetRecTablesAuxSupp x64Isa x64LegalTarget 8
      lkFkTcX64_c39_recSigs lkFkTcX64_c39_ext [] 0 []
      lkFkTcX64_f61_fns lkFkTcX64_f61_hints = .ok lkFkTcX64_f61_code :=
  compileModuleBudgetRecTablesAuxSupp_of_flat_eq
    (fbfs := [⟨lkFkTcX64Mat.flat.f61, lkFkTcX64_f61_mf, lkFkTcX64_f61_me⟩])
    rfl (by t_kernel_rfl)

theorem lkFkTcX64_f69_cm :
    compileModuleBudgetRecTablesAuxSupp x64Isa x64LegalTarget 8
      lkFkTcX64_c39_recSigs lkFkTcX64_c39_ext [] 0 []
      lkFkTcX64_f69_fns lkFkTcX64_f69_hints = .ok lkFkTcX64_f69_code :=
  compileModuleBudgetRecTablesAuxSupp_of_flat_eq
    (fbfs := [⟨lkFkTcX64Mat.flat.f69, lkFkTcX64_f69_mf, lkFkTcX64_f69_me⟩])
    rfl (by t_kernel_rfl)

theorem lkFkTcX64_f77_cm :
    compileModuleBudgetRecTablesAuxSupp x64Isa x64LegalTarget 8
      lkFkTcX64_c39_recSigs lkFkTcX64_c39_ext [] 0 []
      lkFkTcX64_f77_fns lkFkTcX64_f77_hints = .ok lkFkTcX64_f77_code :=
  compileModuleBudgetRecTablesAuxSupp_of_flat_eq
    (fbfs := [⟨lkFkTcX64Mat.flat.f77, lkFkTcX64_f77_mf, lkFkTcX64_f77_me⟩])
    rfl (by t_kernel_rfl)

theorem lkFkTcX64_f85_cm :
    compileModuleBudgetRecTablesAuxSupp x64Isa x64LegalTarget 8
      lkFkTcX64_c39_recSigs lkFkTcX64_c39_ext [] 0 []
      lkFkTcX64_f85_fns lkFkTcX64_f85_hints = .ok lkFkTcX64_f85_code :=
  compileModuleBudgetRecTablesAuxSupp_of_flat_eq
    (fbfs := [⟨lkFkTcX64Mat.flat.f85, lkFkTcX64_f85_mf, lkFkTcX64_f85_me⟩])
    rfl (by t_kernel_rfl)

theorem lkFkTcX64_f93_cm :
    compileModuleTablesAux x64Isa x64LegalTarget 8 lkFkTcX64_c40_ext [] 0 []
      lkFkTcX64_f93_fns lkFkTcX64_f93_hints =
    .ok (lkFkTcX64_f93_code, lkFkTcX64_f93_bnds) :=
  compileModuleTablesAux_of_flat_eq (ffs := lkFkTcX64_f93_flat) rfl
    (by t_kernel_rfl)

end LeanQbeTest.T.Lk3cFullKernelX64TcS5
