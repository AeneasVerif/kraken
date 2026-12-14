/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbeTest.T.Lk3cFullKernelX64TcPlan
import LeanQbe.T.MainCertSccElab
import LeanQbe.T.FlatLemmas

/-! X64 full-kernel `TypeChecker` shard `4/8` (`12` fns). -/

set_option autoImplicit false

public section

namespace LeanQbeTest.T.Lk3cFullKernelX64TcS4

open LeanQbe.T LeanQbe.T.Amd64 LeanQbeTest.T.Lk3cFullKernelX64TcPlan

theorem lkFkTcX64_f4_cm :
    compileModuleTablesAux x64Isa x64LegalTarget 8 lkFkTcX64_c4_ext [] 0 []
      lkFkTcX64_f4_fns lkFkTcX64_f4_hints =
    .ok (lkFkTcX64_f4_code, lkFkTcX64_f4_bnds) :=
  compileModuleTablesAux_of_flat_eq (ffs := lkFkTcX64_f4_flat) rfl
    (by t_kernel_rfl)

theorem lkFkTcX64_f12_cm :
    compileModuleTablesAux x64Isa x64LegalTarget 8 lkFkTcX64_c12_ext [] 0 []
      lkFkTcX64_f12_fns lkFkTcX64_f12_hints =
    .ok (lkFkTcX64_f12_code, lkFkTcX64_f12_bnds) :=
  compileModuleTablesAux_of_flat_eq (ffs := lkFkTcX64_f12_flat) rfl
    (by t_kernel_rfl)

theorem lkFkTcX64_f20_cm :
    compileModuleTablesAux x64Isa x64LegalTarget 8 lkFkTcX64_c20_ext [] 0 []
      lkFkTcX64_f20_fns lkFkTcX64_f20_hints =
    .ok (lkFkTcX64_f20_code, lkFkTcX64_f20_bnds) :=
  compileModuleTablesAux_of_flat_eq (ffs := lkFkTcX64_f20_flat) rfl
    (by t_kernel_rfl)

theorem lkFkTcX64_f28_cm :
    compileModuleTablesAux x64Isa x64LegalTarget 8 lkFkTcX64_c28_ext [] 0 []
      lkFkTcX64_f28_fns lkFkTcX64_f28_hints =
    .ok (lkFkTcX64_f28_code, lkFkTcX64_f28_bnds) :=
  compileModuleTablesAux_of_flat_eq (ffs := lkFkTcX64_f28_flat) rfl
    (by t_kernel_rfl)

theorem lkFkTcX64_f36_cm :
    compileModuleTablesAux x64Isa x64LegalTarget 8 lkFkTcX64_c36_ext [] 0 []
      lkFkTcX64_f36_fns lkFkTcX64_f36_hints =
    .ok (lkFkTcX64_f36_code, lkFkTcX64_f36_bnds) :=
  compileModuleTablesAux_of_flat_eq (ffs := lkFkTcX64_f36_flat) rfl
    (by t_kernel_rfl)

theorem lkFkTcX64_f44_cm :
    compileModuleBudgetRecTablesAuxSupp x64Isa x64LegalTarget 8
      lkFkTcX64_c39_recSigs lkFkTcX64_c39_ext [] 0 []
      lkFkTcX64_f44_fns lkFkTcX64_f44_hints = .ok lkFkTcX64_f44_code :=
  compileModuleBudgetRecTablesAuxSupp_of_flat_eq
    (fbfs := [⟨lkFkTcX64Mat.flat.f44, lkFkTcX64_f44_mf, lkFkTcX64_f44_me⟩])
    rfl (by t_kernel_rfl)

theorem lkFkTcX64_f52_cm :
    compileModuleBudgetRecTablesAuxSupp x64Isa x64LegalTarget 8
      lkFkTcX64_c39_recSigs lkFkTcX64_c39_ext [] 0 []
      lkFkTcX64_f52_fns lkFkTcX64_f52_hints = .ok lkFkTcX64_f52_code :=
  compileModuleBudgetRecTablesAuxSupp_of_flat_eq
    (fbfs := [⟨lkFkTcX64Mat.flat.f52, lkFkTcX64_f52_mf, lkFkTcX64_f52_me⟩])
    rfl (by t_kernel_rfl)

theorem lkFkTcX64_f60_cm :
    compileModuleBudgetRecTablesAuxSupp x64Isa x64LegalTarget 8
      lkFkTcX64_c39_recSigs lkFkTcX64_c39_ext [] 0 []
      lkFkTcX64_f60_fns lkFkTcX64_f60_hints = .ok lkFkTcX64_f60_code :=
  compileModuleBudgetRecTablesAuxSupp_of_flat_eq
    (fbfs := [⟨lkFkTcX64Mat.flat.f60, lkFkTcX64_f60_mf, lkFkTcX64_f60_me⟩])
    rfl (by t_kernel_rfl)

theorem lkFkTcX64_f68_cm :
    compileModuleBudgetRecTablesAuxSupp x64Isa x64LegalTarget 8
      lkFkTcX64_c39_recSigs lkFkTcX64_c39_ext [] 0 []
      lkFkTcX64_f68_fns lkFkTcX64_f68_hints = .ok lkFkTcX64_f68_code :=
  compileModuleBudgetRecTablesAuxSupp_of_flat_eq
    (fbfs := [⟨lkFkTcX64Mat.flat.f68, lkFkTcX64_f68_mf, lkFkTcX64_f68_me⟩])
    rfl (by t_kernel_rfl)

theorem lkFkTcX64_f76_cm :
    compileModuleBudgetRecTablesAuxSupp x64Isa x64LegalTarget 8
      lkFkTcX64_c39_recSigs lkFkTcX64_c39_ext [] 0 []
      lkFkTcX64_f76_fns lkFkTcX64_f76_hints = .ok lkFkTcX64_f76_code :=
  compileModuleBudgetRecTablesAuxSupp_of_flat_eq
    (fbfs := [⟨lkFkTcX64Mat.flat.f76, lkFkTcX64_f76_mf, lkFkTcX64_f76_me⟩])
    rfl (by t_kernel_rfl)

theorem lkFkTcX64_f84_cm :
    compileModuleBudgetRecTablesAuxSupp x64Isa x64LegalTarget 8
      lkFkTcX64_c39_recSigs lkFkTcX64_c39_ext [] 0 []
      lkFkTcX64_f84_fns lkFkTcX64_f84_hints = .ok lkFkTcX64_f84_code :=
  compileModuleBudgetRecTablesAuxSupp_of_flat_eq
    (fbfs := [⟨lkFkTcX64Mat.flat.f84, lkFkTcX64_f84_mf, lkFkTcX64_f84_me⟩])
    rfl (by t_kernel_rfl)

theorem lkFkTcX64_f92_cm :
    compileModuleBudgetRecTablesAuxSupp x64Isa x64LegalTarget 8
      lkFkTcX64_c39_recSigs lkFkTcX64_c39_ext [] 0 []
      lkFkTcX64_f92_fns lkFkTcX64_f92_hints = .ok lkFkTcX64_f92_code :=
  compileModuleBudgetRecTablesAuxSupp_of_flat_eq
    (fbfs := [⟨lkFkTcX64Mat.flat.f92, lkFkTcX64_f92_mf, lkFkTcX64_f92_me⟩])
    rfl (by t_kernel_rfl)

end LeanQbeTest.T.Lk3cFullKernelX64TcS4
