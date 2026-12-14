/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbeTest.T.Lk3aTypeCheckerX64Plan
import LeanQbe.T.MainCertSccElab
import LeanQbe.T.FlatLemmas

/-! SysV x86-64 `TypeChecker` kernel-check shard `4/8` (`13` functions). -/

set_option autoImplicit false

public section

namespace LeanQbeTest.T.Lk3aTypeCheckerX64S4

open LeanQbe.T LeanQbe.T.Amd64 LeanQbeTest.T.Lk3aTypeCheckerX64Plan

theorem lkTcX64_f4_cm :
    compileModuleTablesAux x64Isa x64LegalTarget 8 lkTcX64_c4_ext [] 0 []
      lkTcX64_f4_fns lkTcX64_f4_hints =
    .ok (lkTcX64_f4_code, lkTcX64_f4_bnds) :=
  compileModuleTablesAux_of_flat_eq (ffs := lkTcX64_f4_flat) rfl
    (by t_kernel_rfl)

theorem lkTcX64_f12_cm :
    compileModuleTablesAux x64Isa x64LegalTarget 8 lkTcX64_c12_ext [] 0 []
      lkTcX64_f12_fns lkTcX64_f12_hints =
    .ok (lkTcX64_f12_code, lkTcX64_f12_bnds) :=
  compileModuleTablesAux_of_flat_eq (ffs := lkTcX64_f12_flat) rfl
    (by t_kernel_rfl)

theorem lkTcX64_f20_cm :
    compileModuleTablesAux x64Isa x64LegalTarget 8 lkTcX64_c20_ext [] 0 []
      lkTcX64_f20_fns lkTcX64_f20_hints =
    .ok (lkTcX64_f20_code, lkTcX64_f20_bnds) :=
  compileModuleTablesAux_of_flat_eq (ffs := lkTcX64_f20_flat) rfl
    (by t_kernel_rfl)

theorem lkTcX64_f28_cm :
    compileModuleTablesAux x64Isa x64LegalTarget 8 lkTcX64_c28_ext [] 0 []
      lkTcX64_f28_fns lkTcX64_f28_hints =
    .ok (lkTcX64_f28_code, lkTcX64_f28_bnds) :=
  compileModuleTablesAux_of_flat_eq (ffs := lkTcX64_f28_flat) rfl
    (by t_kernel_rfl)

theorem lkTcX64_f36_cm :
    compileModuleTablesAux x64Isa x64LegalTarget 8 lkTcX64_c36_ext [] 0 []
      lkTcX64_f36_fns lkTcX64_f36_hints =
    .ok (lkTcX64_f36_code, lkTcX64_f36_bnds) :=
  compileModuleTablesAux_of_flat_eq (ffs := lkTcX64_f36_flat) rfl
    (by t_kernel_rfl)

theorem lkTcX64_f44_cm :
    compileModuleBudgetRecTablesAuxSupp x64Isa x64LegalTarget 8
      lkTcX64_c41_recSigs lkTcX64_c41_ext [] 0 []
      lkTcX64_f44_fns lkTcX64_f44_hints = .ok lkTcX64_f44_code :=
  compileModuleBudgetRecTablesAuxSupp_of_flat_eq
    (fbfs := [⟨lkTcX64Mat.flat.f44, lkTcX64_f44_mf, lkTcX64_f44_me⟩])
    rfl (by t_kernel_rfl)

theorem lkTcX64_f52_cm :
    compileModuleBudgetRecTablesAuxSupp x64Isa x64LegalTarget 8
      lkTcX64_c41_recSigs lkTcX64_c41_ext [] 0 []
      lkTcX64_f52_fns lkTcX64_f52_hints = .ok lkTcX64_f52_code :=
  compileModuleBudgetRecTablesAuxSupp_of_flat_eq
    (fbfs := [⟨lkTcX64Mat.flat.f52, lkTcX64_f52_mf, lkTcX64_f52_me⟩])
    rfl (by t_kernel_rfl)

theorem lkTcX64_f60_cm :
    compileModuleBudgetRecTablesAuxSupp x64Isa x64LegalTarget 8
      lkTcX64_c41_recSigs lkTcX64_c41_ext [] 0 []
      lkTcX64_f60_fns lkTcX64_f60_hints = .ok lkTcX64_f60_code :=
  compileModuleBudgetRecTablesAuxSupp_of_flat_eq
    (fbfs := [⟨lkTcX64Mat.flat.f60, lkTcX64_f60_mf, lkTcX64_f60_me⟩])
    rfl (by t_kernel_rfl)

theorem lkTcX64_f68_cm :
    compileModuleBudgetRecTablesAuxSupp x64Isa x64LegalTarget 8
      lkTcX64_c41_recSigs lkTcX64_c41_ext [] 0 []
      lkTcX64_f68_fns lkTcX64_f68_hints = .ok lkTcX64_f68_code :=
  compileModuleBudgetRecTablesAuxSupp_of_flat_eq
    (fbfs := [⟨lkTcX64Mat.flat.f68, lkTcX64_f68_mf, lkTcX64_f68_me⟩])
    rfl (by t_kernel_rfl)

theorem lkTcX64_f76_cm :
    compileModuleBudgetRecTablesAuxSupp x64Isa x64LegalTarget 8
      lkTcX64_c41_recSigs lkTcX64_c41_ext [] 0 []
      lkTcX64_f76_fns lkTcX64_f76_hints = .ok lkTcX64_f76_code :=
  compileModuleBudgetRecTablesAuxSupp_of_flat_eq
    (fbfs := [⟨lkTcX64Mat.flat.f76, lkTcX64_f76_mf, lkTcX64_f76_me⟩])
    rfl (by t_kernel_rfl)

theorem lkTcX64_f84_cm :
    compileModuleBudgetRecTablesAuxSupp x64Isa x64LegalTarget 8
      lkTcX64_c41_recSigs lkTcX64_c41_ext [] 0 []
      lkTcX64_f84_fns lkTcX64_f84_hints = .ok lkTcX64_f84_code :=
  compileModuleBudgetRecTablesAuxSupp_of_flat_eq
    (fbfs := [⟨lkTcX64Mat.flat.f84, lkTcX64_f84_mf, lkTcX64_f84_me⟩])
    rfl (by t_kernel_rfl)

theorem lkTcX64_f92_cm :
    compileModuleBudgetRecTablesAuxSupp x64Isa x64LegalTarget 8
      lkTcX64_c41_recSigs lkTcX64_c41_ext [] 0 []
      lkTcX64_f92_fns lkTcX64_f92_hints = .ok lkTcX64_f92_code :=
  compileModuleBudgetRecTablesAuxSupp_of_flat_eq
    (fbfs := [⟨lkTcX64Mat.flat.f92, lkTcX64_f92_mf, lkTcX64_f92_me⟩])
    rfl (by t_kernel_rfl)

theorem lkTcX64_f100_cm :
    compileModuleTablesAux x64Isa x64LegalTarget 8 lkTcX64_c45_ext [] 0 []
      lkTcX64_f100_fns lkTcX64_f100_hints =
    .ok (lkTcX64_f100_code, lkTcX64_f100_bnds) :=
  compileModuleTablesAux_of_flat_eq (ffs := lkTcX64_f100_flat) rfl
    (by t_kernel_rfl)

end LeanQbeTest.T.Lk3aTypeCheckerX64S4
