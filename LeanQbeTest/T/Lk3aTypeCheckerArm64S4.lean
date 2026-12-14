/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbeTest.T.Lk3aTypeCheckerArm64Plan
import LeanQbe.T.MainCertSccElab
import LeanQbe.T.FlatLemmas

/-! AAPCS64 AArch64 `TypeChecker` kernel-check shard `4/8` (`13` functions). -/

set_option autoImplicit false

public section

namespace LeanQbeTest.T.Lk3aTypeCheckerArm64S4

open LeanQbe.T LeanQbe.T.Arm64 LeanQbeTest.T.Lk3aTypeCheckerArm64Plan

theorem lkTcArm64_f4_cm :
    compileModuleTablesAux armIsa armLegalTarget 0 lkTcArm64_c4_ext [] 0 []
      lkTcArm64_f4_fns lkTcArm64_f4_hints =
    .ok (lkTcArm64_f4_code, lkTcArm64_f4_bnds) :=
  compileModuleTablesAux_of_flat_eq (ffs := lkTcArm64_f4_flat) rfl
    (by t_kernel_rfl)

theorem lkTcArm64_f12_cm :
    compileModuleTablesAux armIsa armLegalTarget 0 lkTcArm64_c12_ext [] 0 []
      lkTcArm64_f12_fns lkTcArm64_f12_hints =
    .ok (lkTcArm64_f12_code, lkTcArm64_f12_bnds) :=
  compileModuleTablesAux_of_flat_eq (ffs := lkTcArm64_f12_flat) rfl
    (by t_kernel_rfl)

theorem lkTcArm64_f20_cm :
    compileModuleTablesAux armIsa armLegalTarget 0 lkTcArm64_c20_ext [] 0 []
      lkTcArm64_f20_fns lkTcArm64_f20_hints =
    .ok (lkTcArm64_f20_code, lkTcArm64_f20_bnds) :=
  compileModuleTablesAux_of_flat_eq (ffs := lkTcArm64_f20_flat) rfl
    (by t_kernel_rfl)

theorem lkTcArm64_f28_cm :
    compileModuleTablesAux armIsa armLegalTarget 0 lkTcArm64_c28_ext [] 0 []
      lkTcArm64_f28_fns lkTcArm64_f28_hints =
    .ok (lkTcArm64_f28_code, lkTcArm64_f28_bnds) :=
  compileModuleTablesAux_of_flat_eq (ffs := lkTcArm64_f28_flat) rfl
    (by t_kernel_rfl)

theorem lkTcArm64_f36_cm :
    compileModuleTablesAux armIsa armLegalTarget 0 lkTcArm64_c36_ext [] 0 []
      lkTcArm64_f36_fns lkTcArm64_f36_hints =
    .ok (lkTcArm64_f36_code, lkTcArm64_f36_bnds) :=
  compileModuleTablesAux_of_flat_eq (ffs := lkTcArm64_f36_flat) rfl
    (by t_kernel_rfl)

theorem lkTcArm64_f44_cm :
    compileModuleBudgetRecTablesAuxSupp armIsa armLegalTarget 0
      lkTcArm64_c41_recSigs lkTcArm64_c41_ext [] 0 []
      lkTcArm64_f44_fns lkTcArm64_f44_hints = .ok lkTcArm64_f44_code :=
  compileModuleBudgetRecTablesAuxSupp_of_flat_eq
    (fbfs := [⟨lkTcArm64Mat.flat.f44, lkTcArm64_f44_mf, lkTcArm64_f44_me⟩])
    rfl (by t_kernel_rfl)

theorem lkTcArm64_f52_cm :
    compileModuleBudgetRecTablesAuxSupp armIsa armLegalTarget 0
      lkTcArm64_c41_recSigs lkTcArm64_c41_ext [] 0 []
      lkTcArm64_f52_fns lkTcArm64_f52_hints = .ok lkTcArm64_f52_code :=
  compileModuleBudgetRecTablesAuxSupp_of_flat_eq
    (fbfs := [⟨lkTcArm64Mat.flat.f52, lkTcArm64_f52_mf, lkTcArm64_f52_me⟩])
    rfl (by t_kernel_rfl)

theorem lkTcArm64_f60_cm :
    compileModuleBudgetRecTablesAuxSupp armIsa armLegalTarget 0
      lkTcArm64_c41_recSigs lkTcArm64_c41_ext [] 0 []
      lkTcArm64_f60_fns lkTcArm64_f60_hints = .ok lkTcArm64_f60_code :=
  compileModuleBudgetRecTablesAuxSupp_of_flat_eq
    (fbfs := [⟨lkTcArm64Mat.flat.f60, lkTcArm64_f60_mf, lkTcArm64_f60_me⟩])
    rfl (by t_kernel_rfl)

theorem lkTcArm64_f68_cm :
    compileModuleBudgetRecTablesAuxSupp armIsa armLegalTarget 0
      lkTcArm64_c41_recSigs lkTcArm64_c41_ext [] 0 []
      lkTcArm64_f68_fns lkTcArm64_f68_hints = .ok lkTcArm64_f68_code :=
  compileModuleBudgetRecTablesAuxSupp_of_flat_eq
    (fbfs := [⟨lkTcArm64Mat.flat.f68, lkTcArm64_f68_mf, lkTcArm64_f68_me⟩])
    rfl (by t_kernel_rfl)

theorem lkTcArm64_f76_cm :
    compileModuleBudgetRecTablesAuxSupp armIsa armLegalTarget 0
      lkTcArm64_c41_recSigs lkTcArm64_c41_ext [] 0 []
      lkTcArm64_f76_fns lkTcArm64_f76_hints = .ok lkTcArm64_f76_code :=
  compileModuleBudgetRecTablesAuxSupp_of_flat_eq
    (fbfs := [⟨lkTcArm64Mat.flat.f76, lkTcArm64_f76_mf, lkTcArm64_f76_me⟩])
    rfl (by t_kernel_rfl)

theorem lkTcArm64_f84_cm :
    compileModuleBudgetRecTablesAuxSupp armIsa armLegalTarget 0
      lkTcArm64_c41_recSigs lkTcArm64_c41_ext [] 0 []
      lkTcArm64_f84_fns lkTcArm64_f84_hints = .ok lkTcArm64_f84_code :=
  compileModuleBudgetRecTablesAuxSupp_of_flat_eq
    (fbfs := [⟨lkTcArm64Mat.flat.f84, lkTcArm64_f84_mf, lkTcArm64_f84_me⟩])
    rfl (by t_kernel_rfl)

theorem lkTcArm64_f92_cm :
    compileModuleBudgetRecTablesAuxSupp armIsa armLegalTarget 0
      lkTcArm64_c41_recSigs lkTcArm64_c41_ext [] 0 []
      lkTcArm64_f92_fns lkTcArm64_f92_hints = .ok lkTcArm64_f92_code :=
  compileModuleBudgetRecTablesAuxSupp_of_flat_eq
    (fbfs := [⟨lkTcArm64Mat.flat.f92, lkTcArm64_f92_mf, lkTcArm64_f92_me⟩])
    rfl (by t_kernel_rfl)

theorem lkTcArm64_f100_cm :
    compileModuleTablesAux armIsa armLegalTarget 0 lkTcArm64_c45_ext [] 0 []
      lkTcArm64_f100_fns lkTcArm64_f100_hints =
    .ok (lkTcArm64_f100_code, lkTcArm64_f100_bnds) :=
  compileModuleTablesAux_of_flat_eq (ffs := lkTcArm64_f100_flat) rfl
    (by t_kernel_rfl)

end LeanQbeTest.T.Lk3aTypeCheckerArm64S4
