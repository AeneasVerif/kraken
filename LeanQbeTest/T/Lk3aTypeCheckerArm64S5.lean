/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbeTest.T.Lk3aTypeCheckerArm64Plan
import LeanQbe.T.MainCertSccElab
import LeanQbe.T.FlatLemmas

/-! AAPCS64 AArch64 `TypeChecker` kernel-check shard `5/8` (`12` functions). -/

set_option autoImplicit false

public section

namespace LeanQbeTest.T.Lk3aTypeCheckerArm64S5

open LeanQbe.T LeanQbe.T.Arm64 LeanQbeTest.T.Lk3aTypeCheckerArm64Plan

theorem lkTcArm64_f5_cm :
    compileModuleTablesAux armIsa armLegalTarget 0 lkTcArm64_c5_ext [] 0 []
      lkTcArm64_f5_fns lkTcArm64_f5_hints =
    .ok (lkTcArm64_f5_code, lkTcArm64_f5_bnds) :=
  compileModuleTablesAux_of_flat_eq (ffs := lkTcArm64_f5_flat) rfl
    (by t_kernel_rfl)

theorem lkTcArm64_f13_cm :
    compileModuleTablesAux armIsa armLegalTarget 0 lkTcArm64_c13_ext [] 0 []
      lkTcArm64_f13_fns lkTcArm64_f13_hints =
    .ok (lkTcArm64_f13_code, lkTcArm64_f13_bnds) :=
  compileModuleTablesAux_of_flat_eq (ffs := lkTcArm64_f13_flat) rfl
    (by t_kernel_rfl)

theorem lkTcArm64_f21_cm :
    compileModuleTablesAux armIsa armLegalTarget 0 lkTcArm64_c21_ext [] 0 []
      lkTcArm64_f21_fns lkTcArm64_f21_hints =
    .ok (lkTcArm64_f21_code, lkTcArm64_f21_bnds) :=
  compileModuleTablesAux_of_flat_eq (ffs := lkTcArm64_f21_flat) rfl
    (by t_kernel_rfl)

theorem lkTcArm64_f29_cm :
    compileModuleTablesAux armIsa armLegalTarget 0 lkTcArm64_c29_ext [] 0 []
      lkTcArm64_f29_fns lkTcArm64_f29_hints =
    .ok (lkTcArm64_f29_code, lkTcArm64_f29_bnds) :=
  compileModuleTablesAux_of_flat_eq (ffs := lkTcArm64_f29_flat) rfl
    (by t_kernel_rfl)

theorem lkTcArm64_f37_cm :
    compileModuleTablesAux armIsa armLegalTarget 0 lkTcArm64_c37_ext [] 0 []
      lkTcArm64_f37_fns lkTcArm64_f37_hints =
    .ok (lkTcArm64_f37_code, lkTcArm64_f37_bnds) :=
  compileModuleTablesAux_of_flat_eq (ffs := lkTcArm64_f37_flat) rfl
    (by t_kernel_rfl)

theorem lkTcArm64_f45_cm :
    compileModuleBudgetRecTablesAuxSupp armIsa armLegalTarget 0
      lkTcArm64_c41_recSigs lkTcArm64_c41_ext [] 0 []
      lkTcArm64_f45_fns lkTcArm64_f45_hints = .ok lkTcArm64_f45_code :=
  compileModuleBudgetRecTablesAuxSupp_of_flat_eq
    (fbfs := [⟨lkTcArm64Mat.flat.f45, lkTcArm64_f45_mf, lkTcArm64_f45_me⟩])
    rfl (by t_kernel_rfl)

theorem lkTcArm64_f53_cm :
    compileModuleBudgetRecTablesAuxSupp armIsa armLegalTarget 0
      lkTcArm64_c41_recSigs lkTcArm64_c41_ext [] 0 []
      lkTcArm64_f53_fns lkTcArm64_f53_hints = .ok lkTcArm64_f53_code :=
  compileModuleBudgetRecTablesAuxSupp_of_flat_eq
    (fbfs := [⟨lkTcArm64Mat.flat.f53, lkTcArm64_f53_mf, lkTcArm64_f53_me⟩])
    rfl (by t_kernel_rfl)

theorem lkTcArm64_f61_cm :
    compileModuleBudgetRecTablesAuxSupp armIsa armLegalTarget 0
      lkTcArm64_c41_recSigs lkTcArm64_c41_ext [] 0 []
      lkTcArm64_f61_fns lkTcArm64_f61_hints = .ok lkTcArm64_f61_code :=
  compileModuleBudgetRecTablesAuxSupp_of_flat_eq
    (fbfs := [⟨lkTcArm64Mat.flat.f61, lkTcArm64_f61_mf, lkTcArm64_f61_me⟩])
    rfl (by t_kernel_rfl)

theorem lkTcArm64_f69_cm :
    compileModuleBudgetRecTablesAuxSupp armIsa armLegalTarget 0
      lkTcArm64_c41_recSigs lkTcArm64_c41_ext [] 0 []
      lkTcArm64_f69_fns lkTcArm64_f69_hints = .ok lkTcArm64_f69_code :=
  compileModuleBudgetRecTablesAuxSupp_of_flat_eq
    (fbfs := [⟨lkTcArm64Mat.flat.f69, lkTcArm64_f69_mf, lkTcArm64_f69_me⟩])
    rfl (by t_kernel_rfl)

theorem lkTcArm64_f77_cm :
    compileModuleBudgetRecTablesAuxSupp armIsa armLegalTarget 0
      lkTcArm64_c41_recSigs lkTcArm64_c41_ext [] 0 []
      lkTcArm64_f77_fns lkTcArm64_f77_hints = .ok lkTcArm64_f77_code :=
  compileModuleBudgetRecTablesAuxSupp_of_flat_eq
    (fbfs := [⟨lkTcArm64Mat.flat.f77, lkTcArm64_f77_mf, lkTcArm64_f77_me⟩])
    rfl (by t_kernel_rfl)

theorem lkTcArm64_f85_cm :
    compileModuleBudgetRecTablesAuxSupp armIsa armLegalTarget 0
      lkTcArm64_c41_recSigs lkTcArm64_c41_ext [] 0 []
      lkTcArm64_f85_fns lkTcArm64_f85_hints = .ok lkTcArm64_f85_code :=
  compileModuleBudgetRecTablesAuxSupp_of_flat_eq
    (fbfs := [⟨lkTcArm64Mat.flat.f85, lkTcArm64_f85_mf, lkTcArm64_f85_me⟩])
    rfl (by t_kernel_rfl)

theorem lkTcArm64_f93_cm :
    compileModuleBudgetRecTablesAuxSupp armIsa armLegalTarget 0
      lkTcArm64_c41_recSigs lkTcArm64_c41_ext [] 0 []
      lkTcArm64_f93_fns lkTcArm64_f93_hints = .ok lkTcArm64_f93_code :=
  compileModuleBudgetRecTablesAuxSupp_of_flat_eq
    (fbfs := [⟨lkTcArm64Mat.flat.f93, lkTcArm64_f93_mf, lkTcArm64_f93_me⟩])
    rfl (by t_kernel_rfl)

end LeanQbeTest.T.Lk3aTypeCheckerArm64S5
