/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbeTest.T.Lk3aTypeCheckerArm64Plan
import LeanQbe.T.MainCertSccElab
import LeanQbe.T.FlatLemmas

/-! AAPCS64 AArch64 `TypeChecker` kernel-check shard `0/8` (`13` functions). -/

set_option autoImplicit false

public section

namespace LeanQbeTest.T.Lk3aTypeCheckerArm64S0

open LeanQbe.T LeanQbe.T.Arm64 LeanQbeTest.T.Lk3aTypeCheckerArm64Plan

theorem lkTcArm64_f0_cm :
    compileModuleTablesAux armIsa armLegalTarget 0 lkTcArm64_c0_ext [] 0 []
      lkTcArm64_f0_fns lkTcArm64_f0_hints =
    .ok (lkTcArm64_f0_code, lkTcArm64_f0_bnds) :=
  compileModuleTablesAux_of_flat_eq (ffs := lkTcArm64_f0_flat) rfl
    (by t_kernel_rfl)

theorem lkTcArm64_f8_cm :
    compileModuleTablesAux armIsa armLegalTarget 0 lkTcArm64_c8_ext [] 0 []
      lkTcArm64_f8_fns lkTcArm64_f8_hints =
    .ok (lkTcArm64_f8_code, lkTcArm64_f8_bnds) :=
  compileModuleTablesAux_of_flat_eq (ffs := lkTcArm64_f8_flat) rfl
    (by t_kernel_rfl)

theorem lkTcArm64_f16_cm :
    compileModuleTablesAux armIsa armLegalTarget 0 lkTcArm64_c16_ext [] 0 []
      lkTcArm64_f16_fns lkTcArm64_f16_hints =
    .ok (lkTcArm64_f16_code, lkTcArm64_f16_bnds) :=
  compileModuleTablesAux_of_flat_eq (ffs := lkTcArm64_f16_flat) rfl
    (by t_kernel_rfl)

theorem lkTcArm64_f24_cm :
    compileModuleTablesAux armIsa armLegalTarget 0 lkTcArm64_c24_ext [] 0 []
      lkTcArm64_f24_fns lkTcArm64_f24_hints =
    .ok (lkTcArm64_f24_code, lkTcArm64_f24_bnds) :=
  compileModuleTablesAux_of_flat_eq (ffs := lkTcArm64_f24_flat) rfl
    (by t_kernel_rfl)

theorem lkTcArm64_f32_cm :
    compileModuleTablesAux armIsa armLegalTarget 0 lkTcArm64_c32_ext [] 0 []
      lkTcArm64_f32_fns lkTcArm64_f32_hints =
    .ok (lkTcArm64_f32_code, lkTcArm64_f32_bnds) :=
  compileModuleTablesAux_of_flat_eq (ffs := lkTcArm64_f32_flat) rfl
    (by t_kernel_rfl)

theorem lkTcArm64_f40_cm :
    compileModuleTablesAux armIsa armLegalTarget 0 lkTcArm64_c40_ext [] 0 []
      lkTcArm64_f40_fns lkTcArm64_f40_hints =
    .ok (lkTcArm64_f40_code, lkTcArm64_f40_bnds) :=
  compileModuleTablesAux_of_flat_eq (ffs := lkTcArm64_f40_flat) rfl
    (by t_kernel_rfl)

theorem lkTcArm64_f48_cm :
    compileModuleBudgetRecTablesAuxSupp armIsa armLegalTarget 0
      lkTcArm64_c41_recSigs lkTcArm64_c41_ext [] 0 []
      lkTcArm64_f48_fns lkTcArm64_f48_hints = .ok lkTcArm64_f48_code :=
  compileModuleBudgetRecTablesAuxSupp_of_flat_eq
    (fbfs := [⟨lkTcArm64Mat.flat.f48, lkTcArm64_f48_mf, lkTcArm64_f48_me⟩])
    rfl (by t_kernel_rfl)

theorem lkTcArm64_f56_cm :
    compileModuleBudgetRecTablesAuxSupp armIsa armLegalTarget 0
      lkTcArm64_c41_recSigs lkTcArm64_c41_ext [] 0 []
      lkTcArm64_f56_fns lkTcArm64_f56_hints = .ok lkTcArm64_f56_code :=
  compileModuleBudgetRecTablesAuxSupp_of_flat_eq
    (fbfs := [⟨lkTcArm64Mat.flat.f56, lkTcArm64_f56_mf, lkTcArm64_f56_me⟩])
    rfl (by t_kernel_rfl)

theorem lkTcArm64_f64_cm :
    compileModuleBudgetRecTablesAuxSupp armIsa armLegalTarget 0
      lkTcArm64_c41_recSigs lkTcArm64_c41_ext [] 0 []
      lkTcArm64_f64_fns lkTcArm64_f64_hints = .ok lkTcArm64_f64_code :=
  compileModuleBudgetRecTablesAuxSupp_of_flat_eq
    (fbfs := [⟨lkTcArm64Mat.flat.f64, lkTcArm64_f64_mf, lkTcArm64_f64_me⟩])
    rfl (by t_kernel_rfl)

theorem lkTcArm64_f72_cm :
    compileModuleBudgetRecTablesAuxSupp armIsa armLegalTarget 0
      lkTcArm64_c41_recSigs lkTcArm64_c41_ext [] 0 []
      lkTcArm64_f72_fns lkTcArm64_f72_hints = .ok lkTcArm64_f72_code :=
  compileModuleBudgetRecTablesAuxSupp_of_flat_eq
    (fbfs := [⟨lkTcArm64Mat.flat.f72, lkTcArm64_f72_mf, lkTcArm64_f72_me⟩])
    rfl (by t_kernel_rfl)

theorem lkTcArm64_f80_cm :
    compileModuleBudgetRecTablesAuxSupp armIsa armLegalTarget 0
      lkTcArm64_c41_recSigs lkTcArm64_c41_ext [] 0 []
      lkTcArm64_f80_fns lkTcArm64_f80_hints = .ok lkTcArm64_f80_code :=
  compileModuleBudgetRecTablesAuxSupp_of_flat_eq
    (fbfs := [⟨lkTcArm64Mat.flat.f80, lkTcArm64_f80_mf, lkTcArm64_f80_me⟩])
    rfl (by t_kernel_rfl)

theorem lkTcArm64_f88_cm :
    compileModuleBudgetRecTablesAuxSupp armIsa armLegalTarget 0
      lkTcArm64_c41_recSigs lkTcArm64_c41_ext [] 0 []
      lkTcArm64_f88_fns lkTcArm64_f88_hints = .ok lkTcArm64_f88_code :=
  compileModuleBudgetRecTablesAuxSupp_of_flat_eq
    (fbfs := [⟨lkTcArm64Mat.flat.f88, lkTcArm64_f88_mf, lkTcArm64_f88_me⟩])
    rfl (by t_kernel_rfl)

theorem lkTcArm64_f96_cm :
    compileModuleBudgetRecTablesAuxSupp armIsa armLegalTarget 0
      lkTcArm64_c41_recSigs lkTcArm64_c41_ext [] 0 []
      lkTcArm64_f96_fns lkTcArm64_f96_hints = .ok lkTcArm64_f96_code :=
  compileModuleBudgetRecTablesAuxSupp_of_flat_eq
    (fbfs := [⟨lkTcArm64Mat.flat.f96, lkTcArm64_f96_mf, lkTcArm64_f96_me⟩])
    rfl (by t_kernel_rfl)

end LeanQbeTest.T.Lk3aTypeCheckerArm64S0
