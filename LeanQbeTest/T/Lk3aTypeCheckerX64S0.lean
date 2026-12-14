/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbeTest.T.Lk3aTypeCheckerX64Plan
import LeanQbe.T.MainCertSccElab
import LeanQbe.T.FlatLemmas

/-! SysV x86-64 `TypeChecker` kernel-check shard `0/8` (`13` functions). -/

set_option autoImplicit false

public section

namespace LeanQbeTest.T.Lk3aTypeCheckerX64S0

open LeanQbe.T LeanQbe.T.Amd64 LeanQbeTest.T.Lk3aTypeCheckerX64Plan

theorem lkTcX64_f0_cm :
    compileModuleTablesAux x64Isa x64LegalTarget 8 lkTcX64_c0_ext [] 0 []
      lkTcX64_f0_fns lkTcX64_f0_hints =
    .ok (lkTcX64_f0_code, lkTcX64_f0_bnds) :=
  compileModuleTablesAux_of_flat_eq (ffs := lkTcX64_f0_flat) rfl
    (by t_kernel_rfl)

theorem lkTcX64_f8_cm :
    compileModuleTablesAux x64Isa x64LegalTarget 8 lkTcX64_c8_ext [] 0 []
      lkTcX64_f8_fns lkTcX64_f8_hints =
    .ok (lkTcX64_f8_code, lkTcX64_f8_bnds) :=
  compileModuleTablesAux_of_flat_eq (ffs := lkTcX64_f8_flat) rfl
    (by t_kernel_rfl)

theorem lkTcX64_f16_cm :
    compileModuleTablesAux x64Isa x64LegalTarget 8 lkTcX64_c16_ext [] 0 []
      lkTcX64_f16_fns lkTcX64_f16_hints =
    .ok (lkTcX64_f16_code, lkTcX64_f16_bnds) :=
  compileModuleTablesAux_of_flat_eq (ffs := lkTcX64_f16_flat) rfl
    (by t_kernel_rfl)

theorem lkTcX64_f24_cm :
    compileModuleTablesAux x64Isa x64LegalTarget 8 lkTcX64_c24_ext [] 0 []
      lkTcX64_f24_fns lkTcX64_f24_hints =
    .ok (lkTcX64_f24_code, lkTcX64_f24_bnds) :=
  compileModuleTablesAux_of_flat_eq (ffs := lkTcX64_f24_flat) rfl
    (by t_kernel_rfl)

theorem lkTcX64_f32_cm :
    compileModuleTablesAux x64Isa x64LegalTarget 8 lkTcX64_c32_ext [] 0 []
      lkTcX64_f32_fns lkTcX64_f32_hints =
    .ok (lkTcX64_f32_code, lkTcX64_f32_bnds) :=
  compileModuleTablesAux_of_flat_eq (ffs := lkTcX64_f32_flat) rfl
    (by t_kernel_rfl)

theorem lkTcX64_f40_cm :
    compileModuleTablesAux x64Isa x64LegalTarget 8 lkTcX64_c40_ext [] 0 []
      lkTcX64_f40_fns lkTcX64_f40_hints =
    .ok (lkTcX64_f40_code, lkTcX64_f40_bnds) :=
  compileModuleTablesAux_of_flat_eq (ffs := lkTcX64_f40_flat) rfl
    (by t_kernel_rfl)

theorem lkTcX64_f48_cm :
    compileModuleBudgetRecTablesAuxSupp x64Isa x64LegalTarget 8
      lkTcX64_c41_recSigs lkTcX64_c41_ext [] 0 []
      lkTcX64_f48_fns lkTcX64_f48_hints = .ok lkTcX64_f48_code :=
  compileModuleBudgetRecTablesAuxSupp_of_flat_eq
    (fbfs := [⟨lkTcX64Mat.flat.f48, lkTcX64_f48_mf, lkTcX64_f48_me⟩])
    rfl (by t_kernel_rfl)

theorem lkTcX64_f56_cm :
    compileModuleBudgetRecTablesAuxSupp x64Isa x64LegalTarget 8
      lkTcX64_c41_recSigs lkTcX64_c41_ext [] 0 []
      lkTcX64_f56_fns lkTcX64_f56_hints = .ok lkTcX64_f56_code :=
  compileModuleBudgetRecTablesAuxSupp_of_flat_eq
    (fbfs := [⟨lkTcX64Mat.flat.f56, lkTcX64_f56_mf, lkTcX64_f56_me⟩])
    rfl (by t_kernel_rfl)

theorem lkTcX64_f64_cm :
    compileModuleBudgetRecTablesAuxSupp x64Isa x64LegalTarget 8
      lkTcX64_c41_recSigs lkTcX64_c41_ext [] 0 []
      lkTcX64_f64_fns lkTcX64_f64_hints = .ok lkTcX64_f64_code :=
  compileModuleBudgetRecTablesAuxSupp_of_flat_eq
    (fbfs := [⟨lkTcX64Mat.flat.f64, lkTcX64_f64_mf, lkTcX64_f64_me⟩])
    rfl (by t_kernel_rfl)

theorem lkTcX64_f72_cm :
    compileModuleBudgetRecTablesAuxSupp x64Isa x64LegalTarget 8
      lkTcX64_c41_recSigs lkTcX64_c41_ext [] 0 []
      lkTcX64_f72_fns lkTcX64_f72_hints = .ok lkTcX64_f72_code :=
  compileModuleBudgetRecTablesAuxSupp_of_flat_eq
    (fbfs := [⟨lkTcX64Mat.flat.f72, lkTcX64_f72_mf, lkTcX64_f72_me⟩])
    rfl (by t_kernel_rfl)

theorem lkTcX64_f80_cm :
    compileModuleBudgetRecTablesAuxSupp x64Isa x64LegalTarget 8
      lkTcX64_c41_recSigs lkTcX64_c41_ext [] 0 []
      lkTcX64_f80_fns lkTcX64_f80_hints = .ok lkTcX64_f80_code :=
  compileModuleBudgetRecTablesAuxSupp_of_flat_eq
    (fbfs := [⟨lkTcX64Mat.flat.f80, lkTcX64_f80_mf, lkTcX64_f80_me⟩])
    rfl (by t_kernel_rfl)

theorem lkTcX64_f88_cm :
    compileModuleBudgetRecTablesAuxSupp x64Isa x64LegalTarget 8
      lkTcX64_c41_recSigs lkTcX64_c41_ext [] 0 []
      lkTcX64_f88_fns lkTcX64_f88_hints = .ok lkTcX64_f88_code :=
  compileModuleBudgetRecTablesAuxSupp_of_flat_eq
    (fbfs := [⟨lkTcX64Mat.flat.f88, lkTcX64_f88_mf, lkTcX64_f88_me⟩])
    rfl (by t_kernel_rfl)

theorem lkTcX64_f96_cm :
    compileModuleBudgetRecTablesAuxSupp x64Isa x64LegalTarget 8
      lkTcX64_c41_recSigs lkTcX64_c41_ext [] 0 []
      lkTcX64_f96_fns lkTcX64_f96_hints = .ok lkTcX64_f96_code :=
  compileModuleBudgetRecTablesAuxSupp_of_flat_eq
    (fbfs := [⟨lkTcX64Mat.flat.f96, lkTcX64_f96_mf, lkTcX64_f96_me⟩])
    rfl (by t_kernel_rfl)

end LeanQbeTest.T.Lk3aTypeCheckerX64S0
