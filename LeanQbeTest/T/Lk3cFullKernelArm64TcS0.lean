/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbeTest.T.Lk3cFullKernelArm64TcPlan
import LeanQbe.T.MainCertSccElab
import LeanQbe.T.FlatLemmas

/-! Arm64 full-kernel `TypeChecker` shard `0/8` (`13` fns). -/

set_option autoImplicit false

public section

namespace LeanQbeTest.T.Lk3cFullKernelArm64TcS0

open LeanQbe.T LeanQbe.T.Arm64 LeanQbeTest.T.Lk3cFullKernelArm64TcPlan

theorem lkFkTcArm64_f0_cm :
    compileModuleTablesAux armIsa armLegalTarget 0 lkFkTcArm64_c0_ext [] 0 []
      lkFkTcArm64_f0_fns lkFkTcArm64_f0_hints =
    .ok (lkFkTcArm64_f0_code, lkFkTcArm64_f0_bnds) :=
  compileModuleTablesAux_of_flat_eq (ffs := lkFkTcArm64_f0_flat) rfl
    (by t_kernel_rfl)

theorem lkFkTcArm64_f8_cm :
    compileModuleTablesAux armIsa armLegalTarget 0 lkFkTcArm64_c8_ext [] 0 []
      lkFkTcArm64_f8_fns lkFkTcArm64_f8_hints =
    .ok (lkFkTcArm64_f8_code, lkFkTcArm64_f8_bnds) :=
  compileModuleTablesAux_of_flat_eq (ffs := lkFkTcArm64_f8_flat) rfl
    (by t_kernel_rfl)

theorem lkFkTcArm64_f16_cm :
    compileModuleTablesAux armIsa armLegalTarget 0 lkFkTcArm64_c16_ext [] 0 []
      lkFkTcArm64_f16_fns lkFkTcArm64_f16_hints =
    .ok (lkFkTcArm64_f16_code, lkFkTcArm64_f16_bnds) :=
  compileModuleTablesAux_of_flat_eq (ffs := lkFkTcArm64_f16_flat) rfl
    (by t_kernel_rfl)

theorem lkFkTcArm64_f24_cm :
    compileModuleTablesAux armIsa armLegalTarget 0 lkFkTcArm64_c24_ext [] 0 []
      lkFkTcArm64_f24_fns lkFkTcArm64_f24_hints =
    .ok (lkFkTcArm64_f24_code, lkFkTcArm64_f24_bnds) :=
  compileModuleTablesAux_of_flat_eq (ffs := lkFkTcArm64_f24_flat) rfl
    (by t_kernel_rfl)

theorem lkFkTcArm64_f32_cm :
    compileModuleTablesAux armIsa armLegalTarget 0 lkFkTcArm64_c32_ext [] 0 []
      lkFkTcArm64_f32_fns lkFkTcArm64_f32_hints =
    .ok (lkFkTcArm64_f32_code, lkFkTcArm64_f32_bnds) :=
  compileModuleTablesAux_of_flat_eq (ffs := lkFkTcArm64_f32_flat) rfl
    (by t_kernel_rfl)

theorem lkFkTcArm64_f40_cm :
    compileModuleBudgetRecTablesAuxSupp armIsa armLegalTarget 0
      lkFkTcArm64_c39_recSigs lkFkTcArm64_c39_ext [] 0 []
      lkFkTcArm64_f40_fns lkFkTcArm64_f40_hints = .ok lkFkTcArm64_f40_code :=
  compileModuleBudgetRecTablesAuxSupp_of_flat_eq
    (fbfs := [⟨lkFkTcArm64Mat.flat.f40, lkFkTcArm64_f40_mf, lkFkTcArm64_f40_me⟩])
    rfl (by t_kernel_rfl)

theorem lkFkTcArm64_f48_cm :
    compileModuleBudgetRecTablesAuxSupp armIsa armLegalTarget 0
      lkFkTcArm64_c39_recSigs lkFkTcArm64_c39_ext [] 0 []
      lkFkTcArm64_f48_fns lkFkTcArm64_f48_hints = .ok lkFkTcArm64_f48_code :=
  compileModuleBudgetRecTablesAuxSupp_of_flat_eq
    (fbfs := [⟨lkFkTcArm64Mat.flat.f48, lkFkTcArm64_f48_mf, lkFkTcArm64_f48_me⟩])
    rfl (by t_kernel_rfl)

theorem lkFkTcArm64_f56_cm :
    compileModuleBudgetRecTablesAuxSupp armIsa armLegalTarget 0
      lkFkTcArm64_c39_recSigs lkFkTcArm64_c39_ext [] 0 []
      lkFkTcArm64_f56_fns lkFkTcArm64_f56_hints = .ok lkFkTcArm64_f56_code :=
  compileModuleBudgetRecTablesAuxSupp_of_flat_eq
    (fbfs := [⟨lkFkTcArm64Mat.flat.f56, lkFkTcArm64_f56_mf, lkFkTcArm64_f56_me⟩])
    rfl (by t_kernel_rfl)

theorem lkFkTcArm64_f64_cm :
    compileModuleBudgetRecTablesAuxSupp armIsa armLegalTarget 0
      lkFkTcArm64_c39_recSigs lkFkTcArm64_c39_ext [] 0 []
      lkFkTcArm64_f64_fns lkFkTcArm64_f64_hints = .ok lkFkTcArm64_f64_code :=
  compileModuleBudgetRecTablesAuxSupp_of_flat_eq
    (fbfs := [⟨lkFkTcArm64Mat.flat.f64, lkFkTcArm64_f64_mf, lkFkTcArm64_f64_me⟩])
    rfl (by t_kernel_rfl)

theorem lkFkTcArm64_f72_cm :
    compileModuleBudgetRecTablesAuxSupp armIsa armLegalTarget 0
      lkFkTcArm64_c39_recSigs lkFkTcArm64_c39_ext [] 0 []
      lkFkTcArm64_f72_fns lkFkTcArm64_f72_hints = .ok lkFkTcArm64_f72_code :=
  compileModuleBudgetRecTablesAuxSupp_of_flat_eq
    (fbfs := [⟨lkFkTcArm64Mat.flat.f72, lkFkTcArm64_f72_mf, lkFkTcArm64_f72_me⟩])
    rfl (by t_kernel_rfl)

theorem lkFkTcArm64_f80_cm :
    compileModuleBudgetRecTablesAuxSupp armIsa armLegalTarget 0
      lkFkTcArm64_c39_recSigs lkFkTcArm64_c39_ext [] 0 []
      lkFkTcArm64_f80_fns lkFkTcArm64_f80_hints = .ok lkFkTcArm64_f80_code :=
  compileModuleBudgetRecTablesAuxSupp_of_flat_eq
    (fbfs := [⟨lkFkTcArm64Mat.flat.f80, lkFkTcArm64_f80_mf, lkFkTcArm64_f80_me⟩])
    rfl (by t_kernel_rfl)

theorem lkFkTcArm64_f88_cm :
    compileModuleBudgetRecTablesAuxSupp armIsa armLegalTarget 0
      lkFkTcArm64_c39_recSigs lkFkTcArm64_c39_ext [] 0 []
      lkFkTcArm64_f88_fns lkFkTcArm64_f88_hints = .ok lkFkTcArm64_f88_code :=
  compileModuleBudgetRecTablesAuxSupp_of_flat_eq
    (fbfs := [⟨lkFkTcArm64Mat.flat.f88, lkFkTcArm64_f88_mf, lkFkTcArm64_f88_me⟩])
    rfl (by t_kernel_rfl)

theorem lkFkTcArm64_f96_cm :
    compileModuleTablesAux armIsa armLegalTarget 0 lkFkTcArm64_c43_ext [] 0 []
      lkFkTcArm64_f96_fns lkFkTcArm64_f96_hints =
    .ok (lkFkTcArm64_f96_code, lkFkTcArm64_f96_bnds) :=
  compileModuleTablesAux_of_flat_eq (ffs := lkFkTcArm64_f96_flat) rfl
    (by t_kernel_rfl)

end LeanQbeTest.T.Lk3cFullKernelArm64TcS0
