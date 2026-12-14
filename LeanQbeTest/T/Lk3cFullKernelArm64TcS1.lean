/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbeTest.T.Lk3cFullKernelArm64TcPlan
import LeanQbe.T.MainCertSccElab
import LeanQbe.T.FlatLemmas

/-! Arm64 full-kernel `TypeChecker` shard `1/8` (`12` fns). -/

set_option autoImplicit false

public section

namespace LeanQbeTest.T.Lk3cFullKernelArm64TcS1

open LeanQbe.T LeanQbe.T.Arm64 LeanQbeTest.T.Lk3cFullKernelArm64TcPlan

theorem lkFkTcArm64_f1_cm :
    compileModuleTablesAux armIsa armLegalTarget 0 lkFkTcArm64_c1_ext [] 0 []
      lkFkTcArm64_f1_fns lkFkTcArm64_f1_hints =
    .ok (lkFkTcArm64_f1_code, lkFkTcArm64_f1_bnds) :=
  compileModuleTablesAux_of_flat_eq (ffs := lkFkTcArm64_f1_flat) rfl
    (by t_kernel_rfl)

theorem lkFkTcArm64_f9_cm :
    compileModuleTablesAux armIsa armLegalTarget 0 lkFkTcArm64_c9_ext [] 0 []
      lkFkTcArm64_f9_fns lkFkTcArm64_f9_hints =
    .ok (lkFkTcArm64_f9_code, lkFkTcArm64_f9_bnds) :=
  compileModuleTablesAux_of_flat_eq (ffs := lkFkTcArm64_f9_flat) rfl
    (by t_kernel_rfl)

theorem lkFkTcArm64_f17_cm :
    compileModuleTablesAux armIsa armLegalTarget 0 lkFkTcArm64_c17_ext [] 0 []
      lkFkTcArm64_f17_fns lkFkTcArm64_f17_hints =
    .ok (lkFkTcArm64_f17_code, lkFkTcArm64_f17_bnds) :=
  compileModuleTablesAux_of_flat_eq (ffs := lkFkTcArm64_f17_flat) rfl
    (by t_kernel_rfl)

theorem lkFkTcArm64_f25_cm :
    compileModuleTablesAux armIsa armLegalTarget 0 lkFkTcArm64_c25_ext [] 0 []
      lkFkTcArm64_f25_fns lkFkTcArm64_f25_hints =
    .ok (lkFkTcArm64_f25_code, lkFkTcArm64_f25_bnds) :=
  compileModuleTablesAux_of_flat_eq (ffs := lkFkTcArm64_f25_flat) rfl
    (by t_kernel_rfl)

theorem lkFkTcArm64_f33_cm :
    compileModuleTablesAux armIsa armLegalTarget 0 lkFkTcArm64_c33_ext [] 0 []
      lkFkTcArm64_f33_fns lkFkTcArm64_f33_hints =
    .ok (lkFkTcArm64_f33_code, lkFkTcArm64_f33_bnds) :=
  compileModuleTablesAux_of_flat_eq (ffs := lkFkTcArm64_f33_flat) rfl
    (by t_kernel_rfl)

theorem lkFkTcArm64_f41_cm :
    compileModuleBudgetRecTablesAuxSupp armIsa armLegalTarget 0
      lkFkTcArm64_c39_recSigs lkFkTcArm64_c39_ext [] 0 []
      lkFkTcArm64_f41_fns lkFkTcArm64_f41_hints = .ok lkFkTcArm64_f41_code :=
  compileModuleBudgetRecTablesAuxSupp_of_flat_eq
    (fbfs := [⟨lkFkTcArm64Mat.flat.f41, lkFkTcArm64_f41_mf, lkFkTcArm64_f41_me⟩])
    rfl (by t_kernel_rfl)

theorem lkFkTcArm64_f49_cm :
    compileModuleBudgetRecTablesAuxSupp armIsa armLegalTarget 0
      lkFkTcArm64_c39_recSigs lkFkTcArm64_c39_ext [] 0 []
      lkFkTcArm64_f49_fns lkFkTcArm64_f49_hints = .ok lkFkTcArm64_f49_code :=
  compileModuleBudgetRecTablesAuxSupp_of_flat_eq
    (fbfs := [⟨lkFkTcArm64Mat.flat.f49, lkFkTcArm64_f49_mf, lkFkTcArm64_f49_me⟩])
    rfl (by t_kernel_rfl)

theorem lkFkTcArm64_f57_cm :
    compileModuleBudgetRecTablesAuxSupp armIsa armLegalTarget 0
      lkFkTcArm64_c39_recSigs lkFkTcArm64_c39_ext [] 0 []
      lkFkTcArm64_f57_fns lkFkTcArm64_f57_hints = .ok lkFkTcArm64_f57_code :=
  compileModuleBudgetRecTablesAuxSupp_of_flat_eq
    (fbfs := [⟨lkFkTcArm64Mat.flat.f57, lkFkTcArm64_f57_mf, lkFkTcArm64_f57_me⟩])
    rfl (by t_kernel_rfl)

theorem lkFkTcArm64_f65_cm :
    compileModuleBudgetRecTablesAuxSupp armIsa armLegalTarget 0
      lkFkTcArm64_c39_recSigs lkFkTcArm64_c39_ext [] 0 []
      lkFkTcArm64_f65_fns lkFkTcArm64_f65_hints = .ok lkFkTcArm64_f65_code :=
  compileModuleBudgetRecTablesAuxSupp_of_flat_eq
    (fbfs := [⟨lkFkTcArm64Mat.flat.f65, lkFkTcArm64_f65_mf, lkFkTcArm64_f65_me⟩])
    rfl (by t_kernel_rfl)

theorem lkFkTcArm64_f73_cm :
    compileModuleBudgetRecTablesAuxSupp armIsa armLegalTarget 0
      lkFkTcArm64_c39_recSigs lkFkTcArm64_c39_ext [] 0 []
      lkFkTcArm64_f73_fns lkFkTcArm64_f73_hints = .ok lkFkTcArm64_f73_code :=
  compileModuleBudgetRecTablesAuxSupp_of_flat_eq
    (fbfs := [⟨lkFkTcArm64Mat.flat.f73, lkFkTcArm64_f73_mf, lkFkTcArm64_f73_me⟩])
    rfl (by t_kernel_rfl)

theorem lkFkTcArm64_f81_cm :
    compileModuleBudgetRecTablesAuxSupp armIsa armLegalTarget 0
      lkFkTcArm64_c39_recSigs lkFkTcArm64_c39_ext [] 0 []
      lkFkTcArm64_f81_fns lkFkTcArm64_f81_hints = .ok lkFkTcArm64_f81_code :=
  compileModuleBudgetRecTablesAuxSupp_of_flat_eq
    (fbfs := [⟨lkFkTcArm64Mat.flat.f81, lkFkTcArm64_f81_mf, lkFkTcArm64_f81_me⟩])
    rfl (by t_kernel_rfl)

theorem lkFkTcArm64_f89_cm :
    compileModuleBudgetRecTablesAuxSupp armIsa armLegalTarget 0
      lkFkTcArm64_c39_recSigs lkFkTcArm64_c39_ext [] 0 []
      lkFkTcArm64_f89_fns lkFkTcArm64_f89_hints = .ok lkFkTcArm64_f89_code :=
  compileModuleBudgetRecTablesAuxSupp_of_flat_eq
    (fbfs := [⟨lkFkTcArm64Mat.flat.f89, lkFkTcArm64_f89_mf, lkFkTcArm64_f89_me⟩])
    rfl (by t_kernel_rfl)

end LeanQbeTest.T.Lk3cFullKernelArm64TcS1
