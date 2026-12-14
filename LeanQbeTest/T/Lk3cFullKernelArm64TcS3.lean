/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbeTest.T.Lk3cFullKernelArm64TcPlan
import LeanQbe.T.MainCertSccElab
import LeanQbe.T.FlatLemmas

/-! Arm64 full-kernel `TypeChecker` shard `3/8` (`12` fns). -/

set_option autoImplicit false

public section

namespace LeanQbeTest.T.Lk3cFullKernelArm64TcS3

open LeanQbe.T LeanQbe.T.Arm64 LeanQbeTest.T.Lk3cFullKernelArm64TcPlan

theorem lkFkTcArm64_f3_cm :
    compileModuleTablesAux armIsa armLegalTarget 0 lkFkTcArm64_c3_ext [] 0 []
      lkFkTcArm64_f3_fns lkFkTcArm64_f3_hints =
    .ok (lkFkTcArm64_f3_code, lkFkTcArm64_f3_bnds) :=
  compileModuleTablesAux_of_flat_eq (ffs := lkFkTcArm64_f3_flat) rfl
    (by t_kernel_rfl)

theorem lkFkTcArm64_f11_cm :
    compileModuleTablesAux armIsa armLegalTarget 0 lkFkTcArm64_c11_ext [] 0 []
      lkFkTcArm64_f11_fns lkFkTcArm64_f11_hints =
    .ok (lkFkTcArm64_f11_code, lkFkTcArm64_f11_bnds) :=
  compileModuleTablesAux_of_flat_eq (ffs := lkFkTcArm64_f11_flat) rfl
    (by t_kernel_rfl)

theorem lkFkTcArm64_f19_cm :
    compileModuleTablesAux armIsa armLegalTarget 0 lkFkTcArm64_c19_ext [] 0 []
      lkFkTcArm64_f19_fns lkFkTcArm64_f19_hints =
    .ok (lkFkTcArm64_f19_code, lkFkTcArm64_f19_bnds) :=
  compileModuleTablesAux_of_flat_eq (ffs := lkFkTcArm64_f19_flat) rfl
    (by t_kernel_rfl)

theorem lkFkTcArm64_f27_cm :
    compileModuleTablesAux armIsa armLegalTarget 0 lkFkTcArm64_c27_ext [] 0 []
      lkFkTcArm64_f27_fns lkFkTcArm64_f27_hints =
    .ok (lkFkTcArm64_f27_code, lkFkTcArm64_f27_bnds) :=
  compileModuleTablesAux_of_flat_eq (ffs := lkFkTcArm64_f27_flat) rfl
    (by t_kernel_rfl)

theorem lkFkTcArm64_f35_cm :
    compileModuleTablesAux armIsa armLegalTarget 0 lkFkTcArm64_c35_ext [] 0 []
      lkFkTcArm64_f35_fns lkFkTcArm64_f35_hints =
    .ok (lkFkTcArm64_f35_code, lkFkTcArm64_f35_bnds) :=
  compileModuleTablesAux_of_flat_eq (ffs := lkFkTcArm64_f35_flat) rfl
    (by t_kernel_rfl)

theorem lkFkTcArm64_f43_cm :
    compileModuleBudgetRecTablesAuxSupp armIsa armLegalTarget 0
      lkFkTcArm64_c39_recSigs lkFkTcArm64_c39_ext [] 0 []
      lkFkTcArm64_f43_fns lkFkTcArm64_f43_hints = .ok lkFkTcArm64_f43_code :=
  compileModuleBudgetRecTablesAuxSupp_of_flat_eq
    (fbfs := [⟨lkFkTcArm64Mat.flat.f43, lkFkTcArm64_f43_mf, lkFkTcArm64_f43_me⟩])
    rfl (by t_kernel_rfl)

theorem lkFkTcArm64_f51_cm :
    compileModuleBudgetRecTablesAuxSupp armIsa armLegalTarget 0
      lkFkTcArm64_c39_recSigs lkFkTcArm64_c39_ext [] 0 []
      lkFkTcArm64_f51_fns lkFkTcArm64_f51_hints = .ok lkFkTcArm64_f51_code :=
  compileModuleBudgetRecTablesAuxSupp_of_flat_eq
    (fbfs := [⟨lkFkTcArm64Mat.flat.f51, lkFkTcArm64_f51_mf, lkFkTcArm64_f51_me⟩])
    rfl (by t_kernel_rfl)

theorem lkFkTcArm64_f59_cm :
    compileModuleBudgetRecTablesAuxSupp armIsa armLegalTarget 0
      lkFkTcArm64_c39_recSigs lkFkTcArm64_c39_ext [] 0 []
      lkFkTcArm64_f59_fns lkFkTcArm64_f59_hints = .ok lkFkTcArm64_f59_code :=
  compileModuleBudgetRecTablesAuxSupp_of_flat_eq
    (fbfs := [⟨lkFkTcArm64Mat.flat.f59, lkFkTcArm64_f59_mf, lkFkTcArm64_f59_me⟩])
    rfl (by t_kernel_rfl)

theorem lkFkTcArm64_f67_cm :
    compileModuleBudgetRecTablesAuxSupp armIsa armLegalTarget 0
      lkFkTcArm64_c39_recSigs lkFkTcArm64_c39_ext [] 0 []
      lkFkTcArm64_f67_fns lkFkTcArm64_f67_hints = .ok lkFkTcArm64_f67_code :=
  compileModuleBudgetRecTablesAuxSupp_of_flat_eq
    (fbfs := [⟨lkFkTcArm64Mat.flat.f67, lkFkTcArm64_f67_mf, lkFkTcArm64_f67_me⟩])
    rfl (by t_kernel_rfl)

theorem lkFkTcArm64_f75_cm :
    compileModuleBudgetRecTablesAuxSupp armIsa armLegalTarget 0
      lkFkTcArm64_c39_recSigs lkFkTcArm64_c39_ext [] 0 []
      lkFkTcArm64_f75_fns lkFkTcArm64_f75_hints = .ok lkFkTcArm64_f75_code :=
  compileModuleBudgetRecTablesAuxSupp_of_flat_eq
    (fbfs := [⟨lkFkTcArm64Mat.flat.f75, lkFkTcArm64_f75_mf, lkFkTcArm64_f75_me⟩])
    rfl (by t_kernel_rfl)

theorem lkFkTcArm64_f83_cm :
    compileModuleBudgetRecTablesAuxSupp armIsa armLegalTarget 0
      lkFkTcArm64_c39_recSigs lkFkTcArm64_c39_ext [] 0 []
      lkFkTcArm64_f83_fns lkFkTcArm64_f83_hints = .ok lkFkTcArm64_f83_code :=
  compileModuleBudgetRecTablesAuxSupp_of_flat_eq
    (fbfs := [⟨lkFkTcArm64Mat.flat.f83, lkFkTcArm64_f83_mf, lkFkTcArm64_f83_me⟩])
    rfl (by t_kernel_rfl)

theorem lkFkTcArm64_f91_cm :
    compileModuleBudgetRecTablesAuxSupp armIsa armLegalTarget 0
      lkFkTcArm64_c39_recSigs lkFkTcArm64_c39_ext [] 0 []
      lkFkTcArm64_f91_fns lkFkTcArm64_f91_hints = .ok lkFkTcArm64_f91_code :=
  compileModuleBudgetRecTablesAuxSupp_of_flat_eq
    (fbfs := [⟨lkFkTcArm64Mat.flat.f91, lkFkTcArm64_f91_mf, lkFkTcArm64_f91_me⟩])
    rfl (by t_kernel_rfl)

end LeanQbeTest.T.Lk3cFullKernelArm64TcS3
