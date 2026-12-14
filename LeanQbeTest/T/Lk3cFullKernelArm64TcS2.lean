/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbeTest.T.Lk3cFullKernelArm64TcPlan
import LeanQbe.T.MainCertSccElab
import LeanQbe.T.FlatLemmas

/-! Arm64 full-kernel `TypeChecker` shard `2/8` (`12` fns). -/

set_option autoImplicit false

public section

namespace LeanQbeTest.T.Lk3cFullKernelArm64TcS2

open LeanQbe.T LeanQbe.T.Arm64 LeanQbeTest.T.Lk3cFullKernelArm64TcPlan

theorem lkFkTcArm64_f2_cm :
    compileModuleTablesAux armIsa armLegalTarget 0 lkFkTcArm64_c2_ext [] 0 []
      lkFkTcArm64_f2_fns lkFkTcArm64_f2_hints =
    .ok (lkFkTcArm64_f2_code, lkFkTcArm64_f2_bnds) :=
  compileModuleTablesAux_of_flat_eq (ffs := lkFkTcArm64_f2_flat) rfl
    (by t_kernel_rfl)

theorem lkFkTcArm64_f10_cm :
    compileModuleTablesAux armIsa armLegalTarget 0 lkFkTcArm64_c10_ext [] 0 []
      lkFkTcArm64_f10_fns lkFkTcArm64_f10_hints =
    .ok (lkFkTcArm64_f10_code, lkFkTcArm64_f10_bnds) :=
  compileModuleTablesAux_of_flat_eq (ffs := lkFkTcArm64_f10_flat) rfl
    (by t_kernel_rfl)

theorem lkFkTcArm64_f18_cm :
    compileModuleTablesAux armIsa armLegalTarget 0 lkFkTcArm64_c18_ext [] 0 []
      lkFkTcArm64_f18_fns lkFkTcArm64_f18_hints =
    .ok (lkFkTcArm64_f18_code, lkFkTcArm64_f18_bnds) :=
  compileModuleTablesAux_of_flat_eq (ffs := lkFkTcArm64_f18_flat) rfl
    (by t_kernel_rfl)

theorem lkFkTcArm64_f26_cm :
    compileModuleTablesAux armIsa armLegalTarget 0 lkFkTcArm64_c26_ext [] 0 []
      lkFkTcArm64_f26_fns lkFkTcArm64_f26_hints =
    .ok (lkFkTcArm64_f26_code, lkFkTcArm64_f26_bnds) :=
  compileModuleTablesAux_of_flat_eq (ffs := lkFkTcArm64_f26_flat) rfl
    (by t_kernel_rfl)

theorem lkFkTcArm64_f34_cm :
    compileModuleTablesAux armIsa armLegalTarget 0 lkFkTcArm64_c34_ext [] 0 []
      lkFkTcArm64_f34_fns lkFkTcArm64_f34_hints =
    .ok (lkFkTcArm64_f34_code, lkFkTcArm64_f34_bnds) :=
  compileModuleTablesAux_of_flat_eq (ffs := lkFkTcArm64_f34_flat) rfl
    (by t_kernel_rfl)

theorem lkFkTcArm64_f42_cm :
    compileModuleBudgetRecTablesAuxSupp armIsa armLegalTarget 0
      lkFkTcArm64_c39_recSigs lkFkTcArm64_c39_ext [] 0 []
      lkFkTcArm64_f42_fns lkFkTcArm64_f42_hints = .ok lkFkTcArm64_f42_code :=
  compileModuleBudgetRecTablesAuxSupp_of_flat_eq
    (fbfs := [⟨lkFkTcArm64Mat.flat.f42, lkFkTcArm64_f42_mf, lkFkTcArm64_f42_me⟩])
    rfl (by t_kernel_rfl)

theorem lkFkTcArm64_f50_cm :
    compileModuleBudgetRecTablesAuxSupp armIsa armLegalTarget 0
      lkFkTcArm64_c39_recSigs lkFkTcArm64_c39_ext [] 0 []
      lkFkTcArm64_f50_fns lkFkTcArm64_f50_hints = .ok lkFkTcArm64_f50_code :=
  compileModuleBudgetRecTablesAuxSupp_of_flat_eq
    (fbfs := [⟨lkFkTcArm64Mat.flat.f50, lkFkTcArm64_f50_mf, lkFkTcArm64_f50_me⟩])
    rfl (by t_kernel_rfl)

theorem lkFkTcArm64_f58_cm :
    compileModuleBudgetRecTablesAuxSupp armIsa armLegalTarget 0
      lkFkTcArm64_c39_recSigs lkFkTcArm64_c39_ext [] 0 []
      lkFkTcArm64_f58_fns lkFkTcArm64_f58_hints = .ok lkFkTcArm64_f58_code :=
  compileModuleBudgetRecTablesAuxSupp_of_flat_eq
    (fbfs := [⟨lkFkTcArm64Mat.flat.f58, lkFkTcArm64_f58_mf, lkFkTcArm64_f58_me⟩])
    rfl (by t_kernel_rfl)

theorem lkFkTcArm64_f66_cm :
    compileModuleBudgetRecTablesAuxSupp armIsa armLegalTarget 0
      lkFkTcArm64_c39_recSigs lkFkTcArm64_c39_ext [] 0 []
      lkFkTcArm64_f66_fns lkFkTcArm64_f66_hints = .ok lkFkTcArm64_f66_code :=
  compileModuleBudgetRecTablesAuxSupp_of_flat_eq
    (fbfs := [⟨lkFkTcArm64Mat.flat.f66, lkFkTcArm64_f66_mf, lkFkTcArm64_f66_me⟩])
    rfl (by t_kernel_rfl)

theorem lkFkTcArm64_f74_cm :
    compileModuleBudgetRecTablesAuxSupp armIsa armLegalTarget 0
      lkFkTcArm64_c39_recSigs lkFkTcArm64_c39_ext [] 0 []
      lkFkTcArm64_f74_fns lkFkTcArm64_f74_hints = .ok lkFkTcArm64_f74_code :=
  compileModuleBudgetRecTablesAuxSupp_of_flat_eq
    (fbfs := [⟨lkFkTcArm64Mat.flat.f74, lkFkTcArm64_f74_mf, lkFkTcArm64_f74_me⟩])
    rfl (by t_kernel_rfl)

theorem lkFkTcArm64_f82_cm :
    compileModuleBudgetRecTablesAuxSupp armIsa armLegalTarget 0
      lkFkTcArm64_c39_recSigs lkFkTcArm64_c39_ext [] 0 []
      lkFkTcArm64_f82_fns lkFkTcArm64_f82_hints = .ok lkFkTcArm64_f82_code :=
  compileModuleBudgetRecTablesAuxSupp_of_flat_eq
    (fbfs := [⟨lkFkTcArm64Mat.flat.f82, lkFkTcArm64_f82_mf, lkFkTcArm64_f82_me⟩])
    rfl (by t_kernel_rfl)

theorem lkFkTcArm64_f90_cm :
    compileModuleBudgetRecTablesAuxSupp armIsa armLegalTarget 0
      lkFkTcArm64_c39_recSigs lkFkTcArm64_c39_ext [] 0 []
      lkFkTcArm64_f90_fns lkFkTcArm64_f90_hints = .ok lkFkTcArm64_f90_code :=
  compileModuleBudgetRecTablesAuxSupp_of_flat_eq
    (fbfs := [⟨lkFkTcArm64Mat.flat.f90, lkFkTcArm64_f90_mf, lkFkTcArm64_f90_me⟩])
    rfl (by t_kernel_rfl)

end LeanQbeTest.T.Lk3cFullKernelArm64TcS2
