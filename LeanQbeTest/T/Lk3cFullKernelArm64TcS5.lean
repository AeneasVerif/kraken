/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbeTest.T.Lk3cFullKernelArm64TcPlan
import LeanQbe.T.MainCertSccElab
import LeanQbe.T.FlatLemmas

/-! Arm64 full-kernel `TypeChecker` shard `5/8` (`12` fns). -/

set_option autoImplicit false

public section

namespace LeanQbeTest.T.Lk3cFullKernelArm64TcS5

open LeanQbe.T LeanQbe.T.Arm64 LeanQbeTest.T.Lk3cFullKernelArm64TcPlan

theorem lkFkTcArm64_f5_cm :
    compileModuleTablesAux armIsa armLegalTarget 0 lkFkTcArm64_c5_ext [] 0 []
      lkFkTcArm64_f5_fns lkFkTcArm64_f5_hints =
    .ok (lkFkTcArm64_f5_code, lkFkTcArm64_f5_bnds) :=
  compileModuleTablesAux_of_flat_eq (ffs := lkFkTcArm64_f5_flat) rfl
    (by t_kernel_rfl)

theorem lkFkTcArm64_f13_cm :
    compileModuleTablesAux armIsa armLegalTarget 0 lkFkTcArm64_c13_ext [] 0 []
      lkFkTcArm64_f13_fns lkFkTcArm64_f13_hints =
    .ok (lkFkTcArm64_f13_code, lkFkTcArm64_f13_bnds) :=
  compileModuleTablesAux_of_flat_eq (ffs := lkFkTcArm64_f13_flat) rfl
    (by t_kernel_rfl)

theorem lkFkTcArm64_f21_cm :
    compileModuleTablesAux armIsa armLegalTarget 0 lkFkTcArm64_c21_ext [] 0 []
      lkFkTcArm64_f21_fns lkFkTcArm64_f21_hints =
    .ok (lkFkTcArm64_f21_code, lkFkTcArm64_f21_bnds) :=
  compileModuleTablesAux_of_flat_eq (ffs := lkFkTcArm64_f21_flat) rfl
    (by t_kernel_rfl)

theorem lkFkTcArm64_f29_cm :
    compileModuleTablesAux armIsa armLegalTarget 0 lkFkTcArm64_c29_ext [] 0 []
      lkFkTcArm64_f29_fns lkFkTcArm64_f29_hints =
    .ok (lkFkTcArm64_f29_code, lkFkTcArm64_f29_bnds) :=
  compileModuleTablesAux_of_flat_eq (ffs := lkFkTcArm64_f29_flat) rfl
    (by t_kernel_rfl)

theorem lkFkTcArm64_f37_cm :
    compileModuleTablesAux armIsa armLegalTarget 0 lkFkTcArm64_c37_ext [] 0 []
      lkFkTcArm64_f37_fns lkFkTcArm64_f37_hints =
    .ok (lkFkTcArm64_f37_code, lkFkTcArm64_f37_bnds) :=
  compileModuleTablesAux_of_flat_eq (ffs := lkFkTcArm64_f37_flat) rfl
    (by t_kernel_rfl)

theorem lkFkTcArm64_f45_cm :
    compileModuleBudgetRecTablesAuxSupp armIsa armLegalTarget 0
      lkFkTcArm64_c39_recSigs lkFkTcArm64_c39_ext [] 0 []
      lkFkTcArm64_f45_fns lkFkTcArm64_f45_hints = .ok lkFkTcArm64_f45_code :=
  compileModuleBudgetRecTablesAuxSupp_of_flat_eq
    (fbfs := [⟨lkFkTcArm64Mat.flat.f45, lkFkTcArm64_f45_mf, lkFkTcArm64_f45_me⟩])
    rfl (by t_kernel_rfl)

theorem lkFkTcArm64_f53_cm :
    compileModuleBudgetRecTablesAuxSupp armIsa armLegalTarget 0
      lkFkTcArm64_c39_recSigs lkFkTcArm64_c39_ext [] 0 []
      lkFkTcArm64_f53_fns lkFkTcArm64_f53_hints = .ok lkFkTcArm64_f53_code :=
  compileModuleBudgetRecTablesAuxSupp_of_flat_eq
    (fbfs := [⟨lkFkTcArm64Mat.flat.f53, lkFkTcArm64_f53_mf, lkFkTcArm64_f53_me⟩])
    rfl (by t_kernel_rfl)

theorem lkFkTcArm64_f61_cm :
    compileModuleBudgetRecTablesAuxSupp armIsa armLegalTarget 0
      lkFkTcArm64_c39_recSigs lkFkTcArm64_c39_ext [] 0 []
      lkFkTcArm64_f61_fns lkFkTcArm64_f61_hints = .ok lkFkTcArm64_f61_code :=
  compileModuleBudgetRecTablesAuxSupp_of_flat_eq
    (fbfs := [⟨lkFkTcArm64Mat.flat.f61, lkFkTcArm64_f61_mf, lkFkTcArm64_f61_me⟩])
    rfl (by t_kernel_rfl)

theorem lkFkTcArm64_f69_cm :
    compileModuleBudgetRecTablesAuxSupp armIsa armLegalTarget 0
      lkFkTcArm64_c39_recSigs lkFkTcArm64_c39_ext [] 0 []
      lkFkTcArm64_f69_fns lkFkTcArm64_f69_hints = .ok lkFkTcArm64_f69_code :=
  compileModuleBudgetRecTablesAuxSupp_of_flat_eq
    (fbfs := [⟨lkFkTcArm64Mat.flat.f69, lkFkTcArm64_f69_mf, lkFkTcArm64_f69_me⟩])
    rfl (by t_kernel_rfl)

theorem lkFkTcArm64_f77_cm :
    compileModuleBudgetRecTablesAuxSupp armIsa armLegalTarget 0
      lkFkTcArm64_c39_recSigs lkFkTcArm64_c39_ext [] 0 []
      lkFkTcArm64_f77_fns lkFkTcArm64_f77_hints = .ok lkFkTcArm64_f77_code :=
  compileModuleBudgetRecTablesAuxSupp_of_flat_eq
    (fbfs := [⟨lkFkTcArm64Mat.flat.f77, lkFkTcArm64_f77_mf, lkFkTcArm64_f77_me⟩])
    rfl (by t_kernel_rfl)

theorem lkFkTcArm64_f85_cm :
    compileModuleBudgetRecTablesAuxSupp armIsa armLegalTarget 0
      lkFkTcArm64_c39_recSigs lkFkTcArm64_c39_ext [] 0 []
      lkFkTcArm64_f85_fns lkFkTcArm64_f85_hints = .ok lkFkTcArm64_f85_code :=
  compileModuleBudgetRecTablesAuxSupp_of_flat_eq
    (fbfs := [⟨lkFkTcArm64Mat.flat.f85, lkFkTcArm64_f85_mf, lkFkTcArm64_f85_me⟩])
    rfl (by t_kernel_rfl)

theorem lkFkTcArm64_f93_cm :
    compileModuleTablesAux armIsa armLegalTarget 0 lkFkTcArm64_c40_ext [] 0 []
      lkFkTcArm64_f93_fns lkFkTcArm64_f93_hints =
    .ok (lkFkTcArm64_f93_code, lkFkTcArm64_f93_bnds) :=
  compileModuleTablesAux_of_flat_eq (ffs := lkFkTcArm64_f93_flat) rfl
    (by t_kernel_rfl)

end LeanQbeTest.T.Lk3cFullKernelArm64TcS5
