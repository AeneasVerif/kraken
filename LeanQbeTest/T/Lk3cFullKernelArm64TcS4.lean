/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbeTest.T.Lk3cFullKernelArm64TcPlan
import LeanQbe.T.MainCertSccElab
import LeanQbe.T.FlatLemmas

/-! Arm64 full-kernel `TypeChecker` shard `4/8` (`12` fns). -/

set_option autoImplicit false

public section

namespace LeanQbeTest.T.Lk3cFullKernelArm64TcS4

open LeanQbe.T LeanQbe.T.Arm64 LeanQbeTest.T.Lk3cFullKernelArm64TcPlan

theorem lkFkTcArm64_f4_cm :
    compileModuleTablesAux armIsa armLegalTarget 0 lkFkTcArm64_c4_ext [] 0 []
      lkFkTcArm64_f4_fns lkFkTcArm64_f4_hints =
    .ok (lkFkTcArm64_f4_code, lkFkTcArm64_f4_bnds) :=
  compileModuleTablesAux_of_flat_eq (ffs := lkFkTcArm64_f4_flat) rfl
    (by t_kernel_rfl)

theorem lkFkTcArm64_f12_cm :
    compileModuleTablesAux armIsa armLegalTarget 0 lkFkTcArm64_c12_ext [] 0 []
      lkFkTcArm64_f12_fns lkFkTcArm64_f12_hints =
    .ok (lkFkTcArm64_f12_code, lkFkTcArm64_f12_bnds) :=
  compileModuleTablesAux_of_flat_eq (ffs := lkFkTcArm64_f12_flat) rfl
    (by t_kernel_rfl)

theorem lkFkTcArm64_f20_cm :
    compileModuleTablesAux armIsa armLegalTarget 0 lkFkTcArm64_c20_ext [] 0 []
      lkFkTcArm64_f20_fns lkFkTcArm64_f20_hints =
    .ok (lkFkTcArm64_f20_code, lkFkTcArm64_f20_bnds) :=
  compileModuleTablesAux_of_flat_eq (ffs := lkFkTcArm64_f20_flat) rfl
    (by t_kernel_rfl)

theorem lkFkTcArm64_f28_cm :
    compileModuleTablesAux armIsa armLegalTarget 0 lkFkTcArm64_c28_ext [] 0 []
      lkFkTcArm64_f28_fns lkFkTcArm64_f28_hints =
    .ok (lkFkTcArm64_f28_code, lkFkTcArm64_f28_bnds) :=
  compileModuleTablesAux_of_flat_eq (ffs := lkFkTcArm64_f28_flat) rfl
    (by t_kernel_rfl)

theorem lkFkTcArm64_f36_cm :
    compileModuleTablesAux armIsa armLegalTarget 0 lkFkTcArm64_c36_ext [] 0 []
      lkFkTcArm64_f36_fns lkFkTcArm64_f36_hints =
    .ok (lkFkTcArm64_f36_code, lkFkTcArm64_f36_bnds) :=
  compileModuleTablesAux_of_flat_eq (ffs := lkFkTcArm64_f36_flat) rfl
    (by t_kernel_rfl)

theorem lkFkTcArm64_f44_cm :
    compileModuleBudgetRecTablesAuxSupp armIsa armLegalTarget 0
      lkFkTcArm64_c39_recSigs lkFkTcArm64_c39_ext [] 0 []
      lkFkTcArm64_f44_fns lkFkTcArm64_f44_hints = .ok lkFkTcArm64_f44_code :=
  compileModuleBudgetRecTablesAuxSupp_of_flat_eq
    (fbfs := [⟨lkFkTcArm64Mat.flat.f44, lkFkTcArm64_f44_mf, lkFkTcArm64_f44_me⟩])
    rfl (by t_kernel_rfl)

theorem lkFkTcArm64_f52_cm :
    compileModuleBudgetRecTablesAuxSupp armIsa armLegalTarget 0
      lkFkTcArm64_c39_recSigs lkFkTcArm64_c39_ext [] 0 []
      lkFkTcArm64_f52_fns lkFkTcArm64_f52_hints = .ok lkFkTcArm64_f52_code :=
  compileModuleBudgetRecTablesAuxSupp_of_flat_eq
    (fbfs := [⟨lkFkTcArm64Mat.flat.f52, lkFkTcArm64_f52_mf, lkFkTcArm64_f52_me⟩])
    rfl (by t_kernel_rfl)

theorem lkFkTcArm64_f60_cm :
    compileModuleBudgetRecTablesAuxSupp armIsa armLegalTarget 0
      lkFkTcArm64_c39_recSigs lkFkTcArm64_c39_ext [] 0 []
      lkFkTcArm64_f60_fns lkFkTcArm64_f60_hints = .ok lkFkTcArm64_f60_code :=
  compileModuleBudgetRecTablesAuxSupp_of_flat_eq
    (fbfs := [⟨lkFkTcArm64Mat.flat.f60, lkFkTcArm64_f60_mf, lkFkTcArm64_f60_me⟩])
    rfl (by t_kernel_rfl)

theorem lkFkTcArm64_f68_cm :
    compileModuleBudgetRecTablesAuxSupp armIsa armLegalTarget 0
      lkFkTcArm64_c39_recSigs lkFkTcArm64_c39_ext [] 0 []
      lkFkTcArm64_f68_fns lkFkTcArm64_f68_hints = .ok lkFkTcArm64_f68_code :=
  compileModuleBudgetRecTablesAuxSupp_of_flat_eq
    (fbfs := [⟨lkFkTcArm64Mat.flat.f68, lkFkTcArm64_f68_mf, lkFkTcArm64_f68_me⟩])
    rfl (by t_kernel_rfl)

theorem lkFkTcArm64_f76_cm :
    compileModuleBudgetRecTablesAuxSupp armIsa armLegalTarget 0
      lkFkTcArm64_c39_recSigs lkFkTcArm64_c39_ext [] 0 []
      lkFkTcArm64_f76_fns lkFkTcArm64_f76_hints = .ok lkFkTcArm64_f76_code :=
  compileModuleBudgetRecTablesAuxSupp_of_flat_eq
    (fbfs := [⟨lkFkTcArm64Mat.flat.f76, lkFkTcArm64_f76_mf, lkFkTcArm64_f76_me⟩])
    rfl (by t_kernel_rfl)

theorem lkFkTcArm64_f84_cm :
    compileModuleBudgetRecTablesAuxSupp armIsa armLegalTarget 0
      lkFkTcArm64_c39_recSigs lkFkTcArm64_c39_ext [] 0 []
      lkFkTcArm64_f84_fns lkFkTcArm64_f84_hints = .ok lkFkTcArm64_f84_code :=
  compileModuleBudgetRecTablesAuxSupp_of_flat_eq
    (fbfs := [⟨lkFkTcArm64Mat.flat.f84, lkFkTcArm64_f84_mf, lkFkTcArm64_f84_me⟩])
    rfl (by t_kernel_rfl)

theorem lkFkTcArm64_f92_cm :
    compileModuleBudgetRecTablesAuxSupp armIsa armLegalTarget 0
      lkFkTcArm64_c39_recSigs lkFkTcArm64_c39_ext [] 0 []
      lkFkTcArm64_f92_fns lkFkTcArm64_f92_hints = .ok lkFkTcArm64_f92_code :=
  compileModuleBudgetRecTablesAuxSupp_of_flat_eq
    (fbfs := [⟨lkFkTcArm64Mat.flat.f92, lkFkTcArm64_f92_mf, lkFkTcArm64_f92_me⟩])
    rfl (by t_kernel_rfl)

end LeanQbeTest.T.Lk3cFullKernelArm64TcS4
