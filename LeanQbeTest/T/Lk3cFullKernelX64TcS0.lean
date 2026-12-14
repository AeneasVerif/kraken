/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbeTest.T.Lk3cFullKernelX64TcPlan
import LeanQbe.T.MainCertSccElab
import LeanQbe.T.FlatLemmas

/-! X64 full-kernel `TypeChecker` shard `0/8` (`13` fns). -/

set_option autoImplicit false

public section

namespace LeanQbeTest.T.Lk3cFullKernelX64TcS0

open LeanQbe.T LeanQbe.T.Amd64 LeanQbeTest.T.Lk3cFullKernelX64TcPlan

theorem lkFkTcX64_f0_cm :
    compileModuleTablesAux x64Isa x64LegalTarget 8 lkFkTcX64_c0_ext [] 0 []
      lkFkTcX64_f0_fns lkFkTcX64_f0_hints =
    .ok (lkFkTcX64_f0_code, lkFkTcX64_f0_bnds) :=
  compileModuleTablesAux_of_flat_eq (ffs := lkFkTcX64_f0_flat) rfl
    (by t_kernel_rfl)

theorem lkFkTcX64_f8_cm :
    compileModuleTablesAux x64Isa x64LegalTarget 8 lkFkTcX64_c8_ext [] 0 []
      lkFkTcX64_f8_fns lkFkTcX64_f8_hints =
    .ok (lkFkTcX64_f8_code, lkFkTcX64_f8_bnds) :=
  compileModuleTablesAux_of_flat_eq (ffs := lkFkTcX64_f8_flat) rfl
    (by t_kernel_rfl)

theorem lkFkTcX64_f16_cm :
    compileModuleTablesAux x64Isa x64LegalTarget 8 lkFkTcX64_c16_ext [] 0 []
      lkFkTcX64_f16_fns lkFkTcX64_f16_hints =
    .ok (lkFkTcX64_f16_code, lkFkTcX64_f16_bnds) :=
  compileModuleTablesAux_of_flat_eq (ffs := lkFkTcX64_f16_flat) rfl
    (by t_kernel_rfl)

theorem lkFkTcX64_f24_cm :
    compileModuleTablesAux x64Isa x64LegalTarget 8 lkFkTcX64_c24_ext [] 0 []
      lkFkTcX64_f24_fns lkFkTcX64_f24_hints =
    .ok (lkFkTcX64_f24_code, lkFkTcX64_f24_bnds) :=
  compileModuleTablesAux_of_flat_eq (ffs := lkFkTcX64_f24_flat) rfl
    (by t_kernel_rfl)

theorem lkFkTcX64_f32_cm :
    compileModuleTablesAux x64Isa x64LegalTarget 8 lkFkTcX64_c32_ext [] 0 []
      lkFkTcX64_f32_fns lkFkTcX64_f32_hints =
    .ok (lkFkTcX64_f32_code, lkFkTcX64_f32_bnds) :=
  compileModuleTablesAux_of_flat_eq (ffs := lkFkTcX64_f32_flat) rfl
    (by t_kernel_rfl)

theorem lkFkTcX64_f40_cm :
    compileModuleBudgetRecTablesAuxSupp x64Isa x64LegalTarget 8
      lkFkTcX64_c39_recSigs lkFkTcX64_c39_ext [] 0 []
      lkFkTcX64_f40_fns lkFkTcX64_f40_hints = .ok lkFkTcX64_f40_code :=
  compileModuleBudgetRecTablesAuxSupp_of_flat_eq
    (fbfs := [⟨lkFkTcX64Mat.flat.f40, lkFkTcX64_f40_mf, lkFkTcX64_f40_me⟩])
    rfl (by t_kernel_rfl)

theorem lkFkTcX64_f48_cm :
    compileModuleBudgetRecTablesAuxSupp x64Isa x64LegalTarget 8
      lkFkTcX64_c39_recSigs lkFkTcX64_c39_ext [] 0 []
      lkFkTcX64_f48_fns lkFkTcX64_f48_hints = .ok lkFkTcX64_f48_code :=
  compileModuleBudgetRecTablesAuxSupp_of_flat_eq
    (fbfs := [⟨lkFkTcX64Mat.flat.f48, lkFkTcX64_f48_mf, lkFkTcX64_f48_me⟩])
    rfl (by t_kernel_rfl)

theorem lkFkTcX64_f56_cm :
    compileModuleBudgetRecTablesAuxSupp x64Isa x64LegalTarget 8
      lkFkTcX64_c39_recSigs lkFkTcX64_c39_ext [] 0 []
      lkFkTcX64_f56_fns lkFkTcX64_f56_hints = .ok lkFkTcX64_f56_code :=
  compileModuleBudgetRecTablesAuxSupp_of_flat_eq
    (fbfs := [⟨lkFkTcX64Mat.flat.f56, lkFkTcX64_f56_mf, lkFkTcX64_f56_me⟩])
    rfl (by t_kernel_rfl)

theorem lkFkTcX64_f64_cm :
    compileModuleBudgetRecTablesAuxSupp x64Isa x64LegalTarget 8
      lkFkTcX64_c39_recSigs lkFkTcX64_c39_ext [] 0 []
      lkFkTcX64_f64_fns lkFkTcX64_f64_hints = .ok lkFkTcX64_f64_code :=
  compileModuleBudgetRecTablesAuxSupp_of_flat_eq
    (fbfs := [⟨lkFkTcX64Mat.flat.f64, lkFkTcX64_f64_mf, lkFkTcX64_f64_me⟩])
    rfl (by t_kernel_rfl)

theorem lkFkTcX64_f72_cm :
    compileModuleBudgetRecTablesAuxSupp x64Isa x64LegalTarget 8
      lkFkTcX64_c39_recSigs lkFkTcX64_c39_ext [] 0 []
      lkFkTcX64_f72_fns lkFkTcX64_f72_hints = .ok lkFkTcX64_f72_code :=
  compileModuleBudgetRecTablesAuxSupp_of_flat_eq
    (fbfs := [⟨lkFkTcX64Mat.flat.f72, lkFkTcX64_f72_mf, lkFkTcX64_f72_me⟩])
    rfl (by t_kernel_rfl)

theorem lkFkTcX64_f80_cm :
    compileModuleBudgetRecTablesAuxSupp x64Isa x64LegalTarget 8
      lkFkTcX64_c39_recSigs lkFkTcX64_c39_ext [] 0 []
      lkFkTcX64_f80_fns lkFkTcX64_f80_hints = .ok lkFkTcX64_f80_code :=
  compileModuleBudgetRecTablesAuxSupp_of_flat_eq
    (fbfs := [⟨lkFkTcX64Mat.flat.f80, lkFkTcX64_f80_mf, lkFkTcX64_f80_me⟩])
    rfl (by t_kernel_rfl)

theorem lkFkTcX64_f88_cm :
    compileModuleBudgetRecTablesAuxSupp x64Isa x64LegalTarget 8
      lkFkTcX64_c39_recSigs lkFkTcX64_c39_ext [] 0 []
      lkFkTcX64_f88_fns lkFkTcX64_f88_hints = .ok lkFkTcX64_f88_code :=
  compileModuleBudgetRecTablesAuxSupp_of_flat_eq
    (fbfs := [⟨lkFkTcX64Mat.flat.f88, lkFkTcX64_f88_mf, lkFkTcX64_f88_me⟩])
    rfl (by t_kernel_rfl)

theorem lkFkTcX64_f96_cm :
    compileModuleTablesAux x64Isa x64LegalTarget 8 lkFkTcX64_c43_ext [] 0 []
      lkFkTcX64_f96_fns lkFkTcX64_f96_hints =
    .ok (lkFkTcX64_f96_code, lkFkTcX64_f96_bnds) :=
  compileModuleTablesAux_of_flat_eq (ffs := lkFkTcX64_f96_flat) rfl
    (by t_kernel_rfl)

end LeanQbeTest.T.Lk3cFullKernelX64TcS0
