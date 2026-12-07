/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.GrindCheckers.Cutsat.ProgramFast
public import LeanQbe.T.Examples.GrindCheckers.Cutsat.ProgramBn
public import LeanQbe.T.LeanLCNF.LcnfC0BigNum
import LeanQbe.T.FlatLemmas

/-!
# Linked Closed `LIA1` Cutsat Checker Module (`GrindCheckers.Cutsat.Program`)

Links the `10` pure limb primitives from `LeanQbe.T.LeanLCNF.LcnfC0BigNum` (`bn_trim`, `bn_copy`,
`bn_zero`, `bn_cmp_fixed`, `bn_cmp`, `bn_add`, `bn_add_one`, `bn_sub`, `bn_mul`, `bn_divmod`),
the `11` Mode 0 fast-path functions (`liaFast_fns`), and the `15` Mode 1 BigNum + top-level
entry functions (`liaBn_fns`) into one closed, strictly acyclic `36`-function `Module`
(`liaModule`, `0` externs, `0` exits, `0` malloc).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.GrindCheckers.Cutsat

open LeanQbe.T
open LeanQbe.T.LeanLCNF

/-- The `10` self-contained, zero-extern limb primitives reused verbatim from `LcnfC0BigNum`. -/
@[expose] public def liaBnPrims : List Fn :=
  [ bn_trim, bn_copy, bn_zero, bn_cmp_fixed, bn_cmp,
    bn_add, bn_add_one, bn_sub, bn_mul, bn_divmod ]

/-- All `36` functions of the closed `LIA1` checker module. -/
@[expose] public def liaFns : List Fn :=
  liaBnPrims ++ liaFast_fns ++ liaBn_fns

/-- Closed `36`-function QBE-IR module (`0` externs, `0` exits) for `lia_check_bytes`. -/
@[expose] public def liaModule : LeanQbe.T.Module :=
  { fns := liaFns, externs := [], exits := [] }

public theorem liaModule_externs : liaModule.externs = [] := rfl

public theorem liaModule_exits : liaModule.exits = [] := rfl

public theorem liaModule_acyclic : liaModule.checkAcyclic = true := by
  t_kernel_rfl

public theorem liaModule_wf : ∀ f ∈ liaModule.fns, f.Wf := by
  intro f hf
  simp only [liaModule, liaFns, List.mem_append] at hf
  rcases hf with (hprim | hfast) | hbn
  · simp only [liaBnPrims, List.mem_cons, List.not_mem_nil, or_false] at hprim
    rcases hprim with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact bn_trim_wf
    · exact bn_copy_wf
    · exact bn_zero_wf
    · exact bn_cmp_fixed_wf
    · exact bn_cmp_wf
    · exact bn_add_wf
    · exact bn_add_one_wf
    · exact bn_sub_wf
    · exact bn_mul_wf
    · exact bn_divmod_wf
  · exact liaFast_fns_wf f hfast
  · exact liaBn_fns_wf f hbn

public theorem liaCheckBytes_mem : lia_check_bytes ∈ liaModule.fns := by
  simp [liaModule, liaFns, liaBn_fns]

end LeanQbe.T.Examples.GrindCheckers.Cutsat
