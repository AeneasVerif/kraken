/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Inline
public import LeanQbe.T.InlinePlan
public import LeanQbe.T.Examples.FastInterp.SolverInstances
public import LeanQbe.T.Examples.FastInterp.KissatFiPrepass
public import LeanQbe.T.Examples.Bitblast.Proofs.FullNvKbMod
public import LeanQbe.T.Examples.Kissat.Proofs.Full

/-!
# Verified FastInterp `InlPlan` Exports for LRAT, Arisca, and Bitblast

Public `InlPlan` definitions (`lratFiPlan`, `ariscaFiPlan`, `bvFiPlan`, alongside
`ariscaFiExtraPlan` and `bvFiConcreteMod`) exported for `BenchMain` and external tests.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.FastInterp

open LeanQbe.T
open LeanQbe.T.FastInterp
open LeanQbe.T.Examples.LratBytes
open LeanQbe.T.Examples.Bitblast.Proofs.FullNvKb
open LeanQbe.T.Examples.Cec
open LeanQbe.T.Examples.Cec.KissatLink
open LeanQbe.T.Examples.Kissat.Proofs.Full

/-- Concrete `519`-fn base-0 Bitblast module instantiated with `kissatUnsatPkg`. -/
@[expose] public def bvFiConcreteMod : Module :=
  bvFiModOf (kbPlanLinkedMod kissatUnsatPkg)

/-- Concrete `557`-fn base-0 CEC v2 module instantiated with `cecPlanLinkedMod`. -/
@[expose] public def cecFiConcreteMod : Module :=
  cecFiModOf cecPlanLinkedMod

/-- Extra small single-caller Arisca leaf-inlining targets added on top of `InlinePolicy.const 40`.
-/
@[expose] public def ariscaFiExtraPlan : InlPlan :=
  [ ("ar_parse_art_header_and_tables", ["ar_next_word"])
  , ("ar_sort_combine", ["ar_mcmp"])
  , ("ar_gallop", ["ar_mcmp"])
  , ("ar_merge_products", ["ar_gallop", "ar_mcmp"])
  , ("ar_apply", ["ar_cmul", "ar_munion", "ar_mvanish"])
  , ("ar_build_R", ["ar_mcmp"])
  , ("ar_dmul", ["ar_dzero"])
  , ("ar_dcanon", ["ar_mcmp"])
  , ("ar_install_rule", ["ar_mvanish"])
  , ("ar_do_gate", ["ar_next_word", "ar_dmul"])
  , ("ar_do_cone", ["ar_next_word"])
  , ("arisca_check_aig", ["ar_next_word"])
  ]

/-- Verified FastInterp `InlPlan` for `ufFiMod` (`union → find`,
`uf_fi → find/union/unionInline`). -/
@[expose] public def ufFiPlan : InlPlan :=
  [ ("union", ["find"])
  , ("uf_fi", ["find", "union", "unionInline"])
  ]

/-- Verified FastInterp `InlPlan` (`InlinePolicy.b5` + `lb_check_prf → lb_rup_check`) for
`lratBytesModule`. -/
@[expose] public def lratFiPlan : InlPlan :=
  mergeInlPlan (policyToInlPlan InlinePolicy.b5 lratBytesModule)
    [("lb_check_prf", ["lb_rup_check"])]

/-- Verified FastInterp `InlPlan` for `ariscaFiMod`. -/
@[expose] public def ariscaFiPlan : InlPlan :=
  mergeInlPlan (policyToInlPlan (InlinePolicy.const 40) ariscaFiMod) ariscaFiExtraPlan

/-- Verified FastInterp `InlPlan` for `bvFiConcreteMod` (default `const 40` +
`bv_dimacs_write → bv_write_lit` + shared `kissatBackendFiExtra`). -/
@[expose] public def bvFiPlan : InlPlan :=
  mergeInlPlan
    (mergeInlPlan (policyToInlPlan (InlinePolicy.const 40) bvFiConcreteMod)
      [("bv_dimacs_write", ["bv_write_lit"])])
    kissatBackendFiExtra

/-- Verified FastInterp `InlPlan` for `cecFiConcreteMod` (default `const 40` +
`bv_dimacs_write → bv_write_lit` + `cec_strash_step → cec_mk_and` +
shared `kissatBackendFiExtra`). -/
@[expose] public def cecFiPlan : InlPlan :=
  mergeInlPlan
    (mergeInlPlan (policyToInlPlan (InlinePolicy.const 40) cecFiConcreteMod)
      [("bv_dimacs_write", ["bv_write_lit"]), ("cec_strash_step", ["cec_mk_and"])])
    kissatBackendFiExtra

end LeanQbe.T.Examples.FastInterp
