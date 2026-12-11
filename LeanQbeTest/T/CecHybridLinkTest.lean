/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.Claims.Core.CecHybrid
meta import LeanQbeTest.T.Common.AxiomAudit
meta import LeanQbe.T.FlatLemmas
meta import LeanQbe.T.CopyWiden
import LeanQbe.T.Native.Std3Guard

/-!
# CEC v2 Hybrid Full Module Link & Claims Verification Test (`LeanQbeTest.T.CecHybridLinkTest`)

Focused smoke & signature test for `Cec.Proofs.HybFull`, `Cec.HybLink`, and
`Claims.Core.CecHybrid`:
1. Verifies linked module shape (`584` functions, sole extern `wasmGuestExtern`, `0` exits) for
   both `cecHybLinkedMod` and `cecHybPlanLinkedMod`.
2. Checks all exported headline theorem signatures (`0` `ModuleOk` hypotheses on soundness and
   accept/CEX non-vacuity) and concrete `768`-byte slab separation proofs.
3. Prints axioms (`<= std3`) for every headline theorem.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.CecHybridLinkTest

open Kraken
open LeanQbe.T
open LeanQbe.T.Examples.Arisca.WasmFull (wasmGuestExtern)
open LeanQbe.T.Examples.Arisca.Spec.Lib (wasmSolveAigSpec)
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Src.HybModule
open LeanQbe.T.Examples.Cec.Spec
open LeanQbe.T.Examples.Cec.Spec.ArtBridge
open LeanQbe.T.Examples.Cec.Proofs.FullNv
  (nvProbPtr nvProbLen nvHintsPtr nvHintsLen nvCexHintsLen nvProbBs nvBadProbBs
   nvCexHintsBs nvWorkBs)
open LeanQbe.T.Examples.Cec.Proofs.HybFull
open LeanQbe.T.Examples.Cec.HybLink
open LeanQbe.Claims.Core.CecHybrid

/-! ## 1. Linked Module Shape Checks (`584` fns, `1` Wasm extern, `0` exits) -/

example : cecHybModule.fns.length = 53 := rfl
example : cecHybModule.externs.length = 13 := rfl
example : cecHybModule.exits = [] := rfl

example : cecHybLinkedMod.fns.length = 584 := by t_kernel_rfl
example : cecHybLinkedMod.externs = [wasmGuestExtern] := rfl
example : cecHybLinkedMod.exits = [] := rfl

example : cecHybPlanLinkedMod.fns.length = 584 := by t_kernel_rfl
example : cecHybPlanLinkedMod.externs = [wasmGuestExtern] := rfl
example : cecHybPlanLinkedMod.exits = [] := rfl

/-! ## 2. Headline Signature Checks (`0` `ModuleOk` Hypotheses) -/

example : ModuleOk cecHybEnv cecHybModule :=
  LeanQbe.Claims.Core.CecHybrid.cecHyb_moduleOk

example : ∀ f ∈ cecHybModule.fns, f.Wf :=
  LeanQbe.Claims.Core.CecHybrid.cecHybModule_wf

example : ModuleOk cecHybLinkedEnv cecHybLinkedMod :=
  LeanQbe.Claims.Core.CecHybrid.cecHybLinked_moduleOk

example : ModuleOk cecHybPlanLinkedEnv cecHybPlanLinkedMod :=
  LeanQbe.Claims.Core.CecHybrid.cecHybPlanLinked_moduleOk

/-- End-to-end concrete `nvHybMem` soundness + `NV-1` witness: under any `Γguest` honoring
`wasmSolveAigSpec`, `cec_check_bytes_hybrid` proves `MiterEquiv` on `nvProbBs` AND is forced to
return `20#64` on `nvHybMem`. -/
theorem smoke_hybrid_accept_equiv
    (Γguest : Env)
    (hGuest : Γguest.Has "arisca_wasm_solve_aig" wasmSolveAigSpec) :
    ∃ (workBs' : List UInt8) (m' : Mem 64),
      workBs'.length = nvHybDesc.work_cap.toNat ∧
      (∃ p : CecProb, parseCecProb nvProbBs = some p ∧ MiterEquiv p.toMiter) ∧
      (cecHybDescMem nvHybDescPtr nvHybDesc ⋆ bytesMem nvProbPtr nvProbBs ⋆
        bytesMem nvHintsPtr [] ⋆ bytesMem nvHybDesc.work_ptr workBs' ⋆
        region nvHybDesc.ar_work_ptr nvHybDesc.ar_work_cap.toNat ⋆
        cecWasmMem nvHybVmCtx nvHybMemBase 0#64 ⋆ bytesMem nvHintsPtr nvHybPad28) m' := by
  have hwp := nv_cec_check_bytes_hybrid_accept_wp Γguest hGuest
  obtain ⟨m', workBs', hwl, _, h20, _, hm'⟩ :=
    LeanQbe.Claims.Core.CecHybrid.cec_check_bytes_hybrid_nv_accept Γguest _ hwp
  exact ⟨workBs', m', hwl, h20 rfl, hm'⟩

/-- End-to-end concrete `nvHybCexMem` soundness + `NV-1` witness: under any `Γguest` honoring
`wasmSolveAigSpec`, `cec_check_bytes_hybrid` proves `MiterNonEquiv` on `nvBadProbBs` AND is forced
to return `10#64` on `nvHybCexMem`. -/
theorem smoke_hybrid_cex_nonequiv
    (Γguest : Env)
    (hGuest : Γguest.Has "arisca_wasm_solve_aig" wasmSolveAigSpec) :
    ∃ (workBs' : List UInt8) (m' : Mem 64),
      workBs'.length = nvHybDesc.work_cap.toNat ∧
      (∃ p : CecProb, parseCecProb nvBadProbBs = some p ∧ MiterNonEquiv p.toMiter) ∧
      (cecHybDescMem nvHybDescPtr nvHybDesc ⋆ bytesMem nvProbPtr nvBadProbBs ⋆
        bytesMem nvHintsPtr nvCexHintsBs ⋆ bytesMem nvHybDesc.work_ptr workBs' ⋆
        region nvHybDesc.ar_work_ptr nvHybDesc.ar_work_cap.toNat ⋆
        cecWasmMem nvHybVmCtx nvHybMemBase 0#64 ⋆ bytesMem 0x12B4#64 nvHybPad4) m' := by
  have hwp := nv_cec_check_bytes_hybrid_cex_wp Γguest hGuest
  obtain ⟨m', workBs', hwl, _, _, h10, hm'⟩ :=
    LeanQbe.Claims.Core.CecHybrid.cec_check_bytes_hybrid_nv_cex Γguest _ hwp
  exact ⟨workBs', m', hwl, h10 rfl, hm'⟩

/-! ## 3. Axiom Hygiene Checks (`<= std3`) -/

#assert_std3 LeanQbe.Claims.Core.CecHybrid.cecHybModule_wf

#eval LeanQbeTest.T.Common.AxiomAudit.checkAllowedAxioms [
  ``LeanQbe.Claims.Core.CecHybrid.cecHyb_moduleOk,
  ``LeanQbe.Claims.Core.CecHybrid.cecHybLinked_moduleOk,
  ``LeanQbe.Claims.Core.CecHybrid.cecHybPlanLinked_moduleOk,
  ``LeanQbe.Claims.Core.CecHybrid.cec_check_bytes_hybrid_linked_sound,
  ``LeanQbe.Claims.Core.CecHybrid.cec_check_bytes_hybrid_planLinked_sound,
  ``LeanQbe.Claims.Core.CecHybrid.cec_check_bytes_hybrid_nv_accept,
  ``LeanQbe.Claims.Core.CecHybrid.cec_check_bytes_hybrid_nv_cex, ``smoke_hybrid_accept_equiv,
  ``smoke_hybrid_cex_nonequiv]
end LeanQbeTest.T.CecHybridLinkTest
