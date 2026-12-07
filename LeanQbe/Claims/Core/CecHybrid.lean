/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.Proofs.HybFull
public import LeanQbe.T.Examples.Cec.HybLink

/-!
# CEC v2 Hybrid Kitten+Kissat+ARiSCA Equivalence Checker (`LeanQbe/Claims/Core/CecHybrid.lean`)

## Plain-English Claim
1. `cecHyb_moduleOk` & `cecHybModule_wf`: The `53`-function hybrid CEC v2 C0 module
   (`cecHybModule` = `39` core + `14` `ArtBridge` functions, `13` typed externs into Bitblast Core,
   Kissat/Kitten, and ARiSCA `arisca_full_solve_and_check_aig`, `0` exits) satisfies
   `ModuleOk cecHybEnv cecHybModule` and structural `Fn.Wf` for every function (`0` waivers).
2. `cecHybLinked_moduleOk` & `cecHybPlanLinked_moduleOk`: Composing Bitblast+ARiSCA (`114` fns,
   with exact `bv_hash_pair` discharge), deduplicated Kissat (`453` fns, un-inlined or
   `inlinePlan fullPlan`, resolving shared `u64_mul128` via ARiSCA's exact `u64Mul128Spec`), and
   hybrid CEC (`53` fns) yields a `620`-function linked module (`cecHybLinkedMod` /
   `cecHybPlanLinkedMod`, `0` exits) whose sole remaining extern is the Wasm guest
   `arisca_wasm_solve_aig` (`wasmGuestExtern`), satisfying `ModuleOk cecHybLinkedEnv
   cecHybLinkedMod` and `ModuleOk cecHybPlanLinkedEnv cecHybPlanLinkedMod`.
3. `cec_check_bytes_hybrid_linked_sound` & `cec_check_bytes_hybrid_planLinked_sound`: For any Wasm
   guest environment `Γguest` satisfying `Γguest.Has "arisca_wasm_solve_aig" wasmSolveAigSpec`
   (`0` `ModuleOk` hypotheses), executing `cec_check_bytes_hybrid` under `cecHybExecEnv Γguest`
   (or `cecHybPlanExecEnv Γguest`, least-fixed-point `Env.semScc` over all `620` internal C0
   functions delegating only `arisca_wasm_solve_aig` to `Γguest`, `XPost := False`) on any disjoint
   `(hdPtr, probBs, hintsBs, workBs, ar_work, vmCtx)` layout returns `res ∈ {0#64, 10#64, 20#64}`,
   witnesses `∃ p, parseCecProb probBs = some p ∧ MiterEquiv p.toMiter` whenever `res = 20#64`,
   witnesses `∃ p, parseCecProb probBs = some p ∧ MiterNonEquiv p.toMiter` whenever `res = 10#64`
   (for arbitrary untrusted `hintsBs` and untrusted Wasm guest), never calls `exit`, and preserves
   the disjoint memory frame and Wasm sandbox invariant.
4. Non-vacuity (`NV-1`): `cec_check_bytes_hybrid_nv_accept` (`ret = 20#64`, empty-hints →
   `cec_run_ctx`) and `cec_check_bytes_hybrid_nv_cex` (`ret = 10#64`, `nvCexHintsBs` →
   `cec_run_ctx_hybrid` → `cec_exec_hint_op_hybrid` → `cec_exec_hint_op` `CEC_OP_CEX_PI`):
   kernel-reduced execution on concrete `768 B` slabs `nvHybMem` and `nvHybCexMem` forces any valid
   `Func.wp` postcondition `Q` under `cecHybExecEnv Γguest` (for any `Γguest`, `0` `ModuleOk`
   hypotheses) to hold at `20#64` and `10#64`, respectively.

## Trusted Definitions (TCB)
* `Aig`, `Aig.Wf`, `Aig.evalNode`, `Aig.evalLit` (`Bitblast.Ref.Aig`).
* `CecMiter`, `MiterEquiv`, `MiterNonEquiv`, `CecProb`, `CecProb.toMiter`, `parseCecProb`
  (`Cec.Ref.{Miter,Wire}`).
* `bytesMem`, `WasmMemInv`, `WasmPost`, `wasmSolveAigSpec`, `cecWasmMem`, `cecHybDescMem`,
  `cecCheckBytesHybridSpec`, `Env.Has`, `ModuleOk`, `Env.semScc`, `cecHybExecEnv`, `cecHybModule`,
  `cecHybLinkedMod` (restated inline below and in `Core/CecHybridDefs.lean`).

## Explicit Non-Claims / Known Gaps
* **Core IR scope & machine-code claims**: This file establishes arch-free C0 typed-IR `ModuleOk`
  and `Func.wp` soundness; dual-arch x86-64 / AArch64 `LinkedCert` machine-code soundness, concrete
  Wasm guest linking, and stack-bound claims belong in `LeanQbe/Claims/{X64,Arm64}/CecHybrid.lean`
  (`M4d`).
* **Wasm guest contract & solver completeness**: `cec_check_bytes_hybrid_linked_sound` assumes only
  the memory-isolation Wasm guest contract `Γguest.Has "arisca_wasm_solve_aig" wasmSolveAigSpec`
  (discharged for lowered valid Wasm guests via `Wasm.Safety` / `Arisca.WasmFull`); `NV-1`
  exercises the Tier-0 accept (`20#64`) and `CEX_PI` (`10#64`) paths through
  `cec_check_bytes_hybrid` (SAT/ARiSCA completeness is not claimed). Standard Lean kernel axioms
  (`≤ std3`) only.
-/

set_option autoImplicit false

namespace LeanQbe.Claims.Core.CecHybrid

open Kraken
open Std.ExtHashMap (emp)
open LeanQbe.T
open LeanQbe.T.Wasm
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Bitblast.Src.ArtSolver (baHostMod)
open LeanQbe.T.Examples.Arisca.WasmFull (wasmGuestExtern)
open LeanQbe.T.Examples.Arisca.Spec.Lib
open LeanQbe.T.Examples.Kissat.Src.Full
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Src.HybModule
open LeanQbe.T.Examples.Cec.Spec
open LeanQbe.T.Examples.Cec.Spec.ArtBridge
open LeanQbe.T.Examples.Cec.Proofs.FullNv
  (nvProbPtr nvProbLen nvHintsPtr nvHintsLen nvCexHintsLen)
open LeanQbe.T.Examples.Cec.Proofs.HybFull
open LeanQbe.T.Examples.Cec.HybLink

public section

section KeyDefinitions

/-- Top-level two-buffer hybrid `cec_check_bytes_hybrid` contract (`cecCheckBytesHybridSpec`). -/
theorem cecCheckBytesHybridSpec_def
    (probPtr probLen hintsPtr hintsLen vmCtx hdPtr : BitVec 64)
    (m : Mem 64) (Q : Post [i64]) (X : XPost) :
    cecCheckBytesHybridSpec (probPtr, probLen, hintsPtr, hintsLen, vmCtx, hdPtr, ()) m Q X ↔
      ∃ (d : CecHybDescState) (probBs hintsBs workBs : List UInt8)
        (memBase memCap : BitVec 64) (R : Mem 64 → Prop),
        probBs.length = probLen.toNat ∧
        hintsBs.length = hintsLen.toNat ∧
        workBs.length = d.work_cap.toNat ∧
        (cecHybDescMem hdPtr d ⋆ bytesMem probPtr probBs ⋆ bytesMem hintsPtr hintsBs ⋆
          bytesMem d.work_ptr workBs ⋆ region d.ar_work_ptr d.ar_work_cap.toNat ⋆
          cecWasmMem vmCtx memBase memCap ⋆ R) m ∧
        ∀ (res : BitVec 64) (workBs' : List UInt8) m',
          workBs'.length = d.work_cap.toNat →
          (res = cecAccept64 ∨ res = cecSat64 ∨ res = cecReject64) →
          (res = cecAccept64 →
            ∃ p : CecProb, parseCecProb probBs = some p ∧ MiterEquiv p.toMiter) →
          (res = cecSat64 →
            ∃ p : CecProb, parseCecProb probBs = some p ∧ MiterNonEquiv p.toMiter) →
          (cecHybDescMem hdPtr d ⋆ bytesMem probPtr probBs ⋆ bytesMem hintsPtr hintsBs ⋆
            bytesMem d.work_ptr workBs' ⋆ region d.ar_work_ptr d.ar_work_cap.toNat ⋆
            cecWasmMem vmCtx memBase memCap ⋆ R) m' →
          Q (res, ()) m' :=
  Iff.rfl

/-- Guest-parameterized execution environment `cecHybExecEnv Γguest` for `cecHybLinkedMod`. -/
theorem cecHybExecEnv_def (Γguest : Env) :
    cecHybExecEnv Γguest =
      Env.sccStep cecHybLinkedMod (Env.semScc cecHybLinkedMod Γguest) Γguest :=
  rfl

/-- Hybrid CEC v2 module shape: `53` C0 functions (`cecHybFns`), `13` typed externs
(`cecHybExterns`), and empty exit list (`exits = []`). -/
theorem cecHybModule_def :
    cecHybModule = { fns := cecHybFns, externs := cecHybExterns, exits := [] } :=
  rfl

/-- Linked hybrid CEC v2 module shape: `114` Bitblast+ARiSCA + `453` deduplicated Kissat + `53`
hybrid CEC (`620` C0 functions total), sole Wasm extern `[wasmGuestExtern]`, `0` exits. -/
theorem cecHybLinkedMod_def :
    cecHybLinkedMod =
      { fns := (baHostMod.fns ++ (kissatNoMul128ModOf kissatModule).fns) ++ cecHybFns
      , externs := [wasmGuestExtern]
      , exits := [] } :=
  rfl

end KeyDefinitions

/-- The `53`-function hybrid CEC v2 C0 module satisfies `ModuleOk cecHybEnv cecHybModule`
(see `ModuleOk_def` and `cecHybModule_def` above). -/
theorem cecHyb_moduleOk : ModuleOk cecHybEnv cecHybModule :=
  LeanQbe.T.Examples.Cec.Proofs.HybFull.cecHyb_moduleOk

/-- Structural `Fn.Wf` for every function in `cecHybModule`. -/
theorem cecHybModule_wf : ∀ f ∈ cecHybModule.fns, f.Wf :=
  LeanQbe.T.Examples.Cec.Src.HybModule.cecHybModule_wf

/-- Linked `620`-function hybrid CEC v2 + Bitblast+ARiSCA + deduplicated Kissat module satisfies
`ModuleOk cecHybLinkedEnv cecHybLinkedMod` (sole extern `wasmGuestExtern`, `0` exits). -/
theorem cecHybLinked_moduleOk : ModuleOk cecHybLinkedEnv cecHybLinkedMod :=
  LeanQbe.T.Examples.Cec.HybLink.cecHybLinked_moduleOk

/-- Plan-inlined linked `620`-function hybrid CEC v2 module (`kissatModule.inlinePlan fullPlan`)
satisfies `ModuleOk cecHybPlanLinkedEnv cecHybPlanLinkedMod` (sole extern `wasmGuestExtern`). -/
theorem cecHybPlanLinked_moduleOk : ModuleOk cecHybPlanLinkedEnv cecHybPlanLinkedMod :=
  LeanQbe.T.Examples.Cec.HybLink.cecHybPlanLinked_moduleOk

/-- Guest-parameterized `620`-function IR execution soundness and frame preservation for
`cec_check_bytes_hybrid` under `cecHybExecEnv Γguest` (`0` `ModuleOk` hypotheses, `XPost := False`):
for any Wasm guest satisfying `wasmSolveAigSpec`, `ret = 20#64 → MiterEquiv` and
`ret = 10#64 → MiterNonEquiv` for arbitrary untrusted `hintsBs`. -/
theorem cec_check_bytes_hybrid_linked_sound
    (Γguest : Env)
    (hGuest : Γguest.Has "arisca_wasm_solve_aig" wasmSolveAigSpec)
    (probPtr probLen hintsPtr hintsLen vmCtx hdPtr : BitVec 64)
    (d : CecHybDescState) (probBs hintsBs workBs : List UInt8)
    (memBase memCap : BitVec 64) (R : Mem 64 → Prop) (m : Mem 64) (Q : Post [i64])
    (hplen : probBs.length = probLen.toNat)
    (hhlen : hintsBs.length = hintsLen.toNat)
    (hwlen : workBs.length = d.work_cap.toNat)
    (hm : (cecHybDescMem hdPtr d ⋆ bytesMem probPtr probBs ⋆ bytesMem hintsPtr hintsBs ⋆
      bytesMem d.work_ptr workBs ⋆ region d.ar_work_ptr d.ar_work_cap.toNat ⋆
      cecWasmMem vmCtx memBase memCap ⋆ R) m)
    (hQ : ∀ (res : BitVec 64) (workBs' : List UInt8) (m' : Mem 64),
      workBs'.length = d.work_cap.toNat →
      (res = cecAccept64 ∨ res = cecSat64 ∨ res = cecReject64) →
      (res = cecAccept64 → ∃ p : CecProb, parseCecProb probBs = some p ∧ MiterEquiv p.toMiter) →
      (res = cecSat64 → ∃ p : CecProb, parseCecProb probBs = some p ∧ MiterNonEquiv p.toMiter) →
      (cecHybDescMem hdPtr d ⋆ bytesMem probPtr probBs ⋆ bytesMem hintsPtr hintsBs ⋆
        bytesMem d.work_ptr workBs' ⋆ region d.ar_work_ptr d.ar_work_cap.toNat ⋆
        cecWasmMem vmCtx memBase memCap ⋆ R) m' →
      Q (res, ()) m') :
    Func.wp (cecHybExecEnv Γguest)
      LeanQbe.T.Examples.Cec.Src.ArtBridge.cec_check_bytes_hybrid_body
      (probPtr, probLen, hintsPtr, hintsLen, vmCtx, hdPtr, ()) m Q (fun _ _ _ _ => False) :=
  LeanQbe.T.Examples.Cec.HybLink.cec_check_bytes_hybrid_linked_sound
    Γguest hGuest probPtr probLen hintsPtr hintsLen vmCtx hdPtr
    d probBs hintsBs workBs memBase memCap R m Q hplen hhlen hwlen hm hQ

/-- Plan-inlined guest-parameterized `579`-function IR execution soundness for
`cec_check_bytes_hybrid` under `cecHybPlanExecEnv Γguest` (`0` `ModuleOk` hypotheses). -/
theorem cec_check_bytes_hybrid_planLinked_sound
    (Γguest : Env)
    (hGuest : Γguest.Has "arisca_wasm_solve_aig" wasmSolveAigSpec)
    (probPtr probLen hintsPtr hintsLen vmCtx hdPtr : BitVec 64)
    (d : CecHybDescState) (probBs hintsBs workBs : List UInt8)
    (memBase memCap : BitVec 64) (R : Mem 64 → Prop) (m : Mem 64) (Q : Post [i64])
    (hplen : probBs.length = probLen.toNat)
    (hhlen : hintsBs.length = hintsLen.toNat)
    (hwlen : workBs.length = d.work_cap.toNat)
    (hm : (cecHybDescMem hdPtr d ⋆ bytesMem probPtr probBs ⋆ bytesMem hintsPtr hintsBs ⋆
      bytesMem d.work_ptr workBs ⋆ region d.ar_work_ptr d.ar_work_cap.toNat ⋆
      cecWasmMem vmCtx memBase memCap ⋆ R) m)
    (hQ : ∀ (res : BitVec 64) (workBs' : List UInt8) (m' : Mem 64),
      workBs'.length = d.work_cap.toNat →
      (res = cecAccept64 ∨ res = cecSat64 ∨ res = cecReject64) →
      (res = cecAccept64 → ∃ p : CecProb, parseCecProb probBs = some p ∧ MiterEquiv p.toMiter) →
      (res = cecSat64 → ∃ p : CecProb, parseCecProb probBs = some p ∧ MiterNonEquiv p.toMiter) →
      (cecHybDescMem hdPtr d ⋆ bytesMem probPtr probBs ⋆ bytesMem hintsPtr hintsBs ⋆
        bytesMem d.work_ptr workBs' ⋆ region d.ar_work_ptr d.ar_work_cap.toNat ⋆
        cecWasmMem vmCtx memBase memCap ⋆ R) m' →
      Q (res, ()) m') :
    Func.wp (cecHybPlanExecEnv Γguest)
      LeanQbe.T.Examples.Cec.Src.ArtBridge.cec_check_bytes_hybrid_body
      (probPtr, probLen, hintsPtr, hintsLen, vmCtx, hdPtr, ()) m Q (fun _ _ _ _ => False) :=
  LeanQbe.T.Examples.Cec.HybLink.cec_check_bytes_hybrid_planLinked_sound
    Γguest hGuest probPtr probLen hintsPtr hintsLen vmCtx hdPtr
    d probBs hintsBs workBs memBase memCap R m Q hplen hhlen hwlen hm hQ

/-- `NV-1` (accept, `ret = 20#64`): for any `Γguest` (`0` `ModuleOk` hypotheses), any valid
`Func.wp` postcondition `Q` for `cec_check_bytes_hybrid` in `cecHybLinkedMod` on the concrete
`768`-byte `Mem 64` slab `nvHybMem` must hold at `(20#64, m')`. -/
theorem cec_check_bytes_hybrid_nv_accept (Γguest : Env) :
    ∀ (Q : Post [i64]),
      Func.wp (cecHybExecEnv Γguest)
        LeanQbe.T.Examples.Cec.Src.ArtBridge.cec_check_bytes_hybrid_body
        (nvProbPtr, nvProbLen, nvHintsPtr, nvHintsLen, nvHybVmCtx, nvHybDescPtr, ()) nvHybMem
        Q (fun _ _ _ _ => False) →
      ∃ m' : Mem 64, Q (cecAccept64, ()) m' :=
  LeanQbe.T.Examples.Cec.HybLink.cec_check_bytes_hybrid_nv_accept Γguest

/-- `NV-1` (counterexample, `ret = 10#64`): for any `Γguest` (`0` `ModuleOk` hypotheses), any
valid `Func.wp` postcondition `Q` for `cec_check_bytes_hybrid` in `cecHybLinkedMod` on the
concrete `768`-byte `Mem 64` slab `nvHybCexMem` must hold at `(10#64, m')`. -/
theorem cec_check_bytes_hybrid_nv_cex (Γguest : Env) :
    ∀ (Q : Post [i64]),
      Func.wp (cecHybExecEnv Γguest)
        LeanQbe.T.Examples.Cec.Src.ArtBridge.cec_check_bytes_hybrid_body
        (nvProbPtr, nvProbLen, nvHintsPtr, nvCexHintsLen, nvHybVmCtx, nvHybDescPtr, ())
        nvHybCexMem Q (fun _ _ _ _ => False) →
      ∃ m' : Mem 64, Q (cecSat64, ()) m' :=
  LeanQbe.T.Examples.Cec.HybLink.cec_check_bytes_hybrid_nv_cex Γguest

end

/-- info: 'LeanQbe.Claims.Core.CecHybrid.cecHyb_moduleOk' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Core.CecHybrid.cecHyb_moduleOk
/-- info: 'LeanQbe.Claims.Core.CecHybrid.cecHybModule_wf' depends on axioms:
[propext, Classical.choice] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Core.CecHybrid.cecHybModule_wf
/-- info: 'LeanQbe.Claims.Core.CecHybrid.cecHybLinked_moduleOk' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Core.CecHybrid.cecHybLinked_moduleOk
/-- info: 'LeanQbe.Claims.Core.CecHybrid.cecHybPlanLinked_moduleOk' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Core.CecHybrid.cecHybPlanLinked_moduleOk
/-- info: 'LeanQbe.Claims.Core.CecHybrid.cec_check_bytes_hybrid_linked_sound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Core.CecHybrid.cec_check_bytes_hybrid_linked_sound
/-- info: 'LeanQbe.Claims.Core.CecHybrid.cec_check_bytes_hybrid_planLinked_sound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Core.CecHybrid.cec_check_bytes_hybrid_planLinked_sound
/-- info: 'LeanQbe.Claims.Core.CecHybrid.cec_check_bytes_hybrid_nv_accept' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Core.CecHybrid.cec_check_bytes_hybrid_nv_accept
/-- info: 'LeanQbe.Claims.Core.CecHybrid.cec_check_bytes_hybrid_nv_cex' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Core.CecHybrid.cec_check_bytes_hybrid_nv_cex

end LeanQbe.Claims.Core.CecHybrid
