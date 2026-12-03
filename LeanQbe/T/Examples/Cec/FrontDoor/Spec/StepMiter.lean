/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.FrontDoor.Spec.Core

/-!
# Top-Level Front-Door Contracts (`Cec/FrontDoor/Spec/StepMiter.lean`)

Exports `cecBuildAigerStepMiterSpec` (`cec_build_aiger_step_miter`) and
`cecCheckAigerPairSpec` (`cec_check_aiger_pair`) (`0` theorems, `0` `meta import`, `P-Spec = 0`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.FrontDoor.Spec

open LeanQbe.T
open LeanQbe.T.Examples.Cec.Spec (bytesMem)
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Seq

/-- Soundness contract for `cec_build_aiger_step_miter(desc_ptr)`:
whenever `res ≠ 0`, `aig0Bs` and `aig1Bs` parse as well-formed AIGER 1.0/1.9 sequential circuits,
`rmapBs` parses as a matching `RMAP1`, `buildStepMiterProb g0 g1 rm = some p`, and the output
buffer `[work_ptr .. work_ptr + res)` equals `encodeCecProbOf p`. -/
@[expose] public def cecBuildAigerStepMiterSpec : Spec [i64] [i64] :=
  fun (descPtr, ()) m Q _ =>
    ∃ (d : CecPairDescState) (aig0Bs aig1Bs rmapBs workBs : List UInt8) (R : Mem 64 → Prop),
      descPtr ≠ 0#64 ∧
      aig0Bs.length = d.aig0_len.toNat ∧
      aig1Bs.length = d.aig1_len.toNat ∧
      rmapBs.length = d.rmap_len.toNat ∧
      workBs.length = d.work_cap.toNat ∧
      (cecPairDescMem descPtr d ⋆ bytesMem d.aig0_ptr aig0Bs ⋆
        bytesMem d.aig1_ptr aig1Bs ⋆ bytesMem d.rmap_ptr rmapBs ⋆
        bytesMem d.work_ptr workBs ⋆ R) m ∧
      ∀ (res : BitVec 64) (workBs' : List UInt8) m',
        workBs'.length = d.work_cap.toNat →
        (res ≠ 0#64 →
          ∃ (g0 g1 : AigerSeq) (rm : RMap) (p : CecProb),
            res.toNat ≤ workBs'.length ∧
            d.work_ptr ≠ 0#64 ∧
            d.work_ptr.toNat % 8 = 0 ∧
            parseAigerSeq aig0Bs = some g0 ∧
            parseAigerSeq aig1Bs = some g1 ∧
            parseRMap rmapBs g0.I g0.L g1.L = some rm ∧
            buildStepMiterProb g0 g1 rm = some p ∧
            workBs'.take res.toNat = encodeCecProbOf p) →
        (cecPairDescMem descPtr d ⋆ bytesMem d.aig0_ptr aig0Bs ⋆
          bytesMem d.aig1_ptr aig1Bs ⋆ bytesMem d.rmap_ptr rmapBs ⋆
          bytesMem d.work_ptr workBs' ⋆ R) m' →
        Q (res, ()) m'

/-- End-to-end contract for `cec_check_aiger_pair(desc_ptr, hints_ptr, hints_len)`:
returns `20 | 10 | 0`, and `20` implies `MiterEquiv p.toMiter` on the built `CEC2` step miter. -/
@[expose] public def cecCheckAigerPairSpec : Spec [i64, i64, i64] [i64] :=
  fun (descPtr, hintsPtr, hintsLen, ()) m Q _ =>
    ∃ (d : CecPairDescState) (aig0Bs aig1Bs rmapBs hintsBs workBs : List UInt8)
        (R : Mem 64 → Prop),
      descPtr ≠ 0#64 ∧
      aig0Bs.length = d.aig0_len.toNat ∧
      aig1Bs.length = d.aig1_len.toNat ∧
      rmapBs.length = d.rmap_len.toNat ∧
      hintsBs.length = hintsLen.toNat ∧
      workBs.length = d.work_cap.toNat ∧
      (cecPairDescMem descPtr d ⋆ bytesMem d.aig0_ptr aig0Bs ⋆
        bytesMem d.aig1_ptr aig1Bs ⋆ bytesMem d.rmap_ptr rmapBs ⋆
        bytesMem hintsPtr hintsBs ⋆ bytesMem d.work_ptr workBs ⋆ R) m ∧
      ∀ (res : BitVec 64) (workBs' : List UInt8) m',
        workBs'.length = d.work_cap.toNat →
        (res = fdAccept64 ∨ res = fdSat64 ∨ res = fdReject64) →
        (res = fdAccept64 →
          ∃ (g0 g1 : AigerSeq) (rm : RMap) (p : CecProb),
            parseAigerSeq aig0Bs = some g0 ∧
            parseAigerSeq aig1Bs = some g1 ∧
            parseRMap rmapBs g0.I g0.L g1.L = some rm ∧
            buildStepMiterProb g0 g1 rm = some p ∧
            MiterEquiv p.toMiter) →
        (res = fdSat64 →
          ∃ (g0 g1 : AigerSeq) (rm : RMap) (p : CecProb),
            parseAigerSeq aig0Bs = some g0 ∧
            parseAigerSeq aig1Bs = some g1 ∧
            parseRMap rmapBs g0.I g0.L g1.L = some rm ∧
            buildStepMiterProb g0 g1 rm = some p ∧
            MiterNonEquiv p.toMiter) →
        (cecPairDescMem descPtr d ⋆ bytesMem d.aig0_ptr aig0Bs ⋆
          bytesMem d.aig1_ptr aig1Bs ⋆ bytesMem d.rmap_ptr rmapBs ⋆
          bytesMem hintsPtr hintsBs ⋆ bytesMem d.work_ptr workBs' ⋆ R) m' →
        Q (res, ()) m'

end LeanQbe.T.Examples.Cec.FrontDoor.Spec
