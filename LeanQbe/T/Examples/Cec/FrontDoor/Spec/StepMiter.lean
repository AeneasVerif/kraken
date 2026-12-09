/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.FrontDoor.Spec.Core
public import LeanQbe.T.Examples.Cec.FrontDoor.Spec.Inv

/-!
# Top-Level Front-Door Contracts (`Cec/FrontDoor/Spec/StepMiter.lean`)

Exports `cecBuildAigerStepMiterSpec` (`cec_build_aiger_step_miter`) and
`cecCheckAigerPairSpec` (`cec_check_aiger_pair`) (`0` theorems, `0` `meta import`, `P-Spec = 0`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.FrontDoor.Spec

open LeanQbe.T
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Seq

/-- Parsed AIGER-pair + `RMAP1` step-miter witness satisfying predicate `P` on `p.toMiter`. -/
public abbrev FdMiterRel (aig0Bs aig1Bs rmapBs : List UInt8)
    (P : CecMiter → Prop) : Prop :=
  ∃ (g0 g1 : AigerSeq) (rm : RMap) (p : CecProb),
    parseAigerSeq aig0Bs = some g0 ∧
    parseAigerSeq aig1Bs = some g1 ∧
    parseRMap rmapBs g0.I g0.L g1.L = some rm ∧
    buildStepMiterProb g0 g1 rm = some p ∧
    P p.toMiter

/-- Soundness contract for `cec_build_aiger_step_miter(desc_ptr)`:
whenever `res ≠ 0`, `aig0Bs` and `aig1Bs` parse as well-formed AIGER 1.0/1.9 sequential circuits,
`rmapBs` parses as a matching `RMAP1`, `buildStepMiterProb g0 g1 rm = some p`, and the output
buffer `[work_ptr .. work_ptr + res)` equals `encodeCecProbOf p`. -/
@[expose] public def cecBuildAigerStepMiterSpec : Spec [i64] [i64] :=
  cecBuildStepMiterSpecOf fun d aig0Bs aig1Bs rmapBs res workBs' =>
    ∃ (g0 g1 : AigerSeq) (rm : RMap) (p : CecProb),
      res.toNat ≤ workBs'.length ∧
      d.work_ptr ≠ 0#64 ∧
      d.work_ptr.toNat % 8 = 0 ∧
      parseAigerSeq aig0Bs = some g0 ∧
      parseAigerSeq aig1Bs = some g1 ∧
      parseRMap rmapBs g0.I g0.L g1.L = some rm ∧
      buildStepMiterProb g0 g1 rm = some p ∧
      workBs'.take res.toNat = encodeCecProbOf p

/-- End-to-end contract for `cec_check_aiger_pair(desc_ptr, hints_ptr, hints_len)`:
returns `20 | 10 | 0`, and `20` implies `MiterEquiv p.toMiter` on the built `CEC2` step miter. -/
@[expose] public def cecCheckAigerPairSpec : Spec [i64, i64, i64] [i64] :=
  cecCheckPairSpecOf FdMiterRel

end LeanQbe.T.Examples.Cec.FrontDoor.Spec
