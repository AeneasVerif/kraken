/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.FrontDoor.Spec.Core
public import LeanQbe.T.Examples.Cec.FrontDoor.Spec.Inv
public import LeanQbe.T.Examples.Cec.Seq.Aiger19

/-!
# Top-Level AIGER 1.9 Front-Door Contracts (`Cec/FrontDoor19/Spec/StepMiter.lean`)

Exports `cecBuildAiger19StepMiterSpec` (`cec_build_aiger19_step_miter`) and
`cecCheckAiger19PairSpec` (`cec_check_aiger19_pair`)
(`0` theorems, `0` `meta import`, `P-Spec = 0`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.FrontDoor19.Spec

open LeanQbe.T
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Seq
open LeanQbe.T.Examples.Cec.FrontDoor.Spec

/-- Parsed zero-constraint AIGER 1.9 pair + `RMAP1` + `ResetCompat` step-miter witness satisfying
`P p.toMiter`. -/
public abbrev Fd19MiterRel (aig0Bs aig1Bs rmapBs : List UInt8)
    (P : CecMiter → Prop) : Prop :=
  ∃ (h0 h1 : Aiger19) (rm : RMap) (p : CecProb),
    parseAiger19 aig0Bs = some h0 ∧
    parseAiger19 aig1Bs = some h1 ∧
    h0.cons.size = 0 ∧
    h1.cons.size = 0 ∧
    parseRMap rmapBs h0.base.I h0.base.L h1.base.L = some rm ∧
    ResetCompat h0.base h1.base rm ∧
    buildStepMiterProb h0.base h1.base rm = some p ∧
    P p.toMiter

/-- Soundness contract for `cec_build_aiger19_step_miter(desc_ptr)`:
whenever `res ≠ 0`, `aig0Bs` and `aig1Bs` parse as well-formed AIGER 1.9 sequential circuits
with zero constraints (`C = 0`), `rmapBs` parses as a matching `RMAP1`, `ResetCompat` holds,
`buildStepMiterProb h0.base h1.base rm = some p`, and `[work_ptr .. work_ptr + res)` equals
`encodeCecProbOf p`. -/
@[expose] public def cecBuildAiger19StepMiterSpec : Spec [i64] [i64] :=
  cecBuildStepMiterSpecOf fun d aig0Bs aig1Bs rmapBs res workBs' =>
    ∃ (h0 h1 : Aiger19) (rm : RMap) (p : CecProb),
      res.toNat ≤ workBs'.length ∧
      d.work_ptr ≠ 0#64 ∧
      d.work_ptr.toNat % 8 = 0 ∧
      parseAiger19 aig0Bs = some h0 ∧
      parseAiger19 aig1Bs = some h1 ∧
      h0.cons.size = 0 ∧
      h1.cons.size = 0 ∧
      parseRMap rmapBs h0.base.I h0.base.L h1.base.L = some rm ∧
      ResetCompat h0.base h1.base rm ∧
      buildStepMiterProb h0.base h1.base rm = some p ∧
      workBs'.take res.toNat = encodeCecProbOf p

/-- End-to-end contract for `cec_check_aiger19_pair(desc_ptr, hints_ptr, hints_len)`:
returns `20 | 10 | 0`, where `20` implies `MiterEquiv p.toMiter` with `h0.cons.size = 0`,
`h1.cons.size = 0`, and `ResetCompat h0.base h1.base rm`. -/
@[expose] public def cecCheckAiger19PairSpec : Spec [i64, i64, i64] [i64] :=
  cecCheckPairSpecOf Fd19MiterRel

end LeanQbe.T.Examples.Cec.FrontDoor19.Spec
