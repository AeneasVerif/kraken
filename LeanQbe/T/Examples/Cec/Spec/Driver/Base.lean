/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.Spec.Core
public import LeanQbe.T.Examples.Cec.Spec.Header.Base
public import LeanQbe.T.Examples.Cec.Spec.AigStrash.Base
public import LeanQbe.T.Examples.Cec.Spec.ConeSat.Base

/-!
# Shared Predicates for `Cec.Spec.Driver` (`Spec.Driver.Base`)

Checker runtime invariant (`CecExecInv`: tracks `out_ok`, `cex_found`, `SubstOk`, and semantic
soundness invariants `out_ok ≠ 0 → MiterEquiv` / `cex_found ≠ 0 → MiterNonEquiv`) shared
across `Cec.Spec.Driver.*` (`0` `: Spec` contracts, `0` theorems, `P-Spec = 0`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.Spec.Driver

open LeanQbe.T
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Model
open LeanQbe.T.Examples.Cec.Spec
open LeanQbe.T.Examples.Cec.Spec.Header
open LeanQbe.T.Examples.Bitblast.Ref

/-- Full runtime state invariant maintained across `cec_init_ctx` and `cec_exec_hint_op`. -/
@[expose] public def CecExecInv (s : CecCtxState) (b : CecBufs)
    (probBs hintsBs : List UInt8) (orig ng : Aig) (outs : List (UInt32 × UInt32)) : Prop :=
  CecModelInv s b orig ng outs ∧
  SubstOk orig ng (b.sub.map UInt32.ofBitVec).toArray s.cur.toNat ∧
  parseCecProb probBs = some ⟨orig, outs⟩ ∧
  s.prob_ptr.toNat + probBs.length = s.prob_end.toNat ∧
  (if hintsBs.isEmpty then s.hints_ptr = 0#64 ∧ s.hints_end = 0#64
   else StreamReadable s.hints_ptr s.hints_pos s.hints_end hintsBs) ∧
  (s.out_ok ≠ 0#32 → MiterEquiv ⟨orig, outs⟩) ∧
  (s.cex_found ≠ 0#32 → MiterNonEquiv ⟨orig, outs⟩) ∧
  s.orig_len.toNat ≤ s.new_cap.toNat

/-- Combined problem + hints + work arena separation-logic footprint. -/
@[expose] public def cecFullMem (s : CecCtxState) (b : CecBufs)
    (probBs hintsBs : List UInt8) : Mem 64 → Prop :=
  cecArenaMem s b ⋆ bytesMem s.prob_ptr probBs ⋆ bytesMem s.hints_ptr hintsBs

end LeanQbe.T.Examples.Cec.Spec.Driver
