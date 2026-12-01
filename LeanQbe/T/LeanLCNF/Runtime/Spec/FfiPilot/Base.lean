/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.Runtime.Spec.Ffi.Base
public import LeanQbe.T.Examples.Kissat.PlainSpec

/-!
# Shared Headroom Predicates for `FfiPilot` (`Runtime.Spec.FfiPilot.Base`)

Headroom predicates `pilotXorBaOk` and `pilotXorNatOk` (with their `Decidable` instances) and
the Kissat `PlainSpec` imports shared across the `6` per-function `Runtime.Spec.FfiPilot.<c_fn>`
leaves.

Zero `: Spec` definitions, zero `LcnfC0FfiPilot` source imports, zero legacy `LcnfC0*Proof/Spec`
imports, zero `public section`.
-/

set_option autoImplicit false

namespace LeanQbe.T.LeanLCNF.Runtime.Spec.FfiPilot

open LeanQbe.T
open LeanQbe.T.LeanLCNF.Runtime.Spec
open LeanQbe.T.LeanLCNF.Runtime.Spec.Containers
open LeanQbe.T.LeanLCNF.Runtime.Spec.Ffi

/-- Headroom predicate for `lcnf_c0_xor_ba(rt, ba, key)` succeeding with `.ok`. -/
@[expose] public def pilotXorBaOk (st : RtC0State) (len : Nat) : Prop :=
  len ≤ ffiBaMaxCap ∧
  if len = 0 then
    baAllocBytes 0 + 16 ≤ st.rem
  else
    ffiCarveOk st (BitVec.ofNat 64 len) ∧
    baAllocBytes len + 16 ≤
      (ffiCarveWend st.hdr.s_end).toNat - ffiCarveWcap (BitVec.ofNat 64 len) - st.hdr.s_cur.toNat

public instance instDecidablePilotXorBaOk (st : RtC0State) (len : Nat) :
    Decidable (pilotXorBaOk st len) := by
  unfold pilotXorBaOk
  infer_instance

/-- Headroom predicate for `lcnf_c0_xor_nat(rt, a, key)` succeeding with `.ok`. -/
@[expose] public def pilotXorNatOk (st : RtC0State) (len : Nat) : Prop :=
  len ≤ ffiNatMaxBytes ∧
  if len = 0 then
    natSAllocBytes 0 + 16 ≤ st.rem
  else
    ffiCarveOk st (BitVec.ofNat 64 len) ∧
    natSAllocBytes len + 16 ≤
      (ffiCarveWend st.hdr.s_end).toNat - ffiCarveWcap (BitVec.ofNat 64 len) - st.hdr.s_cur.toNat

public instance instDecidablePilotXorNatOk (st : RtC0State) (len : Nat) :
    Decidable (pilotXorNatOk st len) := by
  unfold pilotXorNatOk
  infer_instance

end LeanQbe.T.LeanLCNF.Runtime.Spec.FfiPilot
