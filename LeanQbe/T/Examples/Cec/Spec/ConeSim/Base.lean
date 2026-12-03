/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.Model.CutSim
public import LeanQbe.T.Examples.Cec.Spec.Core
public import LeanQbe.T.Examples.Cec.Spec.Header.Base
public import LeanQbe.T.Examples.Cec.Spec.ConeSat.Base

/-!
# Shared Predicates for `Cec.Spec.ConeSim` (`Spec.ConeSim.Base`)

Pure invariants for exhaustive `k ≤ 12` cut-cone truth-table simulation (`SimCutMapInv`,
`SimCutConeInv`) shared across `Cec.Spec.ConeSim.*` (`0` `: Spec` contracts, `0` theorems,
`P-Spec = 0`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.Spec.ConeSim

open LeanQbe.T
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Cec.Model
open LeanQbe.T.Examples.Cec.Spec
open LeanQbe.T.Examples.Cec.Spec.ConeSat

/-- Postcondition after mapping `0 ↦ 0` and `nCut` distinct cut nodes `1..nCut`. -/
@[expose] public def SimCutMapInv (newLen newCap nCut nv : Nat)
    (n2l l2n : List (BitVec 32)) : Prop :=
  nv = 1 + nCut ∧
  ConePartialMap newLen newCap nv n2l l2n ∧
  l2n[0]? = some 0#32 ∧
  n2l[0]? = some 0#32 ∧
  ∀ k, 1 ≤ k → k < nv → ∃ nd, l2n[k]? = some nd ∧ 0 < nd.toNat ∧ nd.toNat < newLen

/-- Postcondition of `cec_sim_map_cut_cone`: full cut+cone bijection and `SimCutOk` witness. -/
@[expose] public def SimCutConeInv (s : CecCtxState) (ng : Aig) (nCut nCone nv : Nat)
    (n2l l2n cone : List (BitVec 32)) : Prop :=
  nv = 1 + nCut + nCone ∧
  ConePartialMap s.new_len.toNat s.new_cap.toNat nv n2l l2n ∧
  l2n[0]? = some 0#32 ∧
  n2l[0]? = some 0#32 ∧
  ConeBufValid s.n_pi.toNat s.new_len.toNat nCone cone ∧
  SimCutOk ng n2l l2n cone nCut nCone

end LeanQbe.T.Examples.Cec.Spec.ConeSim
