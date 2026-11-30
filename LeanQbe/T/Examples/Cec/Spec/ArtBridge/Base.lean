/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Wasm.BulkSafety
public import LeanQbe.T.Examples.Cec.Model.CutArt
public import LeanQbe.T.Examples.Cec.Spec.Core
public import LeanQbe.T.Examples.Cec.Spec.Header.Base
public import LeanQbe.T.Examples.Cec.Spec.ConeSat.Base
public import LeanQbe.T.Examples.Cec.Spec.Driver.Base

/-!
# Shared Predicates for `Cec.Spec.ArtBridge` (`Spec.ArtBridge.Base`)

Certificate-opaque Wasm sandbox framing (`cecWasmMem`), hybrid descriptor memory footprint
(`CecHybDescState`, `cecHybDescMem`, `cecHybExtraMem`), and cut-cone extraction invariants
(`CutMapInv`, `CutConeInv`, `CutOlitMapped`, `CutTargetsOk`) shared across
`Cec.Spec.ArtBridge.*` (`0` `: Spec` contracts, `0` theorems, `0` ARiSCA imports, `P-Spec = 0`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.Spec.ArtBridge

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Wasm
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Cec.Model
open LeanQbe.T.Examples.Cec.Spec
open LeanQbe.T.Examples.Cec.Spec.ConeSat

/-! ## 1. Hybrid Protocol Constants & Wasm/Descriptor Footprints -/

@[expose] public def cecMaxArtWidthNat : Nat := 128
@[expose] public def cecHybDescBytesNat : Nat := 48

/-- Certificate-opaque Wasm sandbox linear-memory ownership at `vmCtx` (`memLen` existentially
quantified so callers and unchanged M2 specs frame it uniformly via `⋆`). -/
@[expose] public def cecWasmMem (vmCtx memBase memCap : BitVec 64) : Mem 64 → Prop :=
  fun m => ∃ memLen : BitVec 64, WasmMemInv true vmCtx memBase memLen memCap emp m

/-- Pure record mirroring the `48`-byte `CecHybDesc` descriptor (`6` `u64` fields). -/
public structure CecHybDescState where
  work_ptr : BitVec 64
  work_cap : BitVec 64
  ar_work_ptr : BitVec 64
  ar_work_cap : BitVec 64
  wasm_fuel : BitVec 64
  reserved : BitVec 64
  deriving DecidableEq, Repr

/-- Separation-logic footprint of the `48`-byte `CecHybDesc` struct (`6 × cell64`). -/
@[expose] public def cecHybDescMem (hdPtr : BitVec 64) (d : CecHybDescState) : Mem 64 → Prop :=
  cell64 hdPtr d.work_ptr ⋆
  cell64 (hdPtr + 8#64) d.work_cap ⋆
  cell64 (hdPtr + 16#64) d.ar_work_ptr ⋆
  cell64 (hdPtr + 24#64) d.ar_work_cap ⋆
  cell64 (hdPtr + 32#64) d.wasm_fuel ⋆
  cell64 (hdPtr + 40#64) d.reserved

/-- Caller-owned hybrid resources framed inside `R` across unchanged M2 specs. -/
@[expose] public def cecHybExtraMem (hdPtr : BitVec 64) (d : CecHybDescState)
    (vmCtx memBase memCap : BitVec 64) : Mem 64 → Prop :=
  cecHybDescMem hdPtr d ⋆
  region d.ar_work_ptr d.ar_work_cap.toNat ⋆
  cecWasmMem vmCtx memBase memCap

/-! ## 2. Cut-Cone Representation & Extraction Invariants -/

/-- Partial node-to-local function induced by C0's `node_to_local` table (`CEC_NONE ↦ none`). -/
@[expose] public def n2lFun (n2l : List (BitVec 32)) (nd : Nat) : Option Nat :=
  match n2l[nd]? with
  | some v => if v == cecNone32 then none else some v.toNat
  | none => none

/-- Local-to-node function induced by C0's `local_to_node` table. -/
@[expose] public def l2nFun (l2n : List (BitVec 32)) (k : Nat) : Nat :=
  (l2n[k]?.getD 0#32).toNat

/-- Pure `Bitblast.Ref.Aig` reconstructed from C0's cut-cone `aig` array
(`I = nCut`, `A = nCone`). -/
@[expose] public def cutAigOfWords (nCut nCone : Nat) (aig : List (BitVec 64)) : Aig :=
  { A := nCut
    nodes := ((List.range nCone).map fun j =>
      decodeGate64 (aig[nCut + 1 + j]?.getD 0#64)).toArray }

/-- Postcondition of `cec_art_map_cut`: `n2l`/`l2n` form a bijective map on `[0, 1 + nCut)` with
`l2n[0] = 0`, `n2l[0] = 0`, and `1 ≤ k ≤ nCut → 0 < l2n[k] < newLen`. -/
@[expose] public def CutMapInv (newLen newCap nCut nv : Nat)
    (n2l l2n : List (BitVec 32)) : Prop :=
  nv = 1 + nCut ∧
  ConePartialMap newLen newCap nv n2l l2n ∧
  l2n[0]? = some 0#32 ∧
  n2l[0]? = some 0#32 ∧
  ∀ k, 1 ≤ k → k < nv → ∃ nd, l2n[k]? = some nd ∧ 0 < nd.toNat ∧ nd.toNat < newLen

/-- Postcondition of `cec_art_build_cone`: `n2l`/`l2n` extend `CutMapInv` across all `nCone`
gates to `nv = 1 + nCut + nCone`, `aig` has length `nv`, and `CutMapOk` links `ng` to
`cutAigOfWords nCut nCone aig`. -/
@[expose] public def CutConeInv (s : CecCtxState) (ng : Aig) (nCut nCone nv : Nat)
    (n2l l2n : List (BitVec 32)) (aig : List (BitVec 64)) : Prop :=
  nv = 1 + nCut + nCone ∧
  aig.length = nv ∧
  ConePartialMap s.new_len.toNat s.new_cap.toNat nv n2l l2n ∧
  l2n[0]? = some 0#32 ∧
  n2l[0]? = some 0#32 ∧
  CutMapOk ng (cutAigOfWords nCut nCone aig) (n2lFun n2l) (l2nFun l2n)

/-- Every literal in `pairs[0 .. n - 1]` maps through `n2lFun n2l` to `olit[0 .. n - 1]`. -/
@[expose] public def CutOlitMapped (n2l pairs olit : List (BitVec 32)) (n : Nat) : Prop :=
  pairs.length = n ∧ olit.length = n ∧
  ∀ j, j < n → ∃ l ol,
    pairs[j]? = some l ∧ olit[j]? = some ol ∧
    CutLitMapped (n2lFun n2l) (UInt32.ofBitVec l) (UInt32.ofBitVec ol)

/-- Verified target-node list: each `tgts[j]` is an internal original node `< cur` whose current
`subst` entry equals `pairs[j]` (`lhs[j]`). -/
@[expose] public def CutTargetsOk (s : CecCtxState) (sub pairs tgts : List (BitVec 32))
    (w : Nat) : Prop :=
  tgts.length = w ∧ 2 * w ≤ pairs.length ∧
  ∀ j, j < w → ∃ t l,
    tgts[j]? = some t ∧ pairs[j]? = some l ∧
    s.n_pi.toNat < t.toNat ∧ t.toNat < s.cur.toNat ∧
    sub[t.toNat]? = some l

end LeanQbe.T.Examples.Cec.Spec.ArtBridge
