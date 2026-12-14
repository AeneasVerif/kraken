/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.Model.CutSim
public import LeanQbe.T.Examples.Cec.Spec.Core
public import LeanQbe.T.Examples.Cec.Spec.Header
public import LeanQbe.T.Logic.CanonicalEnv

/-!
# Coalesced Specifications for `ConeSim` (`Spec.ConeSim`)

Defines all `4` per-function `ConeSim` contracts matching `Src.ConeSim.cec_sim_fns` 1-to-1
(`0` `Proofs` imports, `0` theorems, `0` `meta import`, `P-Spec = 0`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.Spec.ConeSim

open LeanQbe.T
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Cec.Model
open LeanQbe.T.Examples.Cec.Spec
open LeanQbe.T.Examples.Cec.Spec.ConeSat
open LeanQbe.T.Examples.Cec.Spec.Header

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

/-- 64-bit truth-table pattern word for cut input `j < 12` in 64-pattern chunk `chunk`. -/
@[expose] public def cecSimCutWordSpec : Spec [i32, i32] [i64] :=
  fun (j, chunk, ()) m Q _ =>
    j.toNat < cecSimMaxCutNat ∧
    ∀ w : BitVec 64,
      (∀ b, b < 64 → w.getLsbD b = (((chunk.toNat * 64 + b) >>> j.toNat) % 2 == 1)) →
      Q (w, ()) m

/-- Map `0 ↦ 0`, `n_cut` cut nodes `1..n_cut`, and validate + map topological cone gates
`1+n_cut..nv-1`, restoring `LocalClearInv` on any failure. -/
@[expose] public def cecSimMapCutConeSpec : Spec [i64, i32, i32] [.bool, i32] :=
  fun (cxPtr, nCut, nCone, ()) m Q _ =>
    ∃ (s : CecCtxState) (newW : List (BitVec 64)) (n2l l2n cone : List (BitVec 32))
      (hintsBs : List UInt8) (ng : Aig) (R : Mem 64 → Prop),
      1 ≤ s.new_len.toNat ∧
      s.new_len.toNat ≤ s.new_cap.toNat ∧
      1 + nCut.toNat + nCone.toNat ≤ s.new_len.toNat ∧
      NewAigInv s newW ng ∧
      LocalClearInv s.new_cap.toNat n2l ∧
      l2n.length = s.new_cap.toNat ∧
      cone.length = s.new_cap.toNat ∧
      StreamReadable s.hints_ptr s.hints_pos s.hints_end hintsBs ∧
      (cecCtxMem cxPtr s ⋆ array64 s.new_aig newW ⋆ array (t := i32) s.node_to_local n2l ⋆
        array (t := i32) s.local_to_node l2n ⋆ array (t := i32) s.cone_buf cone ⋆
        bytesMem s.hints_ptr hintsBs ⋆ R) m ∧
      ∀ (ok : Bool) (nv : BitVec 32) (s' : CecCtxState)
        (n2l' l2n' cone' : List (BitVec 32)) m',
        s' = { s with hints_pos := s'.hints_pos } →
        StreamReadable s'.hints_ptr s'.hints_pos s'.hints_end hintsBs →
        l2n'.length = s.new_cap.toNat →
        cone'.length = s.new_cap.toNat →
        (ok = true →
          SimCutConeInv s ng nCut.toNat nCone.toNat nv.toNat n2l' l2n' cone') →
        (ok = false → LocalClearInv s.new_cap.toNat n2l') →
        (cecCtxMem cxPtr s' ⋆ array64 s.new_aig newW ⋆ array (t := i32) s.node_to_local n2l' ⋆
          array (t := i32) s.local_to_node l2n' ⋆ array (t := i32) s.cone_buf cone' ⋆
          bytesMem s.hints_ptr hintsBs ⋆ R) m' →
        Q (ok, nv, ()) m'

/-- Evaluate one 64-pattern simulation chunk in `cx->dimacs_buf` over `(n_cut, n_cone)`. -/
@[expose] public def cecSimChunkSpec : Spec [i64, i32, i32, i32, i32, i32] [.bool] :=
  fun (cxPtr, lhs, rhs, nCut, nCone, chunk, ()) m Q _ =>
    ∃ (s : CecCtxState) (newW : List (BitVec 64)) (n2l l2n cone : List (BitVec 32))
      (dimBs : List UInt8) (ng : Aig) (R : Mem 64 → Prop),
      nCut.toNat ≤ cecSimMaxCutNat ∧
      1 + nCut.toNat + nCone.toNat ≤ s.new_len.toNat ∧
      8 * (1 + nCut.toNat + nCone.toNat) ≤ dimBs.length ∧
      dimBs.length ≤ 2 ^ 64 ∧
      s.dimacs_buf.toNat + dimBs.length < 2 ^ 64 ∧
      (lhs >>> 1).toNat < s.new_len.toNat ∧
      (rhs >>> 1).toNat < s.new_len.toNat ∧
      NewAigInv s newW ng ∧
      SimCutConeInv s ng nCut.toNat nCone.toNat (1 + nCut.toNat + nCone.toNat) n2l l2n cone ∧
      (∃ vl, n2l[(lhs >>> 1).toNat]? = some vl ∧ vl ≠ cecNone32) ∧
      (∃ vr, n2l[(rhs >>> 1).toNat]? = some vr ∧ vr ≠ cecNone32) ∧
      (cecCtxMem cxPtr s ⋆ array64 s.new_aig newW ⋆ array (t := i32) s.node_to_local n2l ⋆
        array (t := i32) s.cone_buf cone ⋆ bytesMem s.dimacs_buf dimBs ⋆ R) m ∧
      ∀ (ok : Bool) (dimBs' : List UInt8) m',
        dimBs'.length = dimBs.length →
        (cecCtxMem cxPtr s ⋆ array64 s.new_aig newW ⋆ array (t := i32) s.node_to_local n2l ⋆
          array (t := i32) s.cone_buf cone ⋆ bytesMem s.dimacs_buf dimBs' ⋆ R) m' →
        (ok = true → ∀ b, b < 64 →
          evalSimLit ng n2l l2n nCut.toNat (chunk.toNat * 64 + b) (UInt32.ofBitVec lhs) =
            evalSimLit ng n2l l2n nCut.toNat (chunk.toNat * 64 + b) (UInt32.ofBitVec rhs)) →
        Q (ok, ()) m'

/-- Exhaustive cut-cone truth-table simulation (`k ≤ 12`) and `subst[target] := r_w`
update contract. -/
@[expose] public def cecCheckEquivSimSpec : Spec [i64, i32, i32, i32, i32, i32] [.bool] :=
  fun (cxPtr, target, refLit, flags, nCut, nCone, ()) m Q _ =>
    ∃ (s : CecCtxState) (newW : List (BitVec 64))
      (sub n2l l2n cone lits : List (BitVec 32))
      (dimBs hintsBs : List UInt8) (orig ng : Aig) (R : Mem 64 → Prop),
      cxPtr = s.work_base ∧
      NewAigInv s newW ng ∧
      SubstInv s sub ∧
      SubstOk orig ng (sub.map UInt32.ofBitVec).toArray s.cur.toNat ∧
      LocalClearInv s.new_cap.toNat n2l ∧
      ConeSatBufsOk s l2n cone lits dimBs ∧
      StreamReadable s.hints_ptr s.hints_pos s.hints_end hintsBs ∧
      (coneSatMem s newW n2l l2n cone lits dimBs ⋆
        array (t := i32) s.subst sub ⋆ bytesMem s.hints_ptr hintsBs ⋆ R) m ∧
      ∀ (ok : Bool) (s' : CecCtxState)
        (sub' n2l' l2n' cone' : List (BitVec 32)) (dimBs' : List UInt8) m',
        s' = { s with hints_pos := s'.hints_pos } →
        SubstInv s' sub' →
        SubstOk orig ng (sub'.map UInt32.ofBitVec).toArray s'.cur.toNat →
        LocalClearInv s.new_cap.toNat n2l' →
        ConeSatBufsOk s' l2n' cone' lits dimBs' →
        StreamReadable s'.hints_ptr s'.hints_pos s'.hints_end hintsBs →
        (coneSatMem s' newW n2l' l2n' cone' lits dimBs' ⋆
          array (t := i32) s.subst sub' ⋆ bytesMem s.hints_ptr hintsBs ⋆ R) m' →
        (ok = true →
          s.n_pi.toNat < target.toNat ∧ target.toNat < s.cur.toNat ∧
          nCut.toNat ≤ cecSimMaxCutNat ∧
          ((flags = 0#32 ∧ (refLit >>> 1).toNat < s.new_len.toNat) ∨
           (flags = 1#32 ∧ (refLit >>> 1).toNat < s.cur.toNat)) ∧
          ConeBufValid s.n_pi.toNat s.new_len.toNat nCone.toNat cone') →
        Q (ok, ()) m'

/-- Canonical `4`-row `SpecEntry` table matching `Src.ConeSim.cec_sim_fns` 1-to-1. -/
@[expose] public def specs : List SpecEntry :=
  [ ⟨"cec_sim_cut_word", [i32, i32], [i64], cecSimCutWordSpec, true⟩
  , ⟨"cec_sim_map_cut_cone", [i64, i32, i32], [.bool, i32], cecSimMapCutConeSpec, true⟩
  , ⟨"cec_sim_chunk", [i64, i32, i32, i32, i32, i32], [.bool], cecSimChunkSpec, true⟩
  , ⟨"cec_check_equiv_sim", [i64, i32, i32, i32, i32, i32], [.bool],
      cecCheckEquivSimSpec, true⟩ ]

end LeanQbe.T.Examples.Cec.Spec.ConeSim
