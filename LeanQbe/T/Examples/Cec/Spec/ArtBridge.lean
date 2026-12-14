/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.Spec.ArtBridge.Base
public import LeanQbe.T.Examples.Cec.Spec.ArtBridge.cec_check_bytes_hybrid
public import LeanQbe.T.Logic.CanonicalEnv

/-!
# Coalesced Specifications for `ArtBridge` (`Spec.ArtBridge`)

Defines all `14` per-function `ArtBridge` contracts matching `Src.ArtBridge.cec_art_fns`
1-to-1 (`0` `Proofs` imports, `0` theorems, `0` `meta import`, `0` ARiSCA imports, `P-Spec = 0`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.Spec.ArtBridge

open LeanQbe.T
open LeanQbe.T.Examples.Cec.Spec
open LeanQbe.T.Examples.Cec.Spec.Header
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Cec.Model
open LeanQbe.T.Examples.Cec.Spec.Driver
open LeanQbe.T.Examples.Cec.Ref

/-- Contract for reading `2 * w` working-AIG miter literals (`lhs[w] ++ rhs[w]`) from the
hints stream into `pairs` (`cec_art_read_pairs(cx, pairs, w)`). -/
@[expose] public def cecArtReadPairsSpec : Spec [i64, i64, i32] [.bool, i32] :=
  fun (cxPtr, pairsPtr, w, ()) m Q _ =>
    ∃ (s : CecCtxState) (pairs : List (BitVec 32)) (hintsBs : List UInt8) (R : Mem 64 → Prop),
      StreamReadable s.hints_ptr s.hints_pos s.hints_end hintsBs ∧
      pairs.length = 2 * w.toNat ∧
      (cecCtxMem cxPtr s ⋆ array (t := i32) pairsPtr pairs ⋆
        bytesMem s.hints_ptr hintsBs ⋆ R) m ∧
      ∀ (ok : Bool) (cnt : BitVec 32) (s' : CecCtxState) (pairs' : List (BitVec 32)) m',
        s' = { s with hints_pos := s'.hints_pos } →
        StreamReadable s'.hints_ptr s'.hints_pos s'.hints_end hintsBs →
        pairs'.length = pairs.length →
        (ok = true →
          1 ≤ w.toNat ∧ w.toNat ≤ cecMaxArtWidthNat ∧
          cnt = BitVec.ofNat 32 (2 * w.toNat) ∧
          ∀ j, j < 2 * w.toNat → ∃ l, pairs'[j]? = some l ∧ l.toNat / 2 < s.new_len.toNat) →
        (cecCtxMem cxPtr s' ⋆ array (t := i32) pairsPtr pairs' ⋆
          bytesMem s.hints_ptr hintsBs ⋆ R) m' →
        Q (ok, cnt, ()) m'

/-- Contract for mapping node `0 ↦ 0` and `n_cut` distinct cut nodes `cut[k] ↦ k + 1`
(`cec_art_map_cut(cx, n_cut)`), restoring `LocalClearInv` on any failure. -/
@[expose] public def cecArtMapCutSpec : Spec [i64, i32] [.bool, i32] :=
  fun (cxPtr, nCut, ()) m Q _ =>
    ∃ (s : CecCtxState) (n2l l2n : List (BitVec 32)) (hintsBs : List UInt8) (R : Mem 64 → Prop),
      1 ≤ s.new_len.toNat ∧ s.new_len.toNat ≤ s.new_cap.toNat ∧
      LocalClearInv s.new_cap.toNat n2l ∧
      l2n.length = s.new_cap.toNat ∧
      StreamReadable s.hints_ptr s.hints_pos s.hints_end hintsBs ∧
      (cecCtxMem cxPtr s ⋆ array (t := i32) s.node_to_local n2l ⋆
        array (t := i32) s.local_to_node l2n ⋆ bytesMem s.hints_ptr hintsBs ⋆ R) m ∧
      ∀ (ok : Bool) (nv : BitVec 32) (s' : CecCtxState) (n2l' l2n' : List (BitVec 32)) m',
        s' = { s with hints_pos := s'.hints_pos } →
        StreamReadable s'.hints_ptr s'.hints_pos s'.hints_end hintsBs →
        l2n'.length = s.new_cap.toNat →
        (ok = true → CutMapInv s.new_len.toNat s.new_cap.toNat nCut.toNat nv.toNat n2l' l2n') →
        (ok = false → LocalClearInv s.new_cap.toNat n2l') →
        (cecCtxMem cxPtr s' ⋆ array (t := i32) s.node_to_local n2l' ⋆
          array (t := i32) s.local_to_node l2n' ⋆ bytesMem s.hints_ptr hintsBs ⋆ R) m' →
        Q (ok, nv, ()) m'

/-- Contract for building the local cut-cone `aig` gate array over `cone_buf[0 .. n_cone - 1]`
(`cec_art_build_cone(cx, aig_ptr, n_cone, nv)`), restoring `LocalClearInv` on any failure. -/
@[expose] public def cecArtBuildConeSpec : Spec [i64, i64, i32, i32] [.bool, i32] :=
  fun (cxPtr, aigPtr, nCone, nv, ()) m Q _ =>
    ∃ (s : CecCtxState) (newW aig : List (BitVec 64)) (n2l l2n cone : List (BitVec 32))
      (ng : Aig) (nCut : Nat) (R : Mem 64 → Prop),
      NewAigInv s newW ng ∧
      ConeBufValid s.n_pi.toNat s.new_len.toNat nCone.toNat cone ∧
      CutMapInv s.new_len.toNat s.new_cap.toNat nCut nv.toNat n2l l2n ∧
      aig.length = nv.toNat + nCone.toNat ∧
      (cecCtxMem cxPtr s ⋆ array64 s.new_aig newW ⋆
        array (t := i32) s.node_to_local n2l ⋆ array (t := i32) s.local_to_node l2n ⋆
        array (t := i32) s.cone_buf cone ⋆ array64 aigPtr aig ⋆ R) m ∧
      ∀ (ok : Bool) (nv' : BitVec 32) (n2l' l2n' : List (BitVec 32))
        (aig' : List (BitVec 64)) m',
        l2n'.length = s.new_cap.toNat →
        aig'.length = aig.length →
        (ok = true → CutConeInv s ng nCut nCone.toNat nv'.toNat n2l' l2n' aig') →
        (ok = false → LocalClearInv s.new_cap.toNat n2l') →
        (cecCtxMem cxPtr s ⋆ array64 s.new_aig newW ⋆
          array (t := i32) s.node_to_local n2l' ⋆ array (t := i32) s.local_to_node l2n' ⋆
          array (t := i32) s.cone_buf cone ⋆ array64 aigPtr aig' ⋆ R) m' →
        Q (ok, nv', ()) m'

/-- Contract for translating `pairs[0 .. 2*w - 1]` into local cut-cone output literals
`olit[0 .. 2*w - 1]` via `node_to_local` (`cec_art_map_olit(cx, pairs, olit, w)`). -/
@[expose] public def cecArtMapOlitSpec : Spec [i64, i64, i64, i32] [.bool] :=
  fun (cxPtr, pairsPtr, olitPtr, w, ()) m Q _ =>
    ∃ (s : CecCtxState) (n2l pairs olit : List (BitVec 32)) (R : Mem 64 → Prop),
      w.toNat ≤ cecMaxArtWidthNat ∧
      pairs.length = 2 * w.toNat ∧
      olit.length = 2 * w.toNat ∧
      n2l.length = s.new_cap.toNat ∧
      s.new_len.toNat ≤ s.new_cap.toNat ∧
      s.new_cap.toNat ≤ cecMaxNodesNat + 4 * cecMaxOutNat ∧
      (∀ j, j < 2 * w.toNat → ∃ l, pairs[j]? = some l ∧ l.toNat / 2 < s.new_len.toNat) ∧
      (∀ nd v, nd < s.new_cap.toNat → n2l[nd]? = some v → v ≠ cecNone32 →
        v.toNat < s.new_len.toNat) ∧
      (cecCtxMem cxPtr s ⋆ array (t := i32) s.node_to_local n2l ⋆
        array (t := i32) pairsPtr pairs ⋆ array (t := i32) olitPtr olit ⋆ R) m ∧
      ∀ (ok : Bool) (olit' : List (BitVec 32)) m',
        olit'.length = 2 * w.toNat →
        (ok = true → CutOlitMapped n2l pairs olit' (2 * w.toNat)) →
        (cecCtxMem cxPtr s ⋆ array (t := i32) s.node_to_local n2l ⋆
          array (t := i32) pairsPtr pairs ⋆ array (t := i32) olitPtr olit' ⋆ R) m' →
        Q (ok, ()) m'

/-- Contract for reading and validating `w` original target nodes `tgts[j]` against `subst` and
`pairs[j]` (`cec_art_read_targets(cx, pairs, tgts, w)`). -/
@[expose] public def cecArtReadTargetsSpec : Spec [i64, i64, i64, i32] [.bool] :=
  fun (cxPtr, pairsPtr, tgtsPtr, w, ()) m Q _ =>
    ∃ (s : CecCtxState) (sub pairs tgts : List (BitVec 32)) (hintsBs : List UInt8)
      (R : Mem 64 → Prop),
      w.toNat ≤ cecMaxArtWidthNat ∧
      SubstInv s sub ∧
      StreamReadable s.hints_ptr s.hints_pos s.hints_end hintsBs ∧
      pairs.length = 2 * w.toNat ∧
      tgts.length = w.toNat ∧
      (cecCtxMem cxPtr s ⋆ array (t := i32) s.subst sub ⋆
        array (t := i32) pairsPtr pairs ⋆ array (t := i32) tgtsPtr tgts ⋆
        bytesMem s.hints_ptr hintsBs ⋆ R) m ∧
      ∀ (ok : Bool) (s' : CecCtxState) (tgts' : List (BitVec 32)) m',
        s' = { s with hints_pos := s'.hints_pos } →
        StreamReadable s'.hints_ptr s'.hints_pos s'.hints_end hintsBs →
        tgts'.length = w.toNat →
        (ok = true → CutTargetsOk s sub pairs tgts' w.toNat) →
        (cecCtxMem cxPtr s' ⋆ array (t := i32) s.subst sub ⋆
          array (t := i32) pairsPtr pairs ⋆ array (t := i32) tgtsPtr tgts' ⋆
          bytesMem s.hints_ptr hintsBs ⋆ R) m' →
        Q (ok, ()) m'

/-- Contract for committing verified cut-cone equivalences `sub[tgts[j]] := pairs[w + j]`
(`cec_art_commit(cx, pairs, tgts, w)`), preserving `SubstInv` and `SubstOk` even with duplicate
targets. -/
@[expose] public def cecArtCommitSpec : Spec [i64, i64, i64, i32] [] :=
  fun (cxPtr, pairsPtr, tgtsPtr, w, ()) m Q _ =>
    ∃ (s : CecCtxState) (sub pairs tgts : List (BitVec 32)) (orig ng : Aig)
      (R : Mem 64 → Prop),
      w.toNat ≤ cecMaxArtWidthNat ∧
      s.new_len.toNat = ng.A + 1 + ng.nodes.size ∧
      SubstInv s sub ∧
      SubstOk orig ng (sub.map UInt32.ofBitVec).toArray s.cur.toNat ∧
      CutTargetsOk s sub pairs tgts w.toNat ∧
      pairs.length = 2 * w.toNat ∧
      (∀ j, j < w.toNat → ∃ l r,
        pairs[j]? = some l ∧ pairs[w.toNat + j]? = some r ∧
        r.toNat / 2 < s.new_len.toNat ∧
        ∀ ρ : Nat → Bool, ng.evalLit ρ (UInt32.ofBitVec l) = ng.evalLit ρ (UInt32.ofBitVec r)) ∧
      (cecCtxMem cxPtr s ⋆ array (t := i32) s.subst sub ⋆
        array (t := i32) pairsPtr pairs ⋆ array (t := i32) tgtsPtr tgts ⋆ R) m ∧
      ∀ (sub' : List (BitVec 32)) m',
        SubstInv s sub' →
        SubstOk orig ng (sub'.map UInt32.ofBitVec).toArray s.cur.toNat →
        (cecCtxMem cxPtr s ⋆ array (t := i32) s.subst sub' ⋆
          array (t := i32) pairsPtr pairs ⋆ array (t := i32) tgtsPtr tgts ⋆ R) m' →
        Q () m'

/-- Certificate-opaque `CEC_OP_EQUIV_ART_CUT` handler contract (`cec_check_equiv_art_cut`),
preserving `CecExecInv`, `LocalClearInv`, and caller hybrid resources on every exit. -/
@[expose] public def cecCheckEquivArtCutSpec : Spec [i64, i64, i32] [.bool] :=
  fun (cxPtr, hdPtr, _opLen, ()) m Q _ =>
    ∃ (s : CecCtxState) (b : CecBufs) (d : CecHybDescState) (probBs hintsBs : List UInt8)
      (orig ng : Aig) (outs : List (UInt32 × UInt32)) (memBase memCap : BitVec 64)
      (R : Mem 64 → Prop),
      cxPtr = s.work_base ∧
      CecExecInv s b probBs hintsBs orig ng outs ∧
      ¬ hintsBs.isEmpty ∧
      (cecFullMem s b probBs hintsBs ⋆
        cecHybExtraMem hdPtr d s.vm_ctx memBase memCap ⋆ R) m ∧
      ∀ (ok : Bool) (s' : CecCtxState) (b' : CecBufs) m',
        CecExecInv s' b' probBs hintsBs orig ng outs →
        s' = { s with hints_pos := s'.hints_pos } →
        (cecFullMem s' b' probBs hintsBs ⋆
          cecHybExtraMem hdPtr d s.vm_ctx memBase memCap ⋆ R) m' →
        Q (ok, ()) m'

/-- Contract for reading `n_aux` topologically valid auxiliary local AND gates `(r0, r1)` from
the hints stream into `aig[nv .. nv + n_aux - 1]` (`cec_art_read_aux(cx, aig_ptr, n_aux, nv)`),
preserving the cut-cone prefix `aig[0 .. nv - 1]`. -/
@[expose] public def cecArtReadAuxSpec : Spec [i64, i64, i32, i32] [.bool, i32] :=
  fun (cxPtr, aigPtr, nAux, nv, ()) m Q _ =>
    ∃ (s : CecCtxState) (aig : List (BitVec 64)) (hintsBs : List UInt8) (R : Mem 64 → Prop),
      StreamReadable s.hints_ptr s.hints_pos s.hints_end hintsBs ∧
      aig.length = nv.toNat + nAux.toNat ∧
      nv.toNat + nAux.toNat < 2 ^ 31 ∧
      (cecCtxMem cxPtr s ⋆ array64 aigPtr aig ⋆ bytesMem s.hints_ptr hintsBs ⋆ R) m ∧
      ∀ (ok : Bool) (nv' : BitVec 32) (s' : CecCtxState) (aig' : List (BitVec 64)) m',
        s' = { s with hints_pos := s'.hints_pos } →
        StreamReadable s'.hints_ptr s'.hints_pos s'.hints_end hintsBs →
        aig'.length = aig.length →
        (ok = true →
          nv'.toNat = nv.toNat + nAux.toNat ∧
          aig'.take nv.toNat = aig.take nv.toNat ∧
          ∀ j, j < nAux.toNat →
            let g := decodeGate64 (aig'[nv.toNat + j]?.getD 0#64)
            (g.1 >>> 1).toNat < nv.toNat + j ∧
            (g.2 >>> 1).toNat < nv.toNat + j) →
        (cecCtxMem cxPtr s' ⋆ array64 aigPtr aig' ⋆ bytesMem s.hints_ptr hintsBs ⋆ R) m' →
        Q (ok, nv', ()) m'

/-- Contract for assembling `2 * (w_lo + w_hi)` miter output literals
`[R_L[w_lo], map(Y_L[w_hi]), R_R[w_lo], map(Y_R[w_hi])]` into `olit`
(`cec_art_read_aux_olits(cx, pairs, olit, w_lo, w_hi, nv)`). -/
@[expose] public def cecArtReadAuxOlitsSpec :
    Spec [i64, i64, i64, i32, i32, i32] [.bool] :=
  fun (cxPtr, pairsPtr, olitPtr, wLo, wHi, _nv, ()) m Q _ =>
    ∃ (s : CecCtxState) (n2l pairs olit : List (BitVec 32)) (hintsBs : List UInt8)
      (R : Mem 64 → Prop),
      wLo.toNat + wHi.toNat ≤ cecMaxArtWidthNat ∧
      1 ≤ wHi.toNat ∧
      pairs.length = 2 * wHi.toNat ∧
      olit.length = 2 * (wLo.toNat + wHi.toNat) ∧
      n2l.length = s.new_cap.toNat ∧
      s.new_len.toNat ≤ s.new_cap.toNat ∧
      s.new_cap.toNat ≤ cecMaxNodesNat + 4 * cecMaxOutNat ∧
      (∀ j, j < 2 * wHi.toNat → ∃ l, pairs[j]? = some l ∧ l.toNat / 2 < s.new_len.toNat) ∧
      (∀ nd v, nd < s.new_cap.toNat → n2l[nd]? = some v → v ≠ cecNone32 →
        v.toNat < s.new_len.toNat) ∧
      StreamReadable s.hints_ptr s.hints_pos s.hints_end hintsBs ∧
      (cecCtxMem cxPtr s ⋆ array (t := i32) s.node_to_local n2l ⋆
        array (t := i32) pairsPtr pairs ⋆ array (t := i32) olitPtr olit ⋆
        bytesMem s.hints_ptr hintsBs ⋆ R) m ∧
      ∀ (ok : Bool) (s' : CecCtxState) (olit' : List (BitVec 32)) m',
        s' = { s with hints_pos := s'.hints_pos } →
        StreamReadable s'.hints_ptr s'.hints_pos s'.hints_end hintsBs →
        olit'.length = 2 * (wLo.toNat + wHi.toNat) →
        (ok = true →
          (∀ j, j < wHi.toNat →
            ∃ l ol, pairs[j]? = some l ∧ olit'[wLo.toNat + j]? = some ol ∧
              CutLitMapped (n2lFun n2l) (UInt32.ofBitVec l) (UInt32.ofBitVec ol)) ∧
          (∀ j, j < wHi.toNat →
            ∃ r ol, pairs[wHi.toNat + j]? = some r ∧
              olit'[2 * wLo.toNat + wHi.toNat + j]? = some ol ∧
              CutLitMapped (n2lFun n2l) (UInt32.ofBitVec r) (UInt32.ofBitVec ol))) →
        (cecCtxMem cxPtr s' ⋆ array (t := i32) s.node_to_local n2l ⋆
          array (t := i32) pairsPtr pairs ⋆ array (t := i32) olitPtr olit' ⋆
          bytesMem s.hints_ptr hintsBs ⋆ R) m' →
        Q (ok, ()) m'

/-- Certificate-opaque `CEC_OP_EQUIV_ART_CUT_AUX` handler contract (`cec_check_equiv_art_cut_aux`),
preserving `CecExecInv`, `LocalClearInv`, and caller hybrid resources on every exit. -/
@[expose] public def cecCheckEquivArtCutAuxSpec : Spec [i64, i64, i32] [.bool] :=
  fun (cxPtr, hdPtr, _opLen, ()) m Q _ =>
    ∃ (s : CecCtxState) (b : CecBufs) (d : CecHybDescState) (probBs hintsBs : List UInt8)
      (orig ng : Aig) (outs : List (UInt32 × UInt32)) (memBase memCap : BitVec 64)
      (R : Mem 64 → Prop),
      cxPtr = s.work_base ∧
      CecExecInv s b probBs hintsBs orig ng outs ∧
      ¬ hintsBs.isEmpty ∧
      (cecFullMem s b probBs hintsBs ⋆
        cecHybExtraMem hdPtr d s.vm_ctx memBase memCap ⋆ R) m ∧
      ∀ (ok : Bool) (s' : CecCtxState) (b' : CecBufs) m',
        CecExecInv s' b' probBs hintsBs orig ng outs →
        s' = { s with hints_pos := s'.hints_pos } →
        (cecFullMem s' b' probBs hintsBs ⋆
          cecHybExtraMem hdPtr d s.vm_ctx memBase memCap ⋆ R) m' →
        Q (ok, ()) m'

/-- `CEC_OP_RE_STRASH` handler contract (`cec_re_strash(cx, op_len)`), re-strashing selected
already-strashed `orig` gates under the current `subst` map while preserving `CecExecInv`. -/
@[expose] public def cecReStrashSpec : Spec [i64, i32] [.bool] :=
  fun (cxPtr, _opLen, ()) m Q _ =>
    ∃ (s : CecCtxState) (b : CecBufs) (probBs hintsBs : List UInt8)
      (orig ng : Aig) (outs : List (UInt32 × UInt32)) (R : Mem 64 → Prop),
      cxPtr = s.work_base ∧
      CecExecInv s b probBs hintsBs orig ng outs ∧
      ¬ hintsBs.isEmpty ∧
      (cecFullMem s b probBs hintsBs ⋆ R) m ∧
      ∀ (ok : Bool) (s' : CecCtxState) (b' : CecBufs) (ng' : Aig) m',
        CecExecInv s' b' probBs hintsBs orig ng' outs →
        s'.work_base = s.work_base ∧ s'.work_end = s.work_end ∧
        s'.prob_ptr = s.prob_ptr ∧ s'.prob_end = s.prob_end ∧
        s'.hints_ptr = s.hints_ptr ∧ s'.hints_end = s.hints_end ∧
        s'.n_ops = s.n_ops ∧ s'.vm_ctx = s.vm_ctx ∧ s'.wasm_fuel = s.wasm_fuel →
        (cecFullMem s' b' probBs hintsBs ⋆ R) m' →
        Q (ok, ()) m'

/-- Hybrid single `CEH2` opcode dispatch (`EQUIV_ART_CUT` or unchanged `cec_exec_hint_op`). -/
@[expose] public def cecExecHintOpHybridSpec : Spec [i64, i64] [.bool] :=
  fun (cxPtr, hdPtr, ()) m Q _ =>
    ∃ (s : CecCtxState) (b : CecBufs) (d : CecHybDescState) (probBs hintsBs : List UInt8)
      (orig ng : Aig) (outs : List (UInt32 × UInt32)) (memBase memCap : BitVec 64)
      (R : Mem 64 → Prop),
      cxPtr = s.work_base ∧
      CecExecInv s b probBs hintsBs orig ng outs ∧
      ¬ hintsBs.isEmpty ∧
      (cecFullMem s b probBs hintsBs ⋆
        cecHybExtraMem hdPtr d s.vm_ctx memBase memCap ⋆ R) m ∧
      ∀ (ok : Bool) (s' : CecCtxState) (b' : CecBufs) (ng' : Aig) m',
        CecExecInv s' b' probBs hintsBs orig ng' outs →
        s'.work_base = s.work_base ∧ s'.work_end = s.work_end ∧
        s'.prob_ptr = s.prob_ptr ∧ s'.prob_end = s.prob_end ∧
        s'.hints_ptr = s.hints_ptr ∧ s'.hints_end = s.hints_end ∧
        s'.n_ops = s.n_ops ∧ s'.vm_ctx = s.vm_ctx ∧ s'.wasm_fuel = s.wasm_fuel →
        (cecFullMem s' b' probBs hintsBs ⋆
          cecHybExtraMem hdPtr d s.vm_ctx memBase memCap ⋆ R) m' →
        Q (ok, ()) m'

/-- Hybrid execution contract of an initialized `CecCtx`, returning `20` (`MiterEquiv`), `10`
(`MiterNonEquiv`), or `0` (`reject/unknown`) while preserving caller byte & Wasm frames. -/
@[expose] public def cecRunCtxHybridSpec : Spec [i64, i64] [i64] :=
  fun (cxPtr, hdPtr, ()) m Q _ =>
    ∃ (s : CecCtxState) (b : CecBufs) (d : CecHybDescState) (probBs hintsBs : List UInt8)
      (orig ng : Aig) (outs : List (UInt32 × UInt32)) (memBase memCap : BitVec 64)
      (R : Mem 64 → Prop),
      cxPtr = s.work_base ∧
      CecExecInv s b probBs hintsBs orig ng outs ∧
      s.work_base.toNat ≤ s.work_end.toNat ∧
      (cecFullMem s b probBs hintsBs ⋆
        cecHybExtraMem hdPtr d s.vm_ctx memBase memCap ⋆ R) m ∧
      ∀ (res : BitVec 64) (workBs' : List UInt8) m',
        workBs'.length = s.work_end.toNat - s.work_base.toNat →
        (res = cecAccept64 ∨ res = cecSat64 ∨ res = cecReject64) →
        (res = cecAccept64 → MiterEquiv ⟨orig, outs⟩) →
        (res = cecSat64 → MiterNonEquiv ⟨orig, outs⟩) →
        (bytesMem s.work_base workBs' ⋆ bytesMem s.prob_ptr probBs ⋆
          bytesMem s.hints_ptr hintsBs ⋆
          cecHybExtraMem hdPtr d s.vm_ctx memBase memCap ⋆ R) m' →
        Q (res, ()) m'

/-- Canonical `14`-row `SpecEntry` table matching `Src.ArtBridge.cec_art_fns` 1-to-1. -/
@[expose] public def specs : List SpecEntry :=
  [ ⟨"cec_art_read_pairs", [i64, i64, i32], [.bool, i32], cecArtReadPairsSpec, true⟩
  , ⟨"cec_art_map_cut", [i64, i32], [.bool, i32], cecArtMapCutSpec, true⟩
  , ⟨"cec_art_build_cone", [i64, i64, i32, i32], [.bool, i32], cecArtBuildConeSpec, true⟩
  , ⟨"cec_art_map_olit", [i64, i64, i64, i32], [.bool], cecArtMapOlitSpec, true⟩
  , ⟨"cec_art_read_targets", [i64, i64, i64, i32], [.bool], cecArtReadTargetsSpec, true⟩
  , ⟨"cec_art_commit", [i64, i64, i64, i32], [], cecArtCommitSpec, true⟩
  , ⟨"cec_check_equiv_art_cut", [i64, i64, i32], [.bool], cecCheckEquivArtCutSpec, true⟩
  , ⟨"cec_art_read_aux", [i64, i64, i32, i32], [.bool, i32], cecArtReadAuxSpec, true⟩
  , ⟨"cec_art_read_aux_olits", [i64, i64, i64, i32, i32, i32], [.bool],
      cecArtReadAuxOlitsSpec, true⟩
  , ⟨"cec_check_equiv_art_cut_aux", [i64, i64, i32], [.bool],
      cecCheckEquivArtCutAuxSpec, true⟩
  , ⟨"cec_re_strash", [i64, i32], [.bool], cecReStrashSpec, true⟩
  , ⟨"cec_exec_hint_op_hybrid", [i64, i64], [.bool], cecExecHintOpHybridSpec, true⟩
  , ⟨"cec_run_ctx_hybrid", [i64, i64], [i64], cecRunCtxHybridSpec, true⟩
  , ⟨"cec_check_bytes_hybrid", [i64, i64, i64, i64, i64, i64], [i64],
      cecCheckBytesHybridSpec, true⟩ ]

end LeanQbe.T.Examples.Cec.Spec.ArtBridge
