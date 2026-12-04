/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.Spec.ArtBridge.Base

/-!
# Specification of `cec_art_read_aux` (`Spec.ArtBridge.cec_art_read_aux`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.Spec.ArtBridge

open LeanQbe.T
open LeanQbe.T.Examples.Cec.Spec
open LeanQbe.T.Examples.Cec.Spec.Header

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

end LeanQbe.T.Examples.Cec.Spec.ArtBridge
