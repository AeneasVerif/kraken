/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.Spec.ConeSat.Base

/-!
# Specification of `cec_check_output_sat` (`Spec.ConeSat.cec_check_output_sat`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.Spec.ConeSat

open LeanQbe.T
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Model
open LeanQbe.T.Examples.Cec.Spec
open LeanQbe.T.Examples.Cec.Spec.Header
open LeanQbe.T.Examples.Bitblast.Ref

/-- Final `CEC_OP_OUTPUT_SAT` miter folding + cone refutation + `out_ok := 1` contract. -/
@[expose] public def cecCheckOutputSatSpec : Spec [i64, i32] [.bool] :=
  fun (cxPtr, nCone, ()) m Q _ =>
    ∃ (s : CecCtxState) (b : CecBufs) (orig ng : Aig)
      (outs : List (UInt32 × UInt32)) (hintsBs : List UInt8) (R : Mem 64 → Prop),
      cxPtr = s.work_base ∧
      CecModelInv s b orig ng outs ∧
      SubstOk orig ng (b.sub.map UInt32.ofBitVec).toArray s.cur.toNat ∧
      StreamReadable s.hints_ptr s.hints_pos s.hints_end hintsBs ∧
      (cecArenaMem s b ⋆ bytesMem s.hints_ptr hintsBs ⋆ R) m ∧
      ∀ (ok : Bool) (s' : CecCtxState) (b' : CecBufs) (ng' : Aig) m',
        CecModelInv s' b' orig ng' outs →
        SubstOk orig ng' (b'.sub.map UInt32.ofBitVec).toArray s'.cur.toNat →
        StreamReadable s'.hints_ptr s'.hints_pos s'.hints_end hintsBs →
        s' = { s with hints_pos := s'.hints_pos,
                      new_len := s'.new_len,
                      kissat_hdr := s'.kissat_hdr,
                      kitten_ok := s'.kitten_ok,
                      kitten_max_v := s'.kitten_max_v,
                      out_ok := s'.out_ok } →
        (cecArenaMem s' b' ⋆ bytesMem s.hints_ptr hintsBs ⋆ R) m' →
        (ok = true →
          s.cur = s.orig_len ∧ s.out_ok = 0#32 ∧ s.cex_found = 0#32 ∧
          s'.out_ok = 1#32 ∧
          ConeBufValid s'.n_pi.toNat s'.new_len.toNat nCone.toNat b'.cone ∧
          MiterEquiv ⟨orig, outs⟩) →
        (ok = false → s'.out_ok = s.out_ok) →
        Q (ok, ()) m'

end LeanQbe.T.Examples.Cec.Spec.ConeSat
