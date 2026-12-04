/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.Spec.ConeSat.Base

/-!
# Specification of `cec_check_equiv_sat` (`Spec.ConeSat.cec_check_equiv_sat`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.Spec.ConeSat

open LeanQbe.T
open LeanQbe.T.Examples.Cec.Model
open LeanQbe.T.Examples.Cec.Spec
open LeanQbe.T.Examples.Cec.Spec.Header
open LeanQbe.T.Examples.Bitblast.Ref

/-- Local SAT-sweeping node equivalence verification and `subst[target] := r_w` update contract. -/
@[expose] public def cecCheckEquivSatSpec : Spec [i64, i32, i32, i32, i32] [.bool] :=
  fun (cxPtr, target, refLit, flags, nCone, ()) m Q _ =>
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
        (sub' n2l' l2n' cone' lits' : List (BitVec 32)) (dimBs' : List UInt8) m',
        s' = { s with hints_pos := s'.hints_pos,
                      kissat_hdr := s'.kissat_hdr,
                      kitten_ok := s'.kitten_ok,
                      kitten_max_v := s'.kitten_max_v } →
        SubstInv s' sub' →
        SubstOk orig ng (sub'.map UInt32.ofBitVec).toArray s'.cur.toNat →
        LocalClearInv s.new_cap.toNat n2l' →
        ConeSatBufsOk s' l2n' cone' lits' dimBs' →
        StreamReadable s'.hints_ptr s'.hints_pos s'.hints_end hintsBs →
        (coneSatMem s' newW n2l' l2n' cone' lits' dimBs' ⋆
          array (t := i32) s.subst sub' ⋆ bytesMem s.hints_ptr hintsBs ⋆ R) m' →
        (ok = true →
          s.n_pi.toNat < target.toNat ∧ target.toNat < s.cur.toNat ∧
          (((flags &&& 1#32) = 0#32 ∧ (refLit >>> 1).toNat < s.new_len.toNat) ∨
           ((flags &&& 1#32) = 1#32 ∧ (refLit >>> 1).toNat < s.cur.toNat)) ∧
          ConeBufValid s.n_pi.toNat s.new_len.toNat nCone.toNat cone') →
        Q (ok, ()) m'

end LeanQbe.T.Examples.Cec.Spec.ConeSat
