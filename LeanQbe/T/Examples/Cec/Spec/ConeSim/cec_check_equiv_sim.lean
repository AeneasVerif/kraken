/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.Spec.ConeSim.Base

/-!
# Specification of `cec_check_equiv_sim` (`Spec.ConeSim.cec_check_equiv_sim`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.Spec.ConeSim

open LeanQbe.T
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Cec.Model
open LeanQbe.T.Examples.Cec.Spec
open LeanQbe.T.Examples.Cec.Spec.Header
open LeanQbe.T.Examples.Cec.Spec.ConeSat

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

end LeanQbe.T.Examples.Cec.Spec.ConeSim
