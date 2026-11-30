/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.Spec.ConeSat.Base

/-!
# Specification of `cec_cone_refute_kissat` (`Spec.ConeSat.cec_cone_refute_kissat`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.Spec.ConeSat

open LeanQbe.T
open LeanQbe.T.Examples.Cec.Spec

/-- Tier-2 Kissat DIMACS refutation fallback contract (`cec_cone_refute_kissat`). -/
@[expose] public def cecConeRefuteKissatSpec : Spec [i64, i32, i32, i32, i32] [.bool] :=
  fun (cxPtr, lhs, rhs, nCone, nv, ()) m Q _ =>
    ∃ (s : CecCtxState) (newW : List (BitVec 64)) (n2l l2n cone lits : List (BitVec 32))
      (dimBs : List UInt8) (R : Mem 64 → Prop),
      cxPtr = s.work_base ∧
      64 ≤ s.dimacs_cap.toNat ∧
      s.dimacs_buf.toNat + s.dimacs_cap.toNat < 2 ^ 64 ∧
      dimBs.length = s.dimacs_cap.toNat ∧
      s.sub_work.toNat ≤ s.work_end.toNat ∧
      ConeAssignedInv s newW n2l l2n cone
        (UInt32.ofBitVec lhs) (UInt32.ofBitVec rhs) nCone.toNat nv.toNat ∧
      (coneSatMem s newW n2l l2n cone lits dimBs ⋆ R) m ∧
      ∀ (ok : Bool) (s' : CecCtxState) (dimBs' : List UInt8) m',
        s' = { s with kissat_hdr := s'.kissat_hdr,
                      kitten_ok := s'.kitten_ok,
                      kitten_max_v := s'.kitten_max_v } →
        dimBs'.length = s.dimacs_cap.toNat →
        (coneSatMem s' newW n2l l2n cone lits dimBs' ⋆ R) m' →
        (ok = true → (coneCnf1 newW n2l cone
          (UInt32.ofBitVec lhs) (UInt32.ofBitVec rhs) nCone.toNat).Unsat) →
        Q (ok, ()) m'

end LeanQbe.T.Examples.Cec.Spec.ConeSat
