/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.Spec.ConeSat.Base

/-!
# Specification of `cec_cone_refute` (`Spec.ConeSat.cec_cone_refute`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.Spec.ConeSat

open LeanQbe.T
open LeanQbe.T.Examples.Cec.Spec
open LeanQbe.T.Examples.Bitblast.Ref

/-- Three-tier (Tier 0 O(1) -> Tier 1 Kitten -> Tier 2 Kissat) cone refutation contract. -/
@[expose] public def cecConeRefuteSpec : Spec [i64, i32, i32, i32, i64] [.bool] :=
  fun (cxPtr, lhs, rhs, nCone, _tickLim, ()) m Q _ =>
    ∃ (s : CecCtxState) (newW : List (BitVec 64)) (n2l l2n cone lits : List (BitVec 32))
      (dimBs : List UInt8) (ng : Aig) (R : Mem 64 → Prop),
      cxPtr = s.work_base ∧
      NewAigInv s newW ng ∧
      LocalClearInv s.new_cap.toNat n2l ∧
      l2n.length = s.new_cap.toNat ∧
      lits.length = 4 ∧
      64 ≤ s.dimacs_cap.toNat ∧
      s.dimacs_buf.toNat + s.dimacs_cap.toNat < 2 ^ 64 ∧
      dimBs.length = s.dimacs_cap.toNat ∧
      s.sub_work.toNat ≤ s.work_end.toNat ∧
      ConeBufValid s.n_pi.toNat s.new_len.toNat nCone.toNat cone ∧
      (coneSatMem s newW n2l l2n cone lits dimBs ⋆ R) m ∧
      ∀ (ok : Bool) (s' : CecCtxState) (n2l' l2n' lits' : List (BitVec 32))
        (dimBs' : List UInt8) m',
        s' = { s with kissat_hdr := s'.kissat_hdr,
                      kitten_ok := s'.kitten_ok,
                      kitten_max_v := s'.kitten_max_v } →
        LocalClearInv s.new_cap.toNat n2l' →
        l2n'.length = s.new_cap.toNat →
        lits'.length = 4 →
        dimBs'.length = s.dimacs_cap.toNat →
        (coneSatMem s' newW n2l' l2n' cone lits' dimBs' ⋆ R) m' →
        (ok = true →
          ∀ ρ : Nat → Bool, ng.evalLit ρ (UInt32.ofBitVec lhs) =
            ng.evalLit ρ (UInt32.ofBitVec rhs)) →
        Q (ok, ()) m'

end LeanQbe.T.Examples.Cec.Spec.ConeSat
