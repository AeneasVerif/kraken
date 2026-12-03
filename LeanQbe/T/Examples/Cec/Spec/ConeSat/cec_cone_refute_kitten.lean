/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.Spec.ConeSat.Base

/-!
# Specification of `cec_cone_refute_kitten` (`Spec.ConeSat.cec_cone_refute_kitten`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.Spec.ConeSat

open LeanQbe.T
open LeanQbe.T.Examples.Cec.Spec
open LeanQbe.T.Examples.Kissat.Ref

/-- Tier-1 bounded Kitten solver refutation contract (`cec_cone_refute_kitten`). -/
@[expose] public def cecConeRefuteKittenSpec : Spec [i64, i32, i32, i32, i32, i64] [.bool] :=
  fun (cxPtr, lhs, rhs, nCone, nv, _tickLim, ()) m Q _ =>
    ∃ (s : CecCtxState) (newW : List (BitVec 64)) (n2l l2n cone lits : List (BitVec 32))
      (R : Mem 64 → Prop),
      ConeAssignedInv s newW n2l l2n cone
        (UInt32.ofBitVec lhs) (UInt32.ofBitVec rhs) nCone.toNat nv.toNat ∧
      lits.length = 4 ∧
      (coneMapMem cxPtr s newW n2l l2n cone ⋆ array (t := i32) s.lits_buf lits ⋆
        cecSubWorkMem s.sub_work (s.work_end.toNat - s.sub_work.toNat)
          (s.kitten_ok != 0#32) s.kissat_hdr s.kitten_max_v.toNat ⋆ R) m ∧
      ∀ (ok : Bool) (lits' : List (BitVec 32)) m',
        lits'.length = 4 →
        (coneMapMem cxPtr s newW n2l l2n cone ⋆ array (t := i32) s.lits_buf lits' ⋆
          cecSubWorkMem s.sub_work (s.work_end.toNat - s.sub_work.toNat)
            (s.kitten_ok != 0#32) s.kissat_hdr s.kitten_max_v.toNat ⋆ R) m' →
        (ok = true → (coneCnf1 newW n2l cone
          (UInt32.ofBitVec lhs) (UInt32.ofBitVec rhs) nCone.toNat).Unsat) →
        Q (ok, ()) m'

end LeanQbe.T.Examples.Cec.Spec.ConeSat
