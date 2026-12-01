/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.Spec.ConeSat.Base

/-!
# Specification of `cec_init_kitten` (`Spec.ConeSat.cec_init_kitten`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.Spec.ConeSat

open LeanQbe.T
open LeanQbe.T.Examples.Cec.Spec

/-- Initializes Kitten inside `[sub_work, work_end)` when `avail ≥ 524288`. -/
@[expose] public def cecInitKittenSpec : Spec [i64] [.bool] :=
  fun (cxPtr, ()) m Q _ =>
    ∃ (s : CecCtxState) (dimBs : List UInt8) (R : Mem 64 → Prop),
      64 ≤ s.dimacs_cap.toNat ∧
      s.dimacs_buf.toNat + s.dimacs_cap.toNat < 2 ^ 64 ∧
      dimBs.length = s.dimacs_cap.toNat ∧
      s.sub_work.toNat ≤ s.work_end.toNat ∧
      s.kitten_ok = 0#32 ∧
      (cecCtxMem cxPtr s ⋆ bytesMem s.dimacs_buf dimBs ⋆
        cecSubWorkRaw s.sub_work (s.work_end.toNat - s.sub_work.toNat) ⋆ R) m ∧
      ∀ (ok : Bool) (s' : CecCtxState) (dimBs' : List UInt8) m',
        s' = { s with kissat_hdr := s'.kissat_hdr,
                      kitten_ok := s'.kitten_ok,
                      kitten_max_v := s'.kitten_max_v } →
        dimBs'.length = s.dimacs_cap.toNat →
        (cecCtxMem cxPtr s' ⋆ bytesMem s.dimacs_buf dimBs' ⋆
          cecSubWorkMem s.sub_work (s.work_end.toNat - s.sub_work.toNat)
            (s'.kitten_ok != 0#32) s'.kissat_hdr s'.kitten_max_v.toNat ⋆ R) m' →
        (ok = true → s'.kitten_ok = 1#32 ∧ 0 < s'.kitten_max_v.toNat) →
        (ok = false → s'.kitten_ok = 0#32 ∧ s'.kitten_max_v = 0#32) →
        Q (ok, ()) m'

end LeanQbe.T.Examples.Cec.Spec.ConeSat
