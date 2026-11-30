/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LratBytes.Spec.Prog.Base
public import LeanQbe.T.Logic.CanonicalEnv

/-!
# Spec for `lrat_check_bytes` (`LratBytes.Spec.Prog.lrat_check_bytes`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.LratBytes

open Std.ExtHashMap
open LeanQbe.T

/-- Exact contract for `lrat_check_bytes` (`cnf`, `prf`, `work` buffers). -/
@[expose] def lratCheckBytesExactSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun args m Q _ =>
    ∃ (cnf_ptr prf_ptr work_ptr : BitVec 64) (cnfBytes prfBytes : List UInt8) (work_len : Nat)
      (R_mem : Mem 64 → Prop),
      args = (cnf_ptr, BitVec.ofNat 64 cnfBytes.length,
              prf_ptr, BitVec.ofNat 64 prfBytes.length,
              work_ptr, BitVec.ofNat 64 work_len, ()) ∧
      cnf_ptr.toNat + cnfBytes.length < 2 ^ 64 ∧
      prf_ptr.toNat + prfBytes.length < 2 ^ 64 ∧
      work_ptr.toNat + work_len < 2 ^ 64 ∧
      ((Eq (cnfBytes.At cnf_ptr) ⋆ Eq (prfBytes.At prf_ptr) ⋆ region work_ptr work_len) ⋆ R_mem) m ∧
      ∀ (r : BitVec 64) (m' : Mem 64),
        r = (if runLratCheckBytes cnfBytes prfBytes work_len then 1 else 0) →
        ((Eq (cnfBytes.At cnf_ptr) ⋆ Eq (prfBytes.At prf_ptr) ⋆
          region work_ptr work_len) ⋆ R_mem) m' →
        Q (r, ()) m'

theorem lratCheckBytesExactSpec_xfree : lratCheckBytesExactSpec.XFree := by xfree

end LeanQbe.T.Examples.LratBytes

end
