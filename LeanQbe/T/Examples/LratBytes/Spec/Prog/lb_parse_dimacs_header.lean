/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LratBytes.Spec.Prog.Base
public import LeanQbe.T.Logic.CanonicalEnv

/-!
# Spec for `lb_parse_dimacs_header` (`LratBytes.Spec.Prog.lb_parse_dimacs_header`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.LratBytes

open Std.ExtHashMap
open LeanQbe.Bedrock2.Test
open LeanQbe.T

/-- Exact contract for `lb_parse_dimacs_header(cnf_ptr, cnf_end, hdr)`. -/
@[expose] def lbParseDimacsHeaderSpec : Spec [i64, i64, i64] [i64] := fun args m Q _ =>
  ∃ (cnf_ptr hdr : BitVec 64) (cnfBytes : List UInt8) (R : Mem 64 → Prop),
    args = (cnf_ptr, cnf_ptr + BitVec.ofNat 64 cnfBytes.length, hdr, ()) ∧
    cnf_ptr.toNat + cnfBytes.length < 2 ^ 64 ∧
    hdr.toNat + 80 < 2 ^ 64 ∧
    (Eq (cnfBytes.At cnf_ptr) ⋆ region hdr 80 ⋆ R) m ∧
    ∀ (r : BitVec 64) (m' : Mem 64),
      (match parseHeader cnfBytes with
       | none =>
         r = 0 ∧ (Eq (cnfBytes.At cnf_ptr) ⋆ region hdr 80 ⋆ R) m'
       | some (mv, nc, rest) =>
         r = 1 ∧ mv < dimacsBound ∧ nc < dimacsBound ∧
         rest = cnfBytes.drop (cnfBytes.length - rest.length) ∧
         rest.length ≤ cnfBytes.length ∧
         ∃ w2 w3 w4 w5 w6 w7 w8 : BitVec 64,
           (Eq (cnfBytes.At cnf_ptr) ⋆
             word8Array hdr
               [BitVec.ofNat 64 mv, BitVec.ofNat 64 nc, w2, w3, w4, w5, w6, w7, w8,
                cnf_ptr + BitVec.ofNat 64 (cnfBytes.length - rest.length)] ⋆ R) m') →
      Q (r, ()) m'

theorem lbParseDimacsHeaderSpec_xfree : lbParseDimacsHeaderSpec.XFree := by xfree

end LeanQbe.T.Examples.LratBytes

end
