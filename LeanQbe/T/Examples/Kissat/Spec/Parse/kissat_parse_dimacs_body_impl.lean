/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Parse.Base

/-!
# Specification of `kissat_parse_dimacs_body_impl` (`Spec.Parse.kissat_parse_dimacs_body_impl`)

Small-footprint `ParseM6Mem` contract (`26` arrays + M6 extension, `0` `Proof.*` imports,
`0` theorems).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Parse

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec

/-- Small-footprint M6 contract for `kissat_parse_dimacs_body_impl(h, cnf_end)`. -/
@[expose] def parseDimacsBodyImplSpec : Spec [i64, i64] [i64] :=
  fun (hp, cend, ()) m Q _ =>
    ∃ (cnf_ptr : BitVec 64) (cnfBytes : List UInt8) (i0 : Nat)
      (h : FullHdr) (ext : List (BitVec 64)) (vs : ArrVals) (R : Mem 64 → Prop),
      ParseBodyPre hp cend cnf_ptr cnfBytes i0 h ext vs ∧
      (bytes cnf_ptr cnfBytes ⋆ ParseM6Mem hp h ext vs ⋆ R) m ∧
      ∀ r h' ext' vs' m',
        ParseBodyPost hp cnfBytes i0 h vs r h' ext' vs' →
        (bytes cnf_ptr cnfBytes ⋆ ParseM6Mem hp h' ext' vs' ⋆ R) m' →
        Q (r, ()) m'

end LeanQbe.T.Examples.Kissat.Spec.Parse
