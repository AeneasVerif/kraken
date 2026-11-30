/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.Runtime.Spec.Strings.Base

/-!
# Specification of `lcnf_string_cmp_op` (`Runtime.Spec.Strings.lcnf_string_cmp_op`)
-/

set_option autoImplicit false

namespace LeanQbe.T.LeanLCNF.Runtime.Spec.Strings

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.LeanLCNF.Runtime.Spec
open LeanQbe.T.LeanLCNF.Runtime.Spec.Containers

@[expose] public def lcnfStringCmpOpSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (rt, op, s1, s2, ()) m Q X =>
    if op = 0#64 ∨ op = 1#64 ∨ op = 2#64 then
      if s1 = s2 then Q (strCmpOpVal op [] [], ()) m
      else
        ∃ (s1Obj s2Obj : LcnfObj) (R : Mem 64 → Prop),
          s1Obj.addr = s1 ∧ StrCanon s1Obj ∧ s2Obj.addr = s2 ∧ StrCanon s2Obj ∧
          (lcnfObjMem s1Obj ⋆ lcnfObjMem s2Obj ⋆ R) m ∧
          Q (strCmpOpVal op (strPayload s1Obj) (strPayload s2Obj), ()) m
    else X "lcnf_panic" [i64, i64] (rt, 1#64, ()) m

end LeanQbe.T.LeanLCNF.Runtime.Spec.Strings
