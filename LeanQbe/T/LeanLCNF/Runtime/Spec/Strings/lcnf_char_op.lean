/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.Runtime.Spec.Strings.Base

/-!
# Specification of `lcnf_char_op` (`Runtime.Spec.Strings.lcnf_char_op`)
-/

set_option autoImplicit false

namespace LeanQbe.T.LeanLCNF.Runtime.Spec.Strings

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.LeanLCNF.Runtime.Spec
open LeanQbe.T.LeanLCNF.Runtime.Spec.Containers

@[expose] public def lcnfCharOpSpec : Spec [i64, i64, i64] [i64] := fun (rt, op, arg, ()) m Q X =>
  if op = 0#64 ∨ op = 1#64 then Q (charOpVal op arg, ()) m
  else X "lcnf_panic" [i64, i64] (rt, 1#64, ()) m

end LeanQbe.T.LeanLCNF.Runtime.Spec.Strings
