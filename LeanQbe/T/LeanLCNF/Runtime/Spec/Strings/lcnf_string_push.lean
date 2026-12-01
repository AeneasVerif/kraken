/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.Runtime.Spec.Strings.Base

/-!
# Specification of `lcnf_string_push` (`Runtime.Spec.Strings.lcnf_string_push`)
-/

set_option autoImplicit false

namespace LeanQbe.T.LeanLCNF.Runtime.Spec.Strings

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.LeanLCNF.Runtime.Spec
open LeanQbe.T.LeanLCNF.Runtime.Spec.Containers

@[expose] public def lcnfStringPushSpec : Spec [i64, i64, i64] [i64] := fun (rt, s, c, ()) m Q X =>
  ∃ (st : RtC0State) (sObj : LcnfObj) (R : Mem 64 → Prop),
    sObj.addr = s ∧ StrCanon sObj ∧
    (rtC0Inv rt st ⋆ lcnfObjMem sObj ⋆ R) m ∧
    let cp := (c &&& 0xffffffff#64).toNat
    let bs := strPayload sObj ++ utf8EncodeBytes cp
    let newSz := bs.length
    if strMaxCap ≤ newSz then
      X "lcnf_panic" [i64, i64] (rt, panicCapCode, ()) m
    else
      let inPlace := sObj.rc = 1#32 ∧ newSz + 1 ≤ sObj.cap
      let newCap := if inPlace then sObj.cap else strGrowCap sObj.rc sObj.cap (newSz + 1)
      let reqBytes := strAllocBytes newCap
      (¬ inPlace → (st.hasFree reqBytes ∨ reqBytes ≤ st.rem) ∧
        (sObj.rc = 1#32 → 1 ≤ st.workCap)) ∧
      ∀ r st' m',
        r ≠ 0#64 → r.toNat % 8 = 0 → st'.PreservesMeta st → st'.rem ≤ st.rem →
        (inPlace → r = s ∧ st' = st) →
        let rObj := mkStrObj r 1#32 newCap bs ((sObj.strLen + 1) % 2 ^ 64)
        let oldKeep :=
          if sObj.rc = 1#32 then emp else lcnfObjMem (sObj.withRc (decNonExclRc sObj.rc))
        StrCanon rObj →
        (rtC0Inv rt st' ⋆ lcnfObjMem rObj ⋆ oldKeep ⋆ R) m' → Q (r, ()) m'

end LeanQbe.T.LeanLCNF.Runtime.Spec.Strings
