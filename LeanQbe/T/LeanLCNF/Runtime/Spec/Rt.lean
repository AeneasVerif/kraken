/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.Runtime.Spec.Core
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Lib.AllocCompat
public import LeanQbe.T.Logic.CanonicalEnv

/-!
# Canonical Upward-Only Specification Hub for `Rt` (`Runtime.Spec.Rt`)

Defines `lcnfCloUnderSpec` and the unified `5`-row `specs` table (`noExit = false`) combining the
four shared R0 contracts from `Runtime.Spec.Core` with `lcnfCloUnderSpec`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.LeanLCNF.Runtime.Spec.Rt

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.LeanLCNF.Runtime.Spec

/-! ### `lcnf_clo_under` -/

/-- `lcnf_clo_under(rt, f, k) -> c`: allocates extended closure and copies/updates captures. -/
@[expose] def lcnfCloUnderSpec : Spec [i64, i64, i64] [i64] := fun (rt, f, k, ()) m Q _ =>
  ∃ (st : RtC0State) (fc : LcnfObj) (objs : List LcnfObj) (R : Mem 64 → Prop),
    let nfix := fc.fields.length
    let sz := 24 + 8 * (nfix + k.toNat)
    fc.addr = f ∧ fc.tag = closureTag ∧ fc.Wf ∧
    (∀ obj ∈ objs, obj.Wf) ∧ lcnfHeapClosed objs ∧
    (∀ p ∈ fc.fields, (p &&& 1#64) = 0#64 → ∃ obj ∈ objs, obj.addr = p) ∧
    (∀ obj ∈ objs, 0 < obj.rc.toInt →
      obj.rc.toInt + (fc.fields.count obj.addr : Int) < 2147483648) ∧
    0 < k.toNat ∧ k.toNat ≤ 8188 ∧ nfix + k.toNat ≤ 8188 ∧
    rtMinObjBytes ≤ sz ∧ sz < 65536 ∧ (st.hasFree sz ∨ sz ≤ st.rem) ∧
    (rtC0Inv rt st ⋆ lcnfObjMem fc ⋆ lcnfHeap objs ⋆ R) m ∧
    ∀ c st' objs' m',
      let cHdr :=
        (1#64 : BitVec 64) ||| (BitVec.ofNat 64 sz <<< 32) |||
        (BitVec.ofNat 64 closureTag <<< 56)
      let cMeta := cloMetaWord fc.arity (nfix + k.toNat)
      c ≠ 0#64 → c.toNat % 8 = 0 →
      st'.PreservesMeta st → st'.rem ≤ st.rem →
      (if fc.rc = 1#32 then objs' = objs else CloUnderIncRel fc.fields objs objs') →
      (rtC0Inv rt st' ⋆ cell64 c cHdr ⋆ cell64 (c + 8#64) fc.funId ⋆
        cell64 (c + 16#64) cMeta ⋆ array64 (c + 24#64) fc.fields ⋆
        region (c + BitVec.ofNat 64 (24 + 8 * nfix)) (8 * k.toNat) ⋆
        (if fc.rc = 1#32 then emp else
          let rc' := fc.rc - if fc.rc = 0#32 then 0#32 else 1#32
          lcnfObjMem (fc.withRc rc')) ⋆
        lcnfHeap objs' ⋆ R) m' →
      Q (c, ()) m'

/-! ### `Rt` Spec Table -/

/-- Canonical `5`-row unified `SpecEntry` table for `rtR0Mod` (`noExit = false`, progress-aware
`lcnfAllocRemSpec`). -/
@[expose] def specs : List SpecEntry :=
  [ ⟨"lcnf_alloc", [i64, i64], [i64], lcnfAllocRemSpec, false⟩
  , ⟨"lcnf_free_obj", [i64, i64], [], lcnfFreeObjSpec, false⟩
  , ⟨"lcnf_dec_ref_cold", [i64, i64], [], lcnfDecRefColdSpec, false⟩
  , ⟨"lcnf_mark_persistent", [i64, i64], [], lcnfMarkPersistentSpec, false⟩
  , ⟨"lcnf_clo_under", [i64, i64, i64], [i64], lcnfCloUnderSpec, false⟩ ]

end LeanQbe.T.LeanLCNF.Runtime.Spec.Rt

end
