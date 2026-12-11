/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.Runtime.Spec.RtState
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Lib.AllocCompat
public import LeanQbe.T.Logic.CanonicalEnv

/-!
# Canonical Upward-Only Specification Hub for `Rt` (`Runtime.Spec.Rt`)

Re-exports all `5` per-function R0 runtime contracts (`lcnf_alloc`, `lcnf_free_obj`,
`lcnf_dec_ref_cold`, `lcnf_mark_persistent`, `lcnf_clo_under`) and defines `specs`
(unified `noExit = false`, matching `rtC0R0SpecEntries`), `specs_nodup`, `specs_xfree`,
`mem_*`, and name-keyed `has_*` over `Γ.Sat specs` via `Env.Sat.has_of_noExit_false`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.LeanLCNF.Runtime.Spec.Rt

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.LeanLCNF.Runtime.Spec
open LeanQbe.T.LeanLCNF.Runtime.Spec.Lib

/-! ### `lcnf_alloc` -/

/-- Canonical progress-aware `lcnf_alloc(rt, sz) -> p` contract: 8-byte aligned allocator via
freelist, `large_free`, or bump arena, with lower bound `st.rem - bytes ≤ st'.rem` on the
remaining bump capacity (for multi-allocation callers). -/
@[expose] def lcnfAllocRemSpec : Spec [i64, i64] [i64] := fun (rt, sz, ()) m Q _ =>
  let bytes := align8 sz.toNat
  ∃ (st : RtC0State) (R : Mem 64 → Prop),
    sz.toNat ≤ 268435448 ∧ rtMinObjBytes ≤ bytes ∧ bytes < rtMaxObjBytes ∧
    (st.hasFree bytes ∨ bytes ≤ st.rem) ∧
    (rtC0Inv rt st ⋆ R) m ∧
    ∀ p st' m',
      p ≠ 0#64 → p.toNat % 8 = 0 →
      st'.PreservesMeta st → st'.rem ≤ st.rem → st.rem - bytes ≤ st'.rem →
      (rtC0Inv rt st' ⋆ region p bytes ⋆ R) m' → Q (p, ()) m'

theorem lcnfAllocRemSpec_xfree : Spec.XFree lcnfAllocRemSpec := by xfree

end LeanQbe.T.LeanLCNF.Runtime.Spec.Rt

namespace LeanQbe.T.LeanLCNF.Runtime.Spec.Lib

open LeanQbe.T
open LeanQbe.T.LeanLCNF.Runtime.Spec
open LeanQbe.T.LeanLCNF.Runtime.Spec.Rt

/-- Weakening from `lcnfAllocSpec` to the progress-aware `lcnfAllocRemSpec`. -/
theorem lcnfAllocSpec_to_rem {xs : Tup Val [i64, i64]} {m : Mem 64} {Q : Post [i64]}
    {X : XPost} (h : lcnfAllocSpec xs m Q X) : lcnfAllocRemSpec xs m Q X := by
  rcases xs with ⟨rt, sz, ⟨⟩⟩
  rcases h with ⟨st, R, h1, h2, h3, h4, hm, hk⟩
  exact ⟨st, R, h1, h2, h3, h4, hm, fun p st' m' hp0 hp8 hpr hle _ hm' =>
    hk p st' m' hp0 hp8 hpr hle hm'⟩

theorem lcnfAllocSpec_le_rem : lcnfAllocSpec.Le lcnfAllocRemSpec :=
  fun _ _ _ _ h => lcnfAllocSpec_to_rem h

end LeanQbe.T.LeanLCNF.Runtime.Spec.Lib

namespace LeanQbe.T.LeanLCNF.Runtime.Spec.Rt

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.LeanLCNF.Runtime.Spec
open LeanQbe.T.LeanLCNF.Runtime.Spec.Lib

/-! ### `lcnf_free_obj` -/

/-- `lcnf_free_obj(rt, o) -> ()`: shallowly frees cell `o` (no-op on tagged scalars). -/
@[expose] def lcnfFreeObjSpec : Spec [i64, i64] [] := fun (rt, o, ()) m Q _ =>
  if (o &&& 1#64) ≠ 0#64 then
    ∃ (st : RtC0State) (R : Mem 64 → Prop), (rtC0Inv rt st ⋆ R) m ∧ Q () m
  else
    ∃ (st : RtC0State) (hdr : BitVec 64) (bytes : Nat) (R : Mem 64 → Prop),
      o ≠ 0#64 ∧ o.toNat % 8 = 0 ∧
      rtMinObjBytes ≤ bytes ∧ bytes < rtMaxObjBytes ∧ bytes % 8 = 0 ∧
      (rtC0Inv rt st ⋆ freeObjLayout o bytes hdr ⋆ R) m ∧
      ∀ st' m', st'.PreservesMeta st → st'.rem = st.rem → st'.workBuf = st.workBuf →
        (rtC0Inv rt st' ⋆ R) m' → Q () m'

theorem lcnfFreeObjSpec_xfree : Spec.XFree lcnfFreeObjSpec := by xfree

/-! ### `lcnf_dec_ref_cold` -/

/-- `lcnf_dec_ref_cold(rt, o) -> ()`: iteratively frees exclusive `o` and cascades across
RC-sound closed heap `objs`. -/
@[expose] def lcnfDecRefColdSpec : Spec [i64, i64] [] := fun (rt, o, ()) m Q _ =>
  (o &&& 1#64) = 0#64 ∧
  ∃ (st : RtC0State) (objs : List LcnfObj) (R : Mem 64 → Prop),
    objs.length ≤ st.workCap ∧
    (rtC0Inv rt st ⋆ lcnfHeap objs ⋆ R) m ∧
    (∃ obj ∈ objs, obj.addr = o ∧ obj.rc = 1#32) ∧
    (∀ obj ∈ objs, obj.Wf) ∧ lcnfHeapClosed objs ∧ RcSound o objs ∧
    ∀ st' objs' m',
      st'.PreservesMeta st → st'.rem = st.rem →
      DecColdRel o objs objs' →
      (rtC0Inv rt st' ⋆ lcnfHeap objs' ⋆ R) m' → Q () m'

theorem lcnfDecRefColdSpec_xfree : Spec.XFree lcnfDecRefColdSpec := by xfree

/-! ### `lcnf_mark_persistent` -/

/-- `lcnf_mark_persistent(rt, o) -> ()`: marks `o` and all reachable heap objects persistent. -/
@[expose] def lcnfMarkPersistentSpec : Spec [i64, i64] [] := fun (rt, o, ()) m Q _ =>
  if (o &&& 1#64) ≠ 0#64 then
    ∃ (st : RtC0State) (R : Mem 64 → Prop), (rtC0Inv rt st ⋆ R) m ∧ Q () m
  else
    ∃ (st : RtC0State) (objs : List LcnfObj) (R : Mem 64 → Prop),
      objs.length ≤ st.workCap ∧
      (rtC0Inv rt st ⋆ lcnfHeap objs ⋆ R) m ∧
      (∃ obj ∈ objs, obj.addr = o) ∧
      (∀ obj ∈ objs, obj.Wf) ∧ lcnfHeapClosed objs ∧
      ∀ st' objs' m',
        st'.PreservesMeta st → st'.rem = st.rem →
        MarkPersistRel o objs objs' →
        (rtC0Inv rt st' ⋆ lcnfHeap objs' ⋆ R) m' → Q () m'

theorem lcnfMarkPersistentSpec_xfree : Spec.XFree lcnfMarkPersistentSpec := by xfree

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

theorem lcnfCloUnderSpec_xfree : Spec.XFree lcnfCloUnderSpec := by xfree

/-! ### `Rt` Spec Table & Lemmas -/

/-- Canonical `5`-row unified `SpecEntry` table for `rtR0Mod` (`noExit = false`, progress-aware
`lcnfAllocRemSpec`). -/
@[expose] def specs : List SpecEntry :=
  [ ⟨"lcnf_alloc", [i64, i64], [i64], lcnfAllocRemSpec, false⟩
  , ⟨"lcnf_free_obj", [i64, i64], [], lcnfFreeObjSpec, false⟩
  , ⟨"lcnf_dec_ref_cold", [i64, i64], [], lcnfDecRefColdSpec, false⟩
  , ⟨"lcnf_mark_persistent", [i64, i64], [], lcnfMarkPersistentSpec, false⟩
  , ⟨"lcnf_clo_under", [i64, i64, i64], [i64], lcnfCloUnderSpec, false⟩ ]

theorem specs_nodup : (specs.map SpecEntry.name).Nodup := by decide

theorem specs_noExit_false : specs.all (fun e => !e.noExit) = true := rfl

theorem specs_xfree : ∀ e ∈ specs, Spec.XFree e.spec := by
  intro e he
  simp only [specs, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl
  · exact lcnfAllocRemSpec_xfree
  · exact lcnfFreeObjSpec_xfree
  · exact lcnfDecRefColdSpec_xfree
  · exact lcnfMarkPersistentSpec_xfree
  · exact lcnfCloUnderSpec_xfree

theorem mem_lcnf_alloc :
    ⟨"lcnf_alloc", [i64, i64], [i64], lcnfAllocRemSpec, false⟩ ∈ specs :=
  List.mem_cons_self

theorem mem_lcnf_free_obj :
    ⟨"lcnf_free_obj", [i64, i64], [], lcnfFreeObjSpec, false⟩ ∈ specs :=
  .tail _ List.mem_cons_self

theorem mem_lcnf_dec_ref_cold :
    ⟨"lcnf_dec_ref_cold", [i64, i64], [], lcnfDecRefColdSpec, false⟩ ∈ specs :=
  .tail _ (.tail _ List.mem_cons_self)

theorem mem_lcnf_mark_persistent :
    ⟨"lcnf_mark_persistent", [i64, i64], [], lcnfMarkPersistentSpec, false⟩ ∈ specs :=
  .tail _ (.tail _ (.tail _ List.mem_cons_self))

theorem mem_lcnf_clo_under :
    ⟨"lcnf_clo_under", [i64, i64, i64], [i64], lcnfCloUnderSpec, false⟩ ∈ specs :=
  .tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self)))

theorem has_lcnf_alloc {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "lcnf_alloc" lcnfAllocRemSpec :=
  Env.Sat.has_of_noExit_false h mem_lcnf_alloc rfl

theorem has_lcnf_alloc_basic {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "lcnf_alloc" lcnfAllocSpec :=
  (has_lcnf_alloc h).of_le lcnfAllocSpec_le_rem

theorem has_lcnf_free_obj {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "lcnf_free_obj" lcnfFreeObjSpec :=
  Env.Sat.has_of_noExit_false h mem_lcnf_free_obj rfl

theorem has_lcnf_dec_ref_cold {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "lcnf_dec_ref_cold" lcnfDecRefColdSpec :=
  Env.Sat.has_of_noExit_false h mem_lcnf_dec_ref_cold rfl

theorem has_lcnf_mark_persistent {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "lcnf_mark_persistent" lcnfMarkPersistentSpec :=
  Env.Sat.has_of_noExit_false h mem_lcnf_mark_persistent rfl

theorem has_lcnf_clo_under {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "lcnf_clo_under" lcnfCloUnderSpec :=
  Env.Sat.has_of_noExit_false h mem_lcnf_clo_under rfl

end LeanQbe.T.LeanLCNF.Runtime.Spec.Rt

end
