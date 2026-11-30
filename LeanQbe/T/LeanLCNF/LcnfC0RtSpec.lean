/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.LcnfC0Rt
public import LeanQbe.T.Logic.C0Step
public import LeanQbe.T.Logic.SlabChain
public import LeanQbe.T.LeanLCNF.Runtime.Spec.RtState
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Rt
public import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.RtState

/-!
# Legacy Compatibility Shell for `LcnfC0RtSpec`

Re-exports `Runtime.Spec.RtState`, `Runtime.Spec.Rt`, `Runtime.Spec.Lib.AllocCompat`, and
`Runtime.Proofs.Lib.RtState`, plus the legacy closed `rtC0SpecEntries` / `rtC0Env` table
(`noExit := true`) and `rtC0Env_*` lookups. Retired in Wave 3 (`L7`).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.LeanLCNF

open LeanQbe.T

export LeanQbe.T.LeanLCNF.Runtime.Spec (
  rtMinObjBytes rtMaxObjBytes rtNumClasses arrayTag sarrayTag stringTag mpzTag
  listHeadPtr smallFreeNode smallFreeList smallPoolSlot smallPoolsAt smallPoolsExcl
  largeSegNext largeFreeNode largeSeg largeFreeList
  rtC0Inv initRtC0State lcnfObjMem lcnfHeap lcnfHeapClosed nonPersistRefs RcSound
  freeObjLayout NonPersistReach freedObjs DecColdRel MarkPersistRel CloUnderIncRel)

namespace NonPersistReach
export LeanQbe.T.LeanLCNF.Runtime.Spec.NonPersistReach (refl step)
end NonPersistReach

namespace smallFreeList
export LeanQbe.T.LeanLCNF.Runtime.Spec.smallFreeList (eq_1 eq_2 eq_def)
end smallFreeList

namespace largeSeg
export LeanQbe.T.LeanLCNF.Runtime.Spec.largeSeg (eq_1 eq_2 eq_def)
end largeSeg

namespace lcnfHeap
export LeanQbe.T.LeanLCNF.Runtime.Spec.lcnfHeap (eq_1 eq_2 eq_def _f)
end lcnfHeap

namespace smallPoolsAt
theorem eq_1 (freeList : List (BitVec 64)) (pools : Nat → List (BitVec 64)) :
    smallPoolsAt freeList pools 0 = Std.ExtHashMap.emp :=
  LeanQbe.T.LeanLCNF.Runtime.Spec.smallPoolsAt.eq_1 freeList pools
theorem eq_2 (freeList : List (BitVec 64)) (pools : Nat → List (BitVec 64)) (n : Nat) :
    smallPoolsAt freeList pools n.succ =
      smallPoolsAt freeList pools n ⋆ smallPoolSlot n (freeList.getD n 0#64) (pools n) :=
  LeanQbe.T.LeanLCNF.Runtime.Spec.smallPoolsAt.eq_2 freeList pools n
end smallPoolsAt

export LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib (
  cell64_to_region region_to_cell64 smallFreeNode_to_region region_to_smallFreeNode
  smallPoolsExcl_eq_self smallPoolsAt_split smallPoolsExcl_update
  largeFreeNode_to_region largeSeg_hd_eq_next largeSeg_append largeSeg_split_snoc
  rtC0Inv_init_satisfiable rtC0Slab_to_region
  lcnfHeap_append lcnfHeap_focus lcnfHeap_set lcnfHeap_eraseIdx
  lcnfObjMem_to_freeObjLayout)

export LeanQbe.T.LeanLCNF.Runtime.Spec.Lib (
  lcnfAllocSpec lcnfAllocSpec_xfree lcnfAllocSpec_to_rem lcnfAllocSpec_le_rem)

export LeanQbe.T.LeanLCNF.Runtime.Spec.Rt (
  lcnfAllocRemSpec lcnfAllocRemSpec_xfree
  lcnfFreeObjSpec lcnfFreeObjSpec_xfree
  lcnfDecRefColdSpec lcnfDecRefColdSpec_xfree
  lcnfMarkPersistentSpec lcnfMarkPersistentSpec_xfree
  lcnfCloUnderSpec lcnfCloUnderSpec_xfree)

/-- Legacy specification table and closed `Env` for `rtR0Mod` (`noExit = true`). -/
@[expose] def rtC0SpecEntries : List SpecEntry :=
  [ SpecEntry.ofFn lcnf_alloc lcnfAllocSpec true,
    SpecEntry.ofFn lcnf_free_obj lcnfFreeObjSpec true,
    SpecEntry.ofFn lcnf_dec_ref_cold lcnfDecRefColdSpec true,
    SpecEntry.ofFn lcnf_mark_persistent lcnfMarkPersistentSpec true,
    SpecEntry.ofFn lcnf_clo_under lcnfCloUnderSpec true ]

theorem rtC0SpecEntries_nodup : (rtC0SpecEntries.map SpecEntry.name).Nodup := by decide

@[expose] def rtC0Env : Env := Env.ofTable rtC0SpecEntries

theorem rtC0Env_alloc (xs : Tup Val [i64, i64]) (m : Mem 64) (Q : Post [i64]) (X : XPost)
    (h : lcnfAllocSpec xs m Q X) : rtC0Env "lcnf_alloc" [i64, i64] [i64] xs m Q X :=
  Env.ofTable_of_mem (tbl := rtC0SpecEntries) (e := SpecEntry.ofFn lcnf_alloc lcnfAllocSpec true)
    (by simp [rtC0SpecEntries]) rtC0SpecEntries_nodup h

theorem rtC0Env_free_obj (xs : Tup Val [i64, i64]) (m : Mem 64) (Q : Post []) (X : XPost)
    (h : lcnfFreeObjSpec xs m Q X) : rtC0Env "lcnf_free_obj" [i64, i64] [] xs m Q X :=
  Env.ofTable_of_mem (tbl := rtC0SpecEntries)
    (e := SpecEntry.ofFn lcnf_free_obj lcnfFreeObjSpec true)
    (by simp [rtC0SpecEntries]) rtC0SpecEntries_nodup h

theorem rtC0Env_dec_ref_cold (xs : Tup Val [i64, i64]) (m : Mem 64) (Q : Post []) (X : XPost)
    (h : lcnfDecRefColdSpec xs m Q X) :
    rtC0Env "lcnf_dec_ref_cold" [i64, i64] [] xs m Q X :=
  Env.ofTable_of_mem (tbl := rtC0SpecEntries)
    (e := SpecEntry.ofFn lcnf_dec_ref_cold lcnfDecRefColdSpec true)
    (by simp [rtC0SpecEntries]) rtC0SpecEntries_nodup h

theorem rtC0Env_mark_persistent (xs : Tup Val [i64, i64]) (m : Mem 64) (Q : Post []) (X : XPost)
    (h : lcnfMarkPersistentSpec xs m Q X) :
    rtC0Env "lcnf_mark_persistent" [i64, i64] [] xs m Q X :=
  Env.ofTable_of_mem (tbl := rtC0SpecEntries)
    (e := SpecEntry.ofFn lcnf_mark_persistent lcnfMarkPersistentSpec true)
    (by simp [rtC0SpecEntries]) rtC0SpecEntries_nodup h

theorem rtC0Env_clo_under (xs : Tup Val [i64, i64, i64]) (m : Mem 64) (Q : Post [i64]) (X : XPost)
    (h : lcnfCloUnderSpec xs m Q X) :
    rtC0Env "lcnf_clo_under" [i64, i64, i64] [i64] xs m Q X :=
  Env.ofTable_of_mem (tbl := rtC0SpecEntries)
    (e := SpecEntry.ofFn lcnf_clo_under lcnfCloUnderSpec true)
    (by simp [rtC0SpecEntries]) rtC0SpecEntries_nodup h

end LeanQbe.T.LeanLCNF

end
