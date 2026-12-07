/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.FastInterp.SlotAllocWfLemmas
import LeanQbe.T.FastInterp.SlotAllocLemmas

/-!
# FastInterp Slot Allocation Axiom Audit (`SlotAlloc.Axioms`)

Sharded from `FastInterpSlotAllocTest` (Section 5): single-line `#print axioms` audit
(`<= std3`, zero `meta import`) on every exported declaration in `SlotAllocWfLemmas` and
`SlotAllocLemmas`.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.FastInterp.SlotAlloc.Axioms

#print axioms LeanQbe.T.FastInterp.chosenCmap
#print axioms LeanQbe.T.FastInterp.prefixSlotSize
#print axioms LeanQbe.T.FastInterp.checkFnSlotAlloc_spec
#print axioms LeanQbe.T.FastInterp.slotAlloc_guard_false
#print axioms LeanQbe.T.FastInterp.SlotAllocCtx.P'
#print axioms LeanQbe.T.FastInterp.SlotAllocCtx.builds_sz
#print axioms LeanQbe.T.FastInterp.SlotAllocCtx.b
#print axioms LeanQbe.T.FastInterp.SlotAllocCtx.slice
#print axioms LeanQbe.T.FastInterp.SlotAllocCtx.liveIn
#print axioms LeanQbe.T.FastInterp.SlotAllocCtx.cmap
#print axioms LeanQbe.T.FastInterp.SlotAllocCtx.P'_fns_sz
#print axioms LeanQbe.T.FastInterp.SlotAllocCtx.fn'
#print axioms LeanQbe.T.FastInterp.SlotAllocCtx.P'_fnNames
#print axioms LeanQbe.T.FastInterp.SlotAllocCtx.fn'_info
#print axioms LeanQbe.T.FastInterp.SlotAllocCtx.code_get
#print axioms LeanQbe.T.FastInterp.SlotAllocCtx.alloc_ok
#print axioms LeanQbe.T.FastInterp.SlotAllocCtx.liveRow_sz
#print axioms LeanQbe.T.FastInterp.SlotAllocCtx.liveUse_at
#print axioms LeanQbe.T.FastInterp.SlotAllocCtx.liveSucc_at
#print axioms LeanQbe.T.FastInterp.SlotAllocCtx.cmap_ok_at
#print axioms LeanQbe.T.FastInterp.SlotAllocCtx.tot_entry_lt32
#print axioms LeanQbe.T.FastInterp.slotAlloc_wf
#print axioms LeanQbe.T.FastInterp.slotAlloc_closed
#print axioms LeanQbe.T.FastInterp.saDescrRemap
#print axioms LeanQbe.T.FastInterp.saDescrRemapTgt
#print axioms LeanQbe.T.FastInterp.saDescrForEachUse
#print axioms LeanQbe.T.FastInterp.saDescrDef0?
#print axioms LeanQbe.T.FastInterp.saDescrDef1?
#print axioms LeanQbe.T.FastInterp.saDescrIsDefSlot
#print axioms LeanQbe.T.FastInterp.saDescrSuccs
#print axioms LeanQbe.T.FastInterp.saDescrIsTerm
#print axioms LeanQbe.T.FastInterp.saDescrTgt?
#print axioms LeanQbe.T.FastInterp.saDescrExtra
#print axioms LeanQbe.T.FastInterp.saDescrSlotWf
#print axioms LeanQbe.T.FastInterp.saDescrCheckSuccMap
#print axioms LeanQbe.T.FastInterp.sa_sem_remapSlots
#print axioms LeanQbe.T.FastInterp.sa_sem_remapInstr
#print axioms LeanQbe.T.FastInterp.sa_forEachUse_eq_descr
#print axioms LeanQbe.T.FastInterp.sa_isDefSlot_eq_descr
#print axioms LeanQbe.T.FastInterp.sa_instrSuccs_eq_descr
#print axioms LeanQbe.T.FastInterp.sa_isTerm_eq_descr
#print axioms LeanQbe.T.FastInterp.sa_instrTgt?_eq_descr
#print axioms LeanQbe.T.FastInterp.sa_checkExtra_eq_descr
#print axioms LeanQbe.T.FastInterp.sa_checkSuccMap_eq_descr
#print axioms LeanQbe.T.FastInterp.saDescrSlotWf_of_wf
#print axioms LeanQbe.T.FastInterp.saDescrIsDefSlot_def1
#print axioms LeanQbe.T.FastInterp.saDescrIsDefSlot_def2
#print axioms LeanQbe.T.FastInterp.saDescrNoDef_props
#print axioms LeanQbe.T.FastInterp.saDescrSuccs_fall
#print axioms LeanQbe.T.FastInterp.saDescrSuccs_tgt
#print axioms LeanQbe.T.FastInterp.sa_isCopyInstr_spec

#print axioms LeanQbe.T.FastInterp.SlotFrameRel
#print axioms LeanQbe.T.FastInterp.StateRel_S
#print axioms LeanQbe.T.FastInterp.checkFnSlotAlloc_sound
#print axioms LeanQbe.T.FastInterp.slotAlloc_avm_sim
#print axioms LeanQbe.T.FastInterp.slotAlloc_fn_spec
#print axioms LeanQbe.T.FastInterp.slotAlloc_findFn
#print axioms LeanQbe.T.FastInterp.slotAlloc_entryInfo
#print axioms LeanQbe.T.FastInterp.slotAllocWith_entryInfo
#print axioms LeanQbe.T.FastInterp.VerifiedProg.slotAlloc
#print axioms LeanQbe.T.FastInterp.Verified6.slotAllocWith
#print axioms LeanQbe.T.FastInterp.Verified6.slotAlloc

end LeanQbeTest.T.FastInterp.SlotAlloc.Axioms
