/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.FastInterp.SlotAllocWfLemmas
import LeanQbe.T.FastInterp.SlotAllocLemmas
meta import LeanQbeTest.T.Common.AxiomAudit
meta import LeanQbe.T.CopyWiden
import LeanQbe.T.Native.Std3Guard

/-!
# FastInterp Slot Allocation Axiom Audit (`SlotAlloc.Axioms`)

Sharded from `FastInterpSlotAllocTest` (Section 5): single-line `#print axioms` audit
(`<= std3`, zero `meta import`) on every exported declaration in `SlotAllocWfLemmas` and
`SlotAllocLemmas`.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.FastInterp.SlotAlloc.Axioms

#assert_std3 LeanQbe.T.FastInterp.prefixSlotSize
#assert_std3 LeanQbe.T.FastInterp.slotAlloc_guard_false
#assert_std3 LeanQbe.T.FastInterp.saDescrRemap
#eval LeanQbeTest.T.Common.AxiomAudit.checkDeclsStd3 [
  ``LeanQbe.T.FastInterp.saDescrRemapTgt, ``LeanQbe.T.FastInterp.saDescrForEachUse,
  ``LeanQbe.T.FastInterp.saDescrIsDefSlot, ``LeanQbe.T.FastInterp.saDescrSuccs,
  ``LeanQbe.T.FastInterp.saDescrIsTerm, ``LeanQbe.T.FastInterp.saDescrExtra,
  ``LeanQbe.T.FastInterp.saDescrSlotWf, ``LeanQbe.T.FastInterp.saDescrCheckSuccMap,
  ``LeanQbe.T.FastInterp.sa_sem_remapSlots, ``LeanQbe.T.FastInterp.sa_sem_remapInstr,
  ``LeanQbe.T.FastInterp.sa_forEachUse_eq_descr, ``LeanQbe.T.FastInterp.sa_isDefSlot_eq_descr,
  ``LeanQbe.T.FastInterp.sa_instrSuccs_eq_descr, ``LeanQbe.T.FastInterp.sa_isTerm_eq_descr,
  ``LeanQbe.T.FastInterp.sa_checkExtra_eq_descr,
  ``LeanQbe.T.FastInterp.sa_checkSuccMap_eq_descr, ``LeanQbe.T.FastInterp.saDescrSlotWf_of_wf,
  ``LeanQbe.T.FastInterp.saDescrIsDefSlot_def1, ``LeanQbe.T.FastInterp.saDescrIsDefSlot_def2,
  ``LeanQbe.T.FastInterp.saDescrNoDef_props, ``LeanQbe.T.FastInterp.saDescrSuccs_fall,
  ``LeanQbe.T.FastInterp.saDescrSuccs_tgt, ``LeanQbe.T.FastInterp.sa_isCopyInstr_spec]

#assert_std3 LeanQbe.T.FastInterp.SlotFrameRel

#eval LeanQbeTest.T.Common.AxiomAudit.checkAllowedAxioms [
  ``LeanQbe.T.FastInterp.chosenCmap, ``LeanQbe.T.FastInterp.checkFnSlotAlloc_spec,
  ``LeanQbe.T.FastInterp.SlotAllocCtx.P', ``LeanQbe.T.FastInterp.SlotAllocCtx.builds_sz,
  ``LeanQbe.T.FastInterp.SlotAllocCtx.b, ``LeanQbe.T.FastInterp.SlotAllocCtx.slice,
  ``LeanQbe.T.FastInterp.SlotAllocCtx.liveIn, ``LeanQbe.T.FastInterp.SlotAllocCtx.cmap,
  ``LeanQbe.T.FastInterp.SlotAllocCtx.P'_fns_sz, ``LeanQbe.T.FastInterp.SlotAllocCtx.fn',
  ``LeanQbe.T.FastInterp.SlotAllocCtx.P'_fnNames, ``LeanQbe.T.FastInterp.SlotAllocCtx.fn'_info,
  ``LeanQbe.T.FastInterp.SlotAllocCtx.code_get, ``LeanQbe.T.FastInterp.SlotAllocCtx.alloc_ok,
  ``LeanQbe.T.FastInterp.SlotAllocCtx.liveRow_sz, ``LeanQbe.T.FastInterp.SlotAllocCtx.liveUse_at,
  ``LeanQbe.T.FastInterp.SlotAllocCtx.liveSucc_at,
  ``LeanQbe.T.FastInterp.SlotAllocCtx.cmap_ok_at,
  ``LeanQbe.T.FastInterp.SlotAllocCtx.tot_entry_lt32, ``LeanQbe.T.FastInterp.slotAlloc_wf,
  ``LeanQbe.T.FastInterp.slotAlloc_closed, ``LeanQbe.T.FastInterp.saDescrDef0?,
  ``LeanQbe.T.FastInterp.saDescrDef1?, ``LeanQbe.T.FastInterp.saDescrTgt?,
  ``LeanQbe.T.FastInterp.sa_instrTgt?_eq_descr, ``LeanQbe.T.FastInterp.StateRel_S,
  ``LeanQbe.T.FastInterp.checkFnSlotAlloc_sound, ``LeanQbe.T.FastInterp.slotAlloc_avm_sim,
  ``LeanQbe.T.FastInterp.slotAlloc_fn_spec, ``LeanQbe.T.FastInterp.slotAlloc_findFn,
  ``LeanQbe.T.FastInterp.slotAlloc_entryInfo, ``LeanQbe.T.FastInterp.slotAllocWith_entryInfo,
  ``LeanQbe.T.FastInterp.VerifiedProg.slotAlloc, ``LeanQbe.T.FastInterp.Verified6.slotAllocWith,
  ``LeanQbe.T.FastInterp.Verified6.slotAlloc]
end LeanQbeTest.T.FastInterp.SlotAlloc.Axioms
