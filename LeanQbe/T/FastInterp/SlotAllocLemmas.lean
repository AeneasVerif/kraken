/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.FastInterp.SlotAllocWfLemmas
public import LeanQbe.T.FastInterp.Entry
public import LeanQbe.T.FastInterp.SlotAllocCopyPropLemmas
public import LeanQbe.T.FastInterp.SlotAllocSpecLemmas
import LeanQbe.T.FastInterp.FuseLiveLemmas
import LeanQbe.T.Logic.FrameCalc.FcFields
meta import LeanQbe.T.Logic.FrameCalc.FcFields

/-!
# Soundness Proofs for Bytecode Slot Allocation (`LeanQbe.T.FastInterp.SlotAllocLemmas`)

Total-correctness soundness (`<= std3`, zero `sorry`) for `FastInterp.slotAlloc`:
* Re-exports `slotAlloc_wf`, `slotAlloc_closed` (via `SlotAllocWfLemmas`).
* `checkFnSlotAlloc_sound`: lockstep / stutter simulation relating `AVM.step` on `P` and
  `slotAlloc P` on live slots (`∀ v ∈ liveIn[pc], frame'[cmap[pc][v]] = frame[v]`),
  skipping eliminated identity `.mov`/`.zext` instructions with `0` steps on `slotAlloc P`.
* `slotAlloc_avm_sim`, `slotAlloc_fn_spec`, `slotAlloc_findFn`, `slotAlloc_entryInfo`,
  `slotAllocWith_entryInfo`.
* `VerifiedProg.slotAlloc`, `Verified6.slotAllocWith`, and `Verified6.slotAlloc`.
-/

set_option autoImplicit false

namespace LeanQbe.T.FastInterp

open LeanQbe.T

/-! ## 1. Live-Slot Frame Relation (`SlotFrameRel`), Stack/State Invariants, and Helpers -/

/-- Live-slot frame simulation invariant: every live virtual slot `v` in `f` matches its
allocated physical slot `cmapRow[v]` in `f'`. -/
@[expose] public def SlotFrameRel (ns ns' : Nat) (row : Array Bool) (cmapRow : Array Slot)
    (f f' : List UInt64) : Prop :=
  f.length = ns ∧ f'.length = ns' ∧ row.size = ns ∧ cmapRow.size = ns ∧
    ∀ v, v < ns → row.getD v false = true →
      (cmapRow.getD v 0).toNat < ns' ∧ f.getD v 0 = f'.getD (cmapRow.getD v 0).toNat 0

fc_fields SlotFrameRel => f_len, f'_len, row_sz, cmap_sz, agree

/-! ## 2. Single-Step Simulation (`step_remap_sim`, `step_spec_sim`, `checkFnSlotAlloc_sound`) -/

private theorem step_kept_call {P : Prog} (ctx : SlotAllocCtx P) {s s'A : AVM.State}
    {idx : Nat} (hidx : idx < P.fns.size) {k j : Nat}
    {fnIdx : UInt32} {argBase retBase argB retB d0 d1 resB : Slot}
    {dfPre : Array Bool} {pcA : Array (Option UInt64)} {peA : Array (Option Slot)}
    (hk1 : k + 1 < (ctx.slice hidx).size)
    (hpm1 : (ctx.b hidx).pcMap.getD (k + 1) 0 = j + 1)
    (hs_pc : s.pc = P.fns[idx].entry.toNat + k)
    (hs'_pc : s'A.pc = (ctx.fn' hidx).entry.toNat + j)
    (hs_rc : s.retCount = P.fns[idx].retCount.toNat)
    (hs'_rc : s'A.retCount = P.fns[idx].retCount.toNat) (hmem : s.mem = s'A.mem)
    (hfr : CertFrameRel P.fns[idx].numSlots.toNat (ctx.fn' hidx).numSlots.toNat
      ((ctx.liveIn hidx).getD k #[]) ((ctx.cmap hidx).getD k #[])
      ((certAt ctx hidx).vConst.getD k #[]) dfPre pcA peA s.frame s'A.frame)
    (hstk : StackRel_S ctx s.retCount s.stk s'A.stk)
    (hdwf : saDescrSlotWf P.fns P.fns[idx] (.call fnIdx argBase retBase) = true)
    (hdwf' : saDescrSlotWf P.fns { P.fns[idx] with numSlots := (ctx.b hidx).newNumSlots }
      (.call fnIdx argB retB) = true)
    (huse : saDescrForEachUse P.fns P.fns[idx]
      (fun u => ((ctx.liveIn hidx).getD k #[]).getD u false)
      (.call fnIdx argBase retBase) = true)
    (hmat : saDescrForEachUse P.fns P.fns[idx] (fun u => !(dfPre.getD u false))
      (.call fnIdx argBase retBase) = true)
    (hextra : saDescrExtra P.fns P.fns[idx] ((ctx.cmap hidx).getD k #[]) d0 d1 argB resB
      (.call fnIdx argBase retBase) = true)
    (hsucc : checkCertSuccEdge P.fns P.fns[idx].numSlots.toNat (ctx.fn' hidx).numSlots.toNat
      (ctx.liveIn hidx) (ctx.cmap hidx) (certAt ctx hidx)
      (.call fnIdx argBase retBase) ((ctx.cmap hidx).getD k #[]) dfPre
      (nextOutVC P.fns ((certAt ctx hidx).vConst.getD k #[]) (.call fnIdx argBase retBase))
      (nextOutPhys P.fns pcA peA (.call fnIdx argB retB)).1
      (nextOutPhys P.fns pcA peA (.call fnIdx argB retB)).2
      false false d0 d1 retB (k + 1) = true)
    (hlback : ∀ v, v < P.fns[idx].numSlots.toNat →
      ((ctx.liveIn hidx).getD (k + 1) #[]).getD v false = true →
      saDescrIsDefSlot P.fns v (.call fnIdx argBase retBase) = false →
      ((ctx.liveIn hidx).getD k #[]).getD v false = true) :
    ∃ s₁ s₁', AVM.dstep P (.call fnIdx argBase retBase) s = .next s₁ ∧
      AVM.dstep ctx.P' (.call fnIdx argB retB) s'A = .next s₁' ∧ StateRel_S ctx s₁ s₁' := by
  have hns'_eq : (ctx.fn' hidx).numSlots.toNat = (ctx.b hidx).newNumSlots.toNat :=
    congrArg UInt16.toNat (ctx.fn'_info hidx).2.2.2.2.1
  cases hgetC : P.fns[fnIdx.toNat]? with
  | none => dsimp only [saDescrSlotWf] at hdwf; rw [hgetC] at hdwf; cases hdwf
  | some callee =>
    have hcal_lt : fnIdx.toNat < P.fns.size := by
      rcases Nat.lt_or_ge fnIdx.toNat P.fns.size with h | h
      · exact h
      · rw [Array.getElem?_eq_none h] at hgetC; cases hgetC
    have hcal_eq : P.fns[fnIdx.toNat]'hcal_lt = callee := by
      rw [Array.getElem?_eq_getElem hcal_lt] at hgetC; exact Option.some.inj hgetC
    have hgetC' : ctx.P'.fns[fnIdx.toNat]? = some (ctx.fn' hcal_lt) :=
      Array.getElem?_eq_getElem (ctx.P'_fns_sz ▸ hcal_lt)
    have har_eq : (ctx.fn' hcal_lt).arity = callee.arity :=
      hcal_eq ▸ (ctx.fn'_info hcal_lt).2.2.1
    have hrc_eq : (ctx.fn' hcal_lt).retCount = callee.retCount :=
      hcal_eq ▸ (ctx.fn'_info hcal_lt).2.2.2.1
    dsimp only [saDescrSlotWf, saDescrForEachUse, saDescrExtra] at hdwf hdwf' huse hmat hextra
    rw [hgetC] at hdwf hdwf' huse hmat hextra
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hdwf hdwf' huse hmat hextra
    have hmatF :
        rangeAll argBase.toNat callee.arity.toNat (fun u => !(dfPre.getD u false)) = true := hmat
    have hargs_eq := certFrameRel_readSlice hfr argBase.toNat argB.toNat callee.arity.toNat hdwf.1
      huse hmatF (checkSliceMap_spec hextra)
    have ⟨_, _, hclt⟩ := ctx.cmap_ok_at hidx hk1
    unfold checkCertSuccEdge at hsucc; rw [Bool.and_eq_true] at hsucc
    rcases hsucc with ⟨hreach_k1, hrest_k1⟩; dsimp only at hrest_k1
    simp only [Bool.and_eq_true, Bool.false_eq_true, ↓reduceIte] at hrest_k1
    rcases hrest_k1 with ⟨⟨⟨hvc_k1, hpc_k1⟩, hpe_k1⟩, hmap_k1⟩
    have ⟨hvs_k1, hds_k1, hps_k1, hpes_k1, hdf_k1, hpe_lt_k1, _⟩ :=
      cert_row_wf ctx hidx hk1 hreach_k1
    have hcal_init := certRel_at_entry ctx hcal_lt
      (AVM.readSlice s.frame argBase.toNat callee.arity.toNat)
    dsimp only [AVM.dstep]; rw [hgetC, hgetC']; dsimp only; rw [har_eq, hrc_eq, ← hargs_eq]
    refine ⟨_, _, rfl, rfl, fnIdx.toNat, hcal_lt, 0, hcal_init.1,
      by dsimp; rw [hcal_eq], by dsimp; rw [hcal_init.2.1, Nat.add_zero],
      by dsimp; rw [hcal_eq], by dsimp; rw [hcal_eq], hmem, hcal_init.2.2.1, ?_, ?_⟩
    · rw [← hcal_eq]; rw [← hcal_eq] at hcal_init; exact hcal_init.2.2.2
    · refine StackRel_S.cons hidx hk1 (by dsimp; omega) (by dsimp; rw [hpm1]; omega)
        hs_rc hs'_rc hdwf.2 (by dsimp; rw [hns'_eq]; exact hdwf'.2) hfr.f_len hfr.f'_len
        hreach_k1 hvs_k1 hds_k1 hps_k1 hpes_k1 hdf_k1 ?_ ?_ ?_ ?_ (hs_rc ▸ hstk)
      · intro v c hv hvc
        have h := (allBelow_iff _ _).mp hvc_k1 v hv
        simp only [hvc, beq_iff_eq] at h
        have hc' : (nextOutVC P.fns ((certAt ctx hidx).vConst.getD k #[])
            (.call fnIdx argBase retBase)).getD v none = some c := h
        dsimp only [nextOutVC] at hc'; rw [hgetC] at hc'
        have ⟨hout, h0⟩ := clearOptRange_get retBase.toNat callee.retCount.toNat _
          (hfr.vc_sz ▸ hv) hc'
        dsimp only; exact ⟨hout, hfr.vc_ok v hv c h0⟩
      · intro p c hp hpc
        have h := (allBelow_iff _ _).mp hpc_k1 p hp
        simp only [hpc, beq_iff_eq] at h
        have hc' :
            (nextOutPhys P.fns pcA peA (.call fnIdx argB retB)).1.getD p none = some c := h
        dsimp only [nextOutPhys] at hc'; rw [hgetC] at hc'
        have ⟨hout, h0⟩ := clearOptRange_get retB.toNat callee.retCount.toNat pcA
          (hfr.pc_sz ▸ hp) hc'
        dsimp only; exact ⟨hout, hfr.pc_ok p hp c h0⟩
      · intro p q hp hpe
        have h := (allBelow_iff _ _).mp hpe_k1 p hp
        simp only [hpe, beq_iff_eq] at h
        have he' :
            (nextOutPhys P.fns pcA peA (.call fnIdx argB retB)).2.getD p none = some q := h
        dsimp only [nextOutPhys] at he'; rw [hgetC] at he'
        have ⟨hpout, hqout, h0⟩ := peKillRange_get retB.toNat callee.retCount.toNat peA
          (hfr.pe_sz ▸ hp) he'
        dsimp only
        exact ⟨hpe_lt_k1 p hp q hpe, hpout, hqout, hfr.pe_ok p hp q h0⟩
      · intro v hv hl1 hnd1
        have hall := (allBelow_iff _ _).mp hmap_k1 v hv
        dsimp only [instrDef0?, instrDef1?] at hall
        rw [hgetC] at hall
        simp only [hl1, hnd1, Bool.not_true, Bool.false_or,
          Bool.false_eq_true, ↓reduceIte] at hall
        refine ⟨hclt v hv hl1, ?_⟩; dsimp only
        by_cases hin : retBase.toNat ≤ v ∧ v < retBase.toNat + callee.retCount.toNat
        · have hinB : inRange retBase.toNat callee.retCount.toNat v = true :=
            (inRange_iff _ _ _).mpr hin
          simp only [hinB, ↓reduceIte, beq_iff_eq] at hall
          simp only [hin]; exact hall
        · have hinF : inRange retBase.toNat callee.retCount.toNat v = false :=
            Bool.eq_false_iff.mpr (fun hb => hin ((inRange_iff _ _ _).mp hb))
          simp only [hinF, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq,
            Bool.not_eq_true'] at hall
          simp only [hin, ↓reduceIte]; rw [hall.1.2]
          refine ⟨?_, (hfr.agree v hv
            (hlback v hv hl1 (by dsimp only [saDescrIsDefSlot]; rw [hgetC]; exact hinF))
            hall.1.1).2⟩
          simp only [Bool.not_eq_true', decide_eq_false_iff_not]
          intro hb
          have hrbT := (inRange_iff retB.toNat callee.retCount.toNat _).mpr hb
          rw [hall.1.2, hrbT] at hall; cases hall.2

private theorem step_kept_callTable {P : Prog} (ctx : SlotAllocCtx P) {s s'A : AVM.State}
    {idx : Nat} (hidx : idx < P.fns.size) {k j : Nat}
    {tblIdx : UInt32} {idxSlot idx' argBase retBase argB retB d0 d1 resB : Slot}
    {arity retCount : UInt16}
    {dfPre : Array Bool} {pcA : Array (Option UInt64)} {peA : Array (Option Slot)}
    (hk1 : k + 1 < (ctx.slice hidx).size)
    (hpm1 : (ctx.b hidx).pcMap.getD (k + 1) 0 = j + 1)
    (hidx'_eq : idx' = ((ctx.cmap hidx).getD k #[]).getD idxSlot.toNat 0)
    (hs_pc : s.pc = P.fns[idx].entry.toNat + k)
    (hs'_pc : s'A.pc = (ctx.fn' hidx).entry.toNat + j)
    (hs_rc : s.retCount = P.fns[idx].retCount.toNat)
    (hs'_rc : s'A.retCount = P.fns[idx].retCount.toNat) (hmem : s.mem = s'A.mem)
    (hfr : CertFrameRel P.fns[idx].numSlots.toNat (ctx.fn' hidx).numSlots.toNat
      ((ctx.liveIn hidx).getD k #[]) ((ctx.cmap hidx).getD k #[])
      ((certAt ctx hidx).vConst.getD k #[]) dfPre pcA peA s.frame s'A.frame)
    (hstk : StackRel_S ctx s.retCount s.stk s'A.stk)
    (hdwf : saDescrSlotWf P.fns P.fns[idx]
      (.callTable tblIdx idxSlot argBase retBase arity retCount) = true)
    (hdwf' : saDescrSlotWf P.fns { P.fns[idx] with numSlots := (ctx.b hidx).newNumSlots }
      (.callTable tblIdx idx' argB retB arity retCount) = true)
    (huse : saDescrForEachUse P.fns P.fns[idx]
      (fun u => ((ctx.liveIn hidx).getD k #[]).getD u false)
      (.callTable tblIdx idxSlot argBase retBase arity retCount) = true)
    (hmat : saDescrForEachUse P.fns P.fns[idx] (fun u => !(dfPre.getD u false))
      (.callTable tblIdx idxSlot argBase retBase arity retCount) = true)
    (hextra : saDescrExtra P.fns P.fns[idx] ((ctx.cmap hidx).getD k #[]) d0 d1 argB resB
      (.callTable tblIdx idxSlot argBase retBase arity retCount) = true)
    (hsucc : checkCertSuccEdge P.fns P.fns[idx].numSlots.toNat (ctx.fn' hidx).numSlots.toNat
      (ctx.liveIn hidx) (ctx.cmap hidx) (certAt ctx hidx)
      (.callTable tblIdx idxSlot argBase retBase arity retCount)
      ((ctx.cmap hidx).getD k #[]) dfPre
      (nextOutVC P.fns ((certAt ctx hidx).vConst.getD k #[])
        (.callTable tblIdx idxSlot argBase retBase arity retCount))
      (nextOutPhys P.fns pcA peA (.callTable tblIdx idx' argB retB arity retCount)).1
      (nextOutPhys P.fns pcA peA (.callTable tblIdx idx' argB retB arity retCount)).2
      false false d0 d1 retB (k + 1) = true)
    (hlback : ∀ v, v < P.fns[idx].numSlots.toNat →
      ((ctx.liveIn hidx).getD (k + 1) #[]).getD v false = true →
      saDescrIsDefSlot P.fns v (.callTable tblIdx idxSlot argBase retBase arity retCount) = false →
      ((ctx.liveIn hidx).getD k #[]).getD v false = true) :
    AVM.dstep P (.callTable tblIdx idxSlot argBase retBase arity retCount) s = .trap ∨
    ∃ s₁ s₁',
      AVM.dstep P (.callTable tblIdx idxSlot argBase retBase arity retCount) s = .next s₁ ∧
      AVM.dstep ctx.P' (.callTable tblIdx idx' argB retB arity retCount) s'A = .next s₁' ∧
      StateRel_S ctx s₁ s₁' := by
  have hns'_eq : (ctx.fn' hidx).numSlots.toNat = (ctx.b hidx).newNumSlots.toNat :=
    congrArg UInt16.toNat (ctx.fn'_info hidx).2.2.2.2.1
  dsimp only [saDescrSlotWf, saDescrForEachUse, saDescrExtra] at hdwf hdwf' huse hmat hextra
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hdwf hdwf' huse hmat hextra
  have hvidx_eq : AVM.frameGet s.frame idxSlot = AVM.frameGet s'A.frame idx' := by
    rw [hidx'_eq]
    exact certFrameRel_get hfr hdwf.1.1 huse.1 (by simpa using hmat.1)
  dsimp only [AVM.dstep]
  rw [ctx.P'_callTables, ← hvidx_eq]
  by_cases hv32 : (AVM.frameGet s.frame idxSlot).toNat < 2 ^ 32
  · simp only [hv32, ↓reduceIte]
    cases htbl : P.callTables[tblIdx.toNat]? with
    | none => exact Or.inl rfl
    | some tbl =>
      dsimp only
      cases hfi : tbl[(AVM.frameGet s.frame idxSlot).toNat]? with
      | none => exact Or.inl rfl
      | some fnIdx =>
        dsimp only
        cases hgetC : P.fns[fnIdx.toNat]? with
        | none => exact Or.inl rfl
        | some callee =>
          dsimp only
          have hcal_lt : fnIdx.toNat < P.fns.size := by
            rcases Nat.lt_or_ge fnIdx.toNat P.fns.size with h | h
            · exact h
            · rw [Array.getElem?_eq_none h] at hgetC; cases hgetC
          have hcal_eq : P.fns[fnIdx.toNat]'hcal_lt = callee := by
            rw [Array.getElem?_eq_getElem hcal_lt] at hgetC; exact Option.some.inj hgetC
          have hgetC' : ctx.P'.fns[fnIdx.toNat]? = some (ctx.fn' hcal_lt) :=
            Array.getElem?_eq_getElem (ctx.P'_fns_sz ▸ hcal_lt)
          have har_eq : (ctx.fn' hcal_lt).arity = callee.arity :=
            hcal_eq ▸ (ctx.fn'_info hcal_lt).2.2.1
          have hrc_eq : (ctx.fn' hcal_lt).retCount = callee.retCount :=
            hcal_eq ▸ (ctx.fn'_info hcal_lt).2.2.2.1
          rw [hgetC']; dsimp only; rw [har_eq, hrc_eq]
          by_cases hsig : (callee.arity == arity && callee.retCount == retCount) = true
          · simp only [hsig, ↓reduceIte]
            simp only [Bool.and_eq_true, beq_iff_eq] at hsig
            have hargs_eq : AVM.readSlice s.frame argBase.toNat callee.arity.toNat =
                AVM.readSlice s'A.frame argB.toNat callee.arity.toNat := by
              rw [hsig.1]
              exact certFrameRel_readSlice hfr argBase.toNat argB.toNat arity.toNat hdwf.1.2
                huse.2 hmat.2 (checkSliceMap_spec hextra)
            have ⟨_, _, hclt⟩ := ctx.cmap_ok_at hidx hk1
            unfold checkCertSuccEdge at hsucc; rw [Bool.and_eq_true] at hsucc
            rcases hsucc with ⟨hreach_k1, hrest_k1⟩; dsimp only at hrest_k1
            simp only [Bool.and_eq_true, Bool.false_eq_true, ↓reduceIte] at hrest_k1
            rcases hrest_k1 with ⟨⟨⟨hvc_k1, hpc_k1⟩, hpe_k1⟩, hmap_k1⟩
            have ⟨hvs_k1, hds_k1, hps_k1, hpes_k1, hdf_k1, hpe_lt_k1, _⟩ :=
              cert_row_wf ctx hidx hk1 hreach_k1
            have hcal_init := certRel_at_entry ctx hcal_lt
              (AVM.readSlice s.frame argBase.toNat callee.arity.toNat)
            rw [← hargs_eq]
            refine Or.inr ⟨_, _, rfl, rfl, fnIdx.toNat, hcal_lt, 0, hcal_init.1,
              by dsimp; rw [hcal_eq], by dsimp; rw [hcal_init.2.1, Nat.add_zero],
              by dsimp; rw [hcal_eq], by dsimp; rw [hcal_eq], hmem, hcal_init.2.2.1, ?_, ?_⟩
            · rw [← hcal_eq]; rw [← hcal_eq] at hcal_init; exact hcal_init.2.2.2
            · refine StackRel_S.cons hidx hk1 (by dsimp; omega) (by dsimp; rw [hpm1]; omega)
                hs_rc hs'_rc (by dsimp; rw [hsig.2]; exact hdwf.2)
                (by dsimp; rw [hns'_eq, hsig.2]; exact hdwf'.2) hfr.f_len hfr.f'_len
                hreach_k1 hvs_k1 hds_k1 hps_k1 hpes_k1 hdf_k1 ?_ ?_ ?_ ?_ (hs_rc ▸ hstk)
              · intro v c hv hvc
                have h := (allBelow_iff _ _).mp hvc_k1 v hv
                simp only [hvc, beq_iff_eq] at h
                have hc' : (nextOutVC P.fns ((certAt ctx hidx).vConst.getD k #[])
                    (.callTable tblIdx idxSlot argBase retBase arity retCount)).getD v none =
                    some c := h
                dsimp only [nextOutVC] at hc'
                have ⟨hout, h0⟩ := clearOptRange_get retBase.toNat retCount.toNat _
                  (hfr.vc_sz ▸ hv) hc'
                dsimp only; rw [hsig.2]; exact ⟨hout, hfr.vc_ok v hv c h0⟩
              · intro p c hp hpc
                have h := (allBelow_iff _ _).mp hpc_k1 p hp
                simp only [hpc, beq_iff_eq] at h
                have hc' : (nextOutPhys P.fns pcA peA
                    (.callTable tblIdx idx' argB retB arity retCount)).1.getD p none = some c := h
                dsimp only [nextOutPhys] at hc'
                have ⟨hout, h0⟩ := clearOptRange_get retB.toNat retCount.toNat pcA
                  (hfr.pc_sz ▸ hp) hc'
                dsimp only; rw [hsig.2]; exact ⟨hout, hfr.pc_ok p hp c h0⟩
              · intro p q hp hpe
                have h := (allBelow_iff _ _).mp hpe_k1 p hp
                simp only [hpe, beq_iff_eq] at h
                have he' : (nextOutPhys P.fns pcA peA
                    (.callTable tblIdx idx' argB retB arity retCount)).2.getD p none = some q := h
                dsimp only [nextOutPhys] at he'
                have ⟨hpout, hqout, h0⟩ := peKillRange_get retB.toNat retCount.toNat peA
                  (hfr.pe_sz ▸ hp) he'
                dsimp only; rw [hsig.2]
                exact ⟨hpe_lt_k1 p hp q hpe, hpout, hqout, hfr.pe_ok p hp q h0⟩
              · intro v hv hl1 hnd1
                have hall := (allBelow_iff _ _).mp hmap_k1 v hv
                dsimp only [instrDef0?, instrDef1?] at hall
                simp only [hl1, hnd1, Bool.not_true, Bool.false_or,
                  Bool.false_eq_true, ↓reduceIte] at hall
                refine ⟨hclt v hv hl1, ?_⟩; dsimp only; rw [hsig.2]
                by_cases hin : retBase.toNat ≤ v ∧ v < retBase.toNat + retCount.toNat
                · have hinB : inRange retBase.toNat retCount.toNat v = true :=
                    (inRange_iff _ _ _).mpr hin
                  simp only [hinB, ↓reduceIte, beq_iff_eq] at hall
                  simp only [hin]; exact hall
                · have hinF : inRange retBase.toNat retCount.toNat v = false :=
                    Bool.eq_false_iff.mpr (fun hb => hin ((inRange_iff _ _ _).mp hb))
                  simp only [hinF, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq,
                    Bool.not_eq_true'] at hall
                  simp only [hin, ↓reduceIte]; rw [hall.1.2]
                  refine ⟨?_, (hfr.agree v hv
                    (hlback v hv hl1 (by dsimp only [saDescrIsDefSlot]; exact hinF)) hall.1.1).2⟩
                  simp only [Bool.not_eq_true', decide_eq_false_iff_not]
                  intro hb
                  have hrbT := (inRange_iff retB.toNat retCount.toNat _).mpr hb
                  rw [hall.1.2, hrbT] at hall; cases hall.2
          · simp only [hsig]; exact Or.inl rfl
  · simp only [hv32, ↓reduceIte]; exact Or.inl trivial

private theorem step_kept_ret {P : Prog} (ctx : SlotAllocCtx P) {s s'A : AVM.State}
    {idx : Nat} (hidx : idx < P.fns.size) {k : Nat} {resBase resB : Slot}
    {dfPre : Array Bool} {pcA : Array (Option UInt64)} {peA : Array (Option Slot)}
    (hs_rc : s.retCount = P.fns[idx].retCount.toNat)
    (hs'_rc : s'A.retCount = P.fns[idx].retCount.toNat) (hmem : s.mem = s'A.mem)
    (hfr : CertFrameRel P.fns[idx].numSlots.toNat (ctx.fn' hidx).numSlots.toNat
      ((ctx.liveIn hidx).getD k #[]) ((ctx.cmap hidx).getD k #[])
      ((certAt ctx hidx).vConst.getD k #[]) dfPre pcA peA s.frame s'A.frame)
    (hstk : StackRel_S ctx s.retCount s.stk s'A.stk)
    (hdwf : saDescrSlotWf P.fns P.fns[idx] (.ret resBase) = true)
    (huse : saDescrForEachUse P.fns P.fns[idx]
      (fun u => ((ctx.liveIn hidx).getD k #[]).getD u false) (.ret resBase) = true)
    (hmat : saDescrForEachUse P.fns P.fns[idx] (fun u => !(dfPre.getD u false))
      (.ret resBase) = true)
    (hextra : checkSliceMap ((ctx.cmap hidx).getD k #[]) resBase.toNat P.fns[idx].retCount.toNat
      resB = true) :
    (∃ res m, AVM.dstep P (.ret resBase) s = .done res m ∧
      AVM.dstep ctx.P' (.ret resB) s'A = .done res m) ∨
    (∃ s₁ s₁', AVM.dstep P (.ret resBase) s = .next s₁ ∧
      AVM.dstep ctx.P' (.ret resB) s'A = .next s₁' ∧ StateRel_S ctx s₁ s₁') := by
  rcases s with ⟨spc, sfr, src, smem, sstk⟩; rcases s'A with ⟨s'pc, s'fr, s'rc, s'mem, s'stk⟩
  dsimp only at hs_rc hs'_rc hmem hfr hstk
  dsimp only [saDescrSlotWf, saDescrForEachUse] at hdwf huse hmat
  simp only [decide_eq_true_eq] at hdwf huse hmat
  have hres_eq := certFrameRel_readSlice hfr resBase.toNat resB.toNat P.fns[idx].retCount.toNat
    hdwf huse hmat (checkSliceMap_spec hextra)
  dsimp only [AVM.dstep]; rw [hs_rc, hs'_rc, ← hres_eq]
  cases hstk with
  | nil => exact Or.inl ⟨_, _, rfl, by rw [hmem]⟩
  | @cons _ cidx hcidx ck sf sf' rest rest' hck hpc hpc' hrc hrc' hrb_le hrb'_le
      hl1 hl2 hreach hvc_sz hdf_sz hpc_sz hpe_sz hdf_wf hvc_c hpc_c hpe_c hfa hrest =>
    have ⟨_, hcsz_c, _⟩ := ctx.cmap_ok_at hcidx hck
    refine Or.inr ⟨_, _, rfl, rfl, cidx, hcidx, ck, hck, hpc, hpc', hrc, hrc', hmem, hreach, ?_,
      hrc ▸ hrest⟩
    let res := AVM.readSlice sfr resBase.toNat P.fns[idx].retCount.toNat
    have hres_len : res.length = P.fns[idx].retCount.toNat := readSlice_length _ _ _
    have hres_eq_rc : res.length = P.fns[idx].retCount.toNat := hres_len
    refine ⟨by rw [writeSlice_length]; exact hl1, by rw [writeSlice_length]; exact hl2,
      ctx.liveRow_sz hcidx hck, hcsz_c, hvc_sz, hdf_sz, hpc_sz, hpe_sz, hdf_wf,
      fun p hp q hpe => (hpe_c p q hp hpe).1, fun v hv c hvc => ?_, fun v hv hlv hnd => ?_,
      fun p hp c hpc_v => ?_, fun p hp q hpe => ?_⟩
    · have ⟨hout, h0⟩ := hvc_c v c hv hvc; rw [hs_rc] at hout
      have hout' : v < sf.retBase.toNat ∨ sf.retBase.toNat + res.length ≤ v := by
        simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hout; omega
      rw [writeSlice_getD_out res sf.frame sf.retBase.toNat v hout']; exact h0
    · have ⟨hcv_lt, hcase⟩ := hfa v hv hlv hnd; refine ⟨hcv_lt, ?_⟩
      rw [hs_rc] at hrb_le hrb'_le hcase
      by_cases hin : sf.retBase.toNat ≤ v ∧ v < sf.retBase.toNat + P.fns[idx].retCount.toNat
      · simp only [hin] at hcase
        have hi : v - sf.retBase.toNat < res.length := by omega
        rw [hcase]
        conv => lhs; rw [show v = sf.retBase.toNat + (v - sf.retBase.toNat) by omega]
        rw [writeSlice_getD_in res sf.frame sf.retBase.toNat _ (by omega) hi,
          writeSlice_getD_in res sf'.frame sf'.retBase.toNat _ (by omega) hi]
      · simp only [hin, ↓reduceIte] at hcase
        simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hcase
        rw [writeSlice_getD_out res sf.frame sf.retBase.toNat v (by omega),
          writeSlice_getD_out res sf'.frame sf'.retBase.toNat _ (by omega)]
        exact hcase.2
    · have ⟨hout, h0⟩ := hpc_c p c hp hpc_v; rw [hs_rc] at hout
      have hout' : p < sf'.retBase.toNat ∨ sf'.retBase.toNat + res.length ≤ p := by
        simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hout; omega
      rw [writeSlice_getD_out res sf'.frame sf'.retBase.toNat p hout']; exact h0
    · have ⟨_, hpout, hqout, h0⟩ := hpe_c p q hp hpe; rw [hs_rc] at hpout hqout
      have hp' : p < sf'.retBase.toNat ∨ sf'.retBase.toNat + res.length ≤ p := by
        simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hpout; omega
      have hq' : q.toNat < sf'.retBase.toNat ∨ sf'.retBase.toNat + res.length ≤ q.toNat := by
        simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hqout; omega
      rw [writeSlice_getD_out res sf'.frame sf'.retBase.toNat p hp',
        writeSlice_getD_out res sf'.frame sf'.retBase.toNat q.toNat hq']; exact h0

private theorem frameSet_val_eq_of_evalConst {P : Prog} {fns : Array FnInfo} {fn : FnInfo}
    {vc : Array (Option UInt64)} {ins : Instr} {s : AVM.State} {sd0 : Slot}
    {pc1 : Nat} {val : UInt64}
    (hwf : ins.wf fns fn = true) (hfl : s.frame.length = fn.numSlots.toNat)
    (hvc : ∀ v, v < fn.numSlots.toNat → ∀ c, vc.getD v none = some c → s.frame.getD v 0 = c)
    (h0 : instrDef0? ins = some sd0)
    (hd : AVM.dstep P ins.sem s =
      .next { s with pc := pc1, frame := AVM.frameSet s.frame sd0 val }) :
    ∀ c, evalConstInstr (fun a => vc.getD a.toNat none) ins = some c → val = c := by
  intro c hev
  obtain ⟨sd', h0', _, _, hsd', _, _, hd'⟩ :=
    evalConstInstr_spec fns fn hwf hfl (fun v c hv h => hvc v hv c h) hev
  rw [h0] at h0'; cases h0'
  rw [hd] at hd'; injection hd' with hs; injection hs with _ hfr
  have hf := congrArg (fun f => f.getD sd0.toNat 0) hfr
  rw [frameSet_getD_eq (hfl ▸ hsd'), frameSet_getD_eq (hfl ▸ hsd')] at hf
  exact hf

private theorem remapSlots_movI_eq {src : Slot → Slot} {d0 d1 argB retB resB : Slot}
    {ins : Instr} {d0' : Slot} {imm : UInt64}
    (h : remapSlots src d0 d1 argB retB resB ins = .movI d0' imm) :
    ∃ sd0, ins = .movI sd0 imm ∧ d0' = d0 := by
  cases ins <;> dsimp only [remapSlots] at h <;> cases h
  exact ⟨_, rfl, rfl⟩

private theorem remapSlots_copy_eq {src : Slot → Slot} {d0 d1 argB retB resB : Slot}
    {ins : Instr} {d0' a' : Slot}
    (h : remapSlots src d0 d1 argB retB resB ins = .mov d0' a' ∨
         remapSlots src d0 d1 argB retB resB ins = .zext d0' a') :
    ∃ sd0 a, (ins = .mov sd0 a ∨ ins = .zext sd0 a) ∧ d0' = d0 ∧ a' = src a := by
  rcases h with h | h <;> cases ins <;> dsimp only [remapSlots] at h <;> cases h
  · exact ⟨_, _, Or.inl rfl, rfl, rfl⟩
  · exact ⟨_, _, Or.inr rfl, rfl, rfl⟩

private theorem forEachUse_dfPre_ofNat (fns : Array FnInfo) (fn : FnInfo) (ins : Instr)
    (dfPre : Array Bool) (hdwf : saDescrSlotWf fns fn ins.sem = true)
    (h : saDescrForEachUse fns fn (fun u => !(dfPre.getD (UInt16.ofNat u).toNat false))
      ins.sem = true) :
    saDescrForEachUse fns fn (fun u => !(dfPre.getD u false)) ins.sem = true := by
  have h16 : ∀ {base count u : Nat}, base + count ≤ fn.numSlots.toNat →
      base ≤ u → u < base + count → (UInt16.ofNat u).toNat = u := by
    intro base count u hle _ hlt
    have hns : fn.numSlots.toNat < 65536 := fn.numSlots.toFin.isLt
    rw [UInt16.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  cases hsem : ins.sem with
  | br cond _ =>
    rw [hsem] at h hdwf
    cases cond with
    | none => exact h
    | some c =>
      dsimp only [saDescrForEachUse] at h ⊢
      simpa only [UInt16.ofNat_toNat] using h
  | call fnIdx argBase _ =>
    rw [hsem] at h hdwf
    dsimp only [saDescrForEachUse, saDescrSlotWf] at h hdwf ⊢
    cases hf : fns[fnIdx.toNat]? <;> simp only [hf] at h hdwf ⊢
    · exact h
    · next callee =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hdwf
      rw [rangeAll_iff] at h ⊢
      intro u hu1 hu2
      have h0 := h u hu1 hu2
      rw [h16 hdwf.1 hu1 hu2] at h0; exact h0
  | callTable tblIdx idxSlot argBase retBase arity retCount =>
    rw [hsem] at h hdwf
    dsimp only [saDescrForEachUse, saDescrSlotWf] at h hdwf ⊢
    simp only [UInt16.ofNat_toNat, Bool.and_eq_true, decide_eq_true_eq] at h hdwf ⊢
    refine ⟨h.1, ?_⟩
    rw [rangeAll_iff] at h ⊢
    intro u hu1 hu2
    have h0 := h.2 u hu1 hu2
    rw [h16 hdwf.1.2 hu1 hu2] at h0; exact h0
  | ret resBase =>
    rw [hsem] at h hdwf
    dsimp only [saDescrForEachUse, saDescrSlotWf] at h hdwf ⊢
    simp only [decide_eq_true_eq] at hdwf
    rw [rangeAll_iff] at h ⊢
    intro u hu1 hu2
    have h0 := h u hu1 hu2
    rw [h16 hdwf hu1 hu2] at h0; exact h0
  | const _ _ | stackAddr _ _ | trap => rfl
  | _ =>
    rw [hsem] at h hdwf
    dsimp only [saDescrForEachUse] at h ⊢
    simp only [UInt16.ofNat_toNat] at h ⊢
    exact h


private theorem step_remap_incbr {P : Prog} (ctx : SlotAllocCtx P) {s s'A : AVM.State}
    {idx : Nat} (hidx : idx < P.fns.size) {k j : Nat} (hk : k < (ctx.slice hidx).size)
    {dfPre : Array Bool} {pcA : Array (Option UInt64)} {peA : Array (Option Slot)}
    {ins ins' : Instr} {d0 d1 argB retB resB i lim : Slot} {tgt : UInt32}
    (hs_pc : s.pc = P.fns[idx].entry.toNat + k) (hs'_pc : s'A.pc = (ctx.fn' hidx).entry.toNat + j)
    (hs_rc : s.retCount = P.fns[idx].retCount.toNat)
    (hs'_rc : s'A.retCount = P.fns[idx].retCount.toNat) (hmem : s.mem = s'A.mem)
    (hins : ins = (ctx.slice hidx)[k]'hk) (_hwf_ins : ins.wf P.fns P.fns[idx] = true)
    (hfrA : CertFrameRel P.fns[idx].numSlots.toNat (ctx.fn' hidx).numSlots.toNat
      ((ctx.liveIn hidx).getD k #[]) ((ctx.cmap hidx).getD k #[])
      ((certAt ctx hidx).vConst.getD k #[]) dfPre pcA peA s.frame s'A.frame)
    (hstk : StackRel_S ctx s.retCount s.stk s'A.stk)
    (hns'_eq : (ctx.fn' hidx).numSlots.toNat = (ctx.b hidx).newNumSlots.toNat)
    (heq : ins' = remapSlots (fun u => ((ctx.cmap hidx).getD k #[]).getD u.toNat 0)
      d0 d1 argB retB resB ins)
    (hd_eq : ins.sem = .incbr i lim tgt)
    (hd0_sem : d0 = (saDescrDef0? (saDescrRemap (fun u => ((ctx.cmap hidx).getD k #[]).getD
      u.toNat 0) d0 d1 argB retB resB (.incbr i lim tgt))).getD 0)
    (hdwf : saDescrSlotWf P.fns P.fns[idx] (.incbr i lim tgt) = true)
    (hdwf' : saDescrSlotWf P.fns { P.fns[idx] with numSlots := (ctx.b hidx).newNumSlots }
      (saDescrRemap (fun u => ((ctx.cmap hidx).getD k #[]).getD u.toNat 0) d0 d1 argB retB resB
        (.incbr i lim tgt)) = true)
    (huse : saDescrForEachUse P.fns P.fns[idx]
      (fun u => ((ctx.liveIn hidx).getD k #[]).getD u false) (.incbr i lim tgt) = true)
    (hmat_d : saDescrForEachUse P.fns P.fns[idx]
      (fun u => !(dfPre.getD u false)) (.incbr i lim tgt) = true)
    (hextra : saDescrExtra P.fns P.fns[idx] ((ctx.cmap hidx).getD k #[]) d0 d1 argB resB
      (.incbr i lim tgt) = true)
    (hfall_ok : saDescrIsTerm (.incbr i lim tgt) = false →
      k + 1 < (ctx.slice hidx).size ∧ (ctx.b hidx).pcMap.getD (k + 1) 0 = j + 1)
    (htgt_u32 : ∀ tgt0, saDescrTgt? (.incbr i lim tgt) = some tgt0 →
      P.fns[idx].entry.toNat ≤ tgt0.toNat ∧
      tgt0.toNat - P.fns[idx].entry.toNat < (ctx.slice hidx).size ∧
      (UInt32.ofNat ((ctx.fn' hidx).entry.toNat +
        (ctx.b hidx).pcMap.getD (tgt0.toNat - P.fns[idx].entry.toNat) 0)).toNat =
        (ctx.fn' hidx).entry.toNat +
          (ctx.b hidx).pcMap.getD (tgt0.toNat - P.fns[idx].entry.toNat) 0)
    (hsucc_d : ∀ t, t ∈ saDescrSuccs P.fns[idx].entry.toNat (ctx.slice hidx).size k
        (.incbr i lim tgt) →
      t < (ctx.slice hidx).size ∧
      checkCertSuccEdge P.fns P.fns[idx].numSlots.toNat (ctx.fn' hidx).numSlots.toNat
        (ctx.liveIn hidx) (ctx.cmap hidx) (certAt ctx hidx) ins ((ctx.cmap hidx).getD k #[]) dfPre
        (nextOutVC P.fns ((certAt ctx hidx).vConst.getD k #[]) ins)
        (nextOutPhys P.fns pcA peA ins').1 (nextOutPhys P.fns pcA peA ins').2
        false false d0 d1 retB t = true) :
    (∃ res m, AVM.dstep P (.incbr i lim tgt) s = .done res m ∧
      AVM.dstep ctx.P' (saDescrRemapTgt (ctx.b hidx).pcMap P.fns[idx].entry.toNat
        (ctx.fn' hidx).entry.toNat (saDescrRemap (fun u => ((ctx.cmap hidx).getD k #[]).getD
          u.toNat 0) d0 d1 argB retB resB (.incbr i lim tgt))) s'A = .done res m) ∨
    (AVM.dstep P (.incbr i lim tgt) s = .trap) ∨
    (∃ s₁ s₁', AVM.dstep P (.incbr i lim tgt) s = .next s₁ ∧
      AVM.dstep ctx.P' (saDescrRemapTgt (ctx.b hidx).pcMap P.fns[idx].entry.toNat
        (ctx.fn' hidx).entry.toNat (saDescrRemap (fun u => ((ctx.cmap hidx).getD k #[]).getD
          u.toNat 0) d0 d1 argB retB resB (.incbr i lim tgt))) s'A = .next s₁' ∧
      StateRel_S ctx s₁ s₁') := by
  let row := (ctx.cmap hidx).getD k #[]
  obtain ⟨hk1, hpm1⟩ := hfall_ok rfl; obtain ⟨hle_e, hoff_lt, htgt_nat⟩ := htgt_u32 tgt rfl
  dsimp only [saDescrRemap, saDescrSlotWf, saDescrForEachUse, saDescrExtra] at hdwf hdwf' huse
  dsimp only [saDescrRemap, saDescrSlotWf, saDescrForEachUse, saDescrExtra] at hmat_d hextra
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq,
    bne_iff_ne] at hdwf hdwf' huse hmat_d hextra
  have hi_eq := certFrameRel_get hfrA hdwf.1 huse.1 (by simpa using hmat_d.1)
  have hlim_eq := certFrameRel_get hfrA hdwf.2 huse.2 (by simpa using hmat_d.2)
  have hd0_eq : d0 = row.getD i.toNat 0 := by
    dsimp only [row, saDescrRemap, saDescrDef0?, Option.getD_some] at hd0_sem ⊢
    exact hd0_sem
  have hvlim_eq :
      AVM.frameGet (AVM.frameSet s.frame i (AVM.frameGet s.frame i + 1)) lim =
      AVM.frameGet (AVM.frameSet s'A.frame (row.getD i.toNat 0)
        (AVM.frameGet s'A.frame (row.getD i.toNat 0) + 1)) (row.getD lim.toNat 0) := by
    rw [← hi_eq]
    rcases hextra with rfl | hne
    · simp only [AVM.frameGet]
      rw [frameSet_getD_eq (by rw [hfrA.f_len]; exact hdwf.1),
        frameSet_getD_eq (by rw [hfrA.f'_len, hns'_eq]; exact hdwf'.1)]
    · by_cases heq_li : lim = i
      · subst heq_li; exact absurd rfl hne
      · simp only [AVM.frameGet]
        rw [frameSet_getD_ne s.frame i _ (fun h => heq_li (UInt16.toNat.inj h)),
          frameSet_getD_ne s'A.frame (row.getD i.toNat 0) _
            (fun h => hne (UInt16.toNat.inj h).symm)]
        exact hlim_eq
  have h0i : instrDef0? ins = some i := by rw [instrDef0?_eq_descr, hd_eq]; rfl
  have h1i : instrDef1? ins = none := by rw [instrDef1?_eq_descr, hd_eq]; rfl
  have h0'i : instrDef0? ins' = some d0 := by
    rw [heq, instrDef0?_eq_descr, sa_sem_remapSlots, hd_eq, hd0_eq]; rfl
  have h1'i : instrDef1? ins' = none := by
    rw [heq, instrDef1?_eq_descr, sa_sem_remapSlots, hd_eq]; rfl
  have hev_none : ∀ c, evalConstInstr
      (fun u => ((certAt ctx hidx).vConst.getD k #[]).getD u.toNat none) ins = some c →
      AVM.frameGet s.frame i + 1 = c := fun c hc => by
    have hinc : ∃ t', ins = .incjlt i lim t' := by
      cases hins' : ins <;> rw [hins'] at hd_eq <;>
        first | (cases hd_eq; done) | (cases hd_eq; exact ⟨_, rfl⟩)
    rcases hinc with ⟨t', hinc⟩; rw [hinc] at hc; cases hc
  dsimp only [AVM.dstep, saDescrRemap, saDescrRemapTgt]; rw [← hvlim_eq, ← hi_eq]
  by_cases hcond : AVM.frameGet s.frame i + 1 <
      AVM.frameGet (AVM.frameSet s.frame i (AVM.frameGet s.frame i + 1)) lim
  · simp only [hcond, ↓reduceIte]
    have hms := saDescrSuccs_tgt (e := P.fns[idx].entry.toNat) (n := (ctx.slice hidx).size) (k := k)
      (d := .incbr i lim tgt) rfl
    have hms_i : tgt.toNat - P.fns[idx].entry.toNat ∈
        instrSuccs P.fns[idx].entry.toNat (ctx.slice hidx).size k ins := by
      rw [sa_instrSuccs_eq_descr, hd_eq]; exact hms
    refine Or.inr (Or.inr ⟨_, _, rfl, rfl, ?_⟩)
    rw [avm_state_with_pc_frame s (P.fns[idx].entry.toNat + (tgt.toNat - P.fns[idx].entry.toNat))
        (by omega) rfl,
      avm_state_with_pc_frame s'A ((ctx.fn' hidx).entry.toNat +
        (ctx.b hidx).pcMap.getD (tgt.toNat - P.fns[idx].entry.toNat) 0)
        htgt_nat (by rw [← hd0_eq])]
    refine finish_set1 ctx hidx hk hoff_lt hins rfl rfl hs_rc hs'_rc hmem hfrA hstk
      h0i h1i h0'i h1'i hdwf.1 (by rw [hd0_eq, hns'_eq]; exact hdwf'.1) hms_i hev_none
      (fun imm h => ?_) (fun a' h => ?_) (hsucc_d _ hms).2
    · rw [heq] at h; obtain ⟨sd', him_ins, _⟩ := remapSlots_movI_eq h
      rw [him_ins] at hd_eq; cases hd_eq
    · rw [heq] at h; obtain ⟨sd', a0, hcp_ins, _⟩ := remapSlots_copy_eq h
      rcases hcp_ins with h1 | h1 <;> rw [h1] at hd_eq <;> cases hd_eq
  · simp only [hcond, ↓reduceIte]
    have hms := saDescrSuccs_fall (e := P.fns[idx].entry.toNat) (d := .incbr i lim tgt) rfl hk1
    have hms_i : k + 1 ∈ instrSuccs P.fns[idx].entry.toNat (ctx.slice hidx).size k ins := by
      rw [sa_instrSuccs_eq_descr, hd_eq]; exact hms
    refine Or.inr (Or.inr ⟨_, _, rfl, rfl, ?_⟩)
    rw [← hd0_eq]
    refine finish_set1 ctx hidx hk hk1 hins (by omega) (by rw [hpm1]; omega)
      hs_rc hs'_rc hmem hfrA hstk h0i h1i h0'i h1'i
      hdwf.1 (by rw [hd0_eq, hns'_eq]; exact hdwf'.1) hms_i hev_none
      (fun imm h => ?_) (fun a' h => ?_) (hsucc_d _ hms).2
    · rw [heq] at h; obtain ⟨sd', him_ins, _⟩ := remapSlots_movI_eq h
      rw [him_ins] at hd_eq; cases hd_eq
    · rw [heq] at h; obtain ⟨sd', a0, hcp_ins, _⟩ := remapSlots_copy_eq h
      rcases hcp_ins with h1 | h1 <;> rw [h1] at hd_eq <;> cases hd_eq


private theorem saDescrDef0?_remap_of_def2 {f : Slot → Slot} {d0 d1 argB retB resB : Slot}
    {d : Descr} {sd1 : Slot} (h1 : saDescrDef1? d = some sd1) :
    saDescrDef0? (saDescrRemap f d0 d1 argB retB resB d) = some d0 := by
  cases d with
  | br c _ => cases c <;> cases h1
  | _ => dsimp only [saDescrDef1?] at h1; cases h1 <;> rfl

private theorem saDescrDef0?_remap_of_some {f : Slot → Slot} {d0 d1 argB retB resB : Slot}
    {d : Descr} {sd0 : Slot}
    (hd0 : d0 = (saDescrDef0? (saDescrRemap f d0 d1 argB retB resB d)).getD 0)
    (h0 : saDescrDef0? d = some sd0) :
    saDescrDef0? (saDescrRemap f d0 d1 argB retB resB d) = some d0 := by
  cases d with
  | br c _ => cases c <;> cases h0
  | incbr _ _ _ =>
    dsimp only [saDescrRemap, saDescrDef0?, Option.getD_some] at hd0 ⊢
    exact congrArg some hd0.symm
  | _ => dsimp only [saDescrDef0?] at h0; cases h0 <;> rfl

private theorem saDescrDef0?_remap_of_none {f : Slot → Slot} {d0 d1 argB retB resB : Slot}
    {d : Descr} (h0 : saDescrDef0? d = none) :
    saDescrDef0? (saDescrRemap f d0 d1 argB retB resB d) = none := by
  cases d with
  | br c _ => cases c <;> rfl
  | _ => dsimp only [saDescrDef0?] at h0; cases h0 <;> rfl

private theorem saDescrDef1?_remap_of_some {f : Slot → Slot} {d0 d1 argB retB resB : Slot}
    {d : Descr} {sd1 : Slot} (h1 : saDescrDef1? d = some sd1) :
    saDescrDef1? (saDescrRemap f d0 d1 argB retB resB d) = some d1 := by
  cases d with
  | br c _ => cases c <;> cases h1
  | _ => dsimp only [saDescrDef1?] at h1; cases h1 <;> rfl

private theorem saDescrDef1?_remap_of_none {f : Slot → Slot} {d0 d1 argB retB resB : Slot}
    {d : Descr} (h1 : saDescrDef1? d = none) :
    saDescrDef1? (saDescrRemap f d0 d1 argB retB resB d) = none := by
  cases d with
  | br c _ => cases c <;> rfl
  | _ => dsimp only [saDescrDef1?] at h1; cases h1 <;> rfl

private theorem step_remap_mkSet2 {P : Prog} (ctx : SlotAllocCtx P) {s s'A : AVM.State}
    {idx : Nat} (hidx : idx < P.fns.size) {k j : Nat} (hk : k < (ctx.slice hidx).size)
    {dfPre : Array Bool} {pcA : Array (Option UInt64)} {peA : Array (Option Slot)}
    {ins ins' : Instr} {d0 d1 argB retB resB sd0 sd1 : Slot} (r0 r1 : UInt64)
    (hs_pc : s.pc = P.fns[idx].entry.toNat + k)
    (hs'_pc : s'A.pc = (ctx.fn' hidx).entry.toNat + j)
    (hs_rc : s.retCount = P.fns[idx].retCount.toNat)
    (hs'_rc : s'A.retCount = P.fns[idx].retCount.toNat) (hmem : s.mem = s'A.mem)
    (_hins : ins = (ctx.slice hidx)[k]'hk)
    (hfrA : CertFrameRel P.fns[idx].numSlots.toNat (ctx.fn' hidx).numSlots.toNat
      ((ctx.liveIn hidx).getD k #[]) ((ctx.cmap hidx).getD k #[])
      ((certAt ctx hidx).vConst.getD k #[]) dfPre pcA peA s.frame s'A.frame)
    (hstk : StackRel_S ctx s.retCount s.stk s'A.stk)
    (hns'_eq : (ctx.fn' hidx).numSlots.toNat = (ctx.b hidx).newNumSlots.toNat)
    (heq : ins' = remapSlots (fun u => ((ctx.cmap hidx).getD k #[]).getD u.toNat 0)
      d0 d1 argB retB resB ins)
    (hnt : saDescrIsTerm ins.sem = false)
    (h0 : saDescrDef0? ins.sem = some sd0) (h1 : saDescrDef1? ins.sem = some sd1)
    (hdist : if sd0 = sd1 then d0 = d1 else d0 ≠ d1)
    (hsd0 : sd0.toNat < P.fns[idx].numSlots.toNat)
    (hsd1 : sd1.toNat < P.fns[idx].numSlots.toNat)
    (hd0 : d0.toNat < (ctx.b hidx).newNumSlots.toNat)
    (hd1 : d1.toNat < (ctx.b hidx).newNumSlots.toNat)
    (hfall_ok : saDescrIsTerm ins.sem = false →
      k + 1 < (ctx.slice hidx).size ∧ (ctx.b hidx).pcMap.getD (k + 1) 0 = j + 1)
    (hsucc_d : ∀ t, t ∈ saDescrSuccs P.fns[idx].entry.toNat (ctx.slice hidx).size k ins.sem →
      t < (ctx.slice hidx).size ∧
      checkCertSuccEdge P.fns P.fns[idx].numSlots.toNat (ctx.fn' hidx).numSlots.toNat
        (ctx.liveIn hidx) (ctx.cmap hidx) (certAt ctx hidx) ins ((ctx.cmap hidx).getD k #[]) dfPre
        (nextOutVC P.fns ((certAt ctx hidx).vConst.getD k #[]) ins)
        (nextOutPhys P.fns pcA peA ins').1 (nextOutPhys P.fns pcA peA ins').2
        false false d0 d1 retB t = true)
    (hlive_d : ∀ t, t ∈ saDescrSuccs P.fns[idx].entry.toNat (ctx.slice hidx).size k ins.sem →
      ∀ v, v < P.fns[idx].numSlots.toNat → ((ctx.liveIn hidx).getD t #[]).getD v false = true →
        saDescrIsDefSlot P.fns v ins.sem = false →
        ((ctx.liveIn hidx).getD k #[]).getD v false = true) :
    StateRel_S ctx
      { s with pc := s.pc + 1, frame := AVM.frameSet (AVM.frameSet s.frame sd0 r0) sd1 r1 }
      { s'A with pc := s'A.pc + 1,
                 frame := AVM.frameSet (AVM.frameSet s'A.frame d0 r0) d1 r1 } := by
  obtain ⟨hk1, hpm1⟩ := hfall_ok hnt
  have hms := saDescrSuccs_fall (e := P.fns[idx].entry.toNat) hnt hk1
  have hpc1 : s.pc + 1 = P.fns[idx].entry.toNat + (k + 1) := by omega
  have hpc1' : s'A.pc + 1 = (ctx.fn' hidx).entry.toNat + (ctx.b hidx).pcMap.getD (k + 1) 0 := by
    omega
  have h0i : instrDef0? ins = some sd0 := by rwa [instrDef0?_eq_descr]
  have h1i : instrDef1? ins = some sd1 := by rwa [instrDef1?_eq_descr]
  have h0'i : instrDef0? ins' = some d0 := by
    rw [heq, instrDef0?_eq_descr, sa_sem_remapSlots]; exact saDescrDef0?_remap_of_def2 h1
  have h1'i : instrDef1? ins' = some d1 := by
    rw [heq, instrDef1?_eq_descr, sa_sem_remapSlots]; exact saDescrDef1?_remap_of_some h1
  have hvc_out := nextOutVC_set2_ok (r0 := r0) (r1 := r1) P.fns
    ((certAt ctx hidx).vConst.getD k #[])
    hfrA.vc_sz hsd0 hsd1 (fun v c hv h => hfrA.vc_ok v hv c h) h0i h1i
  have ⟨hpe_lt', hpc_out, hpe_out⟩ := nextOutPhys_set2_ok (r0 := r0) (r1 := r1) P.fns pcA peA
    hfrA.pc_sz hfrA.pe_sz (hns'_eq ▸ hd0) (hns'_eq ▸ hd1)
    (fun p q hp h => hfrA.pe_lt p hp q h)
    (fun p c hp h => hfrA.pc_ok p hp c h)
    (fun p q hp h => hfrA.pe_ok p hp q h) h0'i h1'i
  refine certRel_of_edge_set2 ctx hidx hk hk1 ⟨hpc1, rfl, hs_rc⟩ ⟨hpc1', rfl, hs'_rc⟩
    hmem hstk (by simpa [AVM.frameSet] using hfrA.f_len)
    (by simpa [AVM.frameSet] using hfrA.f'_len)
    h0i h1i hfrA hvc_out hpc_out (fun p q hp h => ⟨hpe_lt' p q hp h, hpe_out p q hp h⟩)
    ?_ ?_ ?_ ?_ ?_ (hsucc_d _ hms).2
  · by_cases heq_sd : sd0 = sd1
    · subst heq_sd; simp only [↓reduceIte] at hdist; subst hdist
      rw [frameSet_getD_eq (by simp [AVM.frameSet, hfrA.f_len, hsd0]),
        frameSet_getD_eq (by simp [AVM.frameSet, hfrA.f'_len, hns'_eq, hd0])]
    · simp only [heq_sd, ↓reduceIte] at hdist
      rw [frameSet_getD_ne _ sd1 r1 (fun h => heq_sd (UInt16.toNat.inj h)),
        frameSet_getD_eq (hfrA.f_len ▸ hsd0),
        frameSet_getD_ne _ d1 r1 (fun h => hdist (UInt16.toNat.inj h)),
        frameSet_getD_eq (by rw [hfrA.f'_len, hns'_eq]; exact hd0)]
  · rw [frameSet_getD_eq (by simp [AVM.frameSet, hfrA.f_len, hsd1]),
      frameSet_getD_eq (by simp [AVM.frameSet, hfrA.f'_len, hns'_eq, hd1])]
  · intro v hv0 hv1
    rw [frameSet_getD_ne _ sd1 r1 hv1, frameSet_getD_ne _ sd0 r0 hv0]
  · intro p hp0 hp1
    rw [frameSet_getD_ne _ d1 r1 hp1, frameSet_getD_ne _ d0 r0 hp0]
  · intro v hv hlv hv0 hv1
    refine hlive_d _ hms v hv hlv ?_
    exact saDescrIsDefSlot_def2 h0 h1 hv0 hv1

private theorem stackRel_S_pcListRel {P : Prog} (ctx : SlotAllocCtx P)
    {r : Nat} {stk stk' : List AVM.SavedFrame} (h : StackRel_S ctx r stk stk') :
    PcListRel P ctx.P' (stk.map (·.pc)) (stk'.map (·.pc)) := by
  induction h with
  | nil => exact .nil
  | @cons _ idx hidx k sf sf' _ _ hk hpc hpc' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ih =>
    have hj := (ctx.cmap_ok_at hidx hk).1
    have hk_cl : k < P.fns[idx].codeLen.toNat := by
      simpa [SlotAllocCtx.slice, extractSlice_size] using hk
    have hj_cl : (ctx.b hidx).pcMap.getD k 0 < (ctx.fn' hidx).codeLen.toNat := by
      rw [(ctx.fn'_info hidx).2.1]; exact hj
    exact .cons ⟨idx, hidx, ctx.P'_fns_sz ▸ hidx,
      by dsimp only; rw [hpc]; exact Nat.le_add_right _ _,
      by dsimp only; rw [hpc]; exact Nat.add_lt_add_left hk_cl _,
      by dsimp only; rw [hpc']; exact Nat.le_add_right _ _,
      by dsimp only; rw [hpc']; exact Nat.add_lt_add_left hj_cl _⟩ ih

private theorem slotAllocCtx_evalSp_eq {P : Prog} (ctx : SlotAllocCtx P) {s s'A : AVM.State}
    {idx : Nat} (hidx : idx < P.fns.size) {k j : Nat}
    (hk : k < (ctx.slice hidx).size) (hj : j < (ctx.b hidx).pre.size)
    (hs_pc : s.pc = P.fns[idx].entry.toNat + k)
    (hs'_pc : s'A.pc = (ctx.fn' hidx).entry.toNat + j)
    (hstk : StackRel_S ctx s.retCount s.stk s'A.stk) :
    ctx.P'.evalSp s'A.pc (s'A.stk.map (·.pc)) = P.evalSp s.pc (s.stk.map (·.pc)) := by
  have hk_cl : k < P.fns[idx].codeLen.toNat := by
    simpa [SlotAllocCtx.slice, extractSlice_size] using hk
  have hj_cl : j < (ctx.fn' hidx).codeLen.toNat := by
    rw [(ctx.fn'_info hidx).2.1]; exact hj
  exact (slotAllocCtx_sameStackMeta ctx).evalSp_eq (pc := s.pc) (pc' := s'A.pc)
    ⟨idx, hidx, ctx.P'_fns_sz ▸ hidx,
      by rw [hs_pc]; exact Nat.le_add_right _ _,
      by rw [hs_pc]; exact Nat.add_lt_add_left hk_cl _,
      by rw [hs'_pc]; exact Nat.le_add_right _ _,
      by rw [hs'_pc]; exact Nat.add_lt_add_left hj_cl _⟩
    (stackRel_S_pcListRel ctx hstk)

private theorem step_remap_sim {P : Prog} (ctx : SlotAllocCtx P) {s s'A : AVM.State}
    {idx : Nat} (hidx : idx < P.fns.size) {k j : Nat}
    (hk : k < (ctx.slice hidx).size) (hj : j < (ctx.b hidx).pre.size)
    {dfPre : Array Bool} {pcA : Array (Option UInt64)} {peA : Array (Option Slot)}
    {ins ins' : Instr} {d0 d1 argB retB resB : Slot}
    (hs_pc : s.pc = P.fns[idx].entry.toNat + k) (hs'_pc : s'A.pc = (ctx.fn' hidx).entry.toNat + j)
    (hs_rc : s.retCount = P.fns[idx].retCount.toNat)
    (hs'_rc : s'A.retCount = P.fns[idx].retCount.toNat)
    (hmem : s.mem = s'A.mem) (hins : ins = (ctx.slice hidx)[k]'hk)
    (hc' : ctx.P'.code[s'A.pc]? =
      some (remapInstr (ctx.b hidx).pcMap P.fns[idx].entry.toNat (ctx.fn' hidx).entry.toNat ins'))
    (hfrA : CertFrameRel P.fns[idx].numSlots.toNat (ctx.fn' hidx).numSlots.toNat
      ((ctx.liveIn hidx).getD k #[]) ((ctx.cmap hidx).getD k #[])
      ((certAt ctx hidx).vConst.getD k #[]) dfPre pcA peA s.frame s'A.frame)
    (hstk : StackRel_S ctx s.retCount s.stk s'A.stk) (hd0_eq : d0 = (instrDef0? ins').getD 0)
    (_hd1_eq : d1 = (instrDef1? ins').getD 0) (_hargB : argB = (instrCallBases ins').1)
    (_hretB : retB = (instrCallBases ins').2) (_hresB : resB = instrRetBase ins')
    (hwf' : ins'.wf P.fns { P.fns[idx] with numSlots := (ctx.b hidx).newNumSlots } = true)
    (heq : ins' = remapSlots (fun u => ((ctx.cmap hidx).getD k #[]).getD u.toNat 0)
      d0 d1 argB retB resB ins)
    (hmat : forEachUse P.fns P.fns[idx] ins
      (fun u => !(dfPre.getD (UInt16.ofNat u).toNat false)) = true)
    (hextra : checkExtraOperands P.fns P.fns[idx] ins
      ((ctx.cmap hidx).getD k #[]) d0 d1 argB resB = true)
    (htgt_ok : match instrTgt? ins' with
      | none => true
      | some tgt => P.fns[idx].entry.toNat ≤ tgt.toNat ∧
        tgt.toNat - P.fns[idx].entry.toNat < (ctx.slice hidx).size)
    (hfall : if k + 1 < (ctx.slice hidx).size then
      (isTerm ins' || (ctx.b hidx).pcMap.getD (k + 1) 0 == j + 1) else isTerm ins')
    (hsucc_all : ∀ t, t ∈ instrSuccs P.fns[idx].entry.toNat (ctx.slice hidx).size k ins →
      t < (ctx.slice hidx).size ∧
      checkCertSuccEdge P.fns P.fns[idx].numSlots.toNat (ctx.fn' hidx).numSlots.toNat
        (ctx.liveIn hidx) (ctx.cmap hidx) (certAt ctx hidx) ins ((ctx.cmap hidx).getD k #[]) dfPre
        (nextOutVC P.fns ((certAt ctx hidx).vConst.getD k #[]) ins)
        (nextOutPhys P.fns pcA peA ins').1 (nextOutPhys P.fns pcA peA ins').2
        false false d0 d1 retB t = true) :
    (∃ res m, AVM.step P s = .done res m ∧ AVM.step ctx.P' s'A = .done res m) ∨
    (AVM.step P s = .trap) ∨
    (∃ s₁ s₁', AVM.step P s = .next s₁ ∧ AVM.step ctx.P' s'A = .next s₁' ∧
      StateRel_S ctx s₁ s₁') := by
  have ⟨hc, hwf_ins⟩ := ctx.code_get hidx hk; have huse := ctx.liveUse_at hidx hk
  rw [← hins] at hc hwf_ins huse
  let row := (ctx.cmap hidx).getD k #[]; let fn := P.fns[idx]; let fn' := ctx.fn' hidx
  have hstepP : AVM.step P s = AVM.dstep P ins.sem s := by unfold AVM.step; rw [hs_pc, hc]
  have hstepP' : AVM.step ctx.P' s'A =
      AVM.dstep ctx.P' (saDescrRemapTgt (ctx.b hidx).pcMap fn.entry.toNat fn'.entry.toNat
        (saDescrRemap (fun u => row.getD u.toNat 0) d0 d1 argB retB resB ins.sem)) s'A := by
    unfold AVM.step; rw [hc']; dsimp only; rw [sa_sem_remapInstr, heq, sa_sem_remapSlots]
  have hdwf : saDescrSlotWf P.fns fn ins.sem = true := saDescrSlotWf_of_wf hwf_ins
  have hdwf' : saDescrSlotWf P.fns { fn with numSlots := (ctx.b hidx).newNumSlots }
      (saDescrRemap (fun u => row.getD u.toNat 0) d0 d1 argB retB resB ins.sem) = true := by
    have h := saDescrSlotWf_of_wf hwf'; rwa [heq, sa_sem_remapSlots] at h
  have hd0_sem : d0 = (saDescrDef0? (saDescrRemap (fun u => row.getD u.toNat 0)
      d0 d1 argB retB resB ins.sem)).getD 0 := by
    have hdi : instrDef0? ins' = saDescrDef0? ins'.sem := instrDef0?_eq_descr ins'
    conv => lhs; rw [hd0_eq, hdi, heq, sa_sem_remapSlots]
  rw [sa_forEachUse_eq_descr] at huse hmat
  have hmat_d := forEachUse_dfPre_ofNat P.fns fn ins dfPre hdwf hmat
  rw [sa_checkExtra_eq_descr] at hextra
  rw [heq, sa_instrTgt?_eq_descr] at htgt_ok
  have hisTerm_eq : isTerm ins' = isTerm ins := by rw [heq]; cases ins <;> rfl
  rw [hisTerm_eq, sa_isTerm_eq_descr] at hfall
  have hsucc_d : ∀ t, t ∈ saDescrSuccs fn.entry.toNat (ctx.slice hidx).size k ins.sem →
      t < (ctx.slice hidx).size ∧
      checkCertSuccEdge P.fns fn.numSlots.toNat (ctx.fn' hidx).numSlots.toNat
        (ctx.liveIn hidx) (ctx.cmap hidx) (certAt ctx hidx) ins row dfPre
        (nextOutVC P.fns ((certAt ctx hidx).vConst.getD k #[]) ins)
        (nextOutPhys P.fns pcA peA ins').1 (nextOutPhys P.fns pcA peA ins').2
        false false d0 d1 retB t = true := by
    intro t ht; rw [← sa_instrSuccs_eq_descr] at ht; exact hsucc_all t ht
  have hlive_d : ∀ t, t ∈ saDescrSuccs fn.entry.toNat (ctx.slice hidx).size k ins.sem →
      ∀ v, v < fn.numSlots.toNat → ((ctx.liveIn hidx).getD t #[]).getD v false = true →
        saDescrIsDefSlot P.fns v ins.sem = false →
        ((ctx.liveIn hidx).getD k #[]).getD v false = true := by
    intro t ht; rw [← sa_instrSuccs_eq_descr] at ht
    have hls := ctx.liveSucc_at hidx hk (s := t)
      (by dsimp only [fn] at ht; rw [hins] at ht; exact ht)
    have hl3 := hls.2.2; rw [← hins] at hl3
    exact fun v hv hlt hnd => hl3 v hv hlt (by rwa [sa_isDefSlot_eq_descr])
  have hns'_eq : fn'.numSlots.toNat = (ctx.b hidx).newNumSlots.toNat :=
    congrArg UInt16.toNat (ctx.fn'_info hidx).2.2.2.2.1
  have hfall_ok : saDescrIsTerm ins.sem = false →
      k + 1 < (ctx.slice hidx).size ∧ (ctx.b hidx).pcMap.getD (k + 1) 0 = j + 1 := by
    intro hnt
    by_cases hk1 : k + 1 < (ctx.slice hidx).size
    · simp only [hk1, ↓reduceIte, hnt, Bool.false_or, beq_iff_eq] at hfall; exact ⟨hk1, hfall⟩
    · simp only [hk1, ↓reduceIte, hnt] at hfall; cases hfall
  have htgt_u32 : ∀ tgt, saDescrTgt? ins.sem = some tgt →
      fn.entry.toNat ≤ tgt.toNat ∧ tgt.toNat - fn.entry.toNat < (ctx.slice hidx).size ∧
      (UInt32.ofNat (fn'.entry.toNat +
        (ctx.b hidx).pcMap.getD (tgt.toNat - fn.entry.toNat) 0)).toNat =
        fn'.entry.toNat + (ctx.b hidx).pcMap.getD (tgt.toNat - fn.entry.toNat) 0 := by
    intro tgt ht
    have ht_rem : saDescrTgt? (saDescrRemap (fun u => row.getD u.toNat 0)
        d0 d1 argB retB resB ins.sem) = some tgt := by
      rw [← sa_sem_remapSlots, ← sa_instrTgt?_eq_descr, sa_instrTgt?_eq_descr, sa_sem_remapSlots]
      have hti : ∀ d, saDescrTgt? (saDescrRemap (fun u => row.getD u.toNat 0)
          d0 d1 argB retB resB d) = saDescrTgt? d := fun d => by
        cases d with | br c _ => cases c <;> rfl | _ => rfl
      rw [hti, ht]
    rw [sa_sem_remapSlots, ht_rem] at htgt_ok
    have hlt32 := ctx.tot_entry_lt32 hidx (ctx.cmap_ok_at hidx htgt_ok.2).1
    exact ⟨htgt_ok.1, htgt_ok.2, by rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt hlt32]⟩
  have hpc1 : s.pc + 1 = fn.entry.toNat + (k + 1) := by dsimp only [fn]; omega
  have hpc1' : (ctx.b hidx).pcMap.getD (k + 1) 0 = j + 1 →
      s'A.pc + 1 = fn'.entry.toNat + (ctx.b hidx).pcMap.getD (k + 1) 0 := fun h => by
    dsimp only [fn'] at h ⊢; omega
  have mkSet1 : ∀ {sd0 : Slot} (val : UInt64),
      saDescrIsTerm ins.sem = false → saDescrDef0? ins.sem = some sd0 →
      saDescrDef1? ins.sem = none →
      sd0.toNat < fn.numSlots.toNat → d0.toNat < (ctx.b hidx).newNumSlots.toNat →
      AVM.dstep P ins.sem s =
        .next { s with pc := s.pc + 1, frame := AVM.frameSet s.frame sd0 val } →
      (∀ imm, ins' = .movI d0 imm → val = imm) →
      (∀ a', (ins' = .mov d0 a' ∨ ins' = .zext d0 a') →
        a'.toNat < fn'.numSlots.toNat ∧ val = s'A.frame.getD a'.toNat 0) →
      StateRel_S ctx { s with pc := s.pc + 1, frame := AVM.frameSet s.frame sd0 val }
        { s'A with pc := s'A.pc + 1, frame := AVM.frameSet s'A.frame d0 val } := by
    intro sd0 val hnt h0 h1 hsd hd hdstep hmovI hcopy
    obtain ⟨hk1, hpm1⟩ := hfall_ok hnt
    have hms := saDescrSuccs_fall (e := fn.entry.toNat) hnt hk1
    have hms_i : k + 1 ∈ instrSuccs fn.entry.toNat (ctx.slice hidx).size k ins := by
      rwa [sa_instrSuccs_eq_descr]
    have h0i : instrDef0? ins = some sd0 := by rwa [instrDef0?_eq_descr]
    have h1i : instrDef1? ins = none := by rwa [instrDef1?_eq_descr]
    have h0'i : instrDef0? ins' = some d0 := by
      rw [heq, instrDef0?_eq_descr, sa_sem_remapSlots]; exact saDescrDef0?_remap_of_some hd0_sem h0
    have h1'i : instrDef1? ins' = none := by
      rw [heq, instrDef1?_eq_descr, sa_sem_remapSlots]; exact saDescrDef1?_remap_of_none h1
    exact finish_set1 ctx hidx hk hk1 hins hpc1 (hpc1' hpm1) hs_rc hs'_rc hmem hfrA hstk
      h0i h1i h0'i h1'i hsd (hns'_eq ▸ hd) hms_i
      (frameSet_val_eq_of_evalConst hwf_ins hfrA.f_len hfrA.vc_ok h0i hdstep)
      hmovI hcopy (hsucc_d _ hms).2
  have mkSet1_other : ∀ {sd0 : Slot} (val : UInt64),
      saDescrIsTerm ins.sem = false → saDescrDef0? ins.sem = some sd0 →
      saDescrDef1? ins.sem = none →
      (∀ x y, ins.sem ≠ .const x y) → (∀ f x y, ins.sem ≠ .un f x y) →
      sd0.toNat < fn.numSlots.toNat → d0.toNat < (ctx.b hidx).newNumSlots.toNat →
      AVM.dstep P ins.sem s =
        .next { s with pc := s.pc + 1, frame := AVM.frameSet s.frame sd0 val } →
      StateRel_S ctx { s with pc := s.pc + 1, frame := AVM.frameSet s.frame sd0 val }
        { s'A with pc := s'A.pc + 1, frame := AVM.frameSet s'A.frame d0 val } := by
    intro sd0 val hnt h0 h1 hnc hnu hsd hd hdstep
    refine mkSet1 val hnt h0 h1 hsd hd hdstep ?_ ?_
    · intro imm him; rw [heq] at him
      obtain ⟨sd', him_ins, _⟩ := remapSlots_movI_eq him
      exact absurd (by rw [him_ins]; rfl) (hnc sd' imm)
    · intro a' hcp; rw [heq] at hcp
      obtain ⟨sd', a0, hcp_ins, _⟩ := remapSlots_copy_eq hcp
      rcases hcp_ins with hcp' | hcp' <;> exact absurd (by rw [hcp']; rfl) (hnu id sd' a0)
  have mkSame : ∀ (m1 : Mem 64),
      saDescrIsTerm ins.sem = false → saDescrDef0? ins.sem = none →
      (∀ f a r, ins.sem ≠ .call f a r) →
      (∀ t i a r ar rc, ins.sem ≠ .callTable t i a r ar rc) →
      StateRel_S ctx { s with pc := s.pc + 1, mem := m1 }
        { s'A with pc := s'A.pc + 1, mem := m1 } := by
    intro m1 hnt h0 hnc hnct
    obtain ⟨hk1, hpm1⟩ := hfall_ok hnt
    have hms := saDescrSuccs_fall (e := fn.entry.toNat) hnt hk1
    have hms_i : k + 1 ∈ instrSuccs fn.entry.toNat (ctx.slice hidx).size k ins := by
      rwa [sa_instrSuccs_eq_descr]
    have h0i : instrDef0? ins = none := by rwa [instrDef0?_eq_descr]
    have h0'i : instrDef0? ins' = none := by
      rw [heq, instrDef0?_eq_descr, sa_sem_remapSlots]; exact saDescrDef0?_remap_of_none h0
    have hnc_i : ∀ f a r, ins ≠ .call f a r := fun f a r h => hnc f a r (by rw [h]; rfl)
    have hnct_i : ∀ t i a r ar rc, ins ≠ .callTable t i a r ar rc :=
      fun t i a r ar rc h => hnct t i a r ar rc (by rw [h]; rfl)
    exact finish_same ctx hidx hk hk1 hins hpc1 (hpc1' hpm1) hs_rc hs'_rc hfrA hstk
      h0i hnc_i hnct_i h0'i (heq ▸ remapSlots_ne_call hnc_i)
      (heq ▸ remapSlots_ne_callTable hnct_i) hms_i (hsucc_d _ hms).2
  have mkCond : ∀ {tgt : UInt32} (cond : Bool),
      saDescrIsTerm ins.sem = false → saDescrTgt? ins.sem = some tgt →
      saDescrDef0? ins.sem = none → (∀ f a r, ins.sem ≠ .call f a r) →
      (∀ t i a r ar rc, ins.sem ≠ .callTable t i a r ar rc) →
      StateRel_S ctx { s with pc := if cond then tgt.toNat else s.pc + 1 }
        { s'A with pc := if cond then (UInt32.ofNat (fn'.entry.toNat +
            (ctx.b hidx).pcMap.getD (tgt.toNat - fn.entry.toNat) 0)).toNat else s'A.pc + 1 } := by
    intro tgt cond hnt ht h0 hnc hnct
    obtain ⟨hk1, hpm1⟩ := hfall_ok hnt; obtain ⟨hle_e, hoff_lt, htgt_nat⟩ := htgt_u32 tgt ht
    have h0i : instrDef0? ins = none := by rwa [instrDef0?_eq_descr]
    have h0'i : instrDef0? ins' = none := by
      rw [heq, instrDef0?_eq_descr, sa_sem_remapSlots]; exact saDescrDef0?_remap_of_none h0
    have hnc_i : ∀ f a r, ins ≠ .call f a r := fun f a r h => hnc f a r (by rw [h]; rfl)
    have hnct_i : ∀ t i a r ar rc, ins ≠ .callTable t i a r ar rc :=
      fun t i a r ar rc h => hnct t i a r ar rc (by rw [h]; rfl)
    cases cond
    · simp only [Bool.false_eq_true, ↓reduceIte]; rw [← hmem]
      have hms := saDescrSuccs_fall (e := fn.entry.toNat) hnt hk1
      exact finish_same ctx hidx hk hk1 hins hpc1 (hpc1' hpm1) hs_rc hs'_rc hfrA hstk
        h0i hnc_i hnct_i h0'i (heq ▸ remapSlots_ne_call hnc_i)
        (heq ▸ remapSlots_ne_callTable hnct_i) (by rwa [sa_instrSuccs_eq_descr]) (hsucc_d _ hms).2
    · simp only [↓reduceIte]; rw [← hmem]
      have hms := saDescrSuccs_tgt (e := fn.entry.toNat) (n := (ctx.slice hidx).size) (k := k) ht
      exact finish_same ctx hidx hk hoff_lt hins
        (by dsimp only [fn] at hle_e ⊢; omega) htgt_nat hs_rc hs'_rc hfrA hstk
        h0i hnc_i hnct_i h0'i (heq ▸ remapSlots_ne_call hnc_i)
        (heq ▸ remapSlots_ne_callTable hnct_i) (by rwa [sa_instrSuccs_eq_descr]) (hsucc_d _ hms).2
  rw [hstepP, hstepP']
  generalize hd_eq : ins.sem = d
  rw [hd_eq] at huse hmat_d hextra hdwf hdwf' hd0_sem hsucc_d hlive_d
  rw [hd_eq] at hfall_ok htgt_u32 mkSet1 mkSet1_other mkSame mkCond
  cases d with
  | const dst v =>
    simp only [saDescrRemap, saDescrSlotWf, decide_eq_true_eq] at hdwf hdwf'
    refine Or.inr (Or.inr ⟨_, _, rfl, rfl, mkSet1 v rfl rfl rfl hdwf hdwf' rfl ?_ ?_⟩)
    · intro imm him; rw [heq] at him
      obtain ⟨_, him_ins, _⟩ := remapSlots_movI_eq him; rw [him_ins] at hd_eq; cases hd_eq; rfl
    · intro a' hcp; rw [heq] at hcp
      obtain ⟨_, _, hcp_ins, _⟩ := remapSlots_copy_eq hcp
      rcases hcp_ins with h1 | h1 <;> rw [h1] at hd_eq <;> cases hd_eq
  | un f dst a =>
    simp only [saDescrRemap, saDescrSlotWf, saDescrForEachUse, Bool.and_eq_true,
      decide_eq_true_eq] at hdwf hdwf' huse hmat_d
    dsimp only [AVM.dstep, saDescrRemap, saDescrRemapTgt]
    have ha_eq := certFrameRel_get hfrA hdwf.2 huse (by simpa using hmat_d); rw [← ha_eq]
    refine Or.inr (Or.inr ⟨_, _, rfl, rfl, mkSet1 _ rfl rfl rfl hdwf.1 hdwf'.1 rfl ?_ ?_⟩)
    · intro imm him; rw [heq] at him
      obtain ⟨_, him_ins, _⟩ := remapSlots_movI_eq him; rw [him_ins] at hd_eq; cases hd_eq
    · intro a' hcp; rw [heq] at hcp
      obtain ⟨_, _, hcp_ins, _, ha0⟩ := remapSlots_copy_eq hcp
      rcases hcp_ins with h1 | h1 <;> rw [h1] at hd_eq <;> cases hd_eq <;>
        exact ⟨by rw [ha0]; exact hns'_eq ▸ hdwf'.2, by simp only [id, ha0]; exact ha_eq⟩
  | bin f dst a b =>
    simp only [saDescrRemap, saDescrSlotWf, saDescrForEachUse, Bool.and_eq_true,
      decide_eq_true_eq] at hdwf hdwf' huse hmat_d
    dsimp only [AVM.dstep, saDescrRemap, saDescrRemapTgt]
    rw [← certFrameRel_get hfrA hdwf.1.2 huse.1 (by simpa using hmat_d.1),
      ← certFrameRel_get hfrA hdwf.2 huse.2 (by simpa using hmat_d.2)]
    exact Or.inr (Or.inr ⟨_, _, rfl, rfl, mkSet1_other _ rfl rfl rfl
      (fun _ _ h => by cases h) (fun _ _ _ h => by cases h) hdwf.1.1 hdwf'.1.1 rfl⟩)
  | binI f dst a imm =>
    simp only [saDescrRemap, saDescrSlotWf, saDescrForEachUse, Bool.and_eq_true,
      decide_eq_true_eq] at hdwf hdwf' huse hmat_d
    dsimp only [AVM.dstep, saDescrRemap, saDescrRemapTgt]
    rw [← certFrameRel_get hfrA hdwf.2 huse (by simpa using hmat_d)]
    exact Or.inr (Or.inr ⟨_, _, rfl, rfl, mkSet1_other _ rfl rfl rfl
      (fun _ _ h => by cases h) (fun _ _ _ h => by cases h) hdwf.1 hdwf'.1 rfl⟩)
  | binTrap f dst a b =>
    simp only [saDescrRemap, saDescrSlotWf, saDescrForEachUse, Bool.and_eq_true,
      decide_eq_true_eq] at hdwf hdwf' huse hmat_d
    dsimp only [AVM.dstep, saDescrRemap, saDescrRemapTgt]
    rw [← certFrameRel_get hfrA hdwf.1.2 huse.1 (by simpa using hmat_d.1),
      ← certFrameRel_get hfrA hdwf.2 huse.2 (by simpa using hmat_d.2)]
    cases hf : f (AVM.frameGet s.frame a) (AVM.frameGet s.frame b) with
    | none => exact Or.inr (Or.inl rfl)
    | some v => exact Or.inr (Or.inr ⟨_, _, rfl, rfl, mkSet1_other v rfl rfl rfl
        (fun _ _ h => by cases h) (fun _ _ _ h => by cases h)
        hdwf.1.1 hdwf'.1.1 (by dsimp only [AVM.dstep]; rw [hf])⟩)
  | tern f dst a b c =>
    dsimp only [saDescrRemap, saDescrSlotWf, saDescrForEachUse] at hdwf hdwf' huse hmat_d
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hdwf hdwf' huse hmat_d
    dsimp only [AVM.dstep, saDescrRemap, saDescrRemapTgt]
    rw [← certFrameRel_get hfrA hdwf.1.1.2 huse.1.1 (by simpa using hmat_d.1.1),
      ← certFrameRel_get hfrA hdwf.1.2 huse.1.2 (by simpa using hmat_d.1.2),
      ← certFrameRel_get hfrA hdwf.2 huse.2 (by simpa using hmat_d.2)]
    exact Or.inr (Or.inr ⟨_, _, rfl, rfl, mkSet1_other _ rfl rfl rfl
      (fun _ _ h => by cases h) (fun _ _ _ h => by cases h) hdwf.1.1.1 hdwf'.1.1.1 rfl⟩)
  | bin2 f sd0 sd1 a b =>
    dsimp only [saDescrRemap, saDescrSlotWf, saDescrForEachUse] at hdwf hdwf' huse hmat_d
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hdwf hdwf' huse hmat_d
    have hdist : if sd0 = sd1 then d0 = d1 else d0 ≠ d1 := by
      dsimp only [saDescrExtra] at hextra
      by_cases he : sd0 = sd1 <;> simp [he] at hextra ⊢ <;> exact hextra
    dsimp only [AVM.dstep, saDescrRemap, saDescrRemapTgt]
    rw [← certFrameRel_get hfrA hdwf.1.2 huse.1 (by simpa using hmat_d.1),
      ← certFrameRel_get hfrA hdwf.2 huse.2 (by simpa using hmat_d.2)]
    exact Or.inr (Or.inr ⟨_, _, rfl, rfl, step_remap_mkSet2 ctx hidx hk _ _ hs_pc
      hs'_pc hs_rc hs'_rc hmem hins hfrA hstk hns'_eq heq
      (by rw [hd_eq]; rfl) (by rw [hd_eq]; rfl) (by rw [hd_eq]; rfl) hdist
      hdwf.1.1.1 hdwf.1.1.2 hdwf'.1.1.1 hdwf'.1.1.2
      (hd_eq ▸ hfall_ok) (hd_eq ▸ hsucc_d) (hd_eq ▸ hlive_d)⟩)
  | tern2 f sd0 sd1 a b c =>
    dsimp only [saDescrRemap, saDescrSlotWf, saDescrForEachUse] at hdwf hdwf' huse hmat_d
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hdwf hdwf' huse hmat_d
    have hdist : if sd0 = sd1 then d0 = d1 else d0 ≠ d1 := by
      dsimp only [saDescrExtra] at hextra
      by_cases he : sd0 = sd1 <;> simp [he] at hextra ⊢ <;> exact hextra
    dsimp only [AVM.dstep, saDescrRemap, saDescrRemapTgt]
    rw [← certFrameRel_get hfrA hdwf.1.1.2 huse.1.1 (by simpa using hmat_d.1.1),
      ← certFrameRel_get hfrA hdwf.1.2 huse.1.2 (by simpa using hmat_d.1.2),
      ← certFrameRel_get hfrA hdwf.2 huse.2 (by simpa using hmat_d.2)]
    exact Or.inr (Or.inr ⟨_, _, rfl, rfl, step_remap_mkSet2 ctx hidx hk _ _ hs_pc
      hs'_pc hs_rc hs'_rc hmem hins hfrA hstk hns'_eq heq
      (by rw [hd_eq]; rfl) (by rw [hd_eq]; rfl) (by rw [hd_eq]; rfl) hdist
      hdwf.1.1.1.1 hdwf.1.1.1.2 hdwf'.1.1.1.1 hdwf'.1.1.1.2
      (hd_eq ▸ hfall_ok) (hd_eq ▸ hsucc_d) (hd_eq ▸ hlive_d)⟩)
  | ld bytes isBool dst a mask =>
    dsimp only [saDescrRemap, saDescrSlotWf, saDescrForEachUse] at hdwf hdwf' huse hmat_d
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hdwf hdwf' huse hmat_d
    dsimp only [AVM.dstep, saDescrRemap, saDescrRemapTgt]
    rw [← certFrameRel_get hfrA hdwf.2 huse (by simpa using hmat_d), congrArg AVM.memLoad hmem.symm]
    cases hld : AVM.memLoad s.mem bytes isBool (AVM.frameGet s.frame a) mask with
    | none => exact Or.inr (Or.inl rfl)
    | some v =>
      exact Or.inr (Or.inr ⟨_, _, rfl, rfl, mkSet1_other v rfl rfl rfl
        (fun _ _ h => by cases h) (fun _ _ _ h => by cases h)
        hdwf.1 hdwf'.1 (by dsimp only [AVM.dstep]; rw [hld])⟩)
  | st bytes v a =>
    dsimp only [saDescrSlotWf, saDescrForEachUse] at hdwf huse hmat_d
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hdwf huse hmat_d
    dsimp only [AVM.dstep, saDescrRemap, saDescrRemapTgt]
    rw [← certFrameRel_get hfrA hdwf.1 huse.1 (by simpa using hmat_d.1),
      ← certFrameRel_get hfrA hdwf.2 huse.2 (by simpa using hmat_d.2), ← hmem]
    cases AVM.memStore s.mem bytes (AVM.frameGet s.frame a) (AVM.frameGet s.frame v) <;>
      first | exact Or.inr (Or.inl rfl)
            | exact Or.inr (Or.inr ⟨_, _, rfl, rfl, mkSame _ rfl rfl (fun _ _ _ h => by cases h)
                (fun _ _ _ _ _ _ h => by cases h)⟩)
  | br cond tgt =>
    cases cond with
    | none =>
      obtain ⟨hle_e, hoff_lt, htgt_nat⟩ := htgt_u32 tgt rfl
      have hms := saDescrSuccs_tgt (e := fn.entry.toNat) (n := (ctx.slice hidx).size) (k := k)
        (d := .br none tgt) rfl
      have hms_i : tgt.toNat - fn.entry.toNat ∈
          instrSuccs fn.entry.toNat (ctx.slice hidx).size k ins := by
        rw [sa_instrSuccs_eq_descr, hd_eq]; exact hms
      have h0i : instrDef0? ins = none := by rw [instrDef0?_eq_descr, hd_eq]; rfl
      have hnc_i : ∀ f a r, ins ≠ .call f a r := fun f a r h => by rw [h] at hd_eq; cases hd_eq
      have hnct_i : ∀ t i a r ar rc, ins ≠ .callTable t i a r ar rc :=
        fun t i a r ar rc h => by rw [h] at hd_eq; cases hd_eq
      have h0'i : instrDef0? ins' = none := by
        rw [heq, instrDef0?_eq_descr, sa_sem_remapSlots, hd_eq]; rfl
      refine Or.inr (Or.inr ⟨_, _, rfl, rfl, ?_⟩)
      rw [← hmem]
      exact finish_same ctx hidx hk hoff_lt hins (by dsimp only [fn] at hle_e ⊢; omega)
        htgt_nat hs_rc hs'_rc hfrA hstk h0i hnc_i hnct_i h0'i
        (heq ▸ remapSlots_ne_call hnc_i) (heq ▸ remapSlots_ne_callTable hnct_i)
        hms_i (hsucc_d _ hms).2
    | some c =>
      dsimp only [saDescrSlotWf, saDescrForEachUse] at hdwf huse hmat_d
      simp only [decide_eq_true_eq] at hdwf huse hmat_d
      dsimp only [AVM.dstep, saDescrRemap, saDescrRemapTgt]
      rw [← certFrameRel_get hfrA hdwf huse (by simpa using hmat_d)]
      exact Or.inr (Or.inr ⟨_, _, rfl, rfl, mkCond _ rfl rfl rfl (fun _ _ _ h => by cases h)
        (fun _ _ _ _ _ _ h => by cases h)⟩)
  | call fnIdx argBase retBase =>
    have hins_c : ins = .call fnIdx argBase retBase := by
      cases hc_ins : ins <;> rw [hc_ins] at hd_eq <;> (try cases hd_eq) <;> rfl
    have hins'_c : ins' = .call fnIdx argB retB := by rw [heq, hins_c]; rfl
    obtain ⟨hk1, hpm1⟩ := hfall_ok rfl; dsimp only [saDescrRemap] at hdwf'
    dsimp only [fn] at hdwf hdwf' huse hextra hsucc_d hlive_d
    have hms := saDescrSuccs_fall (e := P.fns[idx].entry.toNat)
      (d := .call fnIdx argBase retBase) rfl hk1
    have hsc := (hsucc_d _ hms).2; rw [hins_c, hins'_c] at hsc
    exact Or.inr (Or.inr (step_kept_call ctx hidx hk1 hpm1 hs_pc hs'_pc hs_rc hs'_rc hmem hfrA hstk
      hdwf hdwf' huse hmat_d hextra hsc (hlive_d _ hms)))
  | callTable tblIdx idxSlot argBase retBase arity retCount =>
    have hins_c : ins = .callTable tblIdx idxSlot argBase retBase arity retCount := by
      cases hc_ins : ins <;> rw [hc_ins] at hd_eq <;> (try cases hd_eq) <;> rfl
    have hins'_c : ins' =
        .callTable tblIdx (row.getD idxSlot.toNat 0) argB retB arity retCount := by
      rw [heq, hins_c]; rfl
    obtain ⟨hk1, hpm1⟩ := hfall_ok rfl; dsimp only [saDescrRemap] at hdwf'
    dsimp only [fn] at hdwf hdwf' huse hextra hsucc_d hlive_d
    have hms := saDescrSuccs_fall (e := P.fns[idx].entry.toNat)
      (d := .callTable tblIdx idxSlot argBase retBase arity retCount) rfl hk1
    have hsc := (hsucc_d _ hms).2; rw [hins_c, hins'_c] at hsc
    dsimp only [saDescrRemap, saDescrRemapTgt]
    exact Or.inr (step_kept_callTable ctx hidx hk1 hpm1 rfl hs_pc hs'_pc hs_rc hs'_rc hmem hfrA hstk
      hdwf hdwf' huse hmat_d hextra hsc (hlive_d _ hms))
  | ret resBase =>
    rcases step_kept_ret ctx hidx hs_rc hs'_rc hmem hfrA hstk hdwf huse hmat_d hextra with h1 | h2
    · exact Or.inl h1
    · exact Or.inr (Or.inr h2)
  | trap => exact Or.inr (Or.inl rfl)
  | ldx bytes scale dst b i disp mask =>
    simp only [saDescrRemap, saDescrSlotWf, saDescrForEachUse, Bool.and_eq_true,
      decide_eq_true_eq] at hdwf hdwf' huse hmat_d
    dsimp only [AVM.dstep, saDescrRemap, saDescrRemapTgt]
    rw [← certFrameRel_get hfrA hdwf.1.2 huse.1 (by simpa using hmat_d.1),
      ← certFrameRel_get hfrA hdwf.2 huse.2 (by simpa using hmat_d.2),
      congrArg AVM.memLoad hmem.symm]
    cases hld : AVM.memLoad s.mem bytes false
        (AVM.frameGet s.frame b + (AVM.frameGet s.frame i <<< scale) + disp) mask with
    | none => exact Or.inr (Or.inl rfl)
    | some v => exact Or.inr (Or.inr ⟨_, _, rfl, rfl, mkSet1_other v rfl rfl rfl
        (fun _ _ h => by cases h) (fun _ _ _ h => by cases h) hdwf.1.1 hdwf'.1.1
        (by dsimp only [AVM.dstep]; rw [hld])⟩)
  | stx bytes scale v b i disp =>
    simp only [saDescrSlotWf, saDescrForEachUse, Bool.and_eq_true,
      decide_eq_true_eq] at hdwf huse hmat_d
    dsimp only [AVM.dstep, saDescrRemap, saDescrRemapTgt]
    rw [← certFrameRel_get hfrA hdwf.1.1 huse.1.1 (by simpa using hmat_d.1.1),
      ← certFrameRel_get hfrA hdwf.1.2 huse.1.2 (by simpa using hmat_d.1.2),
      ← certFrameRel_get hfrA hdwf.2 huse.2 (by simpa using hmat_d.2), ← hmem]
    cases AVM.memStore s.mem bytes
        (AVM.frameGet s.frame b + (AVM.frameGet s.frame i <<< scale) + disp)
        (AVM.frameGet s.frame v) <;>
      first | exact Or.inr (Or.inl rfl)
            | exact Or.inr (Or.inr ⟨_, _, rfl, rfl, mkSame _ rfl rfl
                (fun _ _ _ h => by cases h) (fun _ _ _ _ _ _ h => by cases h)⟩)
  | ldd bytes dst b disp mask =>
    simp only [saDescrRemap, saDescrSlotWf, saDescrForEachUse, Bool.and_eq_true,
      decide_eq_true_eq] at hdwf hdwf' huse hmat_d
    dsimp only [AVM.dstep, saDescrRemap, saDescrRemapTgt]
    rw [← certFrameRel_get hfrA hdwf.2 huse (by simpa using hmat_d), congrArg AVM.memLoad hmem.symm]
    cases hld : AVM.memLoad s.mem bytes false (AVM.frameGet s.frame b + disp) mask with
    | none => exact Or.inr (Or.inl rfl)
    | some v => exact Or.inr (Or.inr ⟨_, _, rfl, rfl, mkSet1_other v rfl rfl rfl
        (fun _ _ h => by cases h) (fun _ _ _ h => by cases h) hdwf.1 hdwf'.1
        (by dsimp only [AVM.dstep]; rw [hld])⟩)
  | std bytes v b disp =>
    simp only [saDescrSlotWf, saDescrForEachUse, Bool.and_eq_true,
      decide_eq_true_eq] at hdwf huse hmat_d
    dsimp only [AVM.dstep, saDescrRemap, saDescrRemapTgt]
    rw [← certFrameRel_get hfrA hdwf.1 huse.1 (by simpa using hmat_d.1),
      ← certFrameRel_get hfrA hdwf.2 huse.2 (by simpa using hmat_d.2), ← hmem]
    cases AVM.memStore s.mem bytes (AVM.frameGet s.frame b + disp) (AVM.frameGet s.frame v) <;>
      first | exact Or.inr (Or.inl rfl)
            | exact Or.inr (Or.inr ⟨_, _, rfl, rfl, mkSame _ rfl rfl
                (fun _ _ _ h => by cases h) (fun _ _ _ _ _ _ h => by cases h)⟩)
  | brc p a b tgt =>
    simp only [saDescrSlotWf, saDescrForEachUse, Bool.and_eq_true,
      decide_eq_true_eq] at hdwf huse hmat_d
    dsimp only [AVM.dstep, saDescrRemap, saDescrRemapTgt]
    rw [← certFrameRel_get hfrA hdwf.1 huse.1 (by simpa using hmat_d.1),
      ← certFrameRel_get hfrA hdwf.2 huse.2 (by simpa using hmat_d.2)]
    exact Or.inr (Or.inr ⟨_, _, rfl, rfl, mkCond _ rfl rfl rfl
      (fun _ _ _ h => by cases h) (fun _ _ _ _ _ _ h => by cases h)⟩)
  | brcI p a imm tgt =>
    simp only [saDescrSlotWf, saDescrForEachUse, decide_eq_true_eq] at hdwf huse hmat_d
    dsimp only [AVM.dstep, saDescrRemap, saDescrRemapTgt]
    rw [← certFrameRel_get hfrA hdwf huse (by simpa using hmat_d)]
    exact Or.inr (Or.inr ⟨_, _, rfl, rfl, mkCond _ rfl rfl rfl
      (fun _ _ _ h => by cases h) (fun _ _ _ _ _ _ h => by cases h)⟩)
  | brv p b i tgt =>
    simp only [saDescrSlotWf, saDescrForEachUse, Bool.and_eq_true,
      decide_eq_true_eq] at hdwf huse hmat_d
    dsimp only [AVM.dstep, saDescrRemap, saDescrRemapTgt]
    rw [← certFrameRel_get hfrA hdwf.1 huse.1 (by simpa using hmat_d.1),
      ← certFrameRel_get hfrA hdwf.2 huse.2 (by simpa using hmat_d.2),
      congrArg AVM.memLoad hmem.symm]
    cases AVM.memLoad s.mem 1 false (AVM.frameGet s.frame b + AVM.frameGet s.frame i) 0xff with
    | none => exact Or.inr (Or.inl rfl)
    | some v => exact Or.inr (Or.inr ⟨_, _, rfl, rfl, mkCond (p v) rfl rfl rfl
        (fun _ _ _ h => by cases h) (fun _ _ _ _ _ _ h => by cases h)⟩)
  | incbr i lim tgt =>
    exact step_remap_incbr ctx hidx hk hs_pc hs'_pc hs_rc hs'_rc hmem hins hwf_ins hfrA hstk
      hns'_eq heq hd_eq hd0_sem hdwf hdwf' huse hmat_d hextra hfall_ok htgt_u32 hsucc_d
  | stackAddr dst off =>
    simp only [saDescrRemap, saDescrSlotWf, decide_eq_true_eq] at hdwf hdwf'
    dsimp only [AVM.dstep, saDescrRemap, saDescrRemapTgt]
    rw [slotAllocCtx_evalSp_eq ctx hidx hk hj hs_pc hs'_pc hstk]
    exact Or.inr (Or.inr ⟨_, _, rfl, rfl, mkSet1_other _ rfl rfl rfl
      (fun _ _ h => by cases h) (fun _ _ _ h => by cases h) hdwf hdwf' rfl⟩)

private theorem checkFnSlotAlloc_skip {P : Prog} (ctx : SlotAllocCtx P) {s s' : AVM.State}
    {idx : Nat} (hidx : idx < P.fns.size) {k : Nat} (hk : k < (ctx.slice hidx).size)
    (hk1 : k + 1 < (ctx.slice hidx).size)
    (hs_pc : s.pc = P.fns[idx].entry.toNat + k)
    (hs'_pc : s'.pc = (ctx.fn' hidx).entry.toNat + (ctx.b hidx).pcMap.getD k 0)
    (hpm_eq : (ctx.b hidx).pcMap.getD (k + 1) 0 = (ctx.b hidx).pcMap.getD k 0)
    (hs_rc : s.retCount = P.fns[idx].retCount.toNat)
    (hs'_rc : s'.retCount = P.fns[idx].retCount.toNat) (hmem : s.mem = s'.mem)
    (hfr : CertFrameRel P.fns[idx].numSlots.toNat (ctx.fn' hidx).numSlots.toNat
      ((ctx.liveIn hidx).getD k #[]) ((ctx.cmap hidx).getD k #[])
      ((certAt ctx hidx).vConst.getD k #[]) ((certAt ctx hidx).defd.getD k #[])
      ((certAt ctx hidx).pConst.getD k #[]) ((certAt ctx hidx).pEq.getD k #[]) s.frame s'.frame)
    (hstk : StackRel_S ctx s.retCount s.stk s'.stk)
    (hstep : (let vc := (certAt ctx hidx).vConst.getD k #[]
      let df := (certAt ctx hidx).defd.getD k #[]
      let pc := (certAt ctx hidx).pConst.getD k #[]
      let pe := (certAt ctx hidx).pEq.getD k #[]
      let ins := (ctx.slice hidx)[k]'hk
      let cDir := constBranchDir (fun s => vc.getD s.toNat none) ins
      let canSkip := cDir == some false || (isCopyInstr ins).isSome ||
        (evalConstInstr (fun s => vc.getD s.toNat none) ins).isSome
      let outVC := if cDir == some false then vc else nextOutVC P.fns vc ins
      canSkip && checkCertSuccEdge P.fns P.fns[idx].numSlots.toNat (ctx.fn' hidx).numSlots.toNat
        (ctx.liveIn hidx) (ctx.cmap hidx) (certAt ctx hidx) ins ((ctx.cmap hidx).getD k #[])
        df outVC pc pe true false 0 0 0 (k + 1)) = true) :
    ∃ s₁, AVM.step P s = .next s₁ ∧ StateRel_S ctx s₁ s' := by
  have ⟨hc, hwf_ins⟩ := ctx.code_get hidx hk; have huse := ctx.liveUse_at hidx hk
  let ins := (ctx.slice hidx)[k]'hk
  let vc := (certAt ctx hidx).vConst.getD k #[]
  let pc := (certAt ctx hidx).pConst.getD k #[]
  dsimp only at hstep
  have hins_s : (ctx.slice hidx)[k]'hk = ins := rfl
  have hvc_s : (certAt ctx hidx).vConst.getD k #[] = vc := rfl
  have hpc_s : (certAt ctx hidx).pConst.getD k #[] = pc := rfl
  rw [hins_s] at hc hwf_ins huse
  simp only [hins_s, hvc_s, hpc_s, Bool.and_eq_true] at hstep
  obtain ⟨hcan, hedge⟩ := hstep
  by_cases hcb : constBranchDir (fun s => vc.getD s.toNat none) ins = some false
  · obtain ⟨h0, _, hnt, hnc_sem, hnd, tgt, htgt, hdstep⟩ :=
      constBranchDir_spec P.fns P.fns[idx] (P := P) hwf_ins hfr.f_len
        (fun v c hv h => hfr.vc_ok v hv c h) hcb
    have hnt_d : saDescrIsTerm ins.sem = false := by rwa [← sa_isTerm_eq_descr]
    have hms : k + 1 ∈ instrSuccs P.fns[idx].entry.toNat (ctx.slice hidx).size k ins := by
      rw [sa_instrSuccs_eq_descr]; exact saDescrSuccs_fall hnt_d hk1
    have hls := ctx.liveSucc_at hidx hk (s := k + 1) (hins_s.symm ▸ hms)
    have hlback := hls.2.2; rw [hins_s] at hlback
    have hstepP : AVM.step P s = .next { s with pc := P.fns[idx].entry.toNat + (k + 1) } := by
      (conv => lhs; unfold AVM.step; rw [hs_pc, hc]; dsimp only); rw [hdstep]; simp; omega
    have hsk_cp : isCopyInstr ins = none := by
      cases hins' : ins with
      | mov _ _ | zext _ _ => rw [hins'] at hcb; cases hcb
      | _ => rfl
    have hnc_i : ∀ fn a r, ins ≠ .call fn a r := fun fn a r h => hnc_sem fn a r (by rw [h]; rfl)
    have hnct_i : ∀ t i a r ar rc, ins ≠ .callTable t i a r ar rc := fun t i a r ar rc h => by
      rw [h] at htgt; cases htgt
    simp only [hcb] at hedge
    exact ⟨_, hstepP, certRel_of_edge_same ctx hidx hk1
      ⟨rfl, rfl, hs_rc⟩ ⟨by rw [hs'_pc, hpm_eq], rfl, hs'_rc⟩ hmem hstk hfr.f_len hfr.f'_len
      h0 hnc_i hnct_i (fun _ => hsk_cp) hfr
      (fun v c hv h => hfr.vc_ok v hv c h)
      (fun p c hp h => hfr.pc_ok p hp c h)
      (fun p q hp hpe => ⟨hfr.pe_lt p hp q hpe, hfr.pe_ok p hp q hpe⟩)
      (fun v hv hlv => hlback v hv hlv (hnd v)) hedge⟩
  · have hcbF : (constBranchDir (fun s => vc.getD s.toNat none) ins == some false) = false :=
      beq_false_of_ne hcb
    simp only [hcbF, Bool.false_or, Bool.or_eq_true] at hcan
    simp only [hcbF, Bool.false_eq_true, ↓reduceIte] at hedge
    cases hcp : isCopyInstr ins with
    | some pair =>
      rcases pair with ⟨d, a⟩
      obtain ⟨hsem, hdef, hfu, _, hwf_cp⟩ :=
        sa_isCopyInstr_spec (fns := P.fns) (fn := P.fns[idx]) hcp
      have hwf_d : d.toNat < P.fns[idx].numSlots.toNat ∧
          a.toNat < P.fns[idx].numSlots.toNat := by
        simpa [hwf_cp, Bool.and_eq_true, decide_eq_true_eq] using hwf_ins
      have ha_live : ((ctx.liveIn hidx).getD k #[]).getD a.toNat false = true := by
        rwa [hfu] at huse
      have hnt_d : saDescrIsTerm ins.sem = false := by rw [hsem]; rfl
      have hms : k + 1 ∈ instrSuccs P.fns[idx].entry.toNat (ctx.slice hidx).size k ins := by
        rw [sa_instrSuccs_eq_descr]; exact saDescrSuccs_fall hnt_d hk1
      have hls := ctx.liveSucc_at hidx hk (s := k + 1) (hins_s.symm ▸ hms)
      have hlback := hls.2.2; rw [hins_s] at hlback
      have h0i : instrDef0? ins = some d := by rw [instrDef0?_eq_descr, hsem]; rfl
      have h1i : instrDef1? ins = none := by rw [instrDef1?_eq_descr, hsem]; rfl
      have hstepP : AVM.step P s =
          .next { s with pc := P.fns[idx].entry.toNat + (k + 1),
                         frame := AVM.frameSet s.frame d (AVM.frameGet s.frame a) } := by
        unfold AVM.step; rw [hs_pc, hc]; dsimp only; rw [hsem]; dsimp only [AVM.dstep, id]
        congr 1; congr 1; omega
      have heval_cp : ∀ c, evalConstInstr (fun u => vc.getD u.toNat none) ins = some c →
          AVM.frameGet s.frame a = c := fun c hc' => by
        have hins_cp : ins = .mov d a ∨ ins = .zext d a := by
          cases hc_ins : ins with
          | mov _ _ =>
            rw [hc_ins] at hcp; dsimp only [isCopyInstr] at hcp; cases hcp; exact Or.inl rfl
          | zext _ _ =>
            rw [hc_ins] at hcp; dsimp only [isCopyInstr] at hcp; cases hcp; exact Or.inr rfl
          | _ => rw [hc_ins] at hcp; dsimp only [isCopyInstr] at hcp; cases hcp
        rcases hins_cp with h | h <;> rw [h] at hc' <;>
          exact hfr.vc_ok a.toNat hwf_d.2 c hc'
      have hvc_out := nextOutVC_set1_ok P.fns vc hfr.vc_sz hfr.f_len hwf_d.1
        (fun v c hv h => hfr.vc_ok v hv c h) h0i h1i heval_cp
      unfold checkCertSuccEdge at hedge; rw [Bool.and_eq_true] at hedge
      rcases hedge with ⟨hreach1, hrest1⟩; dsimp only at hrest1
      simp only [Bool.and_eq_true, ↓reduceIte, hcp] at hrest1
      rcases hrest1 with ⟨⟨⟨hvc1, hpc1⟩, hpe1⟩, hmap1⟩
      have ⟨_, _, hclt1⟩ := ctx.cmap_ok_at hidx hk1
      refine ⟨_, hstepP, certRel_of_edge_match ctx hidx hk1 hreach1
        ⟨rfl, rfl, hs_rc⟩ ⟨by rw [hs'_pc, hpm_eq], rfl, hs'_rc⟩ hmem hstk
        (by simpa [AVM.frameSet] using hfr.f_len) hfr.f'_len hvc_out
        (fun p c hp h => hfr.pc_ok p hp c h)
        (fun p q hp hpe => ⟨hfr.pe_lt p hp q hpe, hfr.pe_ok p hp q hpe⟩)
        hvc1 hpc1 hpe1 fun v hv hlv hndv => ?_⟩
      refine ⟨hclt1 v hv hlv, ?_⟩
      have hall := (allBelow_iff _ _).mp hmap1 v hv
      simp only [hlv, hndv, Bool.not_true, Bool.false_or, Bool.false_eq_true, ↓reduceIte] at hall
      by_cases hvd : v = d.toNat
      · subst hvd
        simp only [beq_self_eq_true, ↓reduceIte, Bool.or_eq_true, Bool.and_eq_true,
          Bool.not_eq_true', beq_iff_eq] at hall
        rw [frameSet_getD_eq (hfr.f_len ▸ hwf_d.1)]
        rcases hall with ⟨hdfa, hdisj⟩ | hconst
        · have ⟨hca_lt, hfa_eq⟩ := hfr.agree a.toNat hwf_d.2 ha_live hdfa
          dsimp only [AVM.frameGet]; rw [hfa_eq]
          rcases hdisj with (hcm_eq | hpe_cv) | hpe_ca
          · rw [hcm_eq]
          · exact (hfr.pe_ok _ (hclt1 _ hv hlv) _ hpe_cv).symm
          · exact hfr.pe_ok _ hca_lt _ hpe_ca
        · cases hov : (nextOutVC P.fns vc ins).getD d.toNat none with
          | none =>
            have hov' := hov; simp only [Array.getD] at hov' hconst
            rw [hov'] at hconst; cases hconst
          | some c1 =>
            cases hop : pc.getD (((ctx.cmap hidx).getD (k + 1) #[]).getD d.toNat 0).toNat none with
            | none =>
              have hov' := hov; have hop' := hop
              simp only [Array.getD] at hov' hop' hconst
              rw [hov', hop'] at hconst; cases hconst
            | some c2 =>
              have hov' := hov; have hop' := hop
              simp only [Array.getD] at hov' hop' hconst
              rw [hov', hop'] at hconst; simp only [beq_iff_eq] at hconst
              have hvc_d := hvc_out d.toNat c1 hwf_d.1 hov
              rw [frameSet_getD_eq (hfr.f_len ▸ hwf_d.1)] at hvc_d
              dsimp only [AVM.frameGet] at hvc_d ⊢
              rw [hvc_d, hfr.pc_ok _ (hclt1 _ hv hlv) c2 hop, hconst]
      · have hvf : (v == d.toNat) = false := beq_false_of_ne hvd
        simp only [hvf, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
          Bool.not_eq_true', beq_iff_eq] at hall
        rw [frameSet_getD_ne _ _ _ hvd, hall.2]
        exact (hfr.agree v hv (hlback v hv hlv (by rw [hdef]; exact hvf)) hall.1).2
    | none =>
      rw [hcp] at hcan; simp only [Option.isSome_none, Bool.false_eq_true, false_or] at hcan
      cases hev : evalConstInstr (fun s => vc.getD s.toNat none) ins with
      | none => rw [hev] at hcan; cases hcan
      | some imm =>
        obtain ⟨sd0, h0, h1, hnt, hsd0, _, hdef_sl, hdstep⟩ :=
          evalConstInstr_spec P.fns P.fns[idx] hwf_ins hfr.f_len
            (fun v c hv h => hfr.vc_ok v hv c h) hev
        have hnt_d : saDescrIsTerm ins.sem = false := by rwa [← sa_isTerm_eq_descr]
        have hms : k + 1 ∈ instrSuccs P.fns[idx].entry.toNat (ctx.slice hidx).size k ins := by
          rw [sa_instrSuccs_eq_descr]; exact saDescrSuccs_fall hnt_d hk1
        have hls := ctx.liveSucc_at hidx hk (s := k + 1) (hins_s.symm ▸ hms)
        have hlback := hls.2.2; rw [hins_s] at hlback
        have hstepP : AVM.step P s =
            .next { s with pc := P.fns[idx].entry.toNat + (k + 1),
                           frame := AVM.frameSet s.frame sd0 imm } := by
          (conv => lhs; unfold AVM.step; rw [hs_pc, hc]; dsimp only); rw [hdstep]; simp; omega
        have hvc_out := nextOutVC_set1_ok P.fns vc hfr.vc_sz hfr.f_len hsd0
          (fun v c hv h => hfr.vc_ok v hv c h) h0 h1
          (fun c hc' => by rw [hev] at hc'; cases hc'; rfl)
        unfold checkCertSuccEdge at hedge; rw [Bool.and_eq_true] at hedge
        rcases hedge with ⟨hreach1, hrest1⟩; dsimp only at hrest1
        simp only [Bool.and_eq_true, ↓reduceIte, hcp, h0] at hrest1
        rcases hrest1 with ⟨⟨⟨hvc1, hpc1⟩, hpe1⟩, hmap1⟩
        have ⟨_, _, hclt1⟩ := ctx.cmap_ok_at hidx hk1
        refine ⟨_, hstepP, certRel_of_edge_match ctx hidx hk1 hreach1
          ⟨rfl, rfl, hs_rc⟩ ⟨by rw [hs'_pc, hpm_eq], rfl, hs'_rc⟩ hmem hstk
          (by simpa [AVM.frameSet] using hfr.f_len) hfr.f'_len hvc_out
          (fun p c hp h => hfr.pc_ok p hp c h)
          (fun p q hp hpe => ⟨hfr.pe_lt p hp q hpe, hfr.pe_ok p hp q hpe⟩)
          hvc1 hpc1 hpe1 fun v hv hlv hndv => ?_⟩
        refine ⟨hclt1 v hv hlv, ?_⟩
        have hall := (allBelow_iff _ _).mp hmap1 v hv
        simp only [hlv, hndv, Bool.not_true, Bool.false_or, Bool.false_eq_true, ↓reduceIte] at hall
        by_cases hvd : v = sd0.toNat
        · subst hvd
          simp only [beq_self_eq_true, ↓reduceIte] at hall
          cases hov : (nextOutVC P.fns vc ins).getD sd0.toNat none with
          | none =>
            have hov' := hov; simp only [Array.getD] at hov' hall
            rw [hov'] at hall; cases hall
          | some c1 =>
            cases hop : pc.getD (((ctx.cmap hidx).getD (k + 1) #[]).getD sd0.toNat 0).toNat
                none with
            | none =>
              have hov' := hov; have hop' := hop
              simp only [Array.getD] at hov' hop' hall
              rw [hov', hop'] at hall; cases hall
            | some c2 =>
              have hov' := hov; have hop' := hop
              simp only [Array.getD] at hov' hop' hall
              rw [hov', hop'] at hall; simp only [beq_iff_eq] at hall
              rw [hvc_out sd0.toNat c1 hsd0 hov, hfr.pc_ok _ (hclt1 _ hv hlv) c2 hop, hall]
        · have hvf : (v == sd0.toNat) = false := beq_false_of_ne hvd
          simp only [hvf, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
            Bool.not_eq_true', beq_iff_eq] at hall
          rw [frameSet_getD_ne _ _ _ hvd, hall.2]
          exact (hfr.agree v hv (hlback v hv hlv (by rw [hdef_sl]; exact hvf)) hall.1).2

/-- Per-step simulation soundness of `checkFnSlotAlloc`: every `AVM.step` in `P` either halts
equally after 0+ `.movI` prefix steps, traps in `P`, stutters `0` steps in `P'`, or steps in
lockstep after 0+ `.movI` prefix steps, preserving `StateRel_S`. -/
public theorem checkFnSlotAlloc_sound {P : Prog} (ctx : SlotAllocCtx P) {s s' : AVM.State}
    (hrel : StateRel_S ctx s s') :
    (∃ s'A stepsA res m, AVM.step P s = .done res m ∧
      avmRunSteps ctx.P' stepsA s' = some s'A ∧ AVM.step ctx.P' s'A = .done res m) ∨
    (AVM.step P s = .trap) ∨
    (∃ s₁, AVM.step P s = .next s₁ ∧ StateRel_S ctx s₁ s') ∨
    (∃ s₁ s'A s₁' stepsA, AVM.step P s = .next s₁ ∧
      avmRunSteps ctx.P' stepsA s' = some s'A ∧ AVM.step ctx.P' s'A = .next s₁' ∧
      StateRel_S ctx s₁ s₁') := by
  obtain ⟨idx, hidx, k, hk, hs_pc, hs'_pc, hs_rc, hs'_rc, hmem, hreach, hfr, hstk⟩ := hrel
  let ins := (ctx.slice hidx)[k]'hk
  let j0 := (ctx.b hidx).pcMap.getD k 0
  let row := (ctx.cmap hidx).getD k #[]
  let vc := (certAt ctx hidx).vConst.getD k #[]
  let df := (certAt ctx hidx).defd.getD k #[]
  let pc := (certAt ctx hidx).pConst.getD k #[]
  let pe := (certAt ctx hidx).pEq.getD k #[]
  have ⟨_, _, _, _, _, _, hstep⟩ := cert_row_wf ctx hidx hk hreach
  unfold checkCertStep at hstep; dsimp only at hstep
  have hgd_sl : (ctx.slice hidx).getD k .trap = ins := by simp [Array.getD, hk, ins]
  have hj0_s : (ctx.b hidx).pcMap.getD k 0 = j0 := rfl
  have hrow_s : (ctx.cmap hidx).getD k #[] = row := rfl
  have hvc_s : (certAt ctx hidx).vConst.getD k #[] = vc := rfl
  have hdf_s : (certAt ctx hidx).defd.getD k #[] = df := rfl
  have hpc_s : (certAt ctx hidx).pConst.getD k #[] = pc := rfl
  have hpe_s : (certAt ctx hidx).pEq.getD k #[] = pe := rfl
  have hns'_eq : (ctx.fn' hidx).numSlots.toNat = (ctx.b hidx).newNumSlots.toNat :=
    congrArg UInt16.toNat (ctx.fn'_info hidx).2.2.2.2.1
  simp only [hgd_sl, hj0_s, hrow_s, hvc_s, hdf_s, hpc_s, hpe_s] at hstep
  by_cases hskip :
      (k + 1 < (ctx.slice hidx).size && (ctx.b hidx).pcMap.getD (k + 1) 0 == j0) = true
  · simp only [hskip, ↓reduceIte] at hstep
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hskip
    obtain ⟨hk1, hpm_eq⟩ := hskip
    rw [← hns'_eq] at hstep
    exact Or.inr (Or.inr (Or.inl (checkFnSlotAlloc_skip ctx hidx hk hk1 hs_pc hs'_pc hpm_eq
      hs_rc hs'_rc hmem hfr hstk hstep)))
  · have hskipF : ((k + 1 < (ctx.slice hidx).size &&
        (ctx.b hidx).pcMap.getD (k + 1) 0 == j0) = false) := Bool.eq_false_iff.mpr hskip
    simp only [hskipF, Bool.false_eq_true, ↓reduceIte] at hstep
    have ⟨hj0_lt, hcsz, hclt⟩ := ctx.cmap_ok_at hidx hk
    have hpfx : ∃ stepsA s'A j pcA peA,
        let dfPre := if !df.any id then df else
          (Array.range P.fns[idx].numSlots.toNat).map fun v =>
            df.getD v false && match vc.getD v none, pcA.getD (row.getD v 0).toNat none with
              | some c1, some c2 => c1 != c2 | _, _ => true
        avmRunSteps ctx.P' stepsA s' = some s'A ∧
        j < (ctx.b hidx).pre.size ∧
        s'A.pc = (ctx.fn' hidx).entry.toNat + j ∧
        s'A.retCount = P.fns[idx].retCount.toNat ∧
        s'A.mem = s.mem ∧ s'A.stk = s'.stk ∧
        ctx.P'.code[s'A.pc]? = some (remapInstr (ctx.b hidx).pcMap P.fns[idx].entry.toNat
          (ctx.fn' hidx).entry.toNat ((ctx.b hidx).pre.getD j .trap)) ∧
        CertFrameRel P.fns[idx].numSlots.toNat (ctx.fn' hidx).numSlots.toNat
          ((ctx.liveIn hidx).getD k #[]) row vc dfPre pcA peA s.frame s'A.frame ∧
        ((ctx.b hidx).pre[j]?.bind fun ins' =>
          some (checkSpecWithUses P.fns P.fns[idx] (fun s => vc.getD s.toNat none)
            (fun s => !(dfPre.getD s.toNat false)) row
            ((instrDef0? ins').getD 0) ((instrDef1? ins').getD 0)
            (instrCallBases ins').1 (instrCallBases ins').2 (instrRetBase ins') ins ins' &&
          ins'.wf P.fns { P.fns[idx] with numSlots := (ctx.b hidx).newNumSlots } &&
          (match instrTgt? ins' with
            | none => true
            | some tgt => P.fns[idx].entry.toNat ≤ tgt.toNat &&
              tgt.toNat - P.fns[idx].entry.toNat < (ctx.slice hidx).size) &&
          (if k + 1 < (ctx.slice hidx).size then
            (isTerm ins' || (ctx.b hidx).pcMap.getD (k + 1) 0 == j + 1) else isTerm ins') &&
          (let isFoldBr := constBranchDir (fun s => vc.getD s.toNat none) ins == some true &&
              ins' == .jmp ((instrTgt? ins).getD 0)
            let succs := if isFoldBr then
              match instrTgt? ins with
              | some tgt => [tgt.toNat - P.fns[idx].entry.toNat] | none => []
              else instrSuccs P.fns[idx].entry.toNat (ctx.slice hidx).size k ins
            let outVC := nextOutVC P.fns vc ins
            let (outPC, outPE) := nextOutPhys P.fns pcA peA ins'
            succs.all fun t => t < (ctx.slice hidx).size &&
              checkCertSuccEdge P.fns P.fns[idx].numSlots.toNat (ctx.fn' hidx).numSlots.toNat
                (ctx.liveIn hidx) (ctx.cmap hidx) (certAt ctx hidx) ins row dfPre outVC
                outPC outPE false isFoldBr ((instrDef0? ins').getD 0)
                ((instrDef1? ins').getD 0) (instrCallBases ins').2 t))) = some true := by
      cases hp : (!(evalConstInstr (fun s => vc.getD s.toNat none) ins).isSome &&
          constBranchDir (fun s => vc.getD s.toNat none) ins != some true &&
          isMovIOpt (ctx.b hidx).pre[j0]?)
      · simp only [hp, ↓reduceIte, Bool.false_eq_true, Bool.not_false] at hstep
        cases hpre : (ctx.b hidx).pre[j0]? with
        | none => rw [hpre] at hstep; cases hstep
        | some ins' =>
          rw [hpre] at hstep
          have hfrA := certFrameRel_with_dfPre hfr hfr.f'_len hfr.pc_sz
            hfr.pe_sz (fun p q hp => hfr.pe_lt p hp q)
            (fun p c hp => hfr.pc_ok p hp c)
            (fun p q hp => hfr.pe_ok p hp q)
            rfl (fun _ _ _ _ _ => rfl) (fun v hv hlv => hclt v hv hlv)
          have hpre_eq : (ctx.b hidx).pre[j0]'hj0_lt = ins' := by
            rw [Array.getElem?_eq_getElem hj0_lt] at hpre; exact Option.some.inj hpre
          refine ⟨0, s', j0, pc, pe, rfl, hj0_lt, hs'_pc, hs'_rc, hmem.symm, rfl, ?_, hfrA, ?_⟩
          · rw [hs'_pc, show (ctx.b hidx).pre.getD j0 .trap = (ctx.b hidx).pre[j0]'hj0_lt by
              unfold Array.getD; split <;> first | rfl | omega]
            exact (ctx.fn'_info hidx).2.2.2.2.2 j0 hj0_lt
          · simp only [hpre, Option.bind_some, Option.some.injEq, Bool.and_eq_true] at hstep ⊢
            rcases hstep with ⟨⟨⟨⟨⟨_, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩
            exact ⟨⟨⟨⟨h2, h1⟩, h3⟩, h4⟩, hns'_eq ▸ h5⟩
      · simp only [hp, ↓reduceIte, Bool.not_true, Bool.false_eq_true] at hstep
        let r := stepMovIPrefix (ctx.b hidx).pre j0 ((ctx.b hidx).pre.size - j0) pc pe
          (Array.replicate (ctx.b hidx).newNumSlots.toNat false)
        have hr_lt : r.1 < (ctx.b hidx).pre.size := by
          cases hpre0 : (ctx.b hidx).pre[r.1]? with
          | none =>
            dsimp only [r] at hpre0; rw [hpre0] at hstep; cases hstep
          | some _ =>
            rcases Nat.lt_or_ge r.1 (ctx.b hidx).pre.size with h | h
            · exact h
            · rw [Array.getElem?_eq_none h] at hpre0; cases hpre0
        have hm := stepMovIPrefix_sound ctx hidx ((ctx.b hidx).pre.size - j0) j0 pc pe
          (Array.replicate (ctx.b hidx).newNumSlots.toNat false) s'.frame s'
          (by omega) hr_lt hs'_pc rfl hfr.f'_len hfr.pc_sz hfr.pe_sz
          (by simp [hns'_eq])
          (fun p q hp => hfr.pe_lt p hp q)
          (fun p c hp => hfr.pc_ok p hp c)
          (fun p q hp => hfr.pe_ok p hp q)
        dsimp only at hm
        obtain ⟨stepsA, s'A, havm, hj_lt, hs'A_pc, hs'A_rc, hmemA, hstkA, hf'A, hpcA_sz,
          hpeA_sz, ht_sz, hpeA_lt, hpcA_ok, hpeA_ok, htouch_ok⟩ := hm
        cases hpre : (ctx.b hidx).pre[r.1]? with
        | none =>
          have hpre' := hpre; dsimp only [r] at hpre'; rw [hpre'] at hstep; cases hstep
        | some ins' =>
          have hpre' := hpre; dsimp only [r] at hpre'; rw [hpre'] at hstep
          simp only [Bool.and_eq_true] at hstep
          rcases hstep with ⟨⟨⟨⟨⟨hnc_b, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩
          have hnc : ∀ v, v < P.fns[idx].numSlots.toNat →
              ((ctx.liveIn hidx).getD k #[]).getD v false = true →
              df.getD v false = false → (row.getD v 0).toNat < (ctx.fn' hidx).numSlots.toNat →
              s'A.frame.getD (row.getD v 0).toNat 0 = s'.frame.getD (row.getD v 0).toNat 0 := by
            intro v hv hlv hndv hcv_lt
            have hall := (allBelow_iff _ _).mp hnc_b v hv
            rw [hlv, hndv] at hall
            simp only [Bool.not_false, and_self, ↓reduceIte, Bool.not_eq_true'] at hall
            exact htouch_ok _ hcv_lt hall
          have hfrA := certFrameRel_with_dfPre hfr hf'A hpcA_sz hpeA_sz hpeA_lt hpcA_ok hpeA_ok
            rfl hnc (fun v hv hlv => hclt v hv hlv)
          have hpre_eq : (ctx.b hidx).pre[r.1]'hj_lt = ins' := by
            rw [Array.getElem?_eq_getElem hj_lt] at hpre; exact Option.some.inj hpre
          refine ⟨stepsA, s'A, r.1, r.2.1, r.2.2.1, havm, hj_lt, hs'A_pc, hs'_rc ▸ hs'A_rc,
            hmemA.trans hmem.symm, hstkA, ?_, hfrA, ?_⟩
          · rw [hs'A_pc, show (ctx.b hidx).pre.getD r.1 .trap = (ctx.b hidx).pre[r.1]'hj_lt by
              unfold Array.getD; split <;> first | rfl | omega]
            exact (ctx.fn'_info hidx).2.2.2.2.2 r.1 hj_lt
          · simp only [hpre, Option.bind_some, Option.some.injEq, Bool.and_eq_true]
            exact ⟨⟨⟨⟨h2, h1⟩, h3⟩, h4⟩, hns'_eq ▸ h5⟩
    obtain ⟨stepsA, s'A, j, pcA, peA, havm, hj_lt, hs'A_pc, hs'A_rc, hmemA, hstkA,
      hc'A, hfrA, hbody⟩ := hpfx
    cases hpre : (ctx.b hidx).pre[j]? with
    | none => rw [hpre] at hbody; cases hbody
    | some ins' =>
      rw [hpre] at hbody; dsimp only at hbody
      simp only [Option.bind_some, Option.some.injEq, Bool.and_eq_true, List.all_eq_true,
        decide_eq_true_eq] at hbody
      rcases hbody with ⟨⟨⟨⟨hspec, hwf'⟩, htgt_ok⟩, hfall⟩, hsucc_all⟩
      have hpre_eq : (ctx.b hidx).pre[j]'hj_lt = ins' := by
        rw [Array.getElem?_eq_getElem hj_lt] at hpre; exact Option.some.inj hpre
      have hgd_j : (ctx.b hidx).pre.getD j .trap = ins' := by
        simp [Array.getD, hj_lt, hpre_eq]
      rw [hgd_j] at hc'A
      have hstk' : StackRel_S ctx s.retCount s.stk s'A.stk := hstkA ▸ hstk
      by_cases heq : (ins' == remapSlots (fun u => row.getD u.toNat 0)
          ((instrDef0? ins').getD 0) ((instrDef1? ins').getD 0)
          (instrCallBases ins').1 (instrCallBases ins').2 (instrRetBase ins') ins) = true
      · have hins'_eq : ins' = remapSlots (fun u => row.getD u.toNat 0)
            ((instrDef0? ins').getD 0) ((instrDef1? ins').getD 0)
            (instrCallBases ins').1 (instrCallBases ins').2 (instrRetBase ins') ins :=
          beq_iff_eq.mp heq
        unfold checkSpecWithUses at hspec
        simp only [heq, ↓reduceIte, Bool.and_eq_true] at hspec
        have hfoldF : (constBranchDir (fun s => vc.getD s.toNat none) ins == some true &&
            ins' == .jmp ((instrTgt? ins).getD 0)) = false := by
          by_cases htr : constBranchDir (fun s => vc.getD s.toNat none) ins = some true
          · cases hjmp : ins' == .jmp ((instrTgt? ins).getD 0)
            · simp
            · have hj_e : ins' = .jmp ((instrTgt? ins).getD 0) := beq_iff_eq.mp hjmp
              rw [hj_e] at hins'_eq
              cases h_ins : ins with
              | jnz _ _ | jeq _ _ _ | jne _ _ _ | jult _ _ _ | juge _ _ _
              | jeqI _ _ _ | jneI _ _ _ | jtst _ _ _ | jntst _ _ _
              | jvgt _ _ _ | jvge _ _ _ | jsgt8 _ _ | jslt8 _ _ =>
                rw [h_ins] at hins'_eq; dsimp only [remapSlots] at hins'_eq; cases hins'_eq
              | _ => rw [h_ins] at htr; dsimp only [constBranchDir] at htr; cases htr
          · have htrF :
                (constBranchDir (fun s => vc.getD s.toNat none) ins == some true) = false :=
              beq_false_of_ne htr
            simp only [htrF, Bool.false_and]
        have htgt_p : match instrTgt? ins' with
            | none => true = true
            | some tgt => P.fns[idx].entry.toNat ≤ tgt.toNat ∧
              tgt.toNat - P.fns[idx].entry.toNat < (ctx.slice hidx).size := by
          cases hti : instrTgt? ins' with
          | none => rfl
          | some tgt =>
            rw [hti] at htgt_ok
            simpa only [Bool.and_eq_true, decide_eq_true_eq] using htgt_ok
        have hfall_p : if k + 1 < (ctx.slice hidx).size then
            (isTerm ins' || (ctx.b hidx).pcMap.getD (k + 1) 0 == j + 1) = true
            else isTerm ins' = true := by
          by_cases hk1 : k + 1 < (ctx.slice hidx).size <;>
            simp only [hk1, ↓reduceIte] at hfall ⊢ <;> exact hfall
        have hfold_p : ¬((constBranchDir (fun s => vc.getD s.toNat none) ins == some true) = true ∧
            (ins' == .jmp ((instrTgt? ins).getD 0)) = true) := by
          intro h; rw [← Bool.and_eq_true, hfoldF] at h; cases h
        rw [hfoldF] at hsucc_all; simp only [hfold_p, ↓reduceIte] at hsucc_all
        rcases step_remap_sim ctx hidx hk hj_lt hs_pc hs'A_pc hs_rc hs'A_rc hmemA.symm rfl hc'A
            hfrA hstk' rfl rfl rfl rfl rfl hwf' hins'_eq hspec.1 hspec.2 htgt_p hfall_p
            (fun t ht => hsucc_all t ht) with
          ⟨res, m, hd1, hd2⟩ | htrap | ⟨s₁, s₁', hs1, hs'1, hrel1⟩
        · exact Or.inl ⟨s'A, stepsA, res, m, hd1, havm, hd2⟩
        · exact Or.inr (Or.inl htrap)
        · exact Or.inr (Or.inr (Or.inr ⟨s₁, s'A, s₁', stepsA, hs1, havm, hs'1, hrel1⟩))
      · have heqF : (ins' == remapSlots (fun u => row.getD u.toNat 0)
            ((instrDef0? ins').getD 0) ((instrDef1? ins').getD 0)
            (instrCallBases ins').1 (instrCallBases ins').2 (instrRetBase ins') ins) = false :=
          Bool.eq_false_iff.mpr heq
        have htgt_p : match instrTgt? ins' with
            | none => true = true
            | some tgt => P.fns[idx].entry.toNat ≤ tgt.toNat ∧
              tgt.toNat - P.fns[idx].entry.toNat < (ctx.slice hidx).size := by
          cases hti : instrTgt? ins' with
          | none => rfl
          | some tgt =>
            rw [hti] at htgt_ok
            simpa only [Bool.and_eq_true, decide_eq_true_eq] using htgt_ok
        have hfall_p : if k + 1 < (ctx.slice hidx).size then
            (isTerm ins' || (ctx.b hidx).pcMap.getD (k + 1) 0 == j + 1) = true
            else isTerm ins' = true := by
          by_cases hk1 : k + 1 < (ctx.slice hidx).size <;>
            simp only [hk1, ↓reduceIte] at hfall ⊢ <;> exact hfall
        obtain ⟨s₁, s₁', hs1, hs'1, hrel1⟩ := step_spec_sim ctx hidx hk hs_pc hs'A_pc hs_rc
          hs'A_rc hmemA.symm rfl hc'A hfrA hstk' rfl hwf' heqF hspec htgt_p hfall_p
          (fun t ht => by
            have hvc_u : (fun u : Slot => ((certAt ctx hidx).vConst.getD k #[]).getD u.toNat none) =
                (fun s : Slot => vc.getD s.toNat none) := rfl
            have hins_u : (ctx.slice hidx)[k]'hk = ins := rfl
            have hvc_r : (certAt ctx hidx).vConst.getD k #[] = vc := rfl
            have hrow_r : (ctx.cmap hidx).getD k #[] = row := rfl
            have ht' := ht
            simp only [hvc_u, hins_u, Bool.and_eq_true] at ht'
            have h := hsucc_all t ht'
            rw [hvc_u, hins_u, hvc_r, hrow_r]
            exact h)
        exact Or.inr (Or.inr (Or.inr ⟨s₁, s'A, s₁', stepsA, hs1, havm, hs'1, hrel1⟩))

/-! ## 3. Initialization, `slotAlloc_avm_sim`, `slotAlloc_fn_spec`, and `Verified6` -/

private theorem findIdx?_loop_lt' {α : Type} (p : α → Bool) (xs : Array α) :
    ∀ i k, Array.findIdx?.loop p xs i = some k → k < xs.size := by
  intro i k h; unfold Array.findIdx?.loop at h
  split at h
  · next hi =>
    split at h
    · cases h; exact hi
    · exact findIdx?_loop_lt' p xs (i + 1) k h
  · cases h

private theorem stateRel_of_init_slot {P : Prog} (ctx : SlotAllocCtx P) (fnName : String)
    (args : List UInt64) (m : Mem 64) {idx : Nat} (hfind : P.findFn fnName = some idx) :
    StateRel_S ctx (AVM.init P fnName args m) (AVM.init ctx.P' fnName args m) := by
  have hlt : idx < P.fns.size := by
    have hpwf := ctx.hwf; simp only [Prog.wf, Bool.and_eq_true, beq_iff_eq] at hpwf
    have hlt_n := findIdx?_loop_lt' (· == fnName) P.fnNames 0 idx hfind; omega
  have hget : P.fns[idx]? = some P.fns[idx] := Array.getElem?_eq_getElem hlt
  have hfind' : ctx.P'.findFn fnName = some idx := by
    unfold Prog.findFn; rw [ctx.P'_fnNames]; exact hfind
  have hget' : ctx.P'.fns[idx]? = some (ctx.fn' hlt) :=
    Array.getElem?_eq_getElem (ctx.P'_fns_sz ▸ hlt)
  have hent := certRel_at_entry ctx hlt args
  have har_eq : (ctx.fn' hlt).arity = P.fns[idx].arity := (ctx.fn'_info hlt).2.2.1
  have hrc_eq : (ctx.fn' hlt).retCount = P.fns[idx].retCount := (ctx.fn'_info hlt).2.2.2.1
  refine ⟨idx, hlt, 0, hent.1, by simp [AVM.init, hfind, hget],
    by simp [AVM.init, hfind', hget', hent.2.1], by simp [AVM.init, hfind, hget],
    by simp [AVM.init, hfind', hget', hrc_eq],
    by simp [AVM.init, hfind, hget, hfind', hget'], hent.2.2.1, ?_, ?_⟩
  · simp only [AVM.init, hfind, hget, hfind', hget']; exact hent.2.2.2
  · simp only [AVM.init, hfind, hget, hfind', hget']; exact StackRel_S.nil

private theorem run_of_init_none_false' {P : Prog} (fn : String) (args : List UInt64)
    (m m' : Mem 64) (n : Nat) (rs : List UInt64) (hnone : P.findFn fn = none)
    (hrun : AVM.run P n (AVM.init P fn args m) = .done rs m') : False := by
  cases n with
  | zero => simp [AVM.run] at hrun
  | succ _ =>
    have hstep : AVM.step P (AVM.init P fn args m) = .trap := by simp [AVM.step, AVM.init, hnone]
    simp [AVM.run, hstep] at hrun

private theorem slotAlloc_sound_aux {P : Prog} (ctx : SlotAllocCtx P) {vs : List UInt64}
    {m' : Mem 64} :
    ∀ (steps : Nat) (s s' : AVM.State), StateRel_S ctx s s' →
      AVM.run P steps s = .done vs m' →
      ∃ steps', AVM.run ctx.P' steps' s' = .done vs m'
  | 0, _, _, _, hrun => by simp [AVM.run] at hrun
  | steps + 1, s, s', hrel, hrun => by
    rcases checkFnSlotAlloc_sound ctx hrel with
      ⟨s'A, stepsA, res, m, hd1, havm, hd2⟩ | htrap | ⟨s₁, hs1, hrel1⟩ |
      ⟨s₁, s'A, s₁', stepsA, hs1, havm, hs1', hrel1⟩
    · simp only [AVM.run, hd1] at hrun; cases hrun
      exact ⟨stepsA + 1, avmRunSteps_done stepsA s' s'A 1 vs m' havm (by simp [AVM.run, hd2])⟩
    · simp [AVM.run, htrap] at hrun
    · simp only [AVM.run, hs1] at hrun; exact slotAlloc_sound_aux ctx steps s₁ s' hrel1 hrun
    · simp only [AVM.run, hs1] at hrun
      obtain ⟨steps', h'⟩ := slotAlloc_sound_aux ctx steps s₁ s₁' hrel1 hrun
      exact ⟨stepsA + (steps' + 1),
        avmRunSteps_done stepsA s' s'A (steps' + 1) vs m' havm (by simp [AVM.run, hs1', h'])⟩

/-- End-to-end `AVM.run` simulation soundness for `slotAlloc P`. -/
public theorem slotAlloc_avm_sim {P : Prog} {fn : String} {args : List UInt64} {m m' : Mem 64}
    {steps : Nat} {vs : List UInt64} (hwf : Prog.wf P = true)
    (hrun : AVM.run P steps (AVM.init P fn args m) = .done vs m') :
    ∃ steps', AVM.run (slotAlloc P) steps' (AVM.init (slotAlloc P) fn args m) = .done vs m' := by
  unfold slotAlloc
  by_cases hguard : (!P.wf || !progClosed P || P.fns.size == 0) = true
  · simp only [hguard, ↓reduceIte]; exact ⟨steps, hrun⟩
  · have hgf : (!P.wf || !progClosed P || P.fns.size == 0) = false := Bool.eq_false_iff.mpr hguard
    simp only [hgf, Bool.false_eq_true, ↓reduceIte]
    have ⟨_, hcl, hpos⟩ := slotAlloc_guard_false hgf
    cases hb : buildAllSlotFns P 0 #[] 0 false with
    | none => exact ⟨steps, hrun⟩
    | some pair =>
      rcases pair with ⟨builds, tot⟩; dsimp only
      let ctx : SlotAllocCtx P := ⟨builds, tot, hwf, hcl, hpos, hb⟩
      cases hfind : P.findFn fn with
      | none => exact False.elim (run_of_init_none_false' fn args m m' steps vs hfind hrun)
      | some _ =>
        exact slotAlloc_sound_aux ctx steps _ _ (stateRel_of_init_slot ctx fn args m hfind) hrun

/-- `slotAlloc P` preserves function indices and signatures (`arity`, `retCount`). -/
public theorem slotAlloc_fn_spec (P : Prog) (name : String) {idx : Nat} {fn : FnInfo}
    (hfind : P.findFn name = some idx) (hfn : P.fns[idx]? = some fn) :
    let fn' := (slotAlloc P).fns[idx]?.getD default
    (slotAlloc P).findFn name = some idx ∧ (slotAlloc P).fns[idx]? = some fn' ∧
    fn'.arity = fn.arity ∧ fn'.retCount = fn.retCount := by
  have hlt : idx < P.fns.size := by
    rcases Nat.lt_or_ge idx P.fns.size with h | h
    · exact h
    · rw [Array.getElem?_eq_none h] at hfn; cases hfn
  have hfn_eq : P.fns[idx]'hlt = fn := by
    rw [Array.getElem?_eq_getElem hlt] at hfn; exact Option.some.inj hfn
  unfold slotAlloc
  by_cases hguard : (!P.wf || !progClosed P || P.fns.size == 0) = true
  · simp only [hguard, ↓reduceIte, hfn, Option.getD_some, hfind, and_self]
  · have hgf : (!P.wf || !progClosed P || P.fns.size == 0) = false := Bool.eq_false_iff.mpr hguard
    simp only [hgf, Bool.false_eq_true, ↓reduceIte]
    have ⟨hwf, hcl, hpos⟩ := slotAlloc_guard_false hgf
    cases hb : buildAllSlotFns P 0 #[] 0 false with
    | none => simp only [hfn, Option.getD_some, hfind, and_self]
    | some pair =>
      rcases pair with ⟨builds, tot⟩; dsimp only
      let ctx : SlotAllocCtx P := ⟨builds, tot, hwf, hcl, hpos, hb⟩
      have hfind' : ctx.P'.findFn name = some idx := by
        unfold Prog.findFn; rw [ctx.P'_fnNames]; exact hfind
      have hget' : ctx.P'.fns[idx]? = some (ctx.fn' hlt) :=
        Array.getElem?_eq_getElem (ctx.P'_fns_sz ▸ hlt)
      change let fn' := ctx.P'.fns[idx]?.getD default
        ctx.P'.findFn name = some idx ∧ ctx.P'.fns[idx]? = some fn' ∧
        fn'.arity = fn.arity ∧ fn'.retCount = fn.retCount
      dsimp only; rw [hget', Option.getD_some]
      exact ⟨hfind', rfl, hfn_eq ▸ (ctx.fn'_info hlt).2.2.1, hfn_eq ▸ (ctx.fn'_info hlt).2.2.2.1⟩

/-- `FastInterp.slotAlloc` preserves the entry function index. -/
public theorem slotAlloc_findFn {P : Prog} {name : String} {idx : Nat} {info : FnInfo}
    (hFind : P.findFn name = some idx) (hEntry : P.fns[idx]? = some info) :
    (FastInterp.slotAlloc P).findFn name = some idx :=
  (slotAlloc_fn_spec P name hFind hEntry).1

/-- `FastInterp.slotAlloc` preserves existence of the entry `FnInfo` at `idx`. -/
public theorem slotAlloc_entryInfo {P : Prog} {name : String} {idx : Nat} {info : FnInfo}
    (hFind : P.findFn name = some idx) (hEntry : P.fns[idx]? = some info) :
    (FastInterp.slotAlloc P).fns[idx]? = some ((FastInterp.slotAlloc P).fns[idx]?.getD default) :=
  (slotAlloc_fn_spec P name hFind hEntry).2.1

/-- `FastInterp.slotAlloc` preserves existence of the entry `FnInfo` for any `P' = slotAlloc P`. -/
public theorem slotAllocWith_entryInfo {P P' : Prog} {name : String} {idx : Nat} {info : FnInfo}
    (hFind : P.findFn name = some idx) (hEntry : P.fns[idx]? = some info)
    (hP : P' = FastInterp.slotAlloc P) :
    P'.fns[idx]? = some (P'.fns[idx]?.getD default) := by
  subst hP; exact slotAlloc_entryInfo hFind hEntry

/-- Post-compile bytecode slot allocation preserves `VerifiedProg` (`<= std3`). -/
public theorem VerifiedProg.slotAlloc {M : Module} {P : Prog} {fn : Fn}
    {Pre : List UInt8 → List UInt8 → Nat → Prop}
    {Post : List UInt8 → List UInt8 → Nat → BitVec 64 → Mem 64 → Prop}
    (hr : VerifiedProg M P fn Pre Post) :
    VerifiedProg M (FastInterp.slotAlloc P) fn Pre Post where
  wf := slotAlloc_wf P hr.wf
  closed := slotAlloc_closed P hr.closed
  noStackAlloc := hr.noStackAlloc
  fnSpec := by
    intro g hg; obtain ⟨idx, info, hfind, hget, har⟩ := hr.fnSpec hg
    have hs := slotAlloc_fn_spec P g.name hfind hget
    exact ⟨idx, _, hs.1, hs.2.1, by rw [hs.2.2.1]; exact har⟩
  compileSound := by
    intro g fuel args m res m' hg hrun
    obtain ⟨steps, hrunA⟩ := hr.compileSound hg hrun
    exact slotAlloc_avm_sim hr.wf hrunA
  avmSpec := by
    intro bs1 bs2 n hPre hfit64
    obtain ⟨steps, rc, m', hrunA, hpost⟩ := hr.avmSpec bs1 bs2 n hPre hfit64
    obtain ⟨steps', hrunA'⟩ := slotAlloc_avm_sim hr.wf hrunA
    exact ⟨steps', rc, m', hrunA', hpost⟩

/-- Apply a precomputed `P' = FastInterp.slotAlloc V.P` to `V : Verified6` without recomputing
`slotAlloc`, preserving `M`, `fn`, `entryIdx`, `Pre`, `Post`, termination, and soundness
(`<= std3`). -/
@[expose] public def Verified6.slotAllocWith (V : Verified6) (P' : Prog)
    (hP : P' = FastInterp.slotAlloc V.P) : Verified6 :=
  let entryInfo' := P'.fns[V.entryIdx]?.getD default
  let hComp' := hP.symm ▸ VerifiedProg.slotAlloc V.hComp
  let hFind' := hP.symm ▸ slotAlloc_findFn V.hFind V.hEntry
  let hEntry' := slotAllocWith_entryInfo V.hFind V.hEntry hP
  { M := V.M, P := P', fn := V.fn, entryIdx := V.entryIdx, entryInfo := entryInfo',
    Pre := V.Pre, Post := V.Post, hComp := hComp', hfn := V.hfn, hSig := V.hSig,
    hFind := hFind', hEntry := hEntry',
    hHalts := verifiedProg_halts hComp' V.hfn V.hSig hFind' hEntry',
    hSound := verifiedProg_sound hComp' V.hfn V.hSig hFind' hEntry' }

/-- Apply verified bytecode slot allocation (`FastInterp.slotAlloc`) to any `Verified6` bundle
(composes directly before `Verified6.fuse`: `V.slotAlloc.fuse`). -/
@[expose] public def Verified6.slotAlloc (V : Verified6) : Verified6 :=
  V.slotAllocWith (FastInterp.slotAlloc V.P) rfl

/-- Apply verified parallel bytecode slot allocation (`FastInterp.slotAllocPar`) to any
`Verified6` bundle (composes directly before `Verified6.fusePar`). -/
@[expose] public def Verified6.slotAllocPar (V : Verified6)
    (workers : Nat := defaultParWorkers) (threshold : Nat := defaultParThreshold) : Verified6 :=
  V.slotAllocWith (FastInterp.slotAllocPar V.P workers threshold)
    (FastInterp.slotAllocPar_eq V.P workers threshold)

/-- Post-compile bytecode slot allocation preserves `VerifiedModProp` (`<= std3`). -/
public theorem VerifiedModProp.slotAlloc {M : Module} {P : Prog}
    (hm : VerifiedModProp M P) :
    VerifiedModProp M (FastInterp.slotAlloc P) where
  wf := slotAlloc_wf P hm.wf
  closed := slotAlloc_closed P hm.closed
  noStackAlloc := hm.noStackAlloc
  fnSpec := by
    intro g hg; obtain ⟨idx, info, hfind, hget, har⟩ := hm.fnSpec hg
    have hs := slotAlloc_fn_spec P g.name hfind hget
    exact ⟨idx, _, hs.1, hs.2.1, by rw [hs.2.2.1]; exact har⟩
  compileSound := by
    intro g fuel args m res m' hg hrun
    obtain ⟨steps, hrunA⟩ := hm.compileSound hg hrun
    exact slotAlloc_avm_sim hm.wf hrunA

/-- Apply a precomputed `P' = FastInterp.slotAlloc VM.P` to a multi-entry `VerifiedMod`
without recomputing `slotAlloc` (`<= std3`). -/
@[expose] public def VerifiedMod.slotAllocWith (VM : VerifiedMod) (P' : Prog)
    (hP : P' = FastInterp.slotAlloc VM.P) : VerifiedMod :=
  { M := VM.M, P := P', hMod := hP.symm ▸ VerifiedModProp.slotAlloc VM.hMod }

/-- Apply verified bytecode slot allocation (`FastInterp.slotAlloc`) once to a multi-entry
`VerifiedMod` (`<= std3`). -/
@[expose] public def VerifiedMod.slotAlloc (VM : VerifiedMod) : VerifiedMod :=
  VM.slotAllocWith (FastInterp.slotAlloc VM.P) rfl

/-- Apply verified parallel bytecode slot allocation (`FastInterp.slotAllocPar`) once to a
multi-entry `VerifiedMod` (`<= std3`). -/
@[expose] public def VerifiedMod.slotAllocPar (VM : VerifiedMod)
    (workers : Nat := defaultParWorkers) (threshold : Nat := defaultParThreshold) : VerifiedMod :=
  VM.slotAllocWith (FastInterp.slotAllocPar VM.P workers threshold)
    (FastInterp.slotAllocPar_eq VM.P workers threshold)

/-- Apply verified `slotAlloc` and `fuse` passes to `VM0`, optionally dispatching to
`Task.spawn`-parallel `slotAllocPar` / `fusePar` (via `slotAllocPar_eq` / `fusePar_eq`, `<= std3`)
whenever `useParallel = true` and `P.fns.size ≥ defaultParThreshold`. Keeps `M := VM0.M`
definitionally fixed by `rfl`. -/
@[expose] public def VerifiedMod.slotAllocFuseOpt (VM0 : VerifiedMod)
    (useSlotAlloc : Bool := true) (useFuse : Bool := true)
    (useParallel : Bool := true) : VerifiedMod :=
  let s1 : { P : Prog // VerifiedModProp VM0.M P } :=
    if useSlotAlloc then
      if useParallel && VM0.P.fns.size ≥ defaultParThreshold then
        ⟨FastInterp.slotAllocPar VM0.P,
          (FastInterp.slotAllocPar_eq VM0.P).symm ▸ VerifiedModProp.slotAlloc VM0.hMod⟩
      else
        ⟨FastInterp.slotAlloc VM0.P, VerifiedModProp.slotAlloc VM0.hMod⟩
    else
      ⟨VM0.P, VM0.hMod⟩
  let s2 : { P : Prog // VerifiedModProp VM0.M P } :=
    if useFuse then
      if useParallel && s1.1.fns.size ≥ defaultParThreshold then
        ⟨FastInterp.fusePar s1.1,
          (FastInterp.fusePar_eq s1.1).symm ▸ VerifiedModProp.fuse s1.2⟩
      else
        ⟨FastInterp.fuse s1.1, VerifiedModProp.fuse s1.2⟩
    else
      s1
  { M := VM0.M, P := s2.1, hMod := s2.2 }

/-- Apply verified `slotAlloc` and `fuse` passes to `VM0`, automatically switching to
`Task.spawn`-parallel `slotAllocPar` / `fusePar` (`<= std3`) above `defaultParThreshold`. -/
@[expose] public def VerifiedMod.slotAllocFusePar (VM0 : VerifiedMod)
    (useSlotAlloc : Bool := true) (useFuse : Bool := true) : VerifiedMod :=
  VM0.slotAllocFuseOpt useSlotAlloc useFuse true

end LeanQbe.T.FastInterp
