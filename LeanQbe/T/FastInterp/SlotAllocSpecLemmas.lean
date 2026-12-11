/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.FastInterp.SlotAllocWfLemmas
public import LeanQbe.T.FastInterp.Entry
public import LeanQbe.T.FastInterp.SlotAllocCopyPropLemmas
import LeanQbe.T.FastInterp.FuseLiveLemmas

/-!
# Speculative Copy-Prop Simulation Lemmas (`LeanQbe.T.FastInterp.SlotAllocSpecLemmas`)

Stack/state simulation relations (`StackRel_S`, `StateRel_S`), certificate edge
preservation lemmas, and speculative copy-prop step simulation (`step_spec_sim`) used by
`LeanQbe.T.FastInterp.SlotAllocLemmas`.
-/

set_option autoImplicit false

namespace LeanQbe.T.FastInterp

open LeanQbe.T

/-- Call-stack simulation invariant for `slotAlloc` (preserving `CopyPropCert` invariants across
calls outside the callee return slice). -/
public inductive StackRel_S {P : Prog} (ctx : SlotAllocCtx P) :
    Nat → List AVM.SavedFrame → List AVM.SavedFrame → Prop where
  | nil {curRet : Nat} : StackRel_S ctx curRet [] []
  | cons {curRet idx : Nat} (hidx : idx < P.fns.size) {k : Nat}
      {sf sf' : AVM.SavedFrame} {rest rest' : List AVM.SavedFrame}
      (hk : k < (ctx.slice hidx).size)
      (hpc : sf.pc = P.fns[idx].entry.toNat + k)
      (hpc' : sf'.pc = (ctx.fn' hidx).entry.toNat + (ctx.b hidx).pcMap.getD k 0)
      (hrc : sf.retCount = P.fns[idx].retCount.toNat)
      (hrc' : sf'.retCount = P.fns[idx].retCount.toNat)
      (hrb_le : sf.retBase.toNat + curRet ≤ P.fns[idx].numSlots.toNat)
      (hrb'_le : sf'.retBase.toNat + curRet ≤ (ctx.fn' hidx).numSlots.toNat)
      (hl1 : sf.frame.length = P.fns[idx].numSlots.toNat)
      (hl2 : sf'.frame.length = (ctx.fn' hidx).numSlots.toNat)
      (hreach : (certAt ctx hidx).reach.getD k false = true)
      (hvc_sz : ((certAt ctx hidx).vConst.getD k #[]).size = P.fns[idx].numSlots.toNat)
      (hdf_sz : ((certAt ctx hidx).defd.getD k #[]).size = P.fns[idx].numSlots.toNat)
      (hpc_sz : ((certAt ctx hidx).pConst.getD k #[]).size = (ctx.fn' hidx).numSlots.toNat)
      (hpe_sz : ((certAt ctx hidx).pEq.getD k #[]).size = (ctx.fn' hidx).numSlots.toNat)
      (hdf_wf : ∀ v, v < P.fns[idx].numSlots.toNat →
        ((certAt ctx hidx).defd.getD k #[]).getD v false = true →
        ((ctx.liveIn hidx).getD k #[]).getD v false = true ∧
        (((certAt ctx hidx).vConst.getD k #[]).getD v none).isSome = true)
      (hvc_c : ∀ v c, v < P.fns[idx].numSlots.toNat →
        ((certAt ctx hidx).vConst.getD k #[]).getD v none = some c →
        !(sf.retBase.toNat ≤ v ∧ v < sf.retBase.toNat + curRet) ∧ sf.frame.getD v 0 = c)
      (hpc_c : ∀ p c, p < (ctx.fn' hidx).numSlots.toNat →
        ((certAt ctx hidx).pConst.getD k #[]).getD p none = some c →
        !(sf'.retBase.toNat ≤ p ∧ p < sf'.retBase.toNat + curRet) ∧ sf'.frame.getD p 0 = c)
      (hpe_c : ∀ p q, p < (ctx.fn' hidx).numSlots.toNat →
        ((certAt ctx hidx).pEq.getD k #[]).getD p none = some q →
        q.toNat < (ctx.fn' hidx).numSlots.toNat ∧
        !(sf'.retBase.toNat ≤ p ∧ p < sf'.retBase.toNat + curRet) ∧
        !(sf'.retBase.toNat ≤ q.toNat ∧ q.toNat < sf'.retBase.toNat + curRet) ∧
        sf'.frame.getD p 0 = sf'.frame.getD q.toNat 0)
      (hfa : ∀ v, v < P.fns[idx].numSlots.toNat →
        ((ctx.liveIn hidx).getD k #[]).getD v false = true →
        ((certAt ctx hidx).defd.getD k #[]).getD v false = false →
        let cv := ((ctx.cmap hidx).getD k #[]).getD v 0
        cv.toNat < (ctx.fn' hidx).numSlots.toNat ∧
        (if sf.retBase.toNat ≤ v ∧ v < sf.retBase.toNat + curRet then
          cv.toNat = sf'.retBase.toNat + (v - sf.retBase.toNat)
        else
          !(sf'.retBase.toNat ≤ cv.toNat ∧ cv.toNat < sf'.retBase.toNat + curRet) ∧
          sf.frame.getD v 0 = sf'.frame.getD cv.toNat 0))
      (hrest : StackRel_S ctx P.fns[idx].retCount.toNat rest rest') :
      StackRel_S ctx curRet (sf :: rest) (sf' :: rest')

/-- Full AVM state simulation invariant for `slotAlloc`. -/
@[expose] public def StateRel_S {P : Prog} (ctx : SlotAllocCtx P) (s s' : AVM.State) : Prop :=
  ∃ (idx : Nat) (hidx : idx < P.fns.size) (k : Nat),
    k < (ctx.slice hidx).size ∧
    s.pc = P.fns[idx].entry.toNat + k ∧
    s'.pc = (ctx.fn' hidx).entry.toNat + (ctx.b hidx).pcMap.getD k 0 ∧
    s.retCount = P.fns[idx].retCount.toNat ∧ s'.retCount = P.fns[idx].retCount.toNat ∧
    s.mem = s'.mem ∧
    (certAt ctx hidx).reach.getD k false = true ∧
    CertFrameRel P.fns[idx].numSlots.toNat (ctx.fn' hidx).numSlots.toNat
      ((ctx.liveIn hidx).getD k #[]) ((ctx.cmap hidx).getD k #[])
      ((certAt ctx hidx).vConst.getD k #[]) ((certAt ctx hidx).defd.getD k #[])
      ((certAt ctx hidx).pConst.getD k #[]) ((certAt ctx hidx).pEq.getD k #[])
      s.frame s'.frame ∧
    StackRel_S ctx s.retCount s.stk s'.stk

public theorem instrDef0?_eq_descr (ins : Instr) : instrDef0? ins = saDescrDef0? ins.sem := by
  cases ins <;> rfl

public theorem instrDef1?_eq_descr (ins : Instr) : instrDef1? ins = saDescrDef1? ins.sem := by
  cases ins <;> rfl

public theorem remapSlots_ne_call {src : Slot → Slot} {d0 d1 argB retB resB : Slot}
    {ins : Instr} (hnc : ∀ f a r, ins ≠ .call f a r) :
    ∀ f a r, remapSlots src d0 d1 argB retB resB ins ≠ .call f a r := by
  intro f a r hc
  cases hins : ins <;> rw [hins] at hnc hc <;>
    first | exact absurd rfl (hnc _ _ _) | (dsimp only [remapSlots] at hc; cases hc)

public theorem remapSlots_ne_callTable {src : Slot → Slot} {d0 d1 argB retB resB : Slot}
    {ins : Instr} (hnct : ∀ t i a r ar rc, ins ≠ .callTable t i a r ar rc) :
    ∀ t i a r ar rc, remapSlots src d0 d1 argB retB resB ins ≠ .callTable t i a r ar rc := by
  intro t i a r ar rc hc
  cases hins : ins <;> rw [hins] at hnct hc <;>
    first | exact absurd rfl (hnct _ _ _ _ _ _) | (dsimp only [remapSlots] at hc; cases hc)


public theorem certRel_of_edge_match {P : Prog} (ctx : SlotAllocCtx P) {idx t : Nat}
    (hidx : idx < P.fns.size) (ht : t < (ctx.slice hidx).size)
    {outVC : Array (Option UInt64)} {outPC : Array (Option UInt64)} {outPE : Array (Option Slot)}
    {f₁ : List UInt64} {f'₁ : List UInt64}
    {s₁ s'₁ : AVM.State}
    (hreach : (certAt ctx hidx).reach.getD t false = true)
    (hs1 : s₁.pc = P.fns[idx].entry.toNat + t ∧ s₁.frame = f₁ ∧
      s₁.retCount = P.fns[idx].retCount.toNat)
    (hs'1 : s'₁.pc = (ctx.fn' hidx).entry.toNat + (ctx.b hidx).pcMap.getD t 0 ∧ s'₁.frame = f'₁ ∧
      s'₁.retCount = P.fns[idx].retCount.toNat)
    (hmem : s₁.mem = s'₁.mem) (hstk : StackRel_S ctx s₁.retCount s₁.stk s'₁.stk)
    (hf1_len : f₁.length = P.fns[idx].numSlots.toNat)
    (hf'1_len : f'₁.length = (ctx.fn' hidx).numSlots.toNat)
    (hvc_out : ∀ v c, v < P.fns[idx].numSlots.toNat →
      outVC.getD v none = some c → f₁.getD v 0 = c)
    (hpc_out : ∀ p c, p < (ctx.fn' hidx).numSlots.toNat →
      outPC.getD p none = some c → f'₁.getD p 0 = c)
    (hpe_out : ∀ p q, p < (ctx.fn' hidx).numSlots.toNat →
      outPE.getD p none = some q →
      q.toNat < (ctx.fn' hidx).numSlots.toNat ∧ f'₁.getD p 0 = f'₁.getD q.toNat 0)
    (hsub_vc : allBelow P.fns[idx].numSlots.toNat (fun v =>
      match ((certAt ctx hidx).vConst.getD t #[]).getD v none with
      | none => true | some c => outVC.getD v none == some c) = true)
    (hsub_pc : allBelow (ctx.fn' hidx).numSlots.toNat (fun p =>
      match ((certAt ctx hidx).pConst.getD t #[]).getD p none with
      | none => true | some c => outPC.getD p none == some c) = true)
    (hsub_pe : allBelow (ctx.fn' hidx).numSlots.toNat (fun p =>
      match ((certAt ctx hidx).pEq.getD t #[]).getD p none with
      | none => true | some q => outPE.getD p none == some q) = true)
    (hmap_live : ∀ v, v < P.fns[idx].numSlots.toNat →
      ((ctx.liveIn hidx).getD t #[]).getD v false = true →
      ((certAt ctx hidx).defd.getD t #[]).getD v false = false →
      (((ctx.cmap hidx).getD t #[]).getD v 0).toNat < (ctx.fn' hidx).numSlots.toNat ∧
      f₁.getD v 0 = f'₁.getD (((ctx.cmap hidx).getD t #[]).getD v 0).toNat 0) :
    StateRel_S ctx s₁ s'₁ := by
  have ⟨hvs, hds, hps, hpes, hdf, hpe_lt, _⟩ := cert_row_wf ctx hidx ht hreach
  have ⟨_, hcsz, _⟩ := ctx.cmap_ok_at hidx ht
  refine ⟨idx, hidx, t, ht, hs1.1, hs'1.1, hs1.2.2, hs'1.2.2, hmem, hreach,
    ⟨hs1.2.1 ▸ hf1_len, hs'1.2.1 ▸ hf'1_len, ctx.liveRow_sz hidx ht, hcsz, hvs, hds, hps, hpes,
      hdf, hpe_lt, fun v hv c hvc => ?_, fun v hv hlv hndv => ?_,
      fun p hp c hpc => ?_, fun p hp q hpe => ?_⟩, hstk⟩
  · have h := (allBelow_iff _ _).mp hsub_vc v hv
    simp only [hvc, beq_iff_eq] at h; rw [hs1.2.1]; exact hvc_out v c hv h
  · rw [hs1.2.1, hs'1.2.1]; exact hmap_live v hv hlv hndv
  · have h := (allBelow_iff _ _).mp hsub_pc p hp
    simp only [hpc, beq_iff_eq] at h; rw [hs'1.2.1]; exact hpc_out p c hp h
  · have h := (allBelow_iff _ _).mp hsub_pe p hp
    simp only [hpe, beq_iff_eq] at h; rw [hs'1.2.1]; exact (hpe_out p q hp h).2

public theorem certRel_of_edge_set1 {P : Prog} (ctx : SlotAllocCtx P) {idx k t : Nat}
    (hidx : idx < P.fns.size) (_hk : k < (ctx.slice hidx).size) (ht : t < (ctx.slice hidx).size)
    {ins : Instr} {row : Array Slot} {dfPre : Array Bool}
    {pcA outVC outPC : Array (Option UInt64)} {peA outPE : Array (Option Slot)}
    {sd0 d0 d1 retB : Slot} {f f'A f₁ f'₁ : List UInt64} {s₁ s'₁ : AVM.State}
    (hs1 : s₁.pc = P.fns[idx].entry.toNat + t ∧ s₁.frame = f₁ ∧
      s₁.retCount = P.fns[idx].retCount.toNat)
    (hs'1 : s'₁.pc = (ctx.fn' hidx).entry.toNat + (ctx.b hidx).pcMap.getD t 0 ∧ s'₁.frame = f'₁ ∧
      s'₁.retCount = P.fns[idx].retCount.toNat)
    (hmem : s₁.mem = s'₁.mem) (hstk : StackRel_S ctx s₁.retCount s₁.stk s'₁.stk)
    (hf1_len : f₁.length = P.fns[idx].numSlots.toNat)
    (hf'1_len : f'₁.length = (ctx.fn' hidx).numSlots.toNat)
    (h0 : instrDef0? ins = some sd0) (h1 : instrDef1? ins = none)
    (hfrA : CertFrameRel P.fns[idx].numSlots.toNat (ctx.fn' hidx).numSlots.toNat
      ((ctx.liveIn hidx).getD k #[]) row
      ((certAt ctx hidx).vConst.getD k #[]) dfPre pcA peA f f'A)
    (hvc_out : ∀ v c, v < P.fns[idx].numSlots.toNat →
      outVC.getD v none = some c → f₁.getD v 0 = c)
    (hpc_out : ∀ p c, p < (ctx.fn' hidx).numSlots.toNat →
      outPC.getD p none = some c → f'₁.getD p 0 = c)
    (hpe_out : ∀ p q, p < (ctx.fn' hidx).numSlots.toNat →
      outPE.getD p none = some q →
      q.toNat < (ctx.fn' hidx).numSlots.toNat ∧ f'₁.getD p 0 = f'₁.getD q.toNat 0)
    (hf1_sd0 : f₁.getD sd0.toNat 0 = f'₁.getD d0.toNat 0)
    (hf1_ne : ∀ v, v ≠ sd0.toNat → f₁.getD v 0 = f.getD v 0)
    (hf'1_ne : ∀ p, p ≠ d0.toNat → f'₁.getD p 0 = f'A.getD p 0)
    (hlback : ∀ v, v < P.fns[idx].numSlots.toNat →
      ((ctx.liveIn hidx).getD t #[]).getD v false = true → v ≠ sd0.toNat →
      ((ctx.liveIn hidx).getD k #[]).getD v false = true)
    (hsucc : checkCertSuccEdge P.fns P.fns[idx].numSlots.toNat (ctx.fn' hidx).numSlots.toNat
      (ctx.liveIn hidx) (ctx.cmap hidx) (certAt ctx hidx) ins row dfPre outVC outPC outPE
      false false d0 d1 retB t = true) :
    StateRel_S ctx s₁ s'₁ := by
  unfold checkCertSuccEdge at hsucc; rw [Bool.and_eq_true] at hsucc
  rcases hsucc with ⟨hreach, hrest⟩; dsimp only at hrest
  simp only [Bool.and_eq_true, Bool.false_eq_true, ↓reduceIte] at hrest
  rcases hrest with ⟨⟨⟨hvc, hpc⟩, hpe⟩, hmap⟩
  have ⟨_, _, hclt⟩ := ctx.cmap_ok_at hidx ht
  refine certRel_of_edge_match ctx hidx ht hreach hs1 hs'1 hmem hstk hf1_len hf'1_len
    hvc_out hpc_out hpe_out hvc hpc hpe fun v hv hlv hndv => ?_
  refine ⟨hclt v hv hlv, ?_⟩
  have hall := (allBelow_iff _ _).mp hmap v hv
  simp only [hlv, hndv, Bool.not_true, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
    h0, h1] at hall
  by_cases hvd : v = sd0.toNat
  · simp only [hvd, beq_self_eq_true, ↓reduceIte, beq_iff_eq] at hall
    rw [hvd, hall]; exact hf1_sd0
  · have hvf : (v == sd0.toNat) = false := beq_false_of_ne hvd
    simp only [hvf, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, Bool.and_eq_true,
      Bool.not_eq_true', beq_iff_eq, bne_iff_ne] at hall
    rcases hall with ⟨⟨hnd_p, hcm_eq⟩, hdisj⟩ | hconst
    · rw [hf1_ne v hvd]
      have hlk := hlback v hv hlv hvd
      have ⟨hcv_lt, hfv_eq⟩ := hfrA.agree v hv hlk hnd_p
      rcases hdisj with hne_d | hconst
      · rw [hcm_eq, hf'1_ne _ (fun h => hne_d (UInt16.toNat.inj h))]; exact hfv_eq
      · cases hov : outVC.getD v none with
        | none =>
          have hov' := hov; simp only [Array.getD] at hov' hconst
          rw [hov'] at hconst; cases hconst
        | some c1 =>
          cases hop : outPC.getD d0.toNat none with
          | none =>
            have hov' := hov; have hop' := hop
            simp only [Array.getD] at hov' hop' hconst
            rw [hov', hop'] at hconst; cases hconst
          | some c2 =>
            have hov' := hov; have hop' := hop
            simp only [Array.getD] at hov' hop' hconst
            rw [hov', hop'] at hconst; simp only [beq_iff_eq] at hconst
            rw [hcm_eq]
            by_cases hcv_d0 : row.getD v 0 = d0
            · rw [hcv_d0] at hcv_lt ⊢
              rw [← hf1_ne v hvd, hvc_out v c1 hv hov, hpc_out d0.toNat c2 hcv_lt hop, hconst]
            · rw [hf'1_ne _ (fun h => hcv_d0 (UInt16.toNat.inj h))]; exact hfv_eq
    · cases hov : outVC.getD v none with
      | none =>
        have hov' := hov; simp only [Array.getD] at hov' hconst
        rw [hov'] at hconst; cases hconst
      | some c1 =>
        cases hop : outPC.getD (((ctx.cmap hidx).getD t #[]).getD v 0).toNat none with
        | none =>
          have hov' := hov; have hop' := hop
          simp only [Array.getD] at hov' hop' hconst
          rw [hov', hop'] at hconst; cases hconst
        | some c2 =>
          have hov' := hov; have hop' := hop
          simp only [Array.getD] at hov' hop' hconst
          rw [hov', hop'] at hconst; simp only [beq_iff_eq] at hconst
          rw [hvc_out v c1 hv hov, hpc_out _ c2 (hclt v hv hlv) hop, hconst]

public theorem certRel_of_edge_set2 {P : Prog} (ctx : SlotAllocCtx P) {idx k t : Nat}
    (hidx : idx < P.fns.size) (_hk : k < (ctx.slice hidx).size) (ht : t < (ctx.slice hidx).size)
    {ins : Instr} {row : Array Slot} {dfPre : Array Bool}
    {pcA outVC outPC : Array (Option UInt64)} {peA outPE : Array (Option Slot)}
    {sd0 sd1 d0 d1 retB : Slot} {f f'A f₁ f'₁ : List UInt64} {s₁ s'₁ : AVM.State}
    (hs1 : s₁.pc = P.fns[idx].entry.toNat + t ∧ s₁.frame = f₁ ∧
      s₁.retCount = P.fns[idx].retCount.toNat)
    (hs'1 : s'₁.pc = (ctx.fn' hidx).entry.toNat + (ctx.b hidx).pcMap.getD t 0 ∧ s'₁.frame = f'₁ ∧
      s'₁.retCount = P.fns[idx].retCount.toNat)
    (hmem : s₁.mem = s'₁.mem) (hstk : StackRel_S ctx s₁.retCount s₁.stk s'₁.stk)
    (hf1_len : f₁.length = P.fns[idx].numSlots.toNat)
    (hf'1_len : f'₁.length = (ctx.fn' hidx).numSlots.toNat)
    (h0 : instrDef0? ins = some sd0) (h1 : instrDef1? ins = some sd1)
    (hfrA : CertFrameRel P.fns[idx].numSlots.toNat (ctx.fn' hidx).numSlots.toNat
      ((ctx.liveIn hidx).getD k #[]) row
      ((certAt ctx hidx).vConst.getD k #[]) dfPre pcA peA f f'A)
    (hvc_out : ∀ v c, v < P.fns[idx].numSlots.toNat →
      outVC.getD v none = some c → f₁.getD v 0 = c)
    (hpc_out : ∀ p c, p < (ctx.fn' hidx).numSlots.toNat →
      outPC.getD p none = some c → f'₁.getD p 0 = c)
    (hpe_out : ∀ p q, p < (ctx.fn' hidx).numSlots.toNat →
      outPE.getD p none = some q →
      q.toNat < (ctx.fn' hidx).numSlots.toNat ∧ f'₁.getD p 0 = f'₁.getD q.toNat 0)
    (hf1_sd0 : f₁.getD sd0.toNat 0 = f'₁.getD d0.toNat 0)
    (hf1_sd1 : f₁.getD sd1.toNat 0 = f'₁.getD d1.toNat 0)
    (hf1_ne : ∀ v, v ≠ sd0.toNat → v ≠ sd1.toNat → f₁.getD v 0 = f.getD v 0)
    (hf'1_ne : ∀ p, p ≠ d0.toNat → p ≠ d1.toNat → f'₁.getD p 0 = f'A.getD p 0)
    (hlback : ∀ v, v < P.fns[idx].numSlots.toNat →
      ((ctx.liveIn hidx).getD t #[]).getD v false = true → v ≠ sd0.toNat → v ≠ sd1.toNat →
      ((ctx.liveIn hidx).getD k #[]).getD v false = true)
    (hsucc : checkCertSuccEdge P.fns P.fns[idx].numSlots.toNat (ctx.fn' hidx).numSlots.toNat
      (ctx.liveIn hidx) (ctx.cmap hidx) (certAt ctx hidx) ins row dfPre outVC outPC outPE
      false false d0 d1 retB t = true) :
    StateRel_S ctx s₁ s'₁ := by
  unfold checkCertSuccEdge at hsucc; rw [Bool.and_eq_true] at hsucc
  rcases hsucc with ⟨hreach, hrest⟩; dsimp only at hrest
  simp only [Bool.and_eq_true, Bool.false_eq_true, ↓reduceIte] at hrest
  rcases hrest with ⟨⟨⟨hvc, hpc⟩, hpe⟩, hmap⟩
  have ⟨_, _, hclt⟩ := ctx.cmap_ok_at hidx ht
  refine certRel_of_edge_match ctx hidx ht hreach hs1 hs'1 hmem hstk hf1_len hf'1_len
    hvc_out hpc_out hpe_out hvc hpc hpe fun v hv hlv hndv => ?_
  refine ⟨hclt v hv hlv, ?_⟩
  have hall := (allBelow_iff _ _).mp hmap v hv
  simp only [hlv, hndv, Bool.not_true, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
    h0, h1] at hall
  by_cases hv1 : v = sd1.toNat
  · simp only [hv1, beq_self_eq_true, ↓reduceIte, beq_iff_eq] at hall
    rw [hv1, hall]; exact hf1_sd1
  · have hf1b : (v == sd1.toNat) = false := beq_false_of_ne hv1
    simp only [hf1b, Bool.false_eq_true, ↓reduceIte] at hall
    by_cases hv0 : v = sd0.toNat
    · simp only [hv0, beq_self_eq_true, ↓reduceIte, beq_iff_eq] at hall
      rw [hv0, hall]; exact hf1_sd0
    · have hf0b : (v == sd0.toNat) = false := beq_false_of_ne hv0
      simp only [hf0b, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
        Bool.not_eq_true', beq_iff_eq, bne_iff_ne] at hall
      rcases hall with ⟨⟨⟨hndp, hcm_eq⟩, hd0ne⟩, hd1ne⟩
      rw [hf1_ne v hv0 hv1, hcm_eq,
        hf'1_ne _ (fun h => hd0ne (UInt16.toNat.inj h)) (fun h => hd1ne (UInt16.toNat.inj h))]
      exact (hfrA.agree v hv (hlback v hv hlv hv0 hv1) hndp).2

public theorem certRel_of_edge_same {P : Prog} (ctx : SlotAllocCtx P) {idx k t : Nat}
    (hidx : idx < P.fns.size) (ht : t < (ctx.slice hidx).size)
    {ins : Instr} {row : Array Slot} {dfPre : Array Bool}
    {pcA outVC outPC : Array (Option UInt64)} {peA outPE : Array (Option Slot)}
    {skipped isFoldBr : Bool} {d0 d1 retB : Slot} {f f'A : List UInt64} {s₁ s'₁ : AVM.State}
    (hs1 : s₁.pc = P.fns[idx].entry.toNat + t ∧ s₁.frame = f ∧
      s₁.retCount = P.fns[idx].retCount.toNat)
    (hs'1 : s'₁.pc = (ctx.fn' hidx).entry.toNat + (ctx.b hidx).pcMap.getD t 0 ∧ s'₁.frame = f'A ∧
      s'₁.retCount = P.fns[idx].retCount.toNat)
    (hmem : s₁.mem = s'₁.mem) (hstk : StackRel_S ctx s₁.retCount s₁.stk s'₁.stk)
    (hf1_len : f.length = P.fns[idx].numSlots.toNat)
    (hf'1_len : f'A.length = (ctx.fn' hidx).numSlots.toNat)
    (h0 : instrDef0? ins = none) (hnc : ∀ fn a r, ins ≠ .call fn a r)
    (hnct : ∀ t i a r ar rc, ins ≠ .callTable t i a r ar rc)
    (hsk_cp : skipped = true → isCopyInstr ins = none)
    (hfrA : CertFrameRel P.fns[idx].numSlots.toNat (ctx.fn' hidx).numSlots.toNat
      ((ctx.liveIn hidx).getD k #[]) row
      ((certAt ctx hidx).vConst.getD k #[]) dfPre pcA peA f f'A)
    (hvc_out : ∀ v c, v < P.fns[idx].numSlots.toNat →
      outVC.getD v none = some c → f.getD v 0 = c)
    (hpc_out : ∀ p c, p < (ctx.fn' hidx).numSlots.toNat →
      outPC.getD p none = some c → f'A.getD p 0 = c)
    (hpe_out : ∀ p q, p < (ctx.fn' hidx).numSlots.toNat →
      outPE.getD p none = some q →
      q.toNat < (ctx.fn' hidx).numSlots.toNat ∧ f'A.getD p 0 = f'A.getD q.toNat 0)
    (hlback : ∀ v, v < P.fns[idx].numSlots.toNat →
      ((ctx.liveIn hidx).getD t #[]).getD v false = true →
      ((ctx.liveIn hidx).getD k #[]).getD v false = true)
    (hsucc : checkCertSuccEdge P.fns P.fns[idx].numSlots.toNat (ctx.fn' hidx).numSlots.toNat
      (ctx.liveIn hidx) (ctx.cmap hidx) (certAt ctx hidx) ins row dfPre outVC outPC outPE
      skipped isFoldBr d0 d1 retB t = true) :
    StateRel_S ctx s₁ s'₁ := by
  unfold checkCertSuccEdge at hsucc; rw [Bool.and_eq_true] at hsucc
  rcases hsucc with ⟨hreach, hrest⟩; dsimp only at hrest
  simp only [Bool.and_eq_true] at hrest
  rcases hrest with ⟨⟨⟨hvc, hpc⟩, hpe⟩, hmap⟩
  have h1 : instrDef1? ins = none := by
    cases hins : ins <;> rw [hins] at h0 <;> first | exact rfl | cases h0
  have ⟨_, _, hclt⟩ := ctx.cmap_ok_at hidx ht
  refine certRel_of_edge_match ctx hidx ht hreach hs1 hs'1 hmem hstk hf1_len hf'1_len
    hvc_out hpc_out hpe_out hvc hpc hpe fun v hv hlv hndv => ?_
  refine ⟨hclt v hv hlv, ?_⟩
  have hall := (allBelow_iff _ _).mp hmap v hv
  simp only [hlv, hndv, Bool.not_true, Bool.false_or, Bool.false_eq_true, ↓reduceIte] at hall
  have hcase : dfPre.getD v false = false ∧
      ((ctx.cmap hidx).getD t #[]).getD v 0 = row.getD v 0 := by
    cases skipped with
    | true =>
      simp only [hsk_cp rfl, h0, ↓reduceIte, Bool.and_eq_true,
        Bool.not_eq_true', beq_iff_eq] at hall
      exact hall
    | false =>
      cases isFoldBr with
      | true =>
        simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true',
          beq_iff_eq] at hall
        exact hall
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hall
        rw [h1, h0] at hall; dsimp only at hall
        cases hci : ins with
        | call f a r => exact absurd hci (hnc f a r)
        | callTable t i a r ar rc => exact absurd hci (hnct t i a r ar rc)
        | _ =>
          simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hall
          exact hall
  rw [hcase.2]
  exact (hfrA.agree v hv (hlback v hv hlv) hcase.1).2

public theorem certRel_at_entry {P : Prog} (ctx : SlotAllocCtx P) {idx : Nat}
    (hidx : idx < P.fns.size) (args : List UInt64) :
    0 < (ctx.slice hidx).size ∧
    (ctx.b hidx).pcMap.getD 0 0 = 0 ∧
    (certAt ctx hidx).reach.getD 0 false = true ∧
    CertFrameRel P.fns[idx].numSlots.toNat (ctx.fn' hidx).numSlots.toNat
      ((ctx.liveIn hidx).getD 0 #[]) ((ctx.cmap hidx).getD 0 #[])
      ((certAt ctx hidx).vConst.getD 0 #[]) ((certAt ctx hidx).defd.getD 0 #[])
      ((certAt ctx hidx).pConst.getD 0 #[]) ((certAt ctx hidx).pEq.getD 0 #[])
      (AVM.initFrame P.fns[idx].numSlots.toNat args)
      (AVM.initFrame (ctx.fn' hidx).numSlots.toNat args) := by
  have ⟨hsl_pos, _, _, _, _, hpm0, _, _, h0_all, _, _⟩ :=
    checkFnSlotAlloc_spec (ctx.alloc_ok hidx)
  have ⟨_, hcsz, hclt⟩ := ctx.cmap_ok_at hidx (k := 0) hsl_pos
  have hreach0 : (certAt ctx hidx).reach.getD 0 false = true := by
    have hc := cert_check_of_ctx ctx hidx
    unfold checkCopyPropCert at hc; simp only [Bool.and_eq_true] at hc; exact hc.1.1.1.2
  have ⟨hvs, hds, hps, hpes, hdf, hpe, _⟩ := cert_row_wf ctx hidx hsl_pos hreach0
  have h0_cert : (∀ v, v < P.fns[idx].numSlots.toNat →
      ((certAt ctx hidx).vConst.getD 0 #[]).getD v none = none ∧
      ((certAt ctx hidx).defd.getD 0 #[]).getD v false = false) ∧
    (∀ p, p < (ctx.fn' hidx).numSlots.toNat →
      ((certAt ctx hidx).pConst.getD 0 #[]).getD p none = none ∧
      ((certAt ctx hidx).pEq.getD 0 #[]).getD p none = none) := by
    have hc := cert_check_of_ctx ctx hidx
    unfold checkCopyPropCert at hc; simp only [Bool.and_eq_true] at hc
    have hns' : (ctx.fn' hidx).numSlots.toNat = (ctx.b hidx).newNumSlots.toNat :=
      congrArg UInt16.toNat (ctx.fn'_info hidx).2.2.2.2.1
    refine ⟨fun v hv => ?_, fun p hp => ?_⟩
    · have h := (allBelow_iff _ _).mp hc.1.1.2 v hv
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h; exact h
    · have h := (allBelow_iff _ _).mp hc.1.2 p (hns' ▸ hp)
      simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h
  refine ⟨hsl_pos, hpm0, hreach0, initFrame_length _ _, initFrame_length _ _,
    ctx.liveRow_sz hidx hsl_pos, hcsz, hvs, hds, hps, hpes, hdf, hpe,
    (fun v hv c hvc => by rw [(h0_cert.1 v hv).1] at hvc; cases hvc),
    (fun v hv hl0 _ => ?_),
    (fun p hp c hpc => by rw [(h0_cert.2 p hp).1] at hpc; cases hpc),
    (fun p hp q hpe => by rw [(h0_cert.2 p hp).2] at hpe; cases hpe)⟩
  have ⟨_, hcm0⟩ := h0_all v hv hl0; refine ⟨hclt v hv hl0, ?_⟩
  rw [hcm0, initFrame_getD_lt _ _ hv, initFrame_getD_lt _ _ (hcm0 ▸ hclt v hv hl0)]


public theorem finish_set1 {P : Prog} (ctx : SlotAllocCtx P) {s s'A : AVM.State}
    {idx : Nat} (hidx : idx < P.fns.size) {k t : Nat}
    {ins ins' : Instr} {dfPre : Array Bool}
    {pcA : Array (Option UInt64)} {peA : Array (Option Slot)} {sd0 d0 d1 retB : Slot}
    {val : UInt64} {pc1 pc'1 : Nat}
    (hk : k < (ctx.slice hidx).size) (ht : t < (ctx.slice hidx).size)
    (hins : ins = (ctx.slice hidx)[k]'hk)
    (hpc1 : pc1 = P.fns[idx].entry.toNat + t)
    (hpc'1 : pc'1 = (ctx.fn' hidx).entry.toNat + (ctx.b hidx).pcMap.getD t 0)
    (hs_rc : s.retCount = P.fns[idx].retCount.toNat)
    (hs'_rc : s'A.retCount = P.fns[idx].retCount.toNat) (hmem : s.mem = s'A.mem)
    (hfrA : CertFrameRel P.fns[idx].numSlots.toNat (ctx.fn' hidx).numSlots.toNat
      ((ctx.liveIn hidx).getD k #[]) ((ctx.cmap hidx).getD k #[])
      ((certAt ctx hidx).vConst.getD k #[]) dfPre pcA peA s.frame s'A.frame)
    (hstk : StackRel_S ctx s.retCount s.stk s'A.stk)
    (h0 : instrDef0? ins = some sd0) (h1 : instrDef1? ins = none)
    (h0' : instrDef0? ins' = some d0) (h1' : instrDef1? ins' = none)
    (hsd0 : sd0.toNat < P.fns[idx].numSlots.toNat)
    (hd0 : d0.toNat < (ctx.fn' hidx).numSlots.toNat)
    (hms : t ∈ instrSuccs P.fns[idx].entry.toNat (ctx.slice hidx).size k ins)
    (heval : ∀ c, evalConstInstr (fun u => ((certAt ctx hidx).vConst.getD k #[]).getD u.toNat none)
      ins = some c → val = c)
    (hmovI : ∀ imm, ins' = .movI d0 imm → val = imm)
    (hcopy : ∀ a', (ins' = .mov d0 a' ∨ ins' = .zext d0 a') →
      a'.toNat < (ctx.fn' hidx).numSlots.toNat ∧ val = s'A.frame.getD a'.toNat 0)
    (hsucc : checkCertSuccEdge P.fns P.fns[idx].numSlots.toNat (ctx.fn' hidx).numSlots.toNat
      (ctx.liveIn hidx) (ctx.cmap hidx) (certAt ctx hidx) ins ((ctx.cmap hidx).getD k #[]) dfPre
      (nextOutVC P.fns ((certAt ctx hidx).vConst.getD k #[]) ins)
      (nextOutPhys P.fns pcA peA ins').1 (nextOutPhys P.fns pcA peA ins').2
      false false d0 d1 retB t = true) :
    StateRel_S ctx { s with pc := pc1, frame := AVM.frameSet s.frame sd0 val }
      { s'A with pc := pc'1, frame := AVM.frameSet s'A.frame d0 val } := by
  have ⟨_, _, hlback⟩ := ctx.liveSucc_at hidx hk (hins ▸ hms)
  have hvc_out := nextOutVC_set1_ok P.fns ((certAt ctx hidx).vConst.getD k #[])
    hfrA.vc_sz hfrA.f_len hsd0 (fun v c hv h => hfrA.vc_ok v hv c h)
    h0 h1 heval
  have ⟨hpe_lt, hpc_out, hpe_out⟩ := nextOutPhys_set1_ok P.fns pcA peA
    hfrA.pc_sz hfrA.pe_sz hfrA.f'_len hd0 rfl
    (fun p q hp h => hfrA.pe_lt p hp q h)
    (fun p c hp h => hfrA.pc_ok p hp c h)
    (fun p q hp h => hfrA.pe_ok p hp q h)
    h0' h1' hmovI hcopy
  refine certRel_of_edge_set1 ctx hidx hk ht ⟨hpc1, rfl, hs_rc⟩ ⟨hpc'1, rfl, hs'_rc⟩ hmem hstk
    (by simpa [AVM.frameSet] using hfrA.f_len) (by simpa [AVM.frameSet] using hfrA.f'_len)
    h0 h1 hfrA hvc_out hpc_out (fun p q hp h => ⟨hpe_lt p q hp h, hpe_out p q hp h⟩)
    ?_ ?_ ?_ ?_ hsucc
  · rw [frameSet_getD_eq (hfrA.f_len ▸ hsd0), frameSet_getD_eq (hfrA.f'_len ▸ hd0)]
  · intro v hne; exact frameSet_getD_ne s.frame sd0 val hne
  · intro p hne; exact frameSet_getD_ne s'A.frame d0 val hne
  · intro v hv hlv hne
    refine hlback v hv hlv ?_
    rw [← hins, sa_isDefSlot_eq_descr]
    exact saDescrIsDefSlot_def1 (by rwa [← instrDef0?_eq_descr])
      (by rwa [← instrDef1?_eq_descr]) hne

public theorem finish_same {P : Prog} (ctx : SlotAllocCtx P) {s s'A : AVM.State}
    {idx : Nat} (hidx : idx < P.fns.size) {k t : Nat}
    {ins ins' : Instr} {dfPre : Array Bool}
    {pcA : Array (Option UInt64)} {peA : Array (Option Slot)} {d0 d1 retB : Slot}
    {isFoldBr : Bool} {pc1 pc'1 : Nat} {m1 : Mem 64}
    (hk : k < (ctx.slice hidx).size) (ht : t < (ctx.slice hidx).size)
    (hins : ins = (ctx.slice hidx)[k]'hk)
    (hpc1 : pc1 = P.fns[idx].entry.toNat + t)
    (hpc'1 : pc'1 = (ctx.fn' hidx).entry.toNat + (ctx.b hidx).pcMap.getD t 0)
    (hs_rc : s.retCount = P.fns[idx].retCount.toNat)
    (hs'_rc : s'A.retCount = P.fns[idx].retCount.toNat)
    (hfrA : CertFrameRel P.fns[idx].numSlots.toNat (ctx.fn' hidx).numSlots.toNat
      ((ctx.liveIn hidx).getD k #[]) ((ctx.cmap hidx).getD k #[])
      ((certAt ctx hidx).vConst.getD k #[]) dfPre pcA peA s.frame s'A.frame)
    (hstk : StackRel_S ctx s.retCount s.stk s'A.stk)
    (h0 : instrDef0? ins = none) (hnc : ∀ fn a r, ins ≠ .call fn a r)
    (hnct : ∀ t i a r ar rc, ins ≠ .callTable t i a r ar rc)
    (h0' : instrDef0? ins' = none) (hnc' : ∀ fn a r, ins' ≠ .call fn a r)
    (hnct' : ∀ t i a r ar rc, ins' ≠ .callTable t i a r ar rc)
    (hms : t ∈ instrSuccs P.fns[idx].entry.toNat (ctx.slice hidx).size k ins)
    (hsucc : checkCertSuccEdge P.fns P.fns[idx].numSlots.toNat (ctx.fn' hidx).numSlots.toNat
      (ctx.liveIn hidx) (ctx.cmap hidx) (certAt ctx hidx) ins ((ctx.cmap hidx).getD k #[]) dfPre
      (nextOutVC P.fns ((certAt ctx hidx).vConst.getD k #[]) ins)
      (nextOutPhys P.fns pcA peA ins').1 (nextOutPhys P.fns pcA peA ins').2
      false isFoldBr d0 d1 retB t = true) :
    StateRel_S ctx { s with pc := pc1, mem := m1 } { s'A with pc := pc'1, mem := m1 } := by
  have ⟨_, _, hlback⟩ := ctx.liveSucc_at hidx hk (hins ▸ hms)
  have h1 : instrDef1? ins = none := by
    cases hins' : ins <;> rw [hins'] at h0 <;> first | exact rfl | cases h0
  have hnd : ∀ v, isDefSlot P.fns ins v = false := fun v => by
    have ⟨_, hnd⟩ := saDescrNoDef_props (fns := P.fns) (d := ins.sem)
      (by rwa [← instrDef0?_eq_descr])
      (fun fn a r h => by cases ins <;> first | exact absurd rfl (hnc _ _ _) | cases h)
      (fun t i a r ar rc h => by
        cases ins <;> first | exact absurd rfl (hnct _ _ _ _ _ _) | cases h)
    rw [sa_isDefSlot_eq_descr]; exact hnd v
  have hvc_eq := nextOutVC_eq_of_noDef P.fns ((certAt ctx hidx).vConst.getD k #[]) h0 hnc hnct
  have hp_eq := nextOutPhys_eq_of_noDef P.fns pcA peA h0' hnc' hnct'
  refine certRel_of_edge_same ctx hidx ht ⟨hpc1, rfl, hs_rc⟩ ⟨hpc'1, rfl, hs'_rc⟩ rfl hstk
    hfrA.f_len hfrA.f'_len h0 hnc hnct (fun h => by cases h) hfrA ?_ ?_ ?_ ?_ hsucc
  · intro v c hv hvc; rw [hvc_eq] at hvc; exact hfrA.vc_ok v hv c hvc
  · intro p c hp hpc; rw [hp_eq] at hpc; exact hfrA.pc_ok p hp c hpc
  · intro p q hp hpe; rw [hp_eq] at hpe
    exact ⟨hfrA.pe_lt p hp q hpe, hfrA.pe_ok p hp q hpe⟩
  · intro v hv hlv; exact hlback v hv hlv (by rw [← hins]; exact hnd v)


private theorem step_spec_const_sim {P : Prog} (ctx : SlotAllocCtx P) {s s'A : AVM.State}
    {idx : Nat} (hidx : idx < P.fns.size) {k j : Nat} (hk : k < (ctx.slice hidx).size)
    {dfPre : Array Bool} {pcA : Array (Option UInt64)} {peA : Array (Option Slot)}
    {ins ins' : Instr} {d0 d1 retB : Slot} {imm : UInt64}
    (hs_pc : s.pc = P.fns[idx].entry.toNat + k)
    (hs'_pc : s'A.pc = (ctx.fn' hidx).entry.toNat + j)
    (hs_rc : s.retCount = P.fns[idx].retCount.toNat)
    (hs'_rc : s'A.retCount = P.fns[idx].retCount.toNat) (hmem : s.mem = s'A.mem)
    (hins : ins = (ctx.slice hidx)[k]'hk)
    (hc' : ctx.P'.code[s'A.pc]? =
      some (remapInstr (ctx.b hidx).pcMap P.fns[idx].entry.toNat (ctx.fn' hidx).entry.toNat ins'))
    (hfrA : CertFrameRel P.fns[idx].numSlots.toNat (ctx.fn' hidx).numSlots.toNat
      ((ctx.liveIn hidx).getD k #[]) ((ctx.cmap hidx).getD k #[])
      ((certAt ctx hidx).vConst.getD k #[]) dfPre pcA peA s.frame s'A.frame)
    (hstk : StackRel_S ctx s.retCount s.stk s'A.stk)
    (hwf' : ins'.wf P.fns { P.fns[idx] with numSlots := (ctx.b hidx).newNumSlots } = true)
    (hev : evalConstInstr (fun u => ((certAt ctx hidx).vConst.getD k #[]).getD u.toNat none)
      ins = some imm)
    (hins' : ins' = .movI d0 imm)
    (hfall : if k + 1 < (ctx.slice hidx).size then
      (isTerm ins' || (ctx.b hidx).pcMap.getD (k + 1) 0 == j + 1) else isTerm ins')
    (hsucc_all : ∀ t, t ∈ instrSuccs P.fns[idx].entry.toNat (ctx.slice hidx).size k ins →
      t < (ctx.slice hidx).size ∧
      checkCertSuccEdge P.fns P.fns[idx].numSlots.toNat (ctx.fn' hidx).numSlots.toNat
        (ctx.liveIn hidx) (ctx.cmap hidx) (certAt ctx hidx) ins ((ctx.cmap hidx).getD k #[]) dfPre
        (nextOutVC P.fns ((certAt ctx hidx).vConst.getD k #[]) ins)
        (nextOutPhys P.fns pcA peA ins').1 (nextOutPhys P.fns pcA peA ins').2
        false false d0 d1 retB t = true) :
    ∃ s₁ s₁', AVM.step P s = .next s₁ ∧ AVM.step ctx.P' s'A = .next s₁' ∧
      StateRel_S ctx s₁ s₁' := by
  have ⟨hc, hwf_ins⟩ := ctx.code_get hidx hk; rw [← hins] at hc hwf_ins
  obtain ⟨sd0, h0, h1, hnt, hsd0, _, _, hdstep⟩ :=
    evalConstInstr_spec P.fns P.fns[idx] (P := P) hwf_ins hfrA.f_len
      (fun v c hv h => hfrA.vc_ok v hv c h) hev
  have hisF : isTerm ins' = false := by rw [hins']; rfl
  have hk1 : k + 1 < (ctx.slice hidx).size := by
    by_cases h : k + 1 < (ctx.slice hidx).size
    · exact h
    · simp only [h, ↓reduceIte, hisF] at hfall; cases hfall
  have hpm1 : (ctx.b hidx).pcMap.getD (k + 1) 0 = j + 1 := by
    simp only [hk1, ↓reduceIte, hisF, Bool.false_or, beq_iff_eq] at hfall; exact hfall
  have hnt_d : saDescrIsTerm ins.sem = false := by rwa [← sa_isTerm_eq_descr]
  have hms : k + 1 ∈ instrSuccs P.fns[idx].entry.toNat (ctx.slice hidx).size k ins := by
    rw [sa_instrSuccs_eq_descr]; exact saDescrSuccs_fall hnt_d hk1
  have hstepP : AVM.step P s =
      .next { s with pc := s.pc + 1, frame := AVM.frameSet s.frame sd0 imm } := by
    (conv => lhs; unfold AVM.step; rw [hs_pc, hc]); exact hdstep
  have hstepP' : AVM.step ctx.P' s'A =
      .next { s'A with pc := s'A.pc + 1, frame := AVM.frameSet s'A.frame d0 imm } := by
    dsimp only [AVM.step]; rw [hc', hins']; rfl
  have hd0 : d0.toNat < (ctx.fn' hidx).numSlots.toNat := by
    rw [hins'] at hwf'; dsimp only [Instr.wf] at hwf'; simp only [decide_eq_true_eq] at hwf'
    have hns'_eq : (ctx.fn' hidx).numSlots.toNat = (ctx.b hidx).newNumSlots.toNat :=
      congrArg UInt16.toNat (ctx.fn'_info hidx).2.2.2.2.1
    omega
  refine ⟨_, _, hstepP, hstepP', finish_set1 ctx hidx hk hk1 hins (by omega)
    (by rw [hpm1]; omega) hs_rc hs'_rc hmem hfrA hstk h0 h1 (by rw [hins']; rfl)
    (by rw [hins']; rfl) hsd0 hd0 hms
    (fun c hc' => by rw [hev] at hc'; cases hc'; rfl)
    (fun _ him => by rw [hins'] at him; cases him; rfl)
    (fun a' hcp => by rw [hins'] at hcp; rcases hcp with h | h <;> cases h)
    (hsucc_all _ hms).2⟩

private theorem spec_alu_step_ok {P : Prog} (ctx : SlotAllocCtx P) {s s'A : AVM.State}
    {idx : Nat} (hidx : idx < P.fns.size) {k j : Nat} (hk : k < (ctx.slice hidx).size)
    {dfPre : Array Bool} {pcA : Array (Option UInt64)} {peA : Array (Option Slot)}
    {ins ins' : Instr} {sd0 d0 d1 retB : Slot} {val : UInt64}
    (hins : ins = (ctx.slice hidx)[k]'hk)
    (hs'_pc : s'A.pc = (ctx.fn' hidx).entry.toNat + j)
    (hs_rc : s.retCount = P.fns[idx].retCount.toNat)
    (hs'_rc : s'A.retCount = P.fns[idx].retCount.toNat) (hmem : s.mem = s'A.mem)
    (hfrA : CertFrameRel P.fns[idx].numSlots.toNat (ctx.fn' hidx).numSlots.toNat
      ((ctx.liveIn hidx).getD k #[]) ((ctx.cmap hidx).getD k #[])
      ((certAt ctx hidx).vConst.getD k #[]) dfPre pcA peA s.frame s'A.frame)
    (hstk : StackRel_S ctx s.retCount s.stk s'A.stk)
    (hevN : evalConstInstr (fun u => ((certAt ctx hidx).vConst.getD k #[]).getD u.toNat none)
      ins = none)
    (h0 : instrDef0? ins = some sd0) (h1 : instrDef1? ins = none)
    (h0' : instrDef0? ins' = some d0) (h1' : instrDef1? ins' = none)
    (hsd0 : sd0.toNat < P.fns[idx].numSlots.toNat)
    (hd0 : d0.toNat < (ctx.fn' hidx).numSlots.toNat)
    (hnt : isTerm ins = false) (hnt' : isTerm ins' = false)
    (hstepP : AVM.step P s =
      .next { s with pc := s.pc + 1, frame := AVM.frameSet s.frame sd0 val })
    (hstepP' : AVM.step ctx.P' s'A =
      .next { s'A with pc := s'A.pc + 1, frame := AVM.frameSet s'A.frame d0 val })
    (hmovI : ∀ imm, ins' = .movI d0 imm → val = imm)
    (hcopy : ∀ a', (ins' = .mov d0 a' ∨ ins' = .zext d0 a') →
      a'.toNat < (ctx.fn' hidx).numSlots.toNat ∧ val = s'A.frame.getD a'.toNat 0)
    (hfall : if k + 1 < (ctx.slice hidx).size then
      (isTerm ins' || (ctx.b hidx).pcMap.getD (k + 1) 0 == j + 1) else isTerm ins')
    (hsucc_all : ∀ t, t ∈ instrSuccs P.fns[idx].entry.toNat (ctx.slice hidx).size k ins →
      t < (ctx.slice hidx).size ∧
      checkCertSuccEdge P.fns P.fns[idx].numSlots.toNat (ctx.fn' hidx).numSlots.toNat
        (ctx.liveIn hidx) (ctx.cmap hidx) (certAt ctx hidx) ins ((ctx.cmap hidx).getD k #[]) dfPre
        (nextOutVC P.fns ((certAt ctx hidx).vConst.getD k #[]) ins)
        (nextOutPhys P.fns pcA peA ins').1 (nextOutPhys P.fns pcA peA ins').2
        false false d0 d1 retB t = true)
    (hs_pc : s.pc = P.fns[idx].entry.toNat + k) :
    ∃ s₁ s₁', AVM.step P s = .next s₁ ∧ AVM.step ctx.P' s'A = .next s₁' ∧
      StateRel_S ctx s₁ s₁' := by
  have hk1 : k + 1 < (ctx.slice hidx).size := by
    by_cases h : k + 1 < (ctx.slice hidx).size
    · exact h
    · simp only [h, ↓reduceIte, hnt'] at hfall; cases hfall
  have hpm1 : (ctx.b hidx).pcMap.getD (k + 1) 0 = j + 1 := by
    simp only [hk1, ↓reduceIte, hnt', Bool.false_or, beq_iff_eq] at hfall; exact hfall
  have hnt_d : saDescrIsTerm ins.sem = false := by rwa [← sa_isTerm_eq_descr]
  have hms : k + 1 ∈ instrSuccs P.fns[idx].entry.toNat (ctx.slice hidx).size k ins := by
    rw [sa_instrSuccs_eq_descr]; exact saDescrSuccs_fall hnt_d hk1
  refine ⟨_, _, hstepP, hstepP', finish_set1 ctx hidx hk hk1 hins (by omega)
    (by rw [hpm1]; omega) hs_rc hs'_rc hmem hfrA hstk h0 h1 h0' h1' hsd0 hd0 hms
    (fun c hc => by rw [hevN] at hc; cases hc) hmovI hcopy (hsucc_all _ hms).2⟩

private theorem spec_comm_bin_ok {P : Prog} (ctx : SlotAllocCtx P) {s s'A : AVM.State}
    {idx : Nat} (hidx : idx < P.fns.size) {k j : Nat} (hk : k < (ctx.slice hidx).size)
    {dfPre : Array Bool} {pcA : Array (Option UInt64)} {peA : Array (Option Slot)}
    {ins ins' : Instr} (sd0 d0 : Slot) {d1 retB a b a' : Slot} {imm valL valR : UInt64}
    (hins : ins = (ctx.slice hidx)[k]'hk)
    (hs_pc : s.pc = P.fns[idx].entry.toNat + k)
    (hs'_pc : s'A.pc = (ctx.fn' hidx).entry.toNat + j)
    (hs_rc : s.retCount = P.fns[idx].retCount.toNat)
    (hs'_rc : s'A.retCount = P.fns[idx].retCount.toNat) (hmem : s.mem = s'A.mem)
    (hfrA : CertFrameRel P.fns[idx].numSlots.toNat (ctx.fn' hidx).numSlots.toNat
      ((ctx.liveIn hidx).getD k #[]) ((ctx.cmap hidx).getD k #[])
      ((certAt ctx hidx).vConst.getD k #[]) dfPre pcA peA s.frame s'A.frame)
    (hstk : StackRel_S ctx s.retCount s.stk s'A.stk)
    (hevN : evalConstInstr (fun u => ((certAt ctx hidx).vConst.getD k #[]).getD u.toNat none)
      ins = none)
    (h0 : instrDef0? ins = some sd0) (h1 : instrDef1? ins = none)
    (h0' : instrDef0? ins' = some d0) (h1' : instrDef1? ins' = none)
    (hsd0 : sd0.toNat < P.fns[idx].numSlots.toNat)
    (hd0 : d0.toNat < (ctx.fn' hidx).numSlots.toNat)
    (hnt : isTerm ins = false) (hnt' : isTerm ins' = false)
    (ha_wf : a.toNat < P.fns[idx].numSlots.toNat) (hb_wf : b.toNat < P.fns[idx].numSlots.toNat)
    (ha_live : ((ctx.liveIn hidx).getD k #[]).getD a.toNat false = true)
    (hb_live : ((ctx.liveIn hidx).getD k #[]).getD b.toNat false = true)
    (hbr :
      ((((certAt ctx hidx).vConst.getD k #[]).getD b.toNat none = some imm ∧
        a' = ((ctx.cmap hidx).getD k #[]).getD a.toNat 0) ∧
        (!dfPre.getD a.toNat false) = true) ∨
      ((((certAt ctx hidx).vConst.getD k #[]).getD a.toNat none = some imm ∧
        a' = ((ctx.cmap hidx).getD k #[]).getD b.toNat 0) ∧
        (!dfPre.getD b.toNat false) = true))
    (hstepL : AVM.frameGet s.frame b = imm →
      AVM.step P s = .next { s with pc := s.pc + 1, frame := AVM.frameSet s.frame sd0 valL } ∧
      (AVM.frameGet s.frame a = AVM.frameGet s'A.frame a' →
        AVM.step ctx.P' s'A =
          .next { s'A with pc := s'A.pc + 1, frame := AVM.frameSet s'A.frame d0 valL }))
    (hstepR : AVM.frameGet s.frame a = imm →
      AVM.step P s = .next { s with pc := s.pc + 1, frame := AVM.frameSet s.frame sd0 valR } ∧
      (AVM.frameGet s.frame b = AVM.frameGet s'A.frame a' →
        AVM.step ctx.P' s'A =
          .next { s'A with pc := s'A.pc + 1, frame := AVM.frameSet s'A.frame d0 valR }))
    (hnot_movI : ∀ c, ins' ≠ .movI d0 c)
    (hnot_cp : ∀ x, ¬(ins' = .mov d0 x ∨ ins' = .zext d0 x))
    (hfall : if k + 1 < (ctx.slice hidx).size then
      (isTerm ins' || (ctx.b hidx).pcMap.getD (k + 1) 0 == j + 1) else isTerm ins')
    (hsucc_all : ∀ t, t ∈ instrSuccs P.fns[idx].entry.toNat (ctx.slice hidx).size k ins →
      t < (ctx.slice hidx).size ∧
      checkCertSuccEdge P.fns P.fns[idx].numSlots.toNat (ctx.fn' hidx).numSlots.toNat
        (ctx.liveIn hidx) (ctx.cmap hidx) (certAt ctx hidx) ins ((ctx.cmap hidx).getD k #[]) dfPre
        (nextOutVC P.fns ((certAt ctx hidx).vConst.getD k #[]) ins)
        (nextOutPhys P.fns pcA peA ins').1 (nextOutPhys P.fns pcA peA ins').2
        false false d0 d1 retB t = true) :
    ∃ s₁ s₁', AVM.step P s = .next s₁ ∧ AVM.step ctx.P' s'A = .next s₁' ∧
      StateRel_S ctx s₁ s₁' := by
  rcases hbr with ⟨⟨hbv, rfl⟩, hm⟩ | ⟨⟨hav, rfl⟩, hm⟩
  · have hfr_a := certFrameRel_get hfrA ha_wf ha_live (by simpa using hm)
    have ⟨hp1, hp2⟩ := hstepL (hfrA.vc_ok b.toNat hb_wf imm hbv)
    exact spec_alu_step_ok ctx hidx hk hins hs'_pc hs_rc hs'_rc hmem hfrA hstk hevN h0 h1 h0' h1'
      hsd0 hd0 hnt hnt' hp1 (hp2 hfr_a) (fun _ h => absurd h (hnot_movI _))
      (fun _ h => absurd h (hnot_cp _)) hfall hsucc_all hs_pc
  · have hfr_b := certFrameRel_get hfrA hb_wf hb_live (by simpa using hm)
    have ⟨hp1, hp2⟩ := hstepR (hfrA.vc_ok a.toNat ha_wf imm hav)
    exact spec_alu_step_ok ctx hidx hk hins hs'_pc hs_rc hs'_rc hmem hfrA hstk hevN h0 h1 h0' h1'
      hsd0 hd0 hnt hnt' hp1 (hp2 hfr_b) (fun _ h => absurd h (hnot_movI _))
      (fun _ h => absurd h (hnot_cp _)) hfall hsucc_all hs_pc

private theorem spec_shiftI_ok {P : Prog} (ctx : SlotAllocCtx P) {s s'A : AVM.State}
    {idx : Nat} (hidx : idx < P.fns.size) {k j : Nat} (hk : k < (ctx.slice hidx).size)
    {dfPre : Array Bool} {pcA : Array (Option UInt64)} {peA : Array (Option Slot)}
    {ins ins' : Instr} (sd d0 : Slot) {d1 retB a b a' : Slot} {n amt : UInt8} {val : UInt64}
    (hins : ins = (ctx.slice hidx)[k]'hk)
    (hs_pc : s.pc = P.fns[idx].entry.toNat + k)
    (hs'_pc : s'A.pc = (ctx.fn' hidx).entry.toNat + j)
    (hs_rc : s.retCount = P.fns[idx].retCount.toNat)
    (hs'_rc : s'A.retCount = P.fns[idx].retCount.toNat) (hmem : s.mem = s'A.mem)
    (hfrA : CertFrameRel P.fns[idx].numSlots.toNat (ctx.fn' hidx).numSlots.toNat
      ((ctx.liveIn hidx).getD k #[]) ((ctx.cmap hidx).getD k #[])
      ((certAt ctx hidx).vConst.getD k #[]) dfPre pcA peA s.frame s'A.frame)
    (hstk : StackRel_S ctx s.retCount s.stk s'A.stk)
    (hevN : evalConstInstr (fun u => ((certAt ctx hidx).vConst.getD k #[]).getD u.toNat none)
      ins = none)
    (h0 : instrDef0? ins = some sd) (h1 : instrDef1? ins = none)
    (h0' : instrDef0? ins' = some d0) (h1' : instrDef1? ins' = none)
    (hsd : sd.toNat < P.fns[idx].numSlots.toNat)
    (hd0 : d0.toNat < (ctx.fn' hidx).numSlots.toNat)
    (hnt : isTerm ins = false) (hnt' : isTerm ins' = false)
    (ha_wf : a.toNat < P.fns[idx].numSlots.toNat) (hb_wf : b.toNat < P.fns[idx].numSlots.toNat)
    (ha_live : ((ctx.liveIn hidx).getD k #[]).getD a.toNat false = true)
    (hm : (match ((certAt ctx hidx).vConst.getD k #[]).getD b.toNat none with
      | some y =>
        (y % n.toUInt64).toNat == amt.toNat && a' == ((ctx.cmap hidx).getD k #[]).getD a.toNat 0 &&
          (!dfPre.getD a.toNat false)
      | none => false) = true)
    (hstepP : ∀ {y : UInt64}, AVM.frameGet s.frame b = y →
      amt.toUInt64 = y % n.toUInt64 →
      AVM.step P s = .next { s with pc := s.pc + 1, frame := AVM.frameSet s.frame sd val })
    (hstepP' : AVM.frameGet s.frame a = AVM.frameGet s'A.frame a' →
      AVM.step ctx.P' s'A =
        .next { s'A with pc := s'A.pc + 1, frame := AVM.frameSet s'A.frame d0 val })
    (hnot_movI : ∀ c, ins' ≠ .movI d0 c)
    (hnot_cp : ∀ x, ¬(ins' = .mov d0 x ∨ ins' = .zext d0 x))
    (hfall : if k + 1 < (ctx.slice hidx).size then
      (isTerm ins' || (ctx.b hidx).pcMap.getD (k + 1) 0 == j + 1) else isTerm ins')
    (hsucc_all : ∀ t, t ∈ instrSuccs P.fns[idx].entry.toNat (ctx.slice hidx).size k ins →
      t < (ctx.slice hidx).size ∧
      checkCertSuccEdge P.fns P.fns[idx].numSlots.toNat (ctx.fn' hidx).numSlots.toNat
        (ctx.liveIn hidx) (ctx.cmap hidx) (certAt ctx hidx) ins ((ctx.cmap hidx).getD k #[]) dfPre
        (nextOutVC P.fns ((certAt ctx hidx).vConst.getD k #[]) ins)
        (nextOutPhys P.fns pcA peA ins').1 (nextOutPhys P.fns pcA peA ins').2
        false false d0 d1 retB t = true) :
    ∃ s₁ s₁', AVM.step P s = .next s₁ ∧ AVM.step ctx.P' s'A = .next s₁' ∧
      StateRel_S ctx s₁ s₁' := by
  cases hbv : ((certAt ctx hidx).vConst.getD k #[]).getD b.toNat none with
  | none =>
    have hbv' := hbv; simp only [Array.getD] at hbv' hm; rw [hbv'] at hm; simp at hm
  | some y =>
    have hbv' := hbv; simp only [Array.getD] at hbv' hm; rw [hbv'] at hm
    simp only [Bool.and_eq_true, beq_iff_eq] at hm
    rcases hm with ⟨⟨hamt, rfl⟩, hma⟩
    have hfr_a := certFrameRel_get hfrA ha_wf ha_live
      (by simpa only [Array.getD, Bool.not_eq_true'] using hma)
    have hb_v := hfrA.vc_ok b.toNat hb_wf y hbv
    have hamt' := uint64_ofNat_toNat_lt_256 y n amt hamt
    exact spec_alu_step_ok ctx hidx hk hins hs'_pc hs_rc hs'_rc hmem hfrA hstk hevN h0 h1 h0' h1'
      hsd hd0 hnt hnt' (hstepP hb_v hamt') (hstepP' hfr_a)
      (fun _ h => absurd h (hnot_movI _)) (fun _ h => absurd h (hnot_cp _))
      hfall hsucc_all hs_pc

private theorem spec_select_copy_ok {P : Prog} (ctx : SlotAllocCtx P) {s s'A : AVM.State}
    {idx : Nat} (hidx : idx < P.fns.size) {k j : Nat} (hk : k < (ctx.slice hidx).size)
    {dfPre : Array Bool} {pcA : Array (Option UInt64)} {peA : Array (Option Slot)}
    {ins' : Instr} {sd cond a b d0 x' d1 retB : Slot}
    (hins : Instr.select sd cond a b = (ctx.slice hidx)[k]'hk)
    (hs_pc : s.pc = P.fns[idx].entry.toNat + k)
    (hs'_pc : s'A.pc = (ctx.fn' hidx).entry.toNat + j)
    (hs_rc : s.retCount = P.fns[idx].retCount.toNat)
    (hs'_rc : s'A.retCount = P.fns[idx].retCount.toNat) (hmem : s.mem = s'A.mem)
    (hc : P.code[P.fns[idx].entry.toNat + k]? = some (.select sd cond a b))
    (hfrA : CertFrameRel P.fns[idx].numSlots.toNat (ctx.fn' hidx).numSlots.toNat
      ((ctx.liveIn hidx).getD k #[]) ((ctx.cmap hidx).getD k #[])
      ((certAt ctx hidx).vConst.getD k #[]) dfPre pcA peA s.frame s'A.frame)
    (hstk : StackRel_S ctx s.retCount s.stk s'A.stk)
    (hwf_ins : (Instr.select sd cond a b).wf P.fns P.fns[idx] = true)
    (huse : forEachUse P.fns P.fns[idx] (.select sd cond a b)
      (fun u => ((ctx.liveIn hidx).getD k #[]).getD u false) = true)
    (hevN : evalConstInstr (fun u => ((certAt ctx hidx).vConst.getD k #[]).getD u.toNat none)
      (.select sd cond a b) = none)
    (h0' : instrDef0? ins' = some d0) (h1' : instrDef1? ins' = none)
    (hd0 : d0.toNat < (ctx.fn' hidx).numSlots.toNat) (hnt' : isTerm ins' = false)
    (hx_lt : x'.toNat < (ctx.fn' hidx).numSlots.toNat)
    (hstepP' : ∀ (val : UInt64), AVM.frameGet s'A.frame x' = val →
      AVM.step ctx.P' s'A =
        .next { s'A with pc := s'A.pc + 1, frame := AVM.frameSet s'A.frame d0 val })
    (hcp_eq : ∀ w, (ins' = .mov d0 w ∨ ins' = .zext d0 w) → w = x')
    (hnot_movI : ∀ c, ins' ≠ .movI d0 c)
    (hm : (match ((certAt ctx hidx).vConst.getD k #[]).getD cond.toNat none with
      | some cv => if cv != 0 then x' == ((ctx.cmap hidx).getD k #[]).getD a.toNat 0 &&
          (!dfPre.getD a.toNat false) else x' == ((ctx.cmap hidx).getD k #[]).getD b.toNat 0 &&
          (!dfPre.getD b.toNat false)
      | none => false) = true)
    (hfall : if k + 1 < (ctx.slice hidx).size then
      (isTerm ins' || (ctx.b hidx).pcMap.getD (k + 1) 0 == j + 1) else isTerm ins')
    (hsucc_all : ∀ t, t ∈ instrSuccs P.fns[idx].entry.toNat (ctx.slice hidx).size k
        (.select sd cond a b) →
      t < (ctx.slice hidx).size ∧
      checkCertSuccEdge P.fns P.fns[idx].numSlots.toNat (ctx.fn' hidx).numSlots.toNat
        (ctx.liveIn hidx) (ctx.cmap hidx) (certAt ctx hidx) (.select sd cond a b)
        ((ctx.cmap hidx).getD k #[]) dfPre
        (nextOutVC P.fns ((certAt ctx hidx).vConst.getD k #[]) (.select sd cond a b))
        (nextOutPhys P.fns pcA peA ins').1 (nextOutPhys P.fns pcA peA ins').2
        false false d0 d1 retB t = true) :
    ∃ s₁ s₁', AVM.step P s = .next s₁ ∧ AVM.step ctx.P' s'A = .next s₁' ∧
      StateRel_S ctx s₁ s₁' := by
  dsimp only [Instr.wf] at hwf_ins
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf_ins
  rw [sa_forEachUse_eq_descr] at huse
  dsimp only [Instr.sem, saDescrForEachUse] at huse
  simp only [Bool.and_eq_true] at huse
  cases hcv : ((certAt ctx hidx).vConst.getD k #[]).getD cond.toNat none with
  | none =>
    have hcv' := hcv; simp only [Array.getD] at hcv' hm; rw [hcv'] at hm; simp at hm
  | some cv =>
    have hcv' := hcv; simp only [Array.getD] at hcv' hm; rw [hcv'] at hm
    have hc_fg : AVM.frameGet s.frame cond = cv :=
      hfrA.vc_ok cond.toNat hwf_ins.1.1.2 cv hcv
    by_cases hnz : cv = 0
    · subst hnz
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
        beq_iff_eq] at hm
      rcases hm with ⟨rfl, hmb⟩
      have hfr_b := certFrameRel_get hfrA hwf_ins.2 huse.2
        (by simpa only [Array.getD, Bool.not_eq_true'] using hmb)
      exact spec_alu_step_ok ctx hidx hk hins hs'_pc hs_rc hs'_rc hmem hfrA hstk hevN
        rfl rfl h0' h1' hwf_ins.1.1.1 hd0 rfl hnt'
        (by (conv => lhs; dsimp only [AVM.step]; rw [hs_pc, hc])
            dsimp only [Instr.sem, AVM.dstep]; rw [hc_fg]; rfl)
        (hstepP' _ hfr_b.symm) (fun _ h => absurd h (hnot_movI _))
        (fun w hw => ⟨(hcp_eq w hw).symm ▸ hx_lt, (hcp_eq w hw).symm ▸ hfr_b⟩)
        hfall hsucc_all hs_pc
    · have hnzb : (cv != 0) = true := bne_iff_ne.mpr hnz
      simp only [hnzb, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hm
      rcases hm with ⟨rfl, hma⟩
      have hfr_a := certFrameRel_get hfrA hwf_ins.1.2 huse.1.2
        (by simpa only [Array.getD, Bool.not_eq_true'] using hma)
      exact spec_alu_step_ok ctx hidx hk hins hs'_pc hs_rc hs'_rc hmem hfrA hstk hevN
        rfl rfl h0' h1' hwf_ins.1.1.1 hd0 rfl hnt'
        (by (conv => lhs; dsimp only [AVM.step]; rw [hs_pc, hc])
            dsimp only [Instr.sem, AVM.dstep]; rw [hc_fg]; simp only [hnzb, ↓reduceIte])
        (hstepP' _ hfr_a.symm) (fun _ h => absurd h (hnot_movI _))
        (fun w hw => ⟨(hcp_eq w hw).symm ▸ hx_lt, (hcp_eq w hw).symm ▸ hfr_a⟩)
        hfall hsucc_all hs_pc

private def isAluSpecOut : Instr → Bool
  | .addI .. | .subI .. | .negM .. | .mulI .. | .andI .. | .orI .. | .xorI ..
  | .shlI .. | .lshrI .. | .cmpI .. | .mov .. | .zext ..
  | .jeqI .. | .jneI .. | .jmp .. => true
  | _ => false

private theorem sp2 {ins' : Instr} {p1 p2}
    (h : checkSpecWithUses._sparseCasesOn_2 (motive := fun _ => Bool) ins' p1 p2
      (fun _ => false) = true) :
    isAluSpecOut ins' = true := by cases ins' <;> first | rfl | exact Bool.noConfusion h

private theorem sp3 {ins' : Instr} {p1 p2 p3}
    (h : checkSpecWithUses._sparseCasesOn_3 (motive := fun _ => Bool) ins' p1 p2 p3
      (fun _ => false) = true) :
    isAluSpecOut ins' = true := by cases ins' <;> first | rfl | exact Bool.noConfusion h

private theorem sp4 {ins' : Instr} {p1 p2}
    (h : checkSpecWithUses._sparseCasesOn_4 (motive := fun _ => Bool) ins' p1 p2
      (fun _ => false) = true) :
    isAluSpecOut ins' = true := by cases ins' <;> first | rfl | exact Bool.noConfusion h

private theorem sp5 {ins' : Instr} {p1 p2}
    (h : checkSpecWithUses._sparseCasesOn_5 (motive := fun _ => Bool) ins' p1 p2
      (fun _ => false) = true) :
    isAluSpecOut ins' = true := by cases ins' <;> first | rfl | exact Bool.noConfusion h

private theorem sp6 {ins' : Instr} {p1 p2}
    (h : checkSpecWithUses._sparseCasesOn_6 (motive := fun _ => Bool) ins' p1 p2
      (fun _ => false) = true) :
    isAluSpecOut ins' = true := by cases ins' <;> first | rfl | exact Bool.noConfusion h

private theorem sp7 {ins' : Instr} {p1 p2}
    (h : checkSpecWithUses._sparseCasesOn_7 (motive := fun _ => Bool) ins' p1 p2
      (fun _ => false) = true) :
    isAluSpecOut ins' = true := by cases ins' <;> first | rfl | exact Bool.noConfusion h

private theorem sp8 {ins' : Instr} {p1 p2}
    (h : checkSpecWithUses._sparseCasesOn_8 (motive := fun _ => Bool) ins' p1 p2
      (fun _ => false) = true) :
    isAluSpecOut ins' = true := by cases ins' <;> first | rfl | exact Bool.noConfusion h

private theorem sp9 {ins' : Instr} {p1 p2}
    (h : checkSpecWithUses._sparseCasesOn_9 (motive := fun _ => Bool) ins' p1 p2
      (fun _ => false) = true) :
    isAluSpecOut ins' = true := by cases ins' <;> first | rfl | exact Bool.noConfusion h

private theorem sp10 {ins' : Instr} {p1 p2}
    (h : checkSpecWithUses._sparseCasesOn_10 (motive := fun _ => Bool) ins' p1 p2
      (fun _ => false) = true) :
    isAluSpecOut ins' = true := by cases ins' <;> first | rfl | exact Bool.noConfusion h

private theorem sp11 {ins' : Instr} {p1 p2 p3}
    (h : checkSpecWithUses._sparseCasesOn_11 (motive := fun _ => Bool) ins' p1 p2 p3
      (fun _ => false) = true) :
    isAluSpecOut ins' = true := by cases ins' <;> first | rfl | exact Bool.noConfusion h

private theorem sp12 {ins' : Instr} {p1 p2}
    (h : checkSpecWithUses._sparseCasesOn_12 (motive := fun _ => Bool) ins' p1 p2
      (fun _ => false) = true) :
    isAluSpecOut ins' = true := by cases ins' <;> first | rfl | exact Bool.noConfusion h

private theorem sp13 {ins' : Instr} {p1 p2}
    (h : checkSpecWithUses._sparseCasesOn_13 (motive := fun _ => Bool) ins' p1 p2
      (fun _ => false) = true) :
    isAluSpecOut ins' = true := by cases ins' <;> first | rfl | exact Bool.noConfusion h

private theorem sp14 {ins' : Instr} {p1}
    (h : checkSpecWithUses._sparseCasesOn_14 (motive := fun _ => Bool) ins' p1
      (fun _ => false) = true) :
    isAluSpecOut ins' = true := by cases ins' <;> first | rfl | exact Bool.noConfusion h

private theorem ite_false_eq {α : Type} {a b : α} :
    (if (false = true) then a else b) = b := rfl

private theorem checkSpec_isAluSpecOut
    {fns : Array FnInfo} {fn : FnInfo} {vc : Slot → Option UInt64}
    {matOk : Slot → Bool} {row : Array Slot} {d0 d1 argB retB resB : Slot}
    {ins ins' : Instr}
    (heqF : (ins' == remapSlots (fun s => row.getD s.toNat 0) d0 d1 argB retB resB ins) = false)
    (hevN : evalConstInstr vc ins = none)
    (hspec : checkSpecWithUses fns fn vc matOk row d0 d1 argB retB resB ins ins' = true) :
    isAluSpecOut ins' = true := by
  dsimp only [checkSpecWithUses] at hspec
  rw [heqF, ite_false_eq, hevN] at hspec
  dsimp only at hspec
  unfold checkSpecWithUses.match_1 at hspec
  cases ins with
  | addM _ _ _ _ => exact sp2 hspec
  | subM _ _ _ _ => exact sp3 hspec
  | mulM _ _ _ _ => exact sp4 hspec
  | and _ _ _ => exact sp5 hspec
  | or _ _ _ => exact sp6 hspec
  | xor _ _ _ => exact sp7 hspec
  | shlM _ _ _ _ _ => exact sp8 hspec
  | lshr _ _ _ _ => exact sp9 hspec
  | cmp _ _ _ _ _ => exact sp10 hspec
  | select _ _ _ _ => exact sp11 hspec
  | jeq _ _ _ => exact sp12 hspec
  | jne _ _ _ => exact sp13 hspec
  | _ => exact sp14 hspec

private theorem step_spec_alu_sim {P : Prog} (ctx : SlotAllocCtx P) {s s'A : AVM.State}
    {idx : Nat} (hidx : idx < P.fns.size) {k j : Nat} (hk : k < (ctx.slice hidx).size)
    {dfPre : Array Bool} {pcA : Array (Option UInt64)} {peA : Array (Option Slot)}
    {ins ins' : Instr} {d0 d1 argB retB resB : Slot}
    (hs_pc : s.pc = P.fns[idx].entry.toNat + k)
    (hs'_pc : s'A.pc = (ctx.fn' hidx).entry.toNat + j)
    (hs_rc : s.retCount = P.fns[idx].retCount.toNat)
    (hs'_rc : s'A.retCount = P.fns[idx].retCount.toNat) (hmem : s.mem = s'A.mem)
    (hins : ins = (ctx.slice hidx)[k]'hk)
    (hc' : ctx.P'.code[s'A.pc]? =
      some (remapInstr (ctx.b hidx).pcMap P.fns[idx].entry.toNat (ctx.fn' hidx).entry.toNat ins'))
    (hfrA : CertFrameRel P.fns[idx].numSlots.toNat (ctx.fn' hidx).numSlots.toNat
      ((ctx.liveIn hidx).getD k #[]) ((ctx.cmap hidx).getD k #[])
      ((certAt ctx hidx).vConst.getD k #[]) dfPre pcA peA s.frame s'A.frame)
    (hstk : StackRel_S ctx s.retCount s.stk s'A.stk)
    (hwf' : ins'.wf P.fns { P.fns[idx] with numSlots := (ctx.b hidx).newNumSlots } = true)
    (heqF : (ins' == remapSlots (fun u => ((ctx.cmap hidx).getD k #[]).getD u.toNat 0)
      d0 d1 argB retB resB ins) = false)
    (hevN : evalConstInstr (fun u => ((certAt ctx hidx).vConst.getD k #[]).getD u.toNat none)
      ins = none)
    (hnot_br :
      (∀ a b tgt a' imm tgt', ¬(ins = .jeq a b tgt ∧ ins' = .jeqI a' imm tgt')) ∧
      (∀ a b tgt a' imm tgt', ¬(ins = .jne a b tgt ∧ ins' = .jneI a' imm tgt')) ∧
      (∀ tgt', ins' ≠ .jmp tgt'))
    (hspec : checkSpecWithUses P.fns P.fns[idx]
      (fun u => ((certAt ctx hidx).vConst.getD k #[]).getD u.toNat none)
      (fun u => !(dfPre.getD u.toNat false)) ((ctx.cmap hidx).getD k #[])
      d0 d1 argB retB resB ins ins' = true)
    (hfall : if k + 1 < (ctx.slice hidx).size then
      (isTerm ins' || (ctx.b hidx).pcMap.getD (k + 1) 0 == j + 1) else isTerm ins')
    (hsucc_all : ∀ t, t ∈ instrSuccs P.fns[idx].entry.toNat (ctx.slice hidx).size k ins →
      t < (ctx.slice hidx).size ∧
      checkCertSuccEdge P.fns P.fns[idx].numSlots.toNat (ctx.fn' hidx).numSlots.toNat
        (ctx.liveIn hidx) (ctx.cmap hidx) (certAt ctx hidx) ins ((ctx.cmap hidx).getD k #[]) dfPre
        (nextOutVC P.fns ((certAt ctx hidx).vConst.getD k #[]) ins)
        (nextOutPhys P.fns pcA peA ins').1 (nextOutPhys P.fns pcA peA ins').2
        false false d0 d1 retB t = true) :
    ∃ s₁ s₁', AVM.step P s = .next s₁ ∧ AVM.step ctx.P' s'A = .next s₁' ∧
      StateRel_S ctx s₁ s₁' := by
  have ⟨hc, hwf_ins⟩ := ctx.code_get hidx hk; have huse := ctx.liveUse_at hidx hk
  rw [← hins] at hc hwf_ins huse
  have hns'_eq : (ctx.fn' hidx).numSlots.toNat = (ctx.b hidx).newNumSlots.toNat :=
    congrArg UInt16.toNat (ctx.fn'_info hidx).2.2.2.2.1
  let vc := (certAt ctx hidx).vConst.getD k #[]
  let row := (ctx.cmap hidx).getD k #[]
  have hvc_ok : ∀ (a : Slot), a.toNat < P.fns[idx].numSlots.toNat → ∀ c,
      vc.getD a.toNat none = some c → AVM.frameGet s.frame a = c :=
    fun a ha c hca => hfrA.vc_ok a.toNat ha c hca
  have hout := checkSpec_isAluSpecOut heqF hevN hspec
  dsimp only [checkSpecWithUses] at hspec
  rw [heqF, ite_false_eq, hevN] at hspec
  dsimp only at hspec
  cases ins' with
  | addI d0' a' imm m' =>
    cases ins with
    | addM sd a b m =>
      unfold checkSpecWithUses.match_1 at hspec; dsimp only at hspec
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hspec
      dsimp only [Instr.wf] at hwf_ins hwf'
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf_ins hwf'
      rw [sa_forEachUse_eq_descr] at huse
      dsimp only [Instr.sem, saDescrForEachUse] at huse
      simp only [Bool.and_eq_true] at huse
      rcases hspec with ⟨⟨rfl, rfl⟩, hbr⟩
      exact spec_comm_bin_ok ctx hidx hk sd d0' hins hs_pc hs'_pc hs_rc hs'_rc hmem hfrA hstk hevN
        rfl rfl rfl rfl hwf_ins.1.1 (hns'_eq ▸ hwf'.1) rfl rfl hwf_ins.1.2 hwf_ins.2 huse.1 huse.2
        hbr
        (fun hb => ⟨by (conv => lhs; dsimp only [AVM.step]; rw [hs_pc, hc]
                                dsimp only [Instr.sem, AVM.dstep]; rw [hb]),
          fun hfr => by
            dsimp only [AVM.step]; rw [hc']; dsimp only [remapInstr, Instr.sem, AVM.dstep]
            rw [← hfr]⟩)
        (fun ha => ⟨by (conv => lhs; dsimp only [AVM.step]; rw [hs_pc, hc]
                                dsimp only [Instr.sem, AVM.dstep]
                                rw [ha, UInt64.add_comm imm (AVM.frameGet s.frame b)]),
          fun hfr => by
            dsimp only [AVM.step]; rw [hc']; dsimp only [remapInstr, Instr.sem, AVM.dstep]
            rw [← hfr]⟩)
        (fun _ h => by cases h) (fun _ h => by rcases h with h | h <;> cases h) hfall hsucc_all
    | _ => exact Bool.noConfusion hspec
  | subI d0' a' imm m' =>
    cases ins with
    | subM sd a b m =>
      unfold checkSpecWithUses.match_1 at hspec; dsimp only at hspec
      simp only [Bool.and_eq_true, beq_iff_eq] at hspec
      dsimp only [Instr.wf] at hwf_ins hwf'
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf_ins hwf'
      rw [sa_forEachUse_eq_descr] at huse
      dsimp only [Instr.sem, saDescrForEachUse] at huse
      simp only [Bool.and_eq_true] at huse
      rcases hspec with ⟨⟨⟨⟨rfl, rfl⟩, hbv⟩, rfl⟩, hm⟩
      have hfr_a := certFrameRel_get hfrA hwf_ins.1.2 huse.1 (by simpa using hm)
      have hb_v := hvc_ok b hwf_ins.2 imm hbv
      exact spec_alu_step_ok ctx hidx hk hins hs'_pc hs_rc hs'_rc hmem hfrA hstk hevN
        rfl rfl rfl rfl hwf_ins.1.1 (hns'_eq ▸ hwf'.1) rfl rfl
        (by (conv => lhs; dsimp only [AVM.step]; rw [hs_pc, hc]
                     dsimp only [Instr.sem, AVM.dstep]; rw [hb_v]))
        (by dsimp only [AVM.step]; rw [hc']; dsimp only [remapInstr, Instr.sem, AVM.dstep]
            rw [← hfr_a])
        (fun _ h => by cases h) (fun _ h => by rcases h with h | h <;> cases h)
        hfall hsucc_all hs_pc
    | _ => exact Bool.noConfusion hspec
  | negM d0' b' m' =>
    cases ins with
    | subM sd a b m =>
      unfold checkSpecWithUses.match_1 at hspec; dsimp only at hspec
      simp only [Bool.and_eq_true, beq_iff_eq] at hspec
      dsimp only [Instr.wf] at hwf_ins hwf'
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf_ins hwf'
      rw [sa_forEachUse_eq_descr] at huse
      dsimp only [Instr.sem, saDescrForEachUse] at huse
      simp only [Bool.and_eq_true] at huse
      rcases hspec with ⟨⟨⟨⟨rfl, rfl⟩, hav⟩, rfl⟩, hm⟩
      have hfr_b := certFrameRel_get hfrA hwf_ins.2 huse.2 (by simpa using hm)
      have ha_v := hvc_ok a hwf_ins.1.2 0 hav
      exact spec_alu_step_ok ctx hidx hk hins hs'_pc hs_rc hs'_rc hmem hfrA hstk hevN
        rfl rfl rfl rfl hwf_ins.1.1 (hns'_eq ▸ hwf'.1) rfl rfl
        (by (conv => lhs; dsimp only [AVM.step]; rw [hs_pc, hc]
                     dsimp only [Instr.sem, AVM.dstep]; rw [ha_v]))
        (by dsimp only [AVM.step]; rw [hc']; dsimp only [remapInstr, Instr.sem, AVM.dstep]
            rw [← hfr_b])
        (fun _ h => by cases h) (fun _ h => by rcases h with h | h <;> cases h)
        hfall hsucc_all hs_pc
    | _ => exact Bool.noConfusion hspec
  | mulI d0' a' imm m' =>
    cases ins with
    | mulM sd a b m =>
      unfold checkSpecWithUses.match_1 at hspec; dsimp only at hspec
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hspec
      dsimp only [Instr.wf] at hwf_ins hwf'
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf_ins hwf'
      rw [sa_forEachUse_eq_descr] at huse
      dsimp only [Instr.sem, saDescrForEachUse] at huse
      simp only [Bool.and_eq_true] at huse
      rcases hspec with ⟨⟨rfl, rfl⟩, hbr⟩
      exact spec_comm_bin_ok ctx hidx hk sd d0' hins hs_pc hs'_pc hs_rc hs'_rc hmem hfrA hstk hevN
        rfl rfl rfl rfl hwf_ins.1.1 (hns'_eq ▸ hwf'.1) rfl rfl hwf_ins.1.2 hwf_ins.2 huse.1 huse.2
        hbr
        (fun hb => ⟨by (conv => lhs; dsimp only [AVM.step]; rw [hs_pc, hc]
                                dsimp only [Instr.sem, AVM.dstep]; rw [hb]),
          fun hfr => by
            dsimp only [AVM.step]; rw [hc']; dsimp only [remapInstr, Instr.sem, AVM.dstep]
            rw [← hfr]⟩)
        (fun ha => ⟨by (conv => lhs; dsimp only [AVM.step]; rw [hs_pc, hc]
                                dsimp only [Instr.sem, AVM.dstep]
                                rw [ha, UInt64.mul_comm imm (AVM.frameGet s.frame b)]),
          fun hfr => by
            dsimp only [AVM.step]; rw [hc']; dsimp only [remapInstr, Instr.sem, AVM.dstep]
            rw [← hfr]⟩)
        (fun _ h => by cases h) (fun _ h => by rcases h with h | h <;> cases h) hfall hsucc_all
    | _ => exact Bool.noConfusion hspec
  | andI d0' a' imm =>
    cases ins with
    | and sd a b =>
      unfold checkSpecWithUses.match_1 at hspec; dsimp only at hspec
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hspec
      dsimp only [Instr.wf] at hwf_ins hwf'
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf_ins hwf'
      rw [sa_forEachUse_eq_descr] at huse
      dsimp only [Instr.sem, saDescrForEachUse] at huse
      simp only [Bool.and_eq_true] at huse
      rcases hspec with ⟨rfl, hbr⟩
      exact spec_comm_bin_ok ctx hidx hk sd d0' hins hs_pc hs'_pc hs_rc hs'_rc hmem hfrA hstk hevN
        rfl rfl rfl rfl hwf_ins.1.1 (hns'_eq ▸ hwf'.1) rfl rfl hwf_ins.1.2 hwf_ins.2 huse.1 huse.2
        hbr
        (fun hb => ⟨by (conv => lhs; dsimp only [AVM.step]; rw [hs_pc, hc]
                                dsimp only [Instr.sem, AVM.dstep]; rw [hb]),
          fun hfr => by
            dsimp only [AVM.step]; rw [hc']; dsimp only [remapInstr, Instr.sem, AVM.dstep]
            rw [← hfr]⟩)
        (fun ha => ⟨by (conv => lhs; dsimp only [AVM.step]; rw [hs_pc, hc]
                                dsimp only [Instr.sem, AVM.dstep]
                                rw [ha, UInt64.and_comm imm (AVM.frameGet s.frame b)]),
          fun hfr => by
            dsimp only [AVM.step]; rw [hc']; dsimp only [remapInstr, Instr.sem, AVM.dstep]
            rw [← hfr]⟩)
        (fun _ h => by cases h) (fun _ h => by rcases h with h | h <;> cases h) hfall hsucc_all
    | _ => exact Bool.noConfusion hspec
  | orI d0' a' imm =>
    cases ins with
    | or sd a b =>
      unfold checkSpecWithUses.match_1 at hspec; dsimp only at hspec
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hspec
      dsimp only [Instr.wf] at hwf_ins hwf'
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf_ins hwf'
      rw [sa_forEachUse_eq_descr] at huse
      dsimp only [Instr.sem, saDescrForEachUse] at huse
      simp only [Bool.and_eq_true] at huse
      rcases hspec with ⟨rfl, hbr⟩
      exact spec_comm_bin_ok ctx hidx hk sd d0' hins hs_pc hs'_pc hs_rc hs'_rc hmem hfrA hstk hevN
        rfl rfl rfl rfl hwf_ins.1.1 (hns'_eq ▸ hwf'.1) rfl rfl hwf_ins.1.2 hwf_ins.2 huse.1 huse.2
        hbr
        (fun hb => ⟨by (conv => lhs; dsimp only [AVM.step]; rw [hs_pc, hc]
                                dsimp only [Instr.sem, AVM.dstep]; rw [hb]),
          fun hfr => by
            dsimp only [AVM.step]; rw [hc']; dsimp only [remapInstr, Instr.sem, AVM.dstep]
            rw [← hfr]⟩)
        (fun ha => ⟨by (conv => lhs; dsimp only [AVM.step]; rw [hs_pc, hc]
                                dsimp only [Instr.sem, AVM.dstep]
                                rw [ha, UInt64.or_comm imm (AVM.frameGet s.frame b)]),
          fun hfr => by
            dsimp only [AVM.step]; rw [hc']; dsimp only [remapInstr, Instr.sem, AVM.dstep]
            rw [← hfr]⟩)
        (fun _ h => by cases h) (fun _ h => by rcases h with h | h <;> cases h) hfall hsucc_all
    | _ => exact Bool.noConfusion hspec
  | xorI d0' a' imm =>
    cases ins with
    | xor sd a b =>
      unfold checkSpecWithUses.match_1 at hspec; dsimp only at hspec
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hspec
      dsimp only [Instr.wf] at hwf_ins hwf'
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf_ins hwf'
      rw [sa_forEachUse_eq_descr] at huse
      dsimp only [Instr.sem, saDescrForEachUse] at huse
      simp only [Bool.and_eq_true] at huse
      rcases hspec with ⟨rfl, hbr⟩
      exact spec_comm_bin_ok ctx hidx hk sd d0' hins hs_pc hs'_pc hs_rc hs'_rc hmem hfrA hstk hevN
        rfl rfl rfl rfl hwf_ins.1.1 (hns'_eq ▸ hwf'.1) rfl rfl hwf_ins.1.2 hwf_ins.2 huse.1 huse.2
        hbr
        (fun hb => ⟨by (conv => lhs; dsimp only [AVM.step]; rw [hs_pc, hc]
                                dsimp only [Instr.sem, AVM.dstep]; rw [hb]),
          fun hfr => by
            dsimp only [AVM.step]; rw [hc']; dsimp only [remapInstr, Instr.sem, AVM.dstep]
            rw [← hfr]⟩)
        (fun ha => ⟨by (conv => lhs; dsimp only [AVM.step]; rw [hs_pc, hc]
                                dsimp only [Instr.sem, AVM.dstep]
                                rw [ha, UInt64.xor_comm imm (AVM.frameGet s.frame b)]),
          fun hfr => by
            dsimp only [AVM.step]; rw [hc']; dsimp only [remapInstr, Instr.sem, AVM.dstep]
            rw [← hfr]⟩)
        (fun _ h => by cases h) (fun _ h => by rcases h with h | h <;> cases h) hfall hsucc_all
    | _ => exact Bool.noConfusion hspec
  | shlI d0' a' amt m' =>
    cases ins with
    | shlM sd a b n m =>
      unfold checkSpecWithUses.match_1 at hspec; dsimp only at hspec
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hspec
      dsimp only [Instr.wf] at hwf_ins hwf'
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf_ins hwf'
      rw [sa_forEachUse_eq_descr] at huse
      dsimp only [Instr.sem, saDescrForEachUse] at huse
      simp only [Bool.and_eq_true] at huse
      rcases hspec with ⟨⟨⟨rfl, rfl⟩, _⟩, hm⟩
      exact spec_shiftI_ok ctx hidx hk sd d0' hins hs_pc hs'_pc hs_rc hs'_rc hmem hfrA hstk hevN
        rfl rfl rfl rfl hwf_ins.1.1.1 (hns'_eq ▸ hwf'.1.1) rfl rfl hwf_ins.1.1.2 hwf_ins.1.2
        huse.1 hm
        (fun hbv hamt => by
          (conv => lhs; dsimp only [AVM.step]; rw [hs_pc, hc]
                   dsimp only [Instr.sem, AVM.dstep]; rw [hbv, ← hamt]))
        (fun hfr => by
          dsimp only [AVM.step]; rw [hc']; dsimp only [remapInstr, Instr.sem, AVM.dstep]
          rw [← hfr])
        (fun _ h => by cases h) (fun _ h => by rcases h with h | h <;> cases h) hfall hsucc_all
    | _ => exact Bool.noConfusion hspec
  | lshrI d0' a' amt =>
    cases ins with
    | lshr sd a b n =>
      unfold checkSpecWithUses.match_1 at hspec; dsimp only at hspec
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hspec
      dsimp only [Instr.wf] at hwf_ins hwf'
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf_ins hwf'
      rw [sa_forEachUse_eq_descr] at huse
      dsimp only [Instr.sem, saDescrForEachUse] at huse
      simp only [Bool.and_eq_true] at huse
      rcases hspec with ⟨⟨rfl, _⟩, hm⟩
      exact spec_shiftI_ok ctx hidx hk sd d0' hins hs_pc hs'_pc hs_rc hs'_rc hmem hfrA hstk hevN
        rfl rfl rfl rfl hwf_ins.1.1.1 (hns'_eq ▸ hwf'.1.1) rfl rfl hwf_ins.1.1.2 hwf_ins.1.2
        huse.1 hm
        (fun hbv hamt => by
          (conv => lhs; dsimp only [AVM.step]; rw [hs_pc, hc]
                   dsimp only [Instr.sem, AVM.dstep]; rw [hbv, ← hamt]))
        (fun hfr => by
          dsimp only [AVM.step]; rw [hc']; dsimp only [remapInstr, Instr.sem, AVM.dstep]
          rw [← hfr])
        (fun _ h => by cases h) (fun _ h => by rcases h with h | h <;> cases h) hfall hsucc_all
    | _ => exact Bool.noConfusion hspec
  | cmpI o' d0' a' imm sh' =>
    cases ins with
    | cmp o sd a b sh =>
      unfold checkSpecWithUses.match_1 at hspec; dsimp only at hspec
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hspec
      dsimp only [Instr.wf] at hwf_ins hwf'
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf_ins hwf'
      rw [sa_forEachUse_eq_descr] at huse
      dsimp only [Instr.sem, saDescrForEachUse] at huse
      simp only [Bool.and_eq_true] at huse
      rcases hspec with ⟨⟨⟨rfl, rfl⟩, rfl⟩,
        ⟨⟨⟨rfl, hbv⟩, rfl⟩, hm⟩ | ⟨⟨⟨rfl, hav⟩, rfl⟩, hm⟩⟩
      · have hfr_a := certFrameRel_get hfrA hwf_ins.1.1.1.2 huse.1 (by simpa using hm)
        have hb_v := hvc_ok b hwf_ins.1.1.2 imm hbv
        exact spec_alu_step_ok ctx hidx hk hins hs'_pc hs_rc hs'_rc hmem hfrA hstk hevN
          rfl rfl rfl rfl hwf_ins.1.1.1.1 (hns'_eq ▸ hwf'.1.1.1) rfl rfl
          (by (conv => lhs; dsimp only [AVM.step]; rw [hs_pc, hc]
                       dsimp only [Instr.sem, AVM.dstep]; rw [hb_v]))
          (by dsimp only [AVM.step]; rw [hc']; dsimp only [remapInstr, Instr.sem, AVM.dstep]
              rw [← hfr_a])
          (fun _ h => by cases h) (fun _ h => by rcases h with h | h <;> cases h)
          hfall hsucc_all hs_pc
      · have hfr_b := certFrameRel_get hfrA hwf_ins.1.1.2 huse.2 (by simpa using hm)
        have ha_v := hvc_ok a hwf_ins.1.1.1.2 imm hav
        have hsw := swapCmpCode_evalCmpBool o sh' imm
          (AVM.frameGet s'A.frame (((ctx.cmap hidx).getD k #[]).getD b.toNat 0))
        exact spec_alu_step_ok ctx hidx hk hins hs'_pc hs_rc hs'_rc hmem hfrA hstk hevN
          rfl rfl rfl rfl hwf_ins.1.1.1.1 (hns'_eq ▸ hwf'.1.1.1) rfl rfl
          (by (conv => lhs; dsimp only [AVM.step]; rw [hs_pc, hc]
                       dsimp only [Instr.sem, AVM.dstep, evalCmp]; rw [ha_v, hfr_b]))
          (by dsimp only [AVM.step]; rw [hc']
              dsimp only [remapInstr, Instr.sem, AVM.dstep, evalCmp]; rw [← hsw])
          (fun _ h => by cases h) (fun _ h => by rcases h with h | h <;> cases h)
          hfall hsucc_all hs_pc
    | _ => exact Bool.noConfusion hspec
  | mov d0' x' =>
    cases ins with
    | select sd cond a b =>
      unfold checkSpecWithUses.match_1 at hspec; dsimp only at hspec
      simp only [Bool.and_eq_true, beq_iff_eq] at hspec
      dsimp only [Instr.wf] at hwf'
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf'
      rcases hspec with ⟨rfl, hm⟩
      exact spec_select_copy_ok ctx hidx hk hins hs_pc hs'_pc hs_rc hs'_rc hmem hc hfrA hstk
        hwf_ins huse hevN rfl rfl (hns'_eq ▸ hwf'.1) rfl (hns'_eq ▸ hwf'.2)
        (fun val h => by
          dsimp only [AVM.step]; rw [hc']
          dsimp only [remapInstr, Instr.sem, AVM.dstep, id]; rw [h])
        (fun w hw => by rcases hw with h | h <;> cases h; rfl) (fun _ h => by cases h)
        hm hfall hsucc_all
    | _ => exact Bool.noConfusion hspec
  | zext d0' x' =>
    cases ins with
    | select sd cond a b =>
      unfold checkSpecWithUses.match_1 at hspec; dsimp only at hspec
      simp only [Bool.and_eq_true, beq_iff_eq] at hspec
      dsimp only [Instr.wf] at hwf'
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf'
      rcases hspec with ⟨rfl, hm⟩
      exact spec_select_copy_ok ctx hidx hk hins hs_pc hs'_pc hs_rc hs'_rc hmem hc hfrA hstk
        hwf_ins huse hevN rfl rfl (hns'_eq ▸ hwf'.1) rfl (hns'_eq ▸ hwf'.2)
        (fun val h => by
          dsimp only [AVM.step]; rw [hc']
          dsimp only [remapInstr, Instr.sem, AVM.dstep, id]; rw [h])
        (fun w hw => by rcases hw with h | h <;> cases h; rfl) (fun _ h => by cases h)
        hm hfall hsucc_all
    | _ => exact Bool.noConfusion hspec
  | jeqI a' imm tgt' =>
    cases ins with
    | jeq a b tgt => exact absurd ⟨rfl, rfl⟩ (hnot_br.1 a b tgt a' imm tgt')
    | _ => exact Bool.noConfusion hspec
  | jneI a' imm tgt' =>
    cases ins with
    | jne a b tgt => exact absurd ⟨rfl, rfl⟩ (hnot_br.2.1 a b tgt a' imm tgt')
    | _ => exact Bool.noConfusion hspec
  | jmp tgt' => exact absurd rfl (hnot_br.2.2 tgt')
  | _ => exact Bool.noConfusion hout

private theorem spec_br_eq_ok {P : Prog} (ctx : SlotAllocCtx P) {s s'A : AVM.State}
    {idx : Nat} (hidx : idx < P.fns.size) {k j : Nat} (hk : k < (ctx.slice hidx).size)
    {dfPre : Array Bool} {pcA : Array (Option UInt64)} {peA : Array (Option Slot)}
    {ins ins' : Instr} {d0 d1 retB a b a' : Slot} {imm : UInt64} {tgt : UInt32}
    (hins : ins = (ctx.slice hidx)[k]'hk)
    (hs_pc : s.pc = P.fns[idx].entry.toNat + k)
    (hs'_pc : s'A.pc = (ctx.fn' hidx).entry.toNat + j)
    (hs_rc : s.retCount = P.fns[idx].retCount.toNat)
    (hs'_rc : s'A.retCount = P.fns[idx].retCount.toNat) (hmem : s.mem = s'A.mem)
    (hc : P.code[P.fns[idx].entry.toNat + k]? = some ins)
    (hc' : ctx.P'.code[s'A.pc]? =
      some (remapInstr (ctx.b hidx).pcMap P.fns[idx].entry.toNat (ctx.fn' hidx).entry.toNat ins'))
    (hfrA : CertFrameRel P.fns[idx].numSlots.toNat (ctx.fn' hidx).numSlots.toNat
      ((ctx.liveIn hidx).getD k #[]) ((ctx.cmap hidx).getD k #[])
      ((certAt ctx hidx).vConst.getD k #[]) dfPre pcA peA s.frame s'A.frame)
    (hstk : StackRel_S ctx s.retCount s.stk s'A.stk)
    (htgt_ok : P.fns[idx].entry.toNat ≤ tgt.toNat ∧
      tgt.toNat - P.fns[idx].entry.toNat < (ctx.slice hidx).size)
    (hfall : if k + 1 < (ctx.slice hidx).size then
      (isTerm ins' || (ctx.b hidx).pcMap.getD (k + 1) 0 == j + 1) else isTerm ins')
    (ha_wf : a.toNat < P.fns[idx].numSlots.toNat) (hb_wf : b.toNat < P.fns[idx].numSlots.toNat)
    (ha_live : ((ctx.liveIn hidx).getD k #[]).getD a.toNat false = true)
    (hb_live : ((ctx.liveIn hidx).getD k #[]).getD b.toNat false = true)
    (h0 : instrDef0? ins = none) (hnc : ∀ f x r, ins ≠ .call f x r)
    (hnct : ∀ t i x r ar rc, ins ≠ .callTable t i x r ar rc)
    (h0' : instrDef0? ins' = none) (hnc' : ∀ f x r, ins' ≠ .call f x r)
    (hnct' : ∀ t i x r ar rc, ins' ≠ .callTable t i x r ar rc)
    (hnt' : isTerm ins' = false)
    (hms_t : tgt.toNat - P.fns[idx].entry.toNat ∈
      instrSuccs P.fns[idx].entry.toNat (ctx.slice hidx).size k ins)
    (hms_f : ∀ hk1 : k + 1 < (ctx.slice hidx).size,
      k + 1 ∈ instrSuccs P.fns[idx].entry.toNat (ctx.slice hidx).size k ins)
    (hsucc_all : ∀ t, t ∈ instrSuccs P.fns[idx].entry.toNat (ctx.slice hidx).size k ins →
      t < (ctx.slice hidx).size ∧
      checkCertSuccEdge P.fns P.fns[idx].numSlots.toNat (ctx.fn' hidx).numSlots.toNat
        (ctx.liveIn hidx) (ctx.cmap hidx) (certAt ctx hidx) ins ((ctx.cmap hidx).getD k #[]) dfPre
        (nextOutVC P.fns ((certAt ctx hidx).vConst.getD k #[]) ins)
        (nextOutPhys P.fns pcA peA ins').1 (nextOutPhys P.fns pcA peA ins').2
        false false d0 d1 retB t = true)
    {cond cond' : Bool}
    (hbr :
      ((((certAt ctx hidx).vConst.getD k #[]).getD b.toNat none = some imm ∧
        a' = ((ctx.cmap hidx).getD k #[]).getD a.toNat 0) ∧
        (!dfPre.getD a.toNat false) = true) ∨
      ((((certAt ctx hidx).vConst.getD k #[]).getD a.toNat none = some imm ∧
        a' = ((ctx.cmap hidx).getD k #[]).getD b.toNat 0) ∧
        (!dfPre.getD b.toNat false) = true))
    (hceq :
      (AVM.frameGet s.frame b = imm → AVM.frameGet s.frame a = AVM.frameGet s'A.frame a' →
        cond = cond') ∧
      (AVM.frameGet s.frame a = imm → AVM.frameGet s.frame b = AVM.frameGet s'A.frame a' →
        cond = cond'))
    (hdP : AVM.dstep P ins.sem s = .next { s with pc := if cond then tgt.toNat else s.pc + 1 })
    (hdP' : AVM.dstep ctx.P' (remapInstr (ctx.b hidx).pcMap P.fns[idx].entry.toNat
        (ctx.fn' hidx).entry.toNat ins').sem s'A =
      .next { s'A with pc := if cond' then
        (UInt32.ofNat ((ctx.fn' hidx).entry.toNat +
          (ctx.b hidx).pcMap.getD (tgt.toNat - P.fns[idx].entry.toNat) 0)).toNat
        else s'A.pc + 1 }) :
    ∃ s₁ s₁', AVM.step P s = .next s₁ ∧ AVM.step ctx.P' s'A = .next s₁' ∧
      StateRel_S ctx s₁ s₁' := by
  have hcond_eq : cond = cond' := by
    rcases hbr with ⟨⟨hbv, rfl⟩, hm⟩ | ⟨⟨hav, rfl⟩, hm⟩
    · exact hceq.1 (hfrA.vc_ok b.toNat hb_wf imm hbv)
        (certFrameRel_get hfrA ha_wf ha_live (by simpa using hm))
    · exact hceq.2 (hfrA.vc_ok a.toNat ha_wf imm hav)
        (certFrameRel_get hfrA hb_wf hb_live (by simpa using hm))
  subst hcond_eq
  have hle_e := htgt_ok.1; have hoff_lt := htgt_ok.2
  have hlt32 := ctx.tot_entry_lt32 hidx (ctx.cmap_ok_at hidx hoff_lt).1
  have htgt_nat : (UInt32.ofNat ((ctx.fn' hidx).entry.toNat +
      (ctx.b hidx).pcMap.getD (tgt.toNat - P.fns[idx].entry.toNat) 0)).toNat =
      (ctx.fn' hidx).entry.toNat +
        (ctx.b hidx).pcMap.getD (tgt.toNat - P.fns[idx].entry.toNat) 0 := by
    rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt hlt32]
  have hk1 : k + 1 < (ctx.slice hidx).size := by
    by_cases h : k + 1 < (ctx.slice hidx).size
    · exact h
    · simp only [h, ↓reduceIte, hnt'] at hfall; cases hfall
  have hpm1 : (ctx.b hidx).pcMap.getD (k + 1) 0 = j + 1 := by
    simp only [hk1, ↓reduceIte, hnt', Bool.false_or, beq_iff_eq] at hfall; exact hfall
  have hstepP : AVM.step P s = .next { s with pc := if cond then tgt.toNat else s.pc + 1 } := by
    (conv => lhs; unfold AVM.step; rw [hs_pc, hc]); exact hdP
  have hstepP' : AVM.step ctx.P' s'A = .next { s'A with pc := if cond then
      (UInt32.ofNat ((ctx.fn' hidx).entry.toNat +
        (ctx.b hidx).pcMap.getD (tgt.toNat - P.fns[idx].entry.toNat) 0)).toNat
      else s'A.pc + 1 } := by
    unfold AVM.step; rw [hc']; exact hdP'
  cases cond
  · simp only [Bool.false_eq_true, ↓reduceIte] at hstepP hstepP'
    refine ⟨_, _, hstepP, hstepP', ?_⟩; rw [← hmem]
    exact finish_same ctx hidx hk hk1 hins (by omega) (by rw [hpm1]; omega) hs_rc hs'_rc hfrA hstk
      h0 hnc hnct h0' hnc' hnct' (hms_f hk1) (hsucc_all _ (hms_f hk1)).2
  · simp only [↓reduceIte] at hstepP hstepP'
    refine ⟨_, _, hstepP, hstepP', ?_⟩; rw [← hmem]
    exact finish_same ctx hidx hk hoff_lt hins (by omega) htgt_nat hs_rc hs'_rc hfrA hstk
      h0 hnc hnct h0' hnc' hnct' hms_t (hsucc_all _ hms_t).2

private theorem step_spec_br_sim {P : Prog} (ctx : SlotAllocCtx P) {s s'A : AVM.State}
    {idx : Nat} (hidx : idx < P.fns.size) {k j : Nat} (hk : k < (ctx.slice hidx).size)
    {dfPre : Array Bool} {pcA : Array (Option UInt64)} {peA : Array (Option Slot)}
    {ins ins' : Instr} {d0 d1 argB retB resB : Slot} {isFoldBr : Bool}
    (hs_pc : s.pc = P.fns[idx].entry.toNat + k)
    (hs'_pc : s'A.pc = (ctx.fn' hidx).entry.toNat + j)
    (hs_rc : s.retCount = P.fns[idx].retCount.toNat)
    (hs'_rc : s'A.retCount = P.fns[idx].retCount.toNat) (hmem : s.mem = s'A.mem)
    (hins : ins = (ctx.slice hidx)[k]'hk)
    (hc' : ctx.P'.code[s'A.pc]? =
      some (remapInstr (ctx.b hidx).pcMap P.fns[idx].entry.toNat (ctx.fn' hidx).entry.toNat ins'))
    (hfrA : CertFrameRel P.fns[idx].numSlots.toNat (ctx.fn' hidx).numSlots.toNat
      ((ctx.liveIn hidx).getD k #[]) ((ctx.cmap hidx).getD k #[])
      ((certAt ctx hidx).vConst.getD k #[]) dfPre pcA peA s.frame s'A.frame)
    (hstk : StackRel_S ctx s.retCount s.stk s'A.stk)
    (hfold_eq : isFoldBr =
      (constBranchDir (fun u => ((certAt ctx hidx).vConst.getD k #[]).getD u.toNat none) ins ==
        some true && ins' == .jmp ((instrTgt? ins).getD 0)))
    (hwf' : ins'.wf P.fns { P.fns[idx] with numSlots := (ctx.b hidx).newNumSlots } = true)
    (heqF : (ins' == remapSlots (fun u => ((ctx.cmap hidx).getD k #[]).getD u.toNat 0)
      d0 d1 argB retB resB ins) = false)
    (hevN : evalConstInstr (fun u => ((certAt ctx hidx).vConst.getD k #[]).getD u.toNat none)
      ins = none)
    (hspec : checkSpecWithUses P.fns P.fns[idx]
      (fun u => ((certAt ctx hidx).vConst.getD k #[]).getD u.toNat none)
      (fun u => !(dfPre.getD u.toNat false)) ((ctx.cmap hidx).getD k #[])
      d0 d1 argB retB resB ins ins' = true)
    (htgt_ok : match instrTgt? ins' with
      | none => true
      | some tgt => P.fns[idx].entry.toNat ≤ tgt.toNat ∧
        tgt.toNat - P.fns[idx].entry.toNat < (ctx.slice hidx).size)
    (hfall : if k + 1 < (ctx.slice hidx).size then
      (isTerm ins' || (ctx.b hidx).pcMap.getD (k + 1) 0 == j + 1) else isTerm ins')
    (hsucc_all : ∀ t, t ∈ (if isFoldBr then
        match instrTgt? ins with | some tgt => [tgt.toNat - P.fns[idx].entry.toNat] | none => []
        else instrSuccs P.fns[idx].entry.toNat (ctx.slice hidx).size k ins) →
      t < (ctx.slice hidx).size ∧
      checkCertSuccEdge P.fns P.fns[idx].numSlots.toNat (ctx.fn' hidx).numSlots.toNat
        (ctx.liveIn hidx) (ctx.cmap hidx) (certAt ctx hidx) ins ((ctx.cmap hidx).getD k #[]) dfPre
        (nextOutVC P.fns ((certAt ctx hidx).vConst.getD k #[]) ins)
        (nextOutPhys P.fns pcA peA ins').1 (nextOutPhys P.fns pcA peA ins').2
        false isFoldBr d0 d1 retB t = true)
    (hbr :
      (∃ a b tgt a' imm tgt', ins = .jeq a b tgt ∧ ins' = .jeqI a' imm tgt') ∨
      (∃ a b tgt a' imm tgt', ins = .jne a b tgt ∧ ins' = .jneI a' imm tgt') ∨
      (∃ tgt', ins' = .jmp tgt')) :
    ∃ s₁ s₁', AVM.step P s = .next s₁ ∧ AVM.step ctx.P' s'A = .next s₁' ∧
      StateRel_S ctx s₁ s₁' := by
  have ⟨hc, hwf_ins⟩ := ctx.code_get hidx hk; have huse := ctx.liveUse_at hidx hk
  rw [← hins] at hc hwf_ins huse
  let vc := (certAt ctx hidx).vConst.getD k #[]
  let fn := P.fns[idx]; let fn' := ctx.fn' hidx
  dsimp only [checkSpecWithUses] at hspec
  rw [heqF, ite_false_eq, hevN] at hspec
  dsimp only at hspec
  unfold checkSpecWithUses.match_1 at hspec
  rcases hbr with ⟨a, b, tgt, a', imm, tgt', rfl, rfl⟩ |
      ⟨a, b, tgt, a', imm, tgt', rfl, rfl⟩ | ⟨tgt', rfl⟩
  · dsimp only at hspec
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hspec
    rcases hspec with ⟨rfl, hbr_c⟩
    have hfoldF : isFoldBr = false := by rw [hfold_eq]; simp
    subst hfoldF
    dsimp only [Instr.wf, instrTgt?] at hwf_ins htgt_ok
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf_ins htgt_ok
    rw [sa_forEachUse_eq_descr] at huse
    dsimp only [Instr.sem, saDescrForEachUse] at huse
    simp only [Bool.and_eq_true] at huse
    exact spec_br_eq_ok ctx hidx hk hins hs_pc hs'_pc hs_rc hs'_rc hmem hc hc' hfrA hstk htgt_ok
      hfall hwf_ins.1.1 hwf_ins.1.2 huse.1 huse.2 rfl (fun _ _ _ h => by cases h)
      (fun _ _ _ _ _ _ h => by cases h) rfl (fun _ _ _ h => by cases h)
      (fun _ _ _ _ _ _ h => by cases h) rfl
      (by rw [sa_instrSuccs_eq_descr]; exact saDescrSuccs_tgt rfl)
      (fun hk1 => by rw [sa_instrSuccs_eq_descr]; exact saDescrSuccs_fall rfl hk1)
      (fun t ht => hsucc_all t (by simp [ht])) hbr_c
      (cond := (AVM.frameGet s.frame a == AVM.frameGet s.frame b))
      (cond' := (AVM.frameGet s'A.frame a' == imm))
      ⟨fun hb hfr => by rw [hb, ← hfr],
       fun ha hfr => by
         rw [ha, ← hfr]; exact Bool.eq_iff_iff.mpr (by simp only [beq_iff_eq]; exact eq_comm)⟩
      rfl (by dsimp only [remapInstr, Instr.sem, AVM.dstep])
  · dsimp only at hspec
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hspec
    rcases hspec with ⟨rfl, hbr_c⟩
    have hfoldF : isFoldBr = false := by rw [hfold_eq]; simp
    subst hfoldF
    dsimp only [Instr.wf, instrTgt?] at hwf_ins htgt_ok
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf_ins htgt_ok
    rw [sa_forEachUse_eq_descr] at huse
    dsimp only [Instr.sem, saDescrForEachUse] at huse
    simp only [Bool.and_eq_true] at huse
    exact spec_br_eq_ok ctx hidx hk hins hs_pc hs'_pc hs_rc hs'_rc hmem hc hc' hfrA hstk htgt_ok
      hfall hwf_ins.1.1 hwf_ins.1.2 huse.1 huse.2 rfl (fun _ _ _ h => by cases h)
      (fun _ _ _ _ _ _ h => by cases h) rfl (fun _ _ _ h => by cases h)
      (fun _ _ _ _ _ _ h => by cases h) rfl
      (by rw [sa_instrSuccs_eq_descr]; exact saDescrSuccs_tgt rfl)
      (fun hk1 => by rw [sa_instrSuccs_eq_descr]; exact saDescrSuccs_fall rfl hk1)
      (fun t ht => hsucc_all t (by simp [ht])) hbr_c
      (cond := (AVM.frameGet s.frame a != AVM.frameGet s.frame b))
      (cond' := (AVM.frameGet s'A.frame a' != imm))
      ⟨fun hb hfr => by rw [hb, ← hfr],
       fun ha hfr => by
         rw [ha, ← hfr]; exact Bool.eq_iff_iff.mpr (by simp only [bne_iff_ne]; exact ne_comm)⟩
      rfl (by dsimp only [remapInstr, Instr.sem, AVM.dstep])
  · have hsp_jmp : constBranchDir (fun u => vc.getD u.toNat none) ins = some true ∧
        instrTgt? ins = some tgt' := by
      dsimp only [vc]
      cases ins <;>
        (dsimp only at hspec; simp only [Bool.and_eq_true, beq_iff_eq] at hspec; exact hspec)
    obtain ⟨hbr_t, htgt_in⟩ := hsp_jmp
    have hfoldT : isFoldBr = true := by rw [hfold_eq, hbr_t, htgt_in]; simp
    subst hfoldT
    obtain ⟨h0, _, _, hnc_sem, _, tgt0, htgt0, hdstep⟩ :=
      constBranchDir_spec P.fns fn (P := P) hwf_ins hfrA.f_len
        (fun v c hv h => hfrA.vc_ok v hv c h) hbr_t
    rw [htgt_in] at htgt0; cases htgt0
    dsimp only [instrTgt?] at htgt_ok
    have hle_e := htgt_ok.1; have hoff_lt := htgt_ok.2
    have hlt32 := ctx.tot_entry_lt32 hidx (ctx.cmap_ok_at hidx hoff_lt).1
    have htgt_nat : (UInt32.ofNat (fn'.entry.toNat +
        (ctx.b hidx).pcMap.getD (tgt'.toNat - fn.entry.toNat) 0)).toNat =
        fn'.entry.toNat + (ctx.b hidx).pcMap.getD (tgt'.toNat - fn.entry.toNat) 0 := by
      rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt hlt32]
    have hms : tgt'.toNat - fn.entry.toNat ∈
        instrSuccs fn.entry.toNat (ctx.slice hidx).size k ins := by
      rw [sa_instrSuccs_eq_descr]
      exact saDescrSuccs_tgt (by rwa [← sa_instrTgt?_eq_descr])
    have hsucc_e := hsucc_all (tgt'.toNat - fn.entry.toNat) (by dsimp only [fn]; simp [htgt_in])
    have hnc_i : ∀ f a r, ins ≠ .call f a r := fun f a r h => hnc_sem f a r (by rw [h]; rfl)
    have hnct_i : ∀ t i a r ar rc, ins ≠ .callTable t i a r ar rc := fun t i a r ar rc h => by
      rw [h] at htgt_in; cases htgt_in
    have hstepP' : AVM.step ctx.P' s'A =
        .next { s'A with pc := fn'.entry.toNat +
          (ctx.b hidx).pcMap.getD (tgt'.toNat - fn.entry.toNat) 0 } := by
      (conv => lhs; unfold AVM.step; rw [hc'])
      dsimp only [remapInstr, Instr.sem, AVM.dstep]; rw [htgt_nat]
    refine ⟨_, _,
      by (conv => lhs; unfold AVM.step; rw [hs_pc, hc]); exact hdstep,
      hstepP', ?_⟩
    have hpc1 : (if (true : Bool) = true then tgt'.toNat else s.pc + 1) =
        P.fns[idx].entry.toNat + (tgt'.toNat - P.fns[idx].entry.toNat) := by
      simp only [↓reduceIte]; exact (Nat.add_sub_of_le hle_e).symm
    rw [← hmem]
    exact finish_same ctx hidx hk hoff_lt hins hpc1 rfl hs_rc hs'_rc hfrA hstk
      h0 hnc_i hnct_i rfl (fun _ _ _ h => by cases h) (fun _ _ _ _ _ _ h => by cases h)
      hms hsucc_e.2

public theorem step_spec_sim {P : Prog} (ctx : SlotAllocCtx P) {s s'A : AVM.State}
    {idx : Nat} (hidx : idx < P.fns.size) {k j : Nat} (hk : k < (ctx.slice hidx).size)
    {dfPre : Array Bool} {pcA : Array (Option UInt64)} {peA : Array (Option Slot)}
    {ins ins' : Instr} {d0 d1 argB retB resB : Slot} {isFoldBr : Bool}
    (hs_pc : s.pc = P.fns[idx].entry.toNat + k)
    (hs'_pc : s'A.pc = (ctx.fn' hidx).entry.toNat + j)
    (hs_rc : s.retCount = P.fns[idx].retCount.toNat)
    (hs'_rc : s'A.retCount = P.fns[idx].retCount.toNat) (hmem : s.mem = s'A.mem)
    (hins : ins = (ctx.slice hidx)[k]'hk)
    (hc' : ctx.P'.code[s'A.pc]? =
      some (remapInstr (ctx.b hidx).pcMap P.fns[idx].entry.toNat (ctx.fn' hidx).entry.toNat ins'))
    (hfrA : CertFrameRel P.fns[idx].numSlots.toNat (ctx.fn' hidx).numSlots.toNat
      ((ctx.liveIn hidx).getD k #[]) ((ctx.cmap hidx).getD k #[])
      ((certAt ctx hidx).vConst.getD k #[]) dfPre pcA peA s.frame s'A.frame)
    (hstk : StackRel_S ctx s.retCount s.stk s'A.stk)
    (hfold_eq : isFoldBr =
      (constBranchDir (fun u => ((certAt ctx hidx).vConst.getD k #[]).getD u.toNat none) ins ==
        some true && ins' == .jmp ((instrTgt? ins).getD 0)))
    (hwf' : ins'.wf P.fns { P.fns[idx] with numSlots := (ctx.b hidx).newNumSlots } = true)
    (heqF : (ins' == remapSlots (fun u => ((ctx.cmap hidx).getD k #[]).getD u.toNat 0)
      d0 d1 argB retB resB ins) = false)
    (hspec : checkSpecWithUses P.fns P.fns[idx]
      (fun u => ((certAt ctx hidx).vConst.getD k #[]).getD u.toNat none)
      (fun u => !(dfPre.getD u.toNat false)) ((ctx.cmap hidx).getD k #[])
      d0 d1 argB retB resB ins ins' = true)
    (htgt_ok : match instrTgt? ins' with
      | none => true
      | some tgt => P.fns[idx].entry.toNat ≤ tgt.toNat ∧
        tgt.toNat - P.fns[idx].entry.toNat < (ctx.slice hidx).size)
    (hfall : if k + 1 < (ctx.slice hidx).size then
      (isTerm ins' || (ctx.b hidx).pcMap.getD (k + 1) 0 == j + 1) else isTerm ins')
    (hsucc_all : ∀ t, t ∈ (if isFoldBr then
        match instrTgt? ins with | some tgt => [tgt.toNat - P.fns[idx].entry.toNat] | none => []
        else instrSuccs P.fns[idx].entry.toNat (ctx.slice hidx).size k ins) →
      t < (ctx.slice hidx).size ∧
      checkCertSuccEdge P.fns P.fns[idx].numSlots.toNat (ctx.fn' hidx).numSlots.toNat
        (ctx.liveIn hidx) (ctx.cmap hidx) (certAt ctx hidx) ins ((ctx.cmap hidx).getD k #[]) dfPre
        (nextOutVC P.fns ((certAt ctx hidx).vConst.getD k #[]) ins)
        (nextOutPhys P.fns pcA peA ins').1 (nextOutPhys P.fns pcA peA ins').2
        false isFoldBr d0 d1 retB t = true) :
    ∃ s₁ s₁', AVM.step P s = .next s₁ ∧ AVM.step ctx.P' s'A = .next s₁' ∧
      StateRel_S ctx s₁ s₁' := by
  cases hev : evalConstInstr
      (fun u => ((certAt ctx hidx).vConst.getD k #[]).getD u.toNat none) ins with
  | some imm =>
    have hins' : ins' = .movI d0 imm := by
      have hsp := hspec
      dsimp only [checkSpecWithUses] at hsp
      rw [heqF, ite_false_eq, hev] at hsp
      exact beq_iff_eq.mp hsp
    have hfoldF : isFoldBr = false := by rw [hfold_eq, hins']; simp
    subst hfoldF
    exact step_spec_const_sim ctx hidx hk hs_pc hs'_pc hs_rc hs'_rc hmem hins hc' hfrA hstk
      hwf' hev hins' hfall (by simpa using hsucc_all)
  | none =>
    by_cases hbr :
        (∃ a b tgt a' imm tgt', ins = .jeq a b tgt ∧ ins' = .jeqI a' imm tgt') ∨
        (∃ a b tgt a' imm tgt', ins = .jne a b tgt ∧ ins' = .jneI a' imm tgt') ∨
        (∃ tgt', ins' = .jmp tgt')
    · exact step_spec_br_sim ctx hidx hk hs_pc hs'_pc hs_rc hs'_rc hmem hins hc' hfrA hstk
        hfold_eq hwf' heqF hev hspec htgt_ok hfall hsucc_all hbr
    · have hnot_br :
          (∀ a b tgt a' imm tgt', ¬(ins = .jeq a b tgt ∧ ins' = .jeqI a' imm tgt')) ∧
          (∀ a b tgt a' imm tgt', ¬(ins = .jne a b tgt ∧ ins' = .jneI a' imm tgt')) ∧
          (∀ tgt', ins' ≠ .jmp tgt') :=
        ⟨fun a b tgt a' imm tgt' h => hbr (Or.inl ⟨a, b, tgt, a', imm, tgt', h⟩),
         fun a b tgt a' imm tgt' h => hbr (Or.inr (Or.inl ⟨a, b, tgt, a', imm, tgt', h⟩)),
         fun tgt' h => hbr (Or.inr (Or.inr ⟨tgt', h⟩))⟩
      have hfoldF : isFoldBr = false := by
        rw [hfold_eq]
        cases hbr_jmp : ins' == .jmp ((instrTgt? ins).getD 0)
        · simp
        · exact absurd (beq_iff_eq.mp hbr_jmp) (hnot_br.2.2 _)
      subst hfoldF
      exact step_spec_alu_sim ctx hidx hk hs_pc hs'_pc hs_rc hs'_rc hmem hins hc' hfrA hstk
        hwf' heqF hev hnot_br hspec hfall (by simpa using hsucc_all)


end LeanQbe.T.FastInterp
