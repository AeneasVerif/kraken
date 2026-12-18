/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
public import LeanQbe.T.Examples.LeanKernel.Runtime.Spec
public import LeanQbe.T.Examples.LeanKernel.Core.Spec
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclOwned
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpQuotPin
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Scoped `TempDagPost` Preservation for `LkWorklistDrop` & `LkWorklistDropOomSafe`
(`UnivAddDeclCoreWpQuotWl`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `<= std3`, `#assert_std3` on
100% of public declarations, `0` `sorry`, `0` `maxHeartbeats`) worklist-drop preservation engine:

- `lkWorklistDrop_tempDagPost`: exact `LkWorklistDrop` satisfies `TempDagPost H0 H_end D B`.
- `lkWorklistDropOomSafe_tempDagPost`: unconditional OOM-safe `LkWorklistDropOomSafe` satisfies
  `TempDagPost H0 H_end D B` on every execution branch.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpQuotWl

open Std.ExtHashMap LeanQbe.T LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Env.ProofsUpstreamBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclOwned
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpQuotPin

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivAddDeclCoreWpQuotWl leaked arch imports: {arch.toList}"

private theorem lkDecRc1_fields_w (h : LeanObjHdr) :
    (lkDecRc1 h).tag = h.tag ∧ (lkDecRc1 h).other = h.other ∧ (lkDecRc1 h).csSz = h.csSz := by
  unfold lkDecRc1; split
  · exact ⟨rfl, rfl, rfl⟩
  · split <;> exact ⟨rfl, rfl, rfl⟩

private structure WlInvD (H0 : LkHeapMap) (D B : BitVec 64 → Prop)
    (parent : BitVec 64 → BitVec 64) (H_cur : LkHeapMap) (Q : List (BitVec 64))
    (Hq : LkHeapMap) : Prop where
  qNd : Q.Nodup
  disjHq : ∀ p, H_cur p = none ∨ Hq p = none
  qDom : ∀ q, q ∈ Q ↔ ∃ o, Hq q = some o
  outside : ∀ x, ¬ D x → ¬ B x → H_cur x = H0 x
  hSubD : ∀ x o, D x → H_cur x = some o →
    ∃ o0, H0 x = some o0 ∧ o.cap = o0.cap ∧ o.pay = o0.pay ∧ o.hdr.tag = o0.hdr.tag ∧
      o.hdr.other = o0.hdr.other ∧ o.hdr.csSz = o0.hdr.csSz
  hqSubD : ∀ q o, Hq q = some o →
    D q ∧ ∃ o0, H0 q = some o0 ∧ o.cap = o0.cap ∧ o.pay = o0.pay ∧ o.hdr.tag = o0.hdr.tag ∧
      o.hdr.other = o0.hdr.other ∧ o.hdr.csSz = o0.hdr.csSz
  bState : ∀ b, B b →
    if H_cur (parent b) ≠ none ∨ Hq (parent b) ≠ none then H_cur b = H0 b
    else H_cur b = H0 b ∨ H_cur b = (H0.decSharedAt b) b

private theorem lkDecChildStep_wlInvD {H0 : LkHeapMap} {D B : BitVec 64 → Prop}
    {parent : BitVec 64 → BitVec 64} {Hp : LkPersistMap} {cur c : BitVec 64}
    {H_cur Hq H' Hq' : LkHeapMap} {Q Q' : List (BitVec 64)}
    (hdag : TempDagWf H0 D B parent) (hInv : WlInvD H0 D B parent H_cur Q Hq)
    (_hCurD : D cur) (hCurH : H_cur cur = none) (hCurHq : Hq cur = none)
    (hCmem : c ≠ 0#64 → isTaggedScalar c = false → D c ∨ B c)
    (hCB : B c → cur = parent c ∧ H_cur c = H0 c)
    (hstep : lkDecChildStep H_cur Hq Hp Q c = some (H', Q', Hq')) :
    WlInvD H0 D B parent H' Q' Hq' ∧ H' cur = none ∧ Hq' cur = none ∧
    (∀ b, B b → b ≠ c → H' b = H_cur b) := by
  unfold lkDecChildStep at hstep
  by_cases h0 : c = 0#64 ∨ isTaggedScalar c = true
  · rw [ite_eq_left h0] at hstep; injection hstep with hp; cases hp
    exact ⟨hInv, hCurH, hCurHq, fun _ _ _ => rfl⟩
  rw [ite_eq_right h0] at hstep
  have ⟨hc0, hcns⟩ := not_or.mp h0
  have hcnsF : isTaggedScalar c = false := Bool.eq_false_iff.mpr hcns
  cases hpc : Hp c with
  | some _ =>
    rw [hpc] at hstep; injection hstep with hp; cases hp
    exact ⟨hInv, hCurH, hCurHq, fun _ _ _ => rfl⟩
  | none =>
    rw [hpc] at hstep
    cases hhc : H_cur c with
    | none => rw [hhc] at hstep; cases hstep
    | some eo =>
      rw [hhc] at hstep; dsimp only at hstep
      have hcNeCur : c ≠ cur := fun he => by rw [he, hCurH] at hhc; cases hhc
      rcases hCmem hc0 hcnsF with hDc | hBc
      · have hNotBc : ¬ B c := hdag.disj c hDc
        by_cases hlr : lkRcIsLastRef eo.hdr.rc = true
        · rw [ite_eq_left hlr] at hstep; injection hstep with hp; cases hp
          have hHqNone : Hq c = none := (hInv.disjHq c).resolve_left (by simp [hhc])
          have hCnotQ : c ∉ Q := fun hm => by
            obtain ⟨o', ho'⟩ := (hInv.qDom c).mp hm; rw [hHqNone] at ho'; cases ho'
          refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
          · exact List.nodup_append.mpr ⟨hInv.qNd, by simp,
              fun x hx y hy he => by
                simp only [List.mem_singleton] at hy; subst hy; subst he; exact hCnotQ hx⟩
          · intro p; by_cases hpc' : p = c
            · subst hpc'; left; simp [LkHeapMap.erase]
            · simp only [LkHeapMap.erase, LkHeapMap.insert, hpc', ↓reduceIte]; exact hInv.disjHq p
          · intro q; simp only [List.mem_append, List.mem_singleton]
            by_cases hqc : q = c
            · subst hqc; simp [LkHeapMap.insert]
            · simp [LkHeapMap.insert, hqc, hInv.qDom q]
          · intro x hnd hnb
            have hne : x ≠ c := fun he => hnd (he ▸ hDc)
            simp only [LkHeapMap.erase, hne, ↓reduceIte]; exact hInv.outside x hnd hnb
          · intro x ox hDx hx; by_cases hxc : x = c
            · subst hxc; simp [LkHeapMap.erase] at hx
            · simp only [LkHeapMap.erase, hxc, ↓reduceIte] at hx; exact hInv.hSubD x ox hDx hx
          · intro q oq hq; by_cases hqc : q = c
            · subst hqc; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hq
              subst hq; exact ⟨hDc, hInv.hSubD q eo hDc hhc⟩
            · simp only [LkHeapMap.insert, hqc, ↓reduceIte] at hq; exact hInv.hqSubD q oq hq
          · intro b hBb
            have hbc : b ≠ c := fun he => hNotBc (he ▸ hBb)
            have hHb : (H_cur.erase c) b = H_cur b := by simp [LkHeapMap.erase, hbc]
            rw [hHb]
            have hParEq : ((H_cur.erase c) (parent b) ≠ none ∨ (Hq.insert c eo) (parent b) ≠ none) ↔
                (H_cur (parent b) ≠ none ∨ Hq (parent b) ≠ none) := by
              by_cases hpbc : parent b = c
              · rw [hpbc]; simp [LkHeapMap.insert, hhc]
              · simp [LkHeapMap.erase, LkHeapMap.insert, hpbc]
            have hbS := hInv.bState b hBb
            by_cases hpre : H_cur (parent b) ≠ none ∨ Hq (parent b) ≠ none
            · rw [ite_eq_left (hParEq.mpr hpre)]; rwa [ite_eq_left hpre] at hbS
            · rw [ite_eq_right (fun h => hpre (hParEq.mp h))]; rwa [ite_eq_right hpre] at hbS
          · simp [LkHeapMap.erase, hcNeCur.symm, hCurH]
          · simp [LkHeapMap.insert, hcNeCur.symm, hCurHq]
          · intro b _ hbc; simp [LkHeapMap.erase, hbc]
        · rw [ite_eq_right hlr] at hstep; injection hstep with hp; cases hp
          have hDecDef : H_cur.decSharedAt c =
              H_cur.insert c { eo with hdr := lkDecRc1 eo.hdr } := by
            unfold LkHeapMap.decSharedAt; rw [hhc]
          rw [hDecDef]
          refine ⟨⟨hInv.qNd, ?_, hInv.qDom, ?_, ?_, hInv.hqSubD, ?_⟩, ?_, hCurHq, ?_⟩
          · intro p; by_cases hpc' : p = c
            · subst hpc'; right; exact (hInv.disjHq p).resolve_left (by simp [hhc])
            · simp only [LkHeapMap.insert, hpc', ↓reduceIte]; exact hInv.disjHq p
          · intro x hnd hnb
            have hne : x ≠ c := fun he => hnd (he ▸ hDc)
            simp only [LkHeapMap.insert, hne, ↓reduceIte]; exact hInv.outside x hnd hnb
          · intro x ox hDx hx; by_cases hxc : x = c
            · subst hxc; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hx
              subst hx
              obtain ⟨o0, ho0, hc, hp, ht, hoth, hcs⟩ := hInv.hSubD x eo hDc hhc
              obtain ⟨ht', hoth', hcs'⟩ := lkDecRc1_fields_w eo.hdr
              exact ⟨o0, ho0, hc, hp, ht'.trans ht, hoth'.trans hoth, hcs'.trans hcs⟩
            · simp only [LkHeapMap.insert, hxc, ↓reduceIte] at hx; exact hInv.hSubD x ox hDx hx
          · intro b hBb
            have hbc : b ≠ c := fun he => hNotBc (he ▸ hBb)
            have hHb : (H_cur.insert c { eo with hdr := lkDecRc1 eo.hdr }) b = H_cur b := by
              simp [LkHeapMap.insert, hbc]
            rw [hHb]
            have hParEq : ((H_cur.insert c { eo with hdr := lkDecRc1 eo.hdr }) (parent b) ≠ none ∨
                Hq (parent b) ≠ none) ↔ (H_cur (parent b) ≠ none ∨ Hq (parent b) ≠ none) := by
              by_cases hpbc : parent b = c
              · rw [hpbc]; simp [LkHeapMap.insert, hhc]
              · simp [LkHeapMap.insert, hpbc]
            have hbS := hInv.bState b hBb
            by_cases hpre : H_cur (parent b) ≠ none ∨ Hq (parent b) ≠ none
            · rw [ite_eq_left (hParEq.mpr hpre)]; rwa [ite_eq_left hpre] at hbS
            · rw [ite_eq_right (fun h => hpre (hParEq.mp h))]; rwa [ite_eq_right hpre] at hbS
          · simp [LkHeapMap.insert, hcNeCur.symm, hCurH]
          · intro b _ hbc; simp [LkHeapMap.insert, hbc]
      · obtain ⟨hParCur, hHcEq⟩ := hCB hBc
        obtain ⟨oB, hoB, hnlB⟩ := hdag.b_not_last c hBc
        have heoEq : eo = oB := Option.some.inj (hhc.symm.trans (hHcEq.trans hoB))
        subst heoEq
        rw [ite_eq_right (by rw [hnlB]; decide)] at hstep; injection hstep with hp; cases hp
        have hDecDef : H_cur.decSharedAt c =
            H_cur.insert c { eo with hdr := lkDecRc1 eo.hdr } := by
          unfold LkHeapMap.decSharedAt; rw [hhc]
        have hNotDc : ¬ D c := fun h => hdag.disj c h hBc
        rw [hDecDef]
        refine ⟨⟨hInv.qNd, ?_, hInv.qDom, ?_, ?_, hInv.hqSubD, ?_⟩, ?_, hCurHq, ?_⟩
        · intro p; by_cases hpc' : p = c
          · subst hpc'; right; exact (hInv.disjHq p).resolve_left (by simp [hhc])
          · simp only [LkHeapMap.insert, hpc', ↓reduceIte]; exact hInv.disjHq p
        · intro x hnd hnb
          have hne : x ≠ c := fun he => hnb (he ▸ hBc)
          simp only [LkHeapMap.insert, hne, ↓reduceIte]; exact hInv.outside x hnd hnb
        · intro x ox hDx hx
          have hxc : x ≠ c := fun he => hNotDc (he ▸ hDx)
          simp only [LkHeapMap.insert, hxc, ↓reduceIte] at hx; exact hInv.hSubD x ox hDx hx
        · intro b hBb
          by_cases hbc : b = c
          · subst hbc
            have hParNone : ¬ ((H_cur.insert b { eo with hdr := lkDecRc1 eo.hdr }) (parent b) ≠ none
                ∨ Hq (parent b) ≠ none) := by
              rw [← hParCur, LkHeapMap.insert, ite_eq_right hcNeCur.symm, hCurH, hCurHq]; simp
            rw [ite_eq_right hParNone]; right
            unfold LkHeapMap.decSharedAt; rw [hoB]; simp [LkHeapMap.insert]
          · have hHb : (H_cur.insert c { eo with hdr := lkDecRc1 eo.hdr }) b = H_cur b := by
              simp [LkHeapMap.insert, hbc]
            rw [hHb]
            have hParEq : ((H_cur.insert c { eo with hdr := lkDecRc1 eo.hdr }) (parent b) ≠ none ∨
                Hq (parent b) ≠ none) ↔ (H_cur (parent b) ≠ none ∨ Hq (parent b) ≠ none) := by
              by_cases hpbc : parent b = c
              · rw [hpbc]; simp [LkHeapMap.insert, hhc]
              · simp [LkHeapMap.insert, hpbc]
            have hbS := hInv.bState b hBb
            by_cases hpre : H_cur (parent b) ≠ none ∨ Hq (parent b) ≠ none
            · rw [ite_eq_left (hParEq.mpr hpre)]; rwa [ite_eq_left hpre] at hbS
            · rw [ite_eq_right (fun h => hpre (hParEq.mp h))]; rwa [ite_eq_right hpre] at hbS
        · simp [LkHeapMap.insert, hcNeCur.symm, hCurH]
        · intro b _ hbc; simp [LkHeapMap.insert, hbc]

private theorem lkDecChildrenSteps_wlInvD {H0 : LkHeapMap} {D B : BitVec 64 → Prop}
    {parent : BitVec 64 → BitVec 64} {Hp : LkPersistMap} {cur : BitVec 64}
    (hdag : TempDagWf H0 D B parent) (hCurD : D cur) :
    ∀ {cs : List (BitVec 64)} {H_cur Hq H' Hq' : LkHeapMap} {Q Q' : List (BitVec 64)},
      WlInvD H0 D B parent H_cur Q Hq →
      H_cur cur = none → Hq cur = none →
      (∀ c ∈ cs, c ≠ 0#64 → isTaggedScalar c = false → D c ∨ B c) →
      (∀ b, B b → b ∈ cs → cur = parent b ∧ H_cur b = H0 b ∧ cs.count b ≤ 1) →
      lkDecChildrenSteps Hp H_cur Q Hq cs = some (H', Q', Hq') →
      WlInvD H0 D B parent H' Q' Hq'
  | [], _, _, _, _, _, _, hInv, _, _, _, _, h => by
    unfold lkDecChildrenSteps at h; injection h with hp; cases hp; exact hInv
  | c :: cs, H_cur, Hq, H', Hq', Q, Q', hInv, hCurH, hCurHq, hMem, hBs, h => by
    unfold lkDecChildrenSteps at h
    cases hs : lkDecChildStep H_cur Hq Hp Q c with
    | none => rw [hs] at h; cases h
    | some st =>
      rcases st with ⟨H1, Q1, Hq1⟩; rw [hs] at h
      obtain ⟨hInv1, hCurH1, hCurHq1, hPresB⟩ := lkDecChildStep_wlInvD hdag hInv hCurD hCurH hCurHq
        (hMem c List.mem_cons_self)
        (fun hBc => let ⟨hp, heq, _⟩ := hBs c hBc List.mem_cons_self; ⟨hp, heq⟩) hs
      refine lkDecChildrenSteps_wlInvD hdag hCurD hInv1 hCurH1 hCurHq1
        (fun x hx => hMem x (List.mem_cons_of_mem _ hx)) (fun b hBb hmb => ?_) h
      obtain ⟨hp, heq, hcnt⟩ := hBs b hBb (List.mem_cons_of_mem _ hmb)
      have hbc : b ≠ c := by
        intro he; subst he
        have h1 : 1 ≤ cs.count b := List.count_pos_iff.mpr hmb
        simp only [List.count_cons_self] at hcnt; omega
      have hcnt' : cs.count b ≤ 1 := by
        simp only [List.count_cons, beq_eq_false_iff_ne.mpr hbc.symm] at hcnt; omega
      exact ⟨hp, (hPresB b hBb hbc).trans heq, hcnt'⟩

private theorem lkWorklistDropN_wlInvD {H0 : LkHeapMap} {D B : BitVec 64 → Prop}
    {parent : BitVec 64 → BitVec 64} {Hp : LkPersistMap} (hdag : TempDagWf H0 D B parent) :
    ∀ {steps : Nat} {cur : BitVec 64} {o_cur : LkHeapObj} {H_cur Hq H_end : LkHeapMap}
      {Q : List (BitVec 64)} {maxStack : Nat},
      WlInvD H0 D B parent H_cur Q Hq →
      D cur → H_cur cur = none → Hq cur = none →
      (∃ o0, H0 cur = some o0 ∧ o_cur.pay = o0.pay) →
      (∀ b, B b → cur = parent b → H_cur b = H0 b) →
      LkWorklistDropN Hp steps cur o_cur H_cur Q Hq maxStack H_end →
      TempDagPost H0 H_end D B
  | _, cur, o_cur, H_cur, _, H_end, _, _, hInv, hCurD, hCurH, hCurHq, ⟨o0, ho0, hpay⟩,
      hCurB, .done hcs => by
    have hInv1 := lkDecChildrenSteps_wlInvD hdag hCurD hInv hCurH hCurHq
      (fun c hc => hdag.closed cur o0 hCurD ho0 c (hpay ▸ hc))
      (fun b hBb hmb =>
        have hp : cur = parent b := hdag.b_unique_parent b cur o0 hBb hCurD ho0 (hpay ▸ hmb)
        ⟨hp, hCurB b hBb hp, by rw [hpay]; exact hdag.b_count_le_one b o0 hBb (hp ▸ ho0)⟩) hcs
    refine ⟨hInv1.outside, fun b hBb => ?_, fun x ox' hDx hx' => hInv1.hSubD x ox' hDx hx'⟩
    have hb := hInv1.bState b hBb
    by_cases hp : H_end (parent b) ≠ none ∨ LkHeapMap.empty (parent b) ≠ none
    · rw [ite_eq_left hp] at hb; exact Or.inl hb
    · rw [ite_eq_right hp] at hb; exact hb
  | _, cur, o_cur, H_cur, Hq, H_end, Q, _, hInv, hCurD, hCurH, hCurHq, ⟨o0, ho0, hpay⟩,
      hCurB, .step (nxt := nxt) (o_nxt := o_nxt) (Q1 := Q1) (H_heap1 := H1) (H_queued1 := Hq1)
        hcs _ hNxt hrest => by
    have hInv1 := lkDecChildrenSteps_wlInvD hdag hCurD hInv hCurH hCurHq
      (fun c hc => hdag.closed cur o0 hCurD ho0 c (hpay ▸ hc))
      (fun b hBb hmb =>
        have hp : cur = parent b := hdag.b_unique_parent b cur o0 hBb hCurD ho0 (hpay ▸ hmb)
        ⟨hp, hCurB b hBb hp, by rw [hpay]; exact hdag.b_count_le_one b o0 hBb (hp ▸ ho0)⟩) hcs
    obtain ⟨hNxtD, oN0, hN0, _, hNpay, _⟩ := hInv1.hqSubD nxt o_nxt hNxt
    have hNxtH1 : H1 nxt = none := (hInv1.disjHq nxt).resolve_right (by simp [hNxt])
    have hNdSplit := List.nodup_append.mp hInv1.qNd
    have hNxtNotQ1 : nxt ∉ Q1 := fun hm =>
      hNdSplit.2.2 nxt hm nxt List.mem_cons_self rfl
    have hInvNext : WlInvD H0 D B parent H1 Q1 (Hq1.erase nxt) := by
      refine ⟨hNdSplit.1, fun p => ?_, fun q => ?_, hInv1.outside, hInv1.hSubD, fun q oq hq => ?_,
        fun b hBb => ?_⟩
      · by_cases hpn : p = nxt
        · subst hpn; right; simp [LkHeapMap.erase]
        · simp only [LkHeapMap.erase, hpn, ↓reduceIte]; exact hInv1.disjHq p
      · by_cases hqn : q = nxt
        · subst hqn; simp [LkHeapMap.erase, hNxtNotQ1]
        · simp only [LkHeapMap.erase, hqn, ↓reduceIte]
          have hd := hInv1.qDom q; simp only [List.mem_append, List.mem_singleton, hqn,
            or_false] at hd
          exact hd
      · by_cases hqn : q = nxt
        · subst hqn; simp [LkHeapMap.erase] at hq
        · simp only [LkHeapMap.erase, hqn, ↓reduceIte] at hq; exact hInv1.hqSubD q oq hq
      · have hb1 := hInv1.bState b hBb
        by_cases hpbn : parent b = nxt
        · rw [hpbn] at hb1 ⊢
          have hpre : H1 nxt ≠ none ∨ Hq1 nxt ≠ none := Or.inr (by simp [hNxt])
          rw [ite_eq_left hpre] at hb1
          by_cases hpost : H1 nxt ≠ none ∨ (Hq1.erase nxt) nxt ≠ none
          · rw [ite_eq_left hpost]; exact hb1
          · rw [ite_eq_right hpost]; exact Or.inl hb1
        · have heqP : (H1 (parent b) ≠ none ∨ (Hq1.erase nxt) (parent b) ≠ none) ↔
              (H1 (parent b) ≠ none ∨ Hq1 (parent b) ≠ none) := by
            simp [LkHeapMap.erase, hpbn]
          by_cases hpre : H1 (parent b) ≠ none ∨ Hq1 (parent b) ≠ none
          · rw [ite_eq_left (heqP.mpr hpre)]; rwa [ite_eq_left hpre] at hb1
          · rw [ite_eq_right (fun h => hpre (heqP.mp h))]; rwa [ite_eq_right hpre] at hb1
    have hNxtB : ∀ b, B b → nxt = parent b → H1 b = H0 b := by
      intro b hBb hp; have hb1 := hInv1.bState b hBb
      rw [← hp, ite_eq_left (Or.inr (by simp [hNxt]))] at hb1; exact hb1
    exact lkWorklistDropN_wlInvD hdag hInvNext hNxtD hNxtH1 (by simp [LkHeapMap.erase])
      ⟨oN0, hN0, hNpay⟩ hNxtB hrest

private theorem lkDecChildOomPost_wlInvD {H0 : LkHeapMap} {D B : BitVec 64 → Prop}
    {parent : BitVec 64 → BitVec 64} {Hp : LkPersistMap} {cur c : BitVec 64}
    {H_cur Hq : LkHeapMap} {Q : List (BitVec 64)}
    {P1 P2 : LkHeapMap → List (BitVec 64) → LkHeapMap → Prop}
    (hdag : TempDagWf H0 D B parent) (hInv : WlInvD H0 D B parent H_cur Q Hq)
    (hCurD : D cur) (hCurH : H_cur cur = none) (hCurHq : Hq cur = none)
    (hCmem : c ≠ 0#64 → isTaggedScalar c = false → D c ∨ B c)
    (hCB : B c → cur = parent c ∧ H_cur c = H0 c)
    (h : LkDecChildOomPost H_cur Hq Hp Q c P1)
    (himp : ∀ H1 Q1 Hq1, WlInvD H0 D B parent H1 Q1 Hq1 → H1 cur = none → Hq1 cur = none →
      (∀ b, B b → b ≠ c → H1 b = H_cur b) → P1 H1 Q1 Hq1 → P2 H1 Q1 Hq1) :
    LkDecChildOomPost H_cur Hq Hp Q c P2 := by
  unfold LkDecChildOomPost at h ⊢
  by_cases h0 : c = 0#64 ∨ isTaggedScalar c = true
  · rw [ite_eq_left h0] at h ⊢; exact himp H_cur Q Hq hInv hCurH hCurHq (fun _ _ _ => rfl) h
  rw [ite_eq_right h0] at h ⊢
  have ⟨hc0, hcns⟩ := not_or.mp h0
  have hcnsF : isTaggedScalar c = false := Bool.eq_false_iff.mpr hcns
  cases hpc : Hp c with
  | some _ =>
    simp only [hpc] at h ⊢; exact himp H_cur Q Hq hInv hCurH hCurHq (fun _ _ _ => rfl) h
  | none =>
    simp only [hpc] at h ⊢
    cases hhc : H_cur c with
    | none => simp only [hhc] at h ⊢
    | some eo =>
      simp only [hhc] at h ⊢
      have hcNeCur : c ≠ cur := fun he => by rw [he, hCurH] at hhc; cases hhc
      rcases hCmem hc0 hcnsF with hDc | hBc
      · have hNotBc : ¬ B c := hdag.disj c hDc
        by_cases hlr : lkRcIsLastRef eo.hdr.rc = true
        · rw [ite_eq_left hlr] at h ⊢
          have hstep1 : lkDecChildStep H_cur Hq Hp Q c =
              some (H_cur.erase c, Q ++ [c], Hq.insert c eo) := by
            unfold lkDecChildStep; rw [ite_eq_right h0, hpc, hhc]; dsimp only; rw [ite_eq_left hlr]
          obtain ⟨hInv1, hCH1, hCHq1, hPres1⟩ :=
            lkDecChildStep_wlInvD hdag hInv hCurD hCurH hCurHq hCmem hCB hstep1
          refine ⟨himp _ _ _ hInv1 hCH1 hCHq1 hPres1 h.1, himp _ _ _ ?_ ?_ hCurHq ?_ h.2⟩
          · refine ⟨hInv.qNd, fun p => ?_, hInv.qDom, fun x hnd hnb => ?_, fun x ox hDx hx => ?_,
              hInv.hqSubD, fun b hBb => ?_⟩
            · by_cases hpc' : p = c
              · subst hpc'; right; exact (hInv.disjHq p).resolve_left (by simp [hhc])
              · simp only [LkHeapMap.insert, hpc', ↓reduceIte]; exact hInv.disjHq p
            · have hne : x ≠ c := fun he => hnd (he ▸ hDc)
              simp only [LkHeapMap.insert, hne, ↓reduceIte]; exact hInv.outside x hnd hnb
            · by_cases hxc : x = c
              · subst hxc; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hx
                subst hx; exact hInv.hSubD x eo hDc hhc
              · simp only [LkHeapMap.insert, hxc, ↓reduceIte] at hx; exact hInv.hSubD x ox hDx hx
            · have hbc : b ≠ c := fun he => hNotBc (he ▸ hBb)
              rw [show (H_cur.insert c { eo with hdr := { eo.hdr with rc := lkRcStuckSt } }) b =
                  H_cur b by simp [LkHeapMap.insert, hbc]]
              have hParEq : ((H_cur.insert c { eo with hdr := { eo.hdr with rc := lkRcStuckSt } })
                  (parent b) ≠ none ∨ Hq (parent b) ≠ none) ↔
                  (H_cur (parent b) ≠ none ∨ Hq (parent b) ≠ none) := by
                by_cases hpbc : parent b = c
                · rw [hpbc]; simp [LkHeapMap.insert, hhc]
                · simp [LkHeapMap.insert, hpbc]
              have hbS := hInv.bState b hBb
              by_cases hpre : H_cur (parent b) ≠ none ∨ Hq (parent b) ≠ none
              · rw [ite_eq_left (hParEq.mpr hpre)]; rwa [ite_eq_left hpre] at hbS
              · rw [ite_eq_right (fun h => hpre (hParEq.mp h))]; rwa [ite_eq_right hpre] at hbS
          · simp [LkHeapMap.insert, hcNeCur.symm, hCurH]
          · intro b _ hbc; simp [LkHeapMap.insert, hbc]
        · rw [ite_eq_right hlr] at h ⊢
          have hstep1 : lkDecChildStep H_cur Hq Hp Q c = some (H_cur.decSharedAt c, Q, Hq) := by
            unfold lkDecChildStep; rw [ite_eq_right h0, hpc, hhc]; dsimp only; rw [ite_eq_right hlr]
          obtain ⟨hInv1, hCH1, hCHq1, hPres1⟩ :=
            lkDecChildStep_wlInvD hdag hInv hCurD hCurH hCurHq hCmem hCB hstep1
          exact himp _ _ _ hInv1 hCH1 hCHq1 hPres1 h
      · obtain ⟨_, hHcEq⟩ := hCB hBc
        obtain ⟨oB, hoB, hnlB⟩ := hdag.b_not_last c hBc
        have heoEq : eo = oB := Option.some.inj (hhc.symm.trans (hHcEq.trans hoB))
        subst heoEq
        have hnlF : ¬ lkRcIsLastRef eo.hdr.rc = true := by rw [hnlB]; decide
        rw [ite_eq_right hnlF] at h ⊢
        have hstep1 : lkDecChildStep H_cur Hq Hp Q c = some (H_cur.decSharedAt c, Q, Hq) := by
          unfold lkDecChildStep; rw [ite_eq_right h0, hpc, hhc]; dsimp only; rw [ite_eq_right hnlF]
        obtain ⟨hInv1, hCH1, hCHq1, hPres1⟩ :=
          lkDecChildStep_wlInvD hdag hInv hCurD hCurH hCurHq hCmem hCB hstep1
        exact himp _ _ _ hInv1 hCH1 hCHq1 hPres1 h

private theorem lkDecChildrenOomPost_wlInvD {H0 : LkHeapMap} {D B : BitVec 64 → Prop}
    {parent : BitVec 64 → BitVec 64} {Hp : LkPersistMap} {cur : BitVec 64}
    (hdag : TempDagWf H0 D B parent) (hCurD : D cur) :
    ∀ {cs : List (BitVec 64)} {H_cur Hq : LkHeapMap} {Q : List (BitVec 64)}
      {P1 P2 : LkHeapMap → List (BitVec 64) → LkHeapMap → Prop},
      WlInvD H0 D B parent H_cur Q Hq →
      H_cur cur = none → Hq cur = none →
      (∀ c ∈ cs, c ≠ 0#64 → isTaggedScalar c = false → D c ∨ B c) →
      (∀ b, B b → b ∈ cs → cur = parent b ∧ H_cur b = H0 b ∧ cs.count b ≤ 1) →
      LkDecChildrenOomPost Hp H_cur Q Hq cs P1 →
      (∀ H1 Q1 Hq1, WlInvD H0 D B parent H1 Q1 Hq1 → P1 H1 Q1 Hq1 → P2 H1 Q1 Hq1) →
      LkDecChildrenOomPost Hp H_cur Q Hq cs P2
  | [], _, _, _, _, _, hInv, _, _, _, _, h, himp => himp _ _ _ hInv h
  | c :: cs, H_cur, Hq, Q, P1, P2, hInv, hCurH, hCurHq, hMem, hBs, h, himp =>
    lkDecChildOomPost_wlInvD hdag hInv hCurD hCurH hCurHq (hMem c List.mem_cons_self)
      (fun hBc => let ⟨hp, heq, _⟩ := hBs c hBc List.mem_cons_self; ⟨hp, heq⟩) h
      fun H1 Q1 Hq1 hInv1 hCH1 hCHq1 hPres1 hrest =>
        lkDecChildrenOomPost_wlInvD hdag hCurD hInv1 hCH1 hCHq1
          (fun x hx => hMem x (List.mem_cons_of_mem _ hx))
          (fun b hBb hmb => by
            obtain ⟨hp, heq, hcnt⟩ := hBs b hBb (List.mem_cons_of_mem _ hmb)
            have hbc : b ≠ c := by
              intro he; subst he
              have h1 : 1 ≤ cs.count b := List.count_pos_iff.mpr hmb
              simp only [List.count_cons_self] at hcnt; omega
            have hcnt' : cs.count b ≤ 1 := by
              simp only [List.count_cons, beq_eq_false_iff_ne.mpr hbc.symm] at hcnt; omega
            exact ⟨hp, (hPres1 b hBb hbc).trans heq, hcnt'⟩)
          hrest himp

private theorem lkWorklistDropOomSafe_wlInvD {H0 : LkHeapMap} {D B : BitVec 64 → Prop}
    {parent : BitVec 64 → BitVec 64} {Hp : LkPersistMap} (hdag : TempDagWf H0 D B parent) :
    ∀ {steps : Nat} {PostH : LkHeapMap → Prop} {cur : BitVec 64} {o_cur : LkHeapObj}
      {H_cur Hq : LkHeapMap} {Q : List (BitVec 64)},
      WlInvD H0 D B parent H_cur Q Hq →
      D cur → H_cur cur = none → Hq cur = none →
      (∃ o0, H0 cur = some o0 ∧ o_cur.pay = o0.pay) →
      (∀ b, B b → cur = parent b → H_cur b = H0 b) →
      LkWorklistDropOomSafe Hp PostH steps cur o_cur H_cur Q Hq →
      LkWorklistDropOomSafe Hp
        (fun H_end => PostH H_end ∧ TempDagPost H0 H_end D B)
        steps cur o_cur H_cur Q Hq
  | 0, _, cur, o_cur, H_cur, Hq, Q, hInv, hCurD, hCurH, hCurHq, ⟨o0, ho0, hpay⟩, hCurB, h =>
    lkDecChildrenOomPost_wlInvD hdag hCurD hInv hCurH hCurHq
      (fun c hc => hdag.closed cur o0 hCurD ho0 c (hpay ▸ hc))
      (fun b hBb hmb =>
        have hp : cur = parent b := hdag.b_unique_parent b cur o0 hBb hCurD ho0 (hpay ▸ hmb)
        ⟨hp, hCurB b hBb hp, by rw [hpay]; exact hdag.b_count_le_one b o0 hBb (hp ▸ ho0)⟩) h
      fun H1 Q1 Hq1 hInv1 ⟨hq1, hqe1, hp1⟩ => by
        refine ⟨hq1, hqe1, hp1, hInv1.outside, fun b hBb => ?_,
          fun x ox' hDx hx' => hInv1.hSubD x ox' hDx hx'⟩
        have hb := hInv1.bState b hBb
        by_cases hpre : H1 (parent b) ≠ none ∨ Hq1 (parent b) ≠ none
        · rw [ite_eq_left hpre] at hb; exact Or.inl hb
        · rw [ite_eq_right hpre] at hb; exact hb
  | k + 1, _, cur, o_cur, H_cur, Hq, Q, hInv, hCurD, hCurH, hCurHq, ⟨o0, ho0, hpay⟩, hCurB, h =>
    lkDecChildrenOomPost_wlInvD hdag hCurD hInv hCurH hCurHq
      (fun c hc => hdag.closed cur o0 hCurD ho0 c (hpay ▸ hc))
      (fun b hBb hmb =>
        have hp : cur = parent b := hdag.b_unique_parent b cur o0 hBb hCurD ho0 (hpay ▸ hmb)
        ⟨hp, hCurB b hBb hp, by rw [hpay]; exact hdag.b_count_le_one b o0 hBb (hp ▸ ho0)⟩) h
      fun H1 Q1 Hq1 hInv1 hbr => by
        rcases hbr with ⟨hq1, hqe1, hp1⟩ | ⟨Q1', nxt, o_nxt, hQeq, hNxt, hrest⟩
        · left
          refine ⟨hq1, hqe1, hp1, hInv1.outside, fun b hBb => ?_,
            fun x ox' hDx hx' => hInv1.hSubD x ox' hDx hx'⟩
          have hb := hInv1.bState b hBb
          by_cases hpre : H1 (parent b) ≠ none ∨ Hq1 (parent b) ≠ none
          · rw [ite_eq_left hpre] at hb; exact Or.inl hb
          · rw [ite_eq_right hpre] at hb; exact hb
        · right; refine ⟨Q1', nxt, o_nxt, hQeq, hNxt, ?_⟩
          subst hQeq
          obtain ⟨hNxtD, oN0, hN0, _, hNpay, _⟩ := hInv1.hqSubD nxt o_nxt hNxt
          have hNxtH1 : H1 nxt = none := (hInv1.disjHq nxt).resolve_right (by simp [hNxt])
          have hNdSplit := List.nodup_append.mp hInv1.qNd
          have hNxtNotQ1 : nxt ∉ Q1' := fun hm =>
            hNdSplit.2.2 nxt hm nxt List.mem_cons_self rfl
          have hInvNext : WlInvD H0 D B parent H1 Q1' (Hq1.erase nxt) := by
            refine ⟨hNdSplit.1, fun p => ?_, fun q => ?_, hInv1.outside, hInv1.hSubD,
              fun q oq hq => ?_, fun b hBb => ?_⟩
            · by_cases hpn : p = nxt
              · subst hpn; right; simp [LkHeapMap.erase]
              · simp only [LkHeapMap.erase, hpn, ↓reduceIte]; exact hInv1.disjHq p
            · by_cases hqn : q = nxt
              · subst hqn; simp [LkHeapMap.erase, hNxtNotQ1]
              · simp only [LkHeapMap.erase, hqn, ↓reduceIte]
                have hd := hInv1.qDom q; simp only [List.mem_append, List.mem_singleton, hqn,
                  or_false] at hd
                exact hd
            · by_cases hqn : q = nxt
              · subst hqn; simp [LkHeapMap.erase] at hq
              · simp only [LkHeapMap.erase, hqn, ↓reduceIte] at hq; exact hInv1.hqSubD q oq hq
            · have hb1 := hInv1.bState b hBb
              by_cases hpbn : parent b = nxt
              · rw [hpbn] at hb1 ⊢
                have hpre : H1 nxt ≠ none ∨ Hq1 nxt ≠ none := Or.inr (by simp [hNxt])
                rw [ite_eq_left hpre] at hb1
                by_cases hpost : H1 nxt ≠ none ∨ (Hq1.erase nxt) nxt ≠ none
                · rw [ite_eq_left hpost]; exact hb1
                · rw [ite_eq_right hpost]; exact Or.inl hb1
              · have heqP : (H1 (parent b) ≠ none ∨ (Hq1.erase nxt) (parent b) ≠ none) ↔
                    (H1 (parent b) ≠ none ∨ Hq1 (parent b) ≠ none) := by
                  simp [LkHeapMap.erase, hpbn]
                by_cases hpre : H1 (parent b) ≠ none ∨ Hq1 (parent b) ≠ none
                · rw [ite_eq_left (heqP.mpr hpre)]; rwa [ite_eq_left hpre] at hb1
                · rw [ite_eq_right (fun h => hpre (heqP.mp h))]; rwa [ite_eq_right hpre] at hb1
          have hNxtB : ∀ b, B b → nxt = parent b → H1 b = H0 b := by
            intro b hBb hp; have hb1 := hInv1.bState b hBb
            rw [← hp, ite_eq_left (Or.inr (by simp [hNxt]))] at hb1; exact hb1
          exact lkWorklistDropOomSafe_wlInvD hdag hInvNext hNxtD hNxtH1 (by simp [LkHeapMap.erase])
            ⟨oN0, hN0, hNpay⟩ hNxtB hrest

public section

/-- Scoped temporary-DAG `TempDagPost` theorem for exact `LkWorklistDrop`. -/
theorem lkWorklistDrop_tempDagPost {H0 H_end : LkHeapMap} {Hp : LkPersistMap}
    {D B : BitVec 64 → Prop} {parent : BitVec 64 → BitVec 64} {root : BitVec 64}
    {eo : LkHeapObj} {maxStack : Nat}
    (hRoot : H0 root = some eo) (hRootD : D root) (hdag : TempDagWf H0 D B parent)
    (hdrop : LkWorklistDrop Hp root eo (H0.erase root) [] LkHeapMap.empty maxStack H_end) :
    TempDagPost H0 H_end D B := by
  obtain ⟨steps, hdn⟩ := hdrop
  have hInv0 : WlInvD H0 D B parent (H0.erase root) [] LkHeapMap.empty := by
    refine ⟨List.nodup_nil, fun _ => Or.inr rfl, fun _ => (by simp [LkHeapMap.empty]),
      fun x hnd _ => (by simp [LkHeapMap.erase, show x ≠ root from fun he => hnd (he ▸ hRootD)]),
      fun x ox _ hx => ?_, fun _ _ h => (by cases h), fun b hBb => ?_⟩
    · by_cases hxr : x = root
      · subst hxr; simp [LkHeapMap.erase] at hx
      · simp only [LkHeapMap.erase, hxr, ↓reduceIte] at hx
        exact ⟨ox, hx, rfl, rfl, rfl, rfl, rfl⟩
    · have hbr : b ≠ root := fun he => hdag.disj root hRootD (he ▸ hBb)
      by_cases hpre : (H0.erase root) (parent b) ≠ none ∨ LkHeapMap.empty (parent b) ≠ none
      · rw [ite_eq_left hpre]; simp [LkHeapMap.erase, hbr]
      · rw [ite_eq_right hpre]; left; simp [LkHeapMap.erase, hbr]
  have hCurB : ∀ b, B b → root = parent b → (H0.erase root) b = H0 b := fun b hBb _ => by
    have hbr : b ≠ root := fun he => hdag.disj root hRootD (he ▸ hBb)
    simp [LkHeapMap.erase, hbr]
  exact lkWorklistDropN_wlInvD hdag hInv0 hRootD (by simp [LkHeapMap.erase]) rfl ⟨eo, hRoot, rfl⟩
    hCurB hdn

/-- Scoped temporary-DAG `TempDagPost` theorem for unconditional OOM-safe `LkWorklistDropOomSafe`.
-/
theorem lkWorklistDropOomSafe_tempDagPost {H0 : LkHeapMap} {Hp : LkPersistMap}
    {PostH : LkHeapMap → Prop} {D B : BitVec 64 → Prop} {parent : BitVec 64 → BitVec 64}
    {steps : Nat} {root : BitVec 64} {eo : LkHeapObj}
    (hRoot : H0 root = some eo) (hRootD : D root) (hdag : TempDagWf H0 D B parent)
    (hdrop : LkWorklistDropOomSafe Hp PostH steps root eo (H0.erase root) [] LkHeapMap.empty) :
    LkWorklistDropOomSafe Hp (fun H_end => PostH H_end ∧ TempDagPost H0 H_end D B)
      steps root eo (H0.erase root) [] LkHeapMap.empty := by
  have hInv0 : WlInvD H0 D B parent (H0.erase root) [] LkHeapMap.empty := by
    refine ⟨List.nodup_nil, fun _ => Or.inr rfl, fun _ => (by simp [LkHeapMap.empty]),
      fun x hnd _ => (by simp [LkHeapMap.erase, show x ≠ root from fun he => hnd (he ▸ hRootD)]),
      fun x ox _ hx => ?_, fun _ _ h => (by cases h), fun b hBb => ?_⟩
    · by_cases hxr : x = root
      · subst hxr; simp [LkHeapMap.erase] at hx
      · simp only [LkHeapMap.erase, hxr, ↓reduceIte] at hx
        exact ⟨ox, hx, rfl, rfl, rfl, rfl, rfl⟩
    · have hbr : b ≠ root := fun he => hdag.disj root hRootD (he ▸ hBb)
      by_cases hpre : (H0.erase root) (parent b) ≠ none ∨ LkHeapMap.empty (parent b) ≠ none
      · rw [ite_eq_left hpre]; simp [LkHeapMap.erase, hbr]
      · rw [ite_eq_right hpre]; left; simp [LkHeapMap.erase, hbr]
  have hCurB : ∀ b, B b → root = parent b → (H0.erase root) b = H0 b := fun b hBb _ => by
    have hbr : b ≠ root := fun he => hdag.disj root hRootD (he ▸ hBb)
    simp [LkHeapMap.erase, hbr]
  exact lkWorklistDropOomSafe_wlInvD hdag hInv0 hRootD (by simp [LkHeapMap.erase]) rfl
    ⟨eo, hRoot, rfl⟩ hCurB hdrop

theorem isSing_eq_d (x : Mem 64) : ∀ m1 m2, Eq x m1 → Eq x m2 → m1 = m2 :=
  fun _ _ h1 h2 => h1.symm.trans h2

theorem isSing_emp_d : ∀ m1 m2, (emp : Mem 64 → Prop) m1 → emp m2 → m1 = m2 := by
  intro m1 m2 h1 h2
  apply Std.ExtHashMap.ext_getElem?; intro k
  have n1 : k ∉ m1 := by rw [hasFixedDom_emp m1 h1 k]; exact id
  have n2 : k ∉ m2 := by rw [hasFixedDom_emp m2 h2 k]; exact id
  rw [Std.ExtHashMap.getElem?_eq_none n1, Std.ExtHashMap.getElem?_eq_none n2]

theorem isSing_sep_d {P Q : Mem 64 → Prop}
    (hP : ∀ m1 m2, P m1 → P m2 → m1 = m2) (hQ : ∀ m1 m2, Q m1 → Q m2 → m1 = m2) :
    ∀ m1 m2, (P ⋆ Q) m1 → (P ⋆ Q) m2 → m1 = m2 := by
  intro m1 m2 h1 h2
  obtain ⟨a1, b1, hu1, _, ha1, hb1⟩ := sep_iff.mp h1
  obtain ⟨a2, b2, hu2, _, ha2, hb2⟩ := sep_iff.mp h2
  rw [← hu1, ← hu2, hP a1 a2 ha1 ha2, hQ b1 b2 hb1 hb2]

theorem isSing_array64_d (base : BitVec 64) (xs : List (BitVec 64)) :
    ∀ m1 m2, array64 base xs m1 → array64 base xs m2 → m1 = m2 := by
  induction xs generalizing base with
  | nil => exact isSing_emp_d
  | cons x xs ih => exact isSing_sep_d (isSing_eq_d _) (ih _)

theorem lkRtMeta_delStack_cap_eq {rt : BitVec 64} {rm1 rm2 : LkRtMeta}
    {R1 R2 : Mem 64 → Prop} {m : Mem 64}
    (hc1 : rm1.delCap < 2 ^ 64) (hc2 : rm2.delCap < 2 ^ 64)
    (h1 : (lkRtMetaMem rt rm1 ⋆ R1) m) (h2 : (lkRtMetaMem rt rm2 ⋆ R2) m) :
    rm1.delStack = rm2.delStack ∧ rm1.delCap = rm2.delCap := by
  have ex : ∀ (rm : LkRtMeta) (R : Mem 64 → Prop), (lkRtMetaMem rt rm ⋆ R) m →
      UpCell64 m (rt + 1552#64) rm.delStack ∧
      UpCell64 m (rt + 1568#64) (BitVec.ofNat 64 rm.delCap) := by
    intro rm R hm
    dsimp only [lkRtMetaMem] at hm
    have e1 : ((cell64 (rt + 1552#64) rm.delStack ⋆
        cell64 (rt + 1560#64) (BitVec.ofNat 64 rm.delLen) ⋆
        cell64 (rt + 1568#64) (BitVec.ofNat 64 rm.delCap) ⋆
        cell64 (rt + 1576#64) (BitVec.ofNat 64 rm.liveObjs) ⋆
        cell64 (rt + 1584#64) (BitVec.ofNat 64 rm.liveMpzLimbs) ⋆
        cell64 (rt + 1592#64) (BitVec.ofNat 64 rm.oomDrops)) ⋆ R) =
      (cell64 (rt + 1552#64) rm.delStack ⋆
        (cell64 (rt + 1560#64) (BitVec.ofNat 64 rm.delLen) ⋆
         cell64 (rt + 1568#64) (BitVec.ofNat 64 rm.delCap) ⋆
         cell64 (rt + 1576#64) (BitVec.ofNat 64 rm.liveObjs) ⋆
         cell64 (rt + 1584#64) (BitVec.ofNat 64 rm.liveMpzLimbs) ⋆
         cell64 (rt + 1592#64) (BitVec.ofNat 64 rm.oomDrops) ⋆ R)) := by ac_rfl
    have e2 : ((cell64 (rt + 1552#64) rm.delStack ⋆
        cell64 (rt + 1560#64) (BitVec.ofNat 64 rm.delLen) ⋆
        cell64 (rt + 1568#64) (BitVec.ofNat 64 rm.delCap) ⋆
        cell64 (rt + 1576#64) (BitVec.ofNat 64 rm.liveObjs) ⋆
        cell64 (rt + 1584#64) (BitVec.ofNat 64 rm.liveMpzLimbs) ⋆
        cell64 (rt + 1592#64) (BitVec.ofNat 64 rm.oomDrops)) ⋆ R) =
      (cell64 (rt + 1568#64) (BitVec.ofNat 64 rm.delCap) ⋆
        (cell64 (rt + 1552#64) rm.delStack ⋆
         cell64 (rt + 1560#64) (BitVec.ofNat 64 rm.delLen) ⋆
         cell64 (rt + 1576#64) (BitVec.ofNat 64 rm.liveObjs) ⋆
         cell64 (rt + 1584#64) (BitVec.ofNat 64 rm.liveMpzLimbs) ⋆
         cell64 (rt + 1592#64) (BitVec.ofNat 64 rm.oomDrops) ⋆ R)) := by ac_rfl
    exact ⟨⟨_, e1 ▸ hm⟩, ⟨_, e2 ▸ hm⟩⟩
  have e1 := ex rm1 R1 h1
  have e2 := ex rm2 R2 h2
  have hst : rm1.delStack = rm2.delStack := upCell64_det e1.1 e2.1
  have hcpBv : BitVec.ofNat 64 rm1.delCap = BitVec.ofNat 64 rm2.delCap := upCell64_det e1.2 e2.2
  have hcp : rm1.delCap = rm2.delCap := by
    have ht := congrArg BitVec.toNat hcpBv
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc1, Nat.mod_eq_of_lt hc2] at ht
    exact ht
  exact ⟨hst, hcp⟩

theorem lkRtMeta_del_eq {rt : BitVec 64} {rm1 rm2 : LkRtMeta}
    {R1 R2 : Mem 64 → Prop} {m : Mem 64}
    (hc1 : rm1.delCap < 2 ^ 64) (hc2 : rm2.delCap < 2 ^ 64)
    (hl1 : rm1.delLen < 2 ^ 64) (hl2 : rm2.delLen < 2 ^ 64)
    (h1 : (lkRtMetaMem rt rm1 ⋆ R1) m) (h2 : (lkRtMetaMem rt rm2 ⋆ R2) m) :
    rm1.delStack = rm2.delStack ∧ rm1.delLen = rm2.delLen ∧ rm1.delCap = rm2.delCap := by
  have ⟨hst, hcp⟩ := lkRtMeta_delStack_cap_eq hc1 hc2 h1 h2
  have exLen : ∀ (rm : LkRtMeta) (R : Mem 64 → Prop), (lkRtMetaMem rt rm ⋆ R) m →
      UpCell64 m (rt + 1560#64) (BitVec.ofNat 64 rm.delLen) := by
    intro rm R hm; dsimp only [lkRtMetaMem] at hm
    have e : ((cell64 (rt + 1552#64) rm.delStack ⋆
        cell64 (rt + 1560#64) (BitVec.ofNat 64 rm.delLen) ⋆
        cell64 (rt + 1568#64) (BitVec.ofNat 64 rm.delCap) ⋆
        cell64 (rt + 1576#64) (BitVec.ofNat 64 rm.liveObjs) ⋆
        cell64 (rt + 1584#64) (BitVec.ofNat 64 rm.liveMpzLimbs) ⋆
        cell64 (rt + 1592#64) (BitVec.ofNat 64 rm.oomDrops)) ⋆ R) =
      (cell64 (rt + 1560#64) (BitVec.ofNat 64 rm.delLen) ⋆
        (cell64 (rt + 1552#64) rm.delStack ⋆
         cell64 (rt + 1568#64) (BitVec.ofNat 64 rm.delCap) ⋆
         cell64 (rt + 1576#64) (BitVec.ofNat 64 rm.liveObjs) ⋆
         cell64 (rt + 1584#64) (BitVec.ofNat 64 rm.liveMpzLimbs) ⋆
         cell64 (rt + 1592#64) (BitVec.ofNat 64 rm.oomDrops) ⋆ R)) := by ac_rfl
    exact ⟨_, e ▸ hm⟩
  have hlnBv : BitVec.ofNat 64 rm1.delLen = BitVec.ofNat 64 rm2.delLen :=
    upCell64_det (exLen rm1 R1 h1) (exLen rm2 R2 h2)
  have hln : rm1.delLen = rm2.delLen := by
    have ht := congrArg BitVec.toNat hlnBv
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hl1, Nat.mod_eq_of_lt hl2] at ht
    exact ht
  exact ⟨hst, hln, hcp⟩

theorem lkDelStackIdleMem_congr {rm1 rm2 : LkRtMeta} {live : AllocMap}
    (hst : rm1.delStack = rm2.delStack) (hln : rm1.delLen = rm2.delLen)
    (hcp : rm1.delCap = rm2.delCap) :
    LkDelStackIdleMem rm1 live = LkDelStackIdleMem rm2 live := by
  funext mx; dsimp only [LkDelStackIdleMem]; rw [hst, hln, hcp]

theorem extraLivePinSafe_congr_rm {rt : BitVec 64} {H : LkHeapMap} {rm1 rm2 : LkRtMeta}
    {live : AllocMap} {m : Mem 64} (hst : rm1.delStack = rm2.delStack)
    (hcp : rm1.delCap = rm2.delCap) :
    ExtraLivePinSafe rt H rm1 live m ↔ ExtraLivePinSafe rt H rm2 live m := by
  dsimp only [ExtraLivePinSafe, ExtraLive]; rw [hst, hcp]

theorem lkDelStackIdleMem_delCap_lt {rm : LkRtMeta} {live : AllocMap} {m : Mem 64}
    (h : LkDelStackIdleMem rm live m) : rm.delCap < 2 ^ 64 ∧ rm.delLen < 2 ^ 64 := by
  refine ⟨?_, by rw [h.1]; decide⟩
  by_cases hc : rm.delCap = 0
  · rw [hc]; decide
  · obtain ⟨_, dcb, _, _, hle, hfit, _, _⟩ := h.2.2 (Nat.pos_of_ne_zero hc); omega

/-- Exact fixed byte domain of `LkDelStackIdleMem rm live`. -/
theorem hasFixedDom_delStackIdle {rm : LkRtMeta} {live : AllocMap}
    {dsCapBytes : Nat}
    (hcap : 0 < rm.delCap → live rm.delStack = some dsCapBytes) :
    HasFixedDom (LkDelStackIdleMem rm live)
      (fun k => 0 < rm.delCap ∧ ∃ i < dsCapBytes, k = rm.delStack + BitVec.ofNat 64 i) := by
  intro mx hmx k
  rcases hmx with ⟨_, h0, hpos⟩
  by_cases hc : rm.delCap = 0
  · obtain ⟨_, hemp⟩ := h0 hc
    rw [hasFixedDom_emp mx hemp k]
    constructor
    · exact False.elim
    · intro h; omega
  · have hcPos : 0 < rm.delCap := Nat.pos_of_ne_zero hc
    obtain ⟨dsRest, dcb, _, hlv, hle, _, hlen, hmem⟩ := hpos hcPos
    have hdEq : dcb = dsCapBytes := Option.some.inj (hlv.symm.trans (hcap hcPos))
    subst hdEq
    constructor
    · intro hk
      refine ⟨hcPos, ?_⟩
      rw [hasFixedDom_sep (hasFixedDom_array64 rm.delStack dsRest)
        (hasFixedDom_region (rm.delStack + BitVec.ofNat 64 (rm.delCap * 8)) (dcb - rm.delCap * 8))
        mx hmem k] at hk
      rcases hk with ⟨j, hj, b, hb, rfl⟩ | ⟨j, hj, rfl⟩
      · exact ⟨j * 8 + b, by omega, by rw [BitVec.add_assoc, ← BitVec.ofNat_add]⟩
      · exact ⟨rm.delCap * 8 + j, by omega, by rw [BitVec.add_assoc, ← BitVec.ofNat_add]⟩
    · rintro ⟨_, i, hi, rfl⟩
      exact mem_in_array64_reg_p (by rw [hlen]; exact hle) (by simpa [hlen] using hmem) hi

/-- Exact fixed byte domain of `lkHeapObjsMem H addrs` for well-formed `H`. -/
theorem hasFixedDom_lkHeapObjsMem_d {H : LkHeapMap} :
    ∀ {addrs : List (BitVec 64)},
      (∀ p ∈ addrs, ∃ o, H p = some o ∧ o.pay.Wf o.hdr o.cap) →
      HasFixedDom (lkHeapObjsMem H addrs)
        (fun k => ∃ p ∈ addrs, ∃ o, H p = some o ∧ lkHeapObjDom p o k)
  | [], _ => fun mx hmx k => by
      rw [hasFixedDom_emp mx hmx k]
      exact ⟨False.elim, fun ⟨_, hm, _⟩ => by cases hm⟩
  | a :: as, hwf => by
    obtain ⟨oa, hoa, hwfa⟩ := hwf a List.mem_cons_self
    have hrest := hasFixedDom_lkHeapObjsMem_d (fun p hp => hwf p (List.mem_cons_of_mem _ hp))
    intro mx hmx k
    dsimp only [lkHeapObjsMem] at hmx; rw [hoa] at hmx
    have hsep := hasFixedDom_sep (fun m1 h1 => lkHeapObj_dom_iff hwfa h1) hrest mx hmx k
    rw [hsep]
    constructor
    · rintro (ha | ⟨p, hp, o, ho, hd⟩)
      · exact ⟨a, List.mem_cons_self, oa, hoa, ha⟩
      · exact ⟨p, List.mem_cons_of_mem _ hp, o, ho, hd⟩
    · rintro ⟨p, hp, o, ho, hd⟩
      rcases List.mem_cons.mp hp with rfl | hp'
      · left; rw [hoa] at ho; cases ho; exact hd
      · right; exact ⟨p, hp', o, ho, hd⟩

/-- Any pinned `.ctor` or `.sarray` object has a singleton (`isSing`) spatial predicate! -/
theorem pinObj_isSing_of_ctor_or_sarray {m : Mem 64} {p : BitVec 64} {o : LkHeapObj}
    (hwf : o.pay.Wf o.hdr o.cap)
    (htag : o.hdr.tag.toNat ≤ lkMaxCtorTag ∨ o.hdr.tag.toNat = lkTagSArray) :
    ∀ m1 m2, (pinObj m p o).atPtr p m1 → (pinObj m p o).atPtr p m2 → m1 = m2 := by
  cases hpay : o.pay with
  | ctor objs sc =>
    rw [hpay] at hwf; dsimp only [LkObjPayload.Wf] at hwf
    dsimp only [LkHeapObj.atPtr, pinObj]; rw [hpay]; dsimp only [pinPayload, LkObjPayload.atPtr]
    rw [pinBytes_length, show o.cap - (8 + objs.length * 8 + (o.cap - (8 + objs.length * 8))) = 0
      by omega, region_zero, sep_emp]
    exact isSing_sep_d (isSing_eq_d _) (isSing_sep_d (isSing_array64_d _ _) (isSing_eq_d _))
  | sarray sz ac data =>
    rw [hpay] at hwf; dsimp only [LkObjPayload.Wf] at hwf
    dsimp only [LkHeapObj.atPtr, pinObj]; rw [hpay]; dsimp only [pinPayload, LkObjPayload.atPtr]
    rw [pinBytes_length, show o.cap - (24 + (o.cap - 24)) = 0 by omega, region_zero, sep_emp]
    exact isSing_sep_d (isSing_eq_d _)
      (isSing_sep_d (isSing_sep_d (isSing_eq_d _) (isSing_eq_d _)) (isSing_eq_d _))
  | closure _ _ _ _ _ | array _ _ | string _ _ _ _ | mpz _ _ _ _ _
  | thunk _ _ | task _ _ | ref _ | external _ _ | promise _ =>
    rw [hpay] at hwf; dsimp only [LkObjPayload.Wf] at hwf
    simp only [lkMaxCtorTag, lkTagClosure, lkTagArray, lkTagSArray, lkTagString, lkTagMpz,
      lkTagThunk, lkTagTask, lkTagRef, lkTagExternal, lkTagPromise] at hwf htag
    omega

theorem lkHeapObjsMem_isSing_of_each {H : LkHeapMap} :
    ∀ {l : List (BitVec 64)},
      (∀ p ∈ l, ∃ o, H p = some o ∧ ∀ m1 m2, o.atPtr p m1 → o.atPtr p m2 → m1 = m2) →
      ∀ m1 m2, lkHeapObjsMem H l m1 → lkHeapObjsMem H l m2 → m1 = m2
  | [], _ => isSing_emp_d
  | a :: as, hall => by
    obtain ⟨oa, hoa, hsinga⟩ := hall a List.mem_cons_self
    dsimp only [lkHeapObjsMem]; rw [hoa]
    exact isSing_sep_d hsinga
      (lkHeapObjsMem_isSing_of_each (fun p hp => hall p (List.mem_cons_of_mem _ hp)))

theorem lkHeapZoneInv_obj_sep_d {rt p : BitVec 64} {H_heap : LkHeapMap} {o : LkHeapObj}
    {m : Mem 64} {R : Mem 64 → Prop} (ho : H_heap p = some o)
    (hm : (LkHeapZoneInv rt H_heap [] LkHeapMap.empty ⋆ R) m) :
    ∃ R', (o.atPtr p ⋆ R') m := by
  obtain ⟨mZ, mR, hu, hd, hZ, _⟩ := sep_iff.mp hm
  rcases hZ with ⟨regs, live, rm, addrs, dsRest, dsCapBytes, hnd, _, _, hdom, _, _, _, _, _, _,
    _, _, hmZ⟩
  have hmem : p ∈ addrs := (hdom p).mp ⟨o, ho⟩
  have h1 : (lkHeapObjsMem H_heap addrs ⋆
      (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆
       (if rm.delCap = 0 then emp
        else array64 rm.delStack ([] ++ dsRest) ⋆
             region (rm.delStack + BitVec.ofNat 64 (rm.delCap * 8)) (dsCapBytes - rm.delCap * 8)) ⋆
       lkHeapObjsMem LkHeapMap.empty [] ⋆ Eq mR)) m := by
    have t : ((MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆
        (if rm.delCap = 0 then emp
         else array64 rm.delStack ([] ++ dsRest) ⋆
              region (rm.delStack + BitVec.ofNat 64 (rm.delCap * 8)) (dsCapBytes - rm.delCap * 8)) ⋆
        lkHeapObjsMem H_heap addrs ⋆ lkHeapObjsMem LkHeapMap.empty []) ⋆ Eq mR) m :=
      sep_iff.mpr ⟨mZ, mR, hu, hd, hmZ, rfl⟩
    have e : ((MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆
        (if rm.delCap = 0 then emp
         else array64 rm.delStack ([] ++ dsRest) ⋆
              region (rm.delStack + BitVec.ofNat 64 (rm.delCap * 8)) (dsCapBytes - rm.delCap * 8)) ⋆
        lkHeapObjsMem H_heap addrs ⋆ lkHeapObjsMem LkHeapMap.empty []) ⋆ Eq mR) =
      (lkHeapObjsMem H_heap addrs ⋆
        (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆
         (if rm.delCap = 0 then emp
          else array64 rm.delStack ([] ++ dsRest) ⋆
               region (rm.delStack + BitVec.ofNat 64 (rm.delCap * 8))
                 (dsCapBytes - rm.delCap * 8)) ⋆
         lkHeapObjsMem LkHeapMap.empty [] ⋆ Eq mR)) := by ac_rfl
    exact e ▸ t
  obtain ⟨mO, mRest, huO, hdO, hO, _⟩ := sep_iff.mp h1
  have hsp := lkHeapObjsMem_split_elem ho hnd hmem hO
  have t2 : ((o.atPtr p ⋆ lkHeapObjsMem (H_heap.erase p) (addrs.erase p)) ⋆ Eq mRest) m :=
    sep_iff.mpr ⟨mO, mRest, huO, hdO, hsp, rfl⟩
  rw [sep_assoc] at t2; exact ⟨_, t2⟩

theorem lkHeapObjsMem_obj_sep_at {H : LkHeapMap} {addrs : List (BitVec 64)}
    {p : BitVec 64} {o : LkHeapObj} {R : Mem 64 → Prop} {m : Mem 64}
    (hnd : addrs.Nodup) (hmem : p ∈ addrs) (ho : H p = some o)
    (hm : (lkHeapObjsMem H addrs ⋆ R) m) : ∃ R', (o.atPtr p ⋆ R') m := by
  obtain ⟨mO, mR, hu, hd, hO, _⟩ := sep_iff.mp hm
  have hsp := lkHeapObjsMem_split_elem ho hnd hmem hO
  have t : ((o.atPtr p ⋆ lkHeapObjsMem (H.erase p) (addrs.erase p)) ⋆ Eq mR) m :=
    sep_iff.mpr ⟨mO, mR, hu, hd, hsp, rfl⟩
  rw [sep_assoc] at t; exact ⟨_, t⟩

theorem lkTwoZoneInv_persist_disj_hdr {rt p : BitVec 64} {H_heap : LkHeapMap}
    {H_persist : LkPersistMap} {po : LkPersistObj} {o : LkHeapObj} {F2 R : Mem 64 → Prop}
    {m : Mem 64}
    (htz : (LkTwoZoneInv rt H_heap H_persist ⋆ F2) m)
    (hpo : H_persist p = some po)
    (hoh : (LeanObjHdr.bytesRep.atPtr p o.hdr ⋆ R) m) (hrc : o.hdr.rc ≠ 0#32) : False := by
  obtain ⟨mTZ, mF2, hu1, hd1, ⟨_, hZ⟩, _⟩ := sep_iff.mp htz
  obtain ⟨mHz, mP, hu2, hd2, _, ⟨pAddrs, _, hdomP, hwfP, hpm⟩⟩ := sep_iff.mp hZ
  have hrc0 : po.hdr.rc = 0#32 := (hwfP p po hpo).2.2
  have aux : ∀ {ps : List (BitVec 64)} {m0 : Mem 64},
      p ∈ ps → lkPersistObjsMem H_persist ps m0 → ∃ R', (po.atPtr p ⋆ R') m0 := by
    intro ps; induction ps with
    | nil => intro _ hm; cases hm
    | cons a as ih =>
      intro m0 hm hpm'
      dsimp only [lkPersistObjsMem] at hpm'
      rcases List.mem_cons.mp hm with rfl | hm'
      · rw [hpo] at hpm'; exact ⟨_, hpm'⟩
      · obtain ⟨ma, mb, hu, hd, _, hmb⟩ := sep_iff.mp hpm'
        obtain ⟨R', hR'⟩ := ih hm' hmb
        have t : (Eq ma ⋆ (po.atPtr p ⋆ R')) m0 := sep_iff.mpr ⟨ma, mb, hu, hd, rfl, hR'⟩
        rw [← sep_assoc, sep_comm (Eq ma), sep_assoc] at t; exact ⟨_, t⟩
  obtain ⟨Rp, hRp⟩ := aux ((hdomP p).mp ⟨po, hpo⟩) hpm
  dsimp only [LkPersistObj.atPtr] at hRp; rw [sep_assoc, sep_assoc] at hRp
  have t : ((Eq mHz ⋆ (LeanObjHdr.bytesRep.atPtr p po.hdr ⋆ _)) ⋆ Eq mF2) m :=
    sep_iff.mpr ⟨mTZ, mF2, hu1, hd1, sep_iff.mpr ⟨mHz, mP, hu2, hd2, rfl, hRp⟩, rfl⟩
  have hpoUp : UpHdrAt m p po.hdr := by
    rw [← sep_assoc (Eq mHz), sep_comm (Eq mHz), sep_assoc, sep_assoc] at t
    exact ⟨_, t⟩
  have heq := upHdrAt_det ⟨R, hoh⟩ hpoUp
  rw [heq, hrc0] at hrc; exact absurd rfl hrc

end

/-! ## `#assert_std3` Axiom Hygiene Guards (100% Direct Public Coverage) -/

#assert_std3 lkWorklistDrop_tempDagPost
#assert_std3 lkWorklistDropOomSafe_tempDagPost
#assert_std3 isSing_eq_d
#assert_std3 isSing_emp_d
#assert_std3 isSing_sep_d
#assert_std3 isSing_array64_d
#assert_std3 lkRtMeta_delStack_cap_eq
#assert_std3 lkRtMeta_del_eq
#assert_std3 lkDelStackIdleMem_congr
#assert_std3 extraLivePinSafe_congr_rm
#assert_std3 lkDelStackIdleMem_delCap_lt
#assert_std3 hasFixedDom_delStackIdle
#assert_std3 hasFixedDom_lkHeapObjsMem_d
#assert_std3 pinObj_isSing_of_ctor_or_sarray
#assert_std3 lkHeapObjsMem_isSing_of_each
#assert_std3 lkHeapZoneInv_obj_sep_d
#assert_std3 lkHeapObjsMem_obj_sep_at
#assert_std3 lkTwoZoneInv_persist_disj_hdr

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpQuotWl
