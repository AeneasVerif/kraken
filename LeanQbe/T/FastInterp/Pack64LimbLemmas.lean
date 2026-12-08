/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.FastInterp.Pack64VMStep
public import LeanQbe.T.FastInterp.LimbKernelLemmas
public import LeanQbe.T.FastInterp.VMLemmas
import LeanQbe.T.Native.InterpArenaBytes
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.OpsLemmas

/-!
# Soundness of `LimbKernel` Macro-Op Dispatch (`LeanQbe.T.FastInterp.Pack64LimbLemmas`)

Proves `stepPackLimb_sound : PackStepSpec P pcByte hi mem bank (stepPackLimb ...)` (`<= std3`,
zero `unsafe`, zero new `@[extern]`):
1. Flat-`ByteArray` `execLimbKernelHi_refines_frame` and `limbKernel_hi_avm_equiv` under
   dirty-frame `FrameLiveRel`.
2. Total-domain `MemTotal` lifting (`mem.data.toList.At 0#64`), totality of `execLimbKernelAVM`
   whenever `execLimbKernelFrame` succeeds, and 64-bit concrete-to-abstract `AVM.run` lifting.
3. Full `PackStepSpec` proof for `stepPackLimb` (opcode `128`), covering both the `LimbKernel`
   fast path (`bank.dirtyOk = true ∧ System.Platform.numBits = 64`) and the `stepPackCold`
   fallback.
-/

set_option autoImplicit false

namespace LeanQbe.T.FastInterp

open Std Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Native

/-! ## 1. Flat-`ByteArray` `LimbKernel` Wire Refinement (`execLimbKernelHi_refines_frame`) -/

private theorem srcOkU64_congr {k : LimbSrcKind} {sz i lim p1 n1 p2 n2 : UInt64}
    (hp : k ≠ .zero → p1 = p2) (hn : k = .cond → n1 = n2) :
    srcOkU64 k sz i lim p1 n1 = srcOkU64 k sz i lim p2 n2 := by
  cases k with
  | zero => rfl
  | uncond => simp only [srcOkU64, hp (by decide)]
  | cond => simp only [srcOkU64, hp (by decide), hn rfl]

private theorem srcAddr1OkU64_congr {k : LimbSrcKind} {sz i p1 n1 p2 n2 : UInt64}
    (hp : k ≠ .zero → p1 = p2) (hn : k = .cond → n1 = n2) :
    srcAddr1OkU64 k sz i p1 n1 = srcAddr1OkU64 k sz i p2 n2 := by
  cases k with
  | zero => rfl
  | uncond => simp only [srcAddr1OkU64, hp (by decide)]
  | cond => simp only [srcAddr1OkU64, hp (by decide), hn rfl]

private theorem checkLimbBounds_congr {kA kB : LimbSrcKind}
    {i lim pA1 na1 pA2 na2 pB1 nb1 pB2 nb2 pOut : UInt64} {mem : ByteArray}
    (hpA : kA ≠ .zero → pA1 = pA2) (hnA : kA = .cond → na1 = na2)
    (hpB : kB ≠ .zero → pB1 = pB2) (hnB : kB = .cond → nb1 = nb2) :
    checkLimbBounds kA kB i lim pA1 na1 pB1 nb1 pOut mem =
      checkLimbBounds kA kB i lim pA2 na2 pB2 nb2 pOut mem := by
  unfold checkLimbBounds
  split
  · dsimp only
    rw [srcOkU64_congr hpA hnA, srcOkU64_congr hpB hnB]
  · rfl

private theorem readLimbFast_congr {k : LimbSrcKind} {i lim p1 n1 p2 n2 : UInt64}
    {mem : ByteArray} {hsz : mem.size < USize.size} {hlt : i < lim}
    {hs1 : srcRangeSafe k i lim p1 n1 mem.size} {hs2 : srcRangeSafe k i lim p2 n2 mem.size}
    (hp : k ≠ .zero → p1 = p2) (hn : k = .cond → n1 = n2) :
    readLimbFast k i lim p1 n1 mem hsz hlt hs1 = readLimbFast k i lim p2 n2 mem hsz hlt hs2 := by
  cases k with
  | zero => rfl
  | uncond =>
    have hpe := hp (by decide)
    subst hpe; rfl
  | cond =>
    have hpe := hp (by decide)
    have hne := hn rfl
    subst hpe; subst hne; rfl

private theorem readLimbFast1_congr {k : LimbSrcKind} {i p1 n1 p2 n2 : UInt64}
    {mem : ByteArray} {hsz : mem.size < USize.size}
    {h1 : srcAddr1OkU64 k mem.size.toUInt64 i p1 n1 = true}
    {h2 : srcAddr1OkU64 k mem.size.toUInt64 i p2 n2 = true}
    (hp : k ≠ .zero → p1 = p2) (hn : k = .cond → n1 = n2) :
    readLimbFast1 k i p1 n1 mem hsz h1 = readLimbFast1 k i p2 n2 mem hsz h2 := by
  cases k with
  | zero => rfl
  | uncond =>
    have hpe := hp (by decide)
    subst hpe; rfl
  | cond =>
    have hpe := hp (by decide)
    have hne := hn rfl
    subst hpe; subst hne; rfl

private theorem carryLoopCore_congr (op : CarryOp) (kA kB : LimbSrcKind)
    (i lim c pA1 na1 pA2 na2 pB1 nb1 pB2 nb2 pOut : UInt64) (mem : ByteArray)
    (hs1 : LimbLoopSafe kA kB i lim pA1 na1 pB1 nb1 pOut mem.size)
    (hs2 : LimbLoopSafe kA kB i lim pA2 na2 pB2 nb2 pOut mem.size)
    (hpA : kA ≠ .zero → pA1 = pA2) (hnA : kA = .cond → na1 = na2)
    (hpB : kB ≠ .zero → pB1 = pB2) (hnB : kB = .cond → nb1 = nb2) :
    carryLoopCore op kA kB i lim c pA1 na1 pB1 nb1 pOut mem hs1 =
      carryLoopCore op kA kB i lim c pA2 na2 pB2 nb2 pOut mem hs2 := by
  unfold carryLoopCore
  by_cases hlt : i < lim
  · simp only [hlt, ↓reduceDIte]
    rw [readLimbFast_congr (hs2 := (hs2.2 hlt).1) hpA hnA,
      readLimbFast_congr (hs2 := (hs2.2 hlt).2.1) hpB hnB]
    exact carryLoopCore_congr op kA kB (i + 1) lim _ pA1 na1 pA2 na2 pB1 nb1 pB2 nb2 pOut _ _ _
      hpA hnA hpB hnB
  · simp only [hlt, ↓reduceDIte]
termination_by lim.toNat - i.toNat
decreasing_by
  have hltNat : i.toNat < lim.toNat := hlt
  have hno : i.toNat + 1 < 2 ^ 64 := by have := lim.toNat_lt; omega
  have hstep : (i + 1).toNat = i.toNat + 1 := by
    rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt hno
  omega

private theorem runLimbKernelRaw_congr (op : CarryOp) (kA kB : LimbSrcKind)
    (i lim c pA1 na1 pA2 na2 pB1 nb1 pB2 nb2 pOut : UInt64) (mem : ByteArray)
    (hpA : kA ≠ .zero → pA1 = pA2) (hnA : kA = .cond → na1 = na2)
    (hpB : kB ≠ .zero → pB1 = pB2) (hnB : kB = .cond → nb1 = nb2) :
    runLimbKernelRaw op kA kB i lim c pA1 na1 pB1 nb1 pOut mem =
      runLimbKernelRaw op kA kB i lim c pA2 na2 pB2 nb2 pOut mem := by
  unfold runLimbKernelRaw
  have hcb := checkLimbBounds_congr (kA := kA) (kB := kB) (i := i) (lim := lim)
    (pOut := pOut) (mem := mem) hpA hnA hpB hnB
  by_cases hc : checkLimbBounds kA kB i lim pA1 na1 pB1 nb1 pOut mem = true
  · have hc2 : checkLimbBounds kA kB i lim pA2 na2 pB2 nb2 pOut mem = true := hcb ▸ hc
    simp only [hc, hc2, ↓reduceDIte]
    by_cases hlt : i < lim
    · simp only [hlt, ↓reduceDIte]
      have hcore : ∀ hs1 hs2,
          carryLoopCore op kA kB i lim c pA1 na1 pB1 nb1 pOut mem hs1 =
          carryLoopCore op kA kB i lim c pA2 na2 pB2 nb2 pOut mem hs2 := fun hs1 hs2 =>
        carryLoopCore_congr op kA kB i lim c pA1 na1 pA2 na2 pB1 nb1 pB2 nb2 pOut mem hs1 hs2
          hpA hnA hpB hnB
      cases op <;> cases kA <;> cases kB <;> dsimp only <;> rw [hcore]
    · simp only [hlt, ↓reduceDIte]
  · have hc2 : ¬checkLimbBounds kA kB i lim pA2 na2 pB2 nb2 pOut mem = true := by
      rwa [← hcb]
    simp only [hc, hc2, Bool.false_eq_true, ↓reduceDIte]

private theorem runLimbKernelRot_congr (op : CarryOp) (kA kB : LimbSrcKind)
    (i lim c pA1 na1 pA2 na2 pB1 nb1 pB2 nb2 pOut : UInt64) (mem : ByteArray)
    (hpA : kA ≠ .zero → pA1 = pA2) (hnA : kA = .cond → na1 = na2)
    (hpB : kB ≠ .zero → pB1 = pB2) (hnB : kB = .cond → nb1 = nb2) :
    runLimbKernelRot op kA kB i lim c pA1 na1 pB1 nb1 pOut mem =
      runLimbKernelRot op kA kB i lim c pA2 na2 pB2 nb2 pOut mem := by
  unfold runLimbKernelRot
  have hcb : checkLimbBoundsRot kA kB i lim pA1 na1 pB1 nb1 pOut mem =
      checkLimbBoundsRot kA kB i lim pA2 na2 pB2 nb2 pOut mem := by
    unfold checkLimbBoundsRot
    split
    · dsimp only
      rw [srcAddr1OkU64_congr hpA hnA, srcAddr1OkU64_congr hpB hnB,
        checkLimbBounds_congr hpA hnA hpB hnB]
    · rfl
  by_cases hc : checkLimbBoundsRot kA kB i lim pA1 na1 pB1 nb1 pOut mem = true
  · have hc2 : checkLimbBoundsRot kA kB i lim pA2 na2 pB2 nb2 pOut mem = true := hcb ▸ hc
    simp only [hc, hc2, ↓reduceDIte]
    rw [readLimbFast1_congr (h2 := _) hpA hnA, readLimbFast1_congr (h2 := _) hpB hnB]
    exact runLimbKernelRaw_congr op kA kB (i + 1) lim _ pA1 na1 pA2 na2 pB1 nb1 pB2 nb2 pOut _
      hpA hnA hpB hnB
  · have hc2 : ¬checkLimbBoundsRot kA kB i lim pA2 na2 pB2 nb2 pOut mem = true := by
      rwa [← hcb]
    simp only [hc, hc2, Bool.false_eq_true, ↓reduceDIte]

/-- Slot-bounds predicate for a single `LimbSrc` inside `ns` slots. -/
@[expose] public def LimbSrcInBounds (ns : Nat) (src : LimbSrc) : Prop :=
  match src with
  | .zero => True
  | .uncond p => p.toNat < ns
  | .cond p l => p.toNat < ns ∧ l.toNat < ns

/-- Slot-bounds predicate for all slots referenced by `desc` inside a frame of `ns` slots. -/
@[expose] public def LimbDescSlotsInBounds (ns : Nat) (desc : LimbKernelDesc) : Prop :=
  desc.sIdx.toNat < ns ∧ desc.sLim.toNat < ns ∧ desc.sCarry.toNat < ns ∧ desc.sOut.toNat < ns ∧
  LimbSrcInBounds ns desc.srcA ∧ LimbSrcInBounds ns desc.srcB

public theorem frameLiveRel_set2 {ns : UInt16} {row row' : Array Bool} {af : List UInt64}
    {hi : ByteArray} (hrel : FrameLiveRel ns row af hi) (hrow' : row'.size = ns.toNat)
    {s0 s1 : Slot} (hs0 : s0.toNat < ns.toNat) (hs1 : s1.toNat < ns.toNat) (v0 v1 : UInt64)
    (hok0 : Frame.SlotOk hi s0) (hok1 : Frame.SlotOk hi s1) (hsz : hi.size < USize.size)
    (hstep : ∀ u, u < ns.toNat → row'.getD u false = true →
      u ≠ s0.toNat → u ≠ s1.toNat → row.getD u false = true) :
    let hi1 := Frame.set hi s0 v0 hok0 hsz
    have hsz1 : hi1.size = hi.size := Frame.set_size hi s0 v0 hok0 hsz
    have hok1' : Frame.SlotOk hi1 s1 := by unfold Frame.SlotOk; rw [hsz1]; exact hok1
    FrameLiveRel ns row'
      (AVM.frameSet (AVM.frameSet af s0 v0) s1 v1)
      (Frame.set hi1 s1 v1 hok1' (hsz1 ▸ hsz)) := by
  let midRow : Array Bool := Array.ofFn (n := ns.toNat) fun v =>
    row.getD v.val false || decide (v.val = s0.toNat)
  have hmid_sz : midRow.size = ns.toNat := by simp [midRow]
  have hmid_get : ∀ v, v < ns.toNat →
      midRow.getD v false = (row.getD v false || decide (v = s0.toNat)) := by
    intro v hv
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by rw [hmid_sz]; exact hv)]
    simp [midRow]
  have hrel1 : FrameLiveRel ns midRow (AVM.frameSet af s0 v0) (Frame.set hi s0 v0 hok0 hsz) :=
    hrel.set hmid_sz hs0 v0 hok0 hsz fun u hu hm hne => by
      rw [hmid_get u hu] at hm; simpa [hne] using hm
  exact hrel1.set hrow' hs1 v1 _ _ fun u hu hr' hne1 => by
    rw [hmid_get u hu]
    by_cases h0 : u = s0.toNat
    · simp [h0]
    · simp [hstep u hu hr' h0 hne1]

private theorem execLimbKernelHi_body {ns : UInt16} {hdrRow exitRow : Array Bool}
    {desc : LimbKernelDesc} {af : List UInt64} {hi mem hi' mem' : ByteArray}
    (hhi : hi.size < USize.size) (hrel : FrameLiveRel ns hdrRow af hi)
    (hIdx : desc.sIdx.toNat < ns.toNat) (hCarry : desc.sCarry.toNat < ns.toNat)
    (hlIdx : hdrRow.getD desc.sIdx.toNat false = true)
    (hlCarry : hdrRow.getD desc.sCarry.toNat false = true)
    (hokIdx : Frame.SlotOk hi desc.sIdx) (hokLim : Frame.SlotOk hi desc.sLim)
    (hokCarry : Frame.SlotOk hi desc.sCarry) (hokOut : Frame.SlotOk hi desc.sOut)
    (hgIdx : Frame.get hi desc.sIdx hokIdx hhi = AVM.frameGet af desc.sIdx)
    (hgLim : Frame.get hi desc.sLim hokLim hhi = AVM.frameGet af desc.sLim)
    (hgCarry : Frame.get hi desc.sCarry hokCarry hhi = AVM.frameGet af desc.sCarry)
    (hgOut : Frame.get hi desc.sOut hokOut hhi = AVM.frameGet af desc.sOut)
    (hexitSz : exitRow.size = ns.toNat)
    (hprop : ∀ u, u < ns.toNat → exitRow.getD u false = true →
      u ≠ desc.sIdx.toNat → u ≠ desc.sCarry.toNat → hdrRow.getD u false = true)
    (pA na pB nb : UInt64)
    (hpA : desc.srcA.kind ≠ .zero → pA = AVM.frameGet af desc.srcA.ptrSlot)
    (hnA : desc.srcA.kind = .cond → na = AVM.frameGet af desc.srcA.lenSlot)
    (hpB : desc.srcB.kind ≠ .zero → pB = AVM.frameGet af desc.srcB.ptrSlot)
    (hnB : desc.srcB.kind = .cond → nb = AVM.frameGet af desc.srcB.lenSlot)
    (hrunB : (if desc.isRotated = true then
        match runLimbKernelRot desc.op desc.srcA.kind desc.srcB.kind
            (Frame.get hi desc.sIdx hokIdx hhi) (Frame.get hi desc.sLim hokLim hhi)
            (Frame.get hi desc.sCarry hokCarry hhi) pA na pB nb
            (Frame.get hi desc.sOut hokOut hhi) mem with
        | none => none
        | some (i', c', mem') =>
          let hi1 := Frame.set hi desc.sIdx i' hokIdx hhi
          have hsz1 : hi1.size = hi.size := Frame.set_size hi desc.sIdx i' hokIdx hhi
          have hsCarry1 : Frame.SlotOk hi1 desc.sCarry := by
            unfold Frame.SlotOk; rw [hsz1]; exact hokCarry
          some (Frame.set hi1 desc.sCarry c' hsCarry1 (hsz1 ▸ hhi), mem')
      else
        match runLimbKernelRaw desc.op desc.srcA.kind desc.srcB.kind
            (Frame.get hi desc.sIdx hokIdx hhi) (Frame.get hi desc.sLim hokLim hhi)
            (Frame.get hi desc.sCarry hokCarry hhi) pA na pB nb
            (Frame.get hi desc.sOut hokOut hhi) mem with
        | none => none
        | some (i', c', mem') =>
          if Frame.get hi desc.sIdx hokIdx hhi < Frame.get hi desc.sLim hokLim hhi then
            let hi1 := Frame.set hi desc.sIdx i' hokIdx hhi
            have hsz1 : hi1.size = hi.size := Frame.set_size hi desc.sIdx i' hokIdx hhi
            have hsCarry1 : Frame.SlotOk hi1 desc.sCarry := by
              unfold Frame.SlotOk; rw [hsz1]; exact hokCarry
            some (Frame.set hi1 desc.sCarry c' hsCarry1 (hsz1 ▸ hhi), mem')
          else
            some (hi, mem')) = some (hi', mem')) :
    ∃ f', execLimbKernelFrame desc af mem = some (f', mem') ∧
      hi'.size = hi.size ∧ FrameLiveRel ns exitRow f' hi' := by
  rw [hgIdx, hgLim, hgCarry, hgOut] at hrunB
  unfold execLimbKernelFrame
  by_cases hrot : desc.isRotated = true
  · simp only [hrot, ↓reduceIte] at hrunB ⊢
    rw [runLimbKernelRot_congr desc.op desc.srcA.kind desc.srcB.kind _ _ _ _ _ _ _ _ _ _ _ _ _
      hpA hnA hpB hnB] at hrunB
    cases hkr : runLimbKernelRot desc.op desc.srcA.kind desc.srcB.kind
        (AVM.frameGet af desc.sIdx) (AVM.frameGet af desc.sLim) (AVM.frameGet af desc.sCarry)
        (AVM.frameGet af desc.srcA.ptrSlot) (AVM.frameGet af desc.srcA.lenSlot)
        (AVM.frameGet af desc.srcB.ptrSlot) (AVM.frameGet af desc.srcB.lenSlot)
        (AVM.frameGet af desc.sOut) mem with
    | none => rw [hkr] at hrunB; cases hrunB
    | some t =>
      rcases t with ⟨i', c', m'⟩
      rw [hkr] at hrunB
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hrunB)
      refine ⟨AVM.frameSet (AVM.frameSet af desc.sIdx i') desc.sCarry c', rfl, ?_, ?_⟩
      · exact (Frame.set_size ..).trans (Frame.set_size ..)
      · exact frameLiveRel_set2 hrel hexitSz hIdx hCarry i' c' hokIdx hokCarry hhi hprop
  · have hrotF : desc.isRotated = false := Bool.eq_false_iff.mpr hrot
    simp only [hrotF, Bool.false_eq_true, ↓reduceIte] at hrunB ⊢
    rw [runLimbKernelRaw_congr desc.op desc.srcA.kind desc.srcB.kind _ _ _ _ _ _ _ _ _ _ _ _ _
      hpA hnA hpB hnB] at hrunB
    cases hkr : runLimbKernelRaw desc.op desc.srcA.kind desc.srcB.kind
        (AVM.frameGet af desc.sIdx) (AVM.frameGet af desc.sLim) (AVM.frameGet af desc.sCarry)
        (AVM.frameGet af desc.srcA.ptrSlot) (AVM.frameGet af desc.srcA.lenSlot)
        (AVM.frameGet af desc.srcB.ptrSlot) (AVM.frameGet af desc.srcB.lenSlot)
        (AVM.frameGet af desc.sOut) mem with
    | none => rw [hkr] at hrunB; cases hrunB
    | some t =>
      rcases t with ⟨i', c', m'⟩
      rw [hkr] at hrunB
      dsimp only at hrunB
      by_cases hlt : AVM.frameGet af desc.sIdx < AVM.frameGet af desc.sLim
      · simp only [hlt, ↓reduceIte] at hrunB ⊢
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hrunB)
        refine ⟨AVM.frameSet (AVM.frameSet af desc.sIdx i') desc.sCarry c', rfl, ?_, ?_⟩
        · exact (Frame.set_size ..).trans (Frame.set_size ..)
        · exact frameLiveRel_set2 hrel hexitSz hIdx hCarry i' c' hokIdx hokCarry hhi hprop
      · simp only [hlt, ↓reduceIte] at hrunB ⊢
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hrunB)
        refine ⟨af, rfl, rfl, ?_⟩
        refine hrel.mono hexitSz fun u hu hru => ?_
        by_cases h1 : u = desc.sIdx.toNat
        · subst h1; exact hlIdx
        · by_cases h2 : u = desc.sCarry.toNat
          · subst h2; exact hlCarry
          · exact hprop u hu hru h1 h2

/-- Flat-`ByteArray` `execLimbKernelHi` refines `execLimbKernelFrame` under dirty `FrameLiveRel`. -/
public theorem execLimbKernelHi_refines_frame {ns : UInt16} {hdrRow exitRow : Array Bool}
    {desc : LimbKernelDesc} {af : List UInt64} {hi mem hi' mem' : ByteArray}
    (hhi : hi.size < USize.size)
    (hrel : FrameLiveRel ns hdrRow af hi)
    (hbounds : LimbDescSlotsInBounds ns.toNat desc)
    (hlive : limbDescSlotsLive hdrRow desc = true)
    (hexitSz : exitRow.size = ns.toNat)
    (hprop : ∀ u, u < ns.toNat → exitRow.getD u false = true →
      u ≠ desc.sIdx.toNat → u ≠ desc.sCarry.toNat → hdrRow.getD u false = true)
    (hrun : execLimbKernelHi desc hi mem hhi = some (hi', mem')) :
    ∃ f', execLimbKernelFrame desc af mem = some (f', mem') ∧
      hi'.size = hi.size ∧ FrameLiveRel ns exitRow f' hi' := by
  rcases hbounds with ⟨hIdx, hLim, hCarry, hOut, hSrcA, hSrcB⟩
  simp only [limbDescSlotsLive, Bool.and_eq_true] at hlive
  rcases hlive with ⟨⟨⟨⟨⟨hlIdx, hlLim⟩, hlCarry⟩, hlOut⟩, hlSrcA⟩, hlSrcB⟩
  have hokIdx : Frame.SlotOk hi desc.sIdx := hrel.slotOk hIdx
  have hokLim : Frame.SlotOk hi desc.sLim := hrel.slotOk hLim
  have hokCarry : Frame.SlotOk hi desc.sCarry := hrel.slotOk hCarry
  have hokOut : Frame.SlotOk hi desc.sOut := hrel.slotOk hOut
  have hokIdx' : desc.sIdx.toNat * 8 + 7 < hi.size := hokIdx
  have hokLim' : desc.sLim.toNat * 8 + 7 < hi.size := hokLim
  have hokCarry' : desc.sCarry.toNat * 8 + 7 < hi.size := hokCarry
  have hokOut' : desc.sOut.toNat * 8 + 7 < hi.size := hokOut
  have hgIdx : Frame.get hi desc.sIdx hokIdx hhi = AVM.frameGet af desc.sIdx :=
    hrel.get hIdx hlIdx hokIdx hhi
  have hgLim : Frame.get hi desc.sLim hokLim hhi = AVM.frameGet af desc.sLim :=
    hrel.get hLim hlLim hokLim hhi
  have hgCarry : Frame.get hi desc.sCarry hokCarry hhi = AVM.frameGet af desc.sCarry :=
    hrel.get hCarry hlCarry hokCarry hhi
  have hgOut : Frame.get hi desc.sOut hokOut hhi = AVM.frameGet af desc.sOut :=
    hrel.get hOut hlOut hokOut hhi
  have hcall := execLimbKernelHi_body (mem := mem) (hi' := hi') (mem' := mem') hhi hrel hIdx hCarry
    hlIdx hlCarry hokIdx hokLim hokCarry hokOut hgIdx hgLim hgCarry hgOut hexitSz hprop
  unfold execLimbKernelHi at hrun
  simp only [hokIdx', hokLim', hokCarry', hokOut', ↓reduceDIte] at hrun
  cases hA : desc.srcA with
  | zero =>
    rw [hA] at hrun
    cases hB : desc.srcB with
    | zero =>
      rw [hB] at hrun; dsimp only at hrun
      exact hcall 0 0 0 0 (by rw [hA]; intro h; exact absurd rfl h) (by rw [hA]; intro h; cases h)
        (by rw [hB]; intro h; exact absurd rfl h) (by rw [hB]; intro h; cases h)
        (by rw [hA, hB]; exact hrun)
    | uncond pB =>
      rw [hB] at hSrcB hlSrcB hrun
      have hokPB : Frame.SlotOk hi pB := hrel.slotOk hSrcB
      have hokPB' : pB.toNat * 8 + 7 < hi.size := hokPB
      simp only [hokPB', ↓reduceDIte] at hrun
      exact hcall 0 0 (Frame.get hi pB hokPB hhi) 0
        (by rw [hA]; intro h; exact absurd rfl h) (by rw [hA]; intro h; cases h)
        (by rw [hB]; intro _; exact hrel.get hSrcB hlSrcB hokPB hhi)
        (by rw [hB]; intro h; cases h) (by rw [hA, hB]; exact hrun)
    | cond pB lB =>
      rw [hB] at hSrcB hlSrcB hrun
      simp only [limbSrcSlotsLive, Bool.and_eq_true] at hlSrcB
      have hokPB : Frame.SlotOk hi pB := hrel.slotOk hSrcB.1
      have hokLB : Frame.SlotOk hi lB := hrel.slotOk hSrcB.2
      have hokPB' : pB.toNat * 8 + 7 < hi.size := hokPB
      have hokLB' : lB.toNat * 8 + 7 < hi.size := hokLB
      simp only [hokPB', hokLB', ↓reduceDIte] at hrun
      exact hcall 0 0 (Frame.get hi pB hokPB hhi) (Frame.get hi lB hokLB hhi)
        (by rw [hA]; intro h; exact absurd rfl h) (by rw [hA]; intro h; cases h)
        (by rw [hB]; intro _; exact hrel.get hSrcB.1 hlSrcB.1 hokPB hhi)
        (by rw [hB]; intro _; exact hrel.get hSrcB.2 hlSrcB.2 hokLB hhi)
        (by rw [hA, hB]; exact hrun)
  | uncond pA =>
    rw [hA] at hSrcA hlSrcA hrun
    have hokPA : Frame.SlotOk hi pA := hrel.slotOk hSrcA
    have hokPA' : pA.toNat * 8 + 7 < hi.size := hokPA
    simp only [hokPA', ↓reduceDIte] at hrun
    cases hB : desc.srcB with
    | zero =>
      rw [hB] at hrun; dsimp only at hrun
      exact hcall (Frame.get hi pA hokPA hhi) 0 0 0
        (by rw [hA]; intro _; exact hrel.get hSrcA hlSrcA hokPA hhi)
        (by rw [hA]; intro h; cases h)
        (by rw [hB]; intro h; exact absurd rfl h) (by rw [hB]; intro h; cases h)
        (by rw [hA, hB]; exact hrun)
    | uncond pB =>
      rw [hB] at hSrcB hlSrcB hrun
      have hokPB : Frame.SlotOk hi pB := hrel.slotOk hSrcB
      have hokPB' : pB.toNat * 8 + 7 < hi.size := hokPB
      simp only [hokPB', ↓reduceDIte] at hrun
      exact hcall (Frame.get hi pA hokPA hhi) 0 (Frame.get hi pB hokPB hhi) 0
        (by rw [hA]; intro _; exact hrel.get hSrcA hlSrcA hokPA hhi)
        (by rw [hA]; intro h; cases h)
        (by rw [hB]; intro _; exact hrel.get hSrcB hlSrcB hokPB hhi)
        (by rw [hB]; intro h; cases h) (by rw [hA, hB]; exact hrun)
    | cond pB lB =>
      rw [hB] at hSrcB hlSrcB hrun
      simp only [limbSrcSlotsLive, Bool.and_eq_true] at hlSrcB
      have hokPB : Frame.SlotOk hi pB := hrel.slotOk hSrcB.1
      have hokLB : Frame.SlotOk hi lB := hrel.slotOk hSrcB.2
      have hokPB' : pB.toNat * 8 + 7 < hi.size := hokPB
      have hokLB' : lB.toNat * 8 + 7 < hi.size := hokLB
      simp only [hokPB', hokLB', ↓reduceDIte] at hrun
      exact hcall (Frame.get hi pA hokPA hhi) 0
        (Frame.get hi pB hokPB hhi) (Frame.get hi lB hokLB hhi)
        (by rw [hA]; intro _; exact hrel.get hSrcA hlSrcA hokPA hhi)
        (by rw [hA]; intro h; cases h)
        (by rw [hB]; intro _; exact hrel.get hSrcB.1 hlSrcB.1 hokPB hhi)
        (by rw [hB]; intro _; exact hrel.get hSrcB.2 hlSrcB.2 hokLB hhi)
        (by rw [hA, hB]; exact hrun)
  | cond pA lA =>
    rw [hA] at hSrcA hlSrcA hrun
    simp only [limbSrcSlotsLive, Bool.and_eq_true] at hlSrcA
    have hokPA : Frame.SlotOk hi pA := hrel.slotOk hSrcA.1
    have hokLA : Frame.SlotOk hi lA := hrel.slotOk hSrcA.2
    have hokPA' : pA.toNat * 8 + 7 < hi.size := hokPA
    have hokLA' : lA.toNat * 8 + 7 < hi.size := hokLA
    simp only [hokPA', hokLA', ↓reduceDIte] at hrun
    cases hB : desc.srcB with
    | zero =>
      rw [hB] at hrun; dsimp only at hrun
      exact hcall (Frame.get hi pA hokPA hhi) (Frame.get hi lA hokLA hhi) 0 0
        (by rw [hA]; intro _; exact hrel.get hSrcA.1 hlSrcA.1 hokPA hhi)
        (by rw [hA]; intro _; exact hrel.get hSrcA.2 hlSrcA.2 hokLA hhi)
        (by rw [hB]; intro h; exact absurd rfl h) (by rw [hB]; intro h; cases h)
        (by rw [hA, hB]; exact hrun)
    | uncond pB =>
      rw [hB] at hSrcB hlSrcB hrun
      have hokPB : Frame.SlotOk hi pB := hrel.slotOk hSrcB
      have hokPB' : pB.toNat * 8 + 7 < hi.size := hokPB
      simp only [hokPB', ↓reduceDIte] at hrun
      exact hcall (Frame.get hi pA hokPA hhi) (Frame.get hi lA hokLA hhi)
        (Frame.get hi pB hokPB hhi) 0
        (by rw [hA]; intro _; exact hrel.get hSrcA.1 hlSrcA.1 hokPA hhi)
        (by rw [hA]; intro _; exact hrel.get hSrcA.2 hlSrcA.2 hokLA hhi)
        (by rw [hB]; intro _; exact hrel.get hSrcB hlSrcB hokPB hhi)
        (by rw [hB]; intro h; cases h) (by rw [hA, hB]; exact hrun)
    | cond pB lB =>
      rw [hB] at hSrcB hlSrcB hrun
      simp only [limbSrcSlotsLive, Bool.and_eq_true] at hlSrcB
      have hokPB : Frame.SlotOk hi pB := hrel.slotOk hSrcB.1
      have hokLB : Frame.SlotOk hi lB := hrel.slotOk hSrcB.2
      have hokPB' : pB.toNat * 8 + 7 < hi.size := hokPB
      have hokLB' : lB.toNat * 8 + 7 < hi.size := hokLB
      simp only [hokPB', hokLB', ↓reduceDIte] at hrun
      exact hcall (Frame.get hi pA hokPA hhi) (Frame.get hi lA hokLA hhi)
        (Frame.get hi pB hokPB hhi) (Frame.get hi lB hokLB hhi)
        (by rw [hA]; intro _; exact hrel.get hSrcA.1 hlSrcA.1 hokPA hhi)
        (by rw [hA]; intro _; exact hrel.get hSrcA.2 hlSrcA.2 hokLA hhi)
        (by rw [hB]; intro _; exact hrel.get hSrcB.1 hlSrcB.1 hokPB hhi)
        (by rw [hB]; intro _; exact hrel.get hSrcB.2 hlSrcB.2 hokLB hhi)
        (by rw [hA, hB]; exact hrun)

/-- End-to-end `LimbKernel` flat-`ByteArray` VM wire soundness connecting `execLimbKernelHi`
under dirty `FrameLiveRel` directly to `AVM.run` (via `limbKernel_frame_concrete_equiv` and
`FrameLiveRel.of_af_agree`). -/
public theorem limbKernel_hi_avm_equiv {P : Prog} {fn : FnInfo} {slice : Array Instr}
    {liveIn : Array (Array Bool)} {hdr : Nat} {desc : LimbKernelDesc} {s sExec : AVM.State}
    {hi mem hi' mem' : ByteArray} (hwf : Prog.wf P = true) (hfn : fn ∈ P.fns.toList)
    (hslice : slice = extractSlice P.code fn)
    (hcheck : checkLimbKernelAt P.fns fn slice liveIn hdr = some desc)
    (hpc : s.pc = fn.entry.toNat + desc.headerOff)
    (hhi : hi.size < USize.size)
    (hrel : FrameLiveRel fn.numSlots (liveIn.getD desc.headerOff #[]) s.frame hi)
    (hbounds : LimbDescSlotsInBounds fn.numSlots.toNat desc)
    (hlive : limbDescSlotsLive (liveIn.getD desc.headerOff #[]) desc = true)
    (hexitSz : (liveIn.getD desc.exitOff #[]).size = fn.numSlots.toNat)
    (hprop : ∀ u, u < fn.numSlots.toNat → (liveIn.getD desc.exitOff #[]).getD u false = true →
      u ≠ desc.sIdx.toNat → u ≠ desc.sCarry.toNat →
      (liveIn.getD desc.headerOff #[]).getD u false = true)
    (href : MemRefines mem s.mem)
    (hrunHi : execLimbKernelHi desc hi mem hhi = some (hi', mem'))
    (hexec : execLimbKernelAVM desc fn.entry.toNat s = some sExec) :
    ∃ k s', 0 < k ∧ (∀ r, AVM.run P (k + r) s = AVM.run P r s') ∧
      s'.pc = sExec.pc ∧ s'.stk = s.stk ∧ s'.retCount = s.retCount ∧
      MemRefines mem' s'.mem ∧ mem'.size = mem.size ∧ hi'.size = hi.size ∧
      FrameLiveRel fn.numSlots (liveIn.getD desc.exitOff #[]) s'.frame hi' := by
  obtain ⟨f', hframe, hhiSz, hrel'⟩ :=
    execLimbKernelHi_refines_frame hhi hrel hbounds hlive hexitSz hprop hrunHi
  obtain ⟨k, s', hkPos, hrun, hpc', hstk', hrc', hmemRef', hmemSz', hag⟩ :=
    limbKernel_frame_concrete_equiv hwf hfn hslice hcheck hpc hrel.1 href hframe hexec
  exact ⟨k, s', hkPos, hrun, hpc', hstk', hrc', hmemRef', hmemSz', hhiSz,
    hrel'.of_af_agree hag.2.1 hag.2.2.2⟩

/-! ## 2. Total-Domain `MemTotal` Lifting & `execLimbKernelAVM` Totality -/

/-- Memory `m : Mem 64` is total on all byte addresses `[0, sz)`. -/
@[expose] public def MemTotal (sz : Nat) (m : Mem 64) : Prop :=
  ∀ p : BitVec 64, p.toNat < sz → (m.get? p).isSome

private theorem memRefines_at0 (mem : ByteArray) (hsz : mem.size < USize.size) :
    MemRefines mem (mem.data.toList.At 0#64) := by
  have husz : USize.size ≤ 2 ^ 64 := USize.size_le
  have hlen : mem.data.toList.length = mem.size := Array.length_toList
  intro p b hget
  have hmem : p ∈ mem.data.toList.At 0#64 := by
    rw [ExtHashMap.get?_eq_getElem?] at hget
    exact (ExtHashMap.mem_iff_isSome_getElem?.mpr (by simp [hget]))
  obtain ⟨j, hj, rfl⟩ := (mem_At_iff mem.data.toList 0#64 p).mp hmem
  rw [get?_At_idx mem.data.toList 0#64 j (by omega) (by omega), List.getElem?_eq_getElem hj,
    Option.some.injEq] at hget
  have hp : (0#64 + BitVec.ofNat 64 j).toNat = j := by
    simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : j < 2 ^ 64)]
  refine ⟨by rw [hp]; omega, ?_⟩
  have heq : mem[(0#64 + BitVec.ofNat 64 j).toNat]'(by rw [hp]; omega) =
      mem.data.toList[j]'hj := by
    simp only [hp]; rfl
  exact heq.trans hget

private theorem memTotal_at0 (mem : ByteArray) (hsz : mem.size < USize.size) :
    MemTotal mem.size (mem.data.toList.At 0#64) := by
  have husz : USize.size ≤ 2 ^ 64 := USize.size_le
  have hlen : mem.data.toList.length = mem.size := Array.length_toList
  intro p hp
  have hpEq : p = 0#64 + BitVec.ofNat 64 p.toNat := by
    apply BitVec.eq_of_toNat_eq
    simp
  rw [hpEq, get?_At_idx mem.data.toList 0#64 p.toNat (by omega) (by omega),
    List.getElem?_eq_getElem (by omega)]
  rfl

private theorem memTotal_storeBytes {sz : Nat} {m : Mem 64} (htot : MemTotal sz m)
    (p : BitVec 64) (bs : List UInt8) :
    MemTotal sz (m.storeBytes p bs) := by
  intro q hq
  rw [mem_storeBytes_def, ExtHashMap.get?_eq_getElem?, ExtHashMap.union_eq,
    ExtHashMap.getElem?_union]
  have hmq := htot q hq
  rw [ExtHashMap.get?_eq_getElem?] at hmq
  cases h1 : (bs.At p)[q]? with
  | some _ => rfl
  | none => simpa [h1] using hmq

private theorem memTotal_storeInt {sz : Nat} {m : Mem 64} (htot : MemTotal sz m)
    (p : BitVec 64) (k : Nat) (v : Int) :
    MemTotal sz (m.storeInt p k v) := by
  rw [mem_storeInt_def]
  exact memTotal_storeBytes htot p (Int.toBytes k v)

private theorem mem_eq_of_refines_total {sz : Nat} {m : Mem 64} {m1 m2 : ByteArray}
    (hsz : sz < USize.size) (htot : MemTotal sz m)
    (hr1 : MemRefines m1 m) (hr2 : MemRefines m2 m)
    (hs1 : m1.size = sz) (hs2 : m2.size = sz) : m1 = m2 := by
  have husz : USize.size ≤ 2 ^ 64 := USize.size_le
  apply ByteArray.ext_getElem (hs1.trans hs2.symm)
  intro j hj1 hj2
  have hjsz : j < sz := hs1 ▸ hj1
  let p : BitVec 64 := BitVec.ofNat 64 j
  have hpNat : p.toNat = j := by
    simp [p, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : j < 2 ^ 64)]
  have hsome := htot p (hpNat ▸ hjsz)
  cases hm : m.get? p with
  | none => rw [hm] at hsome; cases hsome
  | some b =>
    obtain ⟨_, hb1⟩ := hr1 p b hm
    obtain ⟨_, hb2⟩ := hr2 p b hm
    have h1 : m1[j]'hj1 = b := by simpa [hpNat] using hb1
    have h2 : m2[j]'hj2 = b := by simpa [hpNat] using hb2
    exact h1.trans h2.symm

private theorem mapM_id_isSome {α : Type} :
    ∀ {xs : List (Option α)}, (∀ x ∈ xs, x.isSome) → (xs.mapM id).isSome
  | [], _ => rfl
  | x :: xs, hall => by
    have hx := hall x (List.Mem.head _)
    cases x with
    | none => cases hx
    | some v =>
      have hrest := mapM_id_isSome (fun y hy => hall y (List.Mem.tail _ hy))
      simp only [List.mapM_cons, id, Option.bind_eq_bind, Option.pure_def, Option.bind_some]
      cases hm : xs.mapM id with
      | none => rw [hm] at hrest; cases hrest
      | some ys => rfl

private theorem loadBytes_isSome_of_memTotal {sz : Nat} {m : Mem 64}
    (hsz : sz < USize.size) (htot : MemTotal sz m) {addr : UInt64} {k : Nat}
    (hfit : addr.toNat + k ≤ sz) :
    (m.loadBytes addr.toBitVec k).isSome := by
  have husz : USize.size ≤ 2 ^ 64 := USize.size_le
  rw [mem_loadBytes_def]
  apply mapM_id_isSome
  intro x hx
  rw [List.mem_map] at hx
  obtain ⟨i, hi, rfl⟩ := hx
  rw [List.mem_range] at hi
  apply htot
  have hadd : (addr.toBitVec + BitVec.ofNat 64 i).toNat = addr.toNat + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, UInt64.toNat_toBitVec,
      Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
  omega

private theorem loadInt_isSome_of_memTotal {sz : Nat} {m : Mem 64}
    (hsz : sz < USize.size) (htot : MemTotal sz m) {addr : UInt64} {k : Nat}
    (hfit : addr.toNat + k ≤ sz) :
    (m.loadInt addr.toBitVec k).isSome := by
  rw [mem_loadInt_def]
  have hb := loadBytes_isSome_of_memTotal hsz htot hfit
  cases hl : m.loadBytes addr.toBitVec k with
  | none => rw [hl] at hb; cases hb
  | some bs => rfl

public theorem memLoad_false_isSome_of_memTotal {sz : Nat} {m : Mem 64}
    (hsz : sz < USize.size) (htot : MemTotal sz m) {addr mask : UInt64} {k : Nat}
    (hfit : addr.toNat + k ≤ sz) :
    (AVM.memLoad m k false addr mask).isSome := by
  unfold AVM.memLoad
  have hl := loadInt_isSome_of_memTotal hsz htot hfit
  cases hi : m.loadInt addr.toBitVec k with
  | none => rw [hi] at hl; cases hl
  | some v => rfl

public theorem memStore_isSome_of_memTotal {sz : Nat} {m : Mem 64}
    (hsz : sz < USize.size) (htot : MemTotal sz m) {addr val : UInt64} {k : Nat}
    (hfit : addr.toNat + k ≤ sz) :
    ∃ m', AVM.memStore m k addr val = some m' ∧ MemTotal sz m' := by
  unfold AVM.memStore
  have hl := loadInt_isSome_of_memTotal hsz htot hfit
  cases hi : m.loadInt addr.toBitVec k with
  | none => rw [hi] at hl; cases hl
  | some v =>
    exact ⟨m.storeInt addr.toBitVec k val.toNat, rfl,
      memTotal_storeInt htot addr.toBitVec k val.toNat⟩

private theorem addr8OkU64_nat {sz : Nat} {addr : UInt64} (hsz : sz < USize.size)
    (hok : addr8OkU64 sz.toUInt64 addr = true) : addr.toNat + 8 ≤ sz := by
  have husz : USize.size ≤ 2 ^ 64 := USize.size_le
  have hszNat : sz.toUInt64.toNat = sz := by
    rw [Nat.toUInt64, UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
  unfold addr8OkU64 at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  have h1 : addr.toNat ≤ sz := by rw [← hszNat]; exact hok.1
  have h2 : 8 ≤ (sz.toUInt64 - addr).toNat := hok.2
  rw [UInt64.toNat_sub_of_le _ _ hok.1, hszNat] at h2
  omega

private theorem ptrRangeSafe_addr_nat {sz : Nat} {i lim base : UInt64}
    (hsz : sz < USize.size) (hsafe : ptrRangeSafe i lim base sz) (hlt : i < lim) :
    (base + (i <<< 3)).toNat + 8 ≤ sz := by
  have hfit : base.toNat + lim.toNat * 8 ≤ sz := hsafe hlt
  have hiLt : i.toNat < lim.toNat := hlt
  have husz : USize.size ≤ 2 ^ 64 := USize.size_le
  have hsh : (i <<< 3).toNat = i.toNat * 8 := by
    have hm : UInt64.toNat 3 % 64 = 3 := by decide
    rw [UInt64.toNat_shiftLeft, hm, Nat.shiftLeft_eq]
    exact Nat.mod_eq_of_lt (by omega)
  have hadd : (base + (i <<< 3)).toNat = base.toNat + i.toNat * 8 := by
    rw [UInt64.toNat_add, hsh]; exact Nat.mod_eq_of_lt (by omega)
  omega

private theorem readLimbMem64_isSome_of_safe {sz : Nat} {m : Mem 64}
    (hsz : sz < USize.size) (htot : MemTotal sz m) (src : LimbSrc) (f : List UInt64)
    {i lim : UInt64} (hlt : i < lim)
    (hsafe : srcRangeSafe src.kind i lim (AVM.frameGet f src.ptrSlot)
      (AVM.frameGet f src.lenSlot) sz) :
    (readLimbMem64 m src f i).isSome := by
  cases src with
  | zero => rfl
  | uncond p =>
    dsimp only [readLimbMem64]
    exact memLoad_false_isSome_of_memTotal hsz htot (ptrRangeSafe_addr_nat hsz hsafe hlt)
  | cond p l =>
    dsimp only [readLimbMem64]
    by_cases hci : i < AVM.frameGet f l
    · simp only [hci, ↓reduceIte]
      have hmin : i < if AVM.frameGet f l < lim then AVM.frameGet f l else lim := by
        split <;> assumption
      exact memLoad_false_isSome_of_memTotal hsz htot (ptrRangeSafe_addr_nat hsz hsafe hmin)
    · simp only [hci, ↓reduceIte]; rfl

private theorem readLimbMem64_isSome_of_ok1 {sz : Nat} {m : Mem 64}
    (hsz : sz < USize.size) (htot : MemTotal sz m) (src : LimbSrc) (f : List UInt64)
    {i : UInt64}
    (hok : srcAddr1OkU64 src.kind sz.toUInt64 i (AVM.frameGet f src.ptrSlot)
      (AVM.frameGet f src.lenSlot) = true) :
    (readLimbMem64 m src f i).isSome := by
  cases src with
  | zero => rfl
  | uncond p =>
    dsimp only [readLimbMem64]
    dsimp only [LimbSrc.kind, LimbSrc.ptrSlot, srcAddr1OkU64] at hok
    exact memLoad_false_isSome_of_memTotal hsz htot (addr8OkU64_nat hsz hok)
  | cond p l =>
    dsimp only [readLimbMem64]
    dsimp only [LimbSrc.kind, LimbSrc.ptrSlot, LimbSrc.lenSlot, srcAddr1OkU64] at hok
    by_cases hci : i < AVM.frameGet f l
    · simp only [hci, ↓reduceIte] at hok ⊢
      exact memLoad_false_isSome_of_memTotal hsz htot (addr8OkU64_nat hsz hok)
    · simp only [hci, ↓reduceIte]; rfl

private theorem stepCarryMem64_isSome_of_safe {sz : Nat} {m : Mem 64}
    (hsz : sz < USize.size) (htot : MemTotal sz m)
    (op : CarryOp) (srcA srcB : LimbSrc) (sOut : Slot) (f : List UInt64)
    {i lim c : UInt64} (hlt : i < lim)
    (hsafe : LimbLoopSafe srcA.kind srcB.kind i lim
      (AVM.frameGet f srcA.ptrSlot) (AVM.frameGet f srcA.lenSlot)
      (AVM.frameGet f srcB.ptrSlot) (AVM.frameGet f srcB.lenSlot)
      (AVM.frameGet f sOut) sz) :
    ∃ c' m', stepCarryMem64 op srcA srcB sOut f i c m = some (c', m') ∧ MemTotal sz m' := by
  obtain ⟨hsA, hsB, hsO⟩ := hsafe.2 hlt
  have hrA := readLimbMem64_isSome_of_safe hsz htot srcA f hlt hsA
  have hrB := readLimbMem64_isSome_of_safe hsz htot srcB f hlt hsB
  unfold stepCarryMem64
  cases hA : readLimbMem64 m srcA f i with
  | none => rw [hA] at hrA; cases hrA
  | some av =>
    cases hB : readLimbMem64 m srcB f i with
    | none => rw [hB] at hrB; cases hrB
    | some bv =>
      dsimp only [limbAddr]
      obtain ⟨m', hst, htot'⟩ := memStore_isSome_of_memTotal hsz htot
        (val := (stepCarry op av bv c).1) (ptrRangeSafe_addr_nat hsz hsO hlt)
      rw [hst]
      exact ⟨(stepCarry op av bv c).2, m', rfl, htot'⟩

private theorem carryLoopMem64_isSome_of_safe (op : CarryOp) (srcA srcB : LimbSrc)
    (sOut : Slot) (f : List UInt64) (lim : UInt64) (sz : Nat) (hsz : sz < USize.size) :
    ∀ (n : Nat) (i c : UInt64) (m : Mem 64),
      n = lim.toNat - i.toNat →
      MemTotal sz m →
      LimbLoopSafe srcA.kind srcB.kind i lim
        (AVM.frameGet f srcA.ptrSlot) (AVM.frameGet f srcA.lenSlot)
        (AVM.frameGet f srcB.ptrSlot) (AVM.frameGet f srcB.lenSlot)
        (AVM.frameGet f sOut) sz →
      ∃ c' m', carryLoopMem64 op srcA srcB sOut f lim n i c m = some (c', m') ∧ MemTotal sz m'
  | 0, i, c, m, _, htot, _ => ⟨c, m, rfl, htot⟩
  | n + 1, i, c, m, hn, htot, hsafe => by
    have hlt : i < lim := UInt64.lt_iff_toNat_lt.mpr (by omega)
    obtain ⟨c1, m1, hstep, htot1⟩ :=
      stepCarryMem64_isSome_of_safe hsz htot op srcA srcB sOut f hlt hsafe
    have hsafe1 := limbLoopSafe_step hsafe hlt
    have hi1 : (i + 1).toNat = i.toNat + 1 := by
      have hlimLt := lim.toNat_lt
      have hltN : i.toNat < lim.toNat := hlt
      rw [UInt64.toNat_add, show (1 : UInt64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
    obtain ⟨c', m', hrest, htot'⟩ :=
      carryLoopMem64_isSome_of_safe op srcA srcB sOut f lim sz hsz n (i + 1) c1 m1
        (by omega) htot1 hsafe1
    refine ⟨c', m', ?_, htot'⟩
    unfold carryLoopMem64
    simp only [hlt, ↓reduceIte]
    rw [hstep]
    exact hrest

private theorem execLimbKernelFrame_imp_execAVM_some {desc : LimbKernelDesc} {fnEntry : Nat}
    {s : AVM.State} {mem : ByteArray} {f' : List UInt64} {mem' : ByteArray}
    (hsz : mem.size < USize.size) (htot : MemTotal mem.size s.mem)
    (hframe : execLimbKernelFrame desc s.frame mem = some (f', mem')) :
    ∃ sExec, execLimbKernelAVM desc fnEntry s = some sExec ∧ MemTotal mem.size sExec.mem := by
  unfold execLimbKernelFrame at hframe
  unfold execLimbKernelAVM
  by_cases hrot : desc.isRotated = true
  · simp only [hrot, ↓reduceIte] at hframe ⊢
    cases hrun : runLimbKernelRot desc.op desc.srcA.kind desc.srcB.kind
        (AVM.frameGet s.frame desc.sIdx) (AVM.frameGet s.frame desc.sLim)
        (AVM.frameGet s.frame desc.sCarry) (AVM.frameGet s.frame desc.srcA.ptrSlot)
        (AVM.frameGet s.frame desc.srcA.lenSlot) (AVM.frameGet s.frame desc.srcB.ptrSlot)
        (AVM.frameGet s.frame desc.srcB.lenSlot) (AVM.frameGet s.frame desc.sOut) mem with
    | none => rw [hrun] at hframe; cases hframe
    | some t =>
      unfold runLimbKernelRot at hrun
      split at hrun
      · next hchkRot =>
        unfold checkLimbBoundsRot at hchkRot
        simp only [hsz, ↓reduceDIte, Bool.and_eq_true] at hchkRot
        obtain ⟨⟨⟨hA1, hB1⟩, hO1⟩, hchkTail⟩ := hchkRot
        have hrA := readLimbMem64_isSome_of_ok1 hsz htot desc.srcA s.frame hA1
        have hrB := readLimbMem64_isSome_of_ok1 hsz htot desc.srcB s.frame hB1
        have hst0 : ∃ c1 m1, stepCarryMem64 desc.op desc.srcA desc.srcB desc.sOut s.frame
            (AVM.frameGet s.frame desc.sIdx) (AVM.frameGet s.frame desc.sCarry) s.mem =
            some (c1, m1) ∧ MemTotal mem.size m1 := by
          unfold stepCarryMem64
          cases hA : readLimbMem64 s.mem desc.srcA s.frame (AVM.frameGet s.frame desc.sIdx) with
          | none => rw [hA] at hrA; cases hrA
          | some av =>
            cases hB : readLimbMem64 s.mem desc.srcB s.frame (AVM.frameGet s.frame desc.sIdx) with
            | none => rw [hB] at hrB; cases hrB
            | some bv =>
              dsimp only
              obtain ⟨m1, hst, htot1⟩ :=
                memStore_isSome_of_memTotal hsz htot (addr8OkU64_nat hsz hO1)
                  (val := (stepCarry desc.op av bv (AVM.frameGet s.frame desc.sCarry)).1)
              rw [hst]; exact ⟨_, m1, rfl, htot1⟩
        obtain ⟨c1, m1, hstep0, htot1⟩ := hst0
        rw [hstep0]; dsimp only
        by_cases hlt1 : AVM.frameGet s.frame desc.sIdx + 1 < AVM.frameGet s.frame desc.sLim
        · simp only [hlt1, ↓reduceIte]
          have hsafeTail := (checkLimbBounds_iff_safe ..).mp hchkTail
          obtain ⟨c', m', hloop, htot'⟩ :=
            carryLoopMem64_isSome_of_safe desc.op desc.srcA desc.srcB desc.sOut s.frame
              (AVM.frameGet s.frame desc.sLim) mem.size hsz _
              (AVM.frameGet s.frame desc.sIdx + 1) c1 m1 rfl htot1 hsafeTail
          rw [hloop]; exact ⟨_, rfl, htot'⟩
        · simp only [hlt1, ↓reduceIte]
          exact ⟨_, rfl, htot1⟩
      · cases hrun
  · have hrotF : desc.isRotated = false := Bool.eq_false_iff.mpr hrot
    simp only [hrotF, Bool.false_eq_true, ↓reduceIte] at hframe ⊢
    cases hrun : runLimbKernelRaw desc.op desc.srcA.kind desc.srcB.kind
        (AVM.frameGet s.frame desc.sIdx) (AVM.frameGet s.frame desc.sLim)
        (AVM.frameGet s.frame desc.sCarry) (AVM.frameGet s.frame desc.srcA.ptrSlot)
        (AVM.frameGet s.frame desc.srcA.lenSlot) (AVM.frameGet s.frame desc.srcB.ptrSlot)
        (AVM.frameGet s.frame desc.srcB.lenSlot) (AVM.frameGet s.frame desc.sOut) mem with
    | none => rw [hrun] at hframe; cases hframe
    | some t =>
      unfold runLimbKernelRaw at hrun
      split at hrun
      · next hchkRaw =>
        have hsafe := (checkLimbBounds_iff_safe ..).mp hchkRaw
        by_cases hlt : AVM.frameGet s.frame desc.sIdx < AVM.frameGet s.frame desc.sLim
        · simp only [hlt, ↓reduceIte]
          obtain ⟨c', m', hloop, htot'⟩ :=
            carryLoopMem64_isSome_of_safe desc.op desc.srcA desc.srcB desc.sOut s.frame
              (AVM.frameGet s.frame desc.sLim) mem.size hsz _
              (AVM.frameGet s.frame desc.sIdx) (AVM.frameGet s.frame desc.sCarry) s.mem rfl htot
              hsafe
          rw [hloop]; exact ⟨_, rfl, htot'⟩
        · simp only [hlt, ↓reduceIte]
          exact ⟨_, rfl, htot⟩
      · cases hrun

/-! ## 3. Frame Materialization (`frameOfHi` / `hiOfFrame`) & 64-Bit `AVM` Lifting -/

private def frameOfHi (ns : UInt16) (hi : ByteArray)
    (hge : ns.toNat * 8 ≤ hi.size) (hhi : hi.size < USize.size) : List UInt64 :=
  List.ofFn fun (i : Fin ns.toNat) =>
    Frame.get hi (UInt16.ofNat i.val)
      (by
        unfold Frame.SlotOk
        have h16 : i.val < 65536 := by have := ns.toNat_lt; omega
        rw [UInt16.toNat_ofNat', Nat.mod_eq_of_lt h16]; omega) hhi

private theorem frameOfHi_rel (ns : UInt16) (hi : ByteArray)
    (hge : ns.toNat * 8 ≤ hi.size) (hhi : hi.size < USize.size) :
    FrameRel ns (frameOfHi ns hi hge hhi) hi := by
  refine ⟨by simp [frameOfHi], hge, hhi, fun s hs hslot hsz => ?_⟩
  unfold AVM.frameGet frameOfHi
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hs])]
  simp only [Option.getD_some, List.getElem_ofFn]
  congr 1
  exact UInt16.toNat.inj (by rw [UInt16.toNat_ofNat', Nat.mod_eq_of_lt s.toNat_lt])

private def hiOfFrameLoop (f : List UInt64) (ns : Nat) (hns : ns < 65536)
    (k : Nat) (hk : k ≤ ns) (hi : ByteArray) (hsz : hi.size = ns * 8) (hhi : hi.size < USize.size)
    (hinv : ∀ (s : Slot), s.toNat < k →
      ∀ (hs : Frame.SlotOk hi s) (hsz : hi.size < USize.size),
        Frame.get hi s hs hsz = f.getD s.toNat 0) :
    { out : ByteArray // out.size = ns * 8 ∧
      ∀ (s : Slot), s.toNat < ns →
        ∀ (hs : Frame.SlotOk out s) (hsz : out.size < USize.size),
          Frame.get out s hs hsz = f.getD s.toNat 0 } :=
  if hlt : k < ns then
    let sK : Slot := UInt16.ofNat k
    have hsK_nat : sK.toNat = k := by
      rw [UInt16.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    have hokK : Frame.SlotOk hi sK := by unfold Frame.SlotOk; rw [hsK_nat, hsz]; omega
    let hi1 := Frame.set hi sK (f.getD k 0) hokK hhi
    have hsz1 : hi1.size = ns * 8 := (Frame.set_size ..).trans hsz
    have hhi1 : hi1.size < USize.size := by rw [hsz1, ← hsz]; exact hhi
    hiOfFrameLoop f ns hns (k + 1) (by omega) hi1 hsz1 hhi1 fun s hs hok hlt1 => by
      by_cases heq : s = sK
      · subst heq
        rw [Frame.get_set_same, hsK_nat]
      · have hok0 : Frame.SlotOk hi s := by
          unfold Frame.SlotOk at hok ⊢; rw [hsz1, ← hsz] at hok; exact hok
        rw [Frame.get_set_other hi sK s _ (Ne.symm heq) hokK hok0 hhi]
        have hne : s.toNat ≠ k := fun h => heq (UInt16.toNat.inj (h.trans hsK_nat.symm))
        exact hinv s (by omega) hok0 hhi
  else
    ⟨hi, hsz, fun s hs hok hlt1 => hinv s (by omega) hok hlt1⟩
termination_by ns - k

private theorem hiOfFrame_exists (ns : UInt16) (f : List UInt64) (hlen : f.length = ns.toNat) :
    ∃ hi : ByteArray, FrameRel ns f hi := by
  have hns : ns.toNat < 65536 := ns.toNat_lt
  let hi0 := Frame.initRegs ns
  have hsz0 : hi0.size = ns.toNat * 8 := Frame.initRegs_size ns
  have hhi0 : hi0.size < USize.size := by
    have h32 : 2 ^ 32 ≤ USize.size := USize.le_size
    omega
  let res := hiOfFrameLoop f ns.toNat hns 0 (Nat.zero_le _) hi0 hsz0 hhi0 (fun _ hs => nomatch hs)
  refine ⟨res.1, hlen, by rw [res.2.1]; exact Nat.le_refl _,
    by rw [res.2.1]; have := USize.le_size; omega, fun s hs hok hlt => res.2.2 s hs hok hlt⟩

private theorem stackOfLive_exists {P : Prog} :
    ∀ {rc : UInt16} {stkA stkB : List VM.SavedFrame},
      LiveStackRel P rc stkA stkB →
      ∃ astk : List AVM.SavedFrame, StackRel P rc.toNat astk stkA
  | _, [], [], .nil _ => ⟨[], trivial⟩
  | _, sa :: ra, sb :: rb,
      .cons idx hidx k hk1 _ hpc_eq _ _ hfn_rc hrb_le hag _ hrest => by
    obtain ⟨arest, hstkRest⟩ := stackOfLive_exists hrest
    let af := frameOfHi P.fns[idx].numSlots sa.hi hag.2.1 hag.hiA_lt
    have hfr := frameOfHi_rel P.fns[idx].numSlots sa.hi hag.2.1 hag.hiA_lt
    refine ⟨⟨sa.pc.toNat, af, sa.retCount.toNat, sa.retBase⟩ :: arest,
      rfl, rfl, rfl, P.fns[idx], Array.getElem_mem_toList hidx, hfr,
      by dsimp only; omega, by dsimp only; omega, by rw [hfn_rc], hrb_le, ?_⟩
    simpa [hfn_rc] using hstkRest

private theorem u64_toUSize_toNat_eq_of_64 (h64 : System.Platform.numBits = 64) (x : UInt64) :
    x.toUSize.toNat = x.toNat := by
  rw [UInt64.toNat_toUSize]
  exact Nat.mod_eq_of_lt (by simpa [USize.size, h64] using x.toNat_lt)

private theorem ld1_eq_loadBytes1 {mem : ByteArray} {m : Mem 64} {addr : UInt64}
    (h64 : System.Platform.numBits = 64) (hsz : mem.size < USize.size)
    (href : MemRefines mem m) (htot : MemTotal mem.size m)
    (hfit : addr.toUSize.toNat < mem.size) :
    ∃ b : UInt8, m.loadInt addr.toBitVec 1 = some (b.toNat : Int) ∧
      (b.toNat : Nat) = (ld1 mem addr.toUSize hfit).toNat := by
  have hfitN : addr.toNat + 1 ≤ mem.size := by
    rw [u64_toUSize_toNat_eq_of_64 h64] at hfit; omega
  have hlb := loadBytes_isSome_of_memTotal hsz htot hfitN
  cases hbs : m.loadBytes addr.toBitVec 1 with
  | none => rw [hbs] at hlb; cases hlb
  | some bs =>
    have hld1 := ld1_of_loadBytes href hsz hbs
    have ⟨_, hslice⟩ := memRefines_loadBytes href hsz (by decide) hbs
    have hlen : bs.length = 1 := by rw [← hslice]; simp [baSlice]
    cases bs with
    | nil => cases hlen
    | cons b0 rest =>
      cases rest with
      | cons _ _ => cases hlen
      | nil =>
        refine ⟨b0, ?_, ?_⟩
        · rw [mem_loadInt_def, hbs]; simp [Int.ofBytes]
        · have heq := congrArg UInt64.toNat (hld1 hfit)
          simpa [Nat.ofBytes, UInt64.toNat_ofNat',
            Nat.mod_eq_of_lt (by have := b0.toNat_lt; omega : b0.toNat < 2 ^ 64)] using heq.symm

private theorem avm_step_not_trap_of_safeStep {P : Prog} {a : AVM.State} {c : VM.State}
    (h64 : System.Platform.numBits = 64) (hwf : Prog.wf P = true)
    (hrel : StateRel P a c) (htot : MemTotal c.mem.size a.mem) (hs : VM.SafeStep P c) :
    AVM.step P a ≠ .trap ∧
      (∀ a', AVM.step P a = .next a' → MemTotal c.mem.size a'.mem) ∧
      (∀ rs m', AVM.step P a = .done rs m' → MemTotal c.mem.size m') := by
  obtain ⟨_, hapc, hmemSz, href, _, ⟨fn, hfn, hfr, hle, hlt, _⟩, _⟩ := hrel
  have ⟨_, _, _, _, hwfr⟩ := prog_wf_fn_props hwf hfn
  obtain ⟨ins, hget, hinsWf⟩ := wfRange_getElem fn.entry.toNat fn.codeLen.toNat a.pc hwfr hle hlt
  have hcodeEq : P.code[c.pc.toNat]'hs.hpc = ins := by
    have h1 := Array.getElem?_eq_getElem hs.hpc
    rw [hapc] at hget
    rw [hget] at h1
    exact Option.some.inj h1.symm
  have hins : VM.InstrSafe P c ins := hcodeEq ▸ hs.hins
  unfold AVM.step
  rw [hapc] at hget
  rw [hapc, hget]
  have hslot_eq : ∀ (s : Slot) (hsOk : Frame.SlotOk c.hi s),
      s.toNat < fn.numSlots.toNat → AVM.frameGet a.frame s = Frame.get c.hi s hsOk hs.hhi :=
    fun s hsOk hltS => (hfr.get hltS hsOk hs.hhi).symm
  cases ins with
  | trap => cases hins
  | call fnIdx argBase retBase =>
    dsimp only [Instr.sem, AVM.dstep]
    rw [Array.getElem?_eq_getElem hins.1]
    exact ⟨(fun h => by cases h), (fun _ h => by cases h; exact htot), (fun _ _ h => by cases h)⟩
  | ret resBase =>
    dsimp only [Instr.sem, AVM.dstep]
    cases a.stk with
    | nil =>
      exact ⟨(fun h => by cases h), (fun _ h => by cases h), (fun _ _ h => by cases h; exact htot)⟩
    | cons _ _ =>
      exact ⟨(fun h => by cases h), (fun _ h => by cases h; exact htot), (fun _ _ h => by cases h)⟩
  | udiv d x y =>
    simp only [Instr.wf, Bool.and_eq_true, decide_eq_true_eq] at hinsWf
    dsimp only [Instr.sem, AVM.dstep]
    have hy : AVM.frameGet a.frame y ≠ 0 := by
      rw [hslot_eq y hins.2.2.1 hinsWf.2]; exact hins.2.2.2 hs.hhi hins.2.2.1
    have hyF : (AVM.frameGet a.frame y == 0) = false := beq_false_of_ne hy
    simp only [hyF, Bool.false_eq_true, ↓reduceIte]
    exact ⟨(fun h => by cases h), (fun _ h => by cases h; exact htot), (fun _ _ h => by cases h)⟩
  | urem d x y =>
    simp only [Instr.wf, Bool.and_eq_true, decide_eq_true_eq] at hinsWf
    dsimp only [Instr.sem, AVM.dstep]
    have hy : AVM.frameGet a.frame y ≠ 0 := by
      rw [hslot_eq y hins.2.2.1 hinsWf.2]; exact hins.2.2.2 hs.hhi hins.2.2.1
    have hyF : (AVM.frameGet a.frame y == 0) = false := beq_false_of_ne hy
    simp only [hyF, Bool.false_eq_true, ↓reduceIte]
    exact ⟨(fun h => by cases h), (fun _ h => by cases h; exact htot), (fun _ _ h => by cases h)⟩
  | sdiv d x y sh m =>
    simp only [Instr.wf, Bool.and_eq_true, decide_eq_true_eq] at hinsWf
    dsimp only [Instr.sem, AVM.dstep]
    have hok := hins.2.2.2 hs.hhi hins.2.1 hins.2.2.1
    rw [← hslot_eq x hins.2.1 hinsWf.1.1.2, ← hslot_eq y hins.2.2.1 hinsWf.1.2] at hok
    cases he : evalSdiv sh m (AVM.frameGet a.frame x) (AVM.frameGet a.frame y) with
    | none => rw [he] at hok; cases hok
    | some _ =>
      exact ⟨(fun h => by cases h), (fun _ h => by cases h; exact htot), (fun _ _ h => by cases h)⟩
  | srem d x y sh m =>
    simp only [Instr.wf, Bool.and_eq_true, decide_eq_true_eq] at hinsWf
    dsimp only [Instr.sem, AVM.dstep]
    have hok := hins.2.2.2 hs.hhi hins.2.1 hins.2.2.1
    rw [← hslot_eq x hins.2.1 hinsWf.1.1.2, ← hslot_eq y hins.2.2.1 hinsWf.1.2] at hok
    cases he : evalSrem sh m (AVM.frameGet a.frame x) (AVM.frameGet a.frame y) with
    | none => rw [he] at hok; cases hok
    | some _ =>
      exact ⟨(fun h => by cases h), (fun _ h => by cases h; exact htot), (fun _ _ h => by cases h)⟩
  | ldBool d x =>
    simp only [Instr.wf, Bool.and_eq_true, decide_eq_true_eq] at hinsWf
    dsimp only [Instr.sem, AVM.dstep]
    obtain ⟨hfit, hle1⟩ := hins.2.2 hs.hhi hins.2.1
    have hx := hslot_eq x hins.2.1 hinsWf.2
    obtain ⟨b, hli, hbeq⟩ := ld1_eq_loadBytes1 h64 hmemSz href htot hfit
    rw [hx]; unfold AVM.memLoad; rw [hli]
    have hb1 : b.toNat ≤ 1 := by
      have : (ld1 c.mem (Frame.get c.hi x hins.2.1 hs.hhi).toUSize hfit).toNat ≤ 1 := hle1
      omega
    have hcond : ((b.toNat : Int) == 0 || (b.toNat : Int) == 1) = true := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hb1 with h0 | h1
      · simp [h0]
      · simp [h1]
    simp only [Option.bind_some, ↓reduceIte, hcond]
    exact ⟨(fun h => by cases h), (fun _ h => by cases h; exact htot), (fun _ _ h => by cases h)⟩
  | ld1 d x m =>
    simp only [Instr.wf, Bool.and_eq_true, decide_eq_true_eq] at hinsWf
    dsimp only [Instr.sem, AVM.dstep]
    have hfit := hins.2.2 hs.hhi hins.2.1
    rw [u64_toUSize_toNat_eq_of_64 h64] at hfit
    rw [hslot_eq x hins.2.1 hinsWf.2]
    have hml := memLoad_false_isSome_of_memTotal hmemSz htot
      (addr := Frame.get c.hi x hins.2.1 hs.hhi) (mask := m) (k := 1) (by omega)
    cases h : AVM.memLoad a.mem 1 false (Frame.get c.hi x hins.2.1 hs.hhi) m with
    | none => rw [h] at hml; cases hml
    | some _ =>
      exact ⟨(fun h => by cases h), (fun _ he => by cases he; exact htot),
        (fun _ _ he => by cases he)⟩
  | ld2 d x m =>
    simp only [Instr.wf, Bool.and_eq_true, decide_eq_true_eq] at hinsWf
    dsimp only [Instr.sem, AVM.dstep]
    have hfit := hins.2.2 hs.hhi hins.2.1
    rw [u64_toUSize_toNat_eq_of_64 h64] at hfit
    rw [hslot_eq x hins.2.1 hinsWf.2]
    have hml := memLoad_false_isSome_of_memTotal hmemSz htot
      (addr := Frame.get c.hi x hins.2.1 hs.hhi) (mask := m) (k := 2) (by omega)
    cases h : AVM.memLoad a.mem 2 false (Frame.get c.hi x hins.2.1 hs.hhi) m with
    | none => rw [h] at hml; cases hml
    | some _ =>
      exact ⟨(fun h => by cases h), (fun _ he => by cases he; exact htot),
        (fun _ _ he => by cases he)⟩
  | ld4 d x m =>
    simp only [Instr.wf, Bool.and_eq_true, decide_eq_true_eq] at hinsWf
    dsimp only [Instr.sem, AVM.dstep]
    have hfit := hins.2.2 hs.hhi hins.2.1
    rw [u64_toUSize_toNat_eq_of_64 h64] at hfit
    rw [hslot_eq x hins.2.1 hinsWf.2]
    have hml := memLoad_false_isSome_of_memTotal hmemSz htot
      (addr := Frame.get c.hi x hins.2.1 hs.hhi) (mask := m) (k := 4) (by omega)
    cases h : AVM.memLoad a.mem 4 false (Frame.get c.hi x hins.2.1 hs.hhi) m with
    | none => rw [h] at hml; cases hml
    | some _ =>
      exact ⟨(fun h => by cases h), (fun _ he => by cases he; exact htot),
        (fun _ _ he => by cases he)⟩
  | ld8 d x m =>
    simp only [Instr.wf, Bool.and_eq_true, decide_eq_true_eq] at hinsWf
    dsimp only [Instr.sem, AVM.dstep]
    have hfit := hins.2.2 hs.hhi hins.2.1
    rw [u64_toUSize_toNat_eq_of_64 h64] at hfit
    rw [hslot_eq x hins.2.1 hinsWf.2]
    have hml := memLoad_false_isSome_of_memTotal hmemSz htot
      (addr := Frame.get c.hi x hins.2.1 hs.hhi) (mask := m) (k := 8) (by omega)
    cases h : AVM.memLoad a.mem 8 false (Frame.get c.hi x hins.2.1 hs.hhi) m with
    | none => rw [h] at hml; cases hml
    | some _ =>
      exact ⟨(fun h => by cases h), (fun _ he => by cases he; exact htot),
        (fun _ _ he => by cases he)⟩
  | st1 v x =>
    simp only [Instr.wf, Bool.and_eq_true, decide_eq_true_eq] at hinsWf
    dsimp only [Instr.sem, AVM.dstep]
    have hfit := hins.2.2 hs.hhi hins.2.1
    rw [u64_toUSize_toNat_eq_of_64 h64] at hfit
    rw [hslot_eq x hins.2.1 hinsWf.2]
    obtain ⟨m', hst, htot'⟩ := memStore_isSome_of_memTotal hmemSz htot
      (addr := Frame.get c.hi x hins.2.1 hs.hhi) (val := AVM.frameGet a.frame v) (k := 1) (by omega)
    rw [hst]
    exact ⟨(fun h => by cases h), (fun _ he => by cases he; exact htot'),
      (fun _ _ he => by cases he)⟩
  | st2 v x =>
    simp only [Instr.wf, Bool.and_eq_true, decide_eq_true_eq] at hinsWf
    dsimp only [Instr.sem, AVM.dstep]
    have hfit := hins.2.2 hs.hhi hins.2.1
    rw [u64_toUSize_toNat_eq_of_64 h64] at hfit
    rw [hslot_eq x hins.2.1 hinsWf.2]
    obtain ⟨m', hst, htot'⟩ := memStore_isSome_of_memTotal hmemSz htot
      (addr := Frame.get c.hi x hins.2.1 hs.hhi) (val := AVM.frameGet a.frame v) (k := 2) (by omega)
    rw [hst]
    exact ⟨(fun h => by cases h), (fun _ he => by cases he; exact htot'),
      (fun _ _ he => by cases he)⟩
  | st4 v x =>
    simp only [Instr.wf, Bool.and_eq_true, decide_eq_true_eq] at hinsWf
    dsimp only [Instr.sem, AVM.dstep]
    have hfit := hins.2.2 hs.hhi hins.2.1
    rw [u64_toUSize_toNat_eq_of_64 h64] at hfit
    rw [hslot_eq x hins.2.1 hinsWf.2]
    obtain ⟨m', hst, htot'⟩ := memStore_isSome_of_memTotal hmemSz htot
      (addr := Frame.get c.hi x hins.2.1 hs.hhi) (val := AVM.frameGet a.frame v) (k := 4) (by omega)
    rw [hst]
    exact ⟨(fun h => by cases h), (fun _ he => by cases he; exact htot'),
      (fun _ _ he => by cases he)⟩
  | st8 v x =>
    simp only [Instr.wf, Bool.and_eq_true, decide_eq_true_eq] at hinsWf
    dsimp only [Instr.sem, AVM.dstep]
    have hfit := hins.2.2 hs.hhi hins.2.1
    rw [u64_toUSize_toNat_eq_of_64 h64] at hfit
    rw [hslot_eq x hins.2.1 hinsWf.2]
    obtain ⟨m', hst, htot'⟩ := memStore_isSome_of_memTotal hmemSz htot
      (addr := Frame.get c.hi x hins.2.1 hs.hhi) (val := AVM.frameGet a.frame v) (k := 8) (by omega)
    rw [hst]
    exact ⟨(fun h => by cases h), (fun _ he => by cases he; exact htot'),
      (fun _ _ he => by cases he)⟩
  | ld1x d b i disp m =>
    simp only [Instr.wf, Bool.and_eq_true, decide_eq_true_eq] at hinsWf
    dsimp only [Instr.sem, AVM.dstep]
    have hfit := hins.2.2.2 hs.hhi hins.2.1 hins.2.2.1
    rw [u64_toUSize_toNat_eq_of_64 h64] at hfit
    rw [hslot_eq b hins.2.1 hinsWf.1.2, hslot_eq i hins.2.2.1 hinsWf.2]
    have hsh0 : Frame.get c.hi i hins.2.2.1 hs.hhi <<< 0 = Frame.get c.hi i hins.2.2.1 hs.hhi := by
      simp
    rw [hsh0]
    have hml := memLoad_false_isSome_of_memTotal hmemSz htot
      (addr := Frame.get c.hi b hins.2.1 hs.hhi + Frame.get c.hi i hins.2.2.1 hs.hhi + disp)
      (mask := m) (k := 1) (by omega)
    cases h : AVM.memLoad a.mem 1 false _ m with
    | none => rw [h] at hml; cases hml
    | some _ =>
      exact ⟨(fun h => by cases h), (fun _ he => by cases he; exact htot),
        (fun _ _ he => by cases he)⟩
  | ld4x d b i disp m =>
    simp only [Instr.wf, Bool.and_eq_true, decide_eq_true_eq] at hinsWf
    dsimp only [Instr.sem, AVM.dstep]
    have hfit := hins.2.2.2 hs.hhi hins.2.1 hins.2.2.1
    rw [u64_toUSize_toNat_eq_of_64 h64] at hfit
    rw [hslot_eq b hins.2.1 hinsWf.1.2, hslot_eq i hins.2.2.1 hinsWf.2]
    have hml := memLoad_false_isSome_of_memTotal hmemSz htot
      (addr := Frame.get c.hi b hins.2.1 hs.hhi + (Frame.get c.hi i hins.2.2.1 hs.hhi <<< 2) + disp)
      (mask := m) (k := 4) (by omega)
    cases h : AVM.memLoad a.mem 4 false _ m with
    | none => rw [h] at hml; cases hml
    | some _ =>
      exact ⟨(fun h => by cases h), (fun _ he => by cases he; exact htot),
        (fun _ _ he => by cases he)⟩
  | st1x v b i disp =>
    simp only [Instr.wf, Bool.and_eq_true, decide_eq_true_eq] at hinsWf
    dsimp only [Instr.sem, AVM.dstep]
    have hfit := hins.2.2.2 hs.hhi hins.2.1 hins.2.2.1
    rw [u64_toUSize_toNat_eq_of_64 h64] at hfit
    rw [hslot_eq b hins.2.1 hinsWf.1.2, hslot_eq i hins.2.2.1 hinsWf.2]
    have hsh0 : Frame.get c.hi i hins.2.2.1 hs.hhi <<< 0 = Frame.get c.hi i hins.2.2.1 hs.hhi := by
      simp
    rw [hsh0]
    obtain ⟨m', hst, htot'⟩ := memStore_isSome_of_memTotal hmemSz htot
      (addr := Frame.get c.hi b hins.2.1 hs.hhi + Frame.get c.hi i hins.2.2.1 hs.hhi + disp)
      (val := AVM.frameGet a.frame v) (k := 1) (by omega)
    rw [hst]
    exact ⟨(fun h => by cases h), (fun _ he => by cases he; exact htot'),
      (fun _ _ he => by cases he)⟩
  | st4x v b i disp =>
    simp only [Instr.wf, Bool.and_eq_true, decide_eq_true_eq] at hinsWf
    dsimp only [Instr.sem, AVM.dstep]
    have hfit := hins.2.2.2 hs.hhi hins.2.1 hins.2.2.1
    rw [u64_toUSize_toNat_eq_of_64 h64] at hfit
    rw [hslot_eq b hins.2.1 hinsWf.1.2, hslot_eq i hins.2.2.1 hinsWf.2]
    obtain ⟨m', hst, htot'⟩ := memStore_isSome_of_memTotal hmemSz htot
      (addr := Frame.get c.hi b hins.2.1 hs.hhi + (Frame.get c.hi i hins.2.2.1 hs.hhi <<< 2) + disp)
      (val := AVM.frameGet a.frame v) (k := 4) (by omega)
    rw [hst]
    exact ⟨(fun h => by cases h), (fun _ he => by cases he; exact htot'),
      (fun _ _ he => by cases he)⟩
  | ld8d d b disp m =>
    simp only [Instr.wf, Bool.and_eq_true, decide_eq_true_eq] at hinsWf
    dsimp only [Instr.sem, AVM.dstep]
    have hfit := hins.2.2 hs.hhi hins.2.1
    rw [u64_toUSize_toNat_eq_of_64 h64] at hfit
    rw [hslot_eq b hins.2.1 hinsWf.2]
    have hml := memLoad_false_isSome_of_memTotal hmemSz htot
      (addr := Frame.get c.hi b hins.2.1 hs.hhi + disp) (mask := m) (k := 8) (by omega)
    cases h : AVM.memLoad a.mem 8 false _ m with
    | none => rw [h] at hml; cases hml
    | some _ =>
      exact ⟨(fun h => by cases h), (fun _ he => by cases he; exact htot),
        (fun _ _ he => by cases he)⟩
  | st8d v b disp =>
    simp only [Instr.wf, Bool.and_eq_true, decide_eq_true_eq] at hinsWf
    dsimp only [Instr.sem, AVM.dstep]
    have hfit := hins.2.2 hs.hhi hins.2.1
    rw [u64_toUSize_toNat_eq_of_64 h64] at hfit
    rw [hslot_eq b hins.2.1 hinsWf.2]
    obtain ⟨m', hst, htot'⟩ := memStore_isSome_of_memTotal hmemSz htot
      (addr := Frame.get c.hi b hins.2.1 hs.hhi + disp)
      (val := AVM.frameGet a.frame v) (k := 8) (by omega)
    rw [hst]
    exact ⟨(fun h => by cases h), (fun _ he => by cases he; exact htot'),
      (fun _ _ he => by cases he)⟩
  | ld8x d b i disp m =>
    simp only [Instr.wf, Bool.and_eq_true, decide_eq_true_eq] at hinsWf
    dsimp only [Instr.sem, AVM.dstep]
    have hfit := hins.2.2.2 hs.hhi hins.2.1 hins.2.2.1
    rw [u64_toUSize_toNat_eq_of_64 h64] at hfit
    rw [hslot_eq b hins.2.1 hinsWf.1.2, hslot_eq i hins.2.2.1 hinsWf.2]
    have hml := memLoad_false_isSome_of_memTotal hmemSz htot
      (addr := Frame.get c.hi b hins.2.1 hs.hhi + (Frame.get c.hi i hins.2.2.1 hs.hhi <<< 3) + disp)
      (mask := m) (k := 8) (by omega)
    cases h : AVM.memLoad a.mem 8 false _ m with
    | none => rw [h] at hml; cases hml
    | some _ =>
      exact ⟨(fun h => by cases h), (fun _ he => by cases he; exact htot),
        (fun _ _ he => by cases he)⟩
  | st8x v b i disp =>
    simp only [Instr.wf, Bool.and_eq_true, decide_eq_true_eq] at hinsWf
    dsimp only [Instr.sem, AVM.dstep]
    have hfit := hins.2.2.2 hs.hhi hins.2.1 hins.2.2.1
    rw [u64_toUSize_toNat_eq_of_64 h64] at hfit
    rw [hslot_eq b hins.2.1 hinsWf.1.2, hslot_eq i hins.2.2.1 hinsWf.2]
    obtain ⟨m', hst, htot'⟩ := memStore_isSome_of_memTotal hmemSz htot
      (addr := Frame.get c.hi b hins.2.1 hs.hhi + (Frame.get c.hi i hins.2.2.1 hs.hhi <<< 3) + disp)
      (val := AVM.frameGet a.frame v) (k := 8) (by omega)
    rw [hst]
    exact ⟨(fun h => by cases h), (fun _ he => by cases he; exact htot'),
      (fun _ _ he => by cases he)⟩
  | ld4d d b disp m =>
    simp only [Instr.wf, Bool.and_eq_true, decide_eq_true_eq] at hinsWf
    dsimp only [Instr.sem, AVM.dstep]
    have hfit := hins.2.2 hs.hhi hins.2.1
    rw [u64_toUSize_toNat_eq_of_64 h64] at hfit
    rw [hslot_eq b hins.2.1 hinsWf.2]
    have hml := memLoad_false_isSome_of_memTotal hmemSz htot
      (addr := Frame.get c.hi b hins.2.1 hs.hhi + disp) (mask := m) (k := 4) (by omega)
    cases h : AVM.memLoad a.mem 4 false _ m with
    | none => rw [h] at hml; cases hml
    | some _ =>
      exact ⟨(fun h => by cases h), (fun _ he => by cases he; exact htot),
        (fun _ _ he => by cases he)⟩
  | st4d v b disp =>
    simp only [Instr.wf, Bool.and_eq_true, decide_eq_true_eq] at hinsWf
    dsimp only [Instr.sem, AVM.dstep]
    have hfit := hins.2.2 hs.hhi hins.2.1
    rw [u64_toUSize_toNat_eq_of_64 h64] at hfit
    rw [hslot_eq b hins.2.1 hinsWf.2]
    obtain ⟨m', hst, htot'⟩ := memStore_isSome_of_memTotal hmemSz htot
      (addr := Frame.get c.hi b hins.2.1 hs.hhi + disp)
      (val := AVM.frameGet a.frame v) (k := 4) (by omega)
    rw [hst]
    exact ⟨(fun h => by cases h), (fun _ he => by cases he; exact htot'),
      (fun _ _ he => by cases he)⟩
  | ld1d d b disp m =>
    simp only [Instr.wf, Bool.and_eq_true, decide_eq_true_eq] at hinsWf
    dsimp only [Instr.sem, AVM.dstep]
    have hfit := hins.2.2 hs.hhi hins.2.1
    rw [u64_toUSize_toNat_eq_of_64 h64] at hfit
    rw [hslot_eq b hins.2.1 hinsWf.2]
    have hml := memLoad_false_isSome_of_memTotal hmemSz htot
      (addr := Frame.get c.hi b hins.2.1 hs.hhi + disp) (mask := m) (k := 1) (by omega)
    cases h : AVM.memLoad a.mem 1 false _ m with
    | none => rw [h] at hml; cases hml
    | some _ =>
      exact ⟨(fun h => by cases h), (fun _ he => by cases he; exact htot),
        (fun _ _ he => by cases he)⟩
  | st1d v b disp =>
    simp only [Instr.wf, Bool.and_eq_true, decide_eq_true_eq] at hinsWf
    dsimp only [Instr.sem, AVM.dstep]
    have hfit := hins.2.2 hs.hhi hins.2.1
    rw [u64_toUSize_toNat_eq_of_64 h64] at hfit
    rw [hslot_eq b hins.2.1 hinsWf.2]
    obtain ⟨m', hst, htot'⟩ := memStore_isSome_of_memTotal hmemSz htot
      (addr := Frame.get c.hi b hins.2.1 hs.hhi + disp)
      (val := AVM.frameGet a.frame v) (k := 1) (by omega)
    rw [hst]
    exact ⟨(fun h => by cases h), (fun _ he => by cases he; exact htot'),
      (fun _ _ he => by cases he)⟩
  | jvge b i tgt | jvgt b i tgt =>
    simp only [Instr.wf, Bool.and_eq_true, decide_eq_true_eq] at hinsWf
    dsimp only [Instr.sem, AVM.dstep]
    have hfit := hins.2.2 hs.hhi hins.1 hins.2.1
    rw [u64_toUSize_toNat_eq_of_64 h64] at hfit
    rw [hslot_eq b hins.1 hinsWf.1.1, hslot_eq i hins.2.1 hinsWf.1.2]
    have hml := memLoad_false_isSome_of_memTotal hmemSz htot
      (addr := Frame.get c.hi b hins.1 hs.hhi + Frame.get c.hi i hins.2.1 hs.hhi)
      (mask := 0xff) (k := 1) (by omega)
    cases h : AVM.memLoad a.mem 1 false _ 0xff with
    | none => rw [h] at hml; cases hml
    | some _ =>
      exact ⟨(fun h => by cases h), (fun _ he => by cases he; exact htot),
        (fun _ _ he => by cases he)⟩
  | _ =>
    dsimp only [Instr.sem, AVM.dstep]
    exact ⟨(fun h => by cases h), (fun _ he => by cases he; exact htot),
      (fun _ _ he => by cases he)⟩

private theorem runSafeSlow_of_done {P : Prog} {s : VM.State} (hsh : VM.SafeHalts P s)
    {rs : List UInt64} {mem' : ByteArray}
    (hd : VM.stepSafe P s hsh.safeStep = .done rs mem') :
    VM.runSafeSlow P s.pc s.hi s.mem s.stk s.retCount hsh = (rs, mem') := by
  rcases s with ⟨pc, hi, mem0, stk, rc⟩
  conv => lhs; rw [VM.runSafeSlow]
  dsimp only
  split
  · next rs1 mem1 heq =>
    have e : VM.StepOut.done rs1 mem1 = .done rs mem' := heq.symm.trans hd
    cases e; rfl
  · next pc1 hi1 mem1 stk1 rc1 heq =>
    have e : VM.StepOut.next ⟨pc1, hi1, mem1, stk1, rc1⟩ = .done rs mem' := heq.symm.trans hd
    cases e

private theorem avm_run_of_safeHaltsIn {P : Prog} (h64 : System.Platform.numBits = 64)
    (hwf : Prog.wf P = true) :
    ∀ {n : Nat} {a : AVM.State} {c : VM.State} (hn : VM.SafeHaltsIn P n c),
      StateRel P a c → MemTotal c.mem.size a.mem →
      ∃ mFinal,
        let res := VM.runSafeSlow P c.pc c.hi c.mem c.stk c.retCount ⟨n, hn⟩
        AVM.run P (n + 1) a = .done res.1 mFinal ∧
        MemRefines res.2 mFinal ∧
        MemTotal c.mem.size mFinal ∧
        res.2.size = c.mem.size
  | 0, a, c, .zero hs hdone, hrel, htot => by
    obtain ⟨hnt, _, htotDone⟩ := avm_step_not_trap_of_safeStep h64 hwf hrel htot hs
    obtain ⟨hs', hmatch⟩ := stepSafe_sim hwf hrel hnt
    obtain ⟨rs, mem', hd⟩ := hdone
    have hd' : VM.stepSafe P c hs' = .done rs mem' := hd
    have hmsz : mem'.size = c.mem.size := by
      have h := VM.stepSafe_mem_size P c hs; rw [hd] at h; exact h
    rw [hd'] at hmatch
    cases hA : AVM.step P a with
    | trap => exact absurd hA hnt
    | next _ => rw [hA] at hmatch; exact False.elim hmatch
    | done rsA mA =>
      rw [hA] at hmatch
      have hrun := runSafeSlow_of_done ⟨0, .zero hs ⟨rs, mem', hd⟩⟩ hd
      refine ⟨mA, ?_, ?_, htotDone rsA mA hA, ?_⟩
      · rw [hrun, AVM.run, hA, hmatch.1]
      · rw [hrun]; exact hmatch.2
      · rw [hrun]; exact hmsz
  | n + 1, a, c, .succ hs hnext, hrel, htot => by
    obtain ⟨hnt, htotNext, htotDone⟩ := avm_step_not_trap_of_safeStep h64 hwf hrel htot hs
    obtain ⟨hs', hmatch⟩ := stepSafe_sim hwf hrel hnt
    cases hA : AVM.step P a with
    | trap => exact absurd hA hnt
    | done rsA mA =>
      rw [hA] at hmatch
      cases hC : VM.stepSafe P c hs' with
      | next _ => rw [hC] at hmatch; exact False.elim hmatch
      | done rs' mem' =>
        rw [hC] at hmatch
        have hmsz : mem'.size = c.mem.size := by
          have h := VM.stepSafe_mem_size P c hs'; rw [hC] at h; exact h
        have hrun := runSafeSlow_of_done ⟨n + 1, .succ hs hnext⟩ hC
        refine ⟨mA, ?_, ?_, htotDone rsA mA hA, ?_⟩
        · rw [hrun, AVM.run, hA, hmatch.1]
        · rw [hrun]; exact hmatch.2
        · rw [hrun]; exact hmsz
    | next a' =>
      rw [hA] at hmatch
      cases hC : VM.stepSafe P c hs' with
      | done _ _ => rw [hC] at hmatch; exact False.elim hmatch
      | next c' =>
        rw [hC] at hmatch
        have hmsz1 : c'.mem.size = c.mem.size := by
          have h := VM.stepSafe_mem_size P c hs'; rw [hC] at h; exact h
        have htot' : MemTotal c'.mem.size a'.mem := hmsz1 ▸ htotNext a' hA
        have hn' := hnext c' hC
        obtain ⟨mFinal, hrunA, hrefF, htotF, hszF⟩ :=
          avm_run_of_safeHaltsIn h64 hwf hn' hmatch htot'
        have hrunEq := runSafeSlow_next_eq ⟨n + 1, .succ hs hnext⟩ ⟨n, hn'⟩ hC
        refine ⟨mFinal, ?_, ?_, hmsz1 ▸ htotF, ?_⟩
        · rw [← hrunEq, AVM.run, hA]; exact hrunA
        · rw [← hrunEq]; exact hrefF
        · rw [← hrunEq]; exact hszF.trans hmsz1

private theorem vm_refines_halts_exact {P : Prog} (hwf : Prog.wf P = true) :
    ∀ {n : Nat} {a : AVM.State} {c : VM.State} {rs : List UInt64} {m' : Mem 64},
      StateRel P a c → AVM.run P (n + 1) a = .done rs m' →
      ∃ (m : Nat) (hm : VM.SafeHaltsIn P m c),
        m ≤ n ∧
        let res := VM.runSafeSlow P c.pc c.hi c.mem c.stk c.retCount ⟨m, hm⟩
        res.1 = rs ∧ MemRefines res.2 m' ∧ res.2.size = c.mem.size
  | 0, a, c, rs, m', hrel, hrun => by
    unfold AVM.run at hrun
    cases hstep : AVM.step P a with
    | trap => simp [hstep] at hrun
    | next a' => simp [hstep, AVM.run] at hrun
    | done rsA mA =>
      rw [hstep] at hrun; cases hrun
      obtain ⟨hs, hmatch⟩ := stepSafe_sim hwf hrel (by simp [hstep])
      rw [hstep] at hmatch
      cases hvm : VM.stepSafe P c hs with
      | next _ => simp [hvm] at hmatch
      | done rs' mem' =>
        simp only [hvm] at hmatch
        have hmsz : mem'.size = c.mem.size := by
          have h := VM.stepSafe_mem_size P c hs; rw [hvm] at h; exact h
        have h0 : VM.SafeHaltsIn P 0 c := .zero hs ⟨rs', mem', hvm⟩
        have hslow := runSafeSlow_of_done ⟨0, h0⟩ hvm
        refine ⟨0, h0, Nat.le_refl 0, ?_⟩
        dsimp only; rw [hslow]; exact ⟨hmatch.1, hmatch.2, hmsz⟩
  | n + 1, a, c, rs, m', hrel, hrun => by
    unfold AVM.run at hrun
    cases hstep : AVM.step P a with
    | trap => simp [hstep] at hrun
    | done rsA mA =>
      rw [hstep] at hrun; cases hrun
      obtain ⟨hs, hmatch⟩ := stepSafe_sim hwf hrel (by simp [hstep])
      rw [hstep] at hmatch
      cases hvm : VM.stepSafe P c hs with
      | next _ => simp [hvm] at hmatch
      | done rs' mem' =>
        simp only [hvm] at hmatch
        have hmsz : mem'.size = c.mem.size := by
          have h := VM.stepSafe_mem_size P c hs; rw [hvm] at h; exact h
        have h0 : VM.SafeHaltsIn P 0 c := .zero hs ⟨rs', mem', hvm⟩
        have hslow := runSafeSlow_of_done ⟨0, h0⟩ hvm
        refine ⟨0, h0, Nat.zero_le _, ?_⟩
        dsimp only; rw [hslow]; exact ⟨hmatch.1, hmatch.2, hmsz⟩
    | next a' =>
      rw [hstep] at hrun
      obtain ⟨hs, hmatch⟩ := stepSafe_sim hwf hrel (by simp [hstep])
      rw [hstep] at hmatch
      cases hvm : VM.stepSafe P c hs with
      | done _ _ => simp [hvm] at hmatch
      | next c' =>
        simp only [hvm] at hmatch
        have hmsz1 : c'.mem.size = c.mem.size := by
          have h := VM.stepSafe_mem_size P c hs; rw [hvm] at h; exact h
        obtain ⟨m, hm, hle, hres⟩ := vm_refines_halts_exact hwf hmatch hrun
        have hm1 : VM.SafeHaltsIn P (m + 1) c := .succ hs fun s' hs' => by
          have e : s' = c' := by cases hs'.symm.trans hvm; rfl
          subst e; exact hm
        have hslow := runSafeSlow_next_eq ⟨m + 1, hm1⟩ ⟨m, hm⟩ hvm
        refine ⟨m + 1, hm1, Nat.succ_le_succ hle, ?_⟩
        dsimp only at hres ⊢
        rw [← hslow]
        exact ⟨hres.1, hres.2.1, hres.2.2.trans hmsz1⟩

private theorem avm_run_done_mono {P : Prog} :
    ∀ {k n : Nat} {a : AVM.State} {rs : List UInt64} {m : Mem 64},
      k ≤ n → AVM.run P k a = .done rs m → AVM.run P n a = .done rs m
  | 0, _, _, _, _, _, h => by cases h
  | k + 1, n, a, rs, m, hle, h => by
    cases n with
    | zero => omega
    | succ n' =>
      unfold AVM.run at h ⊢
      cases hs : AVM.step P a with
      | trap => rw [hs] at h; cases h
      | done _ _ => rw [hs] at h; exact h
      | next a' => rw [hs] at h; exact avm_run_done_mono (by omega) h

/-! ## 4. Helper Extraction Lemmas & `stepPackLimb_sound` -/

private theorem rangeAll_get {base cnt : Nat} {p : Nat → Bool}
    (h : rangeAll base cnt p = true) {j : Nat} (hge : base ≤ j) (hlt : j < base + cnt) :
    p j = true := by
  induction cnt generalizing base with
  | zero => omega
  | succ k ih =>
    simp only [rangeAll, Bool.and_eq_true] at h
    by_cases heq : j = base
    · subst heq; exact h.1
    · exact ih h.2 (by omega) (by omega)

public theorem checkFnEntryUnique_eq {P : Prog} {fnIdx idx pc : Nat}
    (huniq : checkFnEntryUnique P fnIdx pc = true) (hidx : idx < P.fns.size)
    (hge : P.fns[idx].entry.toNat ≤ pc)
    (hlt : pc < P.fns[idx].entry.toNat + P.fns[idx].codeLen.toNat) :
    idx = fnIdx := by
  have hj := rangeAll_get huniq (Nat.zero_le idx) (by omega)
  by_cases heq : idx = fnIdx
  · exact heq
  · have hne : (idx == fnIdx) = false := beq_false_of_ne heq
    rw [hne, Array.getElem?_eq_getElem hidx] at hj
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_eq_true', Bool.and_eq_false_iff,
      decide_eq_false_iff_not] at hj
    omega

private theorem limbDescSlotsInBounds_of_live {ns : Nat} {row : Array Bool} {desc : LimbKernelDesc}
    (hsz : row.size = ns) (hlive : limbDescSlotsLive row desc = true) :
    LimbDescSlotsInBounds ns desc := by
  have hlt : ∀ u : Nat, row.getD u false = true → u < ns := fun u hu => by
    rcases Nat.lt_or_ge u ns with h | hge
    · exact h
    · exfalso; simp [Array.getD, show ¬u < row.size by omega] at hu
  have hsrc : ∀ src : LimbSrc, limbSrcSlotsLive row src = true → LimbSrcInBounds ns src := by
    intro src hs
    cases src with
    | zero => trivial
    | uncond p => exact hlt p.toNat hs
    | cond p l =>
      simp only [limbSrcSlotsLive, Bool.and_eq_true] at hs
      exact ⟨hlt p.toNat hs.1, hlt l.toNat hs.2⟩
  simp only [limbDescSlotsLive, Bool.and_eq_true] at hlive
  rcases hlive with ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩
  exact ⟨hlt _ h1, hlt _ h2, hlt _ h3, hlt _ h4, hsrc _ h5, hsrc _ h6⟩

private theorem limbExitLiveSubHdr_sound {ns : Nat} {hdrRow exitRow : Array Bool}
    {desc : LimbKernelDesc} (h : limbExitLiveSubHdr ns hdrRow exitRow desc = true) :
    ∀ u, u < ns → exitRow.getD u false = true →
      u ≠ desc.sIdx.toNat → u ≠ desc.sCarry.toNat → hdrRow.getD u false = true := by
  intro u hu hex hni hnc
  have hall := (allBelow_iff ns _).mp h u hu
  simp only [hex, Bool.not_true, Bool.false_or, Bool.or_eq_true, beq_iff_eq] at hall
  rcases hall with (rfl | rfl) | hhdr
  · exact absurd rfl hni
  · exact absurd rfl hnc
  · exact hhdr

private theorem checkLimbDescInFn_sound {P : Prog} {fn : FnInfo} {desc : LimbKernelDesc}
    (h : checkLimbDescInFn P fn desc = true) :
    let slice := extractSlice P.code fn
    let liveIn := (computeLiveHintsBits P.fns fn slice).map (bitsToRow fn.numSlots.toNat)
    checkFnLive P.fns fn slice liveIn = true ∧
    checkLimbKernelAt P.fns fn slice liveIn desc.headerOff = some desc ∧
    limbDescSlotsLive (liveIn.getD desc.headerOff #[]) desc = true := by
  unfold checkLimbDescInFn at h
  dsimp only at h
  split at h
  · cases h
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨h.1.1, h.1.2, h.2⟩

public theorem array_uget_congr_arr {α : Type} {a b : Array α} (h : a = b)
    (i : USize) (j : Nat) (hij : i.toNat = j) (hi : i.toNat < a.size) (hj : j < b.size) :
    a.uget i hi = b[j]'hj := by
  subst h; subst hij; rfl

private theorem execLimbKernelAVM_pc {desc : LimbKernelDesc} {fnEntry : Nat}
    {s sExec : AVM.State} (hexec : execLimbKernelAVM desc fnEntry s = some sExec) :
    sExec.pc = fnEntry + desc.exitOff := by
  unfold execLimbKernelAVM at hexec
  by_cases hrot : desc.isRotated = true
  · simp only [hrot, ↓reduceIte] at hexec
    cases hs : stepCarryMem64 desc.op desc.srcA desc.srcB desc.sOut s.frame
        (AVM.frameGet s.frame desc.sIdx) (AVM.frameGet s.frame desc.sCarry) s.mem with
    | none => simp [hs] at hexec
    | some p =>
      simp only [hs] at hexec
      by_cases hlt1 : AVM.frameGet s.frame desc.sIdx + 1 < AVM.frameGet s.frame desc.sLim
      · simp only [hlt1, ↓reduceIte] at hexec
        cases hl : carryLoopMem64 desc.op desc.srcA desc.srcB desc.sOut s.frame
            (AVM.frameGet s.frame desc.sLim) ((AVM.frameGet s.frame desc.sLim).toNat -
              (AVM.frameGet s.frame desc.sIdx + 1).toNat)
            (AVM.frameGet s.frame desc.sIdx + 1) p.1 p.2 with
        | none => rw [hl] at hexec; cases hexec
        | some _ => rw [hl] at hexec; cases hexec; rfl
      · simp only [hlt1, ↓reduceIte] at hexec; cases hexec; rfl
  · have hrotF : desc.isRotated = false := Bool.eq_false_iff.mpr hrot
    simp only [hrotF, Bool.false_eq_true, ↓reduceIte] at hexec
    by_cases hlt : AVM.frameGet s.frame desc.sIdx < AVM.frameGet s.frame desc.sLim
    · simp only [hlt, ↓reduceIte] at hexec
      cases hl : carryLoopMem64 desc.op desc.srcA desc.srcB desc.sOut s.frame
          (AVM.frameGet s.frame desc.sLim)
          ((AVM.frameGet s.frame desc.sLim).toNat - (AVM.frameGet s.frame desc.sIdx).toNat)
          (AVM.frameGet s.frame desc.sIdx) (AVM.frameGet s.frame desc.sCarry) s.mem with
      | none => rw [hl] at hexec; cases hexec
      | some _ => rw [hl] at hexec; cases hexec; rfl
    · simp only [hlt, ↓reduceIte] at hexec; cases hexec; rfl

public theorem frameLiveAgree_of_frameRel_liveRel {ns : UInt16} {row : Array Bool}
    {af : List UInt64} {hiA hiB : ByteArray}
    (hfr : FrameRel ns af hiA) (hlr : FrameLiveRel ns row af hiB) :
    FrameLiveAgree ns row hiA hiB :=
  ⟨hlr.2.1, hfr.2.1, hfr.2.2.1, hlr.2.2.1, hlr.2.2.2.1,
    fun _ hs hlive hA hB hszA hszB =>
      (hlr.get hs hlive hB hszB).trans (hfr.get hs hA hszA).symm⟩

/-- Generic AVM-to-`PackStepSpec` lifting combinator for dirty-frame 64-bit macro-op kernels
(`LimbAddKernel`, `ScanKernel`, etc.), reusing `avm_run_of_safeHaltsIn` and
`vm_refines_halts_exact`. -/
public theorem packStepSpec_of_avm_liveRel {P : Prog} {pp : PackedProg}
    (hchk : checkPacked P pp = true) {pcByte : USize} {hi mem hi' mem' : ByteArray}
    {bank : CallBank} (hp : PackHaltsByte P pcByte hi mem bank)
    (hdir : bank.dirtyOk = true) (h64 : System.Platform.numBits = 64)
    (hwf : P.wf = true) {fnIdx headerOff exitOff : Nat} (hfn : fnIdx < P.fns.size)
    (hpcHdr : (pcByte >>> 3).toNat = P.fns[fnIdx].entry.toNat + headerOff)
    (hexitLtFn : exitOff < P.fns[fnIdx].codeLen.toNat)
    (hexitLtCode : P.fns[fnIdx].entry.toNat + exitOff < P.code.size)
    (huniqHdr : checkFnEntryUnique P fnIdx (pcByte >>> 3).toNat = true)
    (hmemSz' : mem'.size = mem.size)
    (hstep : ∀ (a0 : AVM.State),
      a0.pc = P.fns[fnIdx].entry.toNat + headerOff →
      FrameLiveRel P.fns[fnIdx].numSlots (fnLiveRow P fnIdx headerOff) a0.frame hi →
      MemRefines mem a0.mem →
      MemTotal mem.size a0.mem →
      ∃ k a', 0 < k ∧ (∀ r, AVM.run P (k + r) a0 = AVM.run P r a') ∧
        a'.pc = P.fns[fnIdx].entry.toNat + exitOff ∧
        a'.stk = a0.stk ∧ a'.retCount = a0.retCount ∧
        MemRefines mem' a'.mem ∧
        FrameLiveRel P.fns[fnIdx].numSlots (fnLiveRow P fnIdx exitOff) a'.frame hi') :
    PackStepSpec P pcByte hi mem bank
      (.next ((UInt32.ofNat (P.fns[fnIdx].entry.toNat + exitOff)).toUSize <<< 3)
        hi' mem' bank) := by
  have hm := (checkPacked_sound hchk).1
  have hs := packHaltsByte_bankSafe hm hp
  intro pc n s hpcEq hn hsr
  have hpcSame : pc = pcByte >>> 3 := by
    rw [hpcEq, pack_pcByte_shr3 hm (packHaltsAt_bankHalts ⟨s, hn, hsr⟩).bankSafe.hpc]
  subst hpcSame
  unfold PackStateRel at hsr
  simp only [hdir, ↓reduceIte] at hsr
  obtain ⟨hg, hlive⟩ := hsr
  rcases hlive with ⟨hpcS, hmemS, hrcS, hbankOk, hstkLive, idx, hidx, hgeI, hltI, hfnRc, hag⟩
  dsimp only at hpcS hmemS hrcS hbankOk hstkLive hag
  have hidxEq : idx = fnIdx :=
    checkFnEntryUnique_eq huniqHdr hidx (by rw [hpcS]; exact hgeI) (by rw [hpcS]; exact hltI)
  subst idx
  have hpcNat : s.pc.toNat = P.fns[fnIdx].entry.toNat + headerOff := by
    rw [← hpcS]; exact hpcHdr
  have hoffHdr : s.pc.toNat - P.fns[fnIdx].entry.toNat = headerOff := by omega
  rw [hoffHdr] at hag
  obtain ⟨astk, hstkRel⟩ := stackOfLive_exists hstkLive
  let a0 : AVM.State :=
    { pc := s.pc.toNat
      frame := frameOfHi P.fns[fnIdx].numSlots s.hi hag.2.1 hag.hiA_lt
      retCount := s.retCount.toNat
      mem := s.mem.data.toList.At 0#64
      stk := astk }
  have hfr0 : FrameRel P.fns[fnIdx].numSlots a0.frame s.hi :=
    frameOfHi_rel P.fns[fnIdx].numSlots s.hi hag.2.1 hag.hiA_lt
  have href0 : MemRefines s.mem a0.mem := memRefines_at0 s.mem (hmemS ▸ hs.hmem)
  have htot0 : MemTotal s.mem.size a0.mem := memTotal_at0 s.mem (hmemS ▸ hs.hmem)
  have hsr0 : StateRel P a0 s :=
    ⟨hg.2.1, rfl, hmemS ▸ hs.hmem, href0, rfl,
      ⟨P.fns[fnIdx], Array.getElem_mem_toList hfn, hfr0, hgeI, hltI,
        by dsimp only [a0]; rw [hfnRc]⟩, hstkRel⟩
  have hflr0 : FrameLiveRel P.fns[fnIdx].numSlots (fnLiveRow P fnIdx headerOff) a0.frame hi :=
    FrameLiveRel.of_frameRel_agree hfr0 hag
  obtain ⟨mFinal, hrunA0, hrefFinal, htotFinal, hszFinal⟩ :=
    avm_run_of_safeHaltsIn h64 hwf hn hsr0 htot0
  obtain ⟨k, a', hkPos, hrunK, hpcA', hstkA', hrcA', hrefA', hflrA'⟩ :=
    hstep a0 hpcNat hflr0 (by rw [hmemS]; exact href0) (by rw [hmemS]; exact htot0)
  have hkLe : k ≤ n := by
    rcases Nat.lt_or_ge n k with hgt | hle
    · exfalso
      have hdoneK := avm_run_done_mono (by omega : n + 1 ≤ k) hrunA0
      have h0 := hrunK 0
      rw [Nat.add_zero] at h0
      rw [h0] at hdoneK
      cases hdoneK
    · exact hle
  let mRem := n - k
  have hmRemLt : mRem < n := by omega
  have hrunA' : AVM.run P (mRem + 1) a' =
      .done (VM.runSafeSlow P s.pc s.hi s.mem s.stk s.retCount ⟨n, hn⟩).1 mFinal := by
    have hkm : k + (mRem + 1) = n + 1 := by omega
    rw [← hrunK (mRem + 1), hkm]
    exact hrunA0
  let pcExit : USize := (UInt32.ofNat (P.fns[fnIdx].entry.toNat + exitOff)).toUSize
  have hpcExitToNat : pcExit.toNat = P.fns[fnIdx].entry.toNat + exitOff := by
    have hcodeLt := hg.code_lt
    dsimp only [pcExit]
    rw [UInt32.toNat_toUSize, UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  obtain ⟨hiS', hfrS'⟩ := hiOfFrame_exists P.fns[fnIdx].numSlots a'.frame hflrA'.1
  let s' : VM.State := ⟨pcExit, hiS', mem', s.stk, s.retCount⟩
  have hmemSzS : mem'.size = s.mem.size := hmemSz'.trans (congrArg ByteArray.size hmemS)
  have hsrS' : StateRel P a' s' :=
    ⟨hg.2.1, hpcA'.trans hpcExitToNat.symm, by rw [hmemSzS]; exact hmemS ▸ hs.hmem,
      hrefA', hrcA',
      ⟨P.fns[fnIdx], Array.getElem_mem_toList hfn, hfrS', by omega,
        by rw [hpcA']; exact Nat.add_lt_add_left hexitLtFn _,
        by rw [hrcA']; dsimp only [a0]; rw [hfnRc]⟩,
      by rw [hstkA', hrcA']; exact hstkRel⟩
  obtain ⟨m, hm', hmLe, hres1, hresRef, hresSz⟩ := vm_refines_halts_exact hwf hsrS' hrunA'
  have hres2 : (VM.runSafeSlow P s'.pc s'.hi s'.mem s'.stk s'.retCount ⟨m, hm'⟩).2 =
      (VM.runSafeSlow P s.pc s.hi s.mem s.stk s.retCount ⟨n, hn⟩).2 :=
    mem_eq_of_refines_total (hmemS ▸ hs.hmem) htotFinal hresRef hrefFinal
      (hresSz.trans hmemSzS) hszFinal
  have hslowEq : VM.runSafeSlow P s'.pc s'.hi s'.mem s'.stk s'.retCount ⟨m, hm'⟩ =
      VM.runSafeSlow P s.pc s.hi s.mem s.stk s.retCount ⟨n, hn⟩ :=
    Prod.ext hres1 hres2
  have hliveS' : LiveStateRel P s' ⟨pcExit, hi', mem', bank⟩ :=
    ⟨rfl, rfl, hrcS, hbankOk, hstkLive, fnIdx, hfn,
      by dsimp only [s']; omega,
      by dsimp only [s']; rw [hpcExitToNat]; exact Nat.add_lt_add_left hexitLtFn _,
      hfnRc,
      by
        dsimp only [s']
        have hoffEx : pcExit.toNat - P.fns[fnIdx].entry.toNat = exitOff := by omega
        rw [hoffEx]
        exact frameLiveAgree_of_frameRel_liveRel hfrS' hflrA'⟩
  have hpackS' : PackStateRel P s' ⟨pcExit, hi', mem', bank⟩ := by
    unfold PackStateRel; simp only [hdir, ↓reduceIte]; exact ⟨hg, hliveS'⟩
  exact ⟨pcExit, m, s', hm', pack_pc_shl3_u pcExit, by omega, hpackS', hmemSz', hslowEq⟩

/-- Soundness of `stepPackLimb` (`opcode 128`) under `PackStepSpec` (`<= std3`). -/
public theorem stepPackLimb_sound (P : Prog) (pp : PackedProg)
    (hchk : checkPacked P pp = true) (env : PackEnv)
    (henv : env = ⟨pp.fns, pp.consts, pp.cold, pp.limbs, pp.stdKernels⟩)
    (w : ByteArray) (hw : w = pp.words)
    (pcByte : USize) (hi mem : ByteArray) (bank : CallBank)
    (hp : PackHaltsByte P pcByte hi mem bank)
    (hf : pcByte.toNat + 8 ≤ w.size)
    (hOp : pb0 w hf = limbOpcode) :
    PackStepSpec P pcByte hi mem bank
      (stepPackLimb P pp hchk env henv w hw pcByte hi mem bank hp hf hOp) := by
  have hm := (checkPacked_sound hchk).1
  have hz : w.size < packWordsLimit := hw ▸ checkMeta_words_lt hm
  have hpcB : pcByte = (pcByte >>> 3) * 8 := packHaltsByte_pcByte hm hp
  have hs := packHaltsByte_bankSafe hm hp
  have hfns : env.fns = P.fns := henv ▸ checkMeta_fns_eq hm
  have hcoldSpec : ∀ (hfns' : env.fns = P.fns) (hmem' : mem.size < USize.size)
      (hhi' : hi.size < USize.size) (hbank' : CallBankOk bank)
      (hidx' : (pimm w pcByte hf hz).toNat < env.cold.size)
      (hsafe' : VM.InstrSafe P ⟨pcByte >>> 3, hi, mem, bank.toStack, bank.retCount⟩
        (env.cold[(pimm w pcByte hf hz).toNat]'hidx')),
      PackStepSpec P pcByte hi mem bank
        (stepPackCold P env hfns' (pcByte >>> 3) hi mem bank hmem' hhi' hbank'
          (pimm w pcByte hf hz) hidx' hsafe') := by
    intro hfns' hmem' hhi' hbank' hidx' hsafe'
    refine PackStepSpec.of_packedStepRel fun pc hpcEq hc => ?_
    have hpcSame : pc = pcByte >>> 3 := by rw [hpcEq, pack_pcByte_shr3 hm hc.hpc]
    subst hpcSame
    have hdec : decodeWord w env.consts env.cold pcByte hf hz =
        some (P.code.uget (pcByte >>> 3) hc.hpc) := by
      subst henv; exact decodeBase_of_op_byte hchk hw hc.hpc hpcB hf hOp rfl
    exact ⟨stepBank P ⟨pcByte >>> 3, hi, mem, bank⟩ hc,
      stepPackCold_eq_bankOutToByte hfns' hc hidx' (decodeWord_limb_ins hOp hdec) _,
      PackedStepRel.one hc _ rfl⟩
  unfold stepPackLimb
  dsimp only
  split
  · next hcond =>
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
    obtain ⟨hdir, h64⟩ := hcond
    have hf' : ((pcByte >>> 3) * 8).toNat + 8 ≤ pp.words.size := by rw [← hw, ← hpcB]; exact hf
    have hOp' : @pb0 pp.words ((pcByte >>> 3) * 8) hf' = limbOpcode := by
      subst hw; exact (pb0_off_eq hpcB.symm hf' hf).trans hOp
    have hlim := checkPacked_limb_sound hchk hs.hpc hOp'
    let lIdxU := (pb1 w pcByte hf hz).toUSize
    let fIdxU := (pfn23 w pcByte hf hz).toUSize
    have hlIdxEq : lIdxU.toNat =
        (pb1 pp.words ((pcByte >>> 3) * 8) hf' (checkMeta_words_lt hm)).toNat := by
      subst hw
      simp only [lIdxU, UInt8.toNat_toUSize, pb1_off_eq hpcB hf hf' (checkMeta_words_lt hm)]
    have hfIdxEq : fIdxU.toNat =
        (pfn23 pp.words ((pcByte >>> 3) * 8) hf' (checkMeta_words_lt hm)).toNat := by
      subst hw
      simp only [fIdxU, UInt16.toNat_toUSize, pfn23_off_eq hpcB hf hf' (checkMeta_words_lt hm)]
    obtain ⟨_, hwf, _, hl, hfn, hpcHdr, hexitLtFn, hexitLtCode, huniqHdr, huniqExit, hsubHdr,
      hdescOk⟩ := hlim
    let desc := env.limbs.uget lIdxU (by subst henv; rw [hlIdxEq]; exact hl)
    let fn := env.fns.uget fIdxU (by rw [hfns, hfIdxEq]; exact hfn)
    have hdescEq : desc =
        pp.limbs[(pb1 pp.words ((pcByte >>> 3) * 8) hf' (checkMeta_words_lt hm)).toNat]'hl := by
      subst henv; simp only [desc, Array.uget, hlIdxEq]
    have hfnEq : fn =
        P.fns[(pfn23 pp.words ((pcByte >>> 3) * 8) hf' (checkMeta_words_lt hm)).toNat]'hfn :=
      array_uget_congr_arr hfns fIdxU _ hfIdxEq _ hfn
    split
    · next _ hi' mem' hrunHiLin =>
      have hrunHi : execLimbKernelHi desc hi mem hs.hhi = some (hi', mem') :=
        execLimbKernelHiLin_ok_eq hrunHiLin
      intro pc n s hpcEq hn hsr
      have hpcSame : pc = pcByte >>> 3 := by
        rw [hpcEq, pack_pcByte_shr3 hm (packHaltsAt_bankHalts ⟨s, hn, hsr⟩).bankSafe.hpc]
      subst hpcSame
      unfold PackStateRel at hsr
      simp only [hdir, ↓reduceIte] at hsr
      obtain ⟨hg, hlive⟩ := hsr
      rcases hlive with ⟨hpcS, hmemS, hrcS, hbankOk, hstkLive, idx, hidx, hgeI, hltI, hfnRc, hag⟩
      have hidxEq : idx = (pfn23 pp.words ((pcByte >>> 3) * 8) hf' (checkMeta_words_lt hm)).toNat :=
        checkFnEntryUnique_eq huniqHdr hidx (hpcS ▸ hgeI) (hpcS ▸ hltI)
      subst hidxEq
      let fnIdx := (pfn23 pp.words ((pcByte >>> 3) * 8) hf' (checkMeta_words_lt hm)).toNat
      have hpcNat : s.pc.toNat = P.fns[fnIdx].entry.toNat + desc.headerOff := by
        rw [← hpcS, hdescEq]; exact hpcHdr
      have hoffHdr : s.pc.toNat - P.fns[fnIdx].entry.toNat = desc.headerOff := by omega
      rw [hoffHdr] at hag
      obtain ⟨_, hcheckKern, hslotsLive⟩ := checkLimbDescInFn_sound hdescOk
      rw [← hdescEq] at hcheckKern hslotsLive hsubHdr hexitLtFn hexitLtCode huniqExit
      have hliveTabEq : fnLiveTable P fnIdx =
          (computeLiveHintsBits P.fns P.fns[fnIdx] (extractSlice P.code P.fns[fnIdx])).map
            (bitsToRow P.fns[fnIdx].numSlots.toNat) := by
        unfold fnLiveTable; rw [Array.getElem?_eq_getElem hfn]
      have hhdrLtFn : desc.headerOff < P.fns[fnIdx].codeLen.toNat := by
        have : P.fns[fnIdx].entry.toNat + desc.headerOff <
            P.fns[fnIdx].entry.toNat + P.fns[fnIdx].codeLen.toNat := hpcNat ▸ hltI
        omega
      have hhdrRowSz : (fnLiveRow P fnIdx desc.headerOff).size = P.fns[fnIdx].numSlots.toNat :=
        hg.row_sz hfn hhdrLtFn
      have hexitRowSz : (fnLiveRow P fnIdx desc.exitOff).size = P.fns[fnIdx].numSlots.toNat :=
        hg.row_sz hfn hexitLtFn
      have hbounds : LimbDescSlotsInBounds P.fns[fnIdx].numSlots.toNat desc :=
        limbDescSlotsInBounds_of_live hhdrRowSz (by simpa [fnLiveRow, hliveTabEq] using hslotsLive)
      have hprop := limbExitLiveSubHdr_sound hsubHdr
      -- Build abstract state `a0` from `s`
      obtain ⟨astk, hstkRel⟩ := stackOfLive_exists hstkLive
      let a0 : AVM.State :=
        { pc := s.pc.toNat
          frame := frameOfHi P.fns[fnIdx].numSlots s.hi hag.2.1 hag.hiA_lt
          retCount := s.retCount.toNat
          mem := s.mem.data.toList.At 0#64
          stk := astk }
      have hfr0 : FrameRel P.fns[fnIdx].numSlots a0.frame s.hi :=
        frameOfHi_rel P.fns[fnIdx].numSlots s.hi hag.2.1 hag.hiA_lt
      have href0 : MemRefines s.mem a0.mem := memRefines_at0 s.mem (hmemS ▸ hs.hmem)
      have htot0 : MemTotal s.mem.size a0.mem := memTotal_at0 s.mem (hmemS ▸ hs.hmem)
      have hsr0 : StateRel P a0 s :=
        ⟨hg.2.1, rfl, hmemS ▸ hs.hmem, href0, rfl,
          ⟨P.fns[fnIdx], Array.getElem_mem_toList hfn, hfr0, hgeI, hltI,
            by dsimp only [a0]; rw [hfnRc]⟩, hstkRel⟩
      have hflr0 : FrameLiveRel P.fns[fnIdx].numSlots (fnLiveRow P fnIdx desc.headerOff)
          a0.frame hi :=
        FrameLiveRel.of_frameRel_agree hfr0 hag
      -- Run `a0` to completion matching `VM.runSafeSlow P s`
      obtain ⟨mFinal, hrunA0, hrefFinal, htotFinal, hszFinal⟩ :=
        avm_run_of_safeHaltsIn h64 hwf hn hsr0 htot0
      -- Apply `execLimbKernelHi_refines_frame` + totality + `limbKernel_hi_avm_equiv`
      have hrunHi' : execLimbKernelHi desc hi s.mem hs.hhi = some (hi', mem') := hmemS.symm ▸ hrunHi
      obtain ⟨f', hframe, _, _⟩ := execLimbKernelHi_refines_frame hs.hhi hflr0 hbounds
        (by simpa [fnLiveRow, hliveTabEq] using hslotsLive) hexitRowSz
        (by simpa [fnLiveRow, hliveTabEq] using hprop) hrunHi'
      obtain ⟨sExec, hexec, _⟩ :=
        execLimbKernelFrame_imp_execAVM_some (hmemS ▸ hs.hmem) htot0
          (fnEntry := P.fns[fnIdx].entry.toNat) hframe
      obtain ⟨k, a', hkPos, hrunK, hpcA', hstkA', hrcA', hrefA', hmemSz', hhiSz', hflrA'⟩ :=
        limbKernel_hi_avm_equiv hwf (Array.getElem_mem_toList hfn) rfl hcheckKern hpcNat hs.hhi
          (by simpa [fnLiveRow, hliveTabEq] using hflr0) hbounds hslotsLive
          (by simpa [fnLiveRow, hliveTabEq] using hexitRowSz) hprop href0 hrunHi' hexec
      -- Step count bound: `k ≤ n`
      have hkLe : k ≤ n := by
        rcases Nat.lt_or_ge n k with hgt | hle
        · exfalso
          have hdoneK := avm_run_done_mono (by omega : n + 1 ≤ k) hrunA0
          have h0 := hrunK 0
          rw [Nat.add_zero] at h0
          rw [h0] at hdoneK
          cases hdoneK
        · exact hle
      let mRem := n - k
      have hmRemLt : mRem < n := by omega
      have hrunA' : AVM.run P (mRem + 1) a' =
          .done (VM.runSafeSlow P s.pc s.hi s.mem s.stk s.retCount ⟨n, hn⟩).1 mFinal := by
        have hkm : k + (mRem + 1) = n + 1 := by omega
        rw [← hrunK (mRem + 1), hkm]
        exact hrunA0
      -- Materialize `s'` from `a'`
      have hpcExitU32 : (UInt32.ofNat (P.fns[fnIdx].entry.toNat + desc.exitOff)).toUSize.toNat =
          P.fns[fnIdx].entry.toNat + desc.exitOff := by
        have hcodeLt := hg.code_lt
        have hexitLtCode' : P.fns[fnIdx].entry.toNat + desc.exitOff < P.code.size := hexitLtCode
        rw [UInt32.toNat_toUSize, UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      have hpcExitEq : a'.pc = P.fns[fnIdx].entry.toNat + desc.exitOff :=
        hpcA'.trans (execLimbKernelAVM_pc hexec)
      obtain ⟨hiS', hfrS'⟩ := hiOfFrame_exists P.fns[fnIdx].numSlots a'.frame hflrA'.1
      let pcExit : USize := (UInt32.ofNat (fn.entry.toNat + desc.exitOff)).toUSize
      have hpcExitToNat : pcExit.toNat = P.fns[fnIdx].entry.toNat + desc.exitOff := by
        dsimp only [pcExit]; rw [hfnEq]; exact hpcExitU32
      let s' : VM.State := ⟨pcExit, hiS', mem', s.stk, s.retCount⟩
      have hsrS' : StateRel P a' s' :=
        ⟨hg.2.1, hpcExitEq.trans hpcExitToNat.symm, by rw [hmemSz']; exact hmemS ▸ hs.hmem,
          hrefA', hrcA',
          ⟨P.fns[fnIdx], Array.getElem_mem_toList hfn, hfrS', by omega,
            by rw [hpcExitEq]; exact Nat.add_lt_add_left hexitLtFn _,
            by rw [hrcA']; dsimp only [a0]; rw [hfnRc]⟩,
          by rw [hstkA', hrcA']; exact hstkRel⟩
      obtain ⟨m, hm', hmLe, hres1, hresRef, hresSz⟩ := vm_refines_halts_exact hwf hsrS' hrunA'
      have hres2 : (VM.runSafeSlow P s'.pc s'.hi s'.mem s'.stk s'.retCount ⟨m, hm'⟩).2 =
          (VM.runSafeSlow P s.pc s.hi s.mem s.stk s.retCount ⟨n, hn⟩).2 :=
        mem_eq_of_refines_total (hmemS ▸ hs.hmem) htotFinal hresRef hrefFinal
          (hresSz.trans hmemSz') hszFinal
      have hslowEq : VM.runSafeSlow P s'.pc s'.hi s'.mem s'.stk s'.retCount ⟨m, hm'⟩ =
          VM.runSafeSlow P s.pc s.hi s.mem s.stk s.retCount ⟨n, hn⟩ :=
        Prod.ext hres1 hres2
      have hliveS' : LiveStateRel P s' ⟨pcExit, hi', mem', bank⟩ :=
        ⟨rfl, rfl, hrcS, hbankOk, hstkLive, fnIdx, hfn,
          by dsimp only [s']; omega,
          by dsimp only [s']; rw [hpcExitToNat]; exact Nat.add_lt_add_left hexitLtFn _,
          hfnRc,
          by
            dsimp only [s']
            have hoffEx : pcExit.toNat - P.fns[fnIdx].entry.toNat = desc.exitOff := by omega
            rw [hoffEx]
            exact frameLiveAgree_of_frameRel_liveRel hfrS'
              (by simpa [fnLiveRow, hliveTabEq] using hflrA')⟩
      have hpackS' : PackStateRel P s' ⟨pcExit, hi', mem', bank⟩ := by
        unfold PackStateRel; simp only [hdir, ↓reduceIte]; exact ⟨hg, hliveS'⟩
      refine ⟨pcExit, m, s', hm', pack_pc_shl3_u pcExit, by omega, hpackS',
        hmemSz'.trans (congrArg ByteArray.size hmemS).symm, hslowEq⟩
    · next hi' mem' hrunHiLin =>
      obtain ⟨rfl, rfl⟩ := execLimbKernelHiLin_fallback_eq hrunHiLin
      exact hcoldSpec _ _ _ _ _ _
  · next _ => exact hcoldSpec _ _ _ _ _ _

end LeanQbe.T.FastInterp
