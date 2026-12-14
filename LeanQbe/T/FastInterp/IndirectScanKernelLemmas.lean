/-
Copyright (c) 2026 LeanQbe contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import LeanQbe.T.FastInterp.IndirectScanKernel
public import LeanQbe.T.FastInterp.KernelProofBase
import LeanQbe.T.FastInterp.ScanKernelDecLemmas
import LeanQbe.T.FastInterp.IndirectScanKernelBaseLemmas
import LeanQbe.T.FastInterp.IndirectScanKernelExtLemmas
import LeanQbe.T.FastInterp.ScanKernelLemmas
/-! # Soundness & Concrete Equivalence for `IndirectScanKernel` (`subop = 6`) -/
namespace LeanQbe.T.FastInterp
open LeanQbe.T
set_option autoImplicit false
set_option genSizeOf false
set_option genSizeOfSpec false
set_option genInjectivity false
/-! ## 6. Mode D (`link32_u8_skip`) Soundness -/
private theorem indDist_ne {L : List Slot} (h : indSlotsAllDistinct L = true) {a b : Slot}
    (i j : Nat) (ha : L[i]? = some a := by rfl) (hb : L[j]? = some b := by rfl)
    (hne : (i != j) = true := by rfl) : a ≠ b := by
  have hi : i < L.length := by
    by_cases hlt : i < L.length; exact hlt
    rw [List.getElem?_eq_none (Nat.le_of_not_lt hlt)] at ha; cases ha
  have hj : j < L.length := by
    by_cases hlt : j < L.length; exact hlt
    rw [List.getElem?_eq_none (Nat.le_of_not_lt hlt)] at hb; cases hb
  rw [List.getElem?_eq_getElem hi] at ha; rw [List.getElem?_eq_getElem hj] at hb
  exact Option.some.inj ha ▸ Option.some.inj hb ▸ indSlotsAllDistinct_ne h hi hj (bne_iff_ne.mp hne)
private theorem indNotIn_ne {s : Slot} {L : List Slot} (h : indSlotNotIn s L = true)
    {t : Slot} (i : Nat) (ht : L[i]? = some t := by rfl) : s ≠ t := by
  induction L generalizing i with
  | nil => cases ht
  | cons x xs ih =>
    obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp h
    cases i with | zero => cases ht; exact (bne_iff_ne.mp h1).symm | succ j => exact ih h2 j ht
private theorem indSlotNotIn_take {s : Slot} : ∀ {L : List Slot} (k : Nat),
    indSlotNotIn s L = true → indSlotNotIn s (L.take k) = true
  | [], k, _ => by cases k <;> rfl
  | _ :: _, 0, _ => rfl
  | _ :: _, k + 1, h =>
    let ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp h
    (Bool.and_eq_true _ _).mpr ⟨h1, indSlotNotIn_take k h2⟩
private theorem indSlotsAllDistinct_take : ∀ {L : List Slot} (k : Nat),
    indSlotsAllDistinct L = true → indSlotsAllDistinct (L.take k) = true
  | [], k, _ => by cases k <;> rfl
  | _ :: _, 0, _ => rfl
  | _ :: _, k + 1, h =>
    let ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp h
    (Bool.and_eq_true _ _).mpr ⟨indSlotNotIn_take k h1, indSlotsAllDistinct_take k h2⟩
private theorem indIte_eq {α} {s : Slot} {a b : α} : (if s = s then a else b) = a := ite_eq_left rfl
private theorem indIte_ne {α} {s d : Slot} {a b : α} (h : s ≠ d) : (if s = d then a else b) = b :=
  ite_eq_right h
private theorem lt_of_add_lt {a b c d : Nat} (h : a + b < c)
    (hd : Nat.ble d b = true := by rfl) :
    a + d < c := Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.le_of_ble_eq_true hd) a) h
private theorem lt_of_add_lt1 {a b c d : Nat} (h : a + b < c)
    (hd : Nat.ble (d + 1) b = true := by rfl) : a + d + 1 < c :=
  Nat.lt_of_le_of_lt (Nat.add_assoc a d 1 ▸ Nat.add_le_add_left (Nat.le_of_ble_eq_true hd) a) h
private theorem dite_opt_some {P : Prop} [Decidable P] {α : Type} {f : P → Option α} {x : α}
    (h : (if hp : P then f hp else none) = some x) : ∃ hp : P, f hp = some x :=
  if hp : P then ⟨hp, by rwa [dite_eq_left hp] at h⟩ else by rw [dite_eq_right hp] at h; cases h
private theorem lba2 {a b : Bool} {R : Prop} (h : (a && b) = true) (k : a = true → b = true → R) :
    R := let ⟨ha, hb⟩ := (Bool.and_eq_true a b).mp h; k ha hb
private theorem lba5 {a b c d e : Bool} {R : Prop} (h : (a && b && c && d && e) = true)
    (k : a = true → b = true → c = true → d = true → e = true → R) : R :=
  lba2 h fun h1 he => lba2 h1 fun h2 hd => lba2 h2 fun h3 hc => lba2 h3 fun ha hb =>
    k ha hb hc hd he
private theorem lba10 {a b c d e f g j m n : Bool} {R : Prop}
    (h : (a && b && c && d && e && f && g && j && m && n) = true)
    (k : a = true → b = true → c = true → d = true → e = true → f = true → g = true →
      j = true → m = true → n = true → R) : R :=
  lba2 h fun h1 hn => lba2 h1 fun h2 hm => lba2 h2 fun h3 hj => lba2 h3 fun h4 hg =>
    lba2 h4 fun h5 hf => lba5 h5 fun ha hb hc hd he => k ha hb hc hd he hf hg hj hm hn
private theorem ok_dite2 {p1 p2 : Prop} [Decidable p1] [Decidable p2] {α : Type} {ex : α}
    {R : Prop} {hi mem hi' mem' : ByteArray} {t : p1 → p2 → KernelLinOut α}
    (h : (if h1 : p1 then if h2 : p2 then t h1 h2 else KernelLinOut.fallback hi mem
          else .fallback hi mem) = .ok ex hi' mem')
    (k : ∀ h1 h2, t h1 h2 = .ok ex hi' mem' → R) : R :=
  let ⟨h1, h⟩ := dite_ok_elim h; let ⟨h2, h⟩ := dite_ok_elim h; k h1 h2 h
private theorem ok_dite6 {p1 p2 p3 p4 p5 p6 : Prop} [Decidable p1] [Decidable p2] [Decidable p3]
    [Decidable p4] [Decidable p5] [Decidable p6] {α : Type} {ex : α} {R : Prop}
    {hi mem hi' mem' : ByteArray} {t : p1 → p2 → p3 → p4 → p5 → p6 → KernelLinOut α}
    (h : (if h1 : p1 then if h2 : p2 then if h3 : p3 then if h4 : p4 then if h5 : p5 then
          if h6 : p6 then t h1 h2 h3 h4 h5 h6 else KernelLinOut.fallback hi mem
          else .fallback hi mem else .fallback hi mem else .fallback hi mem else .fallback hi mem
          else .fallback hi mem) = .ok ex hi' mem')
    (k : ∀ h1 h2 h3 h4 h5 h6, t h1 h2 h3 h4 h5 h6 = .ok ex hi' mem' → R) : R :=
  ok_dite2 h fun h1 h2 h => ok_dite2 h fun h3 h4 h => ok_dite2 h fun h5 h6 h =>
    k h1 h2 h3 h4 h5 h6 h
private theorem ok_dite10 {p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 : Prop} [Decidable p1] [Decidable p2]
    [Decidable p3] [Decidable p4] [Decidable p5] [Decidable p6] [Decidable p7] [Decidable p8]
    [Decidable p9] [Decidable p10] {α : Type} {ex : α} {R : Prop} {hi mem hi' mem' : ByteArray}
    {t : p1 → p2 → p3 → p4 → p5 → p6 → p7 → p8 → p9 → p10 → KernelLinOut α}
    (h : (if h1 : p1 then if h2 : p2 then if h3 : p3 then if h4 : p4 then if h5 : p5 then
          if h6 : p6 then if h7 : p7 then if h8 : p8 then if h9 : p9 then if h10 : p10 then
          t h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 else KernelLinOut.fallback hi mem else .fallback hi mem
          else .fallback hi mem else .fallback hi mem else .fallback hi mem else .fallback hi mem
          else .fallback hi mem else .fallback hi mem else .fallback hi mem
          else .fallback hi mem) = .ok ex hi' mem')
    (k : ∀ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10, t h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 = .ok ex hi' mem' → R) :
    R :=
  ok_dite6 h fun h1 h2 h3 h4 h5 h6 h => ok_dite2 h fun h7 h8 h => ok_dite2 h fun h9 h10 h =>
    k h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h
private theorem ok_dite11 {p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 : Prop} [Decidable p1] [Decidable p2]
    [Decidable p3] [Decidable p4] [Decidable p5] [Decidable p6] [Decidable p7] [Decidable p8]
    [Decidable p9] [Decidable p10] [Decidable p11] {α : Type} {ex : α} {R : Prop}
    {hi mem hi' mem' : ByteArray}
    {t : p1 → p2 → p3 → p4 → p5 → p6 → p7 → p8 → p9 → p10 → p11 → KernelLinOut α}
    (h : (if h1 : p1 then if h2 : p2 then if h3 : p3 then if h4 : p4 then if h5 : p5 then
          if h6 : p6 then if h7 : p7 then if h8 : p8 then if h9 : p9 then if h10 : p10 then
          if h11 : p11 then t h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 else KernelLinOut.fallback hi mem
          else .fallback hi mem else .fallback hi mem else .fallback hi mem else .fallback hi mem
          else .fallback hi mem else .fallback hi mem else .fallback hi mem else .fallback hi mem
          else .fallback hi mem else .fallback hi mem) = .ok ex hi' mem')
    (k : ∀ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11,
      t h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 = .ok ex hi' mem' → R) : R :=
  ok_dite10 h fun h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h =>
    let ⟨h11, h⟩ := dite_ok_elim h; k h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h
private theorem ite_slot_elim {s d : Slot} {a b c : UInt64}
    (heq : s = d → a = c) (hne : s ≠ d → b = c) : (if s = d then a else b) = c := by
  by_cases h : s = d
  · rw [ite_eq_left h]; exact heq h
  · rw [ite_eq_right h]; exact hne h
private theorem ite_some_slot_elim {s d : Slot} {a b c : UInt64}
    (heq : s = d → a = c) (hne : s ≠ d → b = c) : (if some d = some s then a else b) = c := by
  by_cases h : s = d
  · subst h; rw [ite_eq_left rfl]; exact heq rfl
  · rw [ite_eq_right (fun he => h (Option.some.inj he).symm)]; exact hne h
private theorem ite_eq_some {s t : Slot} {a b : UInt64} :
    (if s = t then a else b) = (if some t = some s then a else b) := by
  by_cases h : s = t
  · subst h; rw [ite_eq_left rfl, ite_eq_left rfl]
  · rw [ite_eq_right h, ite_eq_right (fun he => h (Option.some.inj he).symm)]
private theorem indMetaSz {hi : ByteArray} {hiSz n : Nat} (hsz : hi.size = hiSz)
    (hhi : hiSz < USize.size) (hns : n * 8 ≤ hiSz) : hi.size < USize.size ∧ n * 8 ≤ hi.size :=
  ⟨hsz ▸ hhi, hsz ▸ hns⟩
private theorem indSet_step {sz : Nat} {hsz : sz < USize.size} {b : ByteArray}
    {hb : b.size = sz} {d s : Slot} {v rhs : UInt64} {hd : d.toNat * 8 + 7 < sz}
    (h : getSlotD b s = rhs) :
    getSlotD (indSetSz sz hsz b hb d v hd).1 s = if s = d then v else rhs := by
  rw [getSlotD_indSetSz, h]
private theorem indCommSlotOk {hi : ByteArray} {a b x y : Slot}
    (hm : indCommArg? a b x = some y) (hx : Frame.SlotOk hi x) (hy : Frame.SlotOk hi y) :
    Frame.SlotOk hi a ∧ Frame.SlotOk hi b := by
  rcases indCommArg?_spec hm with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩; exact ⟨hx, hy⟩; exact ⟨hy, hx⟩
private def indWatchMkMem (wstk q0 p0 endV : UInt64) (mem : ByteArray)
    (hsz : mem.size < USize.size) (hfit : wstk.toNat + endV.toNat * 4 ≤ mem.size)
    (hqp0 : q0 ≤ p0) (p : UInt64) (hp0 : p0 ≤ p) (hpe : p ≤ endV) : ByteArray :=
  if q0 < p0 then
    have hf := indWatchCopy_fits hsz hfit hqp0 hp0 hpe
    indWatchCopyLoop (indU32Addr wstk q0).toUSize (indU32Addr wstk p0).toUSize
      (p - p0).toUSize mem hsz hf.1 hf.2
  else mem
private def WatchSkipProofs (fn : FnInfo) (slice : Array Instr) (ws : IndWatchSkipDesc)
    (st kl bin bl : Nat) (binPc klPc blPc backPcK endPcK backPcBl : UInt32) (a2 b2 : Slot) :
    Prop :=
  ((st + 5 < slice.size ∧ kl + 4 < slice.size ∧ bin + 7 < slice.size ∧ bl + 1 < slice.size) ∧
   (binPc.toUSize.toNat = fn.entry.toNat + bin ∧ klPc.toUSize.toNat = fn.entry.toNat + kl ∧
    blPc.toUSize.toNat = fn.entry.toNat + bl ∧ backPcK.toUSize.toNat = fn.entry.toNat + st ∧
    backPcBl.toUSize.toNat = fn.entry.toNat + st ∧
    endPcK.toUSize.toNat = fn.entry.toNat + ws.endOff ∧
    indCommArg? a2 b2 ws.sBlk = some ws.sVals)) ∧
  (slice[st]? = some (.ld4x ws.sW0 ws.sWstk ws.sP 0 0xffffffff) ∧
   slice[st + 1]? = some (.jtst ws.sW0 ws.binMask binPc) ∧
   slice[st + 2]? = some (.ld4x ws.sCref ws.sWstk ws.sP 4 0xffffffff) ∧
   slice[st + 3]? = some (.addI ws.sP ws.sP 2 0xffffffffffffffff) ∧
   slice[st + 4]? = some (.jvgt ws.sVals ws.sW0 klPc)) ∧
  (slice[kl]? = some (.st4x ws.sW0 ws.sWstk ws.sQ 0) ∧
   slice[kl + 1]? = some (.st4x ws.sCref ws.sWstk ws.sQ 4) ∧
   slice[kl + 2]? = some (.addI ws.sQ ws.sQ 2 0xffffffffffffffff) ∧
   slice[kl + 3]? = some (.jult ws.sP ws.sEnd backPcK) ∧ slice[kl + 4]? = some (.jmp endPcK)) ∧
  (slice[bin]? = some (.addI ws.sP ws.sP 1 0xffffffffffffffff) ∧
   slice[bin + 1]? = some (.andI ws.sBlk ws.sW0 ws.litMask) ∧
   slice[bin + 2]? = some (.addM ws.sVptr a2 b2 0xffffffffffffffff) ∧
   slice[bin + 3]? = some (.ld1 ws.sBv ws.sVptr 255) ∧
   slice[bin + 4]? = some (.st4x ws.sW0 ws.sWstk ws.sQ 0) ∧
   slice[bin + 5]? = some (.addI ws.sQ ws.sQ 1 0xffffffffffffffff) ∧
   slice[bin + 6]? = some (.jsgt8 ws.sBv blPc)) ∧
  (slice[bl]? = some (.jult ws.sP ws.sEnd backPcBl) ∧ slice[bl + 1]? = some (.jmp endPcK))
private structure WatchSkipCtx (P : Prog) (fn : FnInfo) (slice : Array Instr)
    (ws : IndWatchSkipDesc) where
  (st kl bin bl : Nat) (binPc klPc blPc backPcK endPcK backPcBl : UInt32) (a2 b2 : Slot)
  hcode : IndCode P fn slice
  hDist : indSlotsAllDistinct
    [ws.sP, ws.sQ, ws.sEnd, ws.sWstk, ws.sVals, ws.sW0, ws.sCref, ws.sBlk, ws.sVptr, ws.sBv] = true
  hBds : [ws.sP, ws.sQ, ws.sEnd, ws.sWstk, ws.sVals, ws.sW0, ws.sCref, ws.sBlk, ws.sVptr,
    ws.sBv].all (fun s => decide (s.toNat < fn.numSlots.toNat)) = true
  hP : WatchSkipProofs fn slice ws st kl bin bl binPc klPc blPc backPcK endPcK backPcBl a2 b2
private def WatchSkipPost {P : Prog} {fn : FnInfo} {slice : Array Instr} {ws : IndWatchSkipDesc}
    (c : WatchSkipCtx P fn slice ws) (hi mem : ByteArray) (wstk vals q0 p0 endV : UInt64)
    (hsz : mem.size < USize.size) (hfit : wstk.toNat + endV.toNat * 4 ≤ mem.size)
    (hqp0 : q0 ≤ p0) (hp0e : p0 ≤ endV) (pcC : USize) (hiC : ByteArray) (p : UInt64)
    (hp0 : p0 ≤ p) (hltP : p < endV) (resP : UInt64) : Prop :=
  let mC := indWatchMkMem wstk q0 p0 endV mem hsz hfit hqp0 p hp0 (UInt64.le_of_lt hltP)
  (resP = endV →
    ∃ pcEnd hiEnd, pcEnd.toNat = fn.entry.toNat + ws.endOff ∧
      LocalSteps P pcC hiC mC pcEnd hiEnd
        (indWatchMkMem wstk q0 p0 endV mem hsz hfit hqp0 endV hp0e (UInt64.le_refl endV)) ∧
      hiEnd.size = hi.size ∧ getSlotD hiEnd ws.sP = endV ∧ getSlotD hiEnd ws.sQ = q0 + (endV - p0) ∧
      (∀ s : Slot, s ≠ ws.sP → s ≠ ws.sQ → s ≠ ws.sW0 → s ≠ ws.sCref → s ≠ ws.sBlk →
        s ≠ ws.sVptr → s ≠ ws.sBv → getSlotD hiEnd s = getSlotD hiC s)) ∧
  (∀ (hltR : resP < endV),
    let wR := ld4 mem (indU32Addr wstk resP).toUSize (indWatchAddr4_ok hfit hsz hltR) hsz
    p0 ≤ resP ∧
    ((wR &&& ws.binMask) != 0 →
      ∃ (h1 : indAddr1Ok mem.size.toUInt64 (vals + (wR &&& ws.litMask)) = true)
        (hp1 : p0 ≤ resP + 1) (hp1e : resP + 1 ≤ endV),
        ∃ pcEnd hiEnd, pcEnd.toNat = fn.entry.toNat + (c.bin + 7) ∧
          LocalSteps P pcC hiC mC pcEnd hiEnd
            (indWatchMkMem wstk q0 p0 endV mem hsz hfit hqp0 (resP + 1) hp1 hp1e) ∧
          hiEnd.size = hi.size ∧ getSlotD hiEnd ws.sP = resP + 1 ∧
          getSlotD hiEnd ws.sQ = q0 + (resP + 1 - p0) ∧
          getSlotD hiEnd ws.sBlk = (wR &&& ws.litMask) ∧
          getSlotD hiEnd ws.sVptr = vals + (wR &&& ws.litMask) ∧
          getSlotD hiEnd ws.sBv =
            ld1 mem (vals + (wR &&& ws.litMask)).toUSize (indAddr1Ok_lt hsz h1) ∧
          (∀ s : Slot, s ≠ ws.sP → s ≠ ws.sQ → s ≠ ws.sW0 → s ≠ ws.sCref → s ≠ ws.sBlk →
            s ≠ ws.sVptr → s ≠ ws.sBv → getSlotD hiEnd s = getSlotD hiC s)) ∧
    (¬ ((wR &&& ws.binMask) != 0) →
      ∃ (hlt1 : resP + 1 < endV) (hpre : p0 ≤ resP),
        ∃ pcEnd hiEnd, pcEnd.toNat = fn.entry.toNat + (c.st + 5) ∧
          LocalSteps P pcC hiC mC pcEnd hiEnd
            (indWatchMkMem wstk q0 p0 endV mem hsz hfit hqp0 resP hpre (UInt64.le_of_lt hltR)) ∧
          hiEnd.size = hi.size ∧ getSlotD hiEnd ws.sP = resP + 2 ∧
          getSlotD hiEnd ws.sQ = q0 + (resP - p0) ∧ getSlotD hiEnd ws.sW0 = wR ∧
          getSlotD hiEnd ws.sCref = ld4 mem (indU32Addr wstk (resP + 1)).toUSize
            (indWatchAddr4_ok hfit hsz hlt1) hsz ∧
          (∀ s : Slot, s ≠ ws.sP → s ≠ ws.sQ → s ≠ ws.sW0 → s ≠ ws.sCref → s ≠ ws.sBlk →
            s ≠ ws.sVptr → s ≠ ws.sBv → getSlotD hiEnd s = getSlotD hiC s)))
private theorem indLink_backedge_local {P : Prog} {fn : FnInfo} {slice : Array Instr}
    {cOff : Nat} {sW sPrev sNxt : Slot} {backPc : UInt32} {pc : USize} {hi mem : ByteArray}
    {wVal nxtVal : UInt64} (hwf : Prog.wf P = true) (hcode : IndCode P fn slice)
    (hc1 : slice[cOff]? = some (.mov sPrev sW)) (hc2 : slice[cOff + 1]? = some (.mov sW sNxt))
    (hc3 : slice[cOff + 2]? = some (.jmp backPc)) (hbd : cOff + 2 < slice.size)
    (hpc : pc.toNat = fn.entry.toNat + cOff) (hsz : mem.size < USize.size)
    (hhi : hi.size < USize.size) (hns : fn.numSlots.toNat * 8 ≤ hi.size)
    (hWLt : sW.toNat < fn.numSlots.toNat) (hPrLt : sPrev.toNat < fn.numSlots.toNat)
    (hNxtLt : sNxt.toNat < fn.numSlots.toNat) (hNNePr : sNxt ≠ sPrev)
    (hW : getSlotD hi sW = wVal) (hNxt : getSlotD hi sNxt = nxtVal) :
    ∃ hi2, LocalSteps P pc hi mem backPc.toUSize hi2 mem ∧ hi2.size = hi.size ∧
      (∀ s, getSlotD hi2 s =
        if s = sW then nxtVal else if s = sPrev then wVal else getSlotD hi s) := by
  have okPr := slotOk_of_lt hns hPrLt
  obtain ⟨s1, hpc1⟩ := ind_step_mov hwf hcode hc1 hpc (lt_of_add_lt hbd) hsz hhi
    okPr (slotOk_of_lt hns hWLt)
  rw [hW] at s1
  obtain ⟨hi1, h1eq, hsz1, hg1⟩ := setSlot_opaque (v := wVal) okPr hhi
  rw [← h1eq] at s1; clear h1eq; obtain ⟨hhi1, hns1⟩ := indMeta hsz1 hhi hns
  have okW1 := slotOk_of_lt hns1 hWLt
  obtain ⟨s2, hpc2⟩ := ind_step_mov hwf hcode hc2 hpc1 hbd hsz hhi1 okW1 (slotOk_of_lt hns1 hNxtLt)
  rw [hg1, indIte_ne hNNePr, hNxt] at s2
  obtain ⟨hi2, h2eq, hsz2', hg2⟩ := setSlot_opaque (v := nxtVal) okW1 hhi1
  rw [← h2eq] at s2; clear h2eq; have hsz2 := hsz2'.trans hsz1
  have s3 := ind_step_jmp hcode hc3 hpc2 hsz (hsz2.symm ▸ hhi)
  exact ⟨hi2, (s1.trans s2).trans s3, hsz2, fun s => by rw [hg2, hg1]⟩
private theorem matchIndLinkPrefix_local {P : Prog} {fn : FnInfo} {slice : Array Instr}
    {bOff : Nat} {sW sPrev sVis sLink sNxt sWb sP0 sP1 sBv tWp tA0 tA1 tWp2 : Slot}
    {mask linkVal : UInt64} {pc : USize} {hi mem : ByteArray} (hwf : Prog.wf P = true)
    (hcode : IndCode P fn slice)
    (hpref : matchIndLinkPrefix slice bOff =
      some (sW, sVis, sLink, sNxt, sWb, sP0, sP1, sBv, tWp, mask, tA0, tA1, tWp2))
    (hb10 : bOff + 10 < slice.size) (hsz : mem.size < USize.size) (hhi : hi.size < USize.size)
    (hns : fn.numSlots.toNat * 8 ≤ hi.size) (hpc : pc.toNat = fn.entry.toNat + bOff)
    (hLinkVal : getSlotD hi sLink = linkVal)
    (hBds : sW.toNat < fn.numSlots.toNat ∧ sVis.toNat < fn.numSlots.toNat ∧
      sLink.toNat < fn.numSlots.toNat ∧ sNxt.toNat < fn.numSlots.toNat ∧
      sWb.toNat < fn.numSlots.toNat ∧ sP0.toNat < fn.numSlots.toNat ∧
      sP1.toNat < fn.numSlots.toNat ∧ sBv.toNat < fn.numSlots.toNat ∧
      tWp.toNat < fn.numSlots.toNat ∧ tA0.toNat < fn.numSlots.toNat ∧
      tA1.toNat < fn.numSlots.toNat)
    (hOut7 : indSlotsAllDistinct [sW, sPrev, sVis, sNxt, sWb, sP0, sP1] = true)
    (hBv7 : indSlotNotIn sBv [sW, sPrev, sVis, sNxt, sWb, sP0, sP1] = true)
    (hL3 : indSlotNotIn sLink [tWp, tA0, tA1] = true ∧ sLink ≠ sNxt ∧ sLink ≠ sP0)
    (hWp7 : indSlotNotIn tWp [sW, sPrev, sVis, sNxt, sWb, sP0, sP1] = true)
    (hA0D : indSlotNotIn tA0 [sW, sPrev, sVis, tWp, sP0] = true)
    (hA1D : indSlotNotIn tA1 [sW, sPrev, sVis, tWp, sP0, sNxt, sP1] = true)
    (h0 : indAddr4Ok mem.size.toUInt64
      (linkVal + (((getSlotD hi sW <<< 1) &&& 0xffffffff) <<< 2)) = true)
    (h1 : indAddr4Ok mem.size.toUInt64
      (linkVal + (((((getSlotD hi sW <<< 1) &&& 0xffffffff) + 1) &&& 0xffffffff) <<< 2)) = true) :
    let wp0 := (getSlotD hi sW <<< 1) &&& 0xffffffff; let p0 := linkVal + (wp0 <<< 2)
    let nxt := ld4 mem p0.toUSize (indAddr4Ok_lt hsz h0) hsz
    let wp1 := (wp0 + 1) &&& 0xffffffff; let p1 := linkVal + (wp1 <<< 2)
    let wb := ld4 mem p1.toUSize (indAddr4Ok_lt hsz h1) hsz
    let vis1 := getSlotD hi sVis + 1; let bv := wb &&& mask
    ∃ hi10, LocalSteps P pc hi mem (pc + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) hi10 mem ∧
      (pc + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1).toNat = fn.entry.toNat + (bOff + 10) ∧
      hi10.size = hi.size ∧ getSlotD hi10 sW = getSlotD hi sW ∧ getSlotD hi10 sVis = vis1 ∧
      getSlotD hi10 sNxt = nxt ∧ getSlotD hi10 sWb = wb ∧ getSlotD hi10 sP0 = p0 ∧
      getSlotD hi10 sP1 = p1 ∧ getSlotD hi10 sBv = bv ∧
      (∀ s : Slot, s ≠ sVis → s ≠ sNxt → s ≠ sWb → s ≠ sP0 → s ≠ sP1 → s ≠ sBv →
        s ≠ tWp → s ≠ tA0 → s ≠ tA1 → getSlotD hi10 s = getSlotD hi s) := by
  refine matchIndLinkPrefix_spec hpref fun a2 b2 a6 b6
      hs0 hs1 hs2 hs3 hs4 hs5 hs6 hs7 hs8 hs9 hmL0 hmL1 => ?_
  rcases hBds with ⟨hWLt, hVisLt, hLinkLt, hNxtLt, hWbLt, hP0Lt, hP1Lt, hBvLt, hWpLt, hA0Lt, hA1Lt⟩
  obtain ⟨hLTmp, hLNxt, hLP0⟩ := hL3
  have hsh1 : (1 : UInt8).toUInt64 = 1 := rfl; have hsh2 : (2 : UInt8).toUInt64 = 2 := rfl
  let wp0 := (getSlotD hi sW <<< 1) &&& 0xffffffff; let p0 := linkVal + (wp0 <<< 2)
  let nxt := ld4 mem p0.toUSize (indAddr4Ok_lt hsz h0) hsz
  let wp1 := (wp0 + 1) &&& 0xffffffff; let p1 := linkVal + (wp1 <<< 2)
  let wb := ld4 mem p1.toUSize (indAddr4Ok_lt hsz h1) hsz
  let vis1 := getSlotD hi sVis + 1; let bv := wb &&& mask; have okWp0 := indOk hns hWpLt
  obtain ⟨st0, hpc1⟩ := ind_step_shlI hwf hcode hs0 hpc (lt_of_add_lt hb10) hsz hhi okWp0
    (indOk hns hWLt)
  rw [hsh1] at st0; obtain ⟨hi1, h1eq, hsz1, hg1⟩ := setSlot_opaque (v := wp0) okWp0 hhi
  rw [← h1eq] at st0; clear h1eq; obtain ⟨hhi1, hns1⟩ := indMeta hsz1 hhi hns
  have okA0_1 := indOk hns1 hA0Lt
  obtain ⟨st1, hpc2⟩ := ind_step_shlI hwf hcode hs1 hpc1 (lt_of_add_lt1 hb10) hsz hhi1 okA0_1
    (indOk hns1 hWpLt)
  rw [hsh2, hg1 tWp, indIte_eq, ind_u64_and_allOnes] at st1
  obtain ⟨hi2, h2eq, hsz2', hg2⟩ := setSlot_opaque (v := wp0 <<< 2) okA0_1 hhi1
  rw [← h2eq] at st1; clear h2eq; have hsz2 := hsz2'.trans hsz1
  obtain ⟨hhi2, hns2⟩ := indMeta hsz2 hhi hns; have okP0_2 := indOk hns2 hP0Lt
  have ⟨okA2, okB2⟩ := indCommSlotOk hmL0 (indOk hns2 hA0Lt) (indOk hns2 hLinkLt)
  obtain ⟨st2, hpc3⟩ := ind_step_addM hwf hcode hs2 hpc2 (lt_of_add_lt1 hb10) hsz hhi2
    okP0_2 okA2 okB2
  have h2L : getSlotD hi2 sLink = linkVal := by
    rw [hg2, indIte_ne (indNotIn_ne hLTmp 1), hg1, indIte_ne (indNotIn_ne hLTmp 0), hLinkVal]
  have hAdd2 : getSlotD hi2 a2 + getSlotD hi2 b2 = p0 := by
    rcases indCommArg?_spec hmL0 with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩
    · rw [hg2, indIte_eq, h2L, UInt64.add_comm]
    · rw [h2L, hg2, indIte_eq]
  rw [hAdd2] at st2; obtain ⟨hi3, h3eq, hsz3', hg3⟩ := setSlot_opaque (v := p0) okP0_2 hhi2
  rw [← h3eq] at st2; clear h3eq; have hsz3 := hsz3'.trans hsz2
  obtain ⟨hhi3, hns3⟩ := indMeta hsz3 hhi hns; have okNxt_3 := indOk hns3 hNxtLt
  have h3P0 : getSlotD hi3 sP0 = p0 := by rw [hg3, indIte_eq]
  have hfit0 : (getSlotD hi3 sP0).toUSize.toNat + 3 < mem.size := by
    rw [h3P0]; exact indAddr4Ok_lt hsz h0
  obtain ⟨st3, hpc4⟩ := ind_step_ld4 hwf hcode hs3 hpc3 (lt_of_add_lt1 hb10) hsz hhi3 okNxt_3
    (indOk hns3 hP0Lt) hfit0
  rw [ld4_off_congr (congrArg UInt64.toUSize h3P0) hfit0 (indAddr4Ok_lt hsz h0) (hsz := hsz)] at st3
  obtain ⟨hi4, h4eq, hsz4', hg4⟩ := setSlot_opaque (v := nxt) okNxt_3 hhi3
  rw [← h4eq] at st3; clear h4eq; have hsz4 := hsz4'.trans hsz3
  obtain ⟨hhi4, hns4⟩ := indMeta hsz4 hhi hns; have okWp_4 := indOk hns4 hWpLt
  obtain ⟨st4, hpc5⟩ := ind_step_addI hwf hcode hs4 hpc4 (lt_of_add_lt1 hb10) hsz hhi4 okWp_4 okWp_4
  have h4Wp : getSlotD hi4 tWp = wp0 := by
    rw [hg4, indIte_ne (indNotIn_ne hWp7 3), hg3, indIte_ne (indNotIn_ne hWp7 5),
      hg2, indIte_ne (indNotIn_ne hA0D 3).symm, hg1, indIte_eq]
  rw [h4Wp] at st4; obtain ⟨hi5, h5eq, hsz5', hg5⟩ := setSlot_opaque (v := wp1) okWp_4 hhi4
  rw [← h5eq] at st4; clear h5eq; have hsz5 := hsz5'.trans hsz4
  obtain ⟨hhi5, hns5⟩ := indMeta hsz5 hhi hns; have okA1_5 := indOk hns5 hA1Lt
  obtain ⟨st5, hpc6⟩ := ind_step_shlI hwf hcode hs5 hpc5 (lt_of_add_lt1 hb10) hsz hhi5 okA1_5
    (indOk hns5 hWpLt)
  rw [hsh2, hg5 tWp, indIte_eq, ind_u64_and_allOnes] at st5
  obtain ⟨hi6, h6eq, hsz6', hg6⟩ := setSlot_opaque (v := wp1 <<< 2) okA1_5 hhi5
  rw [← h6eq] at st5; clear h6eq; have hsz6 := hsz6'.trans hsz5
  obtain ⟨hhi6, hns6⟩ := indMeta hsz6 hhi hns; have okP1_6 := indOk hns6 hP1Lt
  have ⟨okA6, okB6⟩ := indCommSlotOk hmL1 (indOk hns6 hA1Lt) (indOk hns6 hLinkLt)
  obtain ⟨st6, hpc7⟩ := ind_step_addM hwf hcode hs6 hpc6 (lt_of_add_lt1 hb10) hsz hhi6
    okP1_6 okA6 okB6
  have h6L : getSlotD hi6 sLink = linkVal := by
    rw [hg6, indIte_ne (indNotIn_ne hLTmp 2), hg5, indIte_ne (indNotIn_ne hLTmp 0),
      hg4, indIte_ne hLNxt, hg3, indIte_ne hLP0, h2L]
  have hAdd6 : getSlotD hi6 a6 + getSlotD hi6 b6 = p1 := by
    rcases indCommArg?_spec hmL1 with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩
    · rw [hg6, indIte_eq, h6L, UInt64.add_comm]
    · rw [h6L, hg6, indIte_eq]
  rw [hAdd6] at st6; obtain ⟨hi7, h7eq, hsz7', hg7⟩ := setSlot_opaque (v := p1) okP1_6 hhi6
  rw [← h7eq] at st6; clear h7eq; have hsz7 := hsz7'.trans hsz6
  obtain ⟨hhi7, hns7⟩ := indMeta hsz7 hhi hns; have okWb_7 := indOk hns7 hWbLt
  have h7P1 : getSlotD hi7 sP1 = p1 := by rw [hg7, indIte_eq]
  have hfit1 : (getSlotD hi7 sP1).toUSize.toNat + 3 < mem.size := by
    rw [h7P1]; exact indAddr4Ok_lt hsz h1
  obtain ⟨st7, hpc8⟩ := ind_step_ld4 hwf hcode hs7 hpc7 (lt_of_add_lt1 hb10) hsz hhi7 okWb_7
    (indOk hns7 hP1Lt) hfit1
  rw [ld4_off_congr (congrArg UInt64.toUSize h7P1) hfit1 (indAddr4Ok_lt hsz h1) (hsz := hsz)] at st7
  obtain ⟨hi8, h8eq, hsz8', hg8⟩ := setSlot_opaque (v := wb) okWb_7 hhi7
  rw [← h8eq] at st7; clear h8eq; have hsz8 := hsz8'.trans hsz7
  obtain ⟨hhi8, hns8⟩ := indMeta hsz8 hhi hns; have okVis_8 := indOk hns8 hVisLt
  obtain ⟨st8, hpc9⟩ := ind_step_addI hwf hcode hs8 hpc8 (lt_of_add_lt1 hb10) hsz hhi8
    okVis_8 okVis_8
  have h8Vis : getSlotD hi8 sVis = getSlotD hi sVis := by
    rw [hg8, indIte_ne (indDist_ne hOut7 2 4), hg7, indIte_ne (indDist_ne hOut7 2 6),
      hg6, indIte_ne (indNotIn_ne hA1D 2).symm, hg5, indIte_ne (indNotIn_ne hWp7 2).symm,
      hg4, indIte_ne (indDist_ne hOut7 2 3), hg3, indIte_ne (indDist_ne hOut7 2 5),
      hg2, indIte_ne (indNotIn_ne hA0D 2).symm, hg1, indIte_ne (indNotIn_ne hWp7 2).symm]
  rw [h8Vis, ind_u64_and_allOnes] at st8
  obtain ⟨hi9, h9eq, hsz9', hg9⟩ := setSlot_opaque (v := vis1) okVis_8 hhi8
  rw [← h9eq] at st8; clear h9eq; have hsz9 := hsz9'.trans hsz8
  obtain ⟨hhi9, hns9⟩ := indMeta hsz9 hhi hns; have okBv_9 := indOk hns9 hBvLt
  obtain ⟨st9, hpc10⟩ := ind_step_andI hwf hcode hs9 hpc9 hb10 hsz hhi9 okBv_9 (indOk hns9 hWbLt)
  have h9Wb : getSlotD hi9 sWb = wb := by rw [hg9, indIte_ne (indDist_ne hOut7 4 2), hg8, indIte_eq]
  rw [h9Wb] at st9; obtain ⟨hi10, h10eq, hsz10', hg10⟩ := setSlot_opaque (v := bv) okBv_9 hhi9
  rw [← h10eq] at st9; clear h10eq; have hsz10 := hsz10'.trans hsz9
  have hpres10 : ∀ s : Slot, s ≠ sVis → s ≠ sNxt → s ≠ sWb → s ≠ sP0 → s ≠ sP1 → s ≠ sBv →
      s ≠ tWp → s ≠ tA0 → s ≠ tA1 → getSlotD hi10 s = getSlotD hi s :=
    fun s hV hN hW' hP0 hP1 hBv hWp hA0 hA1 => by
      rw [hg10, indIte_ne hBv, hg9, indIte_ne hV, hg8, indIte_ne hW', hg7, indIte_ne hP1,
        hg6, indIte_ne hA1, hg5, indIte_ne hWp, hg4, indIte_ne hN, hg3, indIte_ne hP0,
        hg2, indIte_ne hA0, hg1, indIte_ne hWp]
  refine ⟨hi10, ((((((((st0.trans st1).trans st2).trans st3).trans st4).trans st5).trans
    st6).trans st7).trans st8).trans st9, hpc10, hsz10,
    hpres10 sW (indDist_ne hOut7 0 2) (indDist_ne hOut7 0 3) (indDist_ne hOut7 0 4)
      (indDist_ne hOut7 0 5) (indDist_ne hOut7 0 6) (indNotIn_ne hBv7 0).symm
      (indNotIn_ne hWp7 0).symm (indNotIn_ne hA0D 0).symm (indNotIn_ne hA1D 0).symm,
    by rw [hg10, indIte_ne (indNotIn_ne hBv7 2).symm, hg9, indIte_eq],
    by rw [hg10, indIte_ne (indNotIn_ne hBv7 3).symm, hg9, indIte_ne (indDist_ne hOut7 3 2),
        hg8, indIte_ne (indDist_ne hOut7 3 4), hg7, indIte_ne (indDist_ne hOut7 3 6),
        hg6, indIte_ne (indNotIn_ne hA1D 5).symm, hg5, indIte_ne (indNotIn_ne hWp7 3).symm,
        hg4, indIte_eq],
    by rw [hg10, indIte_ne (indNotIn_ne hBv7 4).symm, h9Wb],
    by rw [hg10, indIte_ne (indNotIn_ne hBv7 5).symm, hg9, indIte_ne (indDist_ne hOut7 5 2),
        hg8, indIte_ne (indDist_ne hOut7 5 4), hg7, indIte_ne (indDist_ne hOut7 5 6),
        hg6, indIte_ne (indNotIn_ne hA1D 4).symm, hg5, indIte_ne (indNotIn_ne hWp7 5).symm,
        hg4, indIte_ne (indDist_ne hOut7 5 3), h3P0],
    by rw [hg10, indIte_ne (indNotIn_ne hBv7 6).symm, hg9, indIte_ne (indDist_ne hOut7 6 2),
        hg8, indIte_ne (indDist_ne hOut7 6 4), h7P1],
    by rw [hg10, indIte_eq], hpres10⟩
private theorem indBv7_of_d1 {sW sPrev sVis sNxt sWb sP0 sP1 sBv sPv sBvv sLink sTbl : Slot}
    (h : indSlotsAllDistinct
      [sW, sPrev, sVis, sNxt, sWb, sP0, sP1, sBv, sPv, sBvv, sLink, sTbl] = true) :
    indSlotNotIn sBv [sW, sPrev, sVis, sNxt, sWb, sP0, sP1] = true := by
  simp only [indSlotNotIn, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, bne_iff_ne]
  exact ⟨indDist_ne h 0 7, indDist_ne h 1 7, indDist_ne h 2 7, indDist_ne h 3 7,
    indDist_ne h 4 7, indDist_ne h 5 7, indDist_ne h 6 7⟩
private theorem indLink_ne_dead {s t : Slot} {outs : List Slot} {bLive eLive : Array Bool}
    (hN : ∀ u ∈ outs, s ≠ u)
    (ht : (outs.contains t || (!(bLive.getD t.toNat false) && !(eLive.getD t.toNat false))) = true)
    (hlv : bLive.getD s.toNat false = true ∨ eLive.getD s.toNat false = true) : s ≠ t := by
  intro heq; subst heq
  rcases (Bool.or_eq_true _ _).mp ht with hm | hd
  · exact hN s (List.contains_iff_mem.mp hm) rfl
  · obtain ⟨hb, he⟩ := (Bool.and_eq_true _ _).mp hd
    rcases hlv with h | h; (rw [h] at hb; cases hb); (rw [h] at he; cases he)
private theorem indLink32U8D1_loop {P : Prog} {fn : FnInfo} {slice : Array Instr}
    {bLive eLive : Array Bool} {st : Nat}
    {sW sPrev sVis sLink sTbl sNxt sWb sP0 sP1 sBv sPv sBvv tWp tA0 tA1 tWp2 a10 b10 : Slot}
    {mask imm sent linkVal tblVal : UInt64} {contPc endPc backPc : UInt32} {hiSz : Nat}
    {mem : ByteArray} (hwf : Prog.wf P = true) (hcode : IndCode P fn slice)
    (hst13 : st + 13 < slice.size) (hContLe : fn.entry.toNat ≤ contPc.toNat)
    (hCont3 : contPc.toNat - fn.entry.toNat + 3 < slice.size)
    (hBkEq : backPc.toNat = fn.entry.toNat + st) (hEndLe : fn.entry.toNat ≤ endPc.toNat)
    (hpref : matchIndLinkPrefix slice st =
      some (sW, sVis, sLink, sNxt, sWb, sP0, sP1, sBv, tWp, mask, tA0, tA1, tWp2))
    (hs10 : slice[st + 10]? = some (.addM sPv a10 b10 0xffffffffffffffff))
    (hs11 : slice[st + 11]? = some (.ld1 sBvv sPv 255))
    (hs12 : slice[st + 12]? = some (.jeqI sBvv imm contPc))
    (hmTbl : indCommArg? a10 b10 sBv = some sTbl)
    (hc0 : slice[contPc.toNat - fn.entry.toNat]? = some (.jeqI sNxt sent endPc))
    (hc1 : slice[contPc.toNat - fn.entry.toNat + 1]? = some (.mov sPrev sW))
    (hc2 : slice[contPc.toNat - fn.entry.toNat + 2]? = some (.mov sW sNxt))
    (hc3 : slice[contPc.toNat - fn.entry.toNat + 3]? = some (.jmp backPc))
    (hsz : mem.size < USize.size) (hhi : hiSz < USize.size) (hns : fn.numSlots.toNat * 8 ≤ hiSz)
    (hBds : ([sW, sPrev, sVis, sNxt, sWb, sP0, sP1, sBv, sPv, sBvv, sLink, sTbl].all
      (·.toNat < fn.numSlots.toNat) && [tWp, tA0, tA1].all (·.toNat < fn.numSlots.toNat)) = true)
    (hPw : indSlotsAllDistinct
      [sW, sPrev, sVis, sNxt, sWb, sP0, sP1, sBv, sPv, sBvv, sLink, sTbl] = true)
    (hLTmp : indSlotNotIn sLink [tWp, tA0, tA1] = true)
    (hTTmp : indSlotNotIn sTbl [tWp, tA0, tA1] = true)
    (hWpI : indSlotNotIn tWp [sW, sPrev, sVis, sNxt, sWb, sP0, sP1, sBv, sPv] = true)
    (hA0I : indSlotNotIn tA0 [sW, sPrev, sVis, tWp, sP0] = true)
    (hA1I : indSlotNotIn tA1 [sW, sPrev, sVis, tWp, sP0, sNxt, sP1] = true)
    (hDead :
      (([sW, sPrev, sVis, sNxt, sWb, sP0, sP1, sBv, sPv, sBvv].contains tWp ||
        (!(bLive.getD tWp.toNat false) && !(eLive.getD tWp.toNat false))) &&
       ([sW, sPrev, sVis, sNxt, sWb, sP0, sP1, sBv, sPv, sBvv].contains tA0 ||
        (!(bLive.getD tA0.toNat false) && !(eLive.getD tA0.toNat false))) &&
       ([sW, sPrev, sVis, sNxt, sWb, sP0, sP1, sBv, sPv, sBvv].contains tA1 ||
        (!(bLive.getD tA1.toNat false) && !(eLive.getD tA1.toNat false)))) = true) :
    ∀ (fuel : Nat) (pcC : USize) (hiC : ByteArray),
      hiC.size = hiSz → pcC.toNat = fn.entry.toNat + st →
      getSlotD hiC sLink = linkVal → getSlotD hiC sTbl = tblVal →
      ∀ (r : IndLinkRes), indLink32U8Core false linkVal tblVal mask imm sent none mem hsz
        fuel (getSlotD hiC sW) (getSlotD hiC sPrev) (getSlotD hiC sVis) = some r →
      ∃ pcEnd hiEnd,
        pcEnd.toNat = fn.entry.toNat + (if r.isEnd then endPc.toNat - fn.entry.toNat else st + 13) ∧
        LocalSteps P pcC hiC mem pcEnd hiEnd mem ∧ hiEnd.size = hiSz ∧
        getSlotD hiEnd sW = r.w ∧ getSlotD hiEnd sPrev = r.prev ∧ getSlotD hiEnd sVis = r.vis ∧
        getSlotD hiEnd sNxt = r.nxt ∧ getSlotD hiEnd sWb = r.wb ∧ getSlotD hiEnd sP0 = r.p0 ∧
        getSlotD hiEnd sP1 = r.p1 ∧ getSlotD hiEnd sBv = r.bv ∧ getSlotD hiEnd sPv = r.pv ∧
        getSlotD hiEnd sBvv = r.bvv ∧
        (∀ s : Slot, s ≠ sW → s ≠ sPrev → s ≠ sVis → s ≠ sNxt → s ≠ sWb → s ≠ sP0 →
          s ≠ sP1 → s ≠ sBv → s ≠ sPv → s ≠ sBvv →
          (bLive.getD s.toNat false = true ∨ eLive.getD s.toNat false = true) →
          getSlotD hiEnd s = getSlotD hiC s) := by
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_cons, List.all_nil,
    Bool.and_true] at hBds
  rcases hBds with ⟨⟨hWLt, hPrevLt, hVisLt, hNxtLt, hWbLt, hP0Lt, hP1Lt, hBvLt, hPvLt, hBvvLt,
    hLinkLt, hTblLt⟩, hWpLt, hA0Lt, hA1Lt⟩
  refine lba2 hDead fun h12 hA1D => lba2 h12 fun hWpD hA0D => ?_
  have hOut7 := indSlotsAllDistinct_take 7 hPw; have hBv7 := indBv7_of_d1 hPw
  have hWp7 := indSlotNotIn_take 7 hWpI
  have hLNxt := indDist_ne hPw 10 3; have hLP0 := indDist_ne hPw 10 5
  have hNxtPr := indDist_ne hPw 3 1; have hPrW := indDist_ne hPw 1 0
  have hVisW := indDist_ne hPw 2 0; have hVisPr := indDist_ne hPw 2 1
  intro fuel; induction fuel with
  | zero => intro _ _ _ _ _ _ _ h; cases h
  | succ f ih =>
    intro pcC hiC hszC hpcC hLC hTC r hrun
    have ⟨hhiC, hnsC⟩ := indMetaSz hszC hhi hns
    unfold indLink32U8Core at hrun
    dsimp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hrun
    obtain ⟨h0, hrun⟩ := dite_opt_some hrun; obtain ⟨h1, hrun⟩ := dite_opt_some hrun
    obtain ⟨h2, hrun⟩ := dite_opt_some hrun
    obtain ⟨hi10, hst09, hpc10, hsz10, h10W, h10Vis, h10Nxt, h10Wb, h10P0, h10P1, h10Bv,
      h10Pres⟩ := matchIndLinkPrefix_local hwf hcode hpref (lt_of_add_lt hst13) hsz hhiC hnsC
        hpcC hLC ⟨hWLt, hVisLt, hLinkLt, hNxtLt, hWbLt, hP0Lt, hP1Lt, hBvLt, hWpLt, hA0Lt, hA1Lt⟩
        hOut7 hBv7 ⟨hLTmp, hLNxt, hLP0⟩ hWp7 hA0I hA1I h0 h1
    have hsz10' := hsz10.trans hszC; have ⟨hhi10, hns10⟩ := indMetaSz hsz10' hhi hns
    let wp0 := (getSlotD hiC sW <<< 1) &&& 0xffffffff; let p0 := linkVal + (wp0 <<< 2)
    let nxt := ld4 mem p0.toUSize (indAddr4Ok_lt hsz h0) hsz
    let wp1 := (wp0 + 1) &&& 0xffffffff; let p1 := linkVal + (wp1 <<< 2)
    let wb := ld4 mem p1.toUSize (indAddr4Ok_lt hsz h1) hsz
    let vis1 := getSlotD hiC sVis + 1; let bv := wb &&& mask
    let pv := tblVal + bv; let bvv := ld1 mem pv.toUSize (indAddr1Ok_lt hsz h2)
    have h10T : getSlotD hi10 sTbl = tblVal :=
      (h10Pres sTbl (indDist_ne hPw 11 2) (indDist_ne hPw 11 3) (indDist_ne hPw 11 4)
        (indDist_ne hPw 11 5) (indDist_ne hPw 11 6) (indDist_ne hPw 11 7)
        (indNotIn_ne hTTmp 0) (indNotIn_ne hTTmp 1) (indNotIn_ne hTTmp 2)).trans hTC
    have okPv10 := indOk hns10 hPvLt
    have ⟨okA10, okB10⟩ := indCommSlotOk hmTbl (indOk hns10 hBvLt) (indOk hns10 hTblLt)
    obtain ⟨st10, hpc11⟩ := ind_step_addM hwf hcode hs10 hpc10 (lt_of_add_lt1 hst13) hsz hhi10
      okPv10 okA10 okB10
    have hAdd10 : getSlotD hi10 a10 + getSlotD hi10 b10 = pv := by
      rcases indCommArg?_spec hmTbl with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩
      · rw [h10Bv, h10T, UInt64.add_comm]
      · rw [h10Bv, h10T]
    rw [hAdd10] at st10
    obtain ⟨hi11, h11eq, hsz11', hg11⟩ := setSlot_opaque (v := pv) okPv10 hhi10
    rw [← h11eq] at st10; clear h11eq; have hsz11 := hsz11'.trans hsz10'
    have ⟨hhi11, hns11⟩ := indMetaSz hsz11 hhi hns; have okBvv11 := indOk hns11 hBvvLt
    have h11Pv : getSlotD hi11 sPv = pv := by rw [hg11, indIte_eq]
    have hfit2 : (getSlotD hi11 sPv).toUSize.toNat < mem.size := by
      rw [h11Pv]; exact indAddr1Ok_lt hsz h2
    obtain ⟨st11, hpc12⟩ := ind_step_ld1 hwf hcode hs11 hpc11 (lt_of_add_lt1 hst13) hsz hhi11
      okBvv11 (indOk hns11 hPvLt) hfit2
    rw [ld1_off_congr (congrArg UInt64.toUSize h11Pv) hfit2 (indAddr1Ok_lt hsz h2)] at st11
    obtain ⟨hi12, h12eq, hsz12', hg12⟩ := setSlot_opaque (v := bvv) okBvv11 hhi11
    rw [← h12eq] at st11; clear h12eq; have hsz12 := hsz12'.trans hsz11
    have ⟨hhi12, hns12⟩ := indMetaSz hsz12 hhi hns
    have h12Pres : ∀ s : Slot, s ≠ sW → s ≠ sPrev → s ≠ sVis → s ≠ sNxt → s ≠ sWb → s ≠ sP0 →
        s ≠ sP1 → s ≠ sBv → s ≠ sPv → s ≠ sBvv →
        (bLive.getD s.toNat false = true ∨ eLive.getD s.toNat false = true) →
        getSlotD hi12 s = getSlotD hiC s :=
      fun s hW hPr hVi hN hWb' hP0' hP1' hBv' hPv' hBvv' hlv => by
        have hN10 : ∀ u ∈ [sW, sPrev, sVis, sNxt, sWb, sP0, sP1, sBv, sPv, sBvv], s ≠ u := by
          intro u hu; simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
          rcases hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
        rw [hg12, indIte_ne hBvv', hg11, indIte_ne hPv']
        exact h10Pres s hVi hN hWb' hP0' hP1' hBv' (indLink_ne_dead hN10 hWpD hlv)
          (indLink_ne_dead hN10 hA0D hlv) (indLink_ne_dead hN10 hA1D hlv)
    have g12 : ∀ s, s ≠ sBvv → s ≠ sPv → getSlotD hi12 s = getSlotD hi10 s :=
      fun s h1 h2 => by rw [hg12, indIte_ne h1, hg11, indIte_ne h2]
    have h12W := (g12 _ (indDist_ne hPw 0 9) (indDist_ne hPw 0 8)).trans h10W
    have h12Pr : getSlotD hi12 sPrev = getSlotD hiC sPrev :=
      (g12 _ (indDist_ne hPw 1 9) (indDist_ne hPw 1 8)).trans
        (h10Pres sPrev (indDist_ne hPw 1 2) (indDist_ne hPw 1 3) (indDist_ne hPw 1 4)
          (indDist_ne hPw 1 5) (indDist_ne hPw 1 6) (indDist_ne hPw 1 7)
          (indNotIn_ne hWpI 1).symm (indNotIn_ne hA0I 1).symm (indNotIn_ne hA1I 1).symm)
    have h12Vis := (g12 _ (indDist_ne hPw 2 9) (indDist_ne hPw 2 8)).trans h10Vis
    have h12Nxt := (g12 _ (indDist_ne hPw 3 9) (indDist_ne hPw 3 8)).trans h10Nxt
    have h12Wb := (g12 _ (indDist_ne hPw 4 9) (indDist_ne hPw 4 8)).trans h10Wb
    have h12P0 := (g12 _ (indDist_ne hPw 5 9) (indDist_ne hPw 5 8)).trans h10P0
    have h12P1 := (g12 _ (indDist_ne hPw 6 9) (indDist_ne hPw 6 8)).trans h10P1
    have h12Bv := (g12 _ (indDist_ne hPw 7 9) (indDist_ne hPw 7 8)).trans h10Bv
    have h12Pv : getSlotD hi12 sPv = pv := by rw [hg12, indIte_ne (indDist_ne hPw 8 9), h11Pv]
    have h12Bvv : getSlotD hi12 sBvv = bvv := by rw [hg12, indIte_eq]
    obtain ⟨st12, hpc13⟩ := ind_step_jeqI hwf hcode hs12 hpc12 hst13 hsz hhi12 (indOk hns12 hBvvLt)
    rw [h12Bvv] at st12
    have hrun' : (if (bvv == imm) = true then
        if (nxt == sent) = true then
          some ⟨true, getSlotD hiC sW, getSlotD hiC sPrev, vis1, nxt, wb, p0, p1, bv, pv, bvv⟩
        else indLink32U8Core false linkVal tblVal mask imm sent none mem hsz f nxt
          (getSlotD hiC sW) vis1
      else some ⟨false, getSlotD hiC sW, getSlotD hiC sPrev, vis1, nxt, wb, p0, p1, bv, pv, bvv⟩)
      = some r := hrun
    by_cases heqI : (bvv == imm) = true
    · rw [ite_eq_left heqI] at st12 hrun'
      have h012 : LocalSteps P pcC hiC mem contPc.toUSize hi12 mem :=
        ((hst09.trans st10).trans st11).trans st12
      have hpcCont : contPc.toUSize.toNat = fn.entry.toNat + (contPc.toNat - fn.entry.toNat) := by
        rw [UInt32.toNat_toUSize]; exact (Nat.add_sub_of_le hContLe).symm
      obtain ⟨stc0, hpcC1⟩ := ind_step_jeqI hwf hcode hc0 hpcCont (lt_of_add_lt hCont3)
        hsz hhi12 (indOk hns12 hNxtLt)
      rw [h12Nxt] at stc0
      by_cases hsent : (nxt == sent) = true
      · rw [ite_eq_left hsent] at stc0 hrun'; injection hrun' with hr; subst hr
        exact ⟨endPc.toUSize, hi12,
          by rw [UInt32.toNat_toUSize]; exact (Nat.add_sub_of_le hEndLe).symm,
          h012.trans stc0, hsz12, h12W, h12Pr, h12Vis, h12Nxt, h12Wb, h12P0, h12P1, h12Bv, h12Pv,
          h12Bvv, h12Pres⟩
      · rw [ite_eq_right hsent] at stc0 hrun'
        obtain ⟨hi14, hbk, hsz14', hg14⟩ := indLink_backedge_local hwf hcode hc1 hc2 hc3
          hCont3 hpcC1 hsz hhi12 hns12 hWLt hPrevLt hNxtLt hNxtPr h12W h12Nxt
        have h14L : getSlotD hi14 sLink = linkVal := by
          rw [hg14, indIte_ne (indDist_ne hPw 10 0), indIte_ne (indDist_ne hPw 10 1),
            hg12, indIte_ne (indDist_ne hPw 10 9), hg11, indIte_ne (indDist_ne hPw 10 8),
            h10Pres sLink (indDist_ne hPw 10 2) hLNxt (indDist_ne hPw 10 4) hLP0
              (indDist_ne hPw 10 6) (indDist_ne hPw 10 7)
              (indNotIn_ne hLTmp 0) (indNotIn_ne hLTmp 1) (indNotIn_ne hLTmp 2), hLC]
        have h14T : getSlotD hi14 sTbl = tblVal := by
          rw [hg14, indIte_ne (indDist_ne hPw 11 0), indIte_ne (indDist_ne hPw 11 1),
            hg12, indIte_ne (indDist_ne hPw 11 9), hg11, indIte_ne (indDist_ne hPw 11 8), h10T]
        obtain ⟨pcE, hiE, hpcE, hstRest, hszE, hWE, hPrE, hViE, hNE, hWbE, hP0E, hP1E,
          hBvE, hPvE, hBvvE, hRestP⟩ :=
          ih backPc.toUSize hi14 (hsz14'.trans hsz12) (by rw [UInt32.toNat_toUSize, hBkEq])
            h14L h14T r (by rw [hg14, indIte_eq, hg14, indIte_ne hPrW, indIte_eq,
              hg14, indIte_ne hVisW, indIte_ne hVisPr, h12Vis]; exact hrun')
        exact ⟨pcE, hiE, hpcE, ((h012.trans stc0).trans hbk).trans hstRest,
          hszE, hWE, hPrE, hViE, hNE, hWbE, hP0E, hP1E, hBvE, hPvE, hBvvE,
          fun s hW hPr hVi hN hWb' hP0' hP1' hBv' hPv' hBvv' hlv =>
            (hRestP s hW hPr hVi hN hWb' hP0' hP1' hBv' hPv' hBvv' hlv).trans (by
              rw [hg14, indIte_ne hW, indIte_ne hPr]
              exact h12Pres s hW hPr hVi hN hWb' hP0' hP1' hBv' hPv' hBvv' hlv)⟩
    · rw [ite_eq_right heqI] at st12 hrun'; injection hrun' with hr; subst hr
      exact ⟨pcC + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1, hi12, hpc13,
        ((hst09.trans st10).trans st11).trans st12, hsz12, h12W, h12Pr, h12Vis, h12Nxt, h12Wb,
        h12P0, h12P1, h12Bv, h12Pv, h12Bvv, h12Pres⟩
private theorem execIndLink32U8Hi_ok_elim {d : IndLink32U8Desc} {hi mem hi' mem' : ByteArray}
    {hhi : hi.size < USize.size} {nextOff : Nat}
    (hexec : execIndLink32U8Hi d hi mem hhi = .ok nextOff hi' mem') :
    ∃ (hsz : mem.size < USize.size)
      (okW : Frame.SlotOk hi d.sW) (okPr : Frame.SlotOk hi d.sPrev)
      (okVi : Frame.SlotOk hi d.sVis) (okL : Frame.SlotOk hi d.sLink)
      (okT : Frame.SlotOk hi d.sTbl) (skip? : Option UInt64) (r : IndLinkRes),
      (match d.sSkip? with
        | none => skip? = none
        | some sSk => ∃ okSk : Frame.SlotOk hi sSk, skip? = some (Frame.get hi sSk okSk hhi)) ∧
      indLink32U8Core d.isTopTested (Frame.get hi d.sLink okL hhi) (Frame.get hi d.sTbl okT hhi)
        d.mask d.imm d.sent skip? mem hsz 65536 (Frame.get hi d.sW okW hhi)
        (Frame.get hi d.sPrev okPr hhi) (Frame.get hi d.sVis okVi hhi) = some r ∧
      mem' = mem ∧ hi'.size = hi.size ∧
      if r.isEnd && d.isTopTested then
        nextOff = d.endOff ∧
        ∀ s, getSlotD hi' s =
          if s = d.sVis then r.vis else if s = d.sPrev then r.prev else if s = d.sW then r.w
          else getSlotD hi s
      else
        nextOff = (if r.isEnd then d.endOff else d.breakOff) ∧
        ∀ s, getSlotD hi' s =
          if d.sBvv? = some s then r.bvv
          else if d.sPv? = some s then r.pv
          else if d.sBv? = some s then r.bv
          else if s = d.sP1 then r.p1 else if s = d.sP0 then r.p0
          else if s = d.sWb then r.wb else if s = d.sNxt then r.nxt
          else if s = d.sVis then r.vis else if s = d.sPrev then r.prev
          else if s = d.sW then r.w else getSlotD hi s := by
  unfold execIndLink32U8Hi at hexec
  refine ok_dite10 hexec fun hsz okW okPr okVi okL okT _ _ _ _ hexec => ?_
  extract_lets skip?? w0 prev0 vis0 link tbl at hexec
  have hSkProp : ∀ skip?, skip?? = some skip? →
      match d.sSkip? with
      | none => skip? = none
      | some sSk => ∃ okSk : Frame.SlotOk hi sSk, skip? = some (Frame.get hi sSk okSk hhi) := by
    intro skip? hEq; dsimp only [skip??] at hEq
    cases hs : d.sSkip? with
    | none => rw [hs] at hEq; injection hEq with h; exact h.symm
    | some sSk =>
      rw [hs] at hEq; dsimp only at hEq
      by_cases hOk : sSk.toNat * 8 + 7 < hi.size
      · rw [dite_eq_left hOk] at hEq; injection hEq with h; exact ⟨hOk, h.symm⟩
      · rw [dite_eq_right hOk] at hEq; cases hEq
  revert hexec; generalize hSkEq : skip?? = skO
  cases skO with
  | none => intro h; cases h
  | some skip? =>
    intro hexec; dsimp (config := { zeta := false }) only at hexec
    have hSk := hSkProp skip? hSkEq
    cases hcore : indLink32U8Core d.isTopTested link tbl d.mask d.imm d.sent skip? mem hsz 65536
        w0 prev0 vis0 with
    | none => rw [hcore] at hexec; cases hexec
    | some r =>
      rw [hcore] at hexec; dsimp (config := { zeta := false }) only at hexec
      by_cases hTop : (r.isEnd && d.isTopTested) = true
      · rw [ite_eq_left hTop] at hexec; extract_lets r1 r2 r3 at hexec
        injection hexec with hnx hhi' hmem'
        refine ⟨hsz, okW, okPr, okVi, okL, okT, skip?, r, hSk, hcore, hmem'.symm, hhi' ▸ r3.2, ?_⟩
        rw [ite_eq_left hTop]
        exact ⟨hnx.symm, fun s => by rw [← hhi']; exact indSet_step (indSet_step getSlotD_indSetSz)⟩
      · rw [ite_eq_right hTop] at hexec; obtain ⟨_, hexec⟩ := dite_ok_elim hexec
        extract_lets hsBv hsPv hsBvv r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 at hexec
        injection hexec with hnx hhi' hmem'
        refine ⟨hsz, okW, okPr, okVi, okL, okT, skip?, r, hSk, hcore, hmem'.symm, hhi' ▸ r10.2, ?_⟩
        rw [ite_eq_right hTop]; refine ⟨hnx.symm, fun s => ?_⟩
        have g7 : getSlotD r7.1 s = if s = d.sP1 then r.p1 else if s = d.sP0 then r.p0
            else if s = d.sWb then r.wb else if s = d.sNxt then r.nxt else if s = d.sVis then r.vis
            else if s = d.sPrev then r.prev else if s = d.sW then r.w else getSlotD hi s :=
          indSet_step (indSet_step (indSet_step (indSet_step
            (indSet_step (indSet_step getSlotD_indSetSz)))))
        have g8 : getSlotD r8.1 s = if d.sBv? = some s then r.bv else getSlotD r7.1 s := by
          dsimp only [r8]; split
          · rename_i hN; rw [hN, ite_eq_right (fun h => nomatch h)]
          · rename_i t hB; rw [getSlotD_indSetSz, hB]; exact ite_eq_some
        have g9 : getSlotD r9.1 s = if d.sPv? = some s then r.pv else getSlotD r8.1 s := by
          dsimp only [r9]; split
          · rename_i hN; rw [hN, ite_eq_right (fun h => nomatch h)]
          · rename_i t hP; rw [getSlotD_indSetSz, hP]; exact ite_eq_some
        have g10 : getSlotD r10.1 s = if d.sBvv? = some s then r.bvv else getSlotD r9.1 s := by
          dsimp only [r10]; split
          · rename_i hN; rw [hN, ite_eq_right (fun h => nomatch h)]
          · rename_i t hV; rw [getSlotD_indSetSz, hV]; exact ite_eq_some
        rw [← hhi', g10, g9, g8, g7]
private theorem checkIndLink32U8D1_local {P : Prog} {fn : FnInfo} {slice : Array Instr}
    {liveIn : Array (Array Bool)} {st : Nat} {d : IndLink32U8Desc} {pc : USize}
    {hi hi' mem mem' : ByteArray} {nextOff : Nat} (hwf : Prog.wf P = true)
    (hcode : IndCode P fn slice) (hd1 : checkIndLink32U8D1At fn slice liveIn st = some d)
    (hsz : mem.size < USize.size) (hhi : hi.size < USize.size)
    (hns : fn.numSlots.toNat * 8 ≤ hi.size) (hpc : pc.toNat = fn.entry.toNat + d.headerOff)
    (hexec : execIndLink32U8Hi d hi mem hhi = .ok nextOff hi' mem') :
    mem' = mem ∧ ∃ pcEnd hiEnd, pcEnd.toNat = fn.entry.toNat + nextOff ∧
      LocalSteps P pc hi mem pcEnd hiEnd mem ∧
      FrameLiveAgree fn.numSlots (liveIn.getD nextOff #[]) hiEnd hi' := by
  obtain ⟨_, okW, okPr, okVi, okL, okT, skip?, res, hSk, hcore, hmem', hhi'Sz, hpost⟩ :=
    execIndLink32U8Hi_ok_elim hexec
  have hcoreD : indLink32U8Core d.isTopTested (getSlotD hi d.sLink) (getSlotD hi d.sTbl)
      d.mask d.imm d.sent skip? mem hsz 65536 (getSlotD hi d.sW) (getSlotD hi d.sPrev)
      (getSlotD hi d.sVis) = some res := by
    rw [getSlotD_eq okL hhi, getSlotD_eq okT hhi, getSlotD_eq okW hhi,
      getSlotD_eq okPr hhi, getSlotD_eq okVi hhi]; exact hcore
  clear hexec hcore okW okPr okVi okL okT
  refine checkIndLink32U8D1At_spec hd1 fun sW sPrev sVis sLink sTbl sNxt sWb sP0 sP1 sBv sPv
      sBvv tWp tA0 tA1 _ a10 b10 mask imm sent contPc endPc backPc
      hst13 hContLe hCont3 hBkEq hEndLe hpref hs10 hs11 hs12 hmTbl hc0 hc1 hc2 hc3 hcond hdEq => ?_
  rw [hdEq] at hpc hSk hcoreD hpost; dsimp only at hpc hSk hcoreD hpost
  subst hSk; clear hdEq hd1; unfold indLinkD1Cond at hcond
  refine lba2 hcond fun h1 hDead => lba2 h1 fun h2 hDisj => lba2 h2 fun hSzs hBds => ?_
  simp only [Bool.and_eq_true, beq_iff_eq] at hSzs; rcases hSzs with ⟨⟨_, hBLvSz⟩, hELvSz⟩
  refine lba2 hDisj fun h3 hA1I => lba2 h3 fun h4 hA0I => lba2 h4 fun h5 hWpI =>
    lba2 h5 fun h6 hTTmp => lba2 h6 fun hPw hLTmp => ?_
  rw [Bool.and_false, ite_eq_right (by decide)] at hpost
  obtain ⟨hnx, hget⟩ := hpost; subst hnx; subst hmem'
  obtain ⟨pcE, hiE, hpcE, hstE, hszE, hWE, hPrE, hViE, hNE, hWbE, hP0E, hP1E, hBvE, hPvE,
    hBvvE, hPE⟩ := indLink32U8D1_loop hwf hcode hst13 hContLe hCont3 hBkEq hEndLe hpref hs10
      hs11 hs12 hmTbl hc0 hc1 hc2 hc3 hsz hhi hns hBds hPw hLTmp hTTmp hWpI hA0I hA1I hDead
      65536 pc hi rfl hpc rfl rfl res hcoreD
  refine ⟨rfl, pcE, hiE, hpcE, hstE,
    ind_frameLiveAgree_of_getSlotD (by cases res.isEnd; exact hBLvSz; exact hELvSz)
      (hszE.symm ▸ hns) (hszE.symm ▸ hhi) (hhi'Sz.symm ▸ hns) (hhi'Sz.symm ▸ hhi)
      fun s _ hlv => ?_⟩
  rw [hget s]; symm
  refine ite_some_slot_elim (fun h => h ▸ hBvvE.symm) fun h10 =>
    ite_some_slot_elim (fun h => h ▸ hPvE.symm) fun h9 =>
    ite_some_slot_elim (fun h => h ▸ hBvE.symm) fun h8 =>
    ite_slot_elim (fun h => h ▸ hP1E.symm) fun h7 =>
    ite_slot_elim (fun h => h ▸ hP0E.symm) fun h6 =>
    ite_slot_elim (fun h => h ▸ hWbE.symm) fun h5 =>
    ite_slot_elim (fun h => h ▸ hNE.symm) fun h4 =>
    ite_slot_elim (fun h => h ▸ hViE.symm) fun h3 =>
    ite_slot_elim (fun h => h ▸ hPrE.symm) fun h2 =>
    ite_slot_elim (fun h => h ▸ hWE.symm) fun h1 => Eq.symm
      (hPE s h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 (by
        cases he : res.isEnd <;> rw [he] at hlv; exact Or.inl hlv; exact Or.inr hlv))
private theorem indLink32U8D2_loop {P : Prog} {fn : FnInfo} {slice : Array Instr}
    {bLive eLive : Array Bool} {st : Nat}
    {sW sPrev sVis sLink sTbl sSkip sNxt sWb sP0 sP1 tWp tA0 tA1 tWp2 tBv tBvv a10 b10 : Slot}
    {mask imm sent linkVal tblVal skipVal : UInt64} {bodyPc breakPc1 backPc : UInt32}
    {hiSz : Nat} {mem : ByteArray} (hwf : Prog.wf P = true) (hcode : IndCode P fn slice)
    (hst1 : st + 1 < slice.size) (hBodyLe : fn.entry.toNat ≤ bodyPc.toNat)
    (hBt15 : bodyPc.toNat - fn.entry.toNat + 15 < slice.size)
    (hBkEq : backPc.toNat = fn.entry.toNat + st) (hBrkLe : fn.entry.toNat ≤ breakPc1.toNat)
    (hsHdr : slice[st]? = some (.jneI sW sent bodyPc))
    (hpref : matchIndLinkPrefix slice (bodyPc.toNat - fn.entry.toNat) =
      some (sW, sVis, sLink, sNxt, sWb, sP0, sP1, tBv, tWp, mask, tA0, tA1, tWp2))
    (hb10 : slice[bodyPc.toNat - fn.entry.toNat + 10]? = some (.jeq a10 b10 breakPc1))
    (hb11 : slice[bodyPc.toNat - fn.entry.toNat + 11]? = some (.ld1x tBvv sTbl tBv 0 255))
    (hb12 : slice[bodyPc.toNat - fn.entry.toNat + 12]? = some (.jneI tBvv imm breakPc1))
    (hb13 : slice[bodyPc.toNat - fn.entry.toNat + 13]? = some (.mov sPrev sW))
    (hb14 : slice[bodyPc.toNat - fn.entry.toNat + 14]? = some (.mov sW sNxt))
    (hb15 : slice[bodyPc.toNat - fn.entry.toNat + 15]? = some (.jmp backPc))
    (hmSkip : indCommArg? a10 b10 tBv = some sSkip)
    (hsz : mem.size < USize.size) (hhi : hiSz < USize.size) (hns : fn.numSlots.toNat * 8 ≤ hiSz)
    (hBds : (([sW, sPrev, sVis, sNxt, sWb, sP0, sP1].all (·.toNat < fn.numSlots.toNat) &&
        [sLink, sTbl, sSkip].all (·.toNat < fn.numSlots.toNat)) &&
      [tWp, tA0, tA1, tBv, tBvv].all (·.toNat < fn.numSlots.toNat)) = true)
    (hDisj : ((((((indSlotsAllDistinct [sW, sPrev, sVis, sNxt, sWb, sP0, sP1] &&
        [sLink, sTbl, sSkip].all (fun s =>
          indSlotNotIn s [sW, sPrev, sVis, sNxt, sWb, sP0, sP1] &&
          indSlotNotIn s [tWp, tA0, tA1, tBv, tBvv])) &&
        indSlotNotIn tWp [sW, sPrev, sVis, sNxt, sWb, sP0, sP1]) &&
        indSlotNotIn tA0 [sW, sPrev, sVis, tWp, sP0]) &&
        indSlotNotIn tA1 [sW, sPrev, sVis, tWp, sP0, sNxt, sP1]) &&
        indSlotNotIn tBv [sW, sPrev, sVis, sNxt, sWb, sP0, sP1]) &&
        indSlotNotIn tBvv [sW, sPrev, sVis, sNxt, sWb, sP0, sP1]) = true)
    (hDead : ([tWp, tA0, tA1, tBv, tBvv].all (fun t =>
        [sW, sPrev, sVis, sNxt, sWb, sP0, sP1].contains t ||
        (!(bLive.getD t.toNat false) && !(eLive.getD t.toNat false))) &&
      !(eLive.getD sNxt.toNat false) && !(eLive.getD sWb.toNat false) &&
      !(eLive.getD sP0.toNat false) && !(eLive.getD sP1.toNat false)) = true) :
    ∀ (fuel : Nat) (pcC : USize) (hiC : ByteArray),
      hiC.size = hiSz → pcC.toNat = fn.entry.toNat + st →
      getSlotD hiC sLink = linkVal → getSlotD hiC sTbl = tblVal → getSlotD hiC sSkip = skipVal →
      ∀ (r : IndLinkRes), indLink32U8Core true linkVal tblVal mask imm sent (some skipVal) mem hsz
        fuel (getSlotD hiC sW) (getSlotD hiC sPrev) (getSlotD hiC sVis) = some r →
      ∃ pcEnd hiEnd,
        pcEnd.toNat = fn.entry.toNat + (if r.isEnd then st + 1 else
          breakPc1.toNat - fn.entry.toNat) ∧
        LocalSteps P pcC hiC mem pcEnd hiEnd mem ∧ hiEnd.size = hiSz ∧
        getSlotD hiEnd sW = r.w ∧ getSlotD hiEnd sPrev = r.prev ∧ getSlotD hiEnd sVis = r.vis ∧
        (r.isEnd = false → getSlotD hiEnd sNxt = r.nxt ∧ getSlotD hiEnd sWb = r.wb ∧
          getSlotD hiEnd sP0 = r.p0 ∧ getSlotD hiEnd sP1 = r.p1) ∧
        (∀ s : Slot, s ≠ sW → s ≠ sPrev → s ≠ sVis →
          (r.isEnd = false → s ≠ sNxt ∧ s ≠ sWb ∧ s ≠ sP0 ∧ s ≠ sP1) →
          (if r.isEnd then eLive else bLive).getD s.toNat false = true →
          getSlotD hiEnd s = getSlotD hiC s) := by
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_cons, List.all_nil,
    Bool.and_true] at hBds hDisj
  rcases hBds with ⟨⟨⟨hWLt, hPrevLt, hVisLt, hNxtLt, hWbLt, hP0Lt, hP1Lt⟩,
    hLinkLt, hTblLt, hSkipLt⟩, hWpLt, hA0Lt, hA1Lt, hBvLt, hBvvLt⟩
  rcases hDisj with ⟨⟨⟨⟨⟨⟨hPw, ⟨hLO, hLT⟩, ⟨hTO, hTT⟩, ⟨hSkO, hSkT⟩⟩, hWpO⟩, hA0I⟩, hA1I⟩,
    hBvO⟩, hBvvO⟩
  simp only [List.all_cons, List.all_nil, Bool.and_true] at hDead
  refine lba5 hDead fun hTmps hNxtED hWbED hP0ED hP1ED => ?_
  simp only [Bool.and_eq_true] at hTmps
  rcases hTmps with ⟨hWpD, hA0D, hA1D, hBvD, hBvvD⟩
  have hLT3 := indSlotNotIn_take 3 hLT; have hNxtPr := indDist_ne hPw 3 1
  have hPrW := indDist_ne hPw 1 0; have hVisW := indDist_ne hPw 2 0
  have hVisPr := indDist_ne hPw 2 1
  intro fuel; induction fuel with
  | zero => intro _ _ _ _ _ _ _ _ h; cases h
  | succ f ih =>
    intro pcC hiC hszC hpcC hLC hTC hSkC r hrun
    have ⟨hhiC, hnsC⟩ := indMetaSz hszC hhi hns
    unfold indLink32U8Core at hrun; rw [Bool.true_and] at hrun
    obtain ⟨stHdr, hpcEnd1⟩ := ind_step_jneI hwf hcode hsHdr hpcC hst1 hsz hhiC (indOk hnsC hWLt)
    by_cases hsent : (getSlotD hiC sW == sent) = true
    · rw [ite_eq_left hsent] at hrun; injection hrun with hr; subst hr
      have hneF : (getSlotD hiC sW != sent) = false := by rw [bne, hsent]; rfl
      rw [hneF, ite_eq_right (by decide)] at stHdr
      exact ⟨pcC + 1, hiC, hpcEnd1, stHdr, hszC, rfl, rfl, rfl, (fun h => by cases h),
        fun _ _ _ _ _ _ => rfl⟩
    · have hsentF : (getSlotD hiC sW == sent) = false := Bool.eq_false_iff.mpr hsent
      rw [ite_eq_right hsent] at hrun
      have hneT : (getSlotD hiC sW != sent) = true := by rw [bne, hsentF]; rfl
      rw [hneT, ite_eq_left rfl] at stHdr
      obtain ⟨h0, hrun⟩ := dite_opt_some hrun; obtain ⟨h1, hrun⟩ := dite_opt_some hrun
      have hpcB0 : bodyPc.toUSize.toNat = fn.entry.toNat + (bodyPc.toNat - fn.entry.toNat) := by
        rw [UInt32.toNat_toUSize]; exact (Nat.add_sub_of_le hBodyLe).symm
      obtain ⟨hi10, hst09, hpc10, hsz10, h10W, h10Vis, h10Nxt, h10Wb, h10P0, h10P1, h10Bv,
        h10Pres⟩ := matchIndLinkPrefix_local hwf hcode hpref (lt_of_add_lt hBt15) hsz hhiC hnsC
          hpcB0 hLC ⟨hWLt, hVisLt, hLinkLt, hNxtLt, hWbLt, hP0Lt, hP1Lt, hBvLt, hWpLt, hA0Lt, hA1Lt⟩
          hPw hBvO ⟨hLT3, indNotIn_ne hLO 3, indNotIn_ne hLO 5⟩ hWpO hA0I hA1I h0 h1
      have hsz10' := hsz10.trans hszC; have ⟨hhi10, hns10⟩ := indMetaSz hsz10' hhi hns
      let wp0 := (getSlotD hiC sW <<< 1) &&& 0xffffffff; let p0 := linkVal + (wp0 <<< 2)
      let nxt := ld4 mem p0.toUSize (indAddr4Ok_lt hsz h0) hsz
      let wp1 := (wp0 + 1) &&& 0xffffffff; let p1 := linkVal + (wp1 <<< 2)
      let wb := ld4 mem p1.toUSize (indAddr4Ok_lt hsz h1) hsz
      let vis1 := getSlotD hiC sVis + 1; let bv := wb &&& mask
      have h10Pr : getSlotD hi10 sPrev = getSlotD hiC sPrev :=
        h10Pres sPrev (indDist_ne hPw 1 2) (indDist_ne hPw 1 3) (indDist_ne hPw 1 4)
          (indDist_ne hPw 1 5) (indDist_ne hPw 1 6) (indNotIn_ne hBvO 1).symm
          (indNotIn_ne hWpO 1).symm (indNotIn_ne hA0I 1).symm (indNotIn_ne hA1I 1).symm
      have h10Sk : getSlotD hi10 sSkip = skipVal :=
        (h10Pres sSkip (indNotIn_ne hSkO 2) (indNotIn_ne hSkO 3) (indNotIn_ne hSkO 4)
          (indNotIn_ne hSkO 5) (indNotIn_ne hSkO 6) (indNotIn_ne hSkT 3)
          (indNotIn_ne hSkT 0) (indNotIn_ne hSkT 1) (indNotIn_ne hSkT 2)).trans hSkC
      have h10T : getSlotD hi10 sTbl = tblVal :=
        (h10Pres sTbl (indNotIn_ne hTO 2) (indNotIn_ne hTO 3) (indNotIn_ne hTO 4)
          (indNotIn_ne hTO 5) (indNotIn_ne hTO 6) (indNotIn_ne hTT 3)
          (indNotIn_ne hTT 0) (indNotIn_ne hTT 1) (indNotIn_ne hTT 2)).trans hTC
      have h10L : getSlotD hi10 sLink = linkVal :=
        (h10Pres sLink (indNotIn_ne hLO 2) (indNotIn_ne hLO 3) (indNotIn_ne hLO 4)
          (indNotIn_ne hLO 5) (indNotIn_ne hLO 6) (indNotIn_ne hLT 3)
          (indNotIn_ne hLT 0) (indNotIn_ne hLT 1) (indNotIn_ne hLT 2)).trans hLC
      have mkN7 : ∀ {s : Slot}, s ≠ sW → s ≠ sPrev → s ≠ sVis → s ≠ sNxt → s ≠ sWb → s ≠ sP0 →
          s ≠ sP1 → ∀ u ∈ [sW, sPrev, sVis, sNxt, sWb, sP0, sP1], s ≠ u := by
        intro s hW hPr hVi hN hWb' hP0' hP1' u hu
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
      have h10PresLive : ∀ s : Slot, s ≠ sW → s ≠ sPrev → s ≠ sVis → s ≠ sNxt → s ≠ sWb →
          s ≠ sP0 → s ≠ sP1 → (bLive.getD s.toNat false = true ∨ eLive.getD s.toNat false = true) →
          getSlotD hi10 s = getSlotD hiC s := fun s hW hPr hVi hN hWb' hP0' hP1' hlv =>
        have hN7 := mkN7 hW hPr hVi hN hWb' hP0' hP1'
        h10Pres s hVi hN hWb' hP0' hP1' (indLink_ne_dead hN7 hBvD hlv)
          (indLink_ne_dead hN7 hWpD hlv) (indLink_ne_dead hN7 hA0D hlv)
          (indLink_ne_dead hN7 hA1D hlv)
      have okBv10 := indOk hns10 hBvLt
      have ⟨okA10, okB10⟩ := indCommSlotOk hmSkip okBv10 (indOk hns10 hSkipLt)
      obtain ⟨stb10, hpc11⟩ := ind_step_jeq hwf hcode hb10 hpc10 (lt_of_add_lt1 hBt15) hsz hhi10
        okA10 okB10
      have hjeqSk : (getSlotD hi10 a10 == getSlotD hi10 b10) = (bv == skipVal) := by
        rcases indCommArg?_spec hmSkip with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩
        · rw [h10Bv, h10Sk]
        · rw [h10Bv, h10Sk, u64_beq_comm]
      rw [hjeqSk] at stb10
      have hrun' : (if (bv == skipVal) = true then
          some ⟨false, getSlotD hiC sW, getSlotD hiC sPrev, vis1, nxt, wb, p0, p1, bv, 0, 0⟩
        else if h2 : indAddr1Ok mem.size.toUInt64 (tblVal + bv) = true then
          let bvv := ld1 mem (tblVal + bv).toUSize (indAddr1Ok_lt hsz h2)
          if (bvv != imm) = true then
            some ⟨false, getSlotD hiC sW, getSlotD hiC sPrev, vis1, nxt, wb, p0, p1, bv,
              tblVal + bv, bvv⟩
          else indLink32U8Core true linkVal tblVal mask imm sent (some skipVal) mem hsz f nxt
            (getSlotD hiC sW) vis1
        else none) = some r := hrun
      by_cases hsk : (bv == skipVal) = true
      · rw [ite_eq_left hsk] at stb10 hrun'; injection hrun' with hr; subst hr
        refine ⟨breakPc1.toUSize, hi10,
          by rw [UInt32.toNat_toUSize]; exact (Nat.add_sub_of_le hBrkLe).symm,
          (stHdr.trans hst09).trans stb10, hsz10', h10W, h10Pr, h10Vis,
          fun _ => ⟨h10Nxt, h10Wb, h10P0, h10P1⟩, fun s hW hPr hVi hRest hlv => by
            obtain ⟨hN, hWb', hP0', hP1'⟩ := hRest rfl
            exact h10PresLive s hW hPr hVi hN hWb' hP0' hP1' (Or.inl hlv)⟩
      · rw [ite_eq_right hsk] at stb10 hrun'; obtain ⟨h2, hrun'⟩ := dite_opt_some hrun'
        have okBvv10 := indOk hns10 hBvvLt
        have hfit2 : (getSlotD hi10 sTbl + getSlotD hi10 tBv).toUSize.toNat < mem.size := by
          rw [h10T, h10Bv]; exact indAddr1Ok_lt hsz h2
        obtain ⟨stb11, hpc12⟩ := ind_step_ld1x hwf hcode hb11 hpc11 (lt_of_add_lt1 hBt15)
          hsz hhi10 okBvv10 (indOk hns10 hTblLt) okBv10 hfit2
        let bvv := ld1 mem (tblVal + bv).toUSize (indAddr1Ok_lt hsz h2)
        rw [ld1_off_congr (by rw [h10T, h10Bv]) hfit2 (indAddr1Ok_lt hsz h2)] at stb11
        obtain ⟨hi11, h11eq, hsz11', hg11⟩ := setSlot_opaque (v := bvv) okBvv10 hhi10
        rw [← h11eq] at stb11; clear h11eq; have hsz11 := hsz11'.trans hsz10'
        have ⟨hhi11, hns11⟩ := indMetaSz hsz11 hhi hns
        obtain ⟨stb12, hpc13⟩ := ind_step_jneI hwf hcode hb12 hpc12 (lt_of_add_lt1 hBt15)
          hsz hhi11 (indOk hns11 hBvvLt)
        rw [hg11, indIte_eq] at stb12
        have g11 : ∀ s, s ≠ tBvv → getSlotD hi11 s = getSlotD hi10 s :=
          fun s h => by rw [hg11, indIte_ne h]
        have h11W := (g11 _ (indNotIn_ne hBvvO 0).symm).trans h10W
        have h11Pr := (g11 _ (indNotIn_ne hBvvO 1).symm).trans h10Pr
        have h11Vis := (g11 _ (indNotIn_ne hBvvO 2).symm).trans h10Vis
        have h11Nxt := (g11 _ (indNotIn_ne hBvvO 3).symm).trans h10Nxt
        have h11Wb := (g11 _ (indNotIn_ne hBvvO 4).symm).trans h10Wb
        have h11P0 := (g11 _ (indNotIn_ne hBvvO 5).symm).trans h10P0
        have h11P1 := (g11 _ (indNotIn_ne hBvvO 6).symm).trans h10P1
        have h11PresLive : ∀ s : Slot, s ≠ sW → s ≠ sPrev → s ≠ sVis → s ≠ sNxt → s ≠ sWb →
            s ≠ sP0 → s ≠ sP1 → (bLive.getD s.toNat false = true ∨ eLive.getD s.toNat false = true)
            → getSlotD hi11 s = getSlotD hiC s := fun s hW hPr hVi hN hWb' hP0' hP1' hlv => by
          rw [hg11, indIte_ne (indLink_ne_dead (mkN7 hW hPr hVi hN hWb' hP0' hP1') hBvvD hlv)]
          exact h10PresLive s hW hPr hVi hN hWb' hP0' hP1' hlv
        have hrun2 : (if (bvv != imm) = true then
            some ⟨false, getSlotD hiC sW, getSlotD hiC sPrev, vis1, nxt, wb, p0, p1, bv,
              tblVal + bv, bvv⟩
          else indLink32U8Core true linkVal tblVal mask imm sent (some skipVal) mem hsz f nxt
            (getSlotD hiC sW) vis1) = some r := hrun'
        by_cases hneI : (bvv != imm) = true
        · rw [ite_eq_left hneI] at stb12 hrun2; injection hrun2 with hr; subst hr
          refine ⟨breakPc1.toUSize, hi11,
            by rw [UInt32.toNat_toUSize]; exact (Nat.add_sub_of_le hBrkLe).symm,
            (((stHdr.trans hst09).trans stb10).trans stb11).trans stb12, hsz11,
            h11W, h11Pr, h11Vis, fun _ => ⟨h11Nxt, h11Wb, h11P0, h11P1⟩,
            fun s hW hPr hVi hRest hlv => by
              obtain ⟨hN, hWb', hP0', hP1'⟩ := hRest rfl
              exact h11PresLive s hW hPr hVi hN hWb' hP0' hP1' (Or.inl hlv)⟩
        · rw [ite_eq_right hneI] at stb12 hrun2
          obtain ⟨hi13, hbk, hsz13', hg13⟩ := indLink_backedge_local hwf hcode hb13 hb14 hb15
            hBt15 hpc13 hsz hhi11 hns11 hWLt hPrevLt hNxtLt hNxtPr h11W h11Nxt
          have h13L : getSlotD hi13 sLink = linkVal := by
            rw [hg13, indIte_ne (indNotIn_ne hLO 0), indIte_ne (indNotIn_ne hLO 1),
              hg11, indIte_ne (indNotIn_ne hLT 4), h10L]
          have h13T : getSlotD hi13 sTbl = tblVal := by
            rw [hg13, indIte_ne (indNotIn_ne hTO 0), indIte_ne (indNotIn_ne hTO 1),
              hg11, indIte_ne (indNotIn_ne hTT 4), h10T]
          have h13Sk : getSlotD hi13 sSkip = skipVal := by
            rw [hg13, indIte_ne (indNotIn_ne hSkO 0), indIte_ne (indNotIn_ne hSkO 1),
              hg11, indIte_ne (indNotIn_ne hSkT 4), h10Sk]
          obtain ⟨pcE, hiE, hpcE, hstRest, hszE, hWE, hPrE, hViE, hBrkE, hRestP⟩ :=
            ih backPc.toUSize hi13 (hsz13'.trans hsz11) (by rw [UInt32.toNat_toUSize, hBkEq])
              h13L h13T h13Sk r (by rw [hg13, indIte_eq, hg13, indIte_ne hPrW, indIte_eq,
                hg13, indIte_ne hVisW, indIte_ne hVisPr, h11Vis]; exact hrun2)
          refine ⟨pcE, hiE, hpcE,
            (((((stHdr.trans hst09).trans stb10).trans stb11).trans stb12).trans hbk).trans hstRest,
            hszE, hWE, hPrE, hViE, hBrkE, fun s hW hPr hVi hRest hlv => ?_⟩
          rw [hRestP s hW hPr hVi hRest hlv, hg13, indIte_ne hW, indIte_ne hPr]
          cases hrE : r.isEnd with
          | false =>
            obtain ⟨hN, hWb', hP0', hP1'⟩ := hRest hrE
            rw [hrE] at hlv; simp only [Bool.false_eq_true, ↓reduceIte] at hlv
            exact h11PresLive s hW hPr hVi hN hWb' hP0' hP1' (Or.inl hlv)
          | true =>
            rw [hrE] at hlv; simp only [↓reduceIte] at hlv
            exact h11PresLive s hW hPr hVi
              (fun h => by subst h; rw [hlv] at hNxtED; cases hNxtED)
              (fun h => by subst h; rw [hlv] at hWbED; cases hWbED)
              (fun h => by subst h; rw [hlv] at hP0ED; cases hP0ED)
              (fun h => by subst h; rw [hlv] at hP1ED; cases hP1ED) (Or.inr hlv)
private theorem checkIndLink32U8D2_local {P : Prog} {fn : FnInfo} {slice : Array Instr}
    {liveIn : Array (Array Bool)} {st : Nat} {d : IndLink32U8Desc}
    {pc : USize} {hi hi' mem mem' : ByteArray} {nextOff : Nat}
    (hwf : Prog.wf P = true) (hcode : IndCode P fn slice)
    (hd2 : checkIndLink32U8D2At fn slice liveIn st = some d)
    (hsz : mem.size < USize.size) (hhi : hi.size < USize.size)
    (hns : fn.numSlots.toNat * 8 ≤ hi.size) (hpc : pc.toNat = fn.entry.toNat + d.headerOff)
    (hexec : execIndLink32U8Hi d hi mem hhi = .ok nextOff hi' mem') :
    mem' = mem ∧ ∃ pcEnd hiEnd, pcEnd.toNat = fn.entry.toNat + nextOff ∧
      LocalSteps P pc hi mem pcEnd hiEnd mem ∧
      FrameLiveAgree fn.numSlots (liveIn.getD nextOff #[]) hiEnd hi' := by
  obtain ⟨_, okW, okPr, okVi, okL, okT, skip?, res, hSk, hcore, hmem', hhi'Sz, hpost⟩ :=
    execIndLink32U8Hi_ok_elim hexec
  have hcoreD : indLink32U8Core d.isTopTested (getSlotD hi d.sLink) (getSlotD hi d.sTbl)
      d.mask d.imm d.sent skip? mem hsz 65536 (getSlotD hi d.sW) (getSlotD hi d.sPrev)
      (getSlotD hi d.sVis) = some res := by
    rw [getSlotD_eq okL hhi, getSlotD_eq okT hhi, getSlotD_eq okW hhi,
      getSlotD_eq okPr hhi, getSlotD_eq okVi hhi]; exact hcore
  clear hexec hcore okW okPr okVi okL okT
  refine checkIndLink32U8D2At_spec hd2 fun sW sPrev sVis sLink sTbl sSkip sNxt sWb sP0 sP1
      tWp tA0 tA1 _ tBv tBvv a10 b10 mask imm sent bodyPc breakPc1 backPc
      hst1 hBodyLe hBt15 hBkEq hBrkLe hsHdr hpref hb10 hb11 hb12 hb13 hb14 hb15 hmSkip
      hcond hdEq => ?_
  rw [hdEq] at hpc hSk hcoreD hpost; dsimp only at hpc hSk hcoreD hpost
  obtain ⟨okSk, rfl⟩ := hSk; rw [← getSlotD_eq okSk hhi] at hcoreD
  clear hdEq hd2 okSk; unfold indLinkD2Cond at hcond
  refine lba2 hcond fun h1 hDead => lba2 h1 fun h2 hDisj => lba2 h2 fun hSzs hBds => ?_
  simp only [Bool.and_eq_true, beq_iff_eq] at hSzs; rcases hSzs with ⟨⟨_, hBLvSz⟩, hELvSz⟩
  obtain ⟨pcE, hiE, hpcE, hstE, hszE, hWE, hPrE, hViE, hBrkE, hPE⟩ :=
    indLink32U8D2_loop hwf hcode hst1 hBodyLe hBt15 hBkEq hBrkLe hsHdr hpref hb10 hb11 hb12
      hb13 hb14 hb15 hmSkip hsz hhi hns hBds hDisj hDead 65536 pc hi rfl hpc rfl rfl rfl res hcoreD
  subst hmem'
  cases hrE : res.isEnd with
  | true =>
    rw [hrE, Bool.true_and, ite_eq_left rfl] at hpost; rw [hrE] at hpcE hPE
    obtain ⟨rfl, hget⟩ := hpost
    refine ⟨rfl, pcE, hiE, hpcE, hstE,
      ind_frameLiveAgree_of_getSlotD hELvSz (hszE.symm ▸ hns) (hszE.symm ▸ hhi)
        (hhi'Sz.symm ▸ hns) (hhi'Sz.symm ▸ hhi) fun s _ hlv => ?_⟩
    rw [hget s]; symm; exact ite_slot_elim (fun h => h ▸ hViE.symm) fun h3 =>
      ite_slot_elim (fun h => h ▸ hPrE.symm) fun h2 =>
      ite_slot_elim (fun h => h ▸ hWE.symm) fun h1 =>
        (hPE s h1 h2 h3 (fun h => by cases h) hlv).symm
  | false =>
    rw [hrE] at hpost hpcE hPE
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, reduceCtorEq] at hpost
    obtain ⟨rfl, hget⟩ := hpost; obtain ⟨hNE, hWbE, hP0E, hP1E⟩ := hBrkE hrE
    refine ⟨rfl, pcE, hiE, hpcE, hstE,
      ind_frameLiveAgree_of_getSlotD hBLvSz (hszE.symm ▸ hns) (hszE.symm ▸ hhi)
        (hhi'Sz.symm ▸ hns) (hhi'Sz.symm ▸ hhi) fun s _ hlv => ?_⟩
    rw [hget s]; symm; exact ite_slot_elim (fun h => h ▸ hP1E.symm) fun h7 =>
      ite_slot_elim (fun h => h ▸ hP0E.symm) fun h6 =>
      ite_slot_elim (fun h => h ▸ hWbE.symm) fun h5 =>
      ite_slot_elim (fun h => h ▸ hNE.symm) fun h4 =>
      ite_slot_elim (fun h => h ▸ hViE.symm) fun h3 =>
      ite_slot_elim (fun h => h ▸ hPrE.symm) fun h2 =>
      ite_slot_elim (fun h => h ▸ hWE.symm) fun h1 =>
        (hPE s h1 h2 h3 (fun _ => ⟨h4, h5, h6, h7⟩) hlv).symm
private theorem checkIndLink32U8At_local {P : Prog} {fn : FnInfo} {slice : Array Instr}
    {liveIn : Array (Array Bool)} {st : Nat} {d : IndLink32U8Desc} {pc : USize}
    {hi hi' mem mem' : ByteArray} {nextOff : Nat} (hwf : Prog.wf P = true)
    (hfn : fn ∈ P.fns.toList) (hslice : slice = extractSlice P.code fn)
    (hchk : checkIndLink32U8At fn slice liveIn st = some d) (hsz : mem.size < USize.size)
    (hhi : hi.size < USize.size) (hns : fn.numSlots.toNat * 8 ≤ hi.size)
    (hpc : pc.toNat = fn.entry.toNat + d.headerOff)
    (hexec : execIndLink32U8Hi d hi mem hhi = .ok nextOff hi' mem') :
    mem' = mem ∧ ∃ pcEnd hiEnd, pcEnd.toNat = fn.entry.toNat + nextOff ∧
      LocalSteps P pc hi mem pcEnd hiEnd mem ∧
      FrameLiveAgree fn.numSlots (liveIn.getD nextOff #[]) hiEnd hi' := by
  have hcode := extractSlice_code_props (prog_wf_fn_code_bound hwf hfn) hslice
  unfold checkIndLink32U8At at hchk; dsimp only at hchk
  by_cases hpre : (fn.numSlots.toNat == 0 || 65536 < fn.numSlots.toNat ||
      liveIn.size != slice.size) = true
  · simp [hpre] at hchk
  · rw [ite_eq_right hpre] at hchk
    cases hd1 : checkIndLink32U8D1At fn slice liveIn st with
    | some d1 =>
      rw [hd1] at hchk; injection hchk with h; subst h
      exact checkIndLink32U8D1_local hwf hcode hd1 hsz hhi hns hpc hexec
    | none => rw [hd1] at hchk; exact checkIndLink32U8D2_local hwf hcode hchk hsz hhi hns hpc hexec
/-! ## 6b. Mode C2 (`watchCount`) & Mode B3 (`watchSkip`) Soundness -/
private theorem indWatchMkMem_congr {wstk q0 p0 endV : UInt64} {mem : ByteArray}
    {hsz : mem.size < USize.size} {hfit : wstk.toNat + endV.toNat * 4 ≤ mem.size}
    {hqp0 : q0 ≤ p0} {p1 p2 : UInt64} (hp : p1 = p2) (hp1 : p0 ≤ p1) (hp1e : p1 ≤ endV)
    (hp2 : p0 ≤ p2) (hp2e : p2 ≤ endV) :
    indWatchMkMem wstk q0 p0 endV mem hsz hfit hqp0 p1 hp1 hp1e =
      indWatchMkMem wstk q0 p0 endV mem hsz hfit hqp0 p2 hp2 hp2e := by subst hp; rfl
private theorem indWatchMkMem_size (wstk q0 p0 endV : UInt64) (mem : ByteArray)
    (hsz : mem.size < USize.size) (hfit : wstk.toNat + endV.toNat * 4 ≤ mem.size)
    (hqp0 : q0 ≤ p0) (p : UInt64) (hp0 : p0 ≤ p) (hpe : p ≤ endV) :
    (indWatchMkMem wstk q0 p0 endV mem hsz hfit hqp0 p hp0 hpe).size = mem.size := by
  unfold indWatchMkMem; by_cases hq : q0 < p0
  · rw [ite_eq_left hq]; exact indWatchCopyLoop_size ..
  · rw [ite_eq_right hq]
private theorem indWatchMkMem_ld4 {wstk q0 p0 endV : UInt64} {mem : ByteArray}
    (hsz : mem.size < USize.size) (hfit : wstk.toNat + endV.toNat * 4 ≤ mem.size)
    (hqp0 : q0 ≤ p0) {p idx : UInt64} (hp0 : p0 ≤ p) (hpe : p ≤ endV)
    (hge : p ≤ idx) (hltI : idx < endV) :
    let mC := indWatchMkMem wstk q0 p0 endV mem hsz hfit hqp0 p hp0 hpe
    have hms : mC.size = mem.size := indWatchMkMem_size ..
    ld4 mC (indU32Addr wstk idx).toUSize (indWatchAddr4_ok (hms ▸ hfit) (hms ▸ hsz) hltI)
      (hms ▸ hsz) = ld4 mem (indU32Addr wstk idx).toUSize (indWatchAddr4_ok hfit hsz hltI) hsz := by
  dsimp only; unfold indWatchMkMem; by_cases hltQ : q0 < p0
  · simp only [hltQ, ↓reduceIte]
    have hqN : q0.toNat < p0.toNat := hltQ; have hpN : p0.toNat ≤ p.toNat := hp0
    have hgeN : p.toNat ≤ idx.toNat := hge; have hiN : idx.toNat < endV.toNat := hltI
    have hsubU : (p - p0).toUSize.toNat = p.toNat - p0.toNat := by
      rw [UInt64.toNat_toUSize, UInt64.toNat_sub_of_le _ _ hp0, ← USize.size_eq_two_pow]
      exact Nat.mod_eq_of_lt (by omega)
    have hqU := indWatchU32Off hsz hfit (UInt64.le_trans hqp0 (UInt64.le_trans hp0 hpe))
    have hiU := indWatchU32Off hsz hfit (UInt64.le_of_lt hltI)
    have hok := indWatchAddr4_ok hfit hsz hltI
    have hgeB : (indU32Addr wstk q0).toUSize.toNat + (p - p0).toUSize.toNat * 4 ≤
        (indU32Addr wstk idx).toUSize.toNat := by rw [hqU, hsubU, hiU]; omega
    unfold ld4; congr 1; rw [ByteArray.ugetUInt32LE_eq_bytes, ByteArray.ugetUInt32LE_eq_bytes]
    have hf := indWatchCopy_fits hsz hfit hqp0 hp0 hpe
    have hb (j : Nat) (hj : j ≤ 3) :
        (indWatchCopyLoop (indU32Addr wstk q0).toUSize (indU32Addr wstk p0).toUSize
          (p - p0).toUSize mem hsz hf.1 hf.2)[(indU32Addr wstk idx).toUSize.toNat + j]'(by
            rw [indWatchCopyLoop_size]; exact Nat.lt_of_le_of_lt (Nat.add_le_add_left hj _) hok) =
        mem[(indU32Addr wstk idx).toUSize.toNat + j]'(
          Nat.lt_of_le_of_lt (Nat.add_le_add_left hj _) hok) :=
      indWatchCopyLoop_getElem_outside _ _ _ _ hsz hf.1 hf.2 _ _ _
        (Or.inr (Nat.le_trans hgeB (Nat.le_add_right _ j)))
    have h0b := hb 0 (by decide); simp only [Nat.add_zero] at h0b
    rw [h0b, hb 1 (by decide), hb 2 (by decide), hb 3 (by decide)]
  · simp only [hltQ, ↓reduceIte]
private theorem indWatchMkMem_ld1 {wstk q0 p0 endV : UInt64} {mem : ByteArray}
    (hsz : mem.size < USize.size) (hfit : wstk.toNat + endV.toNat * 4 ≤ mem.size)
    (hqp0 : q0 ≤ p0) (hp0e : p0 ≤ endV) {p a : UInt64} (hp0 : p0 ≤ p) (hpe : p ≤ endV)
    (h1 : indAddr1Ok mem.size.toUInt64 a = true)
    (hdj : (!(q0 < p0) || ((endV - q0) <<< 2) ≤ a - indU32Addr wstk q0) = true) :
    let mC := indWatchMkMem wstk q0 p0 endV mem hsz hfit hqp0 p hp0 hpe
    have hms : mC.size = mem.size := indWatchMkMem_size ..
    ld1 mC a.toUSize (hms.symm ▸ indAddr1Ok_lt hsz h1) =
      ld1 mem a.toUSize (indAddr1Ok_lt hsz h1) := by
  dsimp only; unfold indWatchMkMem; by_cases hltQ : q0 < p0
  · simp only [hltQ, ↓reduceIte]
    have hdj' : ((endV - q0) <<< 2) ≤ a - indU32Addr wstk q0 := by
      simpa [decide_eq_true hltQ] using hdj
    have hout := indWatchDisj_outside hsz hfit (UInt64.le_trans hqp0 hp0e) h1 hdj'
    have hqN : q0.toNat < p0.toNat := hltQ; have hpN : p0.toNat ≤ p.toNat := hp0
    have hpeN : p.toNat ≤ endV.toNat := hpe
    have hsubN : (p - p0).toUSize.toNat = p.toNat - p0.toNat := by
      rw [UInt64.toNat_toUSize, UInt64.toNat_sub_of_le _ _ hp0, ← USize.size_eq_two_pow]
      exact Nat.mod_eq_of_lt (by omega)
    have hleSpan : (p - p0).toUSize.toNat * 4 ≤ (endV.toNat - q0.toNat) * 4 := by
      rw [hsubN]; exact Nat.mul_le_mul_right 4 (by omega)
    unfold ld1; congr 1
    exact indWatchCopyLoop_getElem_outside _ _ _ _ _ _ _ _ _ _ (by
      rcases hout with h | h; exact Or.inl h
      exact Or.inr (Nat.le_trans (Nat.add_le_add_left hleSpan _)
        (UInt64.toNat_sub_of_le endV q0 (UInt64.le_trans hqp0 (UInt64.le_trans hp0 hpe)) ▸ h)))
  · simp only [hltQ, ↓reduceIte]
private theorem indWatch_shl2_add1 {q0 endV : UInt64} {wstk : UInt64} {memSz : Nat}
    (hfit : wstk.toNat + endV.toNat * 4 ≤ memSz) (hsz : memSz < USize.size) (hq : q0 < endV) :
    (q0 + 1) <<< 2 = (q0 <<< 2) + 4 := by
  have husz : USize.size ≤ 2 ^ 64 := USize.size_le; have hqn : q0.toNat < endV.toNat := hq
  have hlt64 : (q0.toNat + 1) * 4 < 2 ^ 64 := by omega
  have h1N := ind_u64_add1_toNat hq
  have hq4 : q0.toNat * 4 < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_right 4 (Nat.le_succ _)) hlt64
  have hq4a : q0.toNat * 4 + 4 < 2 ^ 64 := by rw [Nat.add_mul, Nat.one_mul] at hlt64; exact hlt64
  apply UInt64.toNat.inj
  rw [UInt64.toNat_shiftLeft, show (2 : UInt64).toNat % 64 = 2 from rfl, h1N, Nat.shiftLeft_eq,
    UInt64.toNat_add, UInt64.toNat_shiftLeft, show (2 : UInt64).toNat % 64 = 2 from rfl,
    Nat.shiftLeft_eq, show (4 : UInt64).toNat = 4 from rfl,
    Nat.mod_eq_of_lt hlt64, Nat.mod_eq_of_lt hq4, Nat.mod_eq_of_lt hq4a, Nat.add_mul, Nat.one_mul]
private theorem indWatch_copy_eq_mkMem {wstk q1 p0 endV : UInt64} {m : ByteArray}
    (hsz : m.size < USize.size) (hfit : wstk.toNat + endV.toNat * 4 ≤ m.size)
    (hqp : q1 ≤ p0) {p : UInt64} (hp0 : p0 ≤ p) (hpe : p ≤ endV) :
    (if hcp : (q1 < p0 && p0 ≤ p && p ≤ endV) = true then
      have hf := indWatchCopy_fits hsz hfit hqp
        (of_decide_eq_true (Bool.and_eq_true .. |>.mp (Bool.and_eq_true .. |>.mp hcp).1).2)
        (of_decide_eq_true (Bool.and_eq_true .. |>.mp hcp).2)
      indWatchCopyLoop (indU32Addr wstk q1).toUSize (indU32Addr wstk p0).toUSize
        (p - p0).toUSize m hsz hf.1 hf.2
    else m) = indWatchMkMem wstk q1 p0 endV m hsz hfit hqp p hp0 hpe := by
  unfold indWatchMkMem; by_cases hq : q1 < p0
  · have hc : (q1 < p0 && p0 ≤ p && p ≤ endV) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨⟨hq, hp0⟩, hpe⟩
    rw [dite_eq_left hc, ite_eq_left hq]
  · rw [dite_eq_right (by simp [decide_eq_false hq]), ite_eq_right hq]
private theorem indWatch_copy_eq_mkMem_lt {wstk q1 p0 endV : UInt64} {m : ByteArray}
    (hsz : m.size < USize.size) (hfit : wstk.toNat + endV.toNat * 4 ≤ m.size)
    (hqp : q1 ≤ p0) {p : UInt64} (hp0 : p0 ≤ p) (hltE : p < endV) :
    (if hcp : (q1 < p0 && p0 < p) = true then
      have hf := indWatchCopy_fits hsz hfit hqp
        (UInt64.le_of_lt (of_decide_eq_true (Bool.and_eq_true .. |>.mp hcp).2))
        (UInt64.le_of_lt hltE)
      indWatchCopyLoop (indU32Addr wstk q1).toUSize (indU32Addr wstk p0).toUSize
        (p - p0).toUSize m hsz hf.1 hf.2
    else m) = indWatchMkMem wstk q1 p0 endV m hsz hfit hqp p hp0 (UInt64.le_of_lt hltE) := by
  unfold indWatchMkMem; by_cases hq : q1 < p0
  · by_cases hltP0 : p0 < p
    · have hc : (q1 < p0 && p0 < p) = true := by
        simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hq, hltP0⟩
      rw [dite_eq_left hc, ite_eq_left hq]
    · have hc : ¬ (q1 < p0 && p0 < p) = true := fun h =>
        hltP0 (of_decide_eq_true ((Bool.and_eq_true _ _).mp h).2)
      have heq0 : p = p0 := UInt64.toNat.inj (Nat.le_antisymm
        (Nat.le_of_not_lt (show ¬ p0.toNat < p.toNat from hltP0)) hp0)
      rw [dite_eq_right hc, ite_eq_left hq]; symm; unfold indWatchCopyLoop
      rw [dite_eq_left (by simp [heq0])]
  · rw [dite_eq_right (fun h => hq (of_decide_eq_true ((Bool.and_eq_true _ _).mp h).1)),
      ite_eq_right hq]
private theorem indWatchMkMem_step {wstk q0 p0 endV : UInt64} {mem : ByteArray}
    (hsz : mem.size < USize.size) (hfit : wstk.toNat + endV.toNat * 4 ≤ mem.size)
    (hqp0 : q0 ≤ p0) {p q : UInt64} (hp0 : p0 ≤ p) (hltP : p < endV) (hqEq : q = q0 + (p - p0)) :
    let mC := indWatchMkMem wstk q0 p0 endV mem hsz hfit hqp0 p hp0 (UInt64.le_of_lt hltP)
    have hms : mC.size = mem.size := indWatchMkMem_size ..
    have ha := indWatchPQ_step hsz hfit hqp0 hp0 hltP hqEq
    st4 mC (indU32Addr wstk q).toUSize
      (ld4 mem (indU32Addr wstk p).toUSize (indWatchAddr4_ok hfit hsz hltP) hsz)
      (indWatchAddr4_ok (hms ▸ hfit) (hms ▸ hsz) ha.2.1) (hms ▸ hsz) =
      indWatchMkMem wstk q0 p0 endV mem hsz hfit hqp0 (p + 1) ha.2.2.1 ha.2.2.2.1 := by
  have husz : USize.size ≤ 2 ^ 64 := USize.size_le
  have hsz2 : mem.size < 2 ^ System.Platform.numBits := hsz
  have ha := indWatchPQ_step hsz hfit hqp0 hp0 hltP hqEq
  have hqpN : q0.toNat ≤ p0.toNat := hqp0; have hp0N : p0.toNat ≤ p.toNat := hp0
  have hpeN : p.toNat < endV.toNat := hltP
  dsimp only; unfold indWatchMkMem
  by_cases hltQ : q0 < p0
  · simp only [hltQ, ↓reduceIte]
    have hltQN : q0.toNat < p0.toNat := hltQ
    have hsub : (p - p0).toNat = p.toNat - p0.toNat := UInt64.toNat_sub_of_le _ _ hp0
    have hqU := indWatchU32Off hsz hfit (UInt64.le_trans hqp0 (UInt64.le_trans hp0
      (UInt64.le_of_lt hltP)))
    have hp0U := indWatchU32Off hsz hfit (UInt64.le_trans hp0 (UInt64.le_of_lt hltP))
    have hqCU := indWatchU32Off hsz hfit (UInt64.le_of_lt ha.2.1)
    have hpCU := indWatchU32Off hsz hfit (UInt64.le_of_lt hltP)
    have hq4 : wstk.toNat + q0.toNat * 4 + (p.toNat - p0.toNat) * 4 + 4 ≤ mem.size := by omega
    have hp4 : wstk.toNat + p0.toNat * 4 + (p.toNat - p0.toNat) * 4 + 4 ≤ mem.size := by omega
    have hsub1Lt : p.toNat - p0.toNat + 1 < 2 ^ System.Platform.numBits := by omega
    have hsubLt : p.toNat - p0.toNat < 2 ^ System.Platform.numBits := Nat.lt_of_succ_lt hsub1Lt
    have hsubU : (p - p0).toUSize.toNat = p.toNat - p0.toNat := by
      rw [UInt64.toNat_toUSize, hsub, Nat.mod_eq_of_lt hsubLt]
    have hqN : q.toNat = q0.toNat + (p.toNat - p0.toNat) := by
      rw [hqEq, UInt64.toNat_add, hsub, Nat.mod_eq_of_lt (by omega)]
    have hmul : ((p - p0).toUSize * 4).toNat = (p.toNat - p0.toNat) * 4 := by
      rw [USize.toNat_mul, hsubU, ind_usize_four, Nat.mod_eq_of_lt (by omega)]
    have hdEnd : ((indU32Addr wstk q0).toUSize + (p - p0).toUSize * 4).toNat =
        (indU32Addr wstk q0).toUSize.toNat + (p - p0).toUSize.toNat * 4 := by
      rw [USize.toNat_add, hmul, hqU, hsubU, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt
        (Nat.le_trans (Nat.le_add_right _ 4) hq4) hsz2)]
    have hsEnd : ((indU32Addr wstk p0).toUSize + (p - p0).toUSize * 4).toNat =
        (indU32Addr wstk p0).toUSize.toNat + (p - p0).toUSize.toNat * 4 := by
      rw [USize.toNat_add, hmul, hp0U, hsubU, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt
        (Nat.le_trans (Nat.le_add_right _ 4) hp4) hsz2)]
    have hrem1 : ((p - p0).toUSize + 1).toNat = (p - p0).toUSize.toNat + 1 := by
      rw [USize.toNat_add, hsubU, ind_usize_one, Nat.mod_eq_of_lt hsub1Lt]
    have hdEq : (indU32Addr wstk q).toUSize = (indU32Addr wstk q0).toUSize + (p - p0).toUSize * 4 :=
      USize.toNat.inj (by rw [hqCU, hdEnd, hqU, hsubU, hqN, Nat.add_mul, Nat.add_assoc])
    have hsEq : (indU32Addr wstk p).toUSize = (indU32Addr wstk p0).toUSize + (p - p0).toUSize * 4 :=
      USize.toNat.inj (by
        rw [hpCU, hsEnd, hp0U, hsubU, Nat.add_assoc, ← Nat.add_mul, Nat.add_sub_of_le hp0N])
    have hremEq : (p - p0).toUSize + 1 = (p + 1 - p0).toUSize := USize.toNat.inj (by
      rw [hrem1, hsubU, UInt64.toNat_toUSize, UInt64.toNat_sub_of_le _ _ ha.2.2.1, ha.1,
        Nat.sub_add_comm hp0N, Nat.mod_eq_of_lt hsub1Lt])
    have hdFit : (indU32Addr wstk q0).toUSize.toNat + ((p - p0).toUSize.toNat + 1) * 4 ≤ mem.size :=
      by rw [hqU, hsubU, Nat.add_mul, Nat.one_mul, ← Nat.add_assoc]; exact hq4
    have hsFit : (indU32Addr wstk p0).toUSize.toNat + ((p - p0).toUSize.toNat + 1) * 4 ≤ mem.size :=
      by rw [hp0U, hsubU, Nat.add_mul, Nat.one_mul, ← Nat.add_assoc]; exact hp4
    have hqpLt : (indU32Addr wstk q0).toUSize.toNat < (indU32Addr wstk p0).toUSize.toNat := by
      rw [hqU, hp0U]; exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right hltQN (by decide)) _
    have happ := indWatchCopyLoop_append1 (indU32Addr wstk q0).toUSize (indU32Addr wstk p0).toUSize
      (p - p0).toUSize mem hsz hdFit hsFit hqpLt hrem1 hdEnd hsEnd
    change st4 _ _ _ _ _ = _ at happ
    have hld1 := indWatchAddr4_ok hfit hsz hltP
    have hf := indWatchCopy_fits hsz hfit hqp0 hp0 (UInt64.le_of_lt hltP)
    have hst1 : (indU32Addr wstk q).toUSize.toNat + 3 <
        (indWatchCopyLoop (indU32Addr wstk q0).toUSize (indU32Addr wstk p0).toUSize
          (p - p0).toUSize mem hsz hf.1 hf.2).size := by
      rw [indWatchCopyLoop_size]; exact indWatchAddr4_ok hfit hsz ha.2.1
    rw [ld4_off_congr hsEq hld1 (hsEq ▸ hld1), st4_off_congr hdEq hst1 (hdEq ▸ hst1), happ]
    have hremC : ∀ {r1 r2 : USize} (_ : r1 = r2) hD1 hS1 hD2 hS2,
        indWatchCopyLoop (indU32Addr wstk q0).toUSize (indU32Addr wstk p0).toUSize r1 mem hsz
          hD1 hS1 =
        indWatchCopyLoop (indU32Addr wstk q0).toUSize (indU32Addr wstk p0).toUSize r2 mem hsz
          hD2 hS2 := by intro _ _ hr; subst hr; intros; rfl
    exact hremC hremEq _ _ _ _
  · simp only [hltQ, ↓reduceIte]
    have hqp : q0 = p0 := UInt64.toNat.inj (Nat.le_antisymm hqpN (Nat.le_of_not_lt hltQ))
    have hqp2 : q = p := by
      have hp0N : p0.toNat ≤ p.toNat := hp0; rw [hqEq, hqp]; apply UInt64.toNat.inj
      rw [UInt64.toNat_add, UInt64.toNat_sub_of_le _ _ hp0, Nat.add_sub_of_le hp0N]
      exact Nat.mod_eq_of_lt p.toNat_lt
    rw [st4_off_congr (congrArg (fun x => (indU32Addr wstk x).toUSize) hqp2) _ _]
    exact st4_ld4_self ..
private theorem WatchSkipCtx.ne {P : Prog} {fn : FnInfo} {slice : Array Instr}
    {ws : IndWatchSkipDesc} (c : WatchSkipCtx P fn slice ws) {s1 s2 : Slot} (i j : Nat)
    (h1 : ([ws.sP, ws.sQ, ws.sEnd, ws.sWstk, ws.sVals, ws.sW0, ws.sCref, ws.sBlk, ws.sVptr,
      ws.sBv])[i]? = some s1 := by rfl)
    (h2 : ([ws.sP, ws.sQ, ws.sEnd, ws.sWstk, ws.sVals, ws.sW0, ws.sCref, ws.sBlk, ws.sVptr,
      ws.sBv])[j]? = some s2 := by rfl)
    (h : (i != j) = true := by rfl) : s1 ≠ s2 := indDist_ne c.hDist i j h1 h2 h
private theorem WatchSkipCtx.lt {P : Prog} {fn : FnInfo} {slice : Array Instr}
    {ws : IndWatchSkipDesc} (c : WatchSkipCtx P fn slice ws) {s : Slot} (i : Nat)
    (hi : ([ws.sP, ws.sQ, ws.sEnd, ws.sWstk, ws.sVals, ws.sW0, ws.sCref, ws.sBlk, ws.sVptr,
      ws.sBv])[i]? = some s := by rfl) : s.toNat < fn.numSlots.toNat :=
  of_decide_eq_true (List.all_eq_true.mp c.hBds s (List.mem_of_getElem? hi))
private theorem watchSkip_bin_body {P : Prog} {fn : FnInfo} {slice : Array Instr}
    {ws : IndWatchSkipDesc} (c : WatchSkipCtx P fn slice ws) {hi hi1 mem : ByteArray}
    {wstk vals q0 p0 endV p q w0 : UInt64} (hwf : Prog.wf P = true) (hsz : mem.size < USize.size)
    (hhi : hi.size < USize.size) (hns : fn.numSlots.toNat * 8 ≤ hi.size)
    (hfit : wstk.toNat + endV.toNat * 4 ≤ mem.size) (hqp0 : q0 ≤ p0) (hp0e : p0 ≤ endV)
    (hp0 : p0 ≤ p) (hltP : p < endV) (hqEq : q = q0 + (p - p0)) (hsz1 : hi1.size = hi.size)
    (hP1 : getSlotD hi1 ws.sP = p) (hQ1 : getSlotD hi1 ws.sQ = q)
    (hWstk1 : getSlotD hi1 ws.sWstk = wstk) (hVals1 : getSlotD hi1 ws.sVals = vals)
    (hW01 : getSlotD hi1 ws.sW0 = w0)
    (hw0 : w0 = ld4 mem (indU32Addr wstk p).toUSize (indWatchAddr4_ok hfit hsz hltP) hsz)
    (h1a : indAddr1Ok mem.size.toUInt64 (vals + (w0 &&& ws.litMask)) = true)
    (hdj : (!(q0 < p0) || ((endV - q0) <<< 2) ≤ (vals + (w0 &&& ws.litMask)) - indU32Addr wstk q0)
      = true) :
    let mC := indWatchMkMem wstk q0 p0 endV mem hsz hfit hqp0 p hp0 (UInt64.le_of_lt hltP)
    have ha := indWatchPQ_step hsz hfit hqp0 hp0 hltP hqEq
    let mC1 := indWatchMkMem wstk q0 p0 endV mem hsz hfit hqp0 (p + 1) ha.2.2.1 ha.2.2.2.1
    let bv := ld1 mem (vals + (w0 &&& ws.litMask)).toUSize (indAddr1Ok_lt hsz h1a)
    ∃ pc7 hiB5, pc7.toNat = fn.entry.toNat + (c.bin + 7) ∧
      LocalSteps P c.binPc.toUSize hi1 mC (if bv - 1 < 0x7f then c.blPc.toUSize else pc7) hiB5 mC1 ∧
      hiB5.size = hi.size ∧ getSlotD hiB5 ws.sP = p + 1 ∧ getSlotD hiB5 ws.sQ = q + 1 ∧
      getSlotD hiB5 ws.sBlk = (w0 &&& ws.litMask) ∧
      getSlotD hiB5 ws.sVptr = vals + (w0 &&& ws.litMask) ∧ getSlotD hiB5 ws.sBv = bv ∧
      (∀ s : Slot, s ≠ ws.sP → s ≠ ws.sQ → s ≠ ws.sBlk → s ≠ ws.sVptr → s ≠ ws.sBv →
        getSlotD hiB5 s = getSlotD hi1 s) := by
  obtain ⟨⟨⟨_, _, hbin7, _⟩, hBinPc, _, _, _, _, _, hcomm⟩, _, _,
    ⟨hbin0, hbin1, hbin2, hbin3, hbin4, hbin5, hbin6⟩, _⟩ := c.hP
  have ⟨hhi1, hns1⟩ := indMeta hsz1 hhi hns
  let mC := indWatchMkMem wstk q0 p0 endV mem hsz hfit hqp0 p hp0 (UInt64.le_of_lt hltP)
  have hmsC : mC.size = mem.size := indWatchMkMem_size ..
  have hszM : mC.size < USize.size := hmsC ▸ hsz
  have ha := indWatchPQ_step hsz hfit hqp0 hp0 hltP hqEq
  let blk := w0 &&& ws.litMask; let vptr := vals + blk
  let bv := ld1 mem vptr.toUSize (indAddr1Ok_lt hsz h1a); have okP1 := indOk hns1 (c.lt 0)
  obtain ⟨sb0, hpb1⟩ := ind_step_addI hwf c.hcode hbin0 hBinPc (lt_of_add_lt hbin7) hszM hhi1
    okP1 okP1
  rw [hP1, ind_u64_and_allOnes] at sb0
  obtain ⟨hiB1, h1eq, hszB1', hg1⟩ := setSlot_opaque (v := p + 1) okP1 hhi1
  rw [← h1eq] at sb0; clear h1eq; have hszB1 := hszB1'.trans hsz1
  have ⟨hhiB1, hnsB1⟩ := indMeta hszB1 hhi hns; have okBlkB1 := indOk hnsB1 (c.lt 7)
  obtain ⟨sb1, hpb2⟩ := ind_step_andI hwf c.hcode hbin1 hpb1 (lt_of_add_lt1 hbin7) hszM hhiB1
    okBlkB1 (indOk hnsB1 (c.lt 5))
  rw [hg1, indIte_ne (c.ne 5 0), hW01] at sb1
  obtain ⟨hiB2, h2eq, hszB2', hg2⟩ := setSlot_opaque (v := blk) okBlkB1 hhiB1
  rw [← h2eq] at sb1; clear h2eq; have hszB2 := hszB2'.trans hszB1
  have ⟨hhiB2, hnsB2⟩ := indMeta hszB2 hhi hns; have okVpB2 := indOk hnsB2 (c.lt 8)
  have ⟨okA2, okB2⟩ := indCommSlotOk hcomm (indOk hnsB2 (c.lt 7)) (indOk hnsB2 (c.lt 4))
  obtain ⟨sb2, hpb3⟩ := ind_step_addM hwf c.hcode hbin2 hpb2 (lt_of_add_lt1 hbin7) hszM hhiB2
    okVpB2 okA2 okB2
  have hvptrEq : getSlotD hiB2 c.a2 + getSlotD hiB2 c.b2 = vptr := by
    have hblkG : getSlotD hiB2 ws.sBlk = blk := by rw [hg2, indIte_eq]
    have hvalsG : getSlotD hiB2 ws.sVals = vals := by
      rw [hg2, indIte_ne (c.ne 4 7), hg1, indIte_ne (c.ne 4 0), hVals1]
    rcases indCommArg?_spec hcomm with ⟨ha2, hb2, _⟩ | ⟨hb2, ha2, _⟩
    · rw [ha2, hb2, hblkG, hvalsG, UInt64.add_comm]
    · rw [ha2, hb2, hblkG, hvalsG]
  rw [hvptrEq] at sb2; obtain ⟨hiB3, h3eq, hszB3', hg3⟩ := setSlot_opaque (v := vptr) okVpB2 hhiB2
  rw [← h3eq] at sb2; clear h3eq; have hszB3 := hszB3'.trans hszB2
  have ⟨hhiB3, hnsB3⟩ := indMeta hszB3 hhi hns; have okBvB3 := indOk hnsB3 (c.lt 9)
  have hB3Vp : getSlotD hiB3 ws.sVptr = vptr := by rw [hg3, indIte_eq]
  have hfitV : (getSlotD hiB3 ws.sVptr).toUSize.toNat < mC.size := by
    rw [hB3Vp, hmsC]; exact indAddr1Ok_lt hsz h1a
  obtain ⟨sb3, hpb4⟩ := ind_step_ld1 hwf c.hcode hbin3 hpb3 (lt_of_add_lt1 hbin7) hszM hhiB3
    okBvB3 (indOk hnsB3 (c.lt 8)) hfitV
  have hbvEq : ld1 mC (getSlotD hiB3 ws.sVptr).toUSize hfitV = bv :=
    (ld1_off_congr (congrArg UInt64.toUSize hB3Vp) hfitV
      (hmsC.symm ▸ indAddr1Ok_lt hsz h1a)).trans (indWatchMkMem_ld1 hsz hfit hqp0 hp0e hp0
      (UInt64.le_of_lt hltP) h1a hdj)
  rw [hbvEq] at sb3; obtain ⟨hiB4, h4eq, hszB4', hg4⟩ := setSlot_opaque (v := bv) okBvB3 hhiB3
  rw [← h4eq] at sb3; clear h4eq; have hszB4 := hszB4'.trans hszB3
  have ⟨hhiB4, hnsB4⟩ := indMeta hszB4 hhi hns
  have hB4Pres : ∀ s : Slot, s ≠ ws.sP → s ≠ ws.sBlk → s ≠ ws.sVptr → s ≠ ws.sBv →
      getSlotD hiB4 s = getSlotD hi1 s := fun s hP hB hV hBv => by
    rw [hg4, indIte_ne hBv, hg3, indIte_ne hV, hg2, indIte_ne hB, hg1, indIte_ne hP]
  have hb4W0 := (hB4Pres _ (c.ne 5 0) (c.ne 5 7) (c.ne 5 8) (c.ne 5 9)).trans hW01
  have hb4Wstk := (hB4Pres _ (c.ne 3 0) (c.ne 3 7) (c.ne 3 8) (c.ne 3 9)).trans hWstk1
  have hb4Q := (hB4Pres _ (c.ne 1 0) (c.ne 1 7) (c.ne 1 8) (c.ne 1 9)).trans hQ1
  have hstFit : (getSlotD hiB4 ws.sWstk + (getSlotD hiB4 ws.sQ <<< 2) + 0).toUSize.toNat + 3 <
      mC.size := by
    rw [hb4Wstk, hb4Q, UInt64.add_zero]; exact indWatchAddr4_ok (hmsC ▸ hfit) hszM ha.2.1
  have okQB4 := indOk hnsB4 (c.lt 1)
  obtain ⟨sb4, hpb5⟩ := ind_step_st4x hwf c.hcode hbin4 hpb4 (lt_of_add_lt1 hbin7) hszM hhiB4
    (indOk hnsB4 (c.lt 5)) (indOk hnsB4 (c.lt 3)) okQB4 hstFit
  let mC1 := indWatchMkMem wstk q0 p0 endV mem hsz hfit hqp0 (p + 1) ha.2.2.1 ha.2.2.2.1
  have hstMem : st4 mC (getSlotD hiB4 ws.sWstk + (getSlotD hiB4 ws.sQ <<< 2) + 0).toUSize
      (getSlotD hiB4 ws.sW0) hstFit hszM = mC1 := by
    rw [hb4W0, hw0,
      st4_off_congr (show (getSlotD hiB4 ws.sWstk + (getSlotD hiB4 ws.sQ <<< 2) + 0).toUSize =
        (indU32Addr wstk q).toUSize by rw [hb4Wstk, hb4Q, UInt64.add_zero]; rfl) _ _]
    exact indWatchMkMem_step hsz hfit hqp0 hp0 hltP hqEq
  rw [hstMem] at sb4; have hms1 : mC1.size = mem.size := indWatchMkMem_size ..
  have hszM1 : mC1.size < USize.size := hms1 ▸ hsz
  obtain ⟨sb5, hpb6⟩ := ind_step_addI hwf c.hcode hbin5 hpb5 (lt_of_add_lt1 hbin7) hszM1 hhiB4
    okQB4 okQB4
  rw [hb4Q, ind_u64_and_allOnes] at sb5
  obtain ⟨hiB5, h5eq, hszB5', hg5⟩ := setSlot_opaque (v := q + 1) okQB4 hhiB4
  rw [← h5eq] at sb5; clear h5eq; have hszB5 := hszB5'.trans hszB4
  have ⟨hhiB5, hnsB5⟩ := indMeta hszB5 hhi hns
  obtain ⟨sb6, hpb7⟩ :=
    ind_step_jsgt8 hwf c.hcode hbin6 hpb6 hbin7 hszM1 hhiB5 (indOk hnsB5 (c.lt 9))
  have hbv5 : getSlotD hiB5 ws.sBv = bv := by rw [hg5, indIte_ne (c.ne 9 1), hg4, indIte_eq]
  have hbvMask : bv &&& 0xff = bv := by
    unfold bv ld1; apply UInt64.toNat.inj
    rw [UInt64.toNat_and, UInt8.toNat_toUInt64]; change _ &&& (2 ^ 8 - 1) = _
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (UInt8.toNat_lt _)]
  rw [hbv5, hbvMask] at sb6
  exact ⟨_, hiB5, hpb7, (((((sb0.trans sb1).trans sb2).trans sb3).trans sb4).trans sb5).trans sb6,
    hszB5, by rw [hg5, indIte_ne (c.ne 0 1), hg4, indIte_ne (c.ne 0 9), hg3, indIte_ne (c.ne 0 8),
      hg2, indIte_ne (c.ne 0 7), hg1, indIte_eq], by rw [hg5, indIte_eq],
    by rw [hg5, indIte_ne (c.ne 7 1), hg4, indIte_ne (c.ne 7 9), hg3, indIte_ne (c.ne 7 8),
      hg2, indIte_eq],
    by rw [hg5, indIte_ne (c.ne 8 1), hg4, indIte_ne (c.ne 8 9), hB3Vp],
    hbv5, fun s hP hQ hB hV hBv => by rw [hg5, indIte_ne hQ]; exact hB4Pres s hP hB hV hBv⟩
private theorem watchSkip_large_body {P : Prog} {fn : FnInfo} {slice : Array Instr}
    {ws : IndWatchSkipDesc} (c : WatchSkipCtx P fn slice ws) {pc2 : USize} {hi hi1 mem : ByteArray}
    {wstk vals q0 p0 endV p q w0 : UInt64} (hwf : Prog.wf P = true) (hsz : mem.size < USize.size)
    (hhi : hi.size < USize.size) (hns : fn.numSlots.toNat * 8 ≤ hi.size)
    (hfit : wstk.toNat + endV.toNat * 4 ≤ mem.size) (hqp0 : q0 ≤ p0) (hp0e : p0 ≤ endV)
    (hp0 : p0 ≤ p) (hltP : p < endV) (hlt1 : p + 1 < endV) (hqEq : q = q0 + (p - p0))
    (hpc2 : pc2.toNat = fn.entry.toNat + (c.st + 2)) (hsz1 : hi1.size = hi.size)
    (hP1 : getSlotD hi1 ws.sP = p) (hQ1 : getSlotD hi1 ws.sQ = q)
    (hEnd1 : getSlotD hi1 ws.sEnd = endV) (hWstk1 : getSlotD hi1 ws.sWstk = wstk)
    (hVals1 : getSlotD hi1 ws.sVals = vals) (hW01 : getSlotD hi1 ws.sW0 = w0)
    (hw0 : w0 = ld4 mem (indU32Addr wstk p).toUSize (indWatchAddr4_ok hfit hsz hltP) hsz)
    (h1a : indAddr1Ok mem.size.toUInt64 (vals + w0) = true)
    (hdj : (!(q0 < p0) || ((endV - q0) <<< 2) ≤ (vals + w0) - indU32Addr wstk q0) = true) :
    let mC := indWatchMkMem wstk q0 p0 endV mem hsz hfit hqp0 p hp0 (UInt64.le_of_lt hltP)
    let lv := ld1 mem (vals + w0).toUSize (indAddr1Ok_lt hsz h1a)
    let cref := ld4 mem (indU32Addr wstk (p + 1)).toUSize (indWatchAddr4_ok hfit hsz hlt1) hsz
    (¬ lv - 1 < 0x7f → ∃ pc5 hi3, pc5.toNat = fn.entry.toNat + (c.st + 5) ∧
      LocalSteps P pc2 hi1 mC pc5 hi3 mC ∧ hi3.size = hi.size ∧
      getSlotD hi3 ws.sP = p + 2 ∧ getSlotD hi3 ws.sQ = q ∧
      getSlotD hi3 ws.sW0 = w0 ∧ getSlotD hi3 ws.sCref = cref ∧
      (∀ s : Slot, s ≠ ws.sP → s ≠ ws.sCref → getSlotD hi3 s = getSlotD hi1 s)) ∧
    (lv - 1 < 0x7f →
      have ha1 := indWatchPQ_step hsz hfit hqp0 hp0 hltP hqEq
      have ha2 := indWatchPQ_step hsz hfit hqp0 ha1.2.2.1 hlt1 ha1.2.2.2.2
      have hp2Eq : p + 1 + 1 = p + 2 := by rw [UInt64.add_assoc]; rfl
      let mC2 := indWatchMkMem wstk q0 p0 endV mem hsz hfit hqp0 (p + 2)
        (hp2Eq ▸ ha2.2.2.1) (hp2Eq ▸ ha2.2.2.2.1)
      ∃ pcK4 hi4, pcK4.toNat = fn.entry.toNat + (c.kl + 4) ∧
        LocalSteps P pc2 hi1 mC (if p + 2 < endV then c.backPcK.toUSize else pcK4) hi4 mC2 ∧
        hi4.size = hi.size ∧ getSlotD hi4 ws.sP = p + 2 ∧ getSlotD hi4 ws.sQ = q + 2 ∧
        q + 2 = q0 + (p + 2 - p0) ∧
        (∀ s : Slot, s ≠ ws.sP → s ≠ ws.sQ → s ≠ ws.sCref → getSlotD hi4 s = getSlotD hi1 s)) := by
  obtain ⟨⟨⟨hst5, hkl4, _, _⟩, _, hKlPc, _⟩, ⟨_, _, hs2, hs3, hs4⟩,
    ⟨hkl0, hkl1, hkl2, hkl3, _⟩, _⟩ := c.hP
  have ⟨hhi1, hns1⟩ := indMeta hsz1 hhi hns
  let mC := indWatchMkMem wstk q0 p0 endV mem hsz hfit hqp0 p hp0 (UInt64.le_of_lt hltP)
  have hmsC : mC.size = mem.size := indWatchMkMem_size ..
  have hszM : mC.size < USize.size := hmsC ▸ hsz
  have ha1 := indWatchPQ_step hsz hfit hqp0 hp0 hltP hqEq
  have ha2 := indWatchPQ_step hsz hfit hqp0 ha1.2.2.1 hlt1 ha1.2.2.2.2
  have hp2Eq : p + 1 + 1 = p + 2 := by rw [UInt64.add_assoc]; rfl
  let cref := ld4 mem (indU32Addr wstk (p + 1)).toUSize (indWatchAddr4_ok hfit hsz hlt1) hsz
  let lv := ld1 mem (vals + w0).toUSize (indAddr1Ok_lt hsz h1a)
  have hfitC2 : (indU32Addr (getSlotD hi1 ws.sWstk) (getSlotD hi1 ws.sP + 1)).toUSize.toNat + 3 <
      mC.size := by rw [hWstk1, hP1]; exact indWatchAddr4_ok (hmsC ▸ hfit) hszM hlt1
  have okCr1 := indOk hns1 (c.lt 6)
  obtain ⟨st2, hpc3⟩ := ind_step_ld4x_disp4 hwf c.hcode hs2 hpc2 (lt_of_add_lt1 hst5) hszM hhi1
    okCr1 (indOk hns1 (c.lt 3)) (indOk hns1 (c.lt 0)) hfitC2
  have hcrefEq : ld4 mC (indU32Addr (getSlotD hi1 ws.sWstk) (getSlotD hi1 ws.sP + 1)).toUSize hfitC2
      hszM = cref :=
    (ld4_off_congr (by rw [hWstk1, hP1]) hfitC2 (indWatchAddr4_ok (hmsC ▸ hfit) hszM hlt1)).trans
      (indWatchMkMem_ld4 hsz hfit hqp0 hp0 (UInt64.le_of_lt hltP)
        (UInt64.le_iff_toNat_le.mpr (ha1.1 ▸ Nat.le_succ _)) hlt1)
  rw [hcrefEq] at st2; obtain ⟨hi2, h2eq, hsz2', hg2⟩ := setSlot_opaque (v := cref) okCr1 hhi1
  rw [← h2eq] at st2; clear h2eq; have hsz2 := hsz2'.trans hsz1
  have ⟨hhi2, hns2⟩ := indMeta hsz2 hhi hns; have okP2 := indOk hns2 (c.lt 0)
  obtain ⟨st3, hpc4⟩ := ind_step_addI hwf c.hcode hs3 hpc3 (lt_of_add_lt1 hst5) hszM hhi2 okP2 okP2
  rw [hg2, indIte_ne (c.ne 0 6), hP1, ind_u64_and_allOnes] at st3
  obtain ⟨hi3, h3eq, hsz3', hg3⟩ := setSlot_opaque (v := p + 2) okP2 hhi2
  rw [← h3eq] at st3; clear h3eq; have hsz3 := hsz3'.trans hsz2
  have ⟨hhi3, hns3⟩ := indMeta hsz3 hhi hns
  have h3Pres : ∀ s : Slot, s ≠ ws.sP → s ≠ ws.sCref → getSlotD hi3 s = getSlotD hi1 s :=
    fun s hP hCr => by rw [hg3, indIte_ne hP, hg2, indIte_ne hCr]
  have h3Vals := (h3Pres _ (c.ne 4 0) (c.ne 4 6)).trans hVals1
  have h3W0 := (h3Pres _ (c.ne 5 0) (c.ne 5 6)).trans hW01
  have h3Wstk := (h3Pres _ (c.ne 3 0) (c.ne 3 6)).trans hWstk1
  have h3Q := (h3Pres _ (c.ne 1 0) (c.ne 1 6)).trans hQ1
  have h3End := (h3Pres _ (c.ne 2 0) (c.ne 2 6)).trans hEnd1
  have h3Cref : getSlotD hi3 ws.sCref = cref := by rw [hg3, indIte_ne (c.ne 6 0), hg2, indIte_eq]
  have h3P : getSlotD hi3 ws.sP = p + 2 := by rw [hg3, indIte_eq]
  have hfitJv : (getSlotD hi3 ws.sVals + getSlotD hi3 ws.sW0).toUSize.toNat < mC.size := by
    rw [h3Vals, h3W0, hmsC]; exact indAddr1Ok_lt hsz h1a
  obtain ⟨hst4, hpc5⟩ := ind_step_jvgt hwf c.hcode hs4 hpc4 hst5 hszM hhi3
    (indOk hns3 (c.lt 4)) (indOk hns3 (c.lt 5)) hfitJv
  have hlvEq : ld1 mC (getSlotD hi3 ws.sVals + getSlotD hi3 ws.sW0).toUSize hfitJv = lv :=
    (ld1_off_congr (congrArg UInt64.toUSize (by rw [h3Vals, h3W0])) hfitJv
      (hmsC.symm ▸ indAddr1Ok_lt hsz h1a)).trans (indWatchMkMem_ld1 hsz hfit hqp0 hp0e hp0
      (UInt64.le_of_lt hltP) h1a hdj)
  rw [hlvEq] at hst4; have hsteps3 := (st2.trans st3).trans hst4
  refine ⟨fun hnsat => ?_, fun hsat => ?_⟩
  · change LocalSteps P pc2 hi1 mC
      (if lv - 1 < 0x7f then c.klPc.toUSize else pc2 + 1 + 1 + 1) hi3 mC at hsteps3
    rw [ite_eq_right hnsat] at hsteps3
    exact ⟨_, hi3, hpc5, hsteps3, hsz3, h3P, h3Q, h3W0, h3Cref, h3Pres⟩
  · change LocalSteps P pc2 hi1 mC
      (if lv - 1 < 0x7f then c.klPc.toUSize else pc2 + 1 + 1 + 1) hi3 mC at hsteps3
    rw [ite_eq_left hsat] at hsteps3
    have hst0Fit : (getSlotD hi3 ws.sWstk + (getSlotD hi3 ws.sQ <<< 2) + 0).toUSize.toNat + 3 <
        mC.size := by
      rw [h3Wstk, h3Q, UInt64.add_zero]; exact indWatchAddr4_ok (hmsC ▸ hfit) hszM ha1.2.1
    have okQ3 := indOk hns3 (c.lt 1)
    obtain ⟨skl0, hpkl1⟩ := ind_step_st4x hwf c.hcode hkl0 hKlPc (lt_of_add_lt hkl4) hszM hhi3
      (indOk hns3 (c.lt 5)) (indOk hns3 (c.lt 3)) okQ3 hst0Fit
    let mC1 := indWatchMkMem wstk q0 p0 endV mem hsz hfit hqp0 (p + 1) ha1.2.2.1 ha1.2.2.2.1
    have hst0Mem : st4 mC (getSlotD hi3 ws.sWstk + (getSlotD hi3 ws.sQ <<< 2) + 0).toUSize
        (getSlotD hi3 ws.sW0) hst0Fit hszM = mC1 := by
      rw [h3W0, hw0,
        st4_off_congr (show (getSlotD hi3 ws.sWstk + (getSlotD hi3 ws.sQ <<< 2) + 0).toUSize =
          (indU32Addr wstk q).toUSize by rw [h3Wstk, h3Q, UInt64.add_zero]; rfl) _ _]
      exact indWatchMkMem_step hsz hfit hqp0 hp0 hltP hqEq
    rw [hst0Mem] at skl0; have hms1 : mC1.size = mem.size := indWatchMkMem_size ..
    have hszM1 : mC1.size < USize.size := hms1 ▸ hsz
    have hqDisp4 : wstk + (q <<< 2) + 4 = indU32Addr wstk (q + 1) := by
      unfold indU32Addr; rw [indWatch_shl2_add1 hfit hsz ha1.2.1, UInt64.add_assoc]
    have hst1Fit : (getSlotD hi3 ws.sWstk + (getSlotD hi3 ws.sQ <<< 2) + 4).toUSize.toNat + 3 <
        mC1.size := by rw [h3Wstk, h3Q, hqDisp4]; exact indWatchAddr4_ok (hms1 ▸ hfit) hszM1 ha2.2.1
    obtain ⟨skl1, hpkl2⟩ := ind_step_st4x hwf c.hcode hkl1 hpkl1 (lt_of_add_lt1 hkl4) hszM1 hhi3
      (indOk hns3 (c.lt 6)) (indOk hns3 (c.lt 3)) okQ3 hst1Fit
    let mC2 := indWatchMkMem wstk q0 p0 endV mem hsz hfit hqp0 (p + 2)
      (hp2Eq ▸ ha2.2.2.1) (hp2Eq ▸ ha2.2.2.2.1)
    have hst1Mem : st4 mC1 (getSlotD hi3 ws.sWstk + (getSlotD hi3 ws.sQ <<< 2) + 4).toUSize
        (getSlotD hi3 ws.sCref) hst1Fit hszM1 = mC2 := by
      rw [h3Cref,
        st4_off_congr (show (getSlotD hi3 ws.sWstk + (getSlotD hi3 ws.sQ <<< 2) + 4).toUSize =
          (indU32Addr wstk (q + 1)).toUSize by rw [h3Wstk, h3Q, hqDisp4]) _ _]
      exact (indWatchMkMem_step hsz hfit hqp0 ha1.2.2.1 hlt1 ha1.2.2.2.2).trans
        (indWatchMkMem_congr hp2Eq ..)
    rw [hst1Mem] at skl1; have hms2 : mC2.size = mem.size := indWatchMkMem_size ..
    have hszM2 : mC2.size < USize.size := hms2 ▸ hsz
    obtain ⟨skl2, hpkl3⟩ := ind_step_addI hwf c.hcode hkl2 hpkl2 (lt_of_add_lt1 hkl4) hszM2 hhi3
      okQ3 okQ3
    rw [h3Q, ind_u64_and_allOnes] at skl2
    obtain ⟨hi4, h4eq, hsz4', hg4⟩ := setSlot_opaque (v := q + 2) okQ3 hhi3
    rw [← h4eq] at skl2; clear h4eq; have hsz4 := hsz4'.trans hsz3
    have ⟨hhi4, hns4⟩ := indMeta hsz4 hhi hns
    obtain ⟨skl3, hpkl4⟩ := sc_step_jult hwf c.hcode hkl3 hpkl3 hkl4 hszM2 hhi4
      (indOk hns4 (c.lt 0)) (indOk hns4 (c.lt 2))
    have h4P : getSlotD hi4 ws.sP = p + 2 := by rw [hg4, indIte_ne (c.ne 0 1), h3P]
    have h4End : getSlotD hi4 ws.sEnd = endV := by rw [hg4, indIte_ne (c.ne 2 1), h3End]
    rw [h4P, h4End] at skl3; have hq2Eq : q + 2 = q0 + (p + 2 - p0) := by
      have h := ha2.2.2.2.2; rw [UInt64.add_assoc] at h; rw [hp2Eq] at h; exact h
    exact ⟨_, hi4, hpkl4, (((hsteps3.trans skl0).trans skl1).trans skl2).trans skl3, hsz4, h4P,
      by rw [hg4, indIte_eq], hq2Eq, fun s hP hQ hCr => by
        rw [hg4, indIte_ne hQ]; exact h3Pres s hP hCr⟩
private theorem watchSkipPost_prepend {P : Prog} {fn : FnInfo} {slice : Array Instr}
    {ws : IndWatchSkipDesc} {c : WatchSkipCtx P fn slice ws} {hi mem hiC hiN : ByteArray}
    {wstk vals q0 p0 endV p pN : UInt64} {hsz : mem.size < USize.size}
    {hfit : wstk.toNat + endV.toNat * 4 ≤ mem.size} {hqp0 : q0 ≤ p0} {hp0e : p0 ≤ endV}
    {pcC pcN : USize} {hp0 : p0 ≤ p} {hltP : p < endV} {hp0N : p0 ≤ pN} {hltPN : pN < endV}
    {resP : UInt64}
    (hpre : LocalSteps P pcC hiC
      (indWatchMkMem wstk q0 p0 endV mem hsz hfit hqp0 p hp0 (UInt64.le_of_lt hltP))
      pcN hiN (indWatchMkMem wstk q0 p0 endV mem hsz hfit hqp0 pN hp0N (UInt64.le_of_lt hltPN)))
    (hpres : ∀ s : Slot, s ≠ ws.sP → s ≠ ws.sQ → s ≠ ws.sW0 → s ≠ ws.sCref → s ≠ ws.sBlk →
      s ≠ ws.sVptr → s ≠ ws.sBv → getSlotD hiN s = getSlotD hiC s)
    (hpost : WatchSkipPost c hi mem wstk vals q0 p0 endV hsz hfit hqp0 hp0e pcN hiN pN hp0N hltPN
      resP) :
    WatchSkipPost c hi mem wstk vals q0 p0 endV hsz hfit hqp0 hp0e pcC hiC p hp0 hltP resP := by
  unfold WatchSkipPost at hpost ⊢
  refine ⟨fun hE => ?_, fun hltR => ?_⟩
  · obtain ⟨pcE, hiE, hpcE, hst2, hszE, hPE, hQE, hPrE⟩ := hpost.1 hE
    exact ⟨pcE, hiE, hpcE, hpre.trans hst2, hszE, hPE, hQE,
      fun s a b c' d e f g => (hPrE s a b c' d e f g).trans (hpres s a b c' d e f g)⟩
  · obtain ⟨hp0R, hBinR, hLrgR⟩ := hpost.2 hltR
    refine ⟨hp0R, fun hbR => ?_, fun hlR => ?_⟩
    · obtain ⟨h1R, hp1R, hp1eR, pcE, hiE, hpcE, hst2, hszE, hPE, hQE, hBlkE, hVpE, hBvE, hPrE⟩ :=
        hBinR hbR
      exact ⟨h1R, hp1R, hp1eR, pcE, hiE, hpcE, hpre.trans hst2, hszE, hPE, hQE, hBlkE, hVpE, hBvE,
        fun s a b c' d e f g => (hPrE s a b c' d e f g).trans (hpres s a b c' d e f g)⟩
    · obtain ⟨hlt1R, hpreR, pcE, hiE, hpcE, hst2, hszE, hPE, hQE, hW0E, hCrE, hPrE⟩ := hLrgR hlR
      exact ⟨hlt1R, hpreR, pcE, hiE, hpcE, hpre.trans hst2, hszE, hPE, hQE, hW0E, hCrE,
        fun s a b c' d e f g => (hPrE s a b c' d e f g).trans (hpres s a b c' d e f g)⟩
private theorem checkIndWatchSkipAt_loop {P : Prog} {fn : FnInfo} {slice : Array Instr}
    {ws : IndWatchSkipDesc} (c : WatchSkipCtx P fn slice ws) {hi mem : ByteArray}
    {wstk vals q0 p0 endV : UInt64} (hwf : Prog.wf P = true) (hsz : mem.size < USize.size)
    (hszEq : mem.usize.toUInt64 = mem.size.toUInt64) (hhi : hi.size < USize.size)
    (hns : fn.numSlots.toNat * 8 ≤ hi.size) (hfit : wstk.toNat + endV.toNat * 4 ≤ mem.size)
    (hqp0 : q0 ≤ p0) (hp0e : p0 ≤ endV) :
    ∀ (n : Nat) (pcC : USize) (hiC : ByteArray) (p q : UInt64) (hp0 : p0 ≤ p) (hltP : p < endV),
      hiC.size = hi.size → pcC.toNat = fn.entry.toNat + c.st →
      getSlotD hiC ws.sP = p → getSlotD hiC ws.sQ = q → q = q0 + (p - p0) →
      getSlotD hiC ws.sEnd = endV → getSlotD hiC ws.sWstk = wstk → getSlotD hiC ws.sVals = vals →
      endV.toNat - p.toNat ≤ n →
      let resP := indWatchSkipScanFast wstk vals (indU32Addr wstk q0) ((endV - q0) <<< 2) endV
        ws.binMask ws.litMask mem.usize.toUInt64 (q0 < p0) mem hsz hszEq hfit p
      resP ≠ 0xffffffffffffffff →
      WatchSkipPost c hi mem wstk vals q0 p0 endV hsz hfit hqp0 hp0e pcC hiC p hp0 hltP resP := by
  obtain ⟨⟨⟨hst5, _, _, hbl1⟩, _, _, hBlPc, hBackK, hBackBl, hEndPc, _⟩, ⟨hs0, hs1, _⟩,
    ⟨_, _, _, _, hkl4i⟩, _, ⟨hbl0, hbl1i⟩⟩ := c.hP
  intro n; induction n with
  | zero => intro _ _ p _ _ hlt _ _ _ _ _ _ _ _ hle _ _; have : p.toNat < endV.toNat := hlt; omega
  | succ m ih =>
    intro pcC hiC p q hp0 hltP hszC hpcC hPC hQC hqEq hEndC hWstkC hValsC hle resP hneFail
    dsimp only [resP] at hneFail ⊢
    have ⟨hhiC, hnsC⟩ := indMeta hszC hhi hns
    let mC := indWatchMkMem wstk q0 p0 endV mem hsz hfit hqp0 p hp0 (UInt64.le_of_lt hltP)
    have hmsC : mC.size = mem.size := indWatchMkMem_size ..
    have hszM : mC.size < USize.size := hmsC ▸ hsz
    have hfitC : (indU32Addr (getSlotD hiC ws.sWstk) (getSlotD hiC ws.sP)).toUSize.toNat + 3 <
        mC.size := by rw [hWstkC, hPC]; exact indWatchAddr4_ok (hmsC ▸ hfit) hszM hltP
    have okW0C := indOk hnsC (c.lt 5)
    obtain ⟨st0, hpc1⟩ := ind_step_ld4x hwf c.hcode hs0 hpcC (lt_of_add_lt hst5) hszM hhiC
      okW0C (indOk hnsC (c.lt 3)) (indOk hnsC (c.lt 0)) hfitC
    let w0 := ld4 mem (indU32Addr wstk p).toUSize (indWatchAddr4_ok hfit hsz hltP) hsz
    have hw0Eq : ld4 mC (indU32Addr (getSlotD hiC ws.sWstk) (getSlotD hiC ws.sP)).toUSize hfitC hszM
        = w0 :=
      (ld4_off_congr (by rw [hWstkC, hPC]) hfitC (indWatchAddr4_ok (hmsC ▸ hfit) hszM hltP)).trans
        (indWatchMkMem_ld4 hsz hfit hqp0 hp0 (UInt64.le_of_lt hltP) (UInt64.le_refl p) hltP)
    rw [hw0Eq] at st0; obtain ⟨hi1, h1eq, hsz1', hg1⟩ := setSlot_opaque (v := w0) okW0C hhiC
    rw [← h1eq] at st0; clear h1eq; have hsz1 := hsz1'.trans hszC
    have ⟨hhi1, hns1⟩ := indMeta hsz1 hhi hns
    obtain ⟨st1, hpc2⟩ :=
      ind_step_jtst hwf c.hcode hs1 hpc1 (lt_of_add_lt1 hst5) hszM hhi1 (indOk hns1 (c.lt 5))
    have hW01 : getSlotD hi1 ws.sW0 = w0 := by rw [hg1, indIte_eq]
    rw [hW01] at st1; have hP1 : getSlotD hi1 ws.sP = p := by rw [hg1, indIte_ne (c.ne 0 5), hPC]
    have hQ1 : getSlotD hi1 ws.sQ = q := by rw [hg1, indIte_ne (c.ne 1 5), hQC]
    have hEnd1 : getSlotD hi1 ws.sEnd = endV := by rw [hg1, indIte_ne (c.ne 2 5), hEndC]
    have hWstk1 : getSlotD hi1 ws.sWstk = wstk := by rw [hg1, indIte_ne (c.ne 3 5), hWstkC]
    have hVals1 : getSlotD hi1 ws.sVals = vals := by rw [hg1, indIte_ne (c.ne 4 5), hValsC]
    have hUnf : indWatchSkipScanFast wstk vals (indU32Addr wstk q0) ((endV - q0) <<< 2) endV
        ws.binMask ws.litMask mem.usize.toUInt64 (q0 < p0) mem hsz hszEq hfit p =
      indWatchSkipScanFast wstk vals (indU32Addr wstk q0) ((endV - q0) <<< 2) endV
        ws.binMask ws.litMask mem.usize.toUInt64 (q0 < p0) mem hsz hszEq hfit p := rfl
    conv at hUnf => rhs; unfold indWatchSkipScanFast; rw [dite_eq_left hltP]
    dsimp only at hUnf
    by_cases hbin : ((w0 &&& ws.binMask) != 0) = true
    · rw [ite_eq_left hbin] at st1 hUnf
      by_cases h1 : (indAddr1Ok mem.usize.toUInt64 (vals + (w0 &&& ws.litMask)) &&
          (!(q0 < p0) || ((endV - q0) <<< 2) ≤ (vals + (w0 &&& ws.litMask)) - indU32Addr wstk q0))
            = true
      · rw [dite_eq_left h1] at hUnf; have h1P := (Bool.and_eq_true _ _).mp h1
        have h1a : indAddr1Ok mem.size.toUInt64 (vals + (w0 &&& ws.litMask)) = true := hszEq ▸ h1P.1
        have ha := indWatchPQ_step hsz hfit hqp0 hp0 hltP hqEq
        obtain ⟨pc7, hiB5, hpb7, hsb, hszB5, hB5P, hB5Q, hB5Blk, hB5Vp, hB5Bv, hB5Pr1⟩ :=
          watchSkip_bin_body c hwf hsz hhi hns hfit hqp0 hp0e hp0 hltP hqEq hsz1 hP1 hQ1
            hWstk1 hVals1 hW01 rfl h1a h1P.2
        have hB5Pres : ∀ s : Slot, s ≠ ws.sP → s ≠ ws.sQ → s ≠ ws.sW0 → s ≠ ws.sCref → s ≠ ws.sBlk →
            s ≠ ws.sVptr → s ≠ ws.sBv → getSlotD hiB5 s = getSlotD hiC s :=
          fun s hP hQ hW0 _ hB hV hBv => by rw [hB5Pr1 s hP hQ hB hV hBv, hg1, indIte_ne hW0]
        have hstepsB := (st0.trans st1).trans hsb
        let bv := ld1 mem (vals + (w0 &&& ws.litMask)).toUSize (indAddr1Ok_lt hsz h1a)
        by_cases hsat : bv - 1 < 0x7f
        · rw [ite_eq_left hsat] at hstepsB hUnf
          let mC1 := indWatchMkMem wstk q0 p0 endV mem hsz hfit hqp0 (p + 1) ha.2.2.1 ha.2.2.2.1
          have hszM1 : mC1.size < USize.size := by rw [indWatchMkMem_size]; exact hsz
          have ⟨hhiB5, hnsB5⟩ := indMeta hszB5 hhi hns
          obtain ⟨sbl0, hpbl1⟩ := sc_step_jult hwf c.hcode hbl0 hBlPc hbl1 hszM1 hhiB5
            (indOk hnsB5 (c.lt 0)) (indOk hnsB5 (c.lt 2))
          have hB5End :=
            (hB5Pr1 _ (c.ne 2 0) (c.ne 2 1) (c.ne 2 7) (c.ne 2 8) (c.ne 2 9)).trans hEnd1
          rw [hB5P, hB5End] at sbl0
          by_cases hlt1 : p + 1 < endV
          · rw [ite_eq_left hlt1] at sbl0
            have hrec := ih c.backPcBl.toUSize hiB5 (p + 1) (q + 1) ha.2.2.1 hlt1 hszB5 hBackBl
              hB5P hB5Q ha.2.2.2.2 hB5End
              ((hB5Pr1 _ (c.ne 3 0) (c.ne 3 1) (c.ne 3 7) (c.ne 3 8) (c.ne 3 9)).trans hWstk1)
              ((hB5Pr1 _ (c.ne 4 0) (c.ne 4 1) (c.ne 4 7) (c.ne 4 8) (c.ne 4 9)).trans hVals1)
              (by omega) (hUnf ▸ hneFail)
            rw [hUnf]; exact watchSkipPost_prepend (hstepsB.trans sbl0) hB5Pres hrec
          · rw [ite_eq_right hlt1] at sbl0
            have hp1Eq : p + 1 = endV := UInt64.toNat.inj (Nat.le_antisymm ha.2.2.2.1
              (Nat.le_of_not_lt (show ¬ (p + 1).toNat < endV.toNat from hlt1)))
            have hEndUnf : indWatchSkipScanFast wstk vals (indU32Addr wstk q0)
                ((endV - q0) <<< 2) endV ws.binMask ws.litMask mem.usize.toUInt64 (q0 < p0) mem
                hsz hszEq hfit (p + 1) = endV := by
              unfold indWatchSkipScanFast; rw [dite_eq_right hlt1, hp1Eq]
            rw [hEndUnf] at hUnf; have sbl1 := ind_step_jmp c.hcode hbl1i hpbl1 hszM1 hhiB5
            have hmEnd : mC1 = indWatchMkMem wstk q0 p0 endV mem hsz hfit hqp0 endV hp0e
                (UInt64.le_refl endV) := indWatchMkMem_congr hp1Eq ..
            rw [hUnf]; unfold WatchSkipPost
            exact ⟨fun _ => ⟨c.endPcK.toUSize, hiB5, hEndPc,
              hmEnd ▸ ((hstepsB.trans sbl0).trans sbl1),
              hszB5, hB5P.trans hp1Eq, by rw [hB5Q, ha.2.2.2.2, hp1Eq], hB5Pres⟩,
              fun hltR => absurd hltR (UInt64.lt_irrefl _)⟩
        · rw [ite_eq_right hsat] at hstepsB hUnf; rw [hUnf]; unfold WatchSkipPost
          exact ⟨fun hE => absurd (hE ▸ hltP) (UInt64.lt_irrefl _), fun _ =>
            ⟨hp0, fun _ => ⟨h1a, ha.2.2.1, ha.2.2.2.1, pc7, hiB5, hpb7, hstepsB, hszB5, hB5P,
              hB5Q.trans ha.2.2.2.2, hB5Blk, hB5Vp, hB5Bv, hB5Pres⟩, fun hnb => absurd hbin hnb⟩⟩
      · rw [dite_eq_right h1] at hUnf; exact absurd hUnf hneFail
    · rw [ite_eq_right hbin] at st1 hUnf
      by_cases hlt1 : p + 1 < endV
      · rw [dite_eq_left hlt1] at hUnf
        by_cases h1 : (indAddr1Ok mem.usize.toUInt64 (vals + w0) &&
            (!(q0 < p0) || ((endV - q0) <<< 2) ≤ (vals + w0) - indU32Addr wstk q0)) = true
        · rw [dite_eq_left h1] at hUnf; have h1P := (Bool.and_eq_true _ _).mp h1
          have h1a : indAddr1Ok mem.size.toUInt64 (vals + w0) = true := hszEq ▸ h1P.1
          have hbody := watchSkip_large_body c hwf hsz hhi hns hfit hqp0 hp0e hp0 hltP hlt1 hqEq
            hpc2 hsz1 hP1 hQ1 hEnd1 hWstk1 hVals1 hW01 rfl h1a h1P.2
          let lv := ld1 mem (vals + w0).toUSize (indAddr1Ok_lt hsz h1a)
          by_cases hsat : lv - 1 < 0x7f
          · rw [ite_eq_left hsat] at hUnf
            have ha1 := indWatchPQ_step hsz hfit hqp0 hp0 hltP hqEq
            have ha2 := indWatchPQ_step hsz hfit hqp0 ha1.2.2.1 hlt1 ha1.2.2.2.2
            have hp2Eq : p + 1 + 1 = p + 2 := by rw [UInt64.add_assoc]; rfl
            obtain ⟨pcK4, hi4, hpkl4, hskl, hsz4, h4P, h4Q, hq2Eq, h4Pr1⟩ := hbody.2 hsat
            have h4Pres : ∀ s : Slot, s ≠ ws.sP → s ≠ ws.sQ → s ≠ ws.sW0 → s ≠ ws.sCref →
                s ≠ ws.sBlk → s ≠ ws.sVptr → s ≠ ws.sBv → getSlotD hi4 s = getSlotD hiC s :=
              fun s hP hQ hW0 hCr _ _ _ => by rw [h4Pr1 s hP hQ hCr, hg1, indIte_ne hW0]
            have hstepsKl := (st0.trans st1).trans hskl
            let mC2 := indWatchMkMem wstk q0 p0 endV mem hsz hfit hqp0 (p + 2)
              (hp2Eq ▸ ha2.2.2.1) (hp2Eq ▸ ha2.2.2.2.1)
            have hszM2 : mC2.size < USize.size := by rw [indWatchMkMem_size]; exact hsz
            have ⟨hhi4, _⟩ := indMeta hsz4 hhi hns
            by_cases hlt2 : p + 2 < endV
            · rw [ite_eq_left hlt2] at hstepsKl
              have hp2N : (p + 2).toNat = p.toNat + 2 := by rw [← hp2Eq, ha2.1, ha1.1]
              have hrec := ih c.backPcK.toUSize hi4 (p + 2) (q + 2) (hp2Eq ▸ ha2.2.2.1) hlt2 hsz4
                hBackK h4P h4Q hq2Eq
                ((h4Pr1 _ (c.ne 2 0) (c.ne 2 1) (c.ne 2 6)).trans hEnd1)
                ((h4Pr1 _ (c.ne 3 0) (c.ne 3 1) (c.ne 3 6)).trans hWstk1)
                ((h4Pr1 _ (c.ne 4 0) (c.ne 4 1) (c.ne 4 6)).trans hVals1)
                (by omega) (hUnf ▸ hneFail)
              rw [hUnf]; exact watchSkipPost_prepend hstepsKl h4Pres hrec
            · rw [ite_eq_right hlt2] at hstepsKl
              have hp2EqE : p + 2 = endV := UInt64.toNat.inj (Nat.le_antisymm
                (hp2Eq ▸ ha2.2.2.2.1)
                (Nat.le_of_not_lt (show ¬ (p + 2).toNat < endV.toNat from hlt2)))
              have hEndUnf : indWatchSkipScanFast wstk vals (indU32Addr wstk q0)
                  ((endV - q0) <<< 2) endV ws.binMask ws.litMask mem.usize.toUInt64 (q0 < p0) mem
                  hsz hszEq hfit (p + 2) = endV := by
                unfold indWatchSkipScanFast; rw [dite_eq_right hlt2, hp2EqE]
              rw [hEndUnf] at hUnf; have skl4 := ind_step_jmp c.hcode hkl4i hpkl4 hszM2 hhi4
              have hmEnd : mC2 = indWatchMkMem wstk q0 p0 endV mem hsz hfit hqp0 endV hp0e
                  (UInt64.le_refl endV) := indWatchMkMem_congr hp2EqE ..
              rw [hUnf]; unfold WatchSkipPost
              exact ⟨fun _ => ⟨c.endPcK.toUSize, hi4, hEndPc, hmEnd ▸ (hstepsKl.trans skl4),
                hsz4, h4P.trans hp2EqE, by rw [h4Q, hq2Eq, hp2EqE], h4Pres⟩,
                fun hltR => absurd hltR (UInt64.lt_irrefl _)⟩
          · rw [ite_eq_right hsat] at hUnf
            obtain ⟨pc5, hi3, hpc5, hst3, hsz3, h3P, h3Q, h3W0, h3Cr, h3Pr1⟩ := hbody.1 hsat
            rw [hUnf]; unfold WatchSkipPost
            exact ⟨fun hE => absurd (hE ▸ hltP) (UInt64.lt_irrefl _), fun _ =>
              ⟨hp0, fun hb => absurd hb hbin, fun _ =>
                ⟨hlt1, hp0, pc5, hi3, hpc5, (st0.trans st1).trans hst3, hsz3, h3P, h3Q.trans hqEq,
                  h3W0, h3Cr, fun s hP _ hW0 hCr _ _ _ => by
                    rw [h3Pr1 s hP hCr, hg1, indIte_ne hW0]⟩⟩⟩
        · rw [dite_eq_right h1] at hUnf; exact absurd hUnf hneFail
      · rw [dite_eq_right hlt1] at hUnf; exact absurd hUnf hneFail
private theorem indWatch_q2_le_p0 {q0 p0 endV : UInt64} (hq0 : q0 < endV) (hq1 : q0 + 1 < p0) :
    q0.toNat + 2 ≤ p0.toNat := by
  have h1 := ind_u64_add1_toNat hq0; have hlt : (q0 + 1).toNat < p0.toNat := hq1
  rw [h1] at hlt; exact hlt
private theorem indWatch_ne_ff_of_lt {pF endV : UInt64} (hlt : pF < endV) :
    pF ≠ 0xffffffffffffffff := fun h => by
  have hltN : pF.toNat < endV.toNat := hlt; rw [h] at hltN
  exact Nat.not_lt_of_ge (Nat.le_sub_one_of_lt endV.toNat_lt) hltN
private theorem indWatch_ne_ff_of_fit {wstk endV : UInt64} {memSz : Nat}
    (hsz : memSz < USize.size) (hfit : wstk.toNat + endV.toNat * 4 ≤ memSz) :
    endV ≠ 0xffffffffffffffff := fun h => by
  have husz : USize.size ≤ 2 ^ 64 := USize.size_le
  have hff : (0xffffffffffffffff : UInt64).toNat = 2 ^ 64 - 1 := rfl
  have := congrArg UInt64.toNat h; rw [hff] at this; omega
private theorem ok_dite_split {p : Prop} [Decidable p] {α : Type} {ex : α} {R : Prop}
    {hi' mem' : ByteArray} {t : p → KernelLinOut α} {e : ¬ p → KernelLinOut α}
    (h : dite p t e = .ok ex hi' mem')
    (kt : ∀ hp, t hp = .ok ex hi' mem' → R) (ke : ∀ hnp, e hnp = .ok ex hi' mem' → R) : R :=
  if hp : p then kt hp ((dite_eq_left hp).symm.trans h) else ke hp ((dite_eq_right hp).symm.trans h)
private theorem ok_ite_split {p : Prop} [Decidable p] {α : Type} {ex : α} {R : Prop}
    {hi' mem' : ByteArray} {t e : KernelLinOut α}
    (h : (if p then t else e) = .ok ex hi' mem')
    (kt : p → t = .ok ex hi' mem' → R) (ke : ¬ p → e = .ok ex hi' mem' → R) : R :=
  if hp : p then kt hp ((ite_eq_left hp).symm.trans h) else ke hp ((ite_eq_right hp).symm.trans h)
private theorem execIndWatchSkipHi_ok_elim {d : IndWatchSkipDesc} {hi hi' mem mem' : ByteArray}
    {hhi : hi.size < USize.size} {nextOff : Nat} {R : Prop}
    (hexec : execIndWatchSkipHi d hi mem hhi = .ok nextOff hi' mem')
    (k : ∀ (hsz : mem.size < USize.size)
      (okP : Frame.SlotOk hi d.sP) (okQ : Frame.SlotOk hi d.sQ)
      (okEnd : Frame.SlotOk hi d.sEnd) (okWstk : Frame.SlotOk hi d.sWstk)
      (okVals : Frame.SlotOk hi d.sVals) (okW0 : Frame.SlotOk hi d.sW0)
      (okCref : Frame.SlotOk hi d.sCref)
      (hrg : (Frame.get hi d.sQ okQ hhi < Frame.get hi d.sP okP hhi &&
        Frame.get hi d.sQ okQ hhi + 1 < Frame.get hi d.sP okP hhi &&
        Frame.get hi d.sP okP hhi ≤ Frame.get hi d.sEnd okEnd hhi &&
        Frame.get hi d.sWstk okWstk hhi ≤ mem.size.toUInt64 &&
        Frame.get hi d.sEnd okEnd hhi ≤
          ((mem.size.toUInt64 - Frame.get hi d.sWstk okWstk hhi) >>> 2)) = true),
      hi'.size = hi.size →
      let p0 := Frame.get hi d.sP okP hhi; let q0 := Frame.get hi d.sQ okQ hhi
      let endV := Frame.get hi d.sEnd okEnd hhi; let wstk := Frame.get hi d.sWstk okWstk hhi
      let vals := Frame.get hi d.sVals okVals hhi
      let w0In := Frame.get hi d.sW0 okW0 hhi; let crefIn := Frame.get hi d.sCref okCref hhi
      have hr4 := ((Bool.and_eq_true _ _).mp hrg).1; have hr3 := ((Bool.and_eq_true _ _).mp hr4).1
      have hr2 := ((Bool.and_eq_true _ _).mp hr3).1
      have hfit : wstk.toNat + endV.toNat * 4 ≤ mem.size :=
        indWatchRange4_fit hsz ((Bool.and_eq_true _ _).mpr
          ⟨((Bool.and_eq_true _ _).mp hr4).2, ((Bool.and_eq_true _ _).mp hrg).2⟩)
      have hklB := indWatchKl_bounds hsz hfit
        (of_decide_eq_true ((Bool.and_eq_true _ _).mp hr2).1)
        (of_decide_eq_true ((Bool.and_eq_true _ _).mp hr2).2)
        (of_decide_eq_true ((Bool.and_eq_true _ _).mp hr3).2)
      let m2 := indWatchStoreKl wstk q0 w0In crefIn mem hsz
        (indWatchAddr4_ok hfit hsz hklB.1) (indWatchAddr4_ok hfit hsz hklB.2.1)
      let q1 := q0 + 2
      let pF := indWatchSkipScanFast wstk vals (indU32Addr wstk q0) ((endV - q0) <<< 2)
        endV d.binMask d.litMask mem.usize.toUInt64 true mem hsz (ind_usize_toUInt64 hsz) hfit p0
      (∀ {Q : Prop},
        (p0 < endV → ∀ (hltF : pF < endV),
          let w0 := ld4 mem (indU32Addr wstk pF).toUSize (indWatchAddr4_ok hfit hsz hltF) hsz
          ((w0 &&& d.binMask) != 0) = true →
          ∀ (h1a : indAddr1Ok mem.size.toUInt64 (vals + (w0 &&& d.litMask)) = true),
            let blk := w0 &&& d.litMask; let vptr := vals + blk
            let bv := ld1 mem vptr.toUSize (indAddr1Ok_lt hsz h1a)
            nextOff = d.binUnsatOff →
            mem' = (if hcp : q1 < p0 && p0 ≤ pF + 1 && pF + 1 ≤ endV then
              have hf := indWatchCopy_fits (m2.2.symm ▸ hsz) (m2.2.symm ▸ hfit) hklB.2.2
                (of_decide_eq_true ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hcp).1).2)
                (of_decide_eq_true ((Bool.and_eq_true _ _).mp hcp).2)
              indWatchCopyLoop (indU32Addr wstk q1).toUSize (indU32Addr wstk p0).toUSize
                (pF + 1 - p0).toUSize m2.1 (m2.2.symm ▸ hsz) hf.1 hf.2 else m2.1) →
            (∀ s, getSlotD hi' s =
              if s = d.sBv then bv else if s = d.sVptr then vptr else if s = d.sBlk then blk
              else if s = d.sQ then q1 + (pF + 1 - p0) else if s = d.sP then pF + 1
              else getSlotD hi s) → Q) →
        (p0 < endV → ∀ (hltF : pF < endV),
          let w0 := ld4 mem (indU32Addr wstk pF).toUSize (indWatchAddr4_ok hfit hsz hltF) hsz
          ((w0 &&& d.binMask) != 0) ≠ true →
          ∀ (hlt1 : pF + 1 < endV),
            let cref := ld4 mem (indU32Addr wstk (pF + 1)).toUSize
              (indWatchAddr4_ok hfit hsz hlt1) hsz
            nextOff = d.largeUnsatOff →
            mem' = (if hcp : q1 < p0 && p0 < pF then
              have hf := indWatchCopy_fits (m2.2.symm ▸ hsz) (m2.2.symm ▸ hfit) hklB.2.2
                (UInt64.le_of_lt (of_decide_eq_true ((Bool.and_eq_true _ _).mp hcp).2))
                (UInt64.le_of_lt hltF)
              indWatchCopyLoop (indU32Addr wstk q1).toUSize (indU32Addr wstk p0).toUSize
                (pF - p0).toUSize m2.1 (m2.2.symm ▸ hsz) hf.1 hf.2 else m2.1) →
            (∀ s, getSlotD hi' s =
              if s = d.sCref then cref else if s = d.sW0 then w0
              else if s = d.sQ then q1 + (pF - p0) else if s = d.sP then pF + 2
              else getSlotD hi s) → Q) →
        (∀ (hltP : p0 < endV), ¬ pF < endV → pF = endV → nextOff = d.endOff →
          mem' = indWatchMkMem wstk q1 p0 endV m2.1 (m2.2.symm ▸ hsz) (m2.2.symm ▸ hfit) hklB.2.2
            endV (UInt64.le_of_lt hltP) (UInt64.le_refl endV) →
          (∀ s, getSlotD hi' s =
            if s = d.sQ then q1 + (endV - p0) else if s = d.sP then endV else getSlotD hi s) → Q) →
        (¬ p0 < endV → nextOff = d.endOff → mem' = m2.1 →
          (∀ s, getSlotD hi' s = if s = d.sQ then q1 else getSlotD hi s) → Q) → Q) → R) : R := by
  unfold execIndWatchSkipHi at hexec
  refine ok_dite11 hexec fun hsz okP okQ okEnd okWstk okVals okW0 okCref _ _ _ hexec => ?_
  extract_lets at hexec; obtain ⟨hrg, hexec⟩ := dite_ok_elim hexec
  have hszEq := ind_usize_toUInt64 hsz; extract_lets at hexec
  refine ok_dite_split hexec (fun hltP hexec => ?_) (fun hnltP hexec => ?_)
  · refine ok_dite_split hexec (fun hltF hexec => ?_) (fun hnltF hexec => ?_)
    · extract_lets at hexec
      refine ok_ite_split hexec (fun hbin hexec => ?_) (fun hbin hexec => ?_)
      · obtain ⟨h1a, hexec⟩ := dite_ok_elim hexec
        extract_lets at hexec; injection hexec with hnx hhi' hmem'
        exact k hsz okP okQ okEnd okWstk okVals okW0 okCref (hszEq ▸ hrg)
          (by rw [← hhi']; exact (indSetSz ..).2) fun kB _ _ _ =>
          kB hltP hltF hbin ((congrArg (indAddr1Ok · _) hszEq).symm.trans h1a)
            hnx.symm hmem'.symm fun s => by
              rw [← hhi']
              exact indSet_step (indSet_step (indSet_step (indSet_step getSlotD_indSetSz)))
      · obtain ⟨hlt1, hexec⟩ := dite_ok_elim hexec
        extract_lets at hexec; injection hexec with hnx hhi' hmem'
        exact k hsz okP okQ okEnd okWstk okVals okW0 okCref (hszEq ▸ hrg)
          (by rw [← hhi']; exact (indSetSz ..).2) fun _ kL _ _ =>
          kL hltP hltF hbin hlt1 hnx.symm hmem'.symm fun s => by
            rw [← hhi']; exact indSet_step (indSet_step (indSet_step getSlotD_indSetSz))
    · obtain ⟨heqE, hexec⟩ := ite_ok_elim hexec
      extract_lets at hexec; injection hexec with hnx hhi' hmem'
      exact k hsz okP okQ okEnd okWstk okVals okW0 okCref (hszEq ▸ hrg)
        (by rw [← hhi']; exact (indSetSz ..).2) fun _ _ kE _ =>
        kE hltP hnltF (beq_iff_eq.mp heqE) hnx.symm hmem'.symm fun s => by
          rw [← hhi']; exact indSet_step getSlotD_indSetSz
  · injection hexec with hnx hhi' hmem'
    exact k hsz okP okQ okEnd okWstk okVals okW0 okCref (hszEq ▸ hrg)
      (by rw [← hhi']; exact (indSetSz ..).2) fun _ _ _ kS =>
      kS hnltP hnx.symm hmem'.symm fun s => by rw [← hhi']; exact getSlotD_indSetSz
private theorem checkIndWatchSkipAt_with_ctx {P : Prog} {fn : FnInfo} {slice : Array Instr}
    {liveIn : Array (Array Bool)} {ws : IndWatchSkipDesc} (ctx : WatchSkipCtx P fn slice ws)
    {pc : USize} {hi hi' mem mem' : ByteArray} {nextOff : Nat}
    (hwf : Prog.wf P = true) (hsz : mem.size < USize.size) (hhi : hi.size < USize.size)
    (hns : fn.numSlots.toNat * 8 ≤ hi.size) (hpc : pc.toNat = fn.entry.toNat + ctx.kl)
    (hLrgOff : ws.largeUnsatOff = ctx.st + 5) (hBinOff : ws.binUnsatOff = ctx.bin + 7)
    (hLSz : (liveIn.getD (ctx.st + 5) #[]).size = fn.numSlots.toNat)
    (hBSz : (liveIn.getD (ctx.bin + 7) #[]).size = fn.numSlots.toNat)
    (hESz : (liveIn.getD ws.endOff #[]).size = fn.numSlots.toNat)
    (hLBlk : (liveIn.getD (ctx.st + 5) #[]).getD ws.sBlk.toNat false = false)
    (hLVptr : (liveIn.getD (ctx.st + 5) #[]).getD ws.sVptr.toNat false = false)
    (hLBv : (liveIn.getD (ctx.st + 5) #[]).getD ws.sBv.toNat false = false)
    (hBW0 : (liveIn.getD (ctx.bin + 7) #[]).getD ws.sW0.toNat false = false)
    (hBCref : (liveIn.getD (ctx.bin + 7) #[]).getD ws.sCref.toNat false = false)
    (hEW0 : (liveIn.getD ws.endOff #[]).getD ws.sW0.toNat false = false)
    (hECref : (liveIn.getD ws.endOff #[]).getD ws.sCref.toNat false = false)
    (hEBlk : (liveIn.getD ws.endOff #[]).getD ws.sBlk.toNat false = false)
    (hEVptr : (liveIn.getD ws.endOff #[]).getD ws.sVptr.toNat false = false)
    (hEBv : (liveIn.getD ws.endOff #[]).getD ws.sBv.toNat false = false)
    (hexec : execIndWatchSkipHi ws hi mem hhi = .ok nextOff hi' mem') :
    ∃ pcEnd hiEnd, pcEnd.toNat = fn.entry.toNat + nextOff ∧
      LocalSteps P pc hi mem pcEnd hiEnd mem' ∧
      FrameLiveAgree fn.numSlots (liveIn.getD nextOff #[]) hiEnd hi' := by
  obtain ⟨⟨⟨_, hkl4, _, _⟩, _, _, _, hBackK, _, hEndPc, _⟩, _,
    ⟨hkl0, hkl1, hkl2, hkl3, hkl4i⟩, _⟩ := ctx.hP
  refine execIndWatchSkipHi_ok_elim hexec fun _ okP okQ okEnd okWstk okVals okW0 okCref
      hrg' hhi'Sz hsplit => ?_
  have hszEq := ind_usize_toUInt64 hsz
  refine lba5 hrg' fun hq0b hq1b hp0Eb hwstkb hendb => ?_
  have hq0p : Frame.get hi ws.sQ okQ hhi < Frame.get hi ws.sP okP hhi := of_decide_eq_true hq0b
  have hq1p : Frame.get hi ws.sQ okQ hhi + 1 < Frame.get hi ws.sP okP hhi := of_decide_eq_true hq1b
  have hp0E : Frame.get hi ws.sP okP hhi ≤ Frame.get hi ws.sEnd okEnd hhi := of_decide_eq_true hp0Eb
  let p0 := Frame.get hi ws.sP okP hhi; let q0 := Frame.get hi ws.sQ okQ hhi
  let endV := Frame.get hi ws.sEnd okEnd hhi; let wstk := Frame.get hi ws.sWstk okWstk hhi
  let vals := Frame.get hi ws.sVals okVals hhi
  let w0In := Frame.get hi ws.sW0 okW0 hhi; let crefIn := Frame.get hi ws.sCref okCref hhi
  have hfit : wstk.toNat + endV.toNat * 4 ≤ mem.size :=
    indWatchRange4_fit hsz ((Bool.and_eq_true _ _).mpr ⟨hwstkb, hendb⟩)
  have hklB := indWatchKl_bounds hsz hfit hq0p hq1p hp0E
  have hfit0 := indWatchAddr4_ok hfit hsz hklB.1; have hfit1 := indWatchAddr4_ok hfit hsz hklB.2.1
  have hst0Fit :
      (getSlotD hi ws.sWstk + (getSlotD hi ws.sQ <<< 2) + 0).toUSize.toNat + 3 < mem.size := by
    rw [getSlotD_eq okWstk hhi, getSlotD_eq okQ hhi, UInt64.add_zero]; exact hfit0
  obtain ⟨sk0, hpk1⟩ := ind_step_st4x hwf ctx.hcode hkl0 hpc (lt_of_add_lt hkl4) hsz hhi
    okW0 okWstk okQ hst0Fit
  let m1 := st4 mem (indU32Addr wstk q0).toUSize w0In hfit0 hsz
  have hm1Sz : m1.size = mem.size := by unfold m1 st4; exact ByteArray.size_usetUInt32LE ..
  have hsk0M : st4 mem (getSlotD hi ws.sWstk + (getSlotD hi ws.sQ <<< 2) + 0).toUSize
      (getSlotD hi ws.sW0) hst0Fit hsz = m1 := by
    rw [getSlotD_eq okW0 hhi]
    exact st4_off_congr
      (by rw [getSlotD_eq okWstk hhi, getSlotD_eq okQ hhi, UInt64.add_zero]; rfl) _ _
  rw [hsk0M] at sk0
  have hst1Addr :
      getSlotD hi ws.sWstk + (getSlotD hi ws.sQ <<< 2) + 4 = indU32Addr wstk (q0 + 1) := by
    rw [getSlotD_eq okWstk hhi, getSlotD_eq okQ hhi]
    unfold indU32Addr; rw [indWatch_shl2_add1 hfit hsz hklB.1, UInt64.add_assoc]
  have hst1Fit :
      (getSlotD hi ws.sWstk + (getSlotD hi ws.sQ <<< 2) + 4).toUSize.toNat + 3 < m1.size := by
    rw [hst1Addr, hm1Sz]; exact hfit1
  obtain ⟨sk1, hpk2⟩ := ind_step_st4x hwf ctx.hcode hkl1 hpk1 (lt_of_add_lt1 hkl4)
    (hm1Sz.symm ▸ hsz) hhi okCref okWstk okQ hst1Fit
  let m2 := indWatchStoreKl wstk q0 w0In crefIn mem hsz hfit0 hfit1
  have hsk1M : st4 m1 (getSlotD hi ws.sWstk + (getSlotD hi ws.sQ <<< 2) + 4).toUSize
      (getSlotD hi ws.sCref) hst1Fit (hm1Sz.symm ▸ hsz) = m2.1 := by
    rw [getSlotD_eq okCref hhi]; unfold m2 indWatchStoreKl; dsimp only
    exact st4_off_congr (congrArg UInt64.toUSize hst1Addr) hst1Fit (hm1Sz.symm ▸ hfit1)
  rw [hsk1M] at sk1
  have hszM2 : m2.1.size < USize.size := m2.2.symm ▸ hsz
  obtain ⟨sk2, hpk3⟩ := ind_step_addI hwf ctx.hcode hkl2 hpk2 (lt_of_add_lt1 hkl4) hszM2 hhi okQ okQ
  rw [getSlotD_eq okQ hhi, ind_u64_and_allOnes] at sk2; let q1 := q0 + 2
  obtain ⟨hi1, h1eq, hsz1, hg1⟩ := setSlot_opaque (v := q1) okQ hhi
  rw [← h1eq] at sk2; clear h1eq; have ⟨hhi1, hns1⟩ := indMeta hsz1 hhi hns
  obtain ⟨sk3, hpk4⟩ := sc_step_jult hwf ctx.hcode hkl3 hpk3 hkl4 hszM2 hhi1
    (indOk hns1 (ctx.lt 0)) (indOk hns1 (ctx.lt 2))
  have h1Qne : ∀ s, s ≠ ws.sQ → getSlotD hi1 s = getSlotD hi s :=
    fun s h => by rw [hg1, indIte_ne h]
  have h1P := (h1Qne _ (ctx.ne 0 1)).trans (getSlotD_eq okP hhi)
  have h1Q : getSlotD hi1 ws.sQ = q1 := by rw [hg1, indIte_eq]
  have h1End := (h1Qne _ (ctx.ne 2 1)).trans (getSlotD_eq okEnd hhi)
  have h1Wstk := (h1Qne _ (ctx.ne 3 1)).trans (getSlotD_eq okWstk hhi)
  have h1Vals := (h1Qne _ (ctx.ne 4 1)).trans (getSlotD_eq okVals hhi)
  rw [h1P, h1End] at sk3; have hPre := ((sk0.trans sk1).trans sk2).trans sk3
  have hfit2 : wstk.toNat + endV.toNat * 4 ≤ m2.1.size := m2.2.symm ▸ hfit
  have hq2LeP0 := indWatch_q2_le_p0 hklB.1 hq1p
  let pF := indWatchSkipScanFast wstk vals (indU32Addr wstk q0) ((endV - q0) <<< 2)
    endV ws.binMask ws.litMask mem.usize.toUInt64 true mem hsz hszEq hfit p0
  let pF2 := indWatchSkipScanFast wstk vals (indU32Addr wstk q1) ((endV - q1) <<< 2)
    endV ws.binMask ws.litMask m2.1.usize.toUInt64 (q1 < p0) m2.1 hszM2
    (ind_usize_toUInt64 hszM2) hfit2 p0
  have hLoop : ∀ (hltP : p0 < endV), pF2 ≠ 0xffffffffffffffff →
      WatchSkipPost ctx hi m2.1 wstk vals q1 p0 endV hszM2 hfit2 hklB.2.2
        (UInt64.le_of_lt hltP) ctx.backPcK.toUSize hi1 p0 (UInt64.le_refl p0) hltP pF2 :=
    fun hltP => checkIndWatchSkipAt_loop ctx hwf hszM2 (ind_usize_toUInt64 hszM2) hhi hns
      hfit2 hklB.2.2 (UInt64.le_of_lt hltP) (endV.toNat - p0.toNat) ctx.backPcK.toUSize hi1 p0 q1
      (UInt64.le_refl p0) hltP hsz1 hBackK h1P h1Q (by rw [UInt64.sub_self, UInt64.add_zero])
      h1End h1Wstk h1Vals (Nat.le_refl _)
  have hInitM : ∀ (hltP : p0 < endV),
      indWatchMkMem wstk q1 p0 endV m2.1 hszM2 hfit2 hklB.2.2 p0 (UInt64.le_refl p0)
        (UInt64.le_of_lt hltP) = m2.1 := fun _ => by
    unfold indWatchMkMem; by_cases hq : q1 < p0
    · rw [ite_eq_left hq]; unfold indWatchCopyLoop; rw [dite_eq_left (by simp)]
    · rw [ite_eq_right hq]
  have hM2Eq (hneF : pF ≠ 0xffffffffffffffff) :=
    indWatchSkipScanFast_mem2_eq (w0In := w0In) (crefIn := crefIn) hsz hszEq hfit hq0p hq1p hp0E
      hfit0 hfit1 (endV.toNat - p0.toNat) p0 (UInt64.le_refl p0) (Nat.le_refl _) hneF
  have hw0EqFn : ∀ (hltF : pF < endV) (hpFEq2 : pF = pF2) (_ : p0 ≤ pF2),
      ld4 m2.1 (indU32Addr wstk pF2).toUSize (indWatchAddr4_ok hfit2 hszM2 (hpFEq2 ▸ hltF)) hszM2 =
        ld4 mem (indU32Addr wstk pF).toUSize (indWatchAddr4_ok hfit hsz hltF) hsz :=
    fun hltF hpFEq2 hp0F =>
      (ld4_off_congr (congrArg (fun x => (indU32Addr wstk x).toUSize) hpFEq2.symm) _ _).trans
        (indWatchStoreKl_ld4_ge hsz hfit hklB.1 hklB.2.1
          (Nat.le_trans hq2LeP0 (show p0 ≤ pF from hpFEq2.symm ▸ hp0F)) hltF hfit0 hfit1)
  refine hsplit (fun hltP hltF hbin h1a hnx hmem' hget => ?_)
    (fun hltP hltF hbin hlt1 hnx hmem' hget => ?_)
    (fun hltP _ hpFEq hnx hmem' hget => ?_) (fun hnltP hnx hmem' hget => ?_)
  · rw [hBinOff] at hnx; subst hnx; subst hmem'; rw [ite_eq_left hltP] at hPre
    have hneF := indWatch_ne_ff_of_lt hltF; have ⟨hpFEq2Raw, hbinDisj⟩ := hM2Eq hneF
    have hpFEq2 : pF = pF2 := hpFEq2Raw
    have hmain := hLoop hltP (hpFEq2 ▸ hneF); unfold WatchSkipPost at hmain
    dsimp only at hmain; rw [hInitM hltP] at hmain
    obtain ⟨hp0F, hBinF, _⟩ := hmain.2 (hpFEq2 ▸ hltF)
    let w0 := ld4 mem (indU32Addr wstk pF).toUSize (indWatchAddr4_ok hfit hsz hltF) hsz
    have hw0Eq2 := hw0EqFn hltF hpFEq2 hp0F
    obtain ⟨_, hp1L, hp1e, pcE, hiE, hpcE, hsteps, hszE, hPE, hQE, hBlkE, hVpE, hBvE, hPrE⟩ :=
      hBinF (by rw [hw0Eq2]; exact hbin)
    have hbvEq : ld1 m2.1 (vals + (w0 &&& ws.litMask)).toUSize
        (indAddr1Ok_lt hszM2 (m2.2.symm ▸ h1a)) =
        ld1 mem (vals + (w0 &&& ws.litMask)).toUSize (indAddr1Ok_lt hsz h1a) :=
      (indWatchStoreKl_ld1_disj (w0In := w0In) (crefIn := crefIn) hsz hfit hklB.1 hklB.2.1
        (Nat.le_trans hq2LeP0 hp0E) hfit0 hfit1 h1a (hbinDisj hltF hbin)).1
    have hp1L' : p0 ≤ pF + 1 := hpFEq2.symm ▸ hp1L; have hp1e' : pF + 1 ≤ endV := hpFEq2.symm ▸ hp1e
    have hcpEq := indWatch_copy_eq_mkMem hszM2 hfit2 hklB.2.2 hp1L' hp1e'
    have hmCong : indWatchMkMem wstk q1 p0 endV m2.1 hszM2 hfit2 hklB.2.2 (pF2 + 1) hp1L hp1e =
        indWatchMkMem wstk q1 p0 endV m2.1 hszM2 hfit2 hklB.2.2 (pF + 1) hp1L' hp1e' :=
      indWatchMkMem_congr (congrArg (· + 1) hpFEq2.symm) ..
    refine ⟨pcE, hiE, hpcE, hcpEq.symm ▸ (hPre.trans (hmCong ▸ hsteps)),
      sc_frameLiveAgree_of_getSlotD hBSz (hszE.symm ▸ hns) (hszE.symm ▸ hhi)
        (hhi'Sz.symm ▸ hns) (hhi'Sz.symm ▸ hhi) fun s _ hlv => ?_⟩
    rw [hget s]; symm
    exact ite_slot_elim (by rintro rfl; exact
        ((ld1_off_congr (by rw [hw0Eq2]) _ _).trans hbvEq).symm.trans hBvE.symm) fun h1 =>
      ite_slot_elim (by rintro rfl; exact
        (congrArg (fun x => vals + (x &&& ws.litMask)) hw0Eq2.symm).trans hVpE.symm) fun h2 =>
      ite_slot_elim (by rintro rfl; exact
        (congrArg (· &&& ws.litMask) hw0Eq2.symm).trans hBlkE.symm) fun h3 =>
      ite_slot_elim (by rintro rfl; exact
        (congrArg (fun x => q1 + (x + 1 - p0)) hpFEq2).trans hQE.symm) fun h4 =>
      ite_slot_elim (by rintro rfl; exact (congrArg (· + 1) hpFEq2).trans hPE.symm) fun h5 =>
        Eq.symm ((hPrE s h5 h4 (fun h => by rw [h, hBW0] at hlv; cases hlv)
          (fun h => by rw [h, hBCref] at hlv; cases hlv) h3 h2 h1).trans (h1Qne s h4))
  · rw [hLrgOff] at hnx; subst hnx; subst hmem'; rw [ite_eq_left hltP] at hPre
    have hneF := indWatch_ne_ff_of_lt hltF; have hpFEq2 : pF = pF2 := (hM2Eq hneF).1
    have hmain := hLoop hltP (hpFEq2 ▸ hneF); unfold WatchSkipPost at hmain
    dsimp only at hmain; rw [hInitM hltP] at hmain
    obtain ⟨hp0F, _, hLrgF⟩ := hmain.2 (hpFEq2 ▸ hltF)
    have hw0Eq2 := hw0EqFn hltF hpFEq2 hp0F
    obtain ⟨_, hpre, pcE, hiE, hpcE, hsteps, hszE, hPE, hQE, hW0E, hCrE, hPrE⟩ :=
      hLrgF (by rw [hw0Eq2]; exact hbin)
    have hcrefEq2 : ld4 m2.1 (indU32Addr wstk (pF2 + 1)).toUSize
        (indWatchAddr4_ok hfit2 hszM2 (hpFEq2 ▸ hlt1)) hszM2 =
        ld4 mem (indU32Addr wstk (pF + 1)).toUSize (indWatchAddr4_ok hfit hsz hlt1) hsz :=
      (ld4_off_congr (congrArg (fun x => (indU32Addr wstk (x + 1)).toUSize) hpFEq2.symm) _ _).trans
        (indWatchStoreKl_ld4_ge hsz hfit hklB.1 hklB.2.1 (ind_u64_add1_toNat hltF ▸
          Nat.le_succ_of_le (Nat.le_trans hq2LeP0 (show p0 ≤ pF from hpFEq2.symm ▸ hp0F)))
          hlt1 hfit0 hfit1)
    have hpre' : p0 ≤ pF := hpFEq2.symm ▸ hpre
    have hcpEq := indWatch_copy_eq_mkMem_lt hszM2 hfit2 hklB.2.2 hpre' hltF
    have hmCong : indWatchMkMem wstk q1 p0 endV m2.1 hszM2 hfit2 hklB.2.2 pF2 hpre
          (UInt64.le_of_lt (hpFEq2 ▸ hltF)) =
        indWatchMkMem wstk q1 p0 endV m2.1 hszM2 hfit2 hklB.2.2 pF hpre' (UInt64.le_of_lt hltF) :=
      indWatchMkMem_congr hpFEq2.symm ..
    refine ⟨pcE, hiE, hpcE, hcpEq.symm ▸ (hPre.trans (hmCong ▸ hsteps)),
      sc_frameLiveAgree_of_getSlotD hLSz (hszE.symm ▸ hns) (hszE.symm ▸ hhi)
        (hhi'Sz.symm ▸ hns) (hhi'Sz.symm ▸ hhi) fun s _ hlv => ?_⟩
    rw [hget s]; symm
    exact ite_slot_elim (by rintro rfl; exact hcrefEq2.symm.trans hCrE.symm) fun h1 =>
      ite_slot_elim (by rintro rfl; exact hw0Eq2.symm.trans hW0E.symm) fun h2 =>
      ite_slot_elim (by rintro rfl; exact
        (congrArg (fun x => q1 + (x - p0)) hpFEq2).trans hQE.symm) fun h3 =>
      ite_slot_elim (by rintro rfl; exact (congrArg (· + 2) hpFEq2).trans hPE.symm) fun h4 =>
        Eq.symm ((hPrE s h4 h3 h2 h1 (fun h => by rw [h, hLBlk] at hlv; cases hlv)
          (fun h => by rw [h, hLVptr] at hlv; cases hlv)
          (fun h => by rw [h, hLBv] at hlv; cases hlv)).trans (h1Qne s h3))
  · subst hnx; subst hmem'; rw [ite_eq_left hltP] at hPre
    have hpFEq' : pF = endV := hpFEq
    have hneF : pF ≠ 0xffffffffffffffff := hpFEq' ▸ indWatch_ne_ff_of_fit hsz hfit
    have hpFEq2 : pF = pF2 := (hM2Eq hneF).1
    have hmain := hLoop hltP (hpFEq2 ▸ hneF); unfold WatchSkipPost at hmain
    dsimp only at hmain; rw [hInitM hltP] at hmain
    obtain ⟨pcE, hiE, hpcE, hsteps, hszE, hPE, hQE, hPrE⟩ := hmain.1 (hpFEq2.symm.trans hpFEq')
    refine ⟨pcE, hiE, hpcE, hPre.trans hsteps, sc_frameLiveAgree_of_getSlotD hESz
      (hszE.symm ▸ hns) (hszE.symm ▸ hhi) (hhi'Sz.symm ▸ hns)
      (hhi'Sz.symm ▸ hhi) fun s _ hlv => ?_⟩
    rw [hget s]; symm
    exact ite_slot_elim (by rintro rfl; exact hQE.symm) fun h1 =>
      ite_slot_elim (by rintro rfl; exact hPE.symm) fun h2 => Eq.symm (
        (hPrE s h2 h1 (fun h => by rw [h, hEW0] at hlv; cases hlv)
          (fun h => by rw [h, hECref] at hlv; cases hlv)
          (fun h => by rw [h, hEBlk] at hlv; cases hlv)
          (fun h => by rw [h, hEVptr] at hlv; cases hlv)
          (fun h => by rw [h, hEBv] at hlv; cases hlv)).trans (h1Qne s h1))
  · subst hnx; subst hmem'; rw [ite_eq_right hnltP] at hPre
    have sk4 := ind_step_jmp ctx.hcode hkl4i hpk4 hszM2 hhi1
    refine ⟨ctx.endPcK.toUSize, hi1, hEndPc, hPre.trans sk4, sc_frameLiveAgree_of_getSlotD hESz
      (hsz1.symm ▸ hns) (hsz1.symm ▸ hhi) (hhi'Sz.symm ▸ hns)
      (hhi'Sz.symm ▸ hhi) fun s _ _ => by rw [hget s, hg1]⟩
private theorem checkIndWatchSkipAt_local {P : Prog} {fn : FnInfo} {slice : Array Instr}
    {liveIn : Array (Array Bool)} {kl : Nat} {ws : IndWatchSkipDesc} {pc : USize}
    {hi hi' mem mem' : ByteArray} {nextOff : Nat} (hwf : Prog.wf P = true)
    (hfn : fn ∈ P.fns.toList) (hslice : slice = extractSlice P.code fn)
    (hchk : checkIndWatchSkipAt fn slice liveIn kl = some ws) (hsz : mem.size < USize.size)
    (hhi : hi.size < USize.size) (hns : fn.numSlots.toNat * 8 ≤ hi.size)
    (hpc : pc.toNat = fn.entry.toNat + ws.headerOff)
    (hexec : execIndWatchSkipHi ws hi mem hhi = .ok nextOff hi' mem') :
    ∃ pcEnd hiEnd, pcEnd.toNat = fn.entry.toNat + nextOff ∧
      LocalSteps P pc hi mem pcEnd hiEnd mem' ∧
      FrameLiveAgree fn.numSlots (liveIn.getD nextOff #[]) hiEnd hi' := by
  have hcode : IndCode P fn slice := extractSlice_code_props (prog_wf_fn_code_bound hwf hfn) hslice
  rcases checkIndWatchSkipAt_spec hchk with
    ⟨st, bin, bl, binPc, klPc, blPc, backPcK, endPcK, backPcBl, a2, b2, h⟩
  let p1 := h.2.2.2; let p2 := p1.2.2.2.2; let p3 := p2.2.2.2.2.2.2
  let p4 := p3.2.2.2.2.2; let p5 := p4.2.2.2.2.2; let p6 := p5.2.2.2.2.2.2.2
  let hBds := p6.2.2.2.1; let hRest := p6.2.2.2.2
  refine lba10 hRest.2.2.2.2 fun hLBlk hLVptr hLBv hBW0 hBCref hEW0 hECref hEBlk hEVptr hEBv => ?_
  rw [h.1] at hpc; exact checkIndWatchSkipAt_with_ctx
    { st, kl, bin, bl, binPc, klPc, blPc, backPcK, endPcK, backPcBl, a2, b2, hcode,
      hDist := hRest.1, hBds,
      hP := ⟨⟨⟨p1.1, p1.2.1, p1.2.2.1, p1.2.2.2.1⟩,
        (UInt32.toNat_toUSize _).trans p2.1, (UInt32.toNat_toUSize _).trans p2.2.1,
        (UInt32.toNat_toUSize _).trans p2.2.2.1, (UInt32.toNat_toUSize _).trans p2.2.2.2.1,
        (UInt32.toNat_toUSize _).trans p2.2.2.2.2.1, (UInt32.toNat_toUSize _).trans p2.2.2.2.2.2.1,
        p6.2.2.1⟩,
        ⟨p3.1, p3.2.1, p3.2.2.1, p3.2.2.2.1, p3.2.2.2.2.1⟩,
        ⟨p4.1, p4.2.1, p4.2.2.1, p4.2.2.2.1, p4.2.2.2.2.1⟩,
        ⟨p5.1, p5.2.1, p5.2.2.1, p5.2.2.2.1, p5.2.2.2.2.1, p5.2.2.2.2.2.1, p5.2.2.2.2.2.2.1⟩,
        p6.1, p6.2.1⟩ }
    hwf hsz hhi hns hpc h.2.1 h.2.2.1 hRest.2.1 hRest.2.2.1 hRest.2.2.2.1
    (Bool.not_eq_true' _ ▸ hLBlk) (Bool.not_eq_true' _ ▸ hLVptr) (Bool.not_eq_true' _ ▸ hLBv)
    (Bool.not_eq_true' _ ▸ hBW0) (Bool.not_eq_true' _ ▸ hBCref) (Bool.not_eq_true' _ ▸ hEW0)
    (Bool.not_eq_true' _ ▸ hECref) (Bool.not_eq_true' _ ▸ hEBlk) (Bool.not_eq_true' _ ▸ hEVptr)
    (Bool.not_eq_true' _ ▸ hEBv) hexec
/-! ## 7. Unified `checkIndirectScanAt_sound` & `indirectScan_concrete_equiv` -/
private theorem checkIndirectScanAt_local {P : Prog} {fn : FnInfo} {slice : Array Instr}
    {liveIn : Array (Array Bool)} {st : Nat} {desc : IndirectScanDesc} {pc : USize}
    {hi hi' mem mem' : ByteArray} {nextOff : Nat} (hwf : Prog.wf P = true)
    (hfn : fn ∈ P.fns.toList) (hslice : slice = extractSlice P.code fn)
    (hchk : checkIndirectScanAt fn slice liveIn st = some desc) (hsz : mem.size < USize.size)
    (hhi : hi.size < USize.size) (hns : fn.numSlots.toNat * 8 ≤ hi.size)
    (hpc : pc.toNat = fn.entry.toNat + desc.headerOff)
    (hexec : execIndirectScanHi desc hi mem hhi = .ok nextOff hi' mem') :
    ∃ pcEnd hiEnd, pcEnd.toNat = fn.entry.toNat + nextOff ∧
      LocalSteps P pc hi mem pcEnd hiEnd mem' ∧
      FrameLiveAgree fn.numSlots (liveIn.getD nextOff #[]) hiEnd hi' := by
  unfold checkIndirectScanAt at hchk
  cases h0 : checkIndU32U8At fn slice liveIn st with
  | some d =>
    rw [h0] at hchk; injection hchk with hd; subst hd
    have hc := checkIndU32U8At_contract hwf
      (extractSlice_code_props (prog_wf_fn_code_bound hwf hfn) hslice) h0
    obtain ⟨rfl, r⟩ := execIndU32U8_local_of_contract hc hsz hhi hns hpc hexec; exact r
  | none =>
  rw [h0] at hchk; cases h0b : checkIndU32U8FormA3At fn slice liveIn st with
  | some d =>
    rw [h0b] at hchk; injection hchk with hd; subst hd
    obtain ⟨rfl, r⟩ := checkIndU32U8FormA3At_local hwf hfn hslice h0b hsz hhi hns hpc hexec; exact r
  | none =>
  rw [h0b] at hchk; cases h1 : checkIndI32AbsScanAt fn slice liveIn st with
  | some d =>
    rw [h1] at hchk; injection hchk with hd; subst hd
    dsimp only [IndirectScanDesc.headerOff, execIndirectScanHi] at hpc hexec
    rw [checkIndI32AbsScanAt_watchSkip_none h1] at hpc hexec
    obtain ⟨rfl, r⟩ := checkIndI32AbsScanAt_local hwf hfn hslice h1 hsz hhi hns hpc hexec; exact r
  | none =>
  rw [h1] at hchk; cases h2 : checkIndI32AbsClearAt fn slice liveIn st with
  | some d =>
    rw [h2] at hchk; injection hchk with hd; subst hd
    dsimp only [IndirectScanDesc.headerOff, execIndirectScanHi] at hpc hexec
    rw [checkIndI32AbsClearAt_ext_none h2] at hpc hexec
    exact checkIndI32AbsClearAt_local hwf hfn hslice h2 hsz hhi hns hpc hexec
  | none =>
  rw [h2] at hchk; cases h3 : checkIndU32U32CountAt fn slice liveIn st with
  | some d =>
    rw [h3] at hchk; injection hchk with hd; subst hd
    dsimp only [IndirectScanDesc.headerOff, execIndirectScanHi] at hpc hexec
    rw [checkIndU32U32CountAt_watchCount_none h3] at hpc hexec
    obtain ⟨rfl, r⟩ := checkIndU32U32CountAt_local hwf hfn hslice h3 hsz hhi hns hpc hexec; exact r
  | none =>
  rw [h3] at hchk; cases h4 : checkIndLink32U8At fn slice liveIn st with
  | some d =>
    rw [h4] at hchk; injection hchk with hd; subst hd
    obtain ⟨rfl, r⟩ := checkIndLink32U8At_local hwf hfn hslice h4 hsz hhi hns hpc hexec; exact r
  | none =>
  rw [h4] at hchk; cases h5 : checkIndWatchCountAt fn slice liveIn st with
  | some wc =>
    rw [h5] at hchk; injection hchk with hd; subst hd
    obtain ⟨rfl, r⟩ := checkIndWatchCountAt_local hwf hfn hslice h5 hsz hhi hns hpc hexec; exact r
  | none =>
  rw [h5] at hchk; cases h6 : checkIndWatchSkipAt fn slice liveIn st with
  | some ws =>
    rw [h6] at hchk; injection hchk with hd; subst hd
    exact checkIndWatchSkipAt_local hwf hfn hslice h6 hsz hhi hns hpc hexec
  | none =>
  rw [h6] at hchk; cases h7 : checkIndExtAt fn slice liveIn st with
  | some e =>
    rw [h7] at hchk; injection hchk with hd; subst hd
    exact checkIndExtAt_local hwf hfn hslice h7 hsz hhi hns hpc hexec
  | none => rw [h7] at hchk; cases hchk
/-- Unified soundness of `checkIndirectScanAt` + `execIndirectScanHi` (`<= std3`). -/
public theorem checkIndirectScanAt_sound {P : Prog} {fn : FnInfo} {slice : Array Instr}
    {liveIn : Array (Array Bool)} {st : Nat} {desc : IndirectScanDesc} {pc : USize}
    {hi hi' mem mem' : ByteArray} {bank : CallBank} {nextOff : Nat} (hwf : Prog.wf P = true)
    (hfn : fn ∈ P.fns.toList) (hslice : slice = extractSlice P.code fn)
    (hchk : checkIndirectScanAt fn slice liveIn st = some desc) (hsz : mem.size < USize.size)
    (hhi : hi.size < USize.size) (hns : fn.numSlots.toNat * 8 ≤ hi.size) (hbank : CallBankOk bank)
    (hpc : pc.toNat = fn.entry.toNat + desc.headerOff)
    (hexec : execIndirectScanHi desc hi mem hhi = .ok nextOff hi' mem') :
    ∃ pcEnd hiEnd, pcEnd.toNat = fn.entry.toNat + nextOff ∧
      PackedStepRel P ⟨pc, hi, mem, bank⟩ (.next pcEnd hiEnd mem' bank) ∧
      FrameLiveAgree fn.numSlots (liveIn.getD nextOff #[]) hiEnd hi' :=
  let ⟨pcE, hiE, hpcE, hloc, hag⟩ :=
    checkIndirectScanAt_local hwf hfn hslice hchk hsz hhi hns hpc hexec
  ⟨pcE, hiE, hpcE, hloc.toPackedStepRel hbank, hag⟩
/-- Concrete `VMSafeSteps` equivalence for `IndirectScanKernel` (`<= std3`). -/
public theorem indirectScan_concrete_equiv {P : Prog} {fn : FnInfo} {slice : Array Instr}
    {liveIn : Array (Array Bool)} {st : Nat} {desc : IndirectScanDesc} {pc : USize}
    {hi hi' mem mem' : ByteArray} {stk : List VM.SavedFrame} {rc : UInt16} {nextOff : Nat}
    (hwf : Prog.wf P = true) (hfn : fn ∈ P.fns.toList) (hslice : slice = extractSlice P.code fn)
    (hchk : checkIndirectScanAt fn slice liveIn st = some desc) (hsz : mem.size < USize.size)
    (hhi : hi.size < USize.size) (hns : fn.numSlots.toNat * 8 ≤ hi.size)
    (hpc : pc.toNat = fn.entry.toNat + desc.headerOff)
    (hexec : execIndirectScanHi desc hi mem hhi = .ok nextOff hi' mem') :
    ∃ pcEnd hiEnd, pcEnd.toNat = fn.entry.toNat + nextOff ∧
      VMSafeSteps P ⟨pc, hi, mem, stk, rc⟩ ⟨pcEnd, hiEnd, mem', stk, rc⟩ ∧
      FrameLiveAgree fn.numSlots (liveIn.getD nextOff #[]) hiEnd hi' :=
  let ⟨pcE, hiE, hpcE, hloc, hag⟩ :=
    checkIndirectScanAt_local hwf hfn hslice hchk hsz hhi hns hpc hexec
  ⟨pcE, hiE, hpcE, hloc.toVMSafeSteps stk rc, hag⟩
private theorem mem_pair_ite {a b : Nat} : ∀ c : Bool, (if c then a else b) ∈ [a, b]
  | false => List.mem_cons_of_mem _ List.mem_cons_self | true => List.mem_cons_self
private theorem mem_pair_ite2 {a b : Nat} : ∀ c : Bool, (if c then b else a) ∈ [a, b]
  | false => List.mem_cons_self | true => List.mem_cons_of_mem _ List.mem_cons_self
private theorem mem3_3 {a b c : Nat} : c ∈ [a, b, c] :=
  List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
private theorem execIndLink32U8Hi_exit_mem {d : IndLink32U8Desc} {hi mem hi' mem' : ByteArray}
    {hhi : hi.size < USize.size} {nextOff : Nat}
    (hexec : execIndLink32U8Hi d hi mem hhi = .ok nextOff hi' mem') :
    nextOff ∈ (IndirectScanDesc.link32U8 d).exitOffs := by
  obtain ⟨_, _, _, _, _, _, _, r, _, _, _, _, hpost⟩ := execIndLink32U8Hi_ok_elim hexec
  by_cases hTop : (r.isEnd && d.isTopTested) = true
  · rw [ite_eq_left hTop] at hpost; rw [hpost.1]; exact List.mem_cons_of_mem _ List.mem_cons_self
  · rw [ite_eq_right hTop] at hpost; rw [hpost.1]; exact mem_pair_ite2 r.isEnd
/-- Every exit offset returned by `execIndirectScanHi` belongs to `desc.exitOffs`. -/
public theorem execIndirectScanHi_exit_mem {desc : IndirectScanDesc} {hi mem hi' mem' : ByteArray}
    {hhi : hi.size < USize.size} {nextOff : Nat}
    (hexec : execIndirectScanHi desc hi mem hhi = .ok nextOff hi' mem') :
    nextOff ∈ desc.exitOffs := by
  cases desc with
  | u32U8 d =>
    unfold execIndirectScanHi execIndU32U8Hi at hexec
    refine ok_dite6 hexec fun hsM hsI hsL hsA hsT _ hexec => ?_
    extract_lets off? i0 lim arr tbl at hexec; revert hexec; generalize hOEq : off? = o
    cases o with
    | none => intro h; cases h
    | some off =>
      intro hexec; dsimp (config := { zeta := false }) only at hexec
      cases hc : indU32U8Core d.idx32 d.sOff?.isSome d.cmpKind arr tbl off lim d.imm mem hsM i0 with
      | none => rw [hc] at hexec; cases hexec
      | some p =>
        rcases p with ⟨found, _, _, _⟩; rw [hc] at hexec
        dsimp (config := { zeta := false }) only at hexec
        cases hv : d.sVal? with
        | none =>
          rw [hv] at hexec; dsimp (config := { zeta := false }) only at hexec
          extract_lets r1 r2 at hexec; rw [kernelLinOut_ok_exit hexec]; exact mem_pair_ite found
        | some _ =>
          rw [hv] at hexec; dsimp (config := { zeta := false }) only at hexec
          obtain ⟨_, hexec⟩ := dite_ok_elim hexec; extract_lets r1 r2 r3 at hexec
          rw [kernelLinOut_ok_exit hexec]; exact mem_pair_ite found
  | i32AbsScan d =>
    unfold execIndirectScanHi at hexec; dsimp (config := { zeta := false }) only at hexec
    cases hws : d.watchSkip? with
    | some ws =>
      rw [hws] at hexec; dsimp (config := { zeta := false }) only at hexec
      dsimp only [IndirectScanDesc.exitOffs]; rw [hws]
      exact execIndWatchSkipHi_ok_elim hexec fun _ _ _ _ _ _ _ _ _ _ hsplit =>
        hsplit (fun _ _ _ _ hnx _ _ => hnx ▸ List.mem_cons_of_mem _ List.mem_cons_self)
          (fun _ _ _ _ hnx _ _ => hnx ▸ List.mem_cons_self)
          (fun _ _ _ hnx _ _ => hnx ▸ mem3_3) (fun _ hnx _ _ => hnx ▸ mem3_3)
    | none =>
      rw [hws] at hexec; dsimp (config := { zeta := false }) only at hexec
      unfold execIndI32AbsScanHi at hexec; dsimp only [IndirectScanDesc.exitOffs]; rw [hws]
      refine ok_dite6 hexec fun hsM hsP hsV hsL32 _ _ hexec => ok_dite2 hexec fun _ _ hexec => ?_
      extract_lets unit?? p0 vb lit320 at hexec
      have hUProp : d.sUnit? = none → ∀ u?, unit?? = some u? → u? = none := fun hN u? hEq => by
        dsimp only [unit??] at hEq; rw [hN] at hEq; injection hEq with h; exact h.symm
      revert hexec; generalize hUEq : unit?? = uO
      cases uO with
      | none => intro h; cases h
      | some unit? =>
        intro hexec; dsimp (config := { zeta := false }) only at hexec
        cases hc : indI32AbsScanCore vb unit? mem hsM 65536 p0 lit320 with
        | none => rw [hc] at hexec; cases hexec
        | some p =>
          rcases p with ⟨ex, _, _, _, _, _, _⟩; rw [hc] at hexec
          dsimp (config := { zeta := false }) only at hexec; extract_lets r1 r2 r3 r4 r5 r6 at hexec
          cases ex with
          | nonNeg =>
            rw [kernelLinOut_ok_exit hexec]; cases d.sUnit?.isSome <;> exact List.mem_cons_self
          | zero =>
            rw [kernelLinOut_ok_exit hexec]
            cases d.sUnit?.isSome <;> exact List.mem_cons_of_mem _ List.mem_cons_self
          | fail =>
            cases hsU : d.sUnit? with
            | none =>
              have hu := hUProp hsU unit? hUEq; subst hu
              exact (indI32AbsScanCore_none_ne_fail _ _ _ hc).elim
            | some _ => rw [kernelLinOut_ok_exit hexec]; exact mem3_3
  | i32AbsClear d =>
    unfold execIndirectScanHi at hexec; dsimp (config := { zeta := false }) only at hexec
    dsimp only [IndirectScanDesc.exitOffs]
    cases he : d.ext? with
    | some e => rw [he] at hexec; rw [execIndExtHi_exit_eq hexec]; exact List.mem_cons_self
    | none =>
      rw [he] at hexec; dsimp (config := { zeta := false }) only at hexec
      unfold execIndI32AbsClearHi at hexec
      refine ok_dite2 hexec fun _ _ hexec => ok_dite2 hexec fun _ _ hexec => ?_
      extract_lets p0 pEnd vb at hexec; obtain ⟨_, hexec⟩ := dite_ok_elim hexec
      extract_lets hparts at hexec; obtain ⟨_, hexec⟩ := dite_ok_elim hexec
      extract_lets memO at hexec; rw [kernelLinOut_ok_exit hexec]; exact List.mem_cons_self
  | u32U32Count d =>
    unfold execIndirectScanHi at hexec; dsimp (config := { zeta := false }) only at hexec
    dsimp only [IndirectScanDesc.exitOffs]
    cases hwc : d.watchCount? with
    | some wc =>
      rw [hwc] at hexec; dsimp (config := { zeta := false }) only at hexec
      unfold execIndWatchCountHi at hexec
      refine ok_dite2 hexec fun _ _ hexec => ok_dite2 hexec fun _ _ hexec => ?_
      obtain ⟨_, hexec⟩ := dite_ok_elim hexec; extract_lets i0 lim base cnt0 szU at hexec
      obtain ⟨_, hexec⟩ := dite_ok_elim hexec; extract_lets hfit at hexec
      rw [kernelLinOut_ok_exit hexec]; exact List.mem_cons_self
    | none =>
      rw [hwc] at hexec; dsimp (config := { zeta := false }) only at hexec
      unfold execIndU32U32CountHi at hexec
      refine ok_dite6 hexec fun hsM hsI hsL hsB1 hsO1 hsBd hexec =>
        ok_dite2 hexec fun hsB2 hsO2 hexec => ?_
      obtain ⟨hsAc, hexec⟩ := dite_ok_elim hexec
      extract_lets i0 lim base1 off1 bound base2 off2 acc0 at hexec
      cases hc : indU32U32CountCore base1 off1 bound base2 off2 d.imm d.maskAcc lim mem hsM
          i0 acc0 with
      | none => rw [hc] at hexec; cases hexec
      | some p =>
        rcases p with ⟨hit, _, _⟩; rw [hc] at hexec
        dsimp (config := { zeta := false }) only at hexec
        extract_lets r1 r2 at hexec; rw [kernelLinOut_ok_exit hexec]; exact mem_pair_ite2 hit
  | link32U8 d => exact execIndLink32U8Hi_exit_mem hexec
end LeanQbe.T.FastInterp
