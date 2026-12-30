/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio.KahnExec

/-!
# Generic 4-Core Kahn Plan Verification Engine (`P256.Verify4Bio.KahnPlan`)

General, composable, zero-Kraken verification engine lowering ANY 4-core communication plan
`plan : List (CoreId × BioIoOp)` into the exact communication obligations of `MegaKahn4Spec`:
`commInv`, `comm_eq`, `comm_init`, `comm_step`, `comm_done_out`, and universal deadlock freedom
`progress`.

## Architecture
1. **`ShapeOp` & `SPlan`:** erases 32-bit word payloads from a `Plan`, exposing the finite
   channel-shape skeleton (`push`/`pushAny`/`pop`/`evSet`/`evClr`/`evWait`/`halt`).
2. **`SPlanSerialOk` & `SPlanCausalOk`:** bounded-FIFO (`< 8`) + single-bit event-balance serial
   soundness plus hardware-enforced causal ordering (`HwCausalEq`).
3. **Arbitrary-Interleaving Soundness & Universal Deadlock Freedom (`planComm_*`):**
   proves `comm_eq`, `comm_init`, `comm_step`, `comm_done_out`, and `progress` in full generality.
4. **Decidable Segment Checker (`checkSegOk`) +
  Compositional Frontier Gluing (`SegBundle.append`):**
   verifies every fixed-shape phase/step template by `decide` and composes arbitrary-length
   data-dependent Shamir loops via a 12-channel causal frontier.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto

@[expose] public section

/-! ## 1. Event-Bit Ownership & Plan Shapes -/

def evBitOfMask24 (m : BitVec 24) : Option Nat :=
  if m = 0x2#24 then some 1
  else if m = 0x4#24 then some 2
  else if m = 0x8#24 then some 3
  else if m = 0x10#24 then some 4
  else if m = 0x20#24 then some 5
  else if m = 0x40#24 then some 6
  else if m = 0x80#24 then some 7
  else if m = 0x100#24 then some 8
  else if m = 0x200#24 then some 9
  else none

def evBitOfMask32 (m : W32) : Option Nat :=
  if m = 0x2#32 then some 1
  else if m = 0x4#32 then some 2
  else if m = 0x8#32 then some 3
  else if m = 0x10#32 then some 4
  else if m = 0x20#32 then some 5
  else if m = 0x40#32 then some 6
  else if m = 0x80#32 then some 7
  else if m = 0x100#32 then some 8
  else if m = 0x200#32 then some 9
  else none

def evMask24OfBit : Nat → BitVec 24
  | 1 => 0x2#24 | 2 => 0x4#24 | 3 => 0x8#24 | 4 => 0x10#24 | 5 => 0x20#24
  | 6 => 0x40#24 | 7 => 0x80#24 | 8 => 0x100#24 | 9 => 0x200#24 | _ => 0#24

def evMask32OfBit : Nat → W32
  | 1 => 0x2#32 | 2 => 0x4#32 | 3 => 0x8#32 | 4 => 0x10#32 | 5 => 0x20#32
  | 6 => 0x40#32 | 7 => 0x80#32 | 8 => 0x100#32 | 9 => 0x200#32 | _ => 0#32

def evSetter : Nat → CoreId
  | 1 => 0 | 2 => 2 | 3 => 1 | 4 => 2 | 5 => 3
  | 6 => 0 | 7 => 1 | 8 => 2 | 9 => 3 | _ => 0

def evWaiter : Nat → CoreId
  | 1 => 1 | 2 => 3 | 3 => 0 | 4 => 0 | 5 => 0
  | 6 => 1 | 7 => 0 | 8 => 3 | 9 => 2 | _ => 0

def isValidEvBit (b : Nat) : Bool := decide (1 ≤ b ∧ b ≤ 9)

inductive ShapeOp where
  | push (fid : FifoId)
  | pushAny (fid : FifoId)
  | pop (fid : FifoId)
  | evSet (b : Nat)
  | evClr (b : Nat)
  | evWait (b : Nat)
  | halt
  deriving DecidableEq, Repr, Inhabited

abbrev Plan := List (CoreId × BioIoOp)
abbrev SPlan := List (CoreId × ShapeOp)

def bioOpShape : BioIoOp → Option ShapeOp
  | .fifoPush fid _ => some (.push fid)
  | .fifoPushAny fid => some (.pushAny fid)
  | .fifoPop fid _ => some (.pop fid)
  | .evSet m => (evBitOfMask24 m).map .evSet
  | .evClr m => (evBitOfMask24 m).map .evClr
  | .evWait m => (evBitOfMask32 m).map .evWait
  | .halt => some .halt
  | _ => none

def csOfPlan (plan : Plan) (cid : CoreId) : List BioIoOp :=
  (plan.filter (fun p => p.1 == cid)).map Prod.snd

def scsOfSPlan (s : SPlan) (cid : CoreId) : List ShapeOp :=
  (s.filter (fun p => p.1 == cid)).map Prod.snd

def PlanMatchesShape (plan : Plan) (s : SPlan) : Prop :=
  ∃ hL : plan.length = s.length,
    ∀ i (hi : i < plan.length),
      (plan[i]'hi).1 = (s[i]'(hL ▸ hi)).1 ∧
      bioOpShape (plan[i]'hi).2 = some (s[i]'(hL ▸ hi)).2

def planPushVals (plan : Plan) (fid : FifoId) : L32 :=
  plan.filterMap fun x =>
    match x.2 with
    | .fifoPush f v => if f == fid then some v else none
    | _ => none

def planPopVals (plan : Plan) (fid : FifoId) : L32 :=
  plan.filterMap fun x =>
    match x.2 with
    | .fifoPop f v => if f == fid then some v else none
    | _ => none

/-! ## 2. Shape Predicates, Ranks, Serial State, & Hardware Causal Order -/

def isPushF (fid : FifoId) : ShapeOp → Bool
  | .push f => f == fid
  | .pushAny f => f == fid
  | _ => false

def isPopF (fid : FifoId) : ShapeOp → Bool
  | .pop f => f == fid
  | _ => false

def isEvSetB (b : Nat) : ShapeOp → Bool
  | .evSet b' => b' == b
  | _ => false

def isEvClrB (b : Nat) : ShapeOp → Bool
  | .evClr b' => b' == b
  | _ => false

def isEvWaitB (b : Nat) : ShapeOp → Bool
  | .evWait b' => b' == b
  | _ => false

def pushRankBefore (s : SPlan) (i : Nat) (fid : FifoId) : Nat :=
  (s.take i).countP (fun x => isPushF fid x.2)

def popRankBefore (s : SPlan) (i : Nat) (fid : FifoId) : Nat :=
  (s.take i).countP (fun x => isPopF fid x.2)

def setRankBefore (s : SPlan) (i : Nat) (b : Nat) : Nat :=
  (s.take i).countP (fun x => isEvSetB b x.2)

def clrRankBefore (s : SPlan) (i : Nat) (b : Nat) : Nat :=
  (s.take i).countP (fun x => isEvClrB b x.2)

def coreRankBefore (s : SPlan) (i : Nat) (cid : CoreId) : Nat :=
  (s.take i).countP (fun x => x.1 == cid)

def sEntryWf : CoreId × ShapeOp → Bool
  | (c, .pushAny f) => c == 0 && f == 3
  | (c, .evSet b) => isValidEvBit b && (evSetter b == c)
  | (c, .evClr b) => isValidEvBit b && (evWaiter b == c)
  | (c, .evWait b) => isValidEvBit b && (evWaiter b == c)
  | _ => true

def SPlanSerialOk (initN : Vec4 Nat) (initEv : Nat → Nat) (s : SPlan) : Prop :=
  (∀ i (hi : i < s.length), sEntryWf (s[i]'hi) = true) ∧
  (∀ i (hi : i < s.length),
    let op := (s[i]'hi).2
    match op with
    | .push fid | .pushAny fid =>
      initN.get fid + pushRankBefore s i fid < popRankBefore s i fid + bioFifoDepth ∧
      (∀ j (hj : j < i), (s[j]'(Nat.lt_trans hj hi)).2 ≠ .pushAny fid)
    | .pop fid =>
      popRankBefore s i fid < initN.get fid + pushRankBefore s i fid ∧
      (∀ j (hj : j < i), (s[j]'(Nat.lt_trans hj hi)).2 ≠ .pushAny fid)
    | .evSet b => initEv b + setRankBefore s i b = clrRankBefore s i b
    | .evWait b => initEv b + setRankBefore s i b = clrRankBefore s i b + 1
    | .evClr b =>
      initEv b + setRankBefore s i b = clrRankBefore s i b + 1 ∧
      ∃ w, ∃ hw : w < i, (s[w]'(Nat.lt_trans hw hi)).1 = (s[i]'hi).1 ∧
        (s[w]'(Nat.lt_trans hw hi)).2 = .evWait b ∧ clrRankBefore s w b = clrRankBefore s i b
    | .halt => True)

def HwPred (initN : Vec4 Nat) (initEv : Nat → Nat) (s : SPlan) (i j : Nat) : Prop :=
  ∃ hi : i < s.length, ∃ hj : j < s.length, i < j ∧
    ((s[i]'hi).1 = (s[j]'hj).1 ∨
     (∃ fid, isPushF fid (s[i]'hi).2 = true ∧ isPopF fid (s[j]'hj).2 = true ∧
       popRankBefore s j fid = initN.get fid + pushRankBefore s i fid) ∨
     (∃ b, isEvSetB b (s[i]'hi).2 = true ∧ isEvWaitB b (s[j]'hj).2 = true ∧
       clrRankBefore s j b = initEv b + setRankBefore s i b))

inductive HwCausalEq (initN : Vec4 Nat) (initEv : Nat → Nat) (s : SPlan) : Nat → Nat → Prop where
  | refl (i : Nat) (hi : i < s.length) : HwCausalEq initN initEv s i i
  | step {i k j : Nat} : HwPred initN initEv s i k → HwCausalEq initN initEv s k j →
      HwCausalEq initN initEv s i j

def SPlanCausalOk (initN : Vec4 Nat) (initEv : Nat → Nat) (s : SPlan) : Prop :=
  (∀ i j (hi : i < s.length) (hj : j < s.length), i < j →
    ∀ fid, isPushF fid (s[i]'hi).2 = true → isPushF fid (s[j]'hj).2 = true →
      ∃ r, ∃ hr : r < j, (s[r]'(Nat.lt_trans hr hj)).1 = (s[j]'hj).1 ∧
        HwCausalEq initN initEv s i r) ∧
  (∀ i j (hi : i < s.length) (hj : j < s.length), i < j →
    ∀ fid, isPopF fid (s[i]'hi).2 = true → isPopF fid (s[j]'hj).2 = true →
      ∃ r, ∃ hr : r < j, (s[r]'(Nat.lt_trans hr hj)).1 = (s[j]'hj).1 ∧
        HwCausalEq initN initEv s i r) ∧
  (∀ i j (hi : i < s.length) (hj : j < s.length), i < j →
    ∀ b, isEvClrB b (s[i]'hi).2 = true → isEvSetB b (s[j]'hj).2 = true →
      ∃ r, ∃ hr : r < j, (s[r]'(Nat.lt_trans hr hj)).1 = (s[j]'hj).1 ∧
        HwCausalEq initN initEv s i r) ∧
  (∀ i j (hi : i < s.length) (hj : j < s.length), i < j →
    isPopF 3 (s[i]'hi).2 = true → (s[j]'hj).2 = .pushAny 3 →
      ∃ r, ∃ hr : r < j, (s[r]'(Nat.lt_trans hr hj)).1 = (s[j]'hj).1 ∧
        HwCausalEq initN initEv s i r)

def SPlanOk (initN : Vec4 Nat) (initEv : Nat → Nat) (s : SPlan) : Prop :=
  SPlanSerialOk initN initEv s ∧ SPlanCausalOk initN initEv s

def PlanOk (plan : Plan) (s : SPlan) (initFifos : Vec4 L32) (expectedVerdict : W32) : Prop :=
  let initN : Vec4 Nat := ⟨(initFifos.get 0).length, (initFifos.get 1).length,
    (initFifos.get 2).length, (initFifos.get 3).length⟩
  PlanMatchesShape plan s ∧
  SPlanOk initN (fun _ => 0) s ∧
  initFifos.get 0 ++ planPushVals plan 0 = planPopVals plan 0 ∧
  initFifos.get 1 ++ planPushVals plan 1 = planPopVals plan 1 ∧
  initFifos.get 2 ++ planPushVals plan 2 = planPopVals plan 2 ++ [expectedVerdict] ∧
  initFifos.get 3 ++ planPushVals plan 3 = planPopVals plan 3 ∧
  (s.countP (fun x => x.2 == .pushAny 3)) = 1 ∧
  (∀ fid : FifoId, fid ≠ 3 → s.countP (fun x => x.2 == .pushAny fid) = 0)

/-! ## 3. Universal `PlanCommInv` -/

def inDone (s : SPlan) (cp : Vec4 Nat) (i : Nat) : Prop :=
  ∃ hi : i < s.length, coreRankBefore s i (s[i]'hi).1 < cp.get (s[i]'hi).1

def doneCount (s : SPlan) (cp : Vec4 Nat) (p : CoreId × ShapeOp → Bool) : Nat :=
  (List.range s.length).countP fun i =>
    if hi : i < s.length then
      decide (coreRankBefore s i (s[i]'hi).1 < cp.get (s[i]'hi).1) && p (s[i]'hi)
    else false

def donePush (s : SPlan) (cp : Vec4 Nat) (fid : FifoId) : Nat :=
  doneCount s cp (fun x => isPushF fid x.2)

def donePop (s : SPlan) (cp : Vec4 Nat) (fid : FifoId) : Nat :=
  doneCount s cp (fun x => isPopF fid x.2)

def doneSet (s : SPlan) (cp : Vec4 Nat) (b : Nat) : Nat :=
  doneCount s cp (fun x => isEvSetB b x.2)

def doneClr (s : SPlan) (cp : Vec4 Nat) (b : Nat) : Nat :=
  doneCount s cp (fun x => isEvClrB b x.2)

def donePushAny3 (s : SPlan) (cp : Vec4 Nat) : Nat :=
  doneCount s cp (fun x => x.2 == .pushAny 3)

def PlanCommInv (plan : Plan) (s : SPlan) (initFifos : Vec4 L32)
    (cp : Vec4 Nat) (sh : SSt) : Prop :=
  let initN : Vec4 Nat := ⟨(initFifos.get 0).length, (initFifos.get 1).length,
    (initFifos.get 2).length, (initFifos.get 3).length⟩
  (∀ cid : CoreId, cp.get cid ≤ (scsOfSPlan s cid).length) ∧
  (∀ i j, HwCausalEq initN (fun _ => 0) s i j → inDone s cp j → inDone s cp i) ∧
  sh.fifoEvents = {} ∧
  (∀ fid : FifoId,
    let nPush := donePush s cp fid
    let nPop := donePop s cp fid
    if fid = 3 ∧ donePushAny3 s cp = 1 then
      nPop = initN.get 3 + (nPush - 1) ∧
      (sh.fifos.get 3).entries.length = 1
    else
      nPop ≤ initN.get fid + nPush ∧
      (sh.fifos.get fid).entries =
        ((initFifos.get fid ++ planPushVals plan fid).take (initN.get fid + nPush)).drop nPop) ∧
  (∀ b, b < 24 →
    sh.eventBits.getLsbD b =
      if isValidEvBit b then decide (doneClr s cp b < doneSet s cp b) else false)

end

/-! ## 4. Core List, Counting, & Event-Bit Lemmas -/

private theorem exists_min_nat {P : Nat → Prop} (h : ∃ n, P n) :
    ∃ m, P m ∧ ∀ k < m, ¬ P k := by
  classical
  have hgo : ∀ n, P n → ∃ m, P m ∧ ∀ k < m, ¬ P k := fun n =>
    Nat.strongRecOn (motive := fun n => P n → ∃ m, P m ∧ ∀ k < m, ¬ P k) n fun n ih hn =>
      if hex : ∃ k < n, P k then
        let ⟨k, hkn, hpk⟩ := hex
        ih k hkn hpk
      else
        ⟨n, hn, fun k hkn hpk => hex ⟨k, hkn, hpk⟩⟩
  rcases h with ⟨n, hn⟩
  exact hgo n hn

private theorem evBitOfMask24_eq {m : BitVec 24} {b : Nat} (h : evBitOfMask24 m = some b) :
    isValidEvBit b = true ∧ m = evMask24OfBit b := by
  unfold evBitOfMask24 at h
  by_cases h1 : m = 0x2#24
  · simp only [h1, ↓reduceIte, Option.some.injEq] at h; subst h; exact ⟨by decide, h1⟩
  simp only [h1, ↓reduceIte] at h
  by_cases h2 : m = 0x4#24
  · simp only [h2, ↓reduceIte, Option.some.injEq] at h; subst h; exact ⟨by decide, h2⟩
  simp only [h2, ↓reduceIte] at h
  by_cases h3 : m = 0x8#24
  · simp only [h3, ↓reduceIte, Option.some.injEq] at h; subst h; exact ⟨by decide, h3⟩
  simp only [h3, ↓reduceIte] at h
  by_cases h4 : m = 0x10#24
  · simp only [h4, ↓reduceIte, Option.some.injEq] at h; subst h; exact ⟨by decide, h4⟩
  simp only [h4, ↓reduceIte] at h
  by_cases h5 : m = 0x20#24
  · simp only [h5, ↓reduceIte, Option.some.injEq] at h; subst h; exact ⟨by decide, h5⟩
  simp only [h5, ↓reduceIte] at h
  by_cases h6 : m = 0x40#24
  · simp only [h6, ↓reduceIte, Option.some.injEq] at h; subst h; exact ⟨by decide, h6⟩
  simp only [h6, ↓reduceIte] at h
  by_cases h7 : m = 0x80#24
  · simp only [h7, ↓reduceIte, Option.some.injEq] at h; subst h; exact ⟨by decide, h7⟩
  simp only [h7, ↓reduceIte] at h
  by_cases h8 : m = 0x100#24
  · simp only [h8, ↓reduceIte, Option.some.injEq] at h; subst h; exact ⟨by decide, h8⟩
  simp only [h8, ↓reduceIte] at h
  by_cases h9 : m = 0x200#24
  · simp only [h9, ↓reduceIte, Option.some.injEq] at h; subst h; exact ⟨by decide, h9⟩
  simp only [h9, ↓reduceIte] at h; cases h

private theorem evBitOfMask32_eq {m : W32} {b : Nat} (h : evBitOfMask32 m = some b) :
    isValidEvBit b = true ∧ m = evMask32OfBit b := by
  unfold evBitOfMask32 at h
  by_cases h1 : m = 0x2#32
  · simp only [h1, ↓reduceIte, Option.some.injEq] at h; subst h; exact ⟨by decide, h1⟩
  simp only [h1, ↓reduceIte] at h
  by_cases h2 : m = 0x4#32
  · simp only [h2, ↓reduceIte, Option.some.injEq] at h; subst h; exact ⟨by decide, h2⟩
  simp only [h2, ↓reduceIte] at h
  by_cases h3 : m = 0x8#32
  · simp only [h3, ↓reduceIte, Option.some.injEq] at h; subst h; exact ⟨by decide, h3⟩
  simp only [h3, ↓reduceIte] at h
  by_cases h4 : m = 0x10#32
  · simp only [h4, ↓reduceIte, Option.some.injEq] at h; subst h; exact ⟨by decide, h4⟩
  simp only [h4, ↓reduceIte] at h
  by_cases h5 : m = 0x20#32
  · simp only [h5, ↓reduceIte, Option.some.injEq] at h; subst h; exact ⟨by decide, h5⟩
  simp only [h5, ↓reduceIte] at h
  by_cases h6 : m = 0x40#32
  · simp only [h6, ↓reduceIte, Option.some.injEq] at h; subst h; exact ⟨by decide, h6⟩
  simp only [h6, ↓reduceIte] at h
  by_cases h7 : m = 0x80#32
  · simp only [h7, ↓reduceIte, Option.some.injEq] at h; subst h; exact ⟨by decide, h7⟩
  simp only [h7, ↓reduceIte] at h
  by_cases h8 : m = 0x100#32
  · simp only [h8, ↓reduceIte, Option.some.injEq] at h; subst h; exact ⟨by decide, h8⟩
  simp only [h8, ↓reduceIte] at h
  by_cases h9 : m = 0x200#32
  · simp only [h9, ↓reduceIte, Option.some.injEq] at h; subst h; exact ⟨by decide, h9⟩
  simp only [h9, ↓reduceIte] at h; cases h

private theorem evMask24_getLsbD (b : Nat) (hb : isValidEvBit b = true) (k : Nat) (hk : k < 24) :
    (evMask24OfBit b).getLsbD k = decide (k = b) := by
  have ⟨hlo, hhi⟩ := of_decide_eq_true hb
  have hcheck : ∀ b' : Fin 10, ∀ j : Fin 24, 1 ≤ b'.val →
      (evMask24OfBit b'.val).getLsbD j.val = decide (j.val = b'.val) := by decide
  exact hcheck ⟨b, by omega⟩ ⟨k, hk⟩ hlo

private theorem evMask32_and_zeroExtend_ne_zero (ev : BitVec 24) (b : Nat)
    (hb : isValidEvBit b = true) :
    (evMask32OfBit b &&& ev.zeroExtend 32) ≠ 0#32 ↔ ev.getLsbD b = true := by
  have ⟨hlo, hhi⟩ := of_decide_eq_true hb
  have hlt24 : b < 24 := by omega
  have hmask : ∀ k < 32, (evMask32OfBit b).getLsbD k = decide (k = b) := by
    have hcheck : ∀ b' : Fin 10, ∀ j : Fin 32, 1 ≤ b'.val →
        (evMask32OfBit b'.val).getLsbD j.val = decide (j.val = b'.val) := by decide
    intro k hk; exact hcheck ⟨b, by omega⟩ ⟨k, hk⟩ hlo
  constructor
  · intro hne
    apply Classical.byContradiction
    intro hf
    have hff : ev.getLsbD b = false := Bool.eq_false_iff.mpr hf
    apply hne
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero, hmask k hk]
    by_cases hkb : k = b
    · subst hkb
      have hze : (ev.zeroExtend 32).getLsbD k = ev.getLsbD k := by
        rw [BitVec.getLsbD_setWidth]; simp [show k < 32 by omega]
      simp [hze, hff]
    · simp [hkb]
  · intro ht heq
    have h := congrArg (fun x : W32 => x.getLsbD b) heq
    have hze : (ev.zeroExtend 32).getLsbD b = ev.getLsbD b := by
      rw [BitVec.getLsbD_setWidth]; simp [show b < 32 by omega]
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero, hmask b (by omega),
      decide_true, hze, ht, Bool.and_self] at h
    cases h

private theorem aggregatedEvents_default_fifo (sh : SSt) (h : sh.fifoEvents = {}) :
    sh.aggregatedEvents = sh.eventBits.zeroExtend 32 := by
  unfold BioSharedState.aggregatedEvents
  rw [h]
  have hzero8 : evalFifoEventBits sh.fifos {} = 0#8 := by
    simp [evalFifoEventBits]
  rw [hzero8]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_append, BitVec.toNat_ofNat, Nat.zero_mod, Nat.zero_shiftLeft,
    Nat.zero_or, BitVec.toNat_setWidth]
  exact (Nat.mod_eq_of_lt (Nat.lt_trans sh.eventBits.isLt (by decide))).symm

private theorem countP_take_succ {α : Type} (l : List α) (p : α →
    Bool) {i : Nat} (hi : i < l.length) :
    (l.take (i + 1)).countP p = (l.take i).countP p + if p (l[i]'hi) then 1 else 0 := by
  induction l generalizing i with
  | nil => cases hi
  | cons hd tl ih =>
    cases i with
    | zero =>
      simp only [List.take_succ_cons, List.take_zero, List.countP_cons, List.countP_nil,
        List.getElem_cons_zero, Nat.zero_add]
    | succ j =>
      simp only [List.take_succ_cons, List.countP_cons, List.getElem_cons_succ]
      rw [ih (Nat.lt_of_succ_lt_succ hi)]
      omega

private theorem countP_take_mono {α : Type} (l : List α) (p : α → Bool) {i j : Nat} (h : i ≤ j) :
    (l.take i).countP p ≤ (l.take j).countP p := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  induction d with
  | zero => simp
  | succ k ih =>
    rw [show i + (k + 1) = (i + k) + 1 by omega]
    by_cases hlt : i + k < l.length
    · rw [countP_take_succ l p hlt]; omega
    · have h1 : l.take (i + k + 1) = l := List.take_of_length_le (by omega)
      have h2 : l.take (i + k) = l := List.take_of_length_le (by omega)
      rw [h1]; rw [h2] at ih; exact ih

private theorem countP_take_lt_of_lt {α : Type} (l : List α) (p : α → Bool) {i j : Nat}
    (hij : i < j) (hi : i < l.length) (hp : p (l[i]'hi) = true) :
    (l.take i).countP p < (l.take j).countP p := by
  have h1 := countP_take_succ l p hi
  simp only [hp, ↓reduceIte] at h1
  have h2 := countP_take_mono l p (show i + 1 ≤ j by omega)
  omega

private theorem countP_take_lt_total {α : Type} (l : List α) (p : α → Bool) {i : Nat}
    (hi : i < l.length) (hp : p (l[i]'hi) = true) :
    (l.take i).countP p < l.countP p := by
  have h := countP_take_lt_of_lt l p hi hi hp
  rwa [List.take_length] at h

private theorem countP_range_take_eq {α : Type} (l : List α) (p : α → Bool) (k : Nat)
    (hk : k ≤ l.length) :
    (List.range k).countP (fun i => if hi : i < l.length then p (l[i]'hi) else false) =
      (l.take k).countP p := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.countP_append, List.countP_singleton, ih (by omega),
      countP_take_succ l p (by omega)]
    simp only [show m < l.length by omega, ↓reduceDIte]

private theorem countP_range_eq_countP {α : Type} (l : List α) (p : α → Bool) :
    (List.range l.length).countP (fun i => if hi : i < l.length then p (l[i]'hi) else false) =
      l.countP p := by
  have h := countP_range_take_eq l p l.length (Nat.le_refl _)
  rwa [List.take_length] at h

private theorem countP_range_mono (n : Nat) (f g : Nat → Bool)
    (h : ∀ i < n, f i = true → g i = true) :
    (List.range n).countP f ≤ (List.range n).countP g := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.countP_append, List.countP_append,
      List.countP_singleton, List.countP_singleton]
    have h1 := ih (fun i hi => h i (by omega))
    have h2 := h m (by omega)
    cases hfm : f m <;> cases hgm : g m
    · simp only [Bool.false_eq_true, ↓reduceIte]; omega
    · simp only [Bool.false_eq_true, ↓reduceIte]; omega
    · exact absurd (h2 hfm) (by rw [hgm]; decide)
    · simp only [↓reduceIte]; omega

private theorem countP_range_congr (n : Nat) (f g : Nat → Bool)
    (h : ∀ i < n, f i = g i) :
    (List.range n).countP f = (List.range n).countP g :=
  Nat.le_antisymm (countP_range_mono n f g (fun i hi hf => by rw [← h i hi]; exact hf))
    (countP_range_mono n g f (fun i hi hg => by rw [h i hi]; exact hg))

private theorem countP_range_eq_of_len {n m : Nat} (h : n = m) (f g : Nat → Bool)
    (hfg : ∀ i < m, f i = g i) :
    (List.range n).countP f = (List.range m).countP g := by
  subst h; exact countP_range_congr n f g hfg

private theorem countP_range_flip_one (n idx : Nat) (hidx : idx < n) (f g : Nat → Bool)
    (hf : f idx = false) (hg : g idx = true)
    (hother : ∀ i < n, i ≠ idx → f i = g i) :
    (List.range n).countP g = (List.range n).countP f + 1 := by
  induction n with
  | zero => cases hidx
  | succ m ih =>
    rw [List.range_succ, List.countP_append, List.countP_append,
      List.countP_singleton, List.countP_singleton]
    by_cases heq : idx = m
    · subst heq
      rw [hf, hg]
      have hc := countP_range_congr idx f g (fun i hi => hother i (by omega) (by omega))
      rw [hc]; simp
    · have hlt : idx < m := by omega
      have hc := ih hlt (fun i hi hne => hother i (by omega) hne)
      rw [hc, hother m (by omega) (Ne.symm heq)]
      cases g m <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega

private theorem countP_range_prefix (n k : Nat) (hk : k ≤ n) (p : Nat → Bool) :
    (List.range n).countP (fun i => decide (i < k) && p i) = (List.range k).countP p := by
  induction n with
  | zero =>
    have hk0 : k = 0 := by omega
    subst hk0; rfl
  | succ m ih =>
    by_cases hkm : k = m + 1
    · subst hkm
      apply countP_range_congr
      intro i hi; simp [hi]
    · have hle : k ≤ m := by omega
      rw [List.range_succ, List.countP_append, List.countP_singleton, ih hle]
      have hnot : ¬ (m < k) := by omega
      simp [hnot]

private theorem scsOfSPlan_length (s : SPlan) (cid : CoreId) :
    (scsOfSPlan s cid).length = s.countP (fun x => x.1 == cid) := by
  simp [scsOfSPlan, List.countP_eq_length_filter]

private theorem csOfPlan_length {plan : Plan} {s : SPlan} (hM : PlanMatchesShape plan s)
    (cid : CoreId) : (csOfPlan plan cid).length = (scsOfSPlan s cid).length := by
  rcases hM with ⟨hL, hAt⟩
  have hgo : ∀ (l1 : Plan) (l2 : SPlan) (hl : l1.length = l2.length),
      (∀ i (hi : i < l1.length), (l1[i]'hi).1 = (l2[i]'(hl ▸ hi)).1) →
      (l1.filter (fun p => p.1 == cid)).length = (l2.filter (fun p => p.1 == cid)).length := by
    intro l1
    induction l1 with
    | nil =>
      intro l2 hl _
      cases l2 with
      | nil => rfl
      | cons _ _ => simp at hl
    | cons a t1 ih =>
      intro l2 hl h1
      cases l2 with
      | nil => simp at hl
      | cons b t2 =>
        have hab : a.1 = b.1 := h1 0 (Nat.zero_lt_succ _)
        simp only [List.filter_cons, hab]
        have htl := ih t2 (by simpa using hl) (fun i hi => h1 (i + 1) (Nat.succ_lt_succ hi))
        cases (b.1 == cid) <;> simp [htl]
  simp only [csOfPlan, scsOfSPlan, List.length_map]
  exact hgo plan s hL (fun i hi => (hAt i hi).1)

private theorem filter_getElem_of_rank {α : Type} (l : List α) (p : α → Bool)
    {i : Nat} (hi : i < l.length) (hp : p (l[i]'hi) = true) :
    let k := (l.take i).countP p
    ∃ hk : k < (l.filter p).length, (l.filter p)[k]'hk = l[i]'hi := by
  induction l generalizing i with
  | nil => cases hi
  | cons a tl ih =>
    cases i with
    | zero =>
      simp only [List.getElem_cons_zero] at hp ⊢
      simp only [List.take_zero, List.countP_nil, List.filter_cons, hp, ↓reduceIte]
      exact ⟨Nat.zero_lt_succ _, rfl⟩
    | succ j =>
      simp only [List.getElem_cons_succ] at hp ⊢
      obtain ⟨hk, heq⟩ := ih (Nat.lt_of_succ_lt_succ hi) hp
      cases hpa : p a with
      | false =>
        simp only [List.take_succ_cons, List.countP_cons, List.filter_cons, hpa,
          Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        exact ⟨hk, heq⟩
      | true =>
        simp only [List.take_succ_cons, List.countP_cons, List.filter_cons, hpa,
          ↓reduceIte, List.length_cons]
        exact ⟨Nat.succ_lt_succ hk, heq⟩

private theorem exists_idx_of_rank {α : Type} (l : List α) (p : α → Bool)
    {k : Nat} (hk : k < l.countP p) :
    ∃ (i : Nat) (hi : i < l.length), p (l[i]'hi) = true ∧ (l.take i).countP p = k := by
  induction l generalizing k with
  | nil => simp at hk
  | cons a tl ih =>
    simp only [List.countP_cons] at hk
    cases hpa : p a with
    | false =>
      simp only [hpa, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hk
      obtain ⟨j, hj, hpj, hrj⟩ := ih hk
      exact ⟨j + 1, Nat.succ_lt_succ hj, hpj, by simp [List.take_succ_cons, hpa, hrj]⟩
    | true =>
      simp only [hpa, ↓reduceIte] at hk
      cases k with
      | zero => exact ⟨0, Nat.zero_lt_succ _, hpa, rfl⟩
      | succ k' =>
        obtain ⟨j, hj, hpj, hrj⟩ := ih (k := k') (by omega)
        exact ⟨j + 1, Nat.succ_lt_succ hj, hpj, by simp [List.take_succ_cons, hpa, hrj]⟩

private theorem idx_unique_of_rank {α : Type} (l : List α) (p : α → Bool)
    {i j : Nat} (hi : i < l.length) (hj : j < l.length)
    (hpi : p (l[i]'hi) = true) (hpj : p (l[j]'hj) = true)
    (hr : (l.take i).countP p = (l.take j).countP p) : i = j := by
  apply Classical.byContradiction
  intro hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · have := countP_take_lt_of_lt l p hlt hi hpi; omega
  · have := countP_take_lt_of_lt l p hgt hj hpj; omega

private theorem filterMap_getElem_of_rank {α β : Type} (l : List α) (f : α → Option β)
    (p : α → Bool) (hf : ∀ x, p x = (f x).isSome)
    {i : Nat} (hi : i < l.length) {v : β} (hfi : f (l[i]'hi) = some v) :
    let k := (l.take i).countP p
    ∃ hk : k < (l.filterMap f).length, (l.filterMap f)[k]'hk = v := by
  induction l generalizing i with
  | nil => cases hi
  | cons a tl ih =>
    cases i with
    | zero =>
      simp only [List.getElem_cons_zero] at hfi
      simp only [List.take_zero, List.countP_nil, List.filterMap_cons, hfi]
      exact ⟨Nat.zero_lt_succ _, rfl⟩
    | succ j =>
      simp only [List.getElem_cons_succ] at hfi
      obtain ⟨hk, heq⟩ := ih (Nat.lt_of_succ_lt_succ hi) hfi
      cases hfa : f a with
      | none =>
        simp only [List.take_succ_cons, List.countP_cons, List.filterMap_cons, hf a, hfa,
          Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        exact ⟨hk, heq⟩
      | some w =>
        simp only [List.take_succ_cons, List.countP_cons, List.filterMap_cons, hf a, hfa,
          Option.isSome_some, ↓reduceIte, List.length_cons]
        exact ⟨Nat.succ_lt_succ hk, heq⟩

private theorem filterMap_length_eq_countP {α β : Type} (l : List α) (f : α → Option β)
    (p : α → Bool) (hf : ∀ x, p x = (f x).isSome) :
    (l.filterMap f).length = l.countP p := by
  induction l with
  | nil => rfl
  | cons a tl ih =>
    simp only [List.filterMap_cons, List.countP_cons, hf a]
    cases f a <;> simp [ih]

private theorem hwCausalEq_trans {initN : Vec4 Nat} {initEv : Nat → Nat} {s : SPlan}
    {i k j : Nat} (h1 : HwCausalEq initN initEv s i k) (h2 : HwCausalEq initN initEv s k j) :
    HwCausalEq initN initEv s i j := by
  induction h1 with
  | refl => exact h2
  | step hp _ ih => exact .step hp (ih h2)

private theorem hwCausalEq_le {initN : Vec4 Nat} {initEv : Nat → Nat} {s : SPlan}
    {i j : Nat} (h : HwCausalEq initN initEv s i j) : i ≤ j ∧ j < s.length := by
  induction h with
  | refl i hi => exact ⟨Nat.le_refl i, hi⟩
  | step hp _ ih =>
    rcases hp with ⟨_, _, hlt, _⟩
    exact ⟨by omega, ih.2⟩

private theorem hwCausalEq_prog {initN : Vec4 Nat} {initEv : Nat → Nat} {s : SPlan}
    {i j : Nat} (hi : i < s.length) (hj : j < s.length) (hle : i ≤ j)
    (hc : (s[i]'hi).1 = (s[j]'hj).1) : HwCausalEq initN initEv s i j := by
  by_cases heq : i = j
  · subst heq; exact .refl i hi
  · exact .step ⟨hi, hj, by omega, Or.inl hc⟩ (.refl j hj)

private theorem doneCount_eq_rank_of_prefix {s : SPlan} {cp : Vec4 Nat}
    {p : CoreId × ShapeOp → Bool} {idx : Nat} (hidx : idx < s.length)
    (hnot : ¬ inDone s cp idx)
    (hbelow : ∀ i (hi : i < idx), p (s[i]'(Nat.lt_trans hi hidx)) = true → inDone s cp i)
    (habove : ∀ i (hi : i < s.length), idx < i → p (s[i]'hi) = true → ¬ inDone s cp i) :
    doneCount s cp p = (s.take idx).countP p := by
  unfold doneCount
  have heq : (List.range s.length).countP (fun i =>
      if hi : i < s.length then
        decide (coreRankBefore s i (s[i]'hi).1 < cp.get (s[i]'hi).1) && p (s[i]'hi)
      else false) =
      (List.range s.length).countP (fun i =>
        decide (i < idx) && if hi : i < s.length then p (s[i]'hi) else false) := by
    apply countP_range_congr
    intro i hi
    simp only [hi, ↓reduceDIte]
    cases hp : p (s[i]'hi) with
    | false => simp
    | true =>
      simp only [Bool.and_true]
      by_cases hlt : i < idx
      · obtain ⟨_, hr⟩ := hbelow i hlt hp
        simp [hlt, hr]
      · by_cases heqi : i = idx
        · subst heqi
          have hnr : ¬ (coreRankBefore s i (s[i]'hi).1 < cp.get (s[i]'hi).1) :=
            fun h => hnot ⟨hi, h⟩
          simp [hlt, hnr]
        · have hnd := habove i hi (by omega) hp
          have hnr : ¬ (coreRankBefore s i (s[i]'hi).1 < cp.get (s[i]'hi).1) :=
            fun h => hnd ⟨hi, h⟩
          simp [hlt, hnr]
  rw [heq, countP_range_prefix s.length idx (by omega), countP_range_take_eq s p idx (by omega)]

private theorem doneCount_step_hit {s : SPlan} {cp : Vec4 Nat} {cid : CoreId}
    {idx : Nat} (hidx : idx < s.length) (hcid : (s[idx]'hidx).1 = cid)
    (hrank : coreRankBefore s idx cid = cp.get cid)
    (p : CoreId × ShapeOp → Bool) (hp : p (s[idx]'hidx) = true) :
    doneCount s (cp.set cid (cp.get cid + 1)) p = doneCount s cp p + 1 := by
  unfold doneCount
  apply countP_range_flip_one s.length idx hidx
  · simp only [hidx, ↓reduceDIte, hcid, hrank, hp, Bool.and_true, decide_eq_false_iff_not]
    omega
  · simp only [hidx, ↓reduceDIte, hcid, hrank, hp, Bool.and_true, Vec4.get_set_same,
      decide_eq_true_eq]
    omega
  · intro i hi hne
    simp only [hi, ↓reduceDIte]
    by_cases hci : (s[i]'hi).1 = cid
    · rw [hci, Vec4.get_set_same]
      have hneR : coreRankBefore s i cid ≠ cp.get cid := fun heq =>
        hne (idx_unique_of_rank s (fun x => x.1 == cid) hi hidx
          (by simp [hci]) (by simp [hcid]) (heq.trans hrank.symm))
      have hiff : (coreRankBefore s i cid < cp.get cid) ↔
          (coreRankBefore s i cid < cp.get cid + 1) := by omega
      simp [hiff]
    · rw [Vec4.get_set_of_ne _ (Ne.symm hci)]

private theorem doneCount_step_miss {s : SPlan} {cp : Vec4 Nat} {cid : CoreId}
    {idx : Nat} (hidx : idx < s.length) (hcid : (s[idx]'hidx).1 = cid)
    (hrank : coreRankBefore s idx cid = cp.get cid)
    (p : CoreId × ShapeOp → Bool) (hp : p (s[idx]'hidx) = false) :
    doneCount s (cp.set cid (cp.get cid + 1)) p = doneCount s cp p := by
  unfold doneCount
  apply countP_range_congr
  intro i hi
  simp only [hi, ↓reduceDIte]
  by_cases heq : i = idx
  · subst heq; simp [hp]
  · by_cases hci : (s[i]'hi).1 = cid
    · rw [hci, Vec4.get_set_same]
      have hneR : coreRankBefore s i cid ≠ cp.get cid := fun heqR =>
        heq (idx_unique_of_rank s (fun x => x.1 == cid) hi hidx
          (by simp [hci]) (by simp [hcid]) (heqR.trans hrank.symm))
      have hiff : (coreRankBefore s i cid < cp.get cid) ↔
          (coreRankBefore s i cid < cp.get cid + 1) := by omega
      simp [hiff]
    · rw [Vec4.get_set_of_ne _ (Ne.symm hci)]

private theorem inDone_step_iff {s : SPlan} {cp : Vec4 Nat} {cid : CoreId}
    {idx : Nat} (hidx : idx < s.length) (hcid : (s[idx]'hidx).1 = cid)
    (hrank : coreRankBefore s idx cid = cp.get cid) (i : Nat) :
    inDone s (cp.set cid (cp.get cid + 1)) i ↔ inDone s cp i ∨ i = idx := by
  constructor
  · rintro ⟨hi, hr⟩
    by_cases heq : i = idx
    · exact Or.inr heq
    · left
      refine ⟨hi, ?_⟩
      by_cases hci : (s[i]'hi).1 = cid
      · rw [hci] at hr ⊢; rw [Vec4.get_set_same] at hr
        have hneR : coreRankBefore s i cid ≠ cp.get cid := fun heqR =>
          heq (idx_unique_of_rank s (fun x => x.1 == cid) hi hidx
            (by simp [hci]) (by simp [hcid]) (heqR.trans hrank.symm))
        omega
      · rw [Vec4.get_set_of_ne _ (Ne.symm hci)] at hr; exact hr
  · rintro (⟨hi, hr⟩ | rfl)
    · refine ⟨hi, ?_⟩
      by_cases hci : (s[i]'hi).1 = cid
      · rw [hci, Vec4.get_set_same]; rw [hci] at hr; omega
      · rw [Vec4.get_set_of_ne _ (Ne.symm hci)]; exact hr
    · exact ⟨hidx, by rw [hcid, Vec4.get_set_same, hrank]; omega⟩

private theorem doneCount_eq_total_of_all_done {s : SPlan} {cp : Vec4 Nat}
    (hall : ∀ cid : CoreId, cp.get cid = (scsOfSPlan s cid).length)
    (p : CoreId × ShapeOp → Bool) :
    doneCount s cp p = s.countP p := by
  unfold doneCount
  rw [← countP_range_eq_countP s p]
  apply countP_range_congr
  intro i hi
  simp only [hi, ↓reduceDIte]
  have hlt : coreRankBefore s i (s[i]'hi).1 < cp.get (s[i]'hi).1 := by
    rw [hall, scsOfSPlan_length]
    exact countP_take_lt_total s (fun x => x.1 == (s[i]'hi).1) hi (by simp)
  simp [hlt]

private theorem doneCount_ge_rank_of_all_below {s : SPlan} {cp : Vec4 Nat}
    {idx : Nat} (hidx : idx ≤ s.length) (hbelow : ∀ j < idx, inDone s cp j)
    (p : CoreId × ShapeOp → Bool) :
    (s.take idx).countP p ≤ doneCount s cp p := by
  unfold doneCount
  rw [← countP_range_take_eq s p idx hidx, ← countP_range_prefix s.length idx hidx]
  apply countP_range_mono
  intro i hi htrue
  simp only [Bool.and_eq_true, decide_eq_true_eq, hi, ↓reduceDIte] at htrue ⊢
  obtain ⟨_, hr⟩ := hbelow i htrue.1
  exact ⟨hr, htrue.2⟩

private theorem doneCount_le_rank_of_none_ge {s : SPlan} {cp : Vec4 Nat}
    {idx : Nat} (hidx : idx ≤ s.length)
    (p : CoreId × ShapeOp → Bool)
    (habove : ∀ i (hi : i < s.length), idx ≤ i → p (s[i]'hi) = true → ¬ inDone s cp i) :
    doneCount s cp p ≤ (s.take idx).countP p := by
  unfold doneCount
  rw [← countP_range_take_eq s p idx hidx, ← countP_range_prefix s.length idx hidx]
  apply countP_range_mono
  intro i hi htrue
  simp only [hi, ↓reduceDIte, Bool.and_eq_true, decide_eq_true_eq] at htrue ⊢
  refine ⟨?_, htrue.2⟩
  apply Classical.byContradiction
  intro hge
  exact habove i hi (by omega) htrue.2 ⟨hi, htrue.1⟩

private theorem doneCount_le_total (s : SPlan) (cp : Vec4 Nat) (p : CoreId × ShapeOp → Bool) :
    doneCount s cp p ≤ s.countP p := by
  unfold doneCount
  rw [← countP_range_eq_countP s p]
  apply countP_range_mono
  intro i hi ht
  simp only [hi, ↓reduceDIte, Bool.and_eq_true] at ht ⊢
  exact ht.2

private theorem sCount_push3_split (s : SPlan) :
    s.countP (fun x => isPushF 3 x.2) =
      s.countP (fun x => x.2 == .push 3) + s.countP (fun x => x.2 == .pushAny 3) := by
  induction s with
  | nil => rfl
  | cons a tl ih =>
    simp only [List.countP_cons, ih]
    cases a.2 with
    | push f =>
      cases hf : (f == 3)
      · have hne : (ShapeOp.push f == ShapeOp.push 3) = false := by
          simp only [beq_eq_false_iff_ne, ne_eq, ShapeOp.push.injEq]
          exact beq_eq_false_iff_ne.mp hf
        simp [isPushF, hf, hne]
      · have heq : f = 3 := beq_iff_eq.mp hf; subst heq; simp [isPushF]; omega
    | pushAny f =>
      cases hf : (f == 3)
      · have hne : (ShapeOp.pushAny f == ShapeOp.pushAny 3) = false := by
          simp only [beq_eq_false_iff_ne, ne_eq, ShapeOp.pushAny.injEq]
          exact beq_eq_false_iff_ne.mp hf
        simp [isPushF, hf, hne]
      · have heq : f = 3 := beq_iff_eq.mp hf; subst heq; simp [isPushF]; omega
    | pop _ | evSet _ | evClr _ | evWait _ | halt => simp [isPushF]

private theorem donePush3_split (s : SPlan) (cp : Vec4 Nat) :
    donePush s cp 3 = doneCount s cp (fun x => x.2 == .push 3) + donePushAny3 s cp := by
  unfold donePush donePushAny3 doneCount
  have hgo : ∀ n, (List.range n).countP (fun i =>
      if hi : i < s.length then
        decide (coreRankBefore s i (s[i]'hi).1 < cp.get (s[i]'hi).1) && isPushF 3 (s[i]'hi).2
      else false) =
      (List.range n).countP (fun i =>
        if hi : i < s.length then
          decide (coreRankBefore s i (s[i]'hi).1 < cp.get (s[i]'hi).1) && ((s[i]'hi).2 == .push 3)
        else false) +
      (List.range n).countP (fun i =>
        if hi : i < s.length then
          decide (coreRankBefore s i (s[i]'hi).1 < cp.get (s[i]'hi).1) &&
            ((s[i]'hi).2 == .pushAny 3)
        else false) := fun n => by
    induction n with
    | zero => simp
    | succ m ih =>
      rw [List.range_succ, List.countP_append, List.countP_append, List.countP_append,
        List.countP_singleton, List.countP_singleton, List.countP_singleton, ih]
      by_cases hm : m < s.length
      · simp only [hm, ↓reduceDIte]
        cases (s[m]'hm).2 with
        | push f =>
          cases hf : (f == 3)
          · have hne : (ShapeOp.push f == ShapeOp.push 3) = false := by
              simp only [beq_eq_false_iff_ne, ne_eq, ShapeOp.push.injEq]
              exact beq_eq_false_iff_ne.mp hf
            simp [isPushF, hf, hne]
          · have heq : f = 3 := beq_iff_eq.mp hf; subst heq
            cases decide (coreRankBefore s m (s[m]'hm).1 <
              cp.get (s[m]'hm).1) <;> simp [isPushF] <;> omega
        | pushAny f =>
          cases hf : (f == 3)
          · have hne : (ShapeOp.pushAny f == ShapeOp.pushAny 3) = false := by
              simp only [beq_eq_false_iff_ne, ne_eq, ShapeOp.pushAny.injEq]
              exact beq_eq_false_iff_ne.mp hf
            simp [isPushF, hf, hne]
          · have heq : f = 3 := beq_iff_eq.mp hf; subst heq
            cases decide (coreRankBefore s m (s[m]'hm).1 <
              cp.get (s[m]'hm).1) <;> simp [isPushF] <;> omega
        | pop _ | evSet _ | evClr _ | evWait _ | halt => simp [isPushF]
      · simp [hm]
  exact hgo s.length

private theorem planPushVals_length_no_pushAny {plan : Plan} {s : SPlan}
    (hM : PlanMatchesShape plan s) (fid : FifoId)
    (hno : ∀ i (hi : i < s.length), (s[i]'hi).2 ≠ .pushAny fid) :
    (planPushVals plan fid).length = s.countP (fun x => isPushF fid x.2) := by
  rcases hM with ⟨hL, hAt⟩
  rw [planPushVals, filterMap_length_eq_countP plan _
    (fun x => match x.2 with | .fifoPush f _ => f == fid | _ => false)
    (fun ⟨_, op⟩ => by cases op <;> simp; rename_i f _; by_cases hff : f = fid <;> simp [hff])]
  rw [← countP_range_eq_countP plan, ← countP_range_eq_countP s]
  apply countP_range_eq_of_len hL
  intro i hi
  have hiP : i < plan.length := hL.symm ▸ hi
  simp only [hi, hiP, ↓reduceDIte]
  have hsh := (hAt i hiP).2
  have hne := hno i hi
  cases hop : (plan[i]'hiP).2 with
  | fifoPush f v =>
    rw [hop] at hsh; simp only [bioOpShape, Option.some.injEq] at hsh
    rw [← hsh]; rfl
  | fifoPushAny f =>
    rw [hop] at hsh; simp only [bioOpShape, Option.some.injEq] at hsh
    rw [← hsh] at hne ⊢
    have hneF : f ≠ fid := fun h => hne (h ▸ rfl)
    simp [isPushF, hneF]
  | pure | readClk => rw [hop] at hsh; cases hsh
  | fifoPop _ _ | halt =>
    rw [hop] at hsh; simp only [bioOpShape, Option.some.injEq] at hsh; rw [← hsh]; rfl
  | evSet m | evClr m =>
    rw [hop] at hsh; simp only [bioOpShape] at hsh
    cases hm : evBitOfMask24 m with
    | none => rw [hm] at hsh; cases hsh
    | some b => rw [hm] at hsh; simp only [Option.map_some,
        Option.some.injEq] at hsh; rw [← hsh]; rfl
  | evWait m =>
    rw [hop] at hsh; simp only [bioOpShape] at hsh
    cases hm : evBitOfMask32 m with
    | none => rw [hm] at hsh; cases hsh
    | some b => rw [hm] at hsh; simp only [Option.map_some,
        Option.some.injEq] at hsh; rw [← hsh]; rfl

private theorem planPushVals_length_pushAny3 {plan : Plan} {s : SPlan}
    (hM : PlanMatchesShape plan s)
    (h1 : s.countP (fun x => x.2 == .pushAny 3) = 1) :
    (planPushVals plan 3).length + 1 = s.countP (fun x => isPushF 3 x.2) := by
  rcases hM with ⟨hL, hAt⟩
  rw [planPushVals, filterMap_length_eq_countP plan _
    (fun x => match x.2 with | .fifoPush f _ => f == 3 | _ => false)
    (fun ⟨_, op⟩ => by cases op <;> simp; rename_i f _; by_cases hff : f = 3 <;> simp [hff])]
  rw [sCount_push3_split s, h1]
  congr 1
  rw [← countP_range_eq_countP plan, ← countP_range_eq_countP s]
  apply countP_range_eq_of_len hL
  intro i hi
  have hiP : i < plan.length := hL.symm ▸ hi
  simp only [hi, hiP, ↓reduceDIte]
  have hsh := (hAt i hiP).2
  cases hop : (plan[i]'hiP).2 with
  | fifoPush f v =>
    rw [hop] at hsh; simp only [bioOpShape, Option.some.injEq] at hsh
    rw [← hsh]
    by_cases hf : f = 3
    · subst hf; rfl
    · have hne : (ShapeOp.push f == ShapeOp.push 3) = false :=
        beq_false_of_ne (fun h => hf (ShapeOp.push.inj h))
      simp [beq_false_of_ne hf, hne]
  | fifoPushAny f =>
    rw [hop] at hsh; simp only [bioOpShape, Option.some.injEq] at hsh; rw [← hsh]; rfl
  | pure | readClk => rw [hop] at hsh; cases hsh
  | fifoPop _ _ | halt =>
    rw [hop] at hsh; simp only [bioOpShape, Option.some.injEq] at hsh; rw [← hsh]; rfl
  | evSet m | evClr m =>
    rw [hop] at hsh; simp only [bioOpShape] at hsh
    cases hm : evBitOfMask24 m with
    | none => rw [hm] at hsh; cases hsh
    | some b => rw [hm] at hsh; simp only [Option.map_some,
        Option.some.injEq] at hsh; rw [← hsh]; rfl
  | evWait m =>
    rw [hop] at hsh; simp only [bioOpShape] at hsh
    cases hm : evBitOfMask32 m with
    | none => rw [hm] at hsh; cases hsh
    | some b => rw [hm] at hsh; simp only [Option.map_some,
        Option.some.injEq] at hsh; rw [← hsh]; rfl

private theorem donePush_le_planPushVals {plan : Plan} {s : SPlan} {cp : Vec4 Nat}
    (hM : PlanMatchesShape plan s)
    (hAny3 : s.countP (fun x => x.2 == .pushAny 3) = 1)
    (hNoAny : ∀ fid : FifoId, fid ≠ 3 → s.countP (fun x => x.2 == .pushAny fid) = 0)
    (fid : FifoId) (hnoA : ¬ (fid = 3 ∧ donePushAny3 s cp = 1)) :
    donePush s cp fid ≤ (planPushVals plan fid).length := by
  by_cases hf3 : fid = 3
  · subst hf3
    have ha0 : donePushAny3 s cp = 0 := by
      have hle1 : donePushAny3 s cp ≤ 1 := by
        rw [← hAny3]; unfold donePushAny3; exact doneCount_le_total s cp _
      by_cases ha1 : donePushAny3 s cp = 1
      · exact absurd ⟨rfl, ha1⟩ hnoA
      · omega
    have h1 := planPushVals_length_pushAny3 hM hAny3
    have h2 := sCount_push3_split s
    have h3 := donePush3_split s cp
    have h4 := doneCount_le_total s cp (fun x => x.2 == .push 3)
    omega
  · have hno : ∀ i (hi : i < s.length), (s[i]'hi).2 ≠ .pushAny fid := fun i hi heq => by
      have hpos := countP_take_lt_total s (fun x => x.2 == .pushAny fid) hi (by simp [heq])
      rw [hNoAny fid hf3] at hpos; omega
    rw [planPushVals_length_no_pushAny hM fid hno]
    exact doneCount_le_total s cp _

private theorem planPushVals_getElem_of_idx {plan : Plan} {s : SPlan}
    (hM : PlanMatchesShape plan s) {fid : FifoId} {i : Nat} (hi : i < s.length)
    {v : W32} (hop : (plan[i]'(hM.1.symm ▸ hi)).2 = .fifoPush fid v)
    (hno : ∀ j (hj : j < i), (s[j]'(Nat.lt_trans hj hi)).2 ≠ .pushAny fid) :
    ∃ hk : pushRankBefore s i fid < (planPushVals plan fid).length,
      (planPushVals plan fid)[pushRankBefore s i fid]'hk = v := by
  rcases hM with ⟨hL, hAt⟩
  have hiP : i < plan.length := hL.symm ▸ hi
  let pPl : CoreId × BioIoOp → Bool := fun x =>
    match x.2 with | .fifoPush f _ => f == fid | _ => false
  have hfm := filterMap_getElem_of_rank plan
    (fun x => match x.2 with | .fifoPush f w => if f == fid then some w else none | _ => none)
    pPl (fun x => by
      dsimp only [pPl]
      cases x.2 with
      | fifoPush f w => cases h : (f == fid) <;> simp [h]
      | _ => rfl)
    hiP (v := v) (by simp only [hop, beq_self_eq_true, ↓reduceIte])
  have hrankEq : (plan.take i).countP pPl = pushRankBefore s i fid := by
    unfold pushRankBefore
    have hgo : ∀ (k : Nat) (hk : k ≤ i),
        (plan.take k).countP pPl = (s.take k).countP (fun x => isPushF fid x.2) := by
      intro k
      induction k with
      | zero => intro _; simp
      | succ m ih =>
        intro hm
        have hmP : m < plan.length := by omega
        have hmS : m < s.length := by omega
        rw [countP_take_succ plan pPl hmP, countP_take_succ s _ hmS, ih (by omega)]
        congr 1
        have hsh := (hAt m hmP).2
        have hne := hno m (by omega)
        cases hmop : (plan[m]'hmP).2 with
        | fifoPush f w =>
          rw [hmop] at hsh; simp only [bioOpShape, Option.some.injEq] at hsh
          simp [pPl, hmop, ← hsh, isPushF]
        | fifoPushAny f =>
          rw [hmop] at hsh; simp only [bioOpShape, Option.some.injEq] at hsh
          rw [← hsh] at hne ⊢
          have hneF : (f == fid) = false := beq_false_of_ne (fun h => hne (h ▸ rfl))
          simp [pPl, hmop, isPushF, hneF]
        | pure | readClk => rw [hmop] at hsh; cases hsh
        | fifoPop _ _ | halt =>
          rw [hmop] at hsh; simp only [bioOpShape, Option.some.injEq] at hsh
          simp [pPl, hmop, ← hsh, isPushF]
        | evSet mask | evClr mask =>
          rw [hmop] at hsh; simp only [bioOpShape] at hsh
          cases hm1 : evBitOfMask24 mask with
          | none => rw [hm1] at hsh; cases hsh
          | some b =>
            rw [hm1] at hsh; simp only [Option.map_some, Option.some.injEq] at hsh
            simp [pPl, hmop, ← hsh, isPushF]
        | evWait mask =>
          rw [hmop] at hsh; simp only [bioOpShape] at hsh
          cases hm1 : evBitOfMask32 mask with
          | none => rw [hm1] at hsh; cases hsh
          | some b =>
            rw [hm1] at hsh; simp only [Option.map_some, Option.some.injEq] at hsh
            simp [pPl, hmop, ← hsh, isPushF]
    exact hgo i (Nat.le_refl i)
  rw [hrankEq] at hfm
  exact hfm

private theorem planPopVals_getElem_of_idx {plan : Plan} {s : SPlan}
    (hM : PlanMatchesShape plan s) {fid : FifoId} {i : Nat} (hi : i < s.length)
    {v : W32} (hop : (plan[i]'(hM.1.symm ▸ hi)).2 = .fifoPop fid v) :
    ∃ hk : popRankBefore s i fid < (planPopVals plan fid).length,
      (planPopVals plan fid)[popRankBefore s i fid]'hk = v := by
  rcases hM with ⟨hL, hAt⟩
  have hiP : i < plan.length := hL.symm ▸ hi
  let pPl : CoreId × BioIoOp → Bool := fun x =>
    match x.2 with | .fifoPop f _ => f == fid | _ => false
  have hfm := filterMap_getElem_of_rank plan
    (fun x => match x.2 with | .fifoPop f w => if f == fid then some w else none | _ => none)
    pPl (fun x => by
      dsimp only [pPl]
      cases x.2 with
      | fifoPop f w => cases h : (f == fid) <;> simp [h]
      | _ => rfl)
    hiP (v := v) (by simp only [hop, beq_self_eq_true, ↓reduceIte])
  have hrankEq : (plan.take i).countP pPl = popRankBefore s i fid := by
    unfold popRankBefore
    have hgo : ∀ (k : Nat) (hk : k ≤ i),
        (plan.take k).countP pPl = (s.take k).countP (fun x => isPopF fid x.2) := by
      intro k
      induction k with
      | zero => intro _; simp
      | succ m ih =>
        intro hm
        have hmP : m < plan.length := by omega
        have hmS : m < s.length := by omega
        rw [countP_take_succ plan pPl hmP, countP_take_succ s _ hmS, ih (by omega)]
        congr 1
        have hsh := (hAt m hmP).2
        cases hmop : (plan[m]'hmP).2 with
        | fifoPop f w =>
          rw [hmop] at hsh; simp only [bioOpShape, Option.some.injEq] at hsh
          simp [pPl, hmop, ← hsh, isPopF]
        | pure | readClk => rw [hmop] at hsh; cases hsh
        | fifoPush _ _ | fifoPushAny _ | halt =>
          rw [hmop] at hsh; simp only [bioOpShape, Option.some.injEq] at hsh
          simp [pPl, hmop, ← hsh, isPopF]
        | evSet mask | evClr mask =>
          rw [hmop] at hsh; simp only [bioOpShape] at hsh
          cases hm1 : evBitOfMask24 mask with
          | none => rw [hm1] at hsh; cases hsh
          | some b =>
            rw [hm1] at hsh; simp only [Option.map_some, Option.some.injEq] at hsh
            simp [pPl, hmop, ← hsh, isPopF]
        | evWait mask =>
          rw [hmop] at hsh; simp only [bioOpShape] at hsh
          cases hm1 : evBitOfMask32 mask with
          | none => rw [hm1] at hsh; cases hsh
          | some b =>
            rw [hm1] at hsh; simp only [Option.map_some, Option.some.injEq] at hsh
            simp [pPl, hmop, ← hsh, isPopF]
    exact hgo i (Nat.le_refl i)
  rw [hrankEq] at hfm
  exact hfm

private theorem planPopVals_length {plan : Plan} {s : SPlan}
    (hM : PlanMatchesShape plan s) (fid : FifoId) :
    (planPopVals plan fid).length = s.countP (fun x => isPopF fid x.2) := by
  rcases hM with ⟨hL, hAt⟩
  rw [planPopVals, filterMap_length_eq_countP plan _
    (fun x => match x.2 with | .fifoPop f _ => f == fid | _ => false)
    (fun ⟨_, op⟩ => by cases op <;> simp; rename_i f _; by_cases hff : f = fid <;> simp [hff])]
  rw [← countP_range_eq_countP plan, ← countP_range_eq_countP s]
  apply countP_range_eq_of_len hL
  intro i hi
  have hiP : i < plan.length := hL.symm ▸ hi
  simp only [hi, hiP, ↓reduceDIte]
  have hsh := (hAt i hiP).2
  cases hop : (plan[i]'hiP).2 with
  | fifoPop f w =>
    rw [hop] at hsh; simp only [bioOpShape, Option.some.injEq] at hsh
    simp [← hsh, isPopF]
  | pure | readClk => rw [hop] at hsh; cases hsh
  | fifoPush _ _ | fifoPushAny _ | halt =>
    rw [hop] at hsh; simp only [bioOpShape, Option.some.injEq] at hsh; simp [← hsh, isPopF]
  | evSet mask | evClr mask =>
    rw [hop] at hsh; simp only [bioOpShape] at hsh
    cases hm1 : evBitOfMask24 mask with
    | none => rw [hm1] at hsh; cases hsh
    | some b =>
      rw [hm1] at hsh; simp only [Option.map_some, Option.some.injEq] at hsh; simp [← hsh, isPopF]
  | evWait mask =>
    rw [hop] at hsh; simp only [bioOpShape] at hsh
    cases hm1 : evBitOfMask32 mask with
    | none => rw [hm1] at hsh; cases hsh
    | some b =>
      rw [hm1] at hsh; simp only [Option.map_some, Option.some.injEq] at hsh; simp [← hsh, isPopF]

private theorem list_take_succ_drop {α : Type} (l : List α) {k m : Nat}
    (hkm : m ≤ k) (hk : k < l.length) :
    (l.take (k + 1)).drop m = (l.take k).drop m ++ [l[k]'hk] := by
  have h1 : ∀ (xs : List α) (n : Nat) (hn : n < xs.length),
      xs.take (n + 1) = xs.take n ++ [xs[n]'hn] := by
    intro xs
    induction xs with
    | nil => intro _ hn; cases hn
    | cons a tl ih =>
      intro n hn
      cases n with
      | zero => rfl
      | succ j =>
        simp only [List.take_succ_cons, List.getElem_cons_succ, List.cons_append]
        exact congrArg (a :: ·) (ih j (Nat.lt_of_succ_lt_succ hn))
  rw [h1 l k hk, List.drop_append_of_le_length]
  rw [List.length_take]; omega

private theorem list_take_drop_succ {α : Type} (l : List α) {k m : Nat}
    (hmk : m < k) (hk : k ≤ l.length) :
    (l.take k).drop m = l[m]'(by omega) :: (l.take k).drop (m + 1) := by
  have hlt : m < (l.take k).length := by rw [List.length_take]; omega
  have hd : ∀ (xs : List α) (n : Nat) (hn : n < xs.length),
      xs.drop n = xs[n]'hn :: xs.drop (n + 1) := by
    intro xs
    induction xs with
    | nil => intro _ hn; cases hn
    | cons a tl ih =>
      intro n hn
      cases n with
      | zero => rfl
      | succ j => exact ih j (Nat.lt_of_succ_lt_succ hn)
  rw [hd (l.take k) m hlt, List.getElem_take]

private theorem csOfPlan_getElem_of_idx {plan : Plan} {s : SPlan}
    (hM : PlanMatchesShape plan s) {cid : CoreId} {i : Nat} (hi : i < s.length)
    (hcid : (s[i]'hi).1 = cid) :
    let k := coreRankBefore s i cid
    ∃ hk : k < (csOfPlan plan cid).length,
      (csOfPlan plan cid)[k]'hk = (plan[i]'(hM.1.symm ▸ hi)).2 := by
  rcases hM with ⟨hL, hAt⟩
  have hiP : i < plan.length := hL.symm ▸ hi
  have hcidP : (plan[i]'hiP).1 = cid := (hAt i hiP).1.trans hcid
  obtain ⟨hk, heq⟩ := filter_getElem_of_rank plan (fun p => p.1 == cid) hiP (by simp [hcidP])
  have hrankEq : (plan.take i).countP (fun p => p.1 == cid) = coreRankBefore s i cid := by
    unfold coreRankBefore
    have hgo : ∀ (m : Nat) (hm : m ≤ i),
        (plan.take m).countP (fun p => p.1 == cid) = (s.take m).countP (fun p => p.1 == cid) := by
      intro m
      induction m with
      | zero => intro _; simp
      | succ j ih =>
        intro hj
        have hjP : j < plan.length := by omega
        have hjS : j < s.length := by omega
        rw [countP_take_succ plan _ hjP, countP_take_succ s _ hjS, ih (by omega), (hAt j hjP).1]
    exact hgo i (Nat.le_refl i)
  have hk' : coreRankBefore s i cid < (plan.filter (fun p => p.1 == cid)).length :=
    hrankEq ▸ hk
  have heq' : (plan.filter (fun p => p.1 == cid))[coreRankBefore s i cid]'hk' = plan[i]'hiP := by
    simpa [hrankEq] using heq
  refine ⟨by rw [csOfPlan, List.length_map]; exact hk', ?_⟩
  simp only [csOfPlan, List.getElem_map, heq']

private theorem vec4_initN_get (initFifos : Vec4 L32) (fid : FifoId) :
    (⟨(initFifos.get 0).length, (initFifos.get 1).length,
      (initFifos.get 2).length, (initFifos.get 3).length⟩ : Vec4 Nat).get fid =
      (initFifos.get fid).length := by
  rcases fid with ⟨k, hk⟩
  match k, hk with | 0, _ | 1, _ | 2, _ | 3, _ => rfl

public section

/-! ## 5. Main `PlanOk` → `MegaKahn4Spec` Theorems (`eq`, `init`, `done`, `progress`, `step`) -/

theorem planComm_eq {plan : Plan} {s : SPlan} {initFifos : Vec4 L32}
    {cp : Vec4 Nat} {sh₁ sh₂ : SSt}
    (heq : SharedCommStateEq sh₁ sh₂) (h : PlanCommInv plan s initFifos cp sh₁) :
    PlanCommInv plan s initFifos cp sh₂ := by
  rcases h with ⟨hle, hdc, hfe, hfifos, hev⟩
  refine ⟨hle, hdc, heq.2.2.1 ▸ hfe, ?_, ?_⟩
  · intro fid; have h1 := hfifos fid; rw [heq.1] at h1; exact h1
  · intro b hb; rw [← heq.2.1]; exact hev b hb

theorem planComm_init {plan : Plan} {s : SPlan} {initFifos : Vec4 L32} {sh : SSt}
    (hf : ∀ fid : FifoId, (sh.fifos.get fid).entries = initFifos.get fid)
    (hev : sh.eventBits = 0#24) (hfe : sh.fifoEvents = {}) :
    PlanCommInv plan s initFifos ⟨0, 0, 0, 0⟩ sh := by
  have hget0 : ∀ c : CoreId, (⟨0, 0, 0, 0⟩ : Vec4 Nat).get c = 0 := fun c => by
    rcases c with ⟨k, hk⟩; match k, hk with | 0, _ | 1, _ | 2, _ | 3, _ => rfl
  have hdc0 : ∀ p, doneCount s ⟨0, 0, 0, 0⟩ p = 0 := fun p => by
    unfold doneCount
    have h0 : ∀ n, (List.range n).countP (fun i =>
        if hi : i < s.length then
          decide (coreRankBefore s i (s[i]'hi).1 < (⟨0, 0, 0, 0⟩ : Vec4 Nat).get (s[i]'hi).1) &&
            p (s[i]'hi)
        else false) = 0 := fun n => by
      induction n with
      | zero => rfl
      | succ m ih =>
        rw [List.range_succ, List.countP_append, List.countP_singleton, ih]
        by_cases hm : m < s.length
        · simp [hm, hget0]
        · simp [hm]
    exact h0 s.length
  refine ⟨fun cid => by rw [hget0]; exact Nat.zero_le _,
    fun _ _ _ ⟨hj, hr⟩ => by rw [hget0] at hr; omega,
    hfe, fun fid => ?_, fun b _ => ?_⟩
  · have hp0 : donePush s ⟨0, 0, 0, 0⟩ fid = 0 := hdc0 _
    have hq0 : donePop s ⟨0, 0, 0, 0⟩ fid = 0 := hdc0 _
    have ha0 : donePushAny3 s ⟨0, 0, 0, 0⟩ = 0 := hdc0 _
    simp only [hp0, hq0, ha0, Nat.zero_ne_one, and_false, ↓reduceIte, Nat.add_zero, List.drop_zero,
      Nat.zero_le, true_and, hf fid, vec4_initN_get, List.take_left]
  · have hs0 : doneSet s ⟨0, 0, 0, 0⟩ b = 0 := hdc0 _
    have hc0 : doneClr s ⟨0, 0, 0, 0⟩ b = 0 := hdc0 _
    rw [hev, BitVec.getLsbD_zero, hs0, hc0]
    cases isValidEvBit b <;> rfl

theorem planComm_done_out {plan : Plan} {s : SPlan} {initFifos : Vec4 L32} {expectedVerdict : W32}
    {cp : Vec4 Nat} {sh : SSt}
    (hOk : PlanOk plan s initFifos expectedVerdict)
    (hDone : ∀ cid : CoreId, cp.get cid = (csOfPlan plan cid).length)
    (hInv : PlanCommInv plan s initFifos cp sh) :
    (sh.fifos.get 0).entries = [] ∧
    (sh.fifos.get 1).entries = [] ∧
    (sh.fifos.get 2).entries = [expectedVerdict] ∧
    (sh.fifos.get 3).entries.length = 1 := by
  rcases hOk with ⟨hM, _, hF0, hF1, hF2, _, hAny3, hNoAny⟩
  have hDoneS : ∀ cid : CoreId, cp.get cid = (scsOfSPlan s cid).length := fun cid =>
    (hDone cid).trans (csOfPlan_length hM cid)
  have hNoAny' : ∀ fid : FifoId, fid ≠ 3 → ∀ i (hi : i < s.length), (s[i]'hi).2 ≠ .pushAny fid := by
    intro fid hne i hi heq
    have hpos := countP_take_lt_total s (fun x => x.2 == .pushAny fid) hi (by simp [heq])
    rw [hNoAny fid hne] at hpos; omega
  have hPushLen : ∀ fid : FifoId, fid ≠ 3 →
      donePush s cp fid = (planPushVals plan fid).length := fun fid hne => by
    unfold donePush
    rw [doneCount_eq_total_of_all_done hDoneS,
      planPushVals_length_no_pushAny hM fid (hNoAny' fid hne)]
  have hPopLen : ∀ fid : FifoId, donePop s cp fid = (planPopVals plan fid).length := fun fid => by
    unfold donePop
    rw [doneCount_eq_total_of_all_done hDoneS, planPopVals_length hM fid]
  have hAny3Done : donePushAny3 s cp = 1 := by
    unfold donePushAny3; rw [doneCount_eq_total_of_all_done hDoneS, hAny3]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := hInv.2.2.2.1 0
    simp only [show (0 : FifoId) ≠ 3 by decide, false_and, ↓reduceIte] at h
    rw [h.2, hPushLen 0 (by decide), hPopLen 0, vec4_initN_get, ← List.length_append,
      List.take_length, hF0, List.drop_length]
  · have h := hInv.2.2.2.1 1
    simp only [show (1 : FifoId) ≠ 3 by decide, false_and, ↓reduceIte] at h
    rw [h.2, hPushLen 1 (by decide), hPopLen 1, vec4_initN_get, ← List.length_append,
      List.take_length, hF1, List.drop_length]
  · have h := hInv.2.2.2.1 2
    simp only [show (2 : FifoId) ≠ 3 by decide, false_and, ↓reduceIte] at h
    rw [h.2, hPushLen 2 (by decide), hPopLen 2, vec4_initN_get, ← List.length_append,
      List.take_length, hF2, List.drop_left]
  · have h := hInv.2.2.2.1 3
    simp only [true_and, hAny3Done, ↓reduceIte] at h
    exact h.2

theorem planComm_progress {plan : Plan} {s : SPlan} {initFifos : Vec4 L32} {expectedVerdict : W32}
    {cp : Vec4 Nat} {sh : SSt}
    (hOk : PlanOk plan s initFifos expectedVerdict)
    (_hLe : ∀ cid : CoreId, cp.get cid ≤ (csOfPlan plan cid).length)
    (hEx : ∃ cid : CoreId, cp.get cid < (csOfPlan plan cid).length)
    (hInv : PlanCommInv plan s initFifos cp sh) :
    ∃ cid : CoreId, ∃ hk : cp.get cid < (csOfPlan plan cid).length,
      OpUnblocked ((csOfPlan plan cid)[cp.get cid]'hk) sh := by
  rcases hOk with ⟨hM, ⟨⟨hWf, hSer⟩, ⟨hPushOrd, hPopOrd, _, _⟩⟩, _, _, _, _, hAny3, hNoAny⟩
  let initN : Vec4 Nat := ⟨(initFifos.get 0).length, (initFifos.get 1).length,
    (initFifos.get 2).length, (initFifos.get 3).length⟩
  have hExIdx : ∃ i, i < s.length ∧ ¬ inDone s cp i := by
    rcases hEx with ⟨cid, hlt⟩
    rw [csOfPlan_length hM cid, scsOfSPlan_length s cid] at hlt
    obtain ⟨i, hi, hci, hr⟩ := exists_idx_of_rank s (fun x => x.1 == cid) hlt
    have hci' : (s[i]'hi).1 = cid := beq_iff_eq.mp hci
    exact ⟨i, hi, fun ⟨_, hlt'⟩ => by unfold coreRankBefore at hlt'; rw [hci', hr] at hlt'; omega⟩
  obtain ⟨idx, ⟨hidx, hnotIdx⟩, hminIdx⟩ := exists_min_nat hExIdx
  have hbelow : ∀ j < idx, inDone s cp j := fun j hj => by
    apply Classical.byContradiction
    intro hnd
    exact hminIdx j hj ⟨Nat.lt_trans hj hidx, hnd⟩
  let cid := (s[idx]'hidx).1
  have hrankGe : cp.get cid ≤ coreRankBefore s idx cid := by
    apply Classical.byContradiction; intro hlt
    exact hnotIdx ⟨hidx, show coreRankBefore s idx cid < cp.get cid by omega⟩
  have hrankLe : coreRankBefore s idx cid ≤ cp.get cid := by
    have h1 := doneCount_ge_rank_of_all_below (by omega) hbelow (fun x => x.1 == cid)
    have h2 : doneCount s cp (fun x => x.1 == cid) ≤ cp.get cid := by
      unfold doneCount
      have hgo : ∀ (k : Nat), k ≤ s.length →
          (List.range k).countP (fun i =>
            if hi : i < s.length then
              decide (coreRankBefore s i (s[i]'hi).1 < cp.get (s[i]'hi).1) && ((s[i]'hi).1 == cid)
            else false) ≤ min (coreRankBefore s k cid) (cp.get cid) := by
        intro k
        induction k with
        | zero => intro _; simp [coreRankBefore]
        | succ m ih =>
          intro hm
          rw [List.range_succ, List.countP_append, List.countP_singleton]
          have hmS : m < s.length := by omega
          have hstep := ih (by omega)
          have hrS : coreRankBefore s (m + 1) cid =
              coreRankBefore s m cid + if ((s[m]'hmS).1 == cid) then 1 else 0 :=
            countP_take_succ s (fun x => x.1 == cid) hmS
          simp only [hmS, ↓reduceDIte]
          by_cases hcm : (s[m]'hmS).1 = cid
          · simp only [hcm, beq_self_eq_true, Bool.and_true, ↓reduceIte] at hrS ⊢
            by_cases hlt : coreRankBefore s m cid < cp.get cid
            · simp [hlt]; omega
            · simp [hlt]; omega
          · have hbf : ((s[m]'hmS).1 == cid) = false := beq_false_of_ne hcm
            simp only [hbf, Bool.and_false, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hrS ⊢
            omega
      exact Nat.le_trans (hgo s.length (Nat.le_refl _)) (Nat.min_le_right ..)
    exact Nat.le_trans h1 h2
  have hrankEq : coreRankBefore s idx cid = cp.get cid := Nat.le_antisymm hrankLe hrankGe
  obtain ⟨hk0, hopEq0⟩ := csOfPlan_getElem_of_idx hM hidx (cid := cid) rfl
  have hk : cp.get cid < (csOfPlan plan cid).length := hrankEq ▸ hk0
  have hopEq : (csOfPlan plan cid)[cp.get cid]'hk = (plan[idx]'(hM.1.symm ▸ hidx)).2 := by
    have hge : ∀ (a b : Nat) (ha : a < (csOfPlan plan cid).length)
        (hb : b < (csOfPlan plan cid).length), a = b →
        (csOfPlan plan cid)[a]'ha = (csOfPlan plan cid)[b]'hb := fun _ _ _ _ h => by subst h; rfl
    exact (hge _ _ hk hk0 hrankEq.symm).trans hopEq0
  refine ⟨cid, hk, ?_⟩
  rw [hopEq]
  have hshIdx := (hM.2 idx (hM.1.symm ▸ hidx)).2
  have hserIdx := hSer idx hidx
  have hwfIdx := hWf idx hidx
  cases hop : (plan[idx]'(hM.1.symm ▸ hidx)).2 with
  | pure | readClk | evSet _ | evClr _ | halt => trivial
  | fifoPush fid val =>
    rw [hop] at hshIdx; simp only [bioOpShape, Option.some.injEq] at hshIdx
    rw [← hshIdx] at hserIdx; dsimp only at hserIdx
    have hnoAbovePush : ∀ i (hi : i < s.length), idx ≤ i → isPushF fid (s[i]'hi).2 = true →
        ¬ inDone s cp i := by
      intro i hi hge hpi hdi
      by_cases heq : i = idx
      · subst heq; exact hnotIdx hdi
      · obtain ⟨r, hrLt, hrc, hcr⟩ :=
          hPushOrd idx i hidx hi (by omega) fid (by rw [← hshIdx]; simp [isPushF]) hpi
        exact hnotIdx (hInv.2.1 idx i (hwCausalEq_trans hcr (hwCausalEq_prog (Nat.lt_trans hrLt hi)
          hi (by omega) hrc)) hdi)
    have hpushLe : donePush s cp fid ≤ pushRankBefore s idx fid :=
      doneCount_le_rank_of_none_ge (by omega) (fun x => isPushF fid x.2) hnoAbovePush
    have hpopGe : popRankBefore s idx fid ≤ donePop s cp fid :=
      doneCount_ge_rank_of_all_below (by omega) hbelow (fun x => isPopF fid x.2)
    have hf := hInv.2.2.2.1 fid
    have hnoAny3 : ¬ (fid = 3 ∧ donePushAny3 s cp = 1) := by
      rintro ⟨rfl, ha1⟩
      have hle0 := doneCount_le_rank_of_none_ge (by omega) (fun x => x.2 == .pushAny 3)
        (fun i hi hge hp => hnoAbovePush i hi hge (by
          have : (s[i]'hi).2 = .pushAny 3 := beq_iff_eq.mp hp; rw [this]; rfl))
      have hzero : (s.take idx).countP (fun x => x.2 == .pushAny 3) = 0 := by
        rw [List.countP_eq_zero]; intro x hx
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
        have hjLt : j < idx := by rw [List.length_take] at hj; omega
        rw [List.getElem_take]; simp [hserIdx.2 j hjLt]
      unfold donePushAny3 at *; omega
    rw [ite_eq_right hnoAny3] at hf
    simp only [OpUnblocked, BioFifo.writable, decide_eq_true_eq]
    rw [hf.2, List.length_drop, List.length_take]
    omega
  | fifoPushAny fid =>
    rw [hop] at hshIdx; simp only [bioOpShape, Option.some.injEq] at hshIdx
    rw [← hshIdx] at hserIdx; dsimp only at hserIdx
    have hnoAbovePush : ∀ i (hi : i < s.length), idx ≤ i → isPushF fid (s[i]'hi).2 = true →
        ¬ inDone s cp i := by
      intro i hi hge hpi hdi
      by_cases heq : i = idx
      · subst heq; exact hnotIdx hdi
      · obtain ⟨r, hrLt, hrc, hcr⟩ :=
          hPushOrd idx i hidx hi (by omega) fid (by rw [← hshIdx]; simp [isPushF]) hpi
        exact hnotIdx (hInv.2.1 idx i (hwCausalEq_trans hcr (hwCausalEq_prog (Nat.lt_trans hrLt hi)
          hi (by omega) hrc)) hdi)
    have hpushLe : donePush s cp fid ≤ pushRankBefore s idx fid :=
      doneCount_le_rank_of_none_ge (by omega) (fun x => isPushF fid x.2) hnoAbovePush
    have hpopGe : popRankBefore s idx fid ≤ donePop s cp fid :=
      doneCount_ge_rank_of_all_below (by omega) hbelow (fun x => isPopF fid x.2)
    have hf := hInv.2.2.2.1 fid
    have hnoAny3 : ¬ (fid = 3 ∧ donePushAny3 s cp = 1) := by
      rintro ⟨rfl, ha1⟩
      have hle0 := doneCount_le_rank_of_none_ge (by omega) (fun x => x.2 == .pushAny 3)
        (fun i hi hge hp => hnoAbovePush i hi hge (by
          have : (s[i]'hi).2 = .pushAny 3 := beq_iff_eq.mp hp; rw [this]; rfl))
      have hzero : (s.take idx).countP (fun x => x.2 == .pushAny 3) = 0 := by
        rw [List.countP_eq_zero]; intro x hx
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
        have hjLt : j < idx := by rw [List.length_take] at hj; omega
        rw [List.getElem_take]; simp [hserIdx.2 j hjLt]
      unfold donePushAny3 at *; omega
    rw [ite_eq_right hnoAny3] at hf
    simp only [OpUnblocked, BioFifo.writable, decide_eq_true_eq]
    rw [hf.2, List.length_drop, List.length_take]
    omega
  | fifoPop fid val =>
    rw [hop] at hshIdx; simp only [bioOpShape, Option.some.injEq] at hshIdx
    rw [← hshIdx] at hserIdx; dsimp only at hserIdx
    have hnoAbovePop : ∀ i (hi : i < s.length), idx ≤ i → isPopF fid (s[i]'hi).2 = true →
        ¬ inDone s cp i := by
      intro i hi hge hpi hdi
      by_cases heq : i = idx
      · subst heq; exact hnotIdx hdi
      · obtain ⟨r, hrLt, hrc, hcr⟩ :=
          hPopOrd idx i hidx hi (by omega) fid (by rw [← hshIdx]; simp [isPopF]) hpi
        exact hnotIdx (hInv.2.1 idx i (hwCausalEq_trans hcr (hwCausalEq_prog (Nat.lt_trans hrLt hi)
          hi (by omega) hrc)) hdi)
    have hpopLe : donePop s cp fid ≤ popRankBefore s idx fid :=
      doneCount_le_rank_of_none_ge (by omega) (fun x => isPopF fid x.2) hnoAbovePop
    have hpushGe : pushRankBefore s idx fid ≤ donePush s cp fid :=
      doneCount_ge_rank_of_all_below (by omega) hbelow (fun x => isPushF fid x.2)
    have hf := hInv.2.2.2.1 fid
    simp only [OpUnblocked, BioFifo.readable]
    have hposE : 0 < (sh.fifos.get fid).entries.length := by
      by_cases hA : fid = 3 ∧ donePushAny3 s cp = 1
      · rw [ite_eq_left hA] at hf; rw [hA.1, hf.2]; decide
      · rw [ite_eq_right hA] at hf
        have hlenPush : initN.get fid + donePush s cp fid ≤
            (initFifos.get fid ++ planPushVals plan fid).length := by
          rw [List.length_append, vec4_initN_get]
          have := donePush_le_planPushVals hM hAny3 hNoAny fid hA
          omega
        rw [hf.2, List.length_drop, List.length_take, Nat.min_eq_left hlenPush]
        have hltS := hserIdx.1
        dsimp only [initN] at hltS hlenPush ⊢
        omega
    cases hE : (sh.fifos.get fid).entries with
    | nil => rw [hE] at hposE; cases hposE
    | cons _ _ => rfl
  | evWait mask =>
    rw [hop] at hshIdx; simp only [bioOpShape] at hshIdx
    cases hbM : evBitOfMask32 mask with
    | none => rw [hbM] at hshIdx; cases hshIdx
    | some b =>
      rw [hbM] at hshIdx; simp only [Option.map_some, Option.some.injEq] at hshIdx
      obtain ⟨hbV, rfl⟩ := evBitOfMask32_eq hbM
      rw [← hshIdx] at hserIdx; dsimp only at hserIdx
      have hpairIdx : s[idx]'hidx = (cid, .evWait b) := Prod.ext rfl hshIdx.symm
      rw [hpairIdx] at hwfIdx
      simp only [sEntryWf, Bool.and_eq_true, beq_iff_eq] at hwfIdx
      have hsetGe : setRankBefore s idx b ≤ doneSet s cp b :=
        doneCount_ge_rank_of_all_below (by omega) hbelow (fun x => isEvSetB b x.2)
      have hclrLe : doneClr s cp b ≤ clrRankBefore s idx b := by
        apply doneCount_le_rank_of_none_ge (by omega) (fun x => isEvClrB b x.2)
        intro i hi hge hci hdi
        have hwi := hWf i hi
        have hbi : (s[i]'hi).2 = .evClr b := by
          cases hsi : (s[i]'hi).2 <;> simp [isEvClrB, hsi] at hci; subst hci; rfl
        have hpairI : s[i]'hi = ((s[i]'hi).1, .evClr b) := Prod.ext rfl hbi
        rw [hpairI] at hwi; simp only [sEntryWf, Bool.and_eq_true, beq_iff_eq] at hwi
        exact hnotIdx (hInv.2.1 idx i (hwCausalEq_prog hidx hi hge (hwfIdx.2.symm.trans hwi.2)) hdi)
      have hlt24 : b < 24 := by have := of_decide_eq_true hbV; omega
      have hbit := hInv.2.2.2.2 b hlt24
      simp only [hbV, ↓reduceIte] at hbit
      have hbitT : sh.eventBits.getLsbD b = true := by
        rw [hbit]; exact decide_eq_true (by unfold doneClr doneSet at *; omega)
      simp only [OpUnblocked]
      have hagg : sh.aggregatedEvents = sh.eventBits.zeroExtend 32 :=
        aggregatedEvents_default_fifo sh hInv.2.2.1
      rw [hagg]
      exact (evMask32_and_zeroExtend_ne_zero sh.eventBits b hbV).mpr hbitT

private theorem planComm_step_evSet {plan : Plan} {s : SPlan} {initFifos : Vec4 L32}
    {expectedVerdict : W32} {cp : Vec4 Nat} {sh : SSt} {cid : CoreId} {idx : Nat}
    {mask : BitVec 24}
    (hidx : idx < s.length) (hcid : (s[idx]'hidx).1 = cid)
    (hrank : coreRankBefore s idx cid = cp.get cid)
    (hnotIdx : ¬ inDone s cp idx)
    (hOk : PlanOk plan s initFifos expectedVerdict)
    (hInv : PlanCommInv plan s initFifos cp sh)
    (hle' : ∀ c : CoreId, (cp.set cid (cp.get cid + 1)).get c ≤ (scsOfSPlan s c).length)
    (mkDownClosed : (∀ p, HwPred ⟨(initFifos.get 0).length, (initFifos.get 1).length,
      (initFifos.get 2).length, (initFifos.get 3).length⟩ (fun _ => 0) s p idx → inDone s cp p) →
      ∀ i j, HwCausalEq ⟨(initFifos.get 0).length, (initFifos.get 1).length,
      (initFifos.get 2).length, (initFifos.get 3).length⟩ (fun _ => 0) s i j →
        inDone s (cp.set cid (cp.get cid + 1)) j → inDone s (cp.set cid (cp.get cid + 1)) i)
    (hprogPred : ∀ p (hp : p < s.length), p < idx → (s[p]'hp).1 = cid → inDone s cp p)
    (hmiss : ∀ p, p (s[idx]'hidx) = false →
      doneCount s (cp.set cid (cp.get cid + 1)) p = doneCount s cp p)
    (hop : (plan[idx]'(hOk.1.1.symm ▸ hidx)).2 = .evSet mask) :
    PlanCommInv plan s initFifos (cp.set cid (cp.get cid + 1))
      { sh with eventBits := sh.eventBits ||| mask } := by
  rcases hOk with ⟨hM, ⟨⟨hWf, hSer⟩, ⟨_, _, hEvOrd, _⟩⟩, _, _, _, _, _, _⟩
  let initN : Vec4 Nat := ⟨(initFifos.get 0).length, (initFifos.get 1).length,
    (initFifos.get 2).length, (initFifos.get 3).length⟩
  have hshIdx := (hM.2 idx (hM.1.symm ▸ hidx)).2
  have hserIdx := hSer idx hidx
  have hwfIdx := hWf idx hidx
  rw [hop] at hshIdx
  simp only [bioOpShape] at hshIdx
  cases hbM : evBitOfMask24 mask with
  | none =>
    rw [hbM] at hshIdx
    cases hshIdx
  | some b =>
    rw [hbM] at hshIdx
    simp only [Option.map_some, Option.some.injEq] at hshIdx
    obtain ⟨hbV, rfl⟩ := evBitOfMask24_eq hbM
    rw [← hshIdx] at hserIdx
    dsimp only at hserIdx
    have hpairIdx : s[idx]'hidx = (cid, .evSet b) := Prod.ext hcid hshIdx.symm
    rw [hpairIdx] at hwfIdx
    simp only [sEntryWf, Bool.and_eq_true, beq_iff_eq] at hwfIdx
    have hsetEq : doneSet s cp b = setRankBefore s idx b :=
      doneCount_eq_rank_of_prefix hidx hnotIdx
        (fun i hi hsi => by
          have hwi := hWf i (Nat.lt_trans hi hidx)
          have hbi : (s[i]'(Nat.lt_trans hi hidx)).2 = .evSet b := by
            cases h2 : (s[i]'(Nat.lt_trans hi hidx)).2 <;> simp [isEvSetB, h2] at hsi
            subst hsi
            rfl
          have hpi' : s[i]'(Nat.lt_trans hi hidx) =
              ((s[i]'(Nat.lt_trans hi hidx)).1, .evSet b) := Prod.ext rfl hbi
          rw [hpi'] at hwi
          simp only [sEntryWf, Bool.and_eq_true, beq_iff_eq] at hwi
          exact hprogPred i (Nat.lt_trans hi hidx) hi (hwi.2.symm.trans hwfIdx.2))
        (fun i hi hgt hsi hdi => by
          have hwi := hWf i hi
          have hbi : (s[i]'hi).2 = .evSet b := by
            cases h2 : (s[i]'hi).2 <;> simp [isEvSetB, h2] at hsi
            subst hsi
            rfl
          have hpi' : s[i]'hi = ((s[i]'hi).1, .evSet b) := Prod.ext rfl hbi
          rw [hpi'] at hwi
          simp only [sEntryWf, Bool.and_eq_true, beq_iff_eq] at hwi
          exact hnotIdx (hInv.2.1 idx i
            (hwCausalEq_prog hidx hi (by omega) (hcid.trans (hwfIdx.2.symm.trans hwi.2))) hdi))
    have hclrEq : doneClr s cp b = clrRankBefore s idx b :=
      doneCount_eq_rank_of_prefix hidx hnotIdx
        (fun i hi hci => by
          obtain ⟨r, hrLt, hrc, hcr⟩ :=
            hEvOrd i idx (Nat.lt_trans hi hidx) hidx hi b hci
              (by rw [← hshIdx]; simp [isEvSetB])
          exact hInv.2.1 i r hcr (hprogPred r (Nat.lt_trans hrLt hidx) hrLt (hrc.trans hcid)))
        (fun i hi hgt hci hdi => by
          have hbi : (s[i]'hi).2 = .evClr b := by
            cases h2 : (s[i]'hi).2 <;> simp [isEvClrB, h2] at hci
            subst hci
            rfl
          have hsi := hSer i hi
          rw [hbi] at hsi
          dsimp only at hsi
          rcases hsi with ⟨hbal, w, hwLt, hwc, hww, hcrEq⟩
          have hrankLt : clrRankBefore s w b < setRankBefore s i b := by omega
          have hrankGe : setRankBefore s idx b ≤ clrRankBefore s w b := by
            have hcl : clrRankBefore s idx b ≤ clrRankBefore s i b :=
              countP_take_mono s (fun x => isEvClrB b x.2) (by omega)
            omega
          obtain ⟨p, hp, hps, hpr⟩ := exists_idx_of_rank s (fun x => isEvSetB b x.2)
            (Nat.lt_of_lt_of_le hrankLt
              (Nat.le_trans (countP_take_mono s _ (Nat.le_of_lt hi))
                (by rw [List.take_length]; exact Nat.le_refl _)))
          have hwp := hWf p hp
          have hbp : (s[p]'hp).2 = .evSet b := by
            cases h2 : (s[p]'hp).2 <;> simp [isEvSetB, h2] at hps
            subst hps
            rfl
          have hpp' : s[p]'hp = ((s[p]'hp).1, .evSet b) := Prod.ext rfl hbp
          rw [hpp'] at hwp
          simp only [sEntryWf, Bool.and_eq_true, beq_iff_eq] at hwp
          have hidxLeP : idx ≤ p := by
            apply Classical.byContradiction
            intro hltP
            have hltCnt := countP_take_lt_of_lt s (fun x => isEvSetB b x.2)
              (show p < idx by omega) hp hps
            simp only [setRankBefore, clrRankBefore] at hrankGe hpr ⊢
            omega
          have hpLtW : p < w := by
            apply Classical.byContradiction
            intro hgeW
            have hsw := hSer w (Nat.lt_trans hwLt hi)
            rw [hww] at hsw
            dsimp only at hsw
            have hleW : setRankBefore s w b ≤ setRankBefore s p b :=
              countP_take_mono s (fun x => isEvSetB b x.2) (by omega)
            simp only [setRankBefore, clrRankBefore] at hsw hleW hpr ⊢
            omega
          have hpredPW : HwPred initN (fun _ => 0) s p w :=
            ⟨hp, Nat.lt_trans hwLt hi, hpLtW, Or.inr (Or.inr ⟨b, hps,
              by rw [hww]; simp [isEvWaitB], by
                dsimp only
                simp only [setRankBefore, clrRankBefore] at hpr ⊢
                omega⟩)⟩
          have hcausPI : HwCausalEq initN (fun _ => 0) s p i :=
            .step hpredPW (hwCausalEq_prog (Nat.lt_trans hwLt hi) hi (by omega) hwc)
          have hcausIdxP : HwCausalEq initN (fun _ => 0) s idx p :=
            hwCausalEq_prog hidx hp hidxLeP (hcid.trans (hwfIdx.2.symm.trans hwp.2))
          exact hnotIdx (hInv.2.1 idx i (hwCausalEq_trans hcausIdxP hcausPI) hdi))
    refine ⟨hle', mkDownClosed (fun p ⟨hp, _, hlt, hcase⟩ => ?_), hInv.2.2.1, ?_, ?_⟩
    · rcases hcase with hc | ⟨_, _, hpop, _⟩ | ⟨_, _, hwt, _⟩
      · exact hprogPred p hp hlt (hc.trans hcid)
      · rw [← hshIdx] at hpop
        cases hpop
      · rw [← hshIdx] at hwt
        cases hwt
    · intro f
      unfold donePush donePop donePushAny3
      rw [hmiss _ (by rw [← hshIdx]; rfl),
        hmiss _ (by rw [← hshIdx]; rfl), hmiss _ (by rw [← hshIdx]; rfl)]
      exact hInv.2.2.2.1 f
    · intro k hk
      rw [BitVec.getLsbD_or, evMask24_getLsbD b hbV k hk]
      by_cases hkb : k = b
      · subst hkb
        have hsetHit : doneSet s (cp.set cid (cp.get cid + 1)) k = doneSet s cp k + 1 :=
          doneCount_step_hit hidx hcid hrank _ (by rw [← hshIdx]; simp [isEvSetB])
        have hclrMiss : doneClr s (cp.set cid (cp.get cid + 1)) k = doneClr s cp k :=
          hmiss _ (by rw [← hshIdx]; rfl)
        rw [hsetHit, hclrMiss, hbV]
        simp only [decide_true, Bool.or_true, ↓reduceIte]
        exact (decide_eq_true (by omega)).symm
      · have hsetMiss : doneSet s (cp.set cid (cp.get cid + 1)) k = doneSet s cp k :=
          hmiss _ (by rw [← hshIdx]; simp [isEvSetB, beq_false_of_ne (Ne.symm hkb)])
        have hclrMiss : doneClr s (cp.set cid (cp.get cid + 1)) k = doneClr s cp k :=
          hmiss _ (by rw [← hshIdx]; rfl)
        rw [hsetMiss, hclrMiss]
        simp only [decide_eq_false hkb, Bool.or_false]
        exact hInv.2.2.2.2 k hk

private theorem planComm_step_evClr {plan : Plan} {s : SPlan} {initFifos : Vec4 L32}
    {expectedVerdict : W32} {cp : Vec4 Nat} {sh : SSt} {cid : CoreId} {idx : Nat}
    {mask : BitVec 24}
    (hidx : idx < s.length) (hcid : (s[idx]'hidx).1 = cid)
    (hrank : coreRankBefore s idx cid = cp.get cid)
    (hnotIdx : ¬ inDone s cp idx)
    (hOk : PlanOk plan s initFifos expectedVerdict)
    (hInv : PlanCommInv plan s initFifos cp sh)
    (hle' : ∀ c : CoreId, (cp.set cid (cp.get cid + 1)).get c ≤ (scsOfSPlan s c).length)
    (mkDownClosed : (∀ p, HwPred ⟨(initFifos.get 0).length, (initFifos.get 1).length,
      (initFifos.get 2).length, (initFifos.get 3).length⟩ (fun _ => 0) s p idx → inDone s cp p) →
      ∀ i j, HwCausalEq ⟨(initFifos.get 0).length, (initFifos.get 1).length,
      (initFifos.get 2).length, (initFifos.get 3).length⟩ (fun _ => 0) s i j →
        inDone s (cp.set cid (cp.get cid + 1)) j → inDone s (cp.set cid (cp.get cid + 1)) i)
    (hprogPred : ∀ p (hp : p < s.length), p < idx → (s[p]'hp).1 = cid → inDone s cp p)
    (hmiss : ∀ p, p (s[idx]'hidx) = false →
      doneCount s (cp.set cid (cp.get cid + 1)) p = doneCount s cp p)
    (hop : (plan[idx]'(hOk.1.1.symm ▸ hidx)).2 = .evClr mask) :
    PlanCommInv plan s initFifos (cp.set cid (cp.get cid + 1))
      { sh with eventBits := sh.eventBits &&& ~~~mask } := by
  rcases hOk with ⟨hM, ⟨⟨hWf, hSer⟩, ⟨_, _, hEvOrd, _⟩⟩, _, _, _, _, _, _⟩
  let initN : Vec4 Nat := ⟨(initFifos.get 0).length, (initFifos.get 1).length,
    (initFifos.get 2).length, (initFifos.get 3).length⟩
  have hshIdx := (hM.2 idx (hM.1.symm ▸ hidx)).2
  have hserIdx := hSer idx hidx
  have hwfIdx := hWf idx hidx
  rw [hop] at hshIdx
  simp only [bioOpShape] at hshIdx
  cases hbM : evBitOfMask24 mask with
  | none =>
    rw [hbM] at hshIdx
    cases hshIdx
  | some b =>
    rw [hbM] at hshIdx
    simp only [Option.map_some, Option.some.injEq] at hshIdx
    obtain ⟨hbV, rfl⟩ := evBitOfMask24_eq hbM
    rw [← hshIdx] at hserIdx
    dsimp only at hserIdx
    rcases hserIdx with ⟨hbal, w, hwLt, hwc, hww, hcrEq⟩
    have hpairIdx : s[idx]'hidx = (cid, .evClr b) := Prod.ext hcid hshIdx.symm
    rw [hpairIdx] at hwfIdx
    simp only [sEntryWf, Bool.and_eq_true, beq_iff_eq] at hwfIdx
    have hclrEq : doneClr s cp b = clrRankBefore s idx b :=
      doneCount_eq_rank_of_prefix hidx hnotIdx
        (fun i hi hci => by
          have hwi := hWf i (Nat.lt_trans hi hidx)
          have hbi : (s[i]'(Nat.lt_trans hi hidx)).2 = .evClr b := by
            cases h2 : (s[i]'(Nat.lt_trans hi hidx)).2 <;> simp [isEvClrB, h2] at hci
            subst hci
            rfl
          have hpi' : s[i]'(Nat.lt_trans hi hidx) =
              ((s[i]'(Nat.lt_trans hi hidx)).1, .evClr b) := Prod.ext rfl hbi
          rw [hpi'] at hwi
          simp only [sEntryWf, Bool.and_eq_true, beq_iff_eq] at hwi
          exact hprogPred i (Nat.lt_trans hi hidx) hi (hwi.2.symm.trans hwfIdx.2))
        (fun i hi hgt hci hdi => by
          have hwi := hWf i hi
          have hbi : (s[i]'hi).2 = .evClr b := by
            cases h2 : (s[i]'hi).2 <;> simp [isEvClrB, h2] at hci
            subst hci
            rfl
          have hpi' : s[i]'hi = ((s[i]'hi).1, .evClr b) := Prod.ext rfl hbi
          rw [hpi'] at hwi
          simp only [sEntryWf, Bool.and_eq_true, beq_iff_eq] at hwi
          exact hnotIdx (hInv.2.1 idx i
            (hwCausalEq_prog hidx hi (by omega) (hcid.trans (hwfIdx.2.symm.trans hwi.2))) hdi))
    have hsetEq : doneSet s cp b = clrRankBefore s idx b + 1 := by
      have h1 : doneSet s cp b = setRankBefore s idx b :=
        doneCount_eq_rank_of_prefix hidx hnotIdx
          (fun i hi hsi => by
            have hsw := hSer w (Nat.lt_trans hwLt hidx)
            rw [hww] at hsw
            dsimp only at hsw
            have hltW : setRankBefore s i b ≤ clrRankBefore s w b := by
              have := countP_take_lt_of_lt s (fun x => isEvSetB b x.2) hi
                (Nat.lt_trans hi hidx) hsi
              unfold setRankBefore clrRankBefore at *
              omega
            obtain ⟨p, hp, hps, hpr⟩ := exists_idx_of_rank s (fun x => isEvSetB b x.2)
              (Nat.lt_of_lt_of_le (show clrRankBefore s w b < setRankBefore s w b by omega)
                (Nat.le_trans (countP_take_mono s _ (Nat.le_of_lt (Nat.lt_trans hwLt hidx)))
                  (by rw [List.take_length]; exact Nat.le_refl _)))
            have hpLtW : p < w := by
              apply Classical.byContradiction
              intro hgeW
              have hleW : setRankBefore s w b ≤ setRankBefore s p b :=
                countP_take_mono s (fun x => isEvSetB b x.2) (by omega)
              unfold setRankBefore clrRankBefore at *
              omega
            have hwi := hWf i (Nat.lt_trans hi hidx)
            have hwp := hWf p hp
            have hbi : (s[i]'(Nat.lt_trans hi hidx)).2 = .evSet b := by
              cases h2 : (s[i]'(Nat.lt_trans hi hidx)).2 <;> simp [isEvSetB, h2] at hsi
              subst hsi
              rfl
            have hbp : (s[p]'hp).2 = .evSet b := by
              cases h2 : (s[p]'hp).2 <;> simp [isEvSetB, h2] at hps
              subst hps
              rfl
            have hpi' : s[i]'(Nat.lt_trans hi hidx) =
                ((s[i]'(Nat.lt_trans hi hidx)).1, .evSet b) := Prod.ext rfl hbi
            have hpp' : s[p]'hp = ((s[p]'hp).1, .evSet b) := Prod.ext rfl hbp
            rw [hpi'] at hwi
            rw [hpp'] at hwp
            simp only [sEntryWf, Bool.and_eq_true, beq_iff_eq] at hwi hwp
            have hiLeP : i ≤ p := by
              apply Classical.byContradiction
              intro hgtP
              have hltCnt := countP_take_lt_of_lt s (fun x => isEvSetB b x.2)
                (show p < i by omega) hp hps
              simp only [setRankBefore, clrRankBefore] at hltW hpr ⊢
              omega
            have hpredPW : HwPred initN (fun _ => 0) s p w :=
              ⟨hp, Nat.lt_trans hwLt hidx, hpLtW, Or.inr (Or.inr ⟨b, hps,
                by rw [hww]; simp [isEvWaitB], by
                  dsimp only
                  simp only [setRankBefore, clrRankBefore] at hpr ⊢
                  omega⟩)⟩
            have hdw : inDone s cp w :=
              hprogPred w (Nat.lt_trans hwLt hidx) hwLt (hwc.trans hcid)
            exact hInv.2.1 i w (hwCausalEq_trans
              (hwCausalEq_prog (Nat.lt_trans hi hidx) hp hiLeP (hwi.2.symm.trans hwp.2))
              (.step hpredPW (.refl w (Nat.lt_trans hwLt hidx)))) hdw)
          (fun i hi hgt hsi hdi => by
            obtain ⟨r, hrLt, hrc, hcr⟩ :=
              hEvOrd idx i hidx hi hgt b (by rw [← hshIdx]; simp [isEvClrB]) hsi
            exact hnotIdx (hInv.2.1 idx i
              (hwCausalEq_trans hcr (hwCausalEq_prog (Nat.lt_trans hrLt hi) hi (by omega) hrc))
              hdi))
      omega
    refine ⟨hle', mkDownClosed (fun p ⟨hp, _, hlt, hcase⟩ => ?_), hInv.2.2.1, ?_, ?_⟩
    · rcases hcase with hc | ⟨_, _, hpop, _⟩ | ⟨_, _, hwt, _⟩
      · exact hprogPred p hp hlt (hc.trans hcid)
      · rw [← hshIdx] at hpop
        cases hpop
      · rw [← hshIdx] at hwt
        cases hwt
    · intro f
      unfold donePush donePop donePushAny3
      rw [hmiss _ (by rw [← hshIdx]; rfl),
        hmiss _ (by rw [← hshIdx]; rfl), hmiss _ (by rw [← hshIdx]; rfl)]
      exact hInv.2.2.2.1 f
    · intro k hk
      rw [BitVec.getLsbD_and, BitVec.getLsbD_not, evMask24_getLsbD b hbV k hk]
      by_cases hkb : k = b
      · subst hkb
        have hclrHit : doneClr s (cp.set cid (cp.get cid + 1)) k = doneClr s cp k + 1 :=
          doneCount_step_hit hidx hcid hrank _ (by rw [← hshIdx]; simp [isEvClrB])
        have hsetMiss : doneSet s (cp.set cid (cp.get cid + 1)) k = doneSet s cp k :=
          hmiss _ (by rw [← hshIdx]; rfl)
        rw [hclrHit, hsetMiss, hbV]
        simp only [decide_true, Bool.not_true, Bool.and_false, ↓reduceIte]
        exact (decide_eq_false (by omega)).symm
      · have hclrMiss : doneClr s (cp.set cid (cp.get cid + 1)) k = doneClr s cp k :=
          hmiss _ (by rw [← hshIdx]; simp [isEvClrB, beq_false_of_ne (Ne.symm hkb)])
        have hsetMiss : doneSet s (cp.set cid (cp.get cid + 1)) k = doneSet s cp k :=
          hmiss _ (by rw [← hshIdx]; rfl)
        rw [hclrMiss, hsetMiss]
        simp only [decide_eq_false hkb, Bool.not_false, Bool.and_true, hk, decide_true]
        exact hInv.2.2.2.2 k hk

private theorem planComm_step_fifoPushAny {plan : Plan} {s : SPlan} {initFifos : Vec4 L32}
    {expectedVerdict : W32} {cp : Vec4 Nat} {sh : SSt} {cid : CoreId} {idx : Nat} {fid : FifoId}
    (hidx : idx < s.length) (hcid : (s[idx]'hidx).1 = cid)
    (hrank : coreRankBefore s idx cid = cp.get cid)
    (hnotIdx : ¬ inDone s cp idx)
    (hOk : PlanOk plan s initFifos expectedVerdict)
    (hInv : PlanCommInv plan s initFifos cp sh)
    (hle' : ∀ c : CoreId, (cp.set cid (cp.get cid + 1)).get c ≤ (scsOfSPlan s c).length)
    (mkDownClosed : (∀ p, HwPred ⟨(initFifos.get 0).length, (initFifos.get 1).length,
      (initFifos.get 2).length, (initFifos.get 3).length⟩ (fun _ => 0) s p idx → inDone s cp p) →
      ∀ i j, HwCausalEq ⟨(initFifos.get 0).length, (initFifos.get 1).length,
      (initFifos.get 2).length, (initFifos.get 3).length⟩ (fun _ => 0) s i j →
        inDone s (cp.set cid (cp.get cid + 1)) j → inDone s (cp.set cid (cp.get cid + 1)) i)
    (hprogPred : ∀ p (hp : p < s.length), p < idx → (s[p]'hp).1 = cid → inDone s cp p)
    (hAllPushesBelow : ∀ fid, isPushF fid (s[idx]'hidx).2 = true →
      ∀ i (hi : i < idx), isPushF fid (s[i]'(Nat.lt_trans hi hidx)).2 = true → inDone s cp i)
    (hNoPushesAbove : ∀ fid, isPushF fid (s[idx]'hidx).2 = true →
      ∀ i (hi : i < s.length), idx < i → isPushF fid (s[i]'hi).2 = true → ¬ inDone s cp i)
    (hmiss : ∀ p, p (s[idx]'hidx) = false →
      doneCount s (cp.set cid (cp.get cid + 1)) p = doneCount s cp p)
    (hop : (plan[idx]'(hOk.1.1.symm ▸ hidx)).2 = .fifoPushAny fid)
    (_hw : (sh.fifos.get fid).writable = true) (val : W32) :
    PlanCommInv plan s initFifos (cp.set cid (cp.get cid + 1))
      { sh with fifos := sh.fifos.set fid ((sh.fifos.get fid).push val) } := by
  rcases hOk with ⟨hM, ⟨⟨hWf, hSer⟩, ⟨_, _, _, hAnyOrd⟩⟩, _, _, _, hF3, hAny3, _⟩
  let initN : Vec4 Nat := ⟨(initFifos.get 0).length, (initFifos.get 1).length,
    (initFifos.get 2).length, (initFifos.get 3).length⟩
  have hshIdx := (hM.2 idx (hM.1.symm ▸ hidx)).2
  have hserIdx := hSer idx hidx
  have hwfIdx := hWf idx hidx
  rw [hop] at hshIdx
  simp only [bioOpShape, Option.some.injEq] at hshIdx
  rw [← hshIdx] at hserIdx
  dsimp only at hserIdx
  have hpairIdx : s[idx]'hidx = (cid, .pushAny fid) := Prod.ext hcid hshIdx.symm
  rw [hpairIdx] at hwfIdx
  simp only [sEntryWf, Bool.and_eq_true, beq_iff_eq] at hwfIdx
  have hf3 : fid = 3 := hwfIdx.2
  subst hf3
  have hpi : isPushF 3 (s[idx]'hidx).2 = true := by rw [← hshIdx]; rfl
  have hpushEq : donePush s cp 3 = pushRankBefore s idx 3 :=
    doneCount_eq_rank_of_prefix hidx hnotIdx (hAllPushesBelow 3 hpi) (hNoPushesAbove 3 hpi)
  have hA0 : donePushAny3 s cp = 0 := by
    have hle0 := doneCount_le_rank_of_none_ge (s := s) (cp := cp) (idx := idx) (Nat.le_of_lt hidx)
      (fun x => x.2 == .pushAny 3)
      (fun i hi hge hp => by
        by_cases heq : i = idx
        · subst heq
          exact hnotIdx
        · exact hNoPushesAbove 3 hpi i hi (by omega) (by
            have : (s[i]'hi).2 = .pushAny 3 := beq_iff_eq.mp hp
            rw [this]
            rfl))
    have hzero : (s.take idx).countP (fun x => x.2 == .pushAny 3) = 0 := by
      rw [List.countP_eq_zero]
      intro x hx
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
      have hjLt : j < idx := by rw [List.length_take] at hj; omega
      rw [List.getElem_take]
      simp [hserIdx.2 j hjLt]
    unfold donePushAny3
    omega
  have hNoPushAfter : ∀ i (hi : i < s.length), idx < i → isPushF 3 (s[i]'hi).2 = false := by
    intro i hi hgt
    have hsi := hSer i hi
    cases h2 : (s[i]'hi).2 with
    | push f =>
      rw [h2] at hsi
      dsimp only at hsi
      by_cases hf3' : f = 3
      · subst hf3'
        exact absurd hshIdx.symm (hsi.2 idx hgt)
      · simp [isPushF, beq_false_of_ne hf3']
    | pushAny f =>
      rw [h2] at hsi
      dsimp only at hsi
      by_cases hf3' : f = 3
      · subst hf3'
        exact absurd hshIdx.symm (hsi.2 idx hgt)
      · simp [isPushF, beq_false_of_ne hf3']
    | pop _ | evSet _ | evClr _ | evWait _ | halt => rfl
  have hNoPopAfter : ∀ i (hi : i < s.length), idx < i → isPopF 3 (s[i]'hi).2 = false := by
    intro i hi hgt
    have hsi := hSer i hi
    cases h2 : (s[i]'hi).2 with
    | pop f =>
      rw [h2] at hsi
      dsimp only at hsi
      by_cases hf3' : f = 3
      · subst hf3'
        exact absurd hshIdx.symm (hsi.2 idx hgt)
      · simp [isPopF, beq_false_of_ne hf3']
    | push _ | pushAny _ | evSet _ | evClr _ | evWait _ | halt => rfl
  have hpushTot : pushRankBefore s idx 3 + 1 = s.countP (fun x => isPushF 3 x.2) := by
    have h1 : (s.take (idx + 1)).countP (fun x => isPushF 3 x.2) = pushRankBefore s idx 3 + 1 := by
      rw [countP_take_succ s _ hidx, hpi]
      rfl
    have h2 : s.countP (fun x => isPushF 3 x.2) =
        (s.take (idx + 1)).countP (fun x => isPushF 3 x.2) := by
      rw [← countP_range_eq_countP s]
      have heq := countP_range_congr s.length
        (fun i => if hi : i < s.length then isPushF 3 (s[i]'hi).2 else false)
        (fun i => decide (i < idx + 1) &&
          if hi : i < s.length then isPushF 3 (s[i]'hi).2 else false)
        (fun i hi => by
          simp only [hi, ↓reduceDIte]
          by_cases hlt : i < idx + 1
          · simp [hlt]
          · simp [hlt, hNoPushAfter i hi (by omega)])
      rw [heq, countP_range_prefix s.length (idx + 1) (by omega)]
      exact countP_range_take_eq s (fun x => isPushF 3 x.2) (idx + 1) (by omega)
    omega
  have hpopDoneEq : donePop s cp 3 = s.countP (fun x => isPopF 3 x.2) := by
    have h1 : donePop s cp 3 = popRankBefore s idx 3 :=
      doneCount_eq_rank_of_prefix hidx hnotIdx
        (fun i hi hpop => by
          obtain ⟨r, hrLt, hrc, hcr⟩ :=
            hAnyOrd i idx (Nat.lt_trans hi hidx) hidx hi hpop hshIdx.symm
          exact hInv.2.1 i r hcr (hprogPred r (Nat.lt_trans hrLt hidx) hrLt (hrc.trans hcid)))
        (fun i hi hgt hpop => absurd hpop (by rw [hNoPopAfter i hi hgt]; decide))
    rw [h1]
    have h2 : s.countP (fun x => isPopF 3 x.2) = popRankBefore s idx 3 := by
      rw [← countP_range_eq_countP s]
      have heq := countP_range_congr s.length
        (fun i => if hi : i < s.length then isPopF 3 (s[i]'hi).2 else false)
        (fun i => decide (i < idx) &&
          if hi : i < s.length then isPopF 3 (s[i]'hi).2 else false)
        (fun i hi => by
          simp only [hi, ↓reduceDIte]
          by_cases hlt : i < idx
          · simp [hlt]
          · by_cases heqi : i = idx
            · subst heqi
              simp [hlt, ← hshIdx, isPopF]
            · simp [hlt, hNoPopAfter i hi (by omega)])
      rw [heq, countP_range_prefix s.length idx (by omega)]
      exact countP_range_take_eq s (fun x => isPopF 3 x.2) idx (by omega)
    exact h2.symm
  have hPopEqPush : donePop s cp 3 = initN.get 3 + donePush s cp 3 := by
    have hL1 := planPushVals_length_pushAny3 hM hAny3
    have hL2 := planPopVals_length hM 3
    have hL3 := congrArg List.length hF3
    rw [List.length_append] at hL3
    have hN3 : initN.get 3 = (initFifos.get 3).length := rfl
    omega
  refine ⟨hle', mkDownClosed (fun p ⟨hp, _, hlt, hcase⟩ => ?_), hInv.2.2.1, ?_, ?_⟩
  · rcases hcase with hc | ⟨_, _, hpop, _⟩ | ⟨_, _, hwt, _⟩
    · exact hprogPred p hp hlt (hc.trans hcid)
    · rw [← hshIdx] at hpop
      cases hpop
    · rw [← hshIdx] at hwt
      cases hwt
  · intro f
    have hf := hInv.2.2.2.1 f
    have hpopEq : donePop s (cp.set cid (cp.get cid + 1)) f = donePop s cp f :=
      hmiss _ (by rw [← hshIdx]; rfl)
    have haHit : donePushAny3 s (cp.set cid (cp.get cid + 1)) = 1 := by
      rw [donePushAny3, doneCount_step_hit hidx hcid hrank _ (by rw [← hshIdx]; decide)]
      unfold donePushAny3 at hA0
      omega
    by_cases hff : f = 3
    · subst hff
      have hpushHit : donePush s (cp.set cid (cp.get cid + 1)) 3 = donePush s cp 3 + 1 :=
        doneCount_step_hit hidx hcid hrank _ hpi
      rw [hpopEq, haHit, hpushHit]
      simp only [true_and, ↓reduceIte]
      have hneg3 : ¬ ((3 : FifoId) = 3 ∧ donePushAny3 s cp = 1) := by omega
      rw [ite_eq_right hneg3] at hf
      rw [Vec4.get_set_same, BioFifo.push, ite_eq_left _hw, hf.2]
      have hlen0 : (((initFifos.get 3 ++ planPushVals plan 3).take
          (initN.get 3 + donePush s cp 3)).drop (donePop s cp 3)).length = 0 := by
        rw [List.length_drop, List.length_take]
        have hminLe : min (initN.get 3 + donePush s cp 3)
            (initFifos.get 3 ++ planPushVals plan 3).length ≤ initN.get 3 + donePush s cp 3 :=
          Nat.min_le_left _ _
        dsimp only [initN] at hminLe hPopEqPush ⊢
        omega
      refine ⟨by dsimp only [initN] at hPopEqPush ⊢; omega, ?_⟩
      rw [List.length_append, hlen0]
      rfl
    · have hpushMiss : donePush s (cp.set cid (cp.get cid + 1)) f = donePush s cp f :=
        hmiss _ (by rw [← hshIdx]; simp [isPushF, beq_false_of_ne (Ne.symm hff)])
      rw [hpopEq, hpushMiss, ite_eq_right (by intro ⟨h, _⟩; exact hff h)]
      rw [ite_eq_right (by intro ⟨h, _⟩; exact hff h)] at hf
      rw [Vec4.get_set_of_ne _ (Ne.symm hff)]
      exact hf
  · intro b hb
    unfold doneSet doneClr
    rw [hmiss _ (by rw [← hshIdx]; rfl), hmiss _ (by rw [← hshIdx]; rfl)]
    exact hInv.2.2.2.2 b hb

theorem planComm_step {plan : Plan} {s : SPlan} {initFifos : Vec4 L32} {expectedVerdict : W32}
    {cp : Vec4 Nat} {sh : SSt} {cid : CoreId}
    (hk : cp.get cid < (csOfPlan plan cid).length)
    (hOk : PlanOk plan s initFifos expectedVerdict)
    (hInv : PlanCommInv plan s initFifos cp sh) :
    let cp' := cp.set cid (cp.get cid + 1)
    match (csOfPlan plan cid)[cp.get cid]'hk with
    | .pure | .readClk | .halt => PlanCommInv plan s initFifos cp' sh
    | .fifoPush fid val =>
      (sh.fifos.get fid).writable = true →
      PlanCommInv plan s initFifos cp'
        { sh with fifos := sh.fifos.set fid ((sh.fifos.get fid).push val) }
    | .fifoPushAny fid =>
      (sh.fifos.get fid).writable = true →
      ∀ val, PlanCommInv plan s initFifos cp'
        { sh with fifos := sh.fifos.set fid ((sh.fifos.get fid).push val) }
    | .fifoPop fid val =>
      (sh.fifos.get fid).readable = true →
      (∃ rest, (sh.fifos.get fid).entries = val :: rest) ∧
      PlanCommInv plan s initFifos cp'
        { sh with fifos := sh.fifos.set fid (sh.fifos.get fid).pop.2 }
    | .evSet mask => PlanCommInv plan s initFifos cp' { sh with eventBits := sh.eventBits ||| mask }
    | .evClr mask => PlanCommInv plan s initFifos cp' { sh with eventBits :=
        sh.eventBits &&& ~~~mask }
    | .evWait mask => (mask &&& sh.aggregatedEvents) ≠ 0#32 → PlanCommInv plan s initFifos cp' sh :=
        by
  intro cp'
  dsimp only [cp']
  have hOk' := hOk
  rcases hOk with ⟨hM, ⟨⟨hWf, hSer⟩, ⟨hPushOrd, hPopOrd, hEvOrd, hAnyOrd⟩⟩,
    hF0, hF1, hF2, hF3, hAny3, hNoAny⟩
  let initN : Vec4 Nat := ⟨(initFifos.get 0).length, (initFifos.get 1).length,
    (initFifos.get 2).length, (initFifos.get 3).length⟩
  have hkS : cp.get cid < s.countP (fun x => x.1 == cid) := by
    rw [← scsOfSPlan_length s cid, ← csOfPlan_length hM cid]; exact hk
  obtain ⟨idx, hidx, hcidB, hrank⟩ := exists_idx_of_rank s (fun x => x.1 == cid) hkS
  have hcid : (s[idx]'hidx).1 = cid := beq_iff_eq.mp hcidB
  have hnotIdx : ¬ inDone s cp idx := fun ⟨_, hr⟩ =>
    by unfold coreRankBefore at hr; rw [hcid, hrank] at hr; omega
  obtain ⟨hk0, hopEq0⟩ := csOfPlan_getElem_of_idx hM hidx hcid
  have hgetEq : (csOfPlan plan cid)[cp.get cid]'hk = (plan[idx]'(hM.1.symm ▸ hidx)).2 := by
    have hge : ∀ (a b : Nat) (ha : a < (csOfPlan plan cid).length)
        (hb : b < (csOfPlan plan cid).length), a = b →
        (csOfPlan plan cid)[a]'ha = (csOfPlan plan cid)[b]'hb := fun _ _ _ _ h => by subst h; rfl
    exact (hge _ _ hk hk0 hrank.symm).trans hopEq0
  rw [hgetEq]
  have hshIdx := (hM.2 idx (hM.1.symm ▸ hidx)).2
  have hserIdx := hSer idx hidx
  have hwfIdx := hWf idx hidx
  have hle' : ∀ c : CoreId, (cp.set cid (cp.get cid + 1)).get c ≤ (scsOfSPlan s c).length :=
    fun c => by
    by_cases hc : c = cid
    · subst hc; rw [Vec4.get_set_same, scsOfSPlan_length]; omega
    · rw [Vec4.get_set_of_ne _ (Ne.symm hc)]; exact hInv.1 c
  have mkDownClosed : (∀ p, HwPred initN (fun _ => 0) s p idx → inDone s cp p) →
      ∀ i j, HwCausalEq initN (fun _ => 0) s i j →
        inDone s (cp.set cid (cp.get cid + 1)) j → inDone s (cp.set cid (cp.get cid + 1)) i := by
    intro hpred i j hij hdj
    rw [inDone_step_iff hidx hcid hrank] at hdj ⊢
    rcases hdj with hdj | hjEq
    · exact Or.inl (hInv.2.1 i j hij hdj)
    · have hstep1 : ∀ a b, HwCausalEq initN (fun _ => 0) s a b → b = idx →
          a = idx ∨ inDone s cp a := by
        intro a b hab
        induction hab with
        | refl _ _ => intro heq; exact Or.inl heq
        | step hp1 hrest1 ih =>
          intro heq
          rcases ih heq with hEq | hdone
          · rw [hEq] at hp1; exact Or.inr (hpred _ hp1)
          · exact Or.inr (hInv.2.1 _ _ (.step hp1 (.refl _ hp1.2.1)) hdone)
      rcases hstep1 _ _ hij hjEq with rfl | hd
      · exact Or.inr rfl
      · exact Or.inl hd
  have hprogPred : ∀ p (hp : p < s.length), p < idx → (s[p]'hp).1 = cid → inDone s cp p := by
    intro p hp hlt hcp
    refine ⟨hp, ?_⟩; rw [hcp, ← hrank]
    exact countP_take_lt_of_lt s (fun x => x.1 == cid) hlt hp (by simp [hcp])
  have hAllPushesBelow : ∀ fid, isPushF fid (s[idx]'hidx).2 = true →
      ∀ i (hi : i < idx), isPushF fid (s[i]'(Nat.lt_trans hi hidx)).2 = true → inDone s cp i := by
    intro fid hpi i hi hpii
    obtain ⟨r, hrLt, hrc, hcr⟩ := hPushOrd i idx (Nat.lt_trans hi hidx) hidx hi fid hpii hpi
    exact hInv.2.1 i r hcr (hprogPred r (Nat.lt_trans hrLt hidx) hrLt (hrc.trans hcid))
  have hNoPushesAbove : ∀ fid, isPushF fid (s[idx]'hidx).2 = true →
      ∀ i (hi : i < s.length), idx < i → isPushF fid (s[i]'hi).2 = true → ¬ inDone s cp i := by
    intro fid hpi i hi hgt hpii hdi
    obtain ⟨r, hrLt, hrc, hcr⟩ := hPushOrd idx i hidx hi hgt fid hpi hpii
    exact hnotIdx (hInv.2.1 idx i (hwCausalEq_trans hcr (hwCausalEq_prog (Nat.lt_trans hrLt hi) hi
      (by omega) hrc)) hdi)
  have hAllPopsBelow : ∀ fid, isPopF fid (s[idx]'hidx).2 = true →
      ∀ i (hi : i < idx), isPopF fid (s[i]'(Nat.lt_trans hi hidx)).2 = true → inDone s cp i := by
    intro fid hpi i hi hpii
    obtain ⟨r, hrLt, hrc, hcr⟩ := hPopOrd i idx (Nat.lt_trans hi hidx) hidx hi fid hpii hpi
    exact hInv.2.1 i r hcr (hprogPred r (Nat.lt_trans hrLt hidx) hrLt (hrc.trans hcid))
  have hNoPopsAbove : ∀ fid, isPopF fid (s[idx]'hidx).2 = true →
      ∀ i (hi : i < s.length), idx < i → isPopF fid (s[i]'hi).2 = true → ¬ inDone s cp i := by
    intro fid hpi i hi hgt hpii hdi
    obtain ⟨r, hrLt, hrc, hcr⟩ := hPopOrd idx i hidx hi hgt fid hpi hpii
    exact hnotIdx (hInv.2.1 idx i (hwCausalEq_trans hcr (hwCausalEq_prog (Nat.lt_trans hrLt hi) hi
      (by omega) hrc)) hdi)
  have hmiss : ∀ p, p (s[idx]'hidx) = false →
      doneCount s (cp.set cid (cp.get cid + 1)) p = doneCount s cp p :=
    doneCount_step_miss hidx hcid hrank
  cases hop : (plan[idx]'(hM.1.symm ▸ hidx)).2 with
  | pure | readClk => rw [hop] at hshIdx; cases hshIdx
  | halt =>
    rw [hop] at hshIdx; simp only [bioOpShape, Option.some.injEq] at hshIdx
    refine ⟨hle', mkDownClosed (fun p ⟨hp, _, hlt, hcase⟩ => ?_), hInv.2.2.1, ?_, ?_⟩
    · rcases hcase with hc | ⟨_, _, hpop, _⟩ | ⟨_, _, hwt, _⟩
      · exact hprogPred p hp hlt (hc.trans hcid)
      · rw [← hshIdx] at hpop; cases hpop
      · rw [← hshIdx] at hwt; cases hwt
    · intro fid
      unfold donePush donePop donePushAny3
      rw [hmiss _ (by rw [← hshIdx]; rfl),
        hmiss _ (by rw [← hshIdx]; rfl), hmiss _ (by rw [← hshIdx]; decide)]
      exact hInv.2.2.2.1 fid
    · intro b hb
      unfold doneSet doneClr
      rw [hmiss _ (by rw [← hshIdx]; rfl), hmiss _ (by rw [← hshIdx]; rfl)]
      exact hInv.2.2.2.2 b hb
  | fifoPush fid val =>
    intro _hw
    rw [hop] at hshIdx; simp only [bioOpShape, Option.some.injEq] at hshIdx
    rw [← hshIdx] at hserIdx; dsimp only at hserIdx
    have hpi : isPushF fid (s[idx]'hidx).2 = true := by rw [← hshIdx]; simp [isPushF]
    have hpushEq : donePush s cp fid = pushRankBefore s idx fid :=
      doneCount_eq_rank_of_prefix hidx hnotIdx (hAllPushesBelow fid hpi) (hNoPushesAbove fid hpi)
    have hnoAny3 : ¬ (fid = 3 ∧ donePushAny3 s cp = 1) := by
      rintro ⟨rfl, ha1⟩
      have hle0 := doneCount_le_rank_of_none_ge (s := s) (cp := cp) (idx := idx) (Nat.le_of_lt hidx)
        (fun x => x.2 == .pushAny 3)
        (fun i hi hge hp => by
          by_cases heq : i = idx
          · subst heq; exact hnotIdx
          · exact hNoPushesAbove 3 hpi i hi (by omega) (by
              have : (s[i]'hi).2 = .pushAny 3 := beq_iff_eq.mp hp; rw [this]; rfl))
      have hzero : (s.take idx).countP (fun x => x.2 == .pushAny 3) = 0 := by
        rw [List.countP_eq_zero]; intro x hx
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
        have hjLt : j < idx := by rw [List.length_take] at hj; omega
        rw [List.getElem_take]; simp [hserIdx.2 j hjLt]
      unfold donePushAny3 at ha1; omega
    refine ⟨hle', mkDownClosed (fun p ⟨hp, _, hlt, hcase⟩ => ?_), hInv.2.2.1, ?_, ?_⟩
    · rcases hcase with hc | ⟨_, _, hpop, _⟩ | ⟨_, _, hwt, _⟩
      · exact hprogPred p hp hlt (hc.trans hcid)
      · rw [← hshIdx] at hpop; cases hpop
      · rw [← hshIdx] at hwt; cases hwt
    · intro f
      have hf := hInv.2.2.2.1 f
      have haEq : donePushAny3 s (cp.set cid (cp.get cid + 1)) = donePushAny3 s cp :=
        hmiss _ (by rw [← hshIdx]; rfl)
      have hpopEq : donePop s (cp.set cid (cp.get cid + 1)) f = donePop s cp f :=
        hmiss _ (by rw [← hshIdx]; rfl)
      by_cases hff : f = fid
      · subst hff
        have hpushHit : donePush s (cp.set cid (cp.get cid + 1)) f = donePush s cp f + 1 :=
          doneCount_step_hit hidx hcid hrank _ hpi
        dsimp only
        rw [haEq, hpopEq, hpushHit, ite_eq_right hnoAny3]
        dsimp only at hf; rw [ite_eq_right hnoAny3] at hf
        rw [Vec4.get_set_same, BioFifo.push, ite_eq_left _hw, hf.2]
        obtain ⟨hvk, hvEq⟩ := planPushVals_getElem_of_idx hM hidx hop hserIdx.2
        have hltL : initN.get f + donePush s cp f <
            (initFifos.get f ++ planPushVals plan f).length := by
          rw [List.length_append, vec4_initN_get, hpushEq]; omega
        have hgetL : (initFifos.get f ++ planPushVals plan f)[initN.get f + donePush s cp f]'hltL =
          val := by
          rw [List.getElem_append_right (by rw [vec4_initN_get]; omega)]
          have hsub : initN.get f + donePush s cp f - (initFifos.get f).length =
              pushRankBefore s idx f := by rw [vec4_initN_get]; omega
          simpa [hsub] using hvEq
        refine ⟨by omega, ?_⟩
        rw [show initN.get f + (donePush s cp f + 1) = (initN.get f + donePush s cp f) + 1 by omega,
          list_take_succ_drop _ hf.1 hltL, hgetL]
      · have hpushMiss : donePush s (cp.set cid (cp.get cid + 1)) f = donePush s cp f :=
          hmiss _ (by rw [← hshIdx]; simp [isPushF, beq_false_of_ne (Ne.symm hff)])
        rw [haEq, hpopEq, hpushMiss]
        by_cases hA : f = 3 ∧ donePushAny3 s cp = 1
        · rw [ite_eq_left hA] at hf ⊢; rcases hA with ⟨rfl, _⟩
          rw [Vec4.get_set_of_ne _ (Ne.symm hff)]; exact hf
        · rw [ite_eq_right hA] at hf ⊢; rw [Vec4.get_set_of_ne _ (Ne.symm hff)]; exact hf
    · intro b hb
      unfold doneSet doneClr
      rw [hmiss _ (by rw [← hshIdx]; rfl), hmiss _ (by rw [← hshIdx]; rfl)]
      exact hInv.2.2.2.2 b hb
  | fifoPushAny fid =>
    exact planComm_step_fifoPushAny hidx hcid hrank hnotIdx hOk'
      hInv hle' mkDownClosed hprogPred hAllPushesBelow hNoPushesAbove hmiss hop
  | fifoPop fid val =>
    intro hread
    rw [hop] at hshIdx; simp only [bioOpShape, Option.some.injEq] at hshIdx
    rw [← hshIdx] at hserIdx; dsimp only at hserIdx
    have hpi : isPopF fid (s[idx]'hidx).2 = true := by rw [← hshIdx]; simp [isPopF]
    have hpopEq : donePop s cp fid = popRankBefore s idx fid :=
      doneCount_eq_rank_of_prefix hidx hnotIdx (hAllPopsBelow fid hpi) (hNoPopsAbove fid hpi)
    have hnoAny3 : ¬ (fid = 3 ∧ donePushAny3 s cp = 1) := by
      rintro ⟨rfl, ha1⟩
      have hle0 := doneCount_le_rank_of_none_ge (s := s) (cp := cp) (idx := idx) (Nat.le_of_lt hidx)
        (fun x => x.2 == .pushAny 3)
        (fun i hi hge hp => by
          by_cases heq : i = idx
          · subst heq; exact hnotIdx
          · intro hdi
            have haEq : (s[i]'hi).2 = .pushAny 3 := beq_iff_eq.mp hp
            obtain ⟨r, hrLt, hrc, hcr⟩ := hAnyOrd idx i hidx hi (by omega) hpi haEq
            exact hnotIdx (hInv.2.1 idx i (hwCausalEq_trans hcr (hwCausalEq_prog (Nat.lt_trans hrLt
              hi) hi (by omega) hrc)) hdi))
      have hzero : (s.take idx).countP (fun x => x.2 == .pushAny 3) = 0 := by
        rw [List.countP_eq_zero]; intro x hx
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
        have hjLt : j < idx := by rw [List.length_take] at hj; omega
        rw [List.getElem_take]; simp [hserIdx.2 j hjLt]
      unfold donePushAny3 at ha1; omega
    have hf := hInv.2.2.2.1 fid
    rw [ite_eq_right hnoAny3] at hf
    have hreadPos : 0 < (sh.fifos.get fid).entries.length := by
      cases hE : (sh.fifos.get fid).entries with
      | nil => simp [BioFifo.readable, hE] at hread
      | cons _ _ => exact Nat.zero_lt_succ _
    have hlenPos : 0 < (((initFifos.get fid ++ planPushVals plan fid).take
        (initN.get fid + donePush s cp fid)).drop (donePop s cp fid)).length := by
      rw [← hf.2]; exact hreadPos
    have hpopLtPush : donePop s cp fid < initN.get fid + donePush s cp fid := by
      rw [List.length_drop, List.length_take] at hlenPos; omega
    have hlenPush : initN.get fid + donePush s cp fid ≤
        (initFifos.get fid ++ planPushVals plan fid).length := by
      rw [List.length_append, vec4_initN_get]
      have := donePush_le_planPushVals hM hAny3 hNoAny fid hnoAny3; omega
    obtain ⟨hvk, hvEq⟩ := planPopVals_getElem_of_idx hM hidx hop
    have hheadVal : (initFifos.get fid ++ planPushVals plan fid)[donePop s cp fid]'(by omega) =
      val := by
      have hStream : ∀ k (hk1 : k < (planPopVals plan fid).length)
          (hk2 : k < (initFifos.get fid ++ planPushVals plan fid).length),
          (initFifos.get fid ++ planPushVals plan fid)[k]'hk2 = (planPopVals plan fid)[k]'hk1 := by
        intro k hk1 hk2
        rcases fid with ⟨n, hn⟩
        match n, hn with
        | 0, _ => simp only [show (⟨0, _⟩ : FifoId) = 0 from rfl] at hk1 hk2 ⊢; simp [hF0]
        | 1, _ => simp only [show (⟨1, _⟩ : FifoId) = 1 from rfl] at hk1 hk2 ⊢; simp [hF1]
        | 2, _ =>
          simp only [show (⟨2, _⟩ : FifoId) = 2 from rfl] at hk1 hk2 ⊢
          simp only [hF2, List.getElem_append_left hk1]
        | 3, _ => simp only [show (⟨3, _⟩ : FifoId) = 3 from rfl] at hk1 hk2 ⊢; simp [hF3]
      rw [hStream (donePop s cp fid) (hpopEq ▸ hvk) (by omega)]
      simpa [hpopEq] using hvEq
    have hentCons : (sh.fifos.get fid).entries =
        val :: ((initFifos.get fid ++ planPushVals plan fid).take
          (initN.get fid + donePush s cp fid)).drop (donePop s cp fid + 1) := by
      rw [hf.2, list_take_drop_succ _ hpopLtPush hlenPush, hheadVal]
    refine ⟨⟨_, hentCons⟩, hle', mkDownClosed (fun p ⟨hp, _, hlt, hcase⟩ => ?_), hInv.2.2.1, ?_, ?_⟩
    · rcases hcase with hc | ⟨f', hpPush, hpPop, hrankMatch⟩ | ⟨_, _, hwt, _⟩
      · exact hprogPred p hp hlt (hc.trans hcid)
      · have hfEq : f' = fid := by
          rw [← hshIdx] at hpPop; simp only [isPopF, beq_iff_eq] at hpPop; exact hpPop.symm
        subst hfEq
        apply Classical.byContradiction
        intro hnotP
        have hleP : donePush s cp f' ≤ pushRankBefore s p f' :=
          doneCount_le_rank_of_none_ge (Nat.le_of_lt hp) (fun x => isPushF f' x.2)
            (fun i hi hge hpi' hdi => by
              by_cases heq : i = p
              · subst heq; exact hnotP hdi
              · obtain ⟨r, hrLt, hrc, hcr⟩ := hPushOrd p i hp hi (by omega) f' hpPush hpi'
                exact hnotP (hInv.2.1 p i (hwCausalEq_trans hcr (hwCausalEq_prog (Nat.lt_trans hrLt
                  hi) hi (by omega) hrc)) hdi))
        rw [← hpopEq] at hrankMatch
        omega
      · rw [← hshIdx] at hwt; cases hwt
    · intro f
      have hf' := hInv.2.2.2.1 f
      have haEq : donePushAny3 s (cp.set cid (cp.get cid + 1)) = donePushAny3 s cp :=
        hmiss _ (by rw [← hshIdx]; rfl)
      have hpushEq : donePush s (cp.set cid (cp.get cid + 1)) f = donePush s cp f :=
        hmiss _ (by rw [← hshIdx]; rfl)
      by_cases hff : f = fid
      · subst hff
        have hpopHit : donePop s (cp.set cid (cp.get cid + 1)) f = donePop s cp f + 1 :=
          doneCount_step_hit hidx hcid hrank _ hpi
        rw [haEq, hpushEq, hpopHit, ite_eq_right hnoAny3, Vec4.get_set_same]
        unfold BioFifo.pop; rw [hentCons]
        refine ⟨by dsimp only [initN] at hpopLtPush ⊢; omega, rfl⟩
      · have hpopMiss : donePop s (cp.set cid (cp.get cid + 1)) f = donePop s cp f :=
          hmiss _ (by rw [← hshIdx]; simp [isPopF, beq_false_of_ne (Ne.symm hff)])
        rw [haEq, hpushEq, hpopMiss]
        by_cases hA : f = 3 ∧ donePushAny3 s cp = 1
        · rw [ite_eq_left hA] at hf' ⊢; rcases hA with ⟨rfl, _⟩
          rw [Vec4.get_set_of_ne _ (Ne.symm hff)]; exact hf'
        · rw [ite_eq_right hA] at hf' ⊢; rw [Vec4.get_set_of_ne _ (Ne.symm hff)]; exact hf'
    · intro b hb
      unfold doneSet doneClr
      rw [hmiss _ (by rw [← hshIdx]; rfl), hmiss _ (by rw [← hshIdx]; rfl)]
      exact hInv.2.2.2.2 b hb
  | evSet mask =>
    exact planComm_step_evSet hidx hcid hrank hnotIdx hOk' hInv hle'
      mkDownClosed hprogPred hmiss hop
  | evClr mask =>
    exact planComm_step_evClr hidx hcid hrank hnotIdx hOk' hInv hle'
      mkDownClosed hprogPred hmiss hop
  | evWait mask =>
    intro hunb
    rw [hop] at hshIdx; simp only [bioOpShape] at hshIdx
    cases hbM : evBitOfMask32 mask with
    | none => rw [hbM] at hshIdx; cases hshIdx
    | some b =>
      rw [hbM] at hshIdx; simp only [Option.map_some, Option.some.injEq] at hshIdx
      obtain ⟨hbV, rfl⟩ := evBitOfMask32_eq hbM
      rw [← hshIdx] at hserIdx; dsimp only at hserIdx
      have hpairIdx : s[idx]'hidx = (cid, .evWait b) := Prod.ext hcid hshIdx.symm
      rw [hpairIdx] at hwfIdx
      simp only [sEntryWf, Bool.and_eq_true, beq_iff_eq] at hwfIdx
      have hlt24 : b < 24 := by have := of_decide_eq_true hbV; omega
      have hagg : sh.aggregatedEvents = sh.eventBits.zeroExtend 32 :=
        aggregatedEvents_default_fifo sh hInv.2.2.1
      rw [hagg] at hunb
      have hbitT : sh.eventBits.getLsbD b = true :=
        (evMask32_and_zeroExtend_ne_zero sh.eventBits b hbV).mp hunb
      have hbitInv := hInv.2.2.2.2 b hlt24
      rw [hbitT, hbV, ite_eq_left rfl] at hbitInv
      have hclrLtSet : doneClr s cp b < doneSet s cp b := of_decide_eq_true hbitInv.symm
      have hclrEq : doneClr s cp b = clrRankBefore s idx b :=
        doneCount_eq_rank_of_prefix hidx hnotIdx
          (fun i hi hci => by
            have hwi := hWf i (Nat.lt_trans hi hidx)
            have hbi : (s[i]'(Nat.lt_trans hi hidx)).2 = .evClr b := by
              cases h2 : (s[i]'(Nat.lt_trans hi hidx)).2 <;> simp [isEvClrB,
                h2] at hci; subst hci; rfl
            have hpi' : s[i]'(Nat.lt_trans hi hidx) = ((s[i]'(Nat.lt_trans hi hidx)).1, .evClr b) :=
              Prod.ext rfl hbi
            rw [hpi'] at hwi; simp only [sEntryWf, Bool.and_eq_true, beq_iff_eq] at hwi
            exact hprogPred i (Nat.lt_trans hi hidx) hi (hwi.2.symm.trans hwfIdx.2))
          (fun i hi hgt hci hdi => by
            have hwi := hWf i hi
            have hbi : (s[i]'hi).2 = .evClr b := by
              cases h2 : (s[i]'hi).2 <;> simp [isEvClrB, h2] at hci; subst hci; rfl
            have hpi' : s[i]'hi = ((s[i]'hi).1, .evClr b) := Prod.ext rfl hbi
            rw [hpi'] at hwi; simp only [sEntryWf, Bool.and_eq_true, beq_iff_eq] at hwi
            exact hnotIdx (hInv.2.1 idx i (hwCausalEq_prog hidx hi (by omega) (hcid.trans
              (hwfIdx.2.symm.trans hwi.2))) hdi))
      refine ⟨hle', mkDownClosed (fun p ⟨hp, _, hlt, hcase⟩ => ?_), hInv.2.2.1, ?_, ?_⟩
      · rcases hcase with hc | ⟨_, _, hpop, _⟩ | ⟨b', hpSet, hpWait, hrankMatch⟩
        · exact hprogPred p hp hlt (hc.trans hcid)
        · rw [← hshIdx] at hpop; cases hpop
        · have hbEq : b' = b := by
            rw [← hshIdx] at hpWait; simp only [isEvWaitB, beq_iff_eq] at hpWait; exact hpWait.symm
          rcases hbEq with rfl
          apply Classical.byContradiction
          intro hnotP
          have hleS : doneSet s cp b' ≤ setRankBefore s p b' :=
            doneCount_le_rank_of_none_ge (Nat.le_of_lt hp) (fun x => isEvSetB b' x.2)
              (fun i hi hge hsi hdi => by
                have hwp := hWf p hp; have hwi := hWf i hi
                have hbp : (s[p]'hp).2 = .evSet b' := by
                  cases h2 : (s[p]'hp).2 <;> simp [isEvSetB, h2] at hpSet; subst hpSet; rfl
                have hbi : (s[i]'hi).2 = .evSet b' := by
                  cases h2 : (s[i]'hi).2 <;> simp [isEvSetB, h2] at hsi; subst hsi; rfl
                have hpp' : s[p]'hp = ((s[p]'hp).1, .evSet b') := Prod.ext rfl hbp
                have hpi' : s[i]'hi = ((s[i]'hi).1, .evSet b') := Prod.ext rfl hbi
                rw [hpp'] at hwp; rw [hpi'] at hwi
                simp only [sEntryWf, Bool.and_eq_true, beq_iff_eq] at hwp hwi
                exact hnotP (hInv.2.1 p i (hwCausalEq_prog hp hi hge (hwp.2.symm.trans hwi.2)) hdi))
          omega
      · intro f
        unfold donePush donePop donePushAny3
        rw [hmiss _ (by rw [← hshIdx]; rfl),
          hmiss _ (by rw [← hshIdx]; rfl), hmiss _ (by rw [← hshIdx]; rfl)]
        exact hInv.2.2.2.1 f
      · intro k hk
        unfold doneSet doneClr
        rw [hmiss _ (by rw [← hshIdx]; rfl), hmiss _ (by rw [← hshIdx]; rfl)]
        exact hInv.2.2.2.2 k hk

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio
