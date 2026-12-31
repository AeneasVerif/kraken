/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency.Bao1xHardwareBridge

/-! 8-bit half-duplex open-drain `BIO-Bus8` (`t6_biobus8`) safety, liveness, and arbitration. -/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency

open Kraken

@[expose] public section

/-! ## Open-Drain Wired-AND Physics & `SharedEnv` -/

def wireAndUio (a b : BitVec 8) : BitVec 8 :=
  ~~~(a ||| b)

def wireAndBclk (a b : Bool) : Bool :=
  a && b

theorem wireAndUio_sender_only_A (b) : wireAndUio (~~~b) 0#8 = b := by
  simp [wireAndUio]

theorem wireAndUio_sender_only_B (b) : wireAndUio 0#8 (~~~b) = b := by
  simp [wireAndUio]

theorem wireAndBclk_stretched (b) : wireAndBclk b false = false :=
  Bool.and_false b

inductive BioBus8Req where
  | setDir (d : BitVec 8)
  | setBclk (hi : Bool)
  | readUio | waitBclkRise | waitBclkFall

abbrev BioBus8Req.Reply : BioBus8Req → Type
  | .readUio => BitVec 8
  | _ => Unit

structure OpenDrainWire where
  dirA : BitVec 8
  dirB : BitVec 8
  bclkA : Bool
  bclkB : Bool
  deriving DecidableEq

def bioBus8ChipAEnv (perm : BioBus8Req → OpenDrainWire → Prop) :
    SharedEnv BioBus8Req BioBus8Req.Reply where
  State := OpenDrainWire
  ok := perm
  enabled r w := match r with
    | .waitBclkRise => wireAndBclk w.bclkA w.bclkB = true
    | .waitBclkFall => wireAndBclk w.bclkA w.bclkB = false
    | _ => True
  step r w v w' := match r, v with
    | .setDir d, _ => w' = { w with dirA := d }
    | .setBclk b, _ => w' = { w with bclkA := b }
    | .readUio, v => v = wireAndUio w.dirA w.dirB ∧ w' = w
    | .waitBclkRise, _ => wireAndBclk w.bclkA w.bclkB = true ∧ w' = w
    | .waitBclkFall, _ => wireAndBclk w.bclkA w.bclkB = false ∧ w' = w
  interferes w w' := w'.dirA = w.dirA ∧ w'.bclkA = w.bclkA
  interferes_refl _ := ⟨rfl, rfl⟩
  interferes_trans _ _ _ h1 h2 := ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩
  step_nonempty := by
    intro r _ _ _
    cases r <;> simp_all

theorem biobus8_waitBclkRise_not_vacuous (w : OpenDrainWire) (hb : w.bclkA = true) :
    let e := bioBus8ChipAEnv (fun _ _ => True)
    ¬ (e.ok .waitBclkRise w ∧
       ∀ x, e.interferes w x →
         e.ok .waitBclkRise x ∧
         (e.enabled .waitBclkRise x →
           ∀ u y, e.step .waitBclkRise x u y → False)) := fun ⟨_, h⟩ =>
  let he := (Bool.and_true w.bclkA).trans hb
  (h { w with bclkB := true } ⟨rfl, rfl⟩).2 he () _ ⟨he, rfl⟩

/-! ## Half-Duplex 4-Phase Burst & Turnaround -/

inductive Bus8Actor where | chipA | chipB deriving DecidableEq
inductive Bus8Port where | uioBus | bclkA | bclkB deriving DecidableEq
inductive HalfDuplexDir where | aToB | turnaround | bToA | done deriving DecidableEq

structure HalfDuplexSys where
  dir : HalfDuplexDir
  sub : Nat
  idx : Nat
  wire : OpenDrainWire
  rxB : List (BitVec 8)
  rxA : List (BitVec 8)
  faulted : Bool

inductive HalfDuplexAct where
  | aDriveByte | bStretchSample | aReleaseBclk | bReleaseStretch | aReleaseUio
  | barrierTurnaround
  | bDriveByte | aStretchSample | bReleaseBclk | aReleaseStretch | bReleaseUio
  | finishAll
  deriving DecidableEq

def HalfDuplexAct.who : HalfDuplexAct → Bus8Actor
  | .bStretchSample | .bReleaseStretch | .bDriveByte | .bReleaseBclk | .bReleaseUio => .chipB
  | _ => .chipA

def HalfDuplexAct.uses : HalfDuplexAct → Bus8Port → Prop
  | .aDriveByte, .uioBus | .aReleaseUio, .uioBus
  | .bDriveByte, .uioBus | .bReleaseUio, .uioBus
  | .aDriveByte, .bclkA | .aReleaseBclk, .bclkA
  | .aStretchSample, .bclkA | .aReleaseStretch, .bclkA
  | .bDriveByte, .bclkB | .bReleaseBclk, .bclkB
  | .bStretchSample, .bclkB | .bReleaseStretch, .bclkB => True
  | _, _ => False

def halfDuplexOwner (s : HalfDuplexSys) : Bus8Port → Option Bus8Actor
  | .uioBus => match s.dir with | .aToB => some .chipA | .bToA => some .chipB | _ => none
  | .bclkA => some .chipA
  | .bclkB => some .chipB

section
variable (a b : List (BitVec 8))

inductive HalfDuplexStep : HalfDuplexSys → List HalfDuplexAct → HalfDuplexSys → Prop where
  | stutter {s} : HalfDuplexStep s [] s
  | aDriveByte {s} : s.dir = .aToB → s.sub = 0 → (h : s.idx < a.length) → s.faulted = false →
      HalfDuplexStep s [.aDriveByte]
        { s with sub := 1, wire := { s.wire with dirA := ~~~(a[s.idx]'h), bclkA := false } }
  | bStretchSample {s} : s.dir = .aToB → s.sub = 1 →
      wireAndBclk s.wire.bclkA s.wire.bclkB = false → s.faulted = false →
      HalfDuplexStep s [.bStretchSample]
        { s with sub := 2, wire := { s.wire with bclkB := false },
                 rxB := s.rxB ++ [wireAndUio s.wire.dirA s.wire.dirB] }
  | aReleaseBclk {s} : s.dir = .aToB → s.sub = 2 → s.faulted = false →
      HalfDuplexStep s [.aReleaseBclk] { s with sub := 3, wire := { s.wire with bclkA := true } }
  | bReleaseStretch {s} : s.dir = .aToB → s.sub = 3 → s.faulted = false →
      HalfDuplexStep s [.bReleaseStretch]
        { s with sub := 4, wire := { s.wire with bclkB := true } }
  | aReleaseUio {s} : s.dir = .aToB → s.sub = 4 →
      wireAndBclk s.wire.bclkA s.wire.bclkB = true → s.faulted = false →
      HalfDuplexStep s [.aReleaseUio]
        (let t := { s with sub := 0, wire := { s.wire with dirA := 0#8 } }
         if s.idx + 1 < a.length then { t with idx := s.idx + 1 }
         else { t with dir := .turnaround, idx := 0 })
  | barrierTurnaround {s} : s.dir = .turnaround → s.faulted = false →
      HalfDuplexStep s [.barrierTurnaround]
        (if 0 < b.length then { s with dir := .bToA, sub := 0, idx := 0 }
         else { s with dir := .done, sub := 0, idx := 0 })
  | bDriveByte {s} : s.dir = .bToA → s.sub = 0 → (h : s.idx < b.length) → s.faulted = false →
      HalfDuplexStep s [.bDriveByte]
        { s with sub := 1, wire := { s.wire with dirB := ~~~(b[s.idx]'h), bclkB := false } }
  | aStretchSample {s} : s.dir = .bToA → s.sub = 1 →
      wireAndBclk s.wire.bclkA s.wire.bclkB = false → s.faulted = false →
      HalfDuplexStep s [.aStretchSample]
        { s with sub := 2, wire := { s.wire with bclkA := false },
                 rxA := s.rxA ++ [wireAndUio s.wire.dirA s.wire.dirB] }
  | bReleaseBclk {s} : s.dir = .bToA → s.sub = 2 → s.faulted = false →
      HalfDuplexStep s [.bReleaseBclk] { s with sub := 3, wire := { s.wire with bclkB := true } }
  | aReleaseStretch {s} : s.dir = .bToA → s.sub = 3 → s.faulted = false →
      HalfDuplexStep s [.aReleaseStretch]
        { s with sub := 4, wire := { s.wire with bclkA := true } }
  | bReleaseUio {s} : s.dir = .bToA → s.sub = 4 →
      wireAndBclk s.wire.bclkA s.wire.bclkB = true → s.faulted = false →
      HalfDuplexStep s [.bReleaseUio]
        (let t := { s with sub := 0, wire := { s.wire with dirB := 0#8 } }
         if s.idx + 1 < b.length then { t with idx := s.idx + 1 }
         else { t with dir := .done, idx := 0 })

def halfDuplexInit : HalfDuplexSys :=
  { dir := if 0 < a.length then .aToB else .turnaround
    sub := 0, idx := 0
    wire := { dirA := 0#8, dirB := 0#8, bclkA := true, bclkB := true }
    rxB := [], rxA := [], faulted := false }

def HalfDuplexInv (s : HalfDuplexSys) : Prop :=
  let w := s.wire
  let idle := s.sub = 0 ∧ s.idx = 0 ∧ w.dirA = 0#8 ∧ w.dirB = 0#8 ∧
    w.bclkA = true ∧ w.bclkB = true ∧ s.rxB = a
  let phase (tx : List _) rx dS dR cS cR :=
    s.idx < tx.length ∧ s.sub ≤ 4 ∧ dR = 0#8 ∧
    cS = (s.sub != 1 && s.sub != 2) ∧ cR = (s.sub != 2 && s.sub != 3) ∧
    rx = tx.take (if s.sub ≤ 1 then s.idx else s.idx + 1) ∧
    (s.sub = 0 → dS = 0#8) ∧ (s.sub = 1 → dS = ~~~(tx.getD s.idx 0#8))
  s.faulted = false ∧ (w.dirA &&& w.dirB) = 0#8 ∧
  match s.dir with
  | .aToB => phase a s.rxB w.dirA w.dirB w.bclkA w.bclkB ∧ s.rxA = []
  | .turnaround => idle ∧ s.rxA = []
  | .bToA => phase b s.rxA w.dirB w.dirA w.bclkB w.bclkA ∧ s.rxB = a
  | .done => idle ∧ s.rxA = b

theorem biobus8_halfduplex_owned_safe :
    Safely (fun s R => ∀ acts s', HalfDuplexStep a b s acts s' → R s')
      (fun s => HalfDuplexInv a b s ∧ ∀ _ : Bus8Actor, True) (halfDuplexInit a) := by
  refine ⟨HalfDuplexInv a b, ?_, fun _ h => .inr ⟨_, fun _ _ hs => ?_, fun _ => id⟩⟩
  · unfold halfDuplexInit HalfDuplexInv
    split <;> simp_all
  · cases hs <;> simp_all [HalfDuplexInv, List.getD_eq_getElem?_getD, wireAndUio]
    all_goals try split <;> simp_all
    all_goals try rw [← List.take_succ_eq_append_getElem (by omega)]
    all_goals try rw [List.take_of_length_le (by omega)]

def halfDuplexRank (s : HalfDuplexSys) : Nat :=
  match s.dir with
  | .aToB => 5 * (a.length - s.idx) - s.sub + 1 + 5 * b.length
  | .turnaround => 1 + 5 * b.length
  | .bToA => 5 * (b.length - s.idx) - s.sub
  | .done => 0

theorem halfDuplex_rank_mono (s s' acts) :
    HalfDuplexInv a b s → HalfDuplexStep a b s acts s' →
    halfDuplexRank a b s' ≤ halfDuplexRank a b s := by
  intro _ hs
  cases hs <;> (try split) <;> simp_all [HalfDuplexInv, halfDuplexRank] <;> omega

theorem biobus8_halfduplex_fair_terminates (tr : Nat → _)
    (hi : ∀ i, HalfDuplexInv a b (tr i))
    (hs : ∀ i, ∃ x, HalfDuplexStep a b (tr i) x (tr (i + 1)))
    (hf : WeakFairOn
      (fun i => 0 < halfDuplexRank a b (tr i))
      (fun i => halfDuplexRank a b (tr (i + 1)) < halfDuplexRank a b (tr i))) :
    LeadsTo (fun _ => True)
      (fun i => (tr i).dir = .done ∧ (tr i).rxB = a ∧ (tr i).rxA = b) := by
  refine (leadsTo_rank_zero_of_wf1 _ (fun i =>
    (hs i).elim fun _ => halfDuplex_rank_mono a b _ _ _ (hi i)) hf).mono
    (fun _ => id) fun i _ => ?_
  have := hi i
  cases h : (tr i).dir <;> simp_all [HalfDuplexInv, halfDuplexRank] <;> omega

end

/-! ## Wired-AND Arbitration -/

theorem biobus8_arb_collision_unique_winner :
    let a := 0x01#8
    let b := 0x02#8
    let p := ~~~wireAndUio a b
    let w := p &&& (0#8 - p)
    (a &&& b) = 0#8 ∧ wireAndUio a b = 0xFC#8 ∧ w = a ∧ w ≠ b := by
  decide

/-! ## Two-Chip Coupled Silicon Transfer -/

theorem biobus8_two_chip_silicon_transfer {QA GA QB GB I O B E}
    (w : TwoEndpointWiring I O I O B E) (qrA glA qrB glB pins rA rB)
    (eA : @EndpointEq QA GA _ _ qrA glA pins rA)
    (eB : @EndpointEq QB GB _ _ qrB glB pins rB)
    {ga ga' qa gb gb' qb b b' e}
    (hA : rA ga qa) (hB : rB gb qb)
    (hpA : pins (w.vexInOf b e)) (hpB : pins (w.bioInOf b e)) :
    coupledStep w glA glB (ga, gb, b) e (ga', gb', b') →
    ∃ x y, coupledStep w qrA qrB (qa, qb, b) e (x, y, b') ∧ rA ga' x ∧ rB gb' y :=
  wireTransfer_of_two_endpoints w _ _ _ _ _ _ _ _ eA eB hA hB hpA hpB

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency
