/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_3Bio.RtlCycleModel
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_3Bio.Core2CombDriver
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_3Bio.Core0LoopParts
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_3Bio.Core1LoopParts

/-!
# Compositional 3-Core Kahn Channel/Event & Communication-Trace Engine
  (`Ed25519_3Bio.KahnSchedule`)

Zero-Kraken-TCB infrastructure for instantiating `Kahn3CoreSpecCt` on `ed25519_3core`:
1. `KahnCommState` + `kahnCommMatch`: pure channel/event state projection of `BioSharedState`
   with `SharedCommStateEq` invariance, `aggregatedEvents` simplification (`fifoEvents = {}`),
   and 1-bit event-mask (`ev0..ev4`) set/clr/wait lemmas.
2. Compositional `SchedUnblocked` & `schedProgress` helpers (`schedProgress_append`,
   `schedUnblocked_append`, `schedUnblocked_pure_block`) for wave-by-wave schedule assembly.
3. Secret-erased communication-trace (`traceCommKind`) algebra and independence proofs for all
   verified shared/per-core subroutines across Cores 0, 1, and 2.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_3Bio

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency

@[expose] public section

/-! ## 1. Pure Channel/Event State (`KahnCommState`) & `BioSharedState` Projection -/

/-- Pure channel & event-bit projection of `BioSharedState` (ignoring IMEMs, GPIOs, and clocks). -/
structure KahnCommState where
  fifos  : Vec4 (List (BitVec 32))
  evBits : BitVec 24

/-- `BioSharedState` matches pure `KahnCommState` (with `fifoEvents = {}` untouched). -/
def kahnCommMatch (sh : BioSharedState) (ks : KahnCommState) : Prop :=
  (∀ f : FifoId, (sh.fifos.get f).entries = ks.fifos.get f) ∧
  sh.eventBits = ks.evBits ∧
  sh.fifoEvents = {}

theorem kahnCommMatch_eq {sh₁ sh₂ : BioSharedState} {ks : KahnCommState}
    (heq : SharedCommStateEq sh₁ sh₂) (hm : kahnCommMatch sh₁ ks) :
    kahnCommMatch sh₂ ks := by
  rcases hm with ⟨hf, hev, hfe⟩
  refine ⟨fun f => ?_, heq.2.1 ▸ hev, heq.2.2.1 ▸ hfe⟩
  rw [← heq.1, hf f]

theorem kahnCommMatch_init (bio0 : BioSystem) (rWords : List (BitVec 32))
    (hrLen : rWords.length = 8)
    (hR : CryptoBioReadyState 7#4 (TargetImemsLoaded .ed25519_3bio) bio0) :
    kahnCommMatch (feedEdBaseInputs rWords bio0).shared
      ⟨⟨rWords, [], [], []⟩, 0#24⟩ := by
  have hCap : (bio0.shared.fifos.get ⟨0, by decide⟩).entries.length +
    rWords.length ≤ bioFifoDepth := by
    rw [hR.2.2.2.1 ⟨0, by decide⟩, hrLen]
    decide
  have hPush := hostPushFifoWords_entries bio0 ⟨0, by decide⟩ rWords hCap
  have hFe : (feedEdBaseInputs rWords bio0).shared.fifoEvents = bio0.shared.fifoEvents := by
    have hGo : ∀ (ws : List (BitVec 32)) (s : BioSystem),
        (hostPushFifoWords s ⟨0, by decide⟩ ws).shared.fifoEvents = s.shared.fifoEvents := by
      intro ws
      induction ws with
      | nil =>
        intro _
        rfl
      | cons w rest ih =>
        intro s
        exact ih _
    exact hGo rWords bio0
  have hEv : (feedEdBaseInputs rWords bio0).shared.eventBits = bio0.shared.eventBits := by
    have hGo : ∀ (ws : List (BitVec 32)) (s : BioSystem),
        (hostPushFifoWords s ⟨0, by decide⟩ ws).shared.eventBits = s.shared.eventBits := by
      intro ws
      induction ws with
      | nil =>
        intro _
        rfl
      | cons w rest ih =>
        intro s
        exact ih _
    exact hGo rWords bio0
  refine ⟨fun f => ?_, by rw [hEv, hR.2.2.2.2.1], by rw [hFe, hR.2.2.2.2.2.1]⟩
  rcases f with ⟨n, hn⟩
  match n, hn with
  | 0, _ =>
    change ((hostPushFifoWords bio0 ⟨0, by decide⟩ rWords).shared.fifos.get ⟨0,
      by decide⟩).entries = rWords
    rw [hPush.1, hR.2.2.2.1 ⟨0, by decide⟩, List.nil_append]
  | 1, _ =>
    change ((hostPushFifoWords bio0 ⟨0, by decide⟩ rWords).shared.fifos.get ⟨1,
      by decide⟩).entries = []
    rw [hPush.2.1 ⟨1, by decide⟩ (by decide), hR.2.2.2.1 ⟨1, by decide⟩]
  | 2, _ =>
    change ((hostPushFifoWords bio0 ⟨0, by decide⟩ rWords).shared.fifos.get ⟨2,
      by decide⟩).entries = []
    rw [hPush.2.1 ⟨2, by decide⟩ (by decide), hR.2.2.2.1 ⟨2, by decide⟩]
  | 3, _ =>
    change ((hostPushFifoWords bio0 ⟨0, by decide⟩ rWords).shared.fifos.get ⟨3,
      by decide⟩).entries = []
    rw [hPush.2.1 ⟨3, by decide⟩ (by decide), hR.2.2.2.1 ⟨3, by decide⟩]

theorem kahnCommMatch_push {sh : BioSharedState} {ks : KahnCommState}
    (hm : kahnCommMatch sh ks) (fid : FifoId) (val : BitVec 32)
    (hw : (sh.fifos.get fid).writable = true) :
    kahnCommMatch { sh with fifos := sh.fifos.set fid ((sh.fifos.get fid).push val) }
      { ks with fifos := ks.fifos.set fid (ks.fifos.get fid ++ [val]) } := by
  rcases hm with ⟨hf, hev, hfe⟩
  refine ⟨fun f => ?_, hev, hfe⟩
  by_cases h : f = fid
  · subst h
    simp only [Vec4.get_set_same, BioFifo.push, hw, ↓reduceIte, hf]
  · simp only [Vec4.get_set_of_ne _ (Ne.symm h), hf]

theorem kahnCommMatch_pop {sh : BioSharedState} {ks : KahnCommState}
    (hm : kahnCommMatch sh ks) (fid : FifoId) {val : BitVec 32} {rest : List (BitVec 32)}
    (hent : ks.fifos.get fid = val :: rest) :
    (sh.fifos.get fid).entries = val :: rest ∧
    (sh.fifos.get fid).readable = true ∧
    kahnCommMatch { sh with fifos := sh.fifos.set fid (sh.fifos.get fid).pop.2 }
      { ks with fifos := ks.fifos.set fid rest } := by
  rcases hm with ⟨hf, hev, hfe⟩
  have he : (sh.fifos.get fid).entries = val :: rest := (hf fid).trans hent
  refine ⟨he, by simp [BioFifo.readable, he], fun f => ?_, hev, hfe⟩
  by_cases h : f = fid
  · subst h
    simp [Vec4.get_set_same, BioFifo.pop, he]
  · simp [Vec4.get_set_of_ne _ (Ne.symm h), hf]

theorem kahnCommMatch_evSet {sh : BioSharedState} {ks : KahnCommState}
    (hm : kahnCommMatch sh ks) (mask : BitVec 24) :
    kahnCommMatch { sh with eventBits := sh.eventBits ||| mask }
      { ks with evBits := ks.evBits ||| mask } :=
  ⟨hm.1, by rw [hm.2.1], hm.2.2⟩

theorem kahnCommMatch_evClr {sh : BioSharedState} {ks : KahnCommState}
    (hm : kahnCommMatch sh ks) (mask : BitVec 24) :
    kahnCommMatch { sh with eventBits := sh.eventBits &&& ~~~mask }
      { ks with evBits := ks.evBits &&& ~~~mask } :=
  ⟨hm.1, by rw [hm.2.1], hm.2.2⟩

theorem kahnCommMatch_writable {sh : BioSharedState} {ks : KahnCommState}
    (hm : kahnCommMatch sh ks) (fid : FifoId)
    (hlt : (ks.fifos.get fid).length < bioFifoDepth) :
    (sh.fifos.get fid).writable = true := by
  simp only [BioFifo.writable, hm.1 fid, decide_eq_true_eq]
  exact hlt

theorem kahnCommMatch_evWait_ne_zero {sh : BioSharedState} {ks : KahnCommState}
    (hm : kahnCommMatch sh ks) (mask : BitVec 32)
    (hlo : (mask &&& ks.evBits.setWidth 32) ≠ 0#32) :
    (mask &&& sh.aggregatedEvents) ≠ 0#32 := by
  have hAgg : sh.aggregatedEvents =
      evalFifoEventBits sh.fifos sh.fifoEvents ++ ks.evBits := by
    simp only [BioSharedState.aggregatedEvents, hm.2.1]
  intro hZero
  apply hlo
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hz : (mask &&& sh.aggregatedEvents).getLsbD i = false := by
    rw [hZero]
    simp
  rw [hAgg, BitVec.getLsbD_and, BitVec.getLsbD_append] at hz
  rw [BitVec.getLsbD_and, BitVec.getLsbD_setWidth, BitVec.getLsbD_zero]
  by_cases h24 : i < 24
  · simp only [h24, ↓reduceIte] at hz
    simp only [hi, decide_true, Bool.true_and]
    exact hz
  · have hge : ks.evBits.getLsbD i = false := by
      rw [BitVec.getLsbD]
      exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ks.evBits.isLt
        (Nat.pow_le_pow_right (by decide) (by omega)))
    simp [hge]

/-! ## 2. Compositional `schedProgress` & `SchedUnblocked` Helpers -/

theorem schedProgress_append (s₁ s₂ : List (Fin 3)) (p : Nat × Nat × Nat) :
    schedProgress (s₁ ++ s₂) p = schedProgress s₂ (schedProgress s₁ p) := by
  induction s₁ generalizing p with
  | nil => rfl
  | cons c rest ih =>
    rcases c with ⟨n, hn⟩
    match n, hn with
    | 0, _ | 1, _ | 2, _ => exact ih _

theorem schedProgress_replicate (c : Fin 3) (k : Nat) (p : Nat × Nat × Nat) :
    progGet (schedProgress (List.replicate k c) p) c = progGet p c + k ∧
    (∀ d : Fin 3, d ≠ c → progGet (schedProgress (List.replicate k c) p) d = progGet p d) := by
  induction k generalizing p with
  | zero => exact ⟨by simp [schedProgress], fun _ _ => rfl⟩
  | succ k' ih =>
    have hP : schedProgress (List.replicate (k' + 1) c) p =
        schedProgress (List.replicate k' c) (progInc p c) := by
      simp only [List.replicate_succ]
      rcases c with ⟨n, hn⟩
      match n, hn with | 0, _ | 1, _ | 2, _ => rfl
    rw [hP]
    obtain ⟨hSame, hOther⟩ := ih (progInc p c)
    have hIncSame : progGet (progInc p c) c = progGet p c + 1 := by
      rcases c with ⟨n, hn⟩
      match n, hn with | 0, _ | 1, _ | 2, _ => rfl
    refine ⟨by omega, fun d hne => ?_⟩
    rw [hOther d hne]
    rcases c with ⟨a, ha⟩
    rcases d with ⟨b, hb⟩
    have hab : b ≠ a := fun h => hne (Fin.ext h)
    match a, ha, b, hb with
    | 0, _, 0, _ | 1, _, 1, _ | 2, _, 2, _ => exact absurd rfl hab
    | 0, _, 1, _ | 0, _, 2, _ | 1, _, 0, _ | 1, _, 2, _ | 2, _, 0, _ | 2, _, 1, _ => rfl

theorem schedUnblocked_append (tr : Fin 3 → List (BitVec 32 × BioIoOp))
    (CommInv : Nat × Nat × Nat → BioSharedState → Prop)
    (s₁ s₂ : List (Fin 3)) (p : Nat × Nat × Nat)
    (h₁ : SchedUnblocked tr CommInv s₁ p)
    (h₂ : SchedUnblocked tr CommInv s₂ (schedProgress s₁ p)) :
    SchedUnblocked tr CommInv (s₁ ++ s₂) p := by
  induction s₁ generalizing p with
  | nil => exact h₂
  | cons c rest ih =>
    rcases h₁ with ⟨hk, hGuard, hRest⟩
    have hP : schedProgress (c :: rest) p = schedProgress rest (progInc p c) := by
      rcases c with ⟨n, hn⟩
      match n, hn with | 0, _ | 1, _ | 2, _ => rfl
    rw [hP] at h₂
    exact ⟨hk, hGuard, ih (progInc p c) hRest h₂⟩

theorem schedUnblocked_pure_replicate (tr : Fin 3 → List (BitVec 32 × BioIoOp))
    (CommInv : Nat × Nat × Nat → BioSharedState → Prop)
    (c : Fin 3) (k : Nat) (p : Nat × Nat × Nat)
    (hLen : progGet p c + k ≤ (tr c).length)
    (hPure : ∀ i (hi : i < k),
      ((tr c)[progGet p c + i]'(by omega)).2 = .pure ∨
      ((tr c)[progGet p c + i]'(by omega)).2 = .readClk ∨
      (∃ m, ((tr c)[progGet p c + i]'(by omega)).2 = .evSet m) ∨
      (∃ m, ((tr c)[progGet p c + i]'(by omega)).2 = .evClr m) ∨
      ((tr c)[progGet p c + i]'(by omega)).2 = .halt) :
    SchedUnblocked tr CommInv (List.replicate k c) p := by
  induction k generalizing p with
  | zero => trivial
  | succ k' ih =>
    simp only [List.replicate_succ, SchedUnblocked]
    have hIncSame : progGet (progInc p c) c = progGet p c + 1 := by
      rcases c with ⟨n, hn⟩
      match n, hn with | 0, _ | 1, _ | 2, _ => rfl
    refine ⟨by omega, fun sh _ => ?_, ih (progInc p c) (by omega) (fun i hi => ?_)⟩
    · rcases hPure 0 (Nat.zero_lt_succ k') with h | h | ⟨m, h⟩ | ⟨m, h⟩ | h <;>
        simp only [Nat.add_zero] at h <;> rw [h] <;> trivial
    · have hIdx : progGet (progInc p c) c + i = progGet p c + (i + 1) := by omega
      have h := hPure (i + 1) (Nat.succ_lt_succ hi)
      simpa [hIdx] using h

/-! ## 3. Communication-Channel Trace (`traceCommKind`) Algebra & Independence -/

/-- Secret-erased communication-channel sequence of an IO trace. -/
def traceCommKind (tr : List (BitVec 32 × BioIoOp)) : List BioCommKind :=
  tr.filterMap (fun e => bioIoCommKind e.2)

theorem traceCommKind_append (a b : List (BitVec 32 × BioIoOp)) :
    traceCommKind (a ++ b) = traceCommKind a ++ traceCommKind b :=
  List.filterMap_append

theorem traceCommKind_pureOffs (b : Nat) (offs : List Nat) :
    traceCommKind (pureOffsTrace b offs) = [] := by
  induction offs with
  | nil => rfl
  | cons _ _ ih => simp [traceCommKind, pureOffsTrace, bioIoCommKind]

theorem traceCommKind_fifoPop2x (base : Nat) (fid : FifoId) (a b : List (BitVec 32))
    (ha : a.length = 8) (hb : b.length = 8) :
    traceCommKind (fifoPop2xTrace base fid a) = traceCommKind (fifoPop2xTrace base fid b) := by
  match a, ha, b, hb with
  | [_, _, _, _, _, _, _, _], _, [_, _, _, _, _, _, _, _], _ => rfl

theorem traceCommKind_fifoPush2x (base : Nat) (fid : FifoId) (a b : List (BitVec 32))
    (ha : a.length = 8) (hb : b.length = 8) :
    traceCommKind (fifoPush2xTrace base fid a) = traceCommKind (fifoPush2xTrace base fid b) := by
  match a, ha, b, hb with
  | [_, _, _, _, _, _, _, _], _, [_, _, _, _, _, _, _, _], _ => rfl

theorem traceCommKind_fifoPush7f2x (base : Nat) (fid : FifoId) (a b : List (BitVec 32))
    (ha : a.length = 8) (hb : b.length = 8) :
    traceCommKind (fifoPush7f2xTrace base fid a) = traceCommKind (fifoPush7f2xTrace base fid b) :=
      by
  match a, ha, b, hb with
  | [_, _, _, _, _, _, _, _], _, [_, _, _, _, _, _, _, _], _ => rfl

theorem traceCommKind_fifoPushC (base : Nat) (fid : FifoId) (a b : List (BitVec 32))
    (ha : a.length = 8) (hb : b.length = 8) :
    traceCommKind (fifoPushCTrace base fid a) = traceCommKind (fifoPushCTrace base fid b) := by
  match a, ha, b, hb with
  | [_, _, _, _, _, _, _, _], _, [_, _, _, _, _, _, _, _], _ => rfl

theorem traceCommKind_fifoPush7fC (base : Nat) (fid : FifoId) (a b : List (BitVec 32))
    (ha : a.length = 8) (hb : b.length = 8) :
    traceCommKind (fifoPush7fCTrace base fid a) = traceCommKind (fifoPush7fCTrace base fid b) := by
  match a, ha, b, hb with
  | [_, _, _, _, _, _, _, _], _, [_, _, _, _, _, _, _, _], _ => rfl

theorem traceCommKind_fifoPopC (base : Nat) (fid : FifoId) (a b : List (BitVec 32))
    (ha : a.length = 8) (hb : b.length = 8) :
    traceCommKind (fifoPopCTrace base fid a) = traceCommKind (fifoPopCTrace base fid b) := by
  match a, ha, b, hb with
  | [_, _, _, _, _, _, _, _], _, [_, _, _, _, _, _, _, _], _ => rfl

theorem traceCommKind_feMulFifo (c : Fin 3) (a b : List (BitVec 32))
    (ha : a.length = 8) (hb : b.length = 8) :
    traceCommKind (feMulFifoTrace c a) = traceCommKind (feMulFifoTrace c b) := by
  match a, ha, b, hb with
  | [_, _, _, _, _, _, _, _], _, [_, _, _, _, _, _, _, _], _ =>
    simp only [traceCommKind, feMulFifoTrace, mulFifoLoadTrace, List.filterMap_append]
    rfl

theorem traceCommKind_feDblFifo (a b : List (BitVec 32)) (ha : a.length = 8) (hb : b.length = 8) :
    traceCommKind (feDblFifoTrace a) = traceCommKind (feDblFifoTrace b) := by
  match a, ha, b, hb with
  | [_, _, _, _, _, _, _, _], _, [_, _, _, _, _, _, _, _], _ => rfl

theorem traceCommKind_c2MaddFg (f₁ g₁ f₂ g₂ : List (BitVec 32))
    (hf1 : f₁.length = 8) (hg1 : g₁.length = 8) (hf2 : f₂.length = 8) (hg2 : g₂.length = 8) :
    traceCommKind (c2MaddFgTrace f₁ g₁) = traceCommKind (c2MaddFgTrace f₂ g₂) := by
  match f₁, hf1, g₁, hg1, f₂, hf2, g₂, hg2 with
  | [_, _, _, _, _, _, _, _], _, [_, _, _, _, _, _, _, _], _,
    [_, _, _, _, _, _, _, _], _, [_, _, _, _, _, _, _, _], _ =>
    simp only [traceCommKind, c2MaddFgTrace, List.filterMap_append]
    rfl

theorem traceCommKind_c2W0Add (x₁ y₁ x₂ y₂ : List (BitVec 32))
    (hx1 : x₁.length = 8) (hy1 : y₁.length = 8) (hx2 : x₂.length = 8) (hy2 : y₂.length = 8) :
    traceCommKind (c2W0AddTrace x₁ y₁) = traceCommKind (c2W0AddTrace x₂ y₂) := by
  match x₁, hx1, y₁, hy1, x₂, hx2, y₂, hy2 with
  | [_, _, _, _, _, _, _, _], _, [_, _, _, _, _, _, _, _], _,
    [_, _, _, _, _, _, _, _], _, [_, _, _, _, _, _, _, _], _ =>
    simp only [traceCommKind, c2W0AddTrace, List.filterMap_append]
    rfl

theorem traceCommKind_c2W1W2 (g₁ f₁ g₂ f₂ : List (BitVec 32))
    (hg1 : g₁.length = 8) (hf1 : f₁.length = 8) (hg2 : g₂.length = 8) (hf2 : f₂.length = 8) :
    traceCommKind (c2W1W2DblAddTrace g₁ f₁) = traceCommKind (c2W1W2DblAddTrace g₂ f₂) := by
  match g₁, hg1, f₁, hf1, g₂, hg2, f₂, hf2 with
  | [_, _, _, _, _, _, _, _], _, [_, _, _, _, _, _, _, _], _,
    [_, _, _, _, _, _, _, _], _, [_, _, _, _, _, _, _, _], _ =>
    simp only [traceCommKind, c2W1W2DblAddTrace, List.filterMap_append]
    rfl

theorem traceCommKind_c2Phase4Prep (z₁ z₂ : List (BitVec 32))
    (h1 : z₁.length = 8) (h2 : z₂.length = 8) :
    traceCommKind (c2Phase4PrepTrace z₁) = traceCommKind (c2Phase4PrepTrace z₂) := by
  match z₁, h1, z₂, h2 with
  | [_, _, _, _, _, _, _, _], _, [_, _, _, _, _, _, _, _], _ =>
    simp only [traceCommKind, c2Phase4PrepTrace, List.filterMap_append]
    rfl

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_3Bio
