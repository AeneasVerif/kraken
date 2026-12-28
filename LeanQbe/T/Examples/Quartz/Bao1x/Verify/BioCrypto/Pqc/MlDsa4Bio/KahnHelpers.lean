/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlDsa4Bio.KahnEngine
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlDsa4Bio.SessionSpec
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency.LiveRank

/-!
# Shared 4-Core Kahn Composition Helpers & 8-Bit Event Packing (`MlDsa4Bio.KahnHelpers`)

Reusable single-event FIFO closed-form lemmas, ready-state `Kahn4SysAt` initialization, `Safely`/
`LeadsTo` monotonicity, `BioSystemSteps`/`runTrace` concatenation, and O(1) 8-bit event packing
lemmas shared by `BroadcastCompose`, `OverlaySignCompose`, and `RtlTraceLift`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlDsa4Bio

open Kraken
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.OnlineS
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency

@[expose] public section

/-! ## 1. Single-Event FIFO Closed-Form & Trace Composition Lemmas -/

theorem filterMap_single {α : Type} (n idx : Nat) (v : α) (f : Nat → Option α)
    (hf : ∀ k, k < n → f k = if k = idx then some v else none) :
    (List.range n).filterMap f = if idx < n then [v] else [] := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.filterMap_append, List.filterMap_cons, List.filterMap_nil,
      ih (fun k hk => hf k (by omega)), hf m (Nat.lt_succ_self m)]
    by_cases h : m = idx
    · subst h
      simp [Nat.lt_irrefl]
    · have hiff : (idx < m + 1) ↔ (idx < m) := by omega
      simp [h, hiff]

theorem countP_single (n idx : Nat) (p : Nat → Bool)
    (hp : ∀ k, k < n → p k = decide (k = idx)) :
    (List.range n).countP p = if idx < n then 1 else 0 := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.countP_append, List.countP_cons, List.countP_nil,
      ih (fun k hk => hp k (by omega)), hp m (Nat.lt_succ_self m)]
    by_cases h : m = idx
    · subst h
      simp [Nat.lt_irrefl]
    · have hiff : (idx < m + 1) ↔ (idx < m) := by omega
      simp [h, hiff]

/-- Lift `DsaSymMatches` back to `ImemMatchesDsaImg` whenever scratch writes lie outside code. -/
theorem imemMatchesDsaImg_of_symMatches {img : BioCryptoImage} {minWrW maxWrW : Nat}
    {s : DsaSymState} {c : BioCoreState} {im : Imem}
    (hdisj : img.imageBytes / 4 ≤ minWrW ∨ maxWrW = 0)
    (hm : DsaSymMatches img minWrW maxWrW s c im) : ImemMatchesDsaImg img im := by
  intro w hw
  cases hlu : memLookup s.mem w with
  | none => exact hm.1 w hw hlu
  | some ov =>
    obtain ⟨hlo, hhi, _⟩ := hm.2.1 w ov hlu
    omega

/-- Initial `DsaSymMatches` for fresh `{}` symbolic state from reset `BioCoreState`. -/
theorem symMatches_init {img : BioCryptoImage} {minWrW maxWrW : Nat} {c : BioCoreState}
    {im : Imem} (him : ImemMatchesDsaImg img im)
    (hpc : c.pc = 0#32) (htr : c.trapped = false) (hpw : c.pendingWb = none) :
    DsaSymMatches img minWrW maxWrW {} c im := by
  refine ⟨fun w hw _ => him w hw, fun _ _ h => ?_, hpc, by decide, htr, hpw,
    fun r _ v hv => ?_, fun _ h => ?_, fun _ h => ?_⟩
  · cases h
  · cases r with
    | x0 =>
      simp only [DsaSymState.getReg, Option.some.injEq] at hv
      subst hv
      rfl
    | _ => simp [DsaSymState.getReg] at hv
  · cases h
  · cases h

theorem safely_weaken {α : Type} {trans : α → @_root_.Post α → Prop} {P Q : α → Prop} {s : α}
    (hs : Safely trans P s) (himp : ∀ x, P x → Q x) : Safely trans Q s := by
  rcases hs with ⟨I, hI0, hstep⟩
  exact ⟨I, hI0, fun x hx => match hstep x hx with
    | .inl hp => .inl (himp x hp)
    | .inr hcont => .inr hcont⟩

theorem leadsTo_weaken {A P Q : Nat → Prop}
    (hl : LeadsTo A P) (himp : ∀ i, P i → Q i) : LeadsTo A Q :=
  hl.mono (fun _ => id) himp

theorem bioSystemSteps_append {evs₁ evs₂ : List BioEvent} {s₀ s₁ s₂ : BioSystem}
    (h₁ : BioSystemSteps evs₁ s₀ s₁) (h₂ : BioSystemSteps evs₂ s₁ s₂) :
    BioSystemSteps (evs₁ ++ evs₂) s₀ s₂ := by
  induction h₁ with
  | nil _ => exact h₂
  | cons hst _ ih => exact BioSystemSteps.cons hst (ih h₂)

theorem runTrace_append (bio : BioSystem) (evs₁ evs₂ : List BioEvent) :
    runTrace bio (evs₁ ++ evs₂) = runTrace (runTrace bio evs₁) evs₂ := by
  induction evs₁ generalizing bio with
  | nil => rfl
  | cons ev rest ih => exact ih (stepSystem bio ev).1

theorem push_empty_entries (f : BioFifo) (w : BitVec 32) (he : f.entries = []) :
    (f.push w).entries = [w] := by
  unfold BioFifo.push BioFifo.writable
  simp [he, bioFifoDepth]

theorem kahn4_stateAt_end {R : Kahn4Run} {c : CoreId} {sf : DsaSymState}
    {recs : List (DsaSymState × DsaStepIo × BioObsStep)}
    (htr : evalDsaTrace (R.imgs c) (R.minWrW c) (R.maxWrW c) (R.lens c)
      (R.initState c) (R.pops c) = some (sf, recs)) :
    R.stateAt c (R.lens c) = sf := by
  unfold Kahn4Run.stateAt Kahn4Run.traceOf
  rw [htr]
  exact (evalDsaTrace_props htr).2.2.1

theorem kahn4_ioAt_eq {R : Kahn4Run} {c : CoreId} {sf : DsaSymState}
    {recs : List (DsaSymState × DsaStepIo × BioObsStep)}
    (htr : evalDsaTrace (R.imgs c) (R.minWrW c) (R.maxWrW c) (R.lens c)
      (R.initState c) (R.pops c) = some (sf, recs)) (k : Nat) :
    R.ioAt c k = traceIoAt recs k := by
  unfold Kahn4Run.ioAt Kahn4Run.traceOf
  rw [htr]

theorem kahn4SysAt_of_ready {R : Kahn4Run} (hv : Kahn4RunValid R) {bio0 : BioSystem}
    (hR : CryptoBioReadyState 15#4 (ImemsMatch4 R.imgs) bio0)
    (hinit : ∀ c, R.initState c = {})
    (hev0 : R.evBitsOf ⟨0, 0, 0, 0⟩ = 0#24)
    {bio : BioSystem}
    (hcores : bio.cores = bio0.cores) (hen : bio.coreEnabled = bio0.coreEnabled)
    (himems : bio.shared.imems = bio0.shared.imems)
    (hev : bio.shared.eventBits = bio0.shared.eventBits)
    (hfev : bio.shared.fifoEvents = bio0.shared.fifoEvents)
    (hfifos : ∀ fid : FifoId, (bio.shared.fifos.get fid).entries = R.initFifos fid) :
    Kahn4SysAt R ⟨0, 0, 0, 0⟩ bio := by
  have hst0 : ∀ c : CoreId, R.stateAt c 0 = {} := fun c => by
    obtain ⟨sf, recs, htr⟩ := hv.traceSome c
    have hp := evalDsaTrace_props htr
    unfold Kahn4Run.stateAt Kahn4Run.traceOf
    rw [htr, hp.2.1, hinit c]
  have hpush0 : ∀ fid, R.pushedOn fid ⟨0, 0, 0, 0⟩ = [] := fun fid => by
    unfold Kahn4Run.pushedOn
    cases R.prod fid with
    | none => rfl
    | some pc => rcases coreId_cases4 pc with rfl | rfl | rfl | rfl <;> rfl
  have hpop0 : ∀ fid, R.poppedOn fid ⟨0, 0, 0, 0⟩ = 0 := fun fid => by
    unfold Kahn4Run.poppedOn
    rcases coreId_cases4 fid with rfl | rfl | rfl | rfl <;> rfl
  refine ⟨hv.vecOk0, fun c => ?_, fun c => ?_, fun c => ?_, fun fid => ?_, ?_, ?_⟩
  · rw [hen, hR.1 c]
    rcases coreId_cases4 c with rfl | rfl | rfl | rfl <;> decide
  · rcases coreId_cases4 c with rfl | rfl | rfl | rfl <;> exact Nat.zero_le _
  · have hget0 : (⟨0, 0, 0, 0⟩ : Vec4 Nat).get c = 0 := by
      rcases coreId_cases4 c with rfl | rfl | rfl | rfl <;> rfl
    rw [hget0, hst0 c, hcores, himems]
    have hmc : (15#4 : BitVec 4).getLsbD c.val = true := by
      rcases coreId_cases4 c with rfl | rfl | rfl | rfl <;> decide
    obtain ⟨hpc, htr, hpw, _, _⟩ := hR.2.1 c hmc
    exact symMatches_init (hR.2.2.2.2.2.2 c) hpc htr hpw
  · unfold Kahn4Run.expectedFifo
    rw [hpush0 fid, hpop0 fid, List.append_nil, List.drop_zero]
    exact hfifos fid
  · rw [hev, hR.2.2.2.2.1, hev0]
  · rw [hfev, hR.2.2.2.2.2.1]

/-! ## 2. O(1) 8-Bit Event Packing Lemmas -/

/-- Pack 8 event booleans `b0..b7` into the low byte of `BitVec 24`. -/
def packEv8 (b0 b1 b2 b3 b4 b5 b6 b7 : Bool) : BitVec 24 :=
  (if b0 then 0x01#24 else 0#24) ||| (if b1 then 0x02#24 else 0#24) |||
  (if b2 then 0x04#24 else 0#24) ||| (if b3 then 0x08#24 else 0#24) |||
  (if b4 then 0x10#24 else 0#24) ||| (if b5 then 0x20#24 else 0#24) |||
  (if b6 then 0x40#24 else 0#24) ||| (if b7 then 0x80#24 else 0#24)

private theorem nat_testBit_lt_pow {a k : Nat} (hlt : a < 2 ^ k) : Nat.testBit a k = false := by
  simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hlt]
  rfl

private theorem bv24_pow2_getLsbD (k : Nat) (hk : k < 8) (v : BitVec 24)
    (hv : v = (1#24 : BitVec 24) <<< k) (i : Nat) : v.getLsbD i = decide (i = k) := by
  subst hv
  simp only [BitVec.getLsbD_shiftLeft]
  by_cases hi : i < 24
  · by_cases hlt : i < k
    · simp only [hi, decide_true, Bool.true_and, hlt, Bool.not_true, Bool.false_and]
      exact (decide_eq_false (by omega)).symm
    · have h1 : (1#24 : BitVec 24).getLsbD (i - k) = decide (i - k = 0) := by
        cases h : i - k with
        | zero => decide
        | succ m =>
          simp only [BitVec.getLsbD, BitVec.toNat_ofNat, Nat.reducePow, Nat.one_mod,
            Nat.succ_ne_zero, decide_false]
          exact nat_testBit_lt_pow (Nat.one_lt_two_pow (by omega))
      simp only [hi, decide_true, Bool.true_and, hlt, decide_false, Bool.not_false, h1]
      by_cases heq : i = k
      · subst heq
        simp
      · simp [heq, show i - k ≠ 0 by omega]
  · simp only [hi, decide_false, Bool.false_and]
    exact (decide_eq_false (by omega)).symm

private theorem bv24_lt256_getLsbD (v : BitVec 24) (hlt : v.toNat < 256) (n : Nat) :
    v.getLsbD (n + 8) = false := by
  simp only [BitVec.getLsbD]
  have hpow : 256 ≤ 2 ^ (n + 8) := by
    have h1 := Nat.pow_le_pow_right (show 0 < 2 by omega) (show 8 ≤ n + 8 by omega)
    simpa using h1
  exact nat_testBit_lt_pow (by omega)

theorem packEv8_getLsbD (b0 b1 b2 b3 b4 b5 b6 b7 : Bool) (i : Nat) :
    (packEv8 b0 b1 b2 b3 b4 b5 b6 b7).getLsbD i =
      match i with
      | 0 => b0 | 1 => b1 | 2 => b2 | 3 => b3
      | 4 => b4 | 5 => b5 | 6 => b6 | 7 => b7
      | _ => false := by
  have hb : ∀ (k : Nat) (hk : k < 8) (b : Bool) (v : BitVec 24),
      v = (1#24 : BitVec 24) <<< k →
      (if b then v else 0#24).getLsbD i = (b && decide (i = k)) := fun k hk b v hv => by
    cases b <;> simp [bv24_pow2_getLsbD k hk v hv]
  unfold packEv8
  simp only [BitVec.getLsbD_or,
    hb 0 (by omega) b0 0x01#24 (by decide), hb 1 (by omega) b1 0x02#24 (by decide),
    hb 2 (by omega) b2 0x04#24 (by decide), hb 3 (by omega) b3 0x08#24 (by decide),
    hb 4 (by omega) b4 0x10#24 (by decide), hb 5 (by omega) b5 0x20#24 (by decide),
    hb 6 (by omega) b6 0x40#24 (by decide), hb 7 (by omega) b7 0x80#24 (by decide)]
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => simp
  | n + 8 => simp

theorem packEv8_or_bit (b0 b1 b2 b3 b4 b5 b6 b7 : Bool) :
    (packEv8 b0 b1 b2 b3 b4 b5 b6 b7 ||| 0x01#24 = packEv8 true b1 b2 b3 b4 b5 b6 b7) ∧
    (packEv8 b0 b1 b2 b3 b4 b5 b6 b7 ||| 0x02#24 = packEv8 b0 true b2 b3 b4 b5 b6 b7) ∧
    (packEv8 b0 b1 b2 b3 b4 b5 b6 b7 ||| 0x04#24 = packEv8 b0 b1 true b3 b4 b5 b6 b7) ∧
    (packEv8 b0 b1 b2 b3 b4 b5 b6 b7 ||| 0x08#24 = packEv8 b0 b1 b2 true b4 b5 b6 b7) ∧
    (packEv8 b0 b1 b2 b3 b4 b5 b6 b7 ||| 0x10#24 = packEv8 b0 b1 b2 b3 true b5 b6 b7) ∧
    (packEv8 b0 b1 b2 b3 b4 b5 b6 b7 ||| 0x20#24 = packEv8 b0 b1 b2 b3 b4 true b6 b7) ∧
    (packEv8 b0 b1 b2 b3 b4 b5 b6 b7 ||| 0x40#24 = packEv8 b0 b1 b2 b3 b4 b5 true b7) ∧
    (packEv8 b0 b1 b2 b3 b4 b5 b6 b7 ||| 0x80#24 = packEv8 b0 b1 b2 b3 b4 b5 b6 true) ∧
    (packEv8 b0 b1 b2 b3 b4 b5 b6 b7 &&& ~~~0x87#24 =
      packEv8 false false false b3 b4 b5 b6 false) ∧
    (packEv8 b0 b1 b2 b3 b4 b5 b6 b7 &&& ~~~0x78#24 =
      packEv8 b0 b1 b2 false false false false b7) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, packEv8_getLsbD]
    match i, hi with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => simp
    | n + 8, _ =>
      simp only [Bool.false_or, Bool.false_and]
      try exact bv24_lt256_getLsbD _ (by decide) n

theorem packEv8_wait_iff (b0 b1 b2 b3 b4 b5 b6 b7 : Bool) :
    ((0x01#32 &&& (0#8 ++ packEv8 b0 b1 b2 b3 b4 b5 b6 b7)) ≠ 0#32 ↔ b0 = true) ∧
    ((0x02#32 &&& (0#8 ++ packEv8 b0 b1 b2 b3 b4 b5 b6 b7)) ≠ 0#32 ↔ b1 = true) ∧
    ((0x04#32 &&& (0#8 ++ packEv8 b0 b1 b2 b3 b4 b5 b6 b7)) ≠ 0#32 ↔ b2 = true) ∧
    ((0x08#32 &&& (0#8 ++ packEv8 b0 b1 b2 b3 b4 b5 b6 b7)) ≠ 0#32 ↔ b3 = true) ∧
    ((0x10#32 &&& (0#8 ++ packEv8 b0 b1 b2 b3 b4 b5 b6 b7)) ≠ 0#32 ↔ b4 = true) ∧
    ((0x20#32 &&& (0#8 ++ packEv8 b0 b1 b2 b3 b4 b5 b6 b7)) ≠ 0#32 ↔ b5 = true) ∧
    ((0x40#32 &&& (0#8 ++ packEv8 b0 b1 b2 b3 b4 b5 b6 b7)) ≠ 0#32 ↔ b6 = true) ∧
    ((0x80#32 &&& (0#8 ++ packEv8 b0 b1 b2 b3 b4 b5 b6 b7)) ≠ 0#32 ↔ b7 = true) := by
  have hbit : ∀ (k : Nat) (_ : k < 8) (m : BitVec 32),
      (∀ i, i < 32 → m.getLsbD i = decide (i = k)) →
      ((m &&& (0#8 ++ packEv8 b0 b1 b2 b3 b4 b5 b6 b7)) ≠ 0#32 ↔
        (packEv8 b0 b1 b2 b3 b4 b5 b6 b7).getLsbD k = true) := by
    intro k hk m hm
    constructor
    · intro hne
      refine Classical.byContradiction fun hfl => ?_
      have hkf : (packEv8 b0 b1 b2 b3 b4 b5 b6 b7).getLsbD k = false :=
        Bool.eq_false_iff.mpr hfl
      apply hne
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero, hm i hi]
      by_cases hik : i = k
      · subst hik
        simp only [decide_true, Bool.true_and, BitVec.getLsbD_append, show i < 24 by omega,
          ↓reduceIte, hkf]
      · simp [hik]
    · intro htr heq
      have h0 := congrArg (fun x => x.getLsbD k) heq
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero, hm k (by omega), decide_true,
        Bool.true_and, BitVec.getLsbD_append, show k < 24 by omega, ↓reduceIte, htr] at h0
      cases h0
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h := hbit 0 (by omega) 0x01#32 (by decide)
    rwa [packEv8_getLsbD] at h
  · have h := hbit 1 (by omega) 0x02#32 (by decide)
    rwa [packEv8_getLsbD] at h
  · have h := hbit 2 (by omega) 0x04#32 (by decide)
    rwa [packEv8_getLsbD] at h
  · have h := hbit 3 (by omega) 0x08#32 (by decide)
    rwa [packEv8_getLsbD] at h
  · have h := hbit 4 (by omega) 0x10#32 (by decide)
    rwa [packEv8_getLsbD] at h
  · have h := hbit 5 (by omega) 0x20#32 (by decide)
    rwa [packEv8_getLsbD] at h
  · have h := hbit 6 (by omega) 0x40#32 (by decide)
    rwa [packEv8_getLsbD] at h
  · have h := hbit 7 (by omega) 0x80#32 (by decide)
    rwa [packEv8_getLsbD] at h

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlDsa4Bio
