/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_4Bio.ProtocolWave
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines.CoreRefinesBioMachine
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_4Bio.DriverHelpers
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_4Bio.Core0SafeGcd
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_4Bio.Core1SafeGcd
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_4Bio.Core2SafeGcd
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_4Bio.Core3Driver

/-!
# End-to-End 4-Core X25519 BIO Verification (`X25519_4Bio.EndToEnd`)

Composes all 4 linked RV32IMC+Zmmul+BIO firmware images (`x25519_4core_c{0,1,2,3}`):
1. Per-core full-program `CoreIoExec` theorems (`core0..3_full_exec`),
2. Arbitrary-interleaving 11-bit event & FIFO ordering (`x4TokOrder`, `x4_done_fifo2_fifo3`),
3. Unconditional RFC 7748 word-level equivalence (`protocol4Out_eq_x25519Spec`), and
4. Secret-independent 76,655-token IO wave expansion (`x4IoWave`, `expandWave`)

into a complete **ZERO-`.host _`**, **ZERO-hypothesis**, **ZERO-Kraken-TCB** verification suite:
- `x25519_4bio_kahnSpec`: complete `Kahn4CoreSpec` for `x25519_4bio` (`mask = 15#4`),
- `x25519_4bio_contract`: full `BioSystemX25519Contract .x25519_4bio`,
- `x25519_4bio_safely`: arbitrary-interleaving `Safely` theorem over `BioSystem`,
- `x25519_4bio_fair_terminates`: `LiveRank` (`WeakFairOn` → `LeadsTo`) fair termination,
- `x25519_4bio_reaches_spec`: constructive `.coreStep`-only `BioSystemSteps` witness reaching
  `Core4Done`, `FIFO2 = x25519SpecWords k u`, `FIFO3.length = 1`, and preserved IMEMs,
- `x25519_4bio_constant_time`: uniform secret-independent PC traces & step count on all 4 cores,
- `x25519_4bio_qPicoRv32_core_lift`: fabricated 1,202-FF Quartz `qPicoRv32` RTL streaming lift.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_4Bio

open Kraken
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32 (PicoRv32State)
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency

/-! ## 1. Helper Lemmas & Per-Core Indexed Execution -/

private theorem targetImems_x25519_4bio_iff (imems : Vec4 Imem) :
    (∀ cid : CoreId, ImemMatchesImage (imems.get cid) (imgOfCore cid)) ↔
      TargetImemsLoaded .x25519_4bio imems := by
  constructor
  · intro h cid img hImg
    rcases fin4_cases cid with rfl | rfl | rfl | rfl
    · cases hImg; exact h 0
    · cases hImg; exact h 1
    · cases hImg; exact h 2
    · cases hImg; exact h 3
  · intro h cid
    rcases fin4_cases cid with rfl | rfl | rfl | rfl
    · exact h 0 x25519_4core_c0 rfl
    · exact h 1 x25519_4core_c1 rfl
    · exact h 2 x25519_4core_c2 rfl
    · exact h 3 x25519_4core_c3 rfl

private theorem feedX25519Inputs_props (inp : List (BitVec 32) × List (BitVec 32))
    (bio0 : BioSystem) (hI : inp.1.length = 8 ∧ inp.2.length = 8)
    (hR : CryptoBioReadyState 15#4 (TargetImemsLoaded .x25519_4bio) bio0) :
    let bio1 := feedX25519Inputs inp bio0
    bio1.cores = bio0.cores ∧
    bio1.coreEnabled = bio0.coreEnabled ∧
    bio1.shared.imems = bio0.shared.imems ∧
    bio1.shared.eventBits = 0#24 ∧
    bio1.shared.fifoEvents = {} ∧
    (bio1.shared.fifos.get 0).entries = inp.1 ∧
    (bio1.shared.fifos.get 1).entries = inp.2 ∧
    (bio1.shared.fifos.get 2).entries = [] ∧
    (bio1.shared.fifos.get 3).entries = [] := by
  have hPushFrame : ∀ (s : BioSystem) (fid : FifoId) (ws : List (BitVec 32)),
      (hostPushFifoWords s fid ws).shared.eventBits = s.shared.eventBits ∧
      (hostPushFifoWords s fid ws).shared.fifoEvents = s.shared.fifoEvents := by
    intro s fid ws
    induction ws generalizing s with
    | nil => exact ⟨rfl, rfl⟩
    | cons w rest ih => exact ih (hostPushFifo s fid w)
  have hf0 : (bio0.shared.fifos.get ⟨0, by decide⟩).entries = [] := hR.2.2.2.1 0
  have hf1 : (bio0.shared.fifos.get ⟨1, by decide⟩).entries = [] := hR.2.2.2.1 1
  have hf2 : (bio0.shared.fifos.get 2).entries = [] := hR.2.2.2.1 2
  have hf3 : (bio0.shared.fifos.get 3).entries = [] := hR.2.2.2.1 3
  have hcap0 :
      (bio0.shared.fifos.get ⟨0, by decide⟩).entries.length + inp.1.length ≤ bioFifoDepth := by
    rw [hf0, hI.1]; decide
  obtain ⟨h0e, h0o, h0c, h0en, h0im⟩ := hostPushFifoWords_entries bio0 ⟨0, by decide⟩ inp.1 hcap0
  let mid := hostPushFifoWords bio0 ⟨0, by decide⟩ inp.1
  have hmid1 : (mid.shared.fifos.get ⟨1, by decide⟩).entries = [] := by
    rw [h0o ⟨1, by decide⟩ (by decide), hf1]
  have hcap1 :
      (mid.shared.fifos.get ⟨1, by decide⟩).entries.length + inp.2.length ≤ bioFifoDepth := by
    rw [hmid1, hI.2]; decide
  obtain ⟨h1e, h1o, h1c, h1en, h1im⟩ := hostPushFifoWords_entries mid ⟨1, by decide⟩ inp.2 hcap1
  have hfr0 := hPushFrame bio0 ⟨0, by decide⟩ inp.1
  have hfr1 := hPushFrame mid ⟨1, by decide⟩ inp.2
  refine ⟨h1c.trans h0c, h1en.trans h0en, h1im.trans h0im,
    (hfr1.1.trans hfr0.1).trans hR.2.2.2.2.1,
    (hfr1.2.trans hfr0.2).trans hR.2.2.2.2.2.1,
    by
      change ((feedX25519Inputs inp bio0).shared.fifos.get ⟨0, by decide⟩).entries = inp.1
      rw [feedX25519Inputs, h1o ⟨0, by decide⟩ (by decide)]
      change ((hostPushFifoWords bio0 ⟨0, by decide⟩ inp.1).shared.fifos.get
        ⟨0, by decide⟩).entries = inp.1
      rw [h0e, hf0, List.nil_append],
    by
      change ((hostPushFifoWords mid ⟨1, by decide⟩ inp.2).shared.fifos.get
        ⟨1, by decide⟩).entries = inp.2
      rw [h1e, hmid1, List.nil_append],
    by rw [feedX25519Inputs, h1o 2 (by decide), h0o 2 (by decide), hf2],
    by rw [feedX25519Inputs, h1o 3 (by decide), h0o 3 (by decide), hf3]⟩

private theorem x4_core_full_exec (inp : List (BitVec 32) × List (BitVec 32))
    (hI : inp.1.length = 8 ∧ inp.2.length = 8) (cid : CoreId) :
    CoreIoExec cid (x4FullTr inp.1 inp.2 cid)
      (fun c im => coreImemLoaded cid im ∧ c.trapped = false ∧
        c.pendingWb = none ∧ c.pc = 0#32)
      (fun c im => CoreEndState cid c im ∧ c.pc = x4EndPc cid) := by
  refine coreIoExec_of_forall fun c0 im0 ⟨hld, hnt, hnp, hpc⟩ => ?_
  rcases fin4_cases cid with rfl | rfl | rfl | rfl
  · exact core0_full_exec inp.1 inp.2 hI.1 hI.2 c0 im0 hld hnt hnp hpc
  · exact core1_full_exec inp.1 inp.2 hI.1 hI.2 c0 im0 hld hnt hnp hpc
  · exact core2_full_exec inp.1 inp.2 hI.2 c0 im0 hld hnt hnp hpc
  · exact core3_full_exec inp.1 inp.2 hI.2 c0 im0 hld hnt hnp hpc

private theorem x4_core_indexed_exists (inp : List (BitVec 32) × List (BitVec 32))
    (cid : CoreId) :
    ∃ InvAt : Nat → BioCoreState → Imem → Prop,
      (inp.1.length = 8 ∧ inp.2.length = 8) →
      (∀ c im, coreImemLoaded cid im → c.trapped = false → c.pendingWb = none → c.pc = 0#32 →
        ImemMatchesImage im (imgOfCore cid) → InvAt 0 c im) ∧
      (∀ k c im, k ≤ (x4FullTr inp.1 inp.2 cid).length → InvAt k c im →
        ImemMatchesImage im (imgOfCore cid)) ∧
      (∀ c im, InvAt (x4FullTr inp.1 inp.2 cid).length c im →
        CoreEndState cid c im ∧ c.pc = x4EndPc cid) ∧
      (∀ (k : Nat) (hk : k < (x4FullTr inp.1 inp.2 cid).length) c im sh,
        InvAt k c im → sh.imems.get cid = im →
        c.pc = ((x4FullTr inp.1 inp.2 cid)[k]'hk).1 ∧ c.trapped = false ∧
        NoQuantumAccess cid c sh ∧ NoGpioAccess cid c sh ∧
        IoStepMatches cid ((x4FullTr inp.1 inp.2 cid)[k]'hk).2 c sh (InvAt (k + 1))) := by
  by_cases hI : inp.1.length = 8 ∧ inp.2.length = 8
  · obtain ⟨InvAt, h0, hIm, hEnd, hStep⟩ :=
      coreIoExec_to_indexed_imem (x4_core_full_exec inp hI cid)
    exact ⟨InvAt, fun _ =>
      ⟨fun c im h1 h2 h3 h4 h5 => h0 c im ⟨h1, h2, h3, h4⟩ h5, hIm, hEnd, hStep⟩⟩
  · exact ⟨fun _ _ _ => False, fun h => absurd h hI⟩

private noncomputable def x4CoreAt (inp : List (BitVec 32) × List (BitVec 32))
    (cid : CoreId) : Nat → BioCoreState → Imem → Prop :=
  Classical.choose (x4_core_indexed_exists inp cid)

private theorem x4FullTr0_last_io (k u : List (BitVec 32)) :
    ∃ pc op, isIoOp op = true ∧
      x4FullTr k u 0 = (x4FullTr k u 0).dropLast ++ [(pc, op)] := by
  have hDropApp : ∀ {α : Type} (xs : List α) (x : α), (xs ++ [x]).dropLast = xs := by
    intro α xs x
    induction xs with
    | nil => rfl
    | cons a as ih =>
      dsimp only [List.cons_append, List.dropLast]
      cases as with
      | nil => rfl
      | cons b bs =>
        exact congrArg (a :: ·) ih
  have hTail : ∃ pref, x4FullTr k u 0 = pref ++ [(0x0f0a#32, .halt)] := by
    have hApp2 : ∀ {α : Type} (xs : List α) (a b : α),
        xs ++ [a, b] = (xs ++ [a]) ++ [b] := fun xs a b => by
      simp [List.append_assoc]
    unfold x4FullTr c0FullTr c0SgLastAndOutTr c0SgLastAndOutTrOf
    dsimp only
    rw [← List.append_assoc, ← List.append_assoc, ← List.append_assoc, ← List.append_assoc,
      hApp2]
    exact ⟨_, rfl⟩
  obtain ⟨pref, hEq⟩ := hTail
  refine ⟨0x0f0a#32, .halt, rfl, ?_⟩
  rw [hEq, hDropApp]

private theorem ioPosVec_zero (tr : CoreId → List (BitVec 32 × BioIoOp)) :
    ioPosVec tr ⟨0, 0, 0, 0⟩ = ⟨0, 0, 0, 0⟩ := by
  simp only [ioPosVec, ioPos, Vec4.get, fid0_val, fid1_val, fid2_val, fid3_val,
    List.take_zero, List.map_nil, List.countP_nil]

private theorem x4_comm_init (inp : List (BitVec 32) × List (BitVec 32)) (bio0 : BioSystem)
    (hI : inp.1.length = 8 ∧ inp.2.length = 8)
    (hR : CryptoBioReadyState 15#4 (TargetImemsLoaded .x25519_4bio) bio0) :
    TokCommInv (x4Stream inp.1 inp.2) x4InitFifoLens x4Toks x4TokOrder (x4FullTr inp.1 inp.2)
      ⟨0, 0, 0, 0⟩ (feedX25519Inputs inp bio0).shared := by
  have hp := feedX25519Inputs_props inp bio0 hI hR
  unfold TokCommInv
  rw [ioPosVec_zero, hp.2.2.2.1, hp.2.2.2.2.1]
  refine ⟨?_, x4TokOrder.ord_init, rfl⟩
  intro fid
  have hPush0 : totPush x4InitFifoLens x4Toks ⟨0, 0, 0, 0⟩ fid = x4InitFifoLens.get fid := by
    simp only [totPush, Vec4.get, fid0_val, fid1_val, fid2_val, fid3_val,
      List.take_zero, countTokPush, Nat.add_zero]
  have hPop0 : totPop x4Toks ⟨0, 0, 0, 0⟩ fid = 0 := by
    simp only [totPop, Vec4.get, fid0_val, fid1_val, fid2_val, fid3_val,
      List.take_zero, countTokPop]
  rw [hPush0, hPop0]
  rcases fin4_cases fid with rfl | rfl | rfl | rfl
  · have hE0 : ((feedX25519Inputs inp bio0).shared.fifos.get 0).entries = inp.1 := hp.2.2.2.2.2.1
    refine ⟨Nat.zero_le _, by rw [hE0, hI.1]; rfl, by rw [hE0, hI.1]; decide, fun i hi => ?_⟩
    have hi8 : i < 8 := by rw [hE0, hI.1] at hi; exact hi
    have hgetS : (x4Stream inp.1 inp.2 0).getD (0 + i) none = some (inp.1[i]'(by omega)) := by
      unfold x4Stream
      simp only [Nat.zero_add, fid0_val, List.append_assoc]
      have hlenM : (inp.1.map some).length = 8 := by simp [hI.1]
      rw [List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by simp only [List.length_append, hlenM]; omega),
        Option.getD_some, List.getElem_append_left (by omega), List.getElem_map]
    rw [hgetS]
    simp only [hE0]
  · have hE1 : ((feedX25519Inputs inp bio0).shared.fifos.get 1).entries = inp.2 := hp.2.2.2.2.2.2.1
    refine ⟨Nat.zero_le _, by rw [hE1, hI.2]; rfl, by rw [hE1, hI.2]; decide, fun i hi => ?_⟩
    have hi8 : i < 8 := by rw [hE1, hI.2] at hi; exact hi
    have hgetS : (x4Stream inp.1 inp.2 1).getD (0 + i) none = some (inp.2[i]'(by omega)) := by
      unfold x4Stream
      simp only [Nat.zero_add, fid1_val, List.map_append, List.append_assoc]
      have hlenM : (inp.2.map some).length = 8 := by simp [hI.2]
      rw [List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by simp only [List.length_append, hlenM]; omega),
        Option.getD_some, List.getElem_append_left (by omega), List.getElem_map]
    rw [hgetS]
    simp only [hE1]
  · have hE2 : ((feedX25519Inputs inp bio0).shared.fifos.get 2).entries = [] := hp.2.2.2.2.2.2.2.1
    refine ⟨Nat.zero_le _, by rw [hE2]; rfl, by rw [hE2]; decide, fun i hi => ?_⟩
    rw [hE2] at hi
    exact absurd hi (Nat.not_lt_zero _)
  · have hE3 : ((feedX25519Inputs inp bio0).shared.fifos.get 3).entries = [] := hp.2.2.2.2.2.2.2.2
    refine ⟨Nat.zero_le _, by rw [hE3]; rfl, by rw [hE3]; decide, fun i hi => ?_⟩
    rw [hE3] at hi
    exact absurd hi (Nat.not_lt_zero _)

private theorem protocol4Out_eq_x25519SpecWords {k u : List (BitVec 32)}
    (hk : k.length = 8) (hu : u.length = 8) :
    protocol4Out k u = x25519SpecWords k u := by
  unfold x25519SpecWords
  have h := protocol4Out_eq_x25519Spec (VexPerspective.words32ToBytes k)
    (VexPerspective.words32ToBytes u)
    (by rw [VexPerspective.words32ToBytes_length, hk])
    (by rw [VexPerspective.words32ToBytes_length, hu])
  rwa [VexPerspective.bytesToWords32_words32ToBytes,
    VexPerspective.bytesToWords32_words32ToBytes] at h

/-! ## 2. Complete `Kahn4CoreSpec` & `BioSystemX25519Contract` (`x25519_4bio`) -/

@[expose] public section

/-- Secret-independent full instruction-level `.coreStep` schedule for `x25519_4bio`. -/
noncomputable def x4WaveSched : List CoreId :=
  expandWave x4FullFlags x4IoWave ⟨0, 0, 0, 0⟩

end

public section

/-- **Complete 4-Core X25519 `Kahn4CoreSpec` (`x25519_4bio_kahnSpec`):**
Unconditionally connects all 4 linked RV32IMC+Zmmul+BIO binaries (`x25519_4core_c{0,1,2,3}`),
arbitrary-interleaving 11-bit event & FIFO ordering, and RFC 7748 `x25519SpecWords`. -/
noncomputable def x25519_4bio_kahnSpec :
    Kahn4CoreSpec (List (BitVec 32) × List (BitVec 32))
      (TargetImemsLoaded .x25519_4bio)
      (fun inp => inp.1.length = 8 ∧ inp.2.length = 8)
      feedX25519Inputs
      (fun inp => x25519SpecWords inp.1 inp.2) where
  coreImemOk cid im := ImemMatchesImage im (imgOfCore cid)
  imemPred_iff := targetImems_x25519_4bio_iff
  feed_frame inp bio0 hI hR :=
    let hp := feedX25519Inputs_props inp bio0 hI hR
    ⟨hp.1, hp.2.1, hp.2.2.1⟩
  pcs := x4FullPcs
  endPc := x4EndPc
  tr inp cid := x4FullTr inp.1 inp.2 cid
  tr_pcs inp cid hI := x4FullTr_pcs inp.1 inp.2 hI.1 hI.2 cid
  coreAt := x4CoreAt
  coreAt_init inp bio0 cid hI hR := by
    have hSpec := Classical.choose_spec (x4_core_indexed_exists inp cid) hI
    have hp := feedX25519Inputs_props inp bio0 hI hR
    have hEnMask : (15#4).getLsbD cid.val = true := by
      rcases fin4_cases cid with rfl | rfl | rfl | rfl <;> decide
    have hCore0 := hR.2.1 cid hEnMask
    have hImM : ImemMatchesImage ((feedX25519Inputs inp bio0).shared.imems.get cid)
        (imgOfCore cid) := by
      rw [hp.2.2.1]
      exact (targetImems_x25519_4bio_iff _).mpr hR.2.2.2.2.2.2 cid
    have hLd := coreImemLoaded_of_imemMatchesImage cid hImM
    rw [hp.1]
    exact hSpec.1 _ _ hLd hCore0.2.1 hCore0.2.2.1 hCore0.1 hImM
  coreAt_imem inp cid k c im hI hle hAt :=
    (Classical.choose_spec (x4_core_indexed_exists inp cid) hI).2.1 k c im hle hAt
  coreAt_step inp cid k hk c im sh hI hAt hIm :=
    (Classical.choose_spec (x4_core_indexed_exists inp cid) hI).2.2.2 k hk c im sh hAt hIm
  coreAt_end inp cid c im hI hAt :=
    (Classical.choose_spec (x4_core_indexed_exists inp cid) hI).2.2.1 c im hAt
  commInv inp p sh :=
    TokCommInv (x4Stream inp.1 inp.2) x4InitFifoLens x4Toks x4TokOrder (x4FullTr inp.1 inp.2) p sh
  comm_eq inp p sh₁ sh₂ :=
    tokCommInv_eq (x4Stream inp.1 inp.2) x4InitFifoLens x4Toks x4TokOrder (x4FullTr inp.1 inp.2)
      p sh₁ sh₂
  comm_init := x4_comm_init
  comm_step inp p sh cid hk hI hInv :=
    tokCommInv_step (x4Stream inp.1 inp.2) x4InitFifoLens x4Toks x4TokOrder (x4FullTr inp.1 inp.2)
      (x4TokListMatch inp.1 inp.2 hI.1 hI.2) (x4FullTr0_last_io inp.1 inp.2) p sh cid hk hInv
  comm_done_out inp p sh hI _ hp0 hInv := by
    have hDone := x4_done_fifo2_fifo3 hI.1 hI.2 hInv hp0
    rwa [protocol4Out_eq_x25519SpecWords hI.1 hI.2] at hDone
  waveSched := x4WaveSched
  wave_unblocked inp hI := by
    have hZ := ioPosVec_zero (x4FullTr inp.1 inp.2)
    exact (expandWave_spec (x4Stream inp.1 inp.2) x4InitFifoLens x4Toks x4TokOrder
      (x4FullTr inp.1 inp.2) x4FullFlags
      (x4FullTr_ioFlags inp.1 inp.2 hI.1 hI.2)
      (x4TokListMatch inp.1 inp.2 hI.1 hI.2)
      x4IoWave ⟨0, 0, 0, 0⟩
      (fun cid => by rcases fin4_cases cid with rfl | rfl | rfl | rfl <;> exact Nat.zero_le _)
      (hZ ▸ x4IoWave_unblocked)).1
  wave_reaches_c0_end := by
    let z8 : List (BitVec 32) := List.replicate 8 0#32
    have hz8 : z8.length = 8 := rfl
    have hZ := ioPosVec_zero (x4FullTr z8 z8)
    have hExp := expandWave_spec (x4Stream z8 z8) x4InitFifoLens x4Toks x4TokOrder
      (x4FullTr z8 z8) x4FullFlags
      (x4FullTr_ioFlags z8 z8 hz8 hz8)
      (x4TokListMatch z8 z8 hz8 hz8)
      x4IoWave ⟨0, 0, 0, 0⟩
      (fun cid => by rcases fin4_cases cid with rfl | rfl | rfl | rfl <;> exact Nat.zero_le _)
      (hZ ▸ x4IoWave_unblocked)
    have hIo0 : ioPos (x4FullTr z8 z8 0) ((schedProgress x4WaveSched ⟨0, 0, 0, 0⟩).get 0) =
        (ioOps (x4FullTr z8 z8 0)).length := by
      have hPos := congrArg (fun v : Vec4 Nat => v.get 0) hExp.2.2
      rw [ioPosVec_get, hZ, x4IoWave_progress] at hPos
      have hMatch0 := (x4TokListMatch z8 z8 hz8 hz8 0).1
      rw [← hMatch0, x4Toks_length]
      exact hPos
    have hEqLen := eq_length_of_ioPos_full (x4FullTr0_last_io z8 z8) (hExp.2.1 0) hIo0
    have hPcs := x4FullTr_pcs z8 z8 hz8 hz8 0
    have hLenPcs : (x4FullPcs 0).length = (x4FullTr z8 z8 0).length := by
      rw [← hPcs, List.length_map]
    exact hEqLen.trans hLenPcs.symm

/-- **Top-Level Zero-Kraken-TCB `BioSystemX25519Contract` for `x25519_4bio`:**
Unconditionally certifies safety under arbitrary `IsCryptoEnvBioEvent` interleaving,
IMEM preservation, zero pre-halt traps, constructive `.coreStep`-only reachability to exact
RFC 7748 output `x25519SpecWords k u` in FIFO2 + 1-word cycle count in FIFO3, and timing-only
constant-time (identical PC traces across all 4 cores). ZERO `.host _` events, ZERO hypotheses! -/
noncomputable def x25519_4bio_contract : BioSystemX25519Contract .x25519_4bio :=
  mkKahn4CoreBioContract x25519_4bio_kahnSpec

end

private theorem pairProj_eq {α β γ : Type} (g : α → β → γ) (a : α) (b : β) :
    g (a, b).1 (a, b).2 = g a b := rfl

public section

/-- **Arbitrary-Interleaving `Safely` Theorem for `x25519_4bio` (`mask = 15#4`):**
ZERO `.host _` events, ZERO hypotheses, ZERO Kraken TCB types. -/
theorem x25519_4bio_safely {k u : List (BitVec 32)} {bio0 : BioSystem}
    (hk : k.length = 8) (hu : u.length = 8)
    (hR : CryptoBioReadyState 15#4 (TargetImemsLoaded .x25519_4bio) bio0) :
    Safely cryptoEnvStepTrans
      (fun bio => Core4Done bio ∧
        (bio.shared.fifos.get ⟨2, by decide⟩).entries = x25519SpecWords k u ∧
        (bio.shared.fifos.get ⟨3, by decide⟩).entries.length = 1)
      (feedX25519Inputs (k, u) bio0) := by
  have h := kahn4Core_safely x25519_4bio_kahnSpec (inp := (k, u)) ⟨hk, hu⟩ hR
  rwa [pairProj_eq x25519SpecWords k u] at h

end

section Kahn4Helpers

variable {Inp : Type} {imemPred : Vec4 Imem → Prop} {validInp : Inp → Prop}
  {feedInputs : Inp → BioSystem → BioSystem} {expectedOut : Inp → List (BitVec 32)}
  (spec : Kahn4CoreSpec Inp imemPred validInp feedInputs expectedOut)

private def kahn4SchedPcTrace (cid : CoreId) : List CoreId → Vec4 Nat → List (BitVec 32)
  | [], p =>
    [if hk : p.get cid < (spec.pcs cid).length then (spec.pcs cid)[p.get cid]'hk
     else spec.endPc cid]
  | c :: rest, p =>
    (if hk : p.get cid < (spec.pcs cid).length then (spec.pcs cid)[p.get cid]'hk
     else spec.endPc cid) ::
      kahn4SchedPcTrace cid rest (p.set c (p.get c + 1))

private theorem kahn4At_pc_aux {inp : Inp} {p : Vec4 Nat} {bio : BioSystem}
    (h : Kahn4At spec inp p bio) (cid : CoreId) :
    (bio.cores.get cid).pc =
      if hk : p.get cid < (spec.pcs cid).length then (spec.pcs cid)[p.get cid]'hk
      else spec.endPc cid := by
  have hm := spec.tr_pcs inp cid h.1
  have hlen : (spec.tr inp cid).length = (spec.pcs cid).length := by
    rw [← hm, List.length_map]
  have hle := h.2.2.1 cid
  by_cases hk : p.get cid < (spec.pcs cid).length
  · have hk' : p.get cid < (spec.tr inp cid).length := by omega
    have hst := spec.coreAt_step inp cid (p.get cid) hk' (bio.cores.get cid)
      (bio.shared.imems.get cid) bio.shared h.1 (h.2.2.2.2 cid) rfl
    have hpcEq : ((spec.tr inp cid)[p.get cid]'hk').1 = (spec.pcs cid)[p.get cid]'hk := by
      have h1 : ((spec.tr inp cid).map Prod.fst)[p.get cid]'(by simp; exact hk') =
          ((spec.tr inp cid)[p.get cid]'hk').1 := List.getElem_map ..
      simpa only [hm] using h1.symm
    simp only [hk, ↓reduceDIte]
    exact hst.1.trans hpcEq
  · have heq : p.get cid = (spec.tr inp cid).length := by omega
    have hend := spec.coreAt_end inp cid (bio.cores.get cid)
      (bio.shared.imems.get cid) h.1 (heq ▸ h.2.2.2.2 cid)
    simp only [hk, ↓reduceDIte]
    exact hend.2

private theorem kahn4At_unblocked_step_aux {inp : Inp} {p : Vec4 Nat} {bio : BioSystem}
    (h : Kahn4At spec inp p bio) (cid : CoreId) (clk : BitVec 30)
    (hk : p.get cid < (spec.tr inp cid).length)
    (hunb : match ((spec.tr inp cid)[p.get cid]'hk).2 with
      | .fifoPush fid _ | .fifoPushAny fid => (bio.shared.fifos.get fid).writable = true
      | .fifoPop fid _ => (bio.shared.fifos.get fid).readable = true
      | .evWait mask => (mask &&& bio.shared.aggregatedEvents) ≠ 0#32
      | _ => True) :
    Kahn4At spec inp (p.set cid (p.get cid + 1)) (stepSystem bio (.coreStep cid clk)).1 := by
  have hen : bio.coreEnabled.get cid = true := by
    rw [h.2.1]; rcases fin4_cases cid with rfl | rfl | rfl | rfl <;> rfl
  have hstep := spec.coreAt_step inp cid (p.get cid) hk (bio.cores.get cid)
    (bio.shared.imems.get cid) bio.shared h.1 (h.2.2.2.2 cid) rfl
  have hcm := spec.comm_step inp p bio.shared cid hk h.1 h.2.2.2.1
  have hle' : ∀ c : CoreId, (p.set cid (p.get cid + 1)).get c ≤ (spec.tr inp c).length :=
    fun c => by
    by_cases hc : c = cid
    · subst hc; rw [Vec4.get_set_same]; omega
    · rw [Vec4.get_set_of_ne _ (Ne.symm hc)]; exact h.2.2.1 c
  have hsys : (stepSystem bio (.coreStep cid clk)).1 =
      let r := stepCore cid (bio.cores.get cid) bio.shared { clkCount := clk }
      { bio with cores := bio.cores.set cid r.1, shared := r.2.1 } := by
    simp [stepSystem, hen]
  have hother : ∀ (c' : BioCoreState) (sh' : BioSharedState),
      (∀ o : CoreId, o ≠ cid → sh'.imems.get o = bio.shared.imems.get o) →
      spec.coreAt inp cid (p.get cid + 1) c' (sh'.imems.get cid) →
      ∀ o : CoreId, spec.coreAt inp o ((p.set cid (p.get cid + 1)).get o)
        ((bio.cores.set cid c').get o) (sh'.imems.get o) := by
    intro c' sh' ho hself o
    by_cases eqo : o = cid
    · subst eqo; simpa [Vec4.get_set_same] using hself
    · rw [Vec4.get_set_of_ne _ (Ne.symm eqo), Vec4.get_set_of_ne _ (Ne.symm eqo), ho o eqo]
      exact h.2.2.2.2 o
  rw [hsys]
  rcases hstep with ⟨_, _, _, _, hio⟩
  generalize hop : ((spec.tr inp cid)[p.get cid]'hk).2 = op at hio hcm hunb
  cases op with
  | pure =>
    obtain ⟨c', im', hst, _, hm'⟩ := hio { clkCount := clk }
    rw [hst]
    exact ⟨h.1, h.2.1, hle',
      spec.comm_eq inp _ bio.shared _ ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ hcm,
      hother c' _ (fun o hne => Vec4.get_set_of_ne _ (Ne.symm hne) im')
        (by simpa [Vec4.get_set_same] using hm')⟩
  | readClk =>
    obtain ⟨c', hst, hm'⟩ := hio { clkCount := clk }
    rw [hst]
    exact ⟨h.1, h.2.1, hle', hcm, hother c' _ (fun _ _ => rfl) hm'⟩
  | fifoPush fid val =>
    obtain ⟨c', hst, hm'⟩ := hio.2 hunb { clkCount := clk }
    rw [hst]
    exact ⟨h.1, h.2.1, hle', hcm hunb, hother c' _ (fun _ _ => rfl) hm'⟩
  | fifoPushAny fid =>
    obtain ⟨c', val, hst, hm'⟩ := hio.2 hunb { clkCount := clk }
    rw [hst]
    exact ⟨h.1, h.2.1, hle', hcm hunb val, hother c' _ (fun _ _ => rfl) hm'⟩
  | fifoPop fid val =>
    obtain ⟨⟨rest, hent⟩, hcm'⟩ := hcm hunb
    obtain ⟨c', hst, hm'⟩ := hio.2 rest hent { clkCount := clk }
    rw [hst]
    exact ⟨h.1, h.2.1, hle', hcm', hother c' _ (fun _ _ => rfl) hm'⟩
  | evSet mask =>
    obtain ⟨c', hst, hm'⟩ := hio { clkCount := clk }
    rw [hst]
    exact ⟨h.1, h.2.1, hle', hcm, hother c' _ (fun _ _ => rfl) hm'⟩
  | evClr mask =>
    obtain ⟨c', hst, hm'⟩ := hio { clkCount := clk }
    rw [hst]
    exact ⟨h.1, h.2.1, hle', hcm, hother c' _ (fun _ _ => rfl) hm'⟩
  | evWait mask =>
    obtain ⟨c', hst, hm'⟩ := hio.2 hunb { clkCount := clk }
    rw [hst]
    exact ⟨h.1, h.2.1, hle', hcm hunb, hother c' _ (fun _ _ => rfl) hm'⟩
  | halt =>
    obtain ⟨hst, hm'⟩ := hio { clkCount := clk }
    rw [hst]
    exact ⟨h.1, h.2.1, hle', hcm.2.2, hother _ _ (fun _ _ => rfl) hm'⟩

private theorem kahn4_runTrace_sched {inp : Inp} (sched : List CoreId) (p : Vec4 Nat)
    (bio : BioSystem) (h : Kahn4At spec inp p bio)
    (hunb : SchedUnblocked (spec.tr inp) (spec.commInv inp) sched p) :
    Kahn4At spec inp (schedProgress sched p)
      (runTrace bio (sched.map fun c => .coreStep c 0#30)) ∧
    ∀ cid : CoreId,
      corePcTrace cid bio (sched.map fun c => .coreStep c 0#30) =
        kahn4SchedPcTrace spec cid sched p := by
  induction sched generalizing p bio with
  | nil =>
    exact ⟨h, fun cid => by simp [corePcTrace, kahn4SchedPcTrace, kahn4At_pc_aux spec h cid]⟩
  | cons c rest ih =>
    rcases hunb with ⟨hk, hguard, hrest⟩
    have hnext := kahn4At_unblocked_step_aux spec h c 0#30 hk (hguard bio.shared h.2.2.2.1)
    obtain ⟨hEnd, hTr⟩ := ih (p.set c (p.get c + 1)) (stepSystem bio (.coreStep c 0#30)).1
      hnext hrest
    exact ⟨hEnd, fun cid => by
      simp only [List.map_cons, corePcTrace, kahn4SchedPcTrace, kahn4At_pc_aux spec h cid, hTr cid]⟩

private theorem kahn4At_init_aux {inp : Inp} {bio0 : BioSystem}
    (hI : validInp inp) (hR : CryptoBioReadyState 15#4 imemPred bio0) :
    Kahn4At spec inp ⟨0, 0, 0, 0⟩ (feedInputs inp bio0) := by
  have hf := spec.feed_frame inp bio0 hI hR
  have hen : (feedInputs inp bio0).coreEnabled = ⟨true, true, true, true⟩ := by
    have h1 : ∀ c : CoreId, (feedInputs inp bio0).coreEnabled.get c = true := fun c => by
      rw [hf.2.1, hR.1 c]
      rcases fin4_cases c with rfl | rfl | rfl | rfl <;> decide
    rcases he : (feedInputs inp bio0).coreEnabled with ⟨e0, e1, e2, e3⟩
    have h0' : e0 = true := by simpa [he, Vec4.get] using h1 0
    have h1' : e1 = true := by simpa [he, Vec4.get] using h1 1
    have h2' : e2 = true := by simpa [he, Vec4.get] using h1 2
    have h3' : e3 = true := by simpa [he, Vec4.get] using h1 3
    subst h0' h1' h2' h3'
    rfl
  exact ⟨hI, hen,
    fun c => by rcases fin4_cases c with rfl | rfl | rfl | rfl <;> exact Nat.zero_le _,
    spec.comm_init inp bio0 hI hR,
    fun cid => by
      have hz : (⟨0, 0, 0, 0⟩ : Vec4 Nat).get cid = 0 := by
        rcases fin4_cases cid with rfl | rfl | rfl | rfl <;> rfl
      rw [hz]
      exact spec.coreAt_init inp bio0 cid hI hR⟩

include spec in
private theorem kahn4_reaches_aux {inp : Inp} {bio0 : BioSystem}
    (hI : validInp inp) (hR : CryptoBioReadyState 15#4 imemPred bio0) :
    ∃ (evs : List BioEvent) (bioDone : BioSystem),
      (∀ ev ∈ evs, ∃ cid clk, ev = .coreStep cid clk) ∧
      BioSystemSteps evs (feedInputs inp bio0) bioDone ∧
      Core4Done bioDone ∧
      imemPred bioDone.shared.imems ∧
      (bioDone.shared.fifos.get ⟨2, by decide⟩).entries = expectedOut inp ∧
      (bioDone.shared.fifos.get ⟨3, by decide⟩).entries.length = 1 := by
  let evs := spec.waveSched.map fun cid => BioEvent.coreStep cid 0#30
  let bioDone := runTrace (feedInputs inp bio0) evs
  have hEnd := (kahn4_runTrace_sched spec spec.waveSched ⟨0, 0, 0, 0⟩ (feedInputs inp bio0)
    (kahn4At_init_aux spec hI hR) (spec.wave_unblocked inp hI)).1
  have hp0 : (schedProgress spec.waveSched ⟨0, 0, 0, 0⟩).get 0 = (spec.tr inp 0).length := by
    have hm := spec.tr_pcs inp 0 hI
    have hlen : (spec.tr inp 0).length = (spec.pcs 0).length := by
      rw [← hm, List.length_map]
    exact spec.wave_reaches_c0_end.trans hlen.symm
  have hDone : Core4Done bioDone := by
    have hend := (spec.coreAt_end inp 0 _ _ hEnd.1 (hp0 ▸ hEnd.2.2.2.2 0)).1
    simpa [Core4Done, CoreEndState] using hend
  have hIm : imemPred bioDone.shared.imems :=
    (spec.imemPred_iff _).mp fun cid =>
      spec.coreAt_imem inp cid _ _ _ hEnd.1 (hEnd.2.2.1 cid) (hEnd.2.2.2.2 cid)
  have hOut := spec.comm_done_out inp _ _ hEnd.1 hEnd.2.2.1 hp0 hEnd.2.2.2.1
  exact ⟨evs, bioDone,
    fun _ h => let ⟨cid, _, hEq⟩ := List.mem_map.mp h; ⟨cid, 0#30, hEq.symm⟩,
    bioSystemSteps_of_runTrace _ _, hDone, hIm, hOut.1, hOut.2.2⟩

include spec in
private theorem kahn4_ct_aux {inp₁ inp₂ : Inp} {bio0 : BioSystem}
    (hI₁ : validInp inp₁) (hI₂ : validInp inp₂)
    (hR : CryptoBioReadyState 15#4 imemPred bio0) :
    ∃ (evs : List BioEvent) (bioDone₁ bioDone₂ : BioSystem),
      (∀ ev ∈ evs, ∃ cid clk, ev = .coreStep cid clk) ∧
      BioSystemSteps evs (feedInputs inp₁ bio0) bioDone₁ ∧
      BioSystemSteps evs (feedInputs inp₂ bio0) bioDone₂ ∧
      Core4Done bioDone₁ ∧ Core4Done bioDone₂ ∧
      ∀ cid : CoreId,
        corePcTrace cid (feedInputs inp₁ bio0) evs =
          corePcTrace cid (feedInputs inp₂ bio0) evs := by
  let evs := spec.waveSched.map fun cid => BioEvent.coreStep cid 0#30
  have h1 := kahn4_runTrace_sched spec spec.waveSched ⟨0, 0, 0, 0⟩ (feedInputs inp₁ bio0)
    (kahn4At_init_aux spec hI₁ hR) (spec.wave_unblocked inp₁ hI₁)
  have h2 := kahn4_runTrace_sched spec spec.waveSched ⟨0, 0, 0, 0⟩ (feedInputs inp₂ bio0)
    (kahn4At_init_aux spec hI₂ hR) (spec.wave_unblocked inp₂ hI₂)
  have hDoneOf : ∀ {inp : Inp}, validInp inp →
      Kahn4At spec inp (schedProgress spec.waveSched ⟨0, 0, 0, 0⟩)
        (runTrace (feedInputs inp bio0) evs) →
      Core4Done (runTrace (feedInputs inp bio0) evs) := by
    intro inp hI hEnd
    have hm := spec.tr_pcs inp 0 hI
    have hp0 : (schedProgress spec.waveSched ⟨0, 0, 0, 0⟩).get 0 = (spec.tr inp 0).length := by
      have hlen : (spec.tr inp 0).length = (spec.pcs 0).length := by
        rw [← hm, List.length_map]
      exact spec.wave_reaches_c0_end.trans hlen.symm
    have hend := (spec.coreAt_end inp 0 _ _ hEnd.1 (hp0 ▸ hEnd.2.2.2.2 0)).1
    simpa [Core4Done, CoreEndState] using hend
  exact ⟨evs, _, _,
    fun _ h => let ⟨cid, _, hEq⟩ := List.mem_map.mp h; ⟨cid, 0#30, hEq.symm⟩,
    bioSystemSteps_of_runTrace _ _, bioSystemSteps_of_runTrace _ _,
    hDoneOf hI₁ h1.1, hDoneOf hI₂ h2.1,
    fun cid => (h1.2 cid).trans (h2.2 cid).symm⟩

end Kahn4Helpers

public section

/-- **Constructive `.coreStep`-Only `BioSystemSteps` Reachability Witness (`x25519_4bio`):**
Starts from any clean 4-core ready state fed with 8-word `(k, u)` and executes ONLY `.coreStep`
events (ZERO `.host _` events, ZERO hypotheses) to halted Core 0 with exact RFC 7748 output
`x25519SpecWords k u` in FIFO2, 1-word cycle count in FIFO3, and all 4 IMEMs intact. -/
theorem x25519_4bio_reaches_spec {k u : List (BitVec 32)} {bio0 : BioSystem}
    (hk : k.length = 8) (hu : u.length = 8)
    (hR : CryptoBioReadyState 15#4 (TargetImemsLoaded .x25519_4bio) bio0) :
    ∃ (evs : List BioEvent) (bioDone : BioSystem),
      (∀ ev ∈ evs, ∃ cid clk, ev = .coreStep cid clk) ∧
      BioSystemSteps evs (feedX25519Inputs (k, u) bio0) bioDone ∧
      Core4Done bioDone ∧
      TargetImemsLoaded .x25519_4bio bioDone.shared.imems ∧
      (bioDone.shared.fifos.get ⟨2, by decide⟩).entries = x25519SpecWords k u ∧
      (bioDone.shared.fifos.get ⟨3, by decide⟩).entries.length = 1 := by
  have h := kahn4_reaches_aux x25519_4bio_kahnSpec (inp := (k, u)) ⟨hk, hu⟩ hR
  rwa [pairProj_eq x25519SpecWords k u] at h

/-- **Timing-Only Constant-Time Theorem (`x25519_4bio`):**
For any two valid 8-word secret inputs `(k₁, u₁)` and `(k₂, u₂)` from any clean ready state,
the `.coreStep`-only schedule reaches `Core4Done` with identical length and identical per-core
PC traces across all 4 cores. -/
theorem x25519_4bio_constant_time {k₁ u₁ k₂ u₂ : List (BitVec 32)} {bio0 : BioSystem}
    (hk₁ : k₁.length = 8) (hu₁ : u₁.length = 8)
    (hk₂ : k₂.length = 8) (hu₂ : u₂.length = 8)
    (hR : CryptoBioReadyState 15#4 (TargetImemsLoaded .x25519_4bio) bio0) :
    ∃ (evs : List BioEvent) (bioDone₁ bioDone₂ : BioSystem),
      (∀ ev ∈ evs, ∃ cid clk, ev = .coreStep cid clk) ∧
      BioSystemSteps evs (feedX25519Inputs (k₁, u₁) bio0) bioDone₁ ∧
      BioSystemSteps evs (feedX25519Inputs (k₂, u₂) bio0) bioDone₂ ∧
      Core4Done bioDone₁ ∧ Core4Done bioDone₂ ∧
      ∀ cid : CoreId,
        corePcTrace cid (feedX25519Inputs (k₁, u₁) bio0) evs =
          corePcTrace cid (feedX25519Inputs (k₂, u₂) bio0) evs :=
  kahn4_ct_aux x25519_4bio_kahnSpec (inp₁ := (k₁, u₁)) (inp₂ := (k₂, u₂)) ⟨hk₁, hu₁⟩ ⟨hk₂, hu₂⟩ hR

end

/-! ## 3. Automatic `LiveRank` Fair Termination (`x25519_4bio_fair_terminates`) -/

private noncomputable def leastLe (P : Nat → Prop) : Nat → Nat
  | 0 => 0
  | n + 1 => open Classical in if P (leastLe P n) then leastLe P n else n + 1

private theorem leastLe_le (P : Nat → Prop) : ∀ n, leastLe P n ≤ n
  | 0 => Nat.le_refl 0
  | n + 1 => by
    dsimp only [leastLe]
    split
    · exact Nat.le_trans (leastLe_le P n) (Nat.le_succ n)
    · exact Nat.le_refl _

private theorem leastLe_spec (P : Nat → Prop) :
    ∀ n k, k ≤ n → P k → P (leastLe P n) ∧ leastLe P n ≤ k := by
  intro n
  induction n with
  | zero =>
    intro k hk hp
    have hk0 : k = 0 := by omega
    subst hk0
    exact ⟨hp, Nat.le_refl 0⟩
  | succ m ih =>
    intro k hk hp
    dsimp only [leastLe]
    split
    · rename_i hprev
      by_cases hkm : k ≤ m
      · exact ih k hkm hp
      · have hle := leastLe_le P m
        exact ⟨hprev, by omega⟩
    · rename_i hprev
      by_cases hkm : k ≤ m
      · exact absurd (ih k hkm hp).1 hprev
      · have hkeq : k = m + 1 := by omega
        subst hkeq
        exact ⟨hp, Nat.le_refl _⟩

private theorem leastLe_congr {P Q : Nat → Prop} :
    ∀ n, (∀ k, k ≤ n → (P k ↔ Q k)) → leastLe P n = leastLe Q n := by
  intro n
  induction n with
  | zero => intro _; rfl
  | succ m ih =>
    intro hiff
    have hle := leastLe_le P m
    have hm := ih fun k hk => hiff k (by omega)
    dsimp only [leastLe]
    rw [hm]
    have hEq := hiff (leastLe Q m) (by omega)
    split
    · rename_i hp
      simp only [hEq.mp hp, ↓reduceIte]
    · rename_i hp
      have hnq : ¬Q (leastLe Q m) := fun hq => hp (hEq.mpr hq)
      simp only [hnq, ↓reduceIte]

section Kahn4Fair

variable {Inp : Type} {imemPred : Vec4 Imem → Prop} {validInp : Inp → Prop}
  {feedInputs : Inp → BioSystem → BioSystem} {expectedOut : Inp → List (BitVec 32)}
  (spec : Kahn4CoreSpec Inp imemPred validInp feedInputs expectedOut)

private theorem kahn4At_viewEq_aux {inp : Inp} {p : Vec4 Nat} {s₁ s₂ : BioSystem}
    (hv : BioCryptoViewEq s₁ s₂) (h : Kahn4At spec inp p s₁) : Kahn4At spec inp p s₂ := by
  have hsc : SharedCommStateEq s₁.shared s₂.shared := by
    grind [BioCryptoViewEq, SharedCommStateEq]
  exact ⟨h.1, hv.2.1 ▸ h.2.1, h.2.2.1, spec.comm_eq inp p _ _ hsc h.2.2.2.1,
    fun cid => hv.1 ▸ hv.2.2.1 ▸ h.2.2.2.2 cid⟩

private theorem kahn4At_step_mono_aux {inp : Inp} {p : Vec4 Nat} {bio : BioSystem}
    (h : Kahn4At spec inp p bio) (cid : CoreId) (clk : BitVec 30) :
    ∃ p', Kahn4At spec inp p' (stepSystem bio (.coreStep cid clk)).1 ∧
      kahn4Rem spec p' ≤ kahn4Rem spec p := by
  have hen : bio.coreEnabled.get cid = true := by
    rw [h.2.1]
    rcases fin4_cases cid with rfl | rfl | rfl | rfl <;> rfl
  have hle := h.2.2.1 cid
  by_cases hk : p.get cid < (spec.tr inp cid).length
  · have hstep := spec.coreAt_step inp cid (p.get cid) hk (bio.cores.get cid)
      (bio.shared.imems.get cid) bio.shared h.1 (h.2.2.2.2 cid) rfl
    have hcm := spec.comm_step inp p bio.shared cid hk h.1 h.2.2.2.1
    have hle' : ∀ c : CoreId, (p.set cid (p.get cid + 1)).get c ≤ (spec.tr inp c).length :=
      fun c => by
      by_cases hc : c = cid
      · subst hc; rw [Vec4.get_set_same]; omega
      · rw [Vec4.get_set_of_ne _ (Ne.symm hc)]; exact h.2.2.1 c
    have hremLe : kahn4Rem spec (p.set cid (p.get cid + 1)) ≤ kahn4Rem spec p := by
      unfold kahn4Rem
      rcases p with ⟨p0, p1, p2, p3⟩
      rcases fin4_cases cid with rfl | rfl | rfl | rfl <;>
        (simp only [Vec4.get, Vec4.set, fid0_val, fid1_val, fid2_val, fid3_val]; omega)
    have hsys : (stepSystem bio (.coreStep cid clk)).1 =
        let r := stepCore cid (bio.cores.get cid) bio.shared { clkCount := clk }
        { bio with cores := bio.cores.set cid r.1, shared := r.2.1 } := by
      simp [stepSystem, hen]
    have hother : ∀ (c' : BioCoreState) (sh' : BioSharedState),
        (∀ o : CoreId, o ≠ cid → sh'.imems.get o = bio.shared.imems.get o) →
        spec.coreAt inp cid (p.get cid + 1) c' (sh'.imems.get cid) →
        ∀ o : CoreId, spec.coreAt inp o ((p.set cid (p.get cid + 1)).get o)
          ((bio.cores.set cid c').get o) (sh'.imems.get o) := by
      intro c' sh' ho hself o
      by_cases eqo : o = cid
      · subst eqo; simpa [Vec4.get_set_same] using hself
      · rw [Vec4.get_set_of_ne _ (Ne.symm eqo), Vec4.get_set_of_ne _ (Ne.symm eqo), ho o eqo]
        exact h.2.2.2.2 o
    rcases hstep with ⟨_, _, _, _, hio⟩
    generalize hop : ((spec.tr inp cid)[p.get cid]'hk).2 = op at hio hcm
    cases op with
    | pure =>
      obtain ⟨c', im', hst, _, hm'⟩ := hio { clkCount := clk }
      refine ⟨p.set cid (p.get cid + 1), ?_, hremLe⟩
      rw [hsys, hst]
      exact ⟨h.1, h.2.1, hle',
        spec.comm_eq inp _ bio.shared _ ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ hcm,
        hother c' _ (fun o hne => Vec4.get_set_of_ne _ (Ne.symm hne) im')
          (by simpa [Vec4.get_set_same] using hm')⟩
    | readClk =>
      obtain ⟨c', hst, hm'⟩ := hio { clkCount := clk }
      refine ⟨p.set cid (p.get cid + 1), ?_, hremLe⟩
      rw [hsys, hst]
      exact ⟨h.1, h.2.1, hle', hcm, hother c' _ (fun _ _ => rfl) hm'⟩
    | fifoPush fid val =>
      cases hw : (bio.shared.fifos.get fid).writable with
      | false =>
        refine ⟨p, ?_, Nat.le_refl _⟩
        have hblk := hio.1 hw { clkCount := clk }
        rwa [stepSystem_coreStep_blocked_eq bio cid clk (by rw [hblk])]
      | true =>
        obtain ⟨c', hst, hm'⟩ := hio.2 hw { clkCount := clk }
        refine ⟨p.set cid (p.get cid + 1), ?_, hremLe⟩
        rw [hsys, hst]
        exact ⟨h.1, h.2.1, hle', hcm hw, hother c' _ (fun _ _ => rfl) hm'⟩
    | fifoPushAny fid =>
      cases hw : (bio.shared.fifos.get fid).writable with
      | false =>
        refine ⟨p, ?_, Nat.le_refl _⟩
        have hblk := hio.1 hw { clkCount := clk }
        rwa [stepSystem_coreStep_blocked_eq bio cid clk (by rw [hblk])]
      | true =>
        obtain ⟨c', val, hst, hm'⟩ := hio.2 hw { clkCount := clk }
        refine ⟨p.set cid (p.get cid + 1), ?_, hremLe⟩
        rw [hsys, hst]
        exact ⟨h.1, h.2.1, hle', hcm hw val, hother c' _ (fun _ _ => rfl) hm'⟩
    | fifoPop fid val =>
      cases hr : (bio.shared.fifos.get fid).readable with
      | false =>
        refine ⟨p, ?_, Nat.le_refl _⟩
        have hblk := hio.1 hr { clkCount := clk }
        rwa [stepSystem_coreStep_blocked_eq bio cid clk (by rw [hblk])]
      | true =>
        obtain ⟨⟨rest, hent⟩, hcm'⟩ := hcm hr
        obtain ⟨c', hst, hm'⟩ := hio.2 rest hent { clkCount := clk }
        refine ⟨p.set cid (p.get cid + 1), ?_, hremLe⟩
        rw [hsys, hst]
        exact ⟨h.1, h.2.1, hle', hcm', hother c' _ (fun _ _ => rfl) hm'⟩
    | evSet mask =>
      obtain ⟨c', hst, hm'⟩ := hio { clkCount := clk }
      refine ⟨p.set cid (p.get cid + 1), ?_, hremLe⟩
      rw [hsys, hst]
      exact ⟨h.1, h.2.1, hle', hcm, hother c' _ (fun _ _ => rfl) hm'⟩
    | evClr mask =>
      obtain ⟨c', hst, hm'⟩ := hio { clkCount := clk }
      refine ⟨p.set cid (p.get cid + 1), ?_, hremLe⟩
      rw [hsys, hst]
      exact ⟨h.1, h.2.1, hle', hcm, hother c' _ (fun _ _ => rfl) hm'⟩
    | evWait mask =>
      by_cases hz : (mask &&& bio.shared.aggregatedEvents) = 0#32
      · refine ⟨p, ?_, Nat.le_refl _⟩
        have hblk := hio.1 hz { clkCount := clk }
        rwa [stepSystem_coreStep_blocked_eq bio cid clk (by rw [hblk])]
      · obtain ⟨c', hst, hm'⟩ := hio.2 hz { clkCount := clk }
        refine ⟨p.set cid (p.get cid + 1), ?_, hremLe⟩
        rw [hsys, hst]
        exact ⟨h.1, h.2.1, hle', hcm hz, hother c' _ (fun _ _ => rfl) hm'⟩
    | halt =>
      obtain ⟨hst, hm'⟩ := hio { clkCount := clk }
      refine ⟨p.set cid (p.get cid + 1), ?_, hremLe⟩
      rw [hsys, hst]
      exact ⟨h.1, h.2.1, hle', hcm.2.2, hother _ _ (fun _ _ => rfl) hm'⟩
  · refine ⟨p, ?_, Nat.le_refl _⟩
    have heq : p.get cid = (spec.tr inp cid).length := by omega
    have hend := (spec.coreAt_end inp cid _ _ h.1 (heq ▸ h.2.2.2.2 cid)).1
    unfold CoreEndState at hend
    by_cases h0 : cid = 0
    · simp only [h0, ↓reduceIte] at hend
      rwa [h0, stepSystem_coreStep_trapped_eq bio 0 clk (h0 ▸ hend)]
    · simp only [h0, ↓reduceIte] at hend
      have hnoop := (hend.2 bio.shared rfl).2.2 { clkCount := clk }
      have heqSys : (stepSystem bio (.coreStep cid clk)).1 = bio := by
        simp [stepSystem, hen, hnoop, vec4_set_get_same]
      rwa [heqSys]

private noncomputable def kahn4MinRank (inp : Inp) (bio : BioSystem) : Nat :=
  let maxN := (spec.pcs 0).length + (spec.pcs 1).length +
    (spec.pcs 2).length + (spec.pcs 3).length
  leastLe (fun n => ∃ p, Kahn4At spec inp p bio ∧ kahn4Rem spec p = n) maxN

private theorem kahn4_fair_terminates_aux {inp : Inp} {bio0 : BioSystem}
    (hI : validInp inp) (hR : CryptoBioReadyState 15#4 imemPred bio0)
    (tr : Nat → BioSystem) (evs : Nat → BioEvent)
    (h0 : tr 0 = feedInputs inp bio0)
    (hEv : ∀ i, IsCryptoEnvBioEvent (evs i))
    (hStep : ∀ i, tr (i + 1) = (stepSystem (tr i) (evs i)).1)
    (hFair : WeakFairOn (fun i => 0 < kahn4MinRank spec inp (tr i))
      (fun i => kahn4MinRank spec inp (tr (i + 1)) < kahn4MinRank spec inp (tr i))) :
    LeadsTo (fun _ => True)
      (fun i => Core4Done (tr i) ∧
        ((tr i).shared.fifos.get ⟨2, by decide⟩).entries = expectedOut inp ∧
        ((tr i).shared.fifos.get ⟨3, by decide⟩).entries.length = 1) := by
  let maxN := (spec.pcs 0).length + (spec.pcs 1).length +
    (spec.pcs 2).length + (spec.pcs 3).length
  have hRemLe : ∀ p, kahn4Rem spec p ≤ maxN := fun p => by
    unfold kahn4Rem
    dsimp only [maxN]
    omega
  refine kahn4Core_fair_terminates spec hI hR (kahn4MinRank spec inp) ?_ ?_ ?_
    tr evs h0 hEv hStep hFair
  · intro s₁ s₂ hv
    unfold kahn4MinRank
    exact leastLe_congr maxN fun _ _ =>
      ⟨fun ⟨p, hp, hr⟩ => ⟨p, kahn4At_viewEq_aux spec hv hp, hr⟩,
       fun ⟨p, hp, hr⟩ => ⟨p, kahn4At_viewEq_aux spec hv.symm hp, hr⟩⟩
  · intro bio cid clk ⟨p0, hp0⟩ _
    have hSpec := leastLe_spec
      (fun n => ∃ p, Kahn4At spec inp p bio ∧ kahn4Rem spec p = n)
      maxN (kahn4Rem spec p0) (hRemLe p0) ⟨p0, hp0, rfl⟩
    obtain ⟨p, hp, hrem⟩ := hSpec.1
    obtain ⟨p', hp', hle⟩ := kahn4At_step_mono_aux spec hp cid clk
    have hSpec' := leastLe_spec
      (fun n => ∃ p, Kahn4At spec inp p (stepSystem bio (.coreStep cid clk)).1 ∧
        kahn4Rem spec p = n)
      maxN (kahn4Rem spec p') (hRemLe p') ⟨p', hp', rfl⟩
    unfold kahn4MinRank
    exact Nat.le_trans hSpec'.2 (hrem ▸ hle)
  · intro bio ⟨p0, hp0⟩ hz
    have hSpec := leastLe_spec
      (fun n => ∃ p, Kahn4At spec inp p bio ∧ kahn4Rem spec p = n)
      maxN (kahn4Rem spec p0) (hRemLe p0) ⟨p0, hp0, rfl⟩
    unfold kahn4MinRank at hz
    rw [hz] at hSpec
    obtain ⟨p, hp, hrem⟩ := hSpec.1
    have hLen0 : (spec.tr inp 0).length = (spec.pcs 0).length := by
      rw [← spec.tr_pcs inp 0 hI, List.length_map]
    have hp0Eq : p.get 0 = (spec.tr inp 0).length := by
      have hle0 := hp.2.2.1 0
      unfold kahn4Rem at hrem
      omega
    have hend := (spec.coreAt_end inp 0 _ _ hp.1 (hp0Eq ▸ hp.2.2.2.2 0)).1
    simpa [Core4Done, CoreEndState] using hend

end Kahn4Fair

public section

/-- Minimum remaining retired-step rank across all 4 cores for `x25519_4bio`. -/
noncomputable def x25519_4bio_rank (inp : List (BitVec 32) × List (BitVec 32))
    (bio : BioSystem) : Nat :=
  kahn4MinRank x25519_4bio_kahnSpec inp bio

/-- **`LiveRank` Fair Termination Theorem (`x25519_4bio_fair_terminates`):**
Every weakly fair infinite `IsCryptoEnvBioEvent` execution of `x25519_4bio` from any ready state
reaches `Core4Done` with exact RFC 7748 output `x25519SpecWords k u` in FIFO2 and 1-word cycle
count in FIFO3. ZERO `.host _` events, ZERO hypotheses, ZERO Kraken RISCV types! -/
theorem x25519_4bio_fair_terminates {k u : List (BitVec 32)} {bio0 : BioSystem}
    (hk : k.length = 8) (hu : u.length = 8)
    (hR : CryptoBioReadyState 15#4 (TargetImemsLoaded .x25519_4bio) bio0)
    (tr : Nat → BioSystem) (evs : Nat → BioEvent)
    (h0 : tr 0 = feedX25519Inputs (k, u) bio0)
    (hEv : ∀ i, IsCryptoEnvBioEvent (evs i))
    (hStep : ∀ i, tr (i + 1) = (stepSystem (tr i) (evs i)).1)
    (hFair : WeakFairOn (fun i => 0 < x25519_4bio_rank (k, u) (tr i))
      (fun i => x25519_4bio_rank (k, u) (tr (i + 1)) < x25519_4bio_rank (k, u) (tr i))) :
    LeadsTo (fun _ => True)
      (fun i => Core4Done (tr i) ∧
        ((tr i).shared.fifos.get ⟨2, by decide⟩).entries = x25519SpecWords k u ∧
        ((tr i).shared.fifos.get ⟨3, by decide⟩).entries.length = 1) := by
  have h := kahn4_fair_terminates_aux x25519_4bio_kahnSpec (inp := (k, u)) ⟨hk, hu⟩ hR
    tr evs h0 hEv hStep hFair
  rwa [pairProj_eq x25519SpecWords k u] at h

/-- **Constructive Non-Vacuity Witness (`x25519_4bio_init_exists`):**
Exhibits a concrete `BioSystem` satisfying
`CryptoBioReadyState 15#4 (TargetImemsLoaded .x25519_4bio)` with all 4 linked firmware binaries
`x25519_4core_c{0,1,2,3}` loaded into core IMEMs. -/
theorem x25519_4bio_init_exists :
    ∃ bio0 : BioSystem, CryptoBioReadyState 15#4 (TargetImemsLoaded .x25519_4bio) bio0 := by
  let mkImem : List (BitVec 32) → Imem := fun ws =>
    ⟨(List.range ws.length).map fun i => (BitVec.ofNat 10 i, ws.getD i 0#32)⟩
  have hLookup : ∀ (ws : List (BitVec 32)), ws.length ≤ 1024 →
      ∀ (n i : Nat) (hi : i < n) (hn : n ≤ ws.length),
      List.lookup (BitVec.ofNat 10 i)
        ((List.range n).map fun j => (BitVec.ofNat 10 j, ws.getD j 0#32)) =
        some (ws.getD i 0#32) := by
    intro ws hlen n
    induction n with
    | zero => intro i hi _; omega
    | succ m ih =>
      intro i hi hn
      rw [List.range_succ, List.map_append, List.map_singleton]
      have hApp : ∀ {α β : Type} [BEq α] (a b : List (α × β)) (k : α),
          List.lookup k (a ++ b) = (List.lookup k a).or (List.lookup k b) := by
        intro α β _ a b k
        induction a with
        | nil => rfl
        | cons hd tl iha =>
          simp only [List.cons_append, List.lookup]
          cases k == hd.1 with
          | false => exact iha
          | true => rfl
      rw [hApp]
      by_cases him : i < m
      · rw [ih i him (by omega)]; rfl
      · have heq : i = m := by omega
        subst heq
        have hnone : List.lookup (BitVec.ofNat 10 i)
            ((List.range i).map fun j => (BitVec.ofNat 10 j, ws.getD j 0#32)) = none := by
          have haux : ∀ k, k ≤ i → List.lookup (BitVec.ofNat 10 i)
              ((List.range k).map fun j => (BitVec.ofNat 10 j, ws.getD j 0#32)) = none := by
            intro k hk
            induction k with
            | zero => rfl
            | succ k' ihk =>
              rw [List.range_succ, List.map_append, List.map_singleton, hApp, ihk (by omega)]
              have hne : (BitVec.ofNat 10 i == BitVec.ofNat 10 k') = false := by
                simp only [beq_eq_false_iff_ne, ne_eq]
                intro he
                have ht := congrArg BitVec.toNat he
                simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 10),
                  Nat.mod_eq_of_lt (by omega : k' < 2 ^ 10)] at ht
                omega
              simp [List.lookup, hne]
          exact haux i (Nat.le_refl i)
        rw [hnone]
        simp [List.lookup]
  have hImOk : ∀ (img : BioCryptoImage), (imemWordsOfImage img).length ≤ 1024 →
      ImemMatchesImage (mkImem (imemWordsOfImage img)) img := fun img hle i hi => by
    unfold WordMem.readWord
    dsimp only [mkImem]
    rw [hLookup (imemWordsOfImage img) hle _ i hi (Nat.le_refl _),
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  let bio0 : BioSystem :=
    { cores := ⟨{}, {}, {}, {}⟩
      coreEnabled := ⟨true, true, true, true⟩
      shared :=
        { ({} : BioSharedState) with
          imems := ⟨mkImem (imemWordsOfImage x25519_4core_c0),
            mkImem (imemWordsOfImage x25519_4core_c1),
            mkImem (imemWordsOfImage x25519_4core_c2),
            mkImem (imemWordsOfImage x25519_4core_c3)⟩ } }
  refine ⟨bio0, ?_, ?_, ?_, ?_, rfl, rfl, ?_⟩
  · intro c; rcases fin4_cases c with rfl | rfl | rfl | rfl <;> rfl
  · intro c _; rcases fin4_cases c with rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · intro c h; rcases fin4_cases c with rfl | rfl | rfl | rfl <;> cases h
  · intro f; rcases fin4_cases f with rfl | rfl | rfl | rfl <;> rfl
  · have hImLen : ∀ cid : CoreId, (imemWordsOfImage (imgOfCore cid)).length ≤ 1024 := fun cid => by
      have hro : (imgOfCore cid).rodataWords = [] := by
        rcases fin4_cases cid with rfl | rfl | rfl | rfl <;> rfl
      rw [imemWordsOfImage, hro, List.append_nil, packHalfwordsToWords32_length, coreHwLen_exact]
      rcases fin4_cases cid with rfl | rfl | rfl | rfl <;> decide
    exact (targetImems_x25519_4bio_iff _).mp fun c => by
      rcases fin4_cases c with rfl | rfl | rfl | rfl
      · exact hImOk (imgOfCore 0) (hImLen 0)
      · exact hImOk (imgOfCore 1) (hImLen 1)
      · exact hImOk (imgOfCore 2) (hImLen 2)
      · exact hImOk (imgOfCore 3) (hImLen 3)

/-! ## 3b. Deadlock-Free `CoreFair` Termination (`x25519_4bio_fair_terminates_of_coreFair`) -/

/-- Per-core fairness: every core `cid ∈ {0, 1, 2, 3}` is scheduled infinitely often. -/
@[expose] def CoreFair (evs : Nat → BioEvent) : Prop :=
  ∀ cid : CoreId, ∀ m : Nat, ∃ j, m ≤ j ∧ ∃ clk, evs j = .coreStep cid clk

end

private theorem x4_step_unblocked_exists {k u : List (BitVec 32)} {p : Vec4 Nat} {bio : BioSystem}
    (hAt : Kahn4At x25519_4bio_kahnSpec (k, u) p bio)
    (hlt0 : p.get 0 < (x4FullTr k u 0).length) :
    ∃ (cid : CoreId) (hk : p.get cid < (x4FullTr k u cid).length),
      match ((x4FullTr k u cid)[p.get cid]'hk).2 with
      | .fifoPush fid _ | .fifoPushAny fid => (bio.shared.fifos.get fid).writable = true
      | .fifoPop fid _ => (bio.shared.fifos.get fid).readable = true
      | .evWait mask => (mask &&& bio.shared.aggregatedEvents) ≠ 0#32
      | _ => True := by
  have hI : k.length = 8 ∧ u.length = 8 := hAt.1
  by_cases hPure : ∃ (cid : CoreId) (hk : p.get cid < (x4FullTr k u cid).length),
      isIoOp ((x4FullTr k u cid)[p.get cid]'hk).2 = false
  · rcases hPure with ⟨cid, hk, hnp⟩
    refine ⟨cid, hk, ?_⟩
    cases hop : ((x4FullTr k u cid)[p.get cid]'hk).2 <;> rw [hop] at hnp <;> simp [isIoOp] at hnp ⊢
  · have hAllIo : ∀ (cid : CoreId) (hk : p.get cid < (x4FullTr k u cid).length),
        isIoOp ((x4FullTr k u cid)[p.get cid]'hk).2 = true := fun cid hk => by
      cases hb : isIoOp ((x4FullTr k u cid)[p.get cid]'hk).2 with
      | false => exact absurd ⟨cid, hk, hb⟩ hPure
      | true => rfl
    have hComm := hAt.2.2.2.1
    change TokCommInv (x4Stream k u) x4InitFifoLens x4Toks x4TokOrder (x4FullTr k u) p bio.shared
      at hComm
    rcases hComm with ⟨hSl, hOrd, hfev⟩
    rw [x4TokOrder_ordInv] at hOrd
    let q := ioPosVec (x4FullTr k u) p
    have hq0Lt : q.e0 < x4TotLen 0 := by
      have hio0 := hAllIo 0 hlt0
      have hltIo := (ioPos_succ_io (x4FullTr k u 0) (p.get 0) hlt0 hio0).1
      have hm0 := (x4TokListMatch k u hI.1 hI.2 0).1
      have hlen0 := x4Toks_length 0
      change ioPos (x4FullTr k u 0) (p.get 0) < x4TotLen 0
      omega
    obtain ⟨cid, hkq, hunbTok⟩ := x4_kahn_progress hOrd hq0Lt
    have hmatch := x4TokListMatch k u hI.1 hI.2 cid
    have hkp : p.get cid < (x4FullTr k u cid).length := by
      have hle := hAt.2.2.1 cid
      by_cases hlt : p.get cid < (x4FullTr k u cid).length
      · exact hlt
      · exfalso
        have heq : p.get cid = (x4FullTr k u cid).length := by
          change p.get cid ≤ (x4FullTr k u cid).length at hle; omega
        have hqEq : q.get cid = (ioOps (x4FullTr k u cid)).length := by
          rw [ioPosVec_get, heq, ioPos_length]
        have hlen := hmatch.1
        have hkq' : q.get cid < (x4Toks cid).length := hkq
        rw [hqEq] at hkq'
        omega
    have hio := hAllIo cid hkp
    obtain ⟨hltOps, hopEq, _⟩ := ioPos_succ_io (x4FullTr k u cid) (p.get cid) hkp hio
    have hltOps' : q.get cid < (ioOps (x4FullTr k u cid)).length := by
      rw [ioPosVec_get]; exact hltOps
    have htm := hmatch.2 (q.get cid) hkq hltOps'
    have hopEq' : (ioOps (x4FullTr k u cid))[q.get cid]'hltOps' =
        ((x4FullTr k u cid)[p.get cid]'hkp).2 := by
      have hget : q.get cid = ioPos (x4FullTr k u cid) (p.get cid) := ioPosVec_get _ _ _
      have h1 : (ioOps (x4FullTr k u cid)).getD (q.get cid) .pure =
          (ioOps (x4FullTr k u cid)).getD (ioPos (x4FullTr k u cid) (p.get cid)) .pure :=
        congrArg (fun idx => (ioOps (x4FullTr k u cid)).getD idx .pure) hget
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hltOps', Option.getD_some,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hltOps, Option.getD_some, hopEq] at h1
      exact h1
    rw [hopEq'] at htm
    refine ⟨cid, hkp, ?_⟩
    generalize htk : (x4Toks cid)[q.get cid]'hkq = tok at htm hunbTok
    generalize hop : ((x4FullTr k u cid)[p.get cid]'hkp).2 = op at htm ⊢
    cases tok <;> cases op <;> try (exfalso; exact htm)
    · rcases htm with ⟨rfl, _⟩
      obtain ⟨_, hlen, _, _⟩ := hSl _
      simp only [BioFifo.writable, decide_eq_true_eq]
      rw [hlen]
      exact hunbTok
    · rcases htm with ⟨rfl, _, _⟩
      obtain ⟨_, hlen, _, _⟩ := hSl _
      simp only [BioFifo.writable, decide_eq_true_eq]
      rw [hlen]
      exact hunbTok
    · rcases htm with ⟨rfl, _⟩
      obtain ⟨hle, hlen, _, _⟩ := hSl _
      simp only [BioFifo.readable]
      cases hent : (bio.shared.fifos.get _).entries with
      | nil => rw [hent, List.length_nil] at hlen; omega
      | cons _ _ => rfl
    · trivial
    · trivial
    · subst htm
      rw [aggregatedEvents_of_fifoEvents_empty bio.shared hfev]
      exact hunbTok
    · trivial

private theorem kahn4At_step_strict_or_same {k u : List (BitVec 32)} {p : Vec4 Nat}
    {bio : BioSystem} (h : Kahn4At x25519_4bio_kahnSpec (k, u) p bio)
    (ev : BioEvent) (hEv : IsCryptoEnvBioEvent ev) :
    (Kahn4At x25519_4bio_kahnSpec (k, u) p (stepSystem bio ev).1 ∧
      BioCryptoViewEq bio (stepSystem bio ev).1) ∨
    (∃ cid : CoreId, p.get cid < (x4FullTr k u cid).length ∧
      Kahn4At x25519_4bio_kahnSpec (k, u) (p.set cid (p.get cid + 1)) (stepSystem bio ev).1 ∧
      kahn4Rem x25519_4bio_kahnSpec (p.set cid (p.get cid + 1)) <
        kahn4Rem x25519_4bio_kahnSpec p) := by
  cases ev with
  | pinChange raw =>
    have hv := stepSystem_pinChange_viewEq bio raw
    exact .inl ⟨kahn4At_viewEq_aux _ hv h, hv⟩
  | quantumTick mask clks =>
    have hnq : ∀ cid : CoreId, bio.coreEnabled.get cid = true →
        NoQuantumAccess cid (bio.cores.get cid) bio.shared := fun cid _ => by
      have hle := h.2.2.1 cid
      by_cases hlt : p.get cid < (x4FullTr k u cid).length
      · exact (x25519_4bio_kahnSpec.coreAt_step (k, u) cid (p.get cid) hlt _ _ bio.shared h.1
          (h.2.2.2.2 cid) rfl).2.2.1
      · have heq : p.get cid = (x4FullTr k u cid).length := by
          change p.get cid ≤ (x4FullTr k u cid).length at hle; omega
        have hend := (x25519_4bio_kahnSpec.coreAt_end (k, u) cid _ _ h.1
          (heq ▸ h.2.2.2.2 cid)).1
        unfold CoreEndState at hend
        by_cases h0 : cid = 0
        · simp only [h0, ↓reduceIte] at hend
          exact h0 ▸ noQuantumAccess_of_trapped _ _ _ hend
        · simp only [h0, ↓reduceIte] at hend
          exact (hend.2 bio.shared rfl).1
    have hv := stepSystem_quantumTick_viewEq bio mask clks hnq
    exact .inl ⟨kahn4At_viewEq_aux _ hv h, hv⟩
  | coreStep cid clk =>
    have hen : bio.coreEnabled.get cid = true := by
      rw [h.2.1]; rcases fin4_cases cid with rfl | rfl | rfl | rfl <;> rfl
    have hle := h.2.2.1 cid
    by_cases hk : p.get cid < (x4FullTr k u cid).length
    · have hlenPcs : (x25519_4bio_kahnSpec.pcs cid).length = (x4FullTr k u cid).length := by
        change (x4FullPcs cid).length = (x4FullTr k u cid).length
        rw [← x4FullTr_pcs k u h.1.1 h.1.2 cid, List.length_map]
      have hremLt : kahn4Rem x25519_4bio_kahnSpec (p.set cid (p.get cid + 1)) <
          kahn4Rem x25519_4bio_kahnSpec p := by
        unfold kahn4Rem
        rcases p with ⟨p0, p1, p2, p3⟩
        rcases fin4_cases cid with rfl | rfl | rfl | rfl <;>
          (simp only [Vec4.get, Vec4.set, fid0_val, fid1_val, fid2_val, fid3_val] at hk ⊢
           omega)
      have hstep := x25519_4bio_kahnSpec.coreAt_step (k, u) cid (p.get cid) hk
        (bio.cores.get cid) (bio.shared.imems.get cid) bio.shared h.1 (h.2.2.2.2 cid) rfl
      by_cases hunb : match ((x4FullTr k u cid)[p.get cid]'hk).2 with
          | .fifoPush fid _ | .fifoPushAny fid => (bio.shared.fifos.get fid).writable = true
          | .fifoPop fid _ => (bio.shared.fifos.get fid).readable = true
          | .evWait mask => (mask &&& bio.shared.aggregatedEvents) ≠ 0#32
          | _ => True
      · exact .inr ⟨cid, hk, kahn4At_unblocked_step_aux x25519_4bio_kahnSpec h cid clk hk hunb,
          hremLt⟩
      · left
        rcases hstep with ⟨_, _, _, _, hio⟩
        change IoStepMatches cid ((x4FullTr k u cid)[p.get cid]'hk).2 _ _ _ at hio
        generalize hop : ((x4FullTr k u cid)[p.get cid]'hk).2 = op at hio hunb
        cases op with
        | fifoPush fid _ | fifoPushAny fid =>
          have hwf : (bio.shared.fifos.get fid).writable = false :=
            Bool.eq_false_iff.mpr hunb
          have hblk := hio.1 hwf { clkCount := clk }
          rw [stepSystem_coreStep_blocked_eq bio cid clk (by rw [hblk])]
          exact ⟨h, BioCryptoViewEq.refl bio⟩
        | fifoPop fid _ =>
          have hrf : (bio.shared.fifos.get fid).readable = false :=
            Bool.eq_false_iff.mpr hunb
          have hblk := hio.1 hrf { clkCount := clk }
          rw [stepSystem_coreStep_blocked_eq bio cid clk (by rw [hblk])]
          exact ⟨h, BioCryptoViewEq.refl bio⟩
        | evWait mask =>
          have hz : (mask &&& bio.shared.aggregatedEvents) = 0#32 :=
            Classical.byContradiction hunb
          have hblk := hio.1 hz { clkCount := clk }
          rw [stepSystem_coreStep_blocked_eq bio cid clk (by rw [hblk])]
          exact ⟨h, BioCryptoViewEq.refl bio⟩
        | pure | readClk | evSet _ | evClr _ | halt => exact absurd trivial hunb
    · left
      have heq : p.get cid = (x4FullTr k u cid).length := by
        change p.get cid ≤ (x4FullTr k u cid).length at hle; omega
      have hend := (x25519_4bio_kahnSpec.coreAt_end (k, u) cid _ _ h.1 (heq ▸ h.2.2.2.2 cid)).1
      unfold CoreEndState at hend
      by_cases h0 : cid = 0
      · simp only [h0, ↓reduceIte] at hend
        rw [h0, stepSystem_coreStep_trapped_eq bio 0 clk (h0 ▸ hend)]
        exact ⟨h, BioCryptoViewEq.refl bio⟩
      · simp only [h0, ↓reduceIte] at hend
        have hnoop := (hend.2 bio.shared rfl).2.2 { clkCount := clk }
        have heqSys : (stepSystem bio (.coreStep cid clk)).1 = bio := by
          simp [stepSystem, hen, hnoop, vec4_set_get_same]
        rw [heqSys]
        exact ⟨h, BioCryptoViewEq.refl bio⟩
  | dmaReqSet _ | host _ => cases hEv

private theorem x4_unblocked_of_viewEq {s₁ s₂ : BioSystem} (hv : BioCryptoViewEq s₁ s₂)
    (op : BioIoOp) :
    (match op with
      | .fifoPush fid _ | .fifoPushAny fid => (s₁.shared.fifos.get fid).writable = true
      | .fifoPop fid _ => (s₁.shared.fifos.get fid).readable = true
      | .evWait mask => (mask &&& s₁.shared.aggregatedEvents) ≠ 0#32
      | _ => True) →
    (match op with
      | .fifoPush fid _ | .fifoPushAny fid => (s₂.shared.fifos.get fid).writable = true
      | .fifoPop fid _ => (s₂.shared.fifos.get fid).readable = true
      | .evWait mask => (mask &&& s₂.shared.aggregatedEvents) ≠ 0#32
      | _ => True) := by
  have hf : s₁.shared.fifos = s₂.shared.fifos := hv.2.2.2.1
  have ha : s₁.shared.aggregatedEvents = s₂.shared.aggregatedEvents := by
    unfold BioSharedState.aggregatedEvents
    rw [hv.2.2.2.2.1, hv.2.2.2.2.2.1, hf]
  cases op with
  | fifoPush _ _ | fifoPushAny _ | fifoPop _ _ => intro h; rwa [← hf]
  | evWait _ => intro h; rwa [← ha]
  | pure | readClk | evSet _ | evClr _ | halt => intro _; trivial

public section

/-- **Deadlock-Free Per-Core Fair Termination (`x25519_4bio_fair_terminates_of_coreFair`):**
Every infinite `IsCryptoEnvBioEvent` execution of `x25519_4bio` in which each of the 4 cores is
scheduled infinitely often (`CoreFair evs`, NO rank-decrease fairness assumption!) terminates in
`Core4Done` with exact RFC 7748 output `x25519SpecWords k u` in FIFO2 and 1-word cycle count in
FIFO3. Proved from `x4_kahn_progress` (deadlock freedom across all arbitrary interleavings). -/
theorem x25519_4bio_fair_terminates_of_coreFair {k u : List (BitVec 32)} {bio0 : BioSystem}
    (hk : k.length = 8) (hu : u.length = 8)
    (hR : CryptoBioReadyState 15#4 (TargetImemsLoaded .x25519_4bio) bio0)
    (tr : Nat → BioSystem) (evs : Nat → BioEvent)
    (h0 : tr 0 = feedX25519Inputs (k, u) bio0)
    (hEv : ∀ i, IsCryptoEnvBioEvent (evs i))
    (hStep : ∀ i, tr (i + 1) = (stepSystem (tr i) (evs i)).1)
    (hFair : CoreFair evs) :
    LeadsTo (fun _ => True)
      (fun i => Core4Done (tr i) ∧
        ((tr i).shared.fifos.get ⟨2, by decide⟩).entries = x25519SpecWords k u ∧
        ((tr i).shared.fifos.get ⟨3, by decide⟩).entries.length = 1) := by
  have hInvAll : ∀ i, ∃ p, Kahn4At x25519_4bio_kahnSpec (k, u) p (tr i) := by
    intro i
    induction i with
    | zero => exact ⟨⟨0, 0, 0, 0⟩, h0 ▸ kahn4At_init_aux x25519_4bio_kahnSpec ⟨hk, hu⟩ hR⟩
    | succ m ih =>
      obtain ⟨p, hp⟩ := ih
      rw [hStep m]
      rcases kahn4At_step_strict_or_same hp (evs m) (hEv m) with ⟨h1, _⟩ | ⟨c, _, h2, _⟩
      · exact ⟨p, h1⟩
      · exact ⟨p.set c (p.get c + 1), h2⟩
  have hMain : ∀ n i p, Kahn4At x25519_4bio_kahnSpec (k, u) p (tr i) →
      kahn4Rem x25519_4bio_kahnSpec p = n →
      ∃ j, i ≤ j ∧ Core4Done (tr j) ∧
        ((tr j).shared.fifos.get ⟨2, by decide⟩).entries = x25519SpecWords k u ∧
        ((tr j).shared.fifos.get ⟨3, by decide⟩).entries.length = 1 := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro i p hAt hrem
      by_cases hdone : p.get 0 = (x4FullTr k u 0).length
      · have hend := (x25519_4bio_kahnSpec.coreAt_end (k, u) 0 _ _ hAt.1
          (hdone ▸ hAt.2.2.2.2 0)).1
        have hout := x25519_4bio_kahnSpec.comm_done_out (k, u) p (tr i).shared hAt.1
          hAt.2.2.1 hdone hAt.2.2.2.1
        rw [pairProj_eq x25519SpecWords k u] at hout
        exact ⟨i, Nat.le_refl i, by simpa [Core4Done, CoreEndState] using hend, hout.1, hout.2.2⟩
      · have hlt0 : p.get 0 < (x4FullTr k u 0).length := by
          have := hAt.2.2.1 0; change p.get 0 ≤ (x4FullTr k u 0).length at this; omega
        have hAdv : ∃ (j : Nat) (p' : Vec4 Nat), i ≤ j ∧
            Kahn4At x25519_4bio_kahnSpec (k, u) p' (tr (j + 1)) ∧
            kahn4Rem x25519_4bio_kahnSpec p' < kahn4Rem x25519_4bio_kahnSpec p := by
          apply Classical.byContradiction
          intro hNoAdv
          have hStuck : ∀ d, Kahn4At x25519_4bio_kahnSpec (k, u) p (tr (i + d)) ∧
              BioCryptoViewEq (tr i) (tr (i + d)) := by
            intro d
            induction d with
            | zero => exact ⟨hAt, BioCryptoViewEq.refl _⟩
            | succ d' ihd =>
              have hst := kahn4At_step_strict_or_same ihd.1 (evs (i + d')) (hEv (i + d'))
              rw [show i + (d' + 1) = (i + d') + 1 by omega, hStep (i + d')]
              rcases hst with ⟨hs, hv⟩ | ⟨c, _, h2, hlt⟩
              · exact ⟨hs, ihd.2.trans hv⟩
              · exact absurd ⟨i + d', p.set c (p.get c + 1), by omega,
                  by rwa [hStep (i + d')], hlt⟩ hNoAdv
          obtain ⟨cid, hkp, hunbI⟩ := x4_step_unblocked_exists hAt hlt0
          obtain ⟨j, hij, clk, hevj⟩ := hFair cid i
          obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
          obtain ⟨hAtJ, hvJ⟩ := hStuck d
          have hunbJ := x4_unblocked_of_viewEq hvJ ((x4FullTr k u cid)[p.get cid]'hkp).2 hunbI
          have hNext := kahn4At_unblocked_step_aux x25519_4bio_kahnSpec hAtJ cid clk hkp hunbJ
          have hlenPcs : (x25519_4bio_kahnSpec.pcs cid).length = (x4FullTr k u cid).length := by
            change (x4FullPcs cid).length = (x4FullTr k u cid).length
            rw [← x4FullTr_pcs k u hAt.1.1 hAt.1.2 cid, List.length_map]
          have hremLt : kahn4Rem x25519_4bio_kahnSpec (p.set cid (p.get cid + 1)) <
              kahn4Rem x25519_4bio_kahnSpec p := by
            unfold kahn4Rem
            rcases p with ⟨p0, p1, p2, p3⟩
            rcases fin4_cases cid with rfl | rfl | rfl | rfl <;>
              (simp only [Vec4.get, Vec4.set, fid0_val, fid1_val, fid2_val, fid3_val] at hkp ⊢
               omega)
          exact hNoAdv ⟨i + d, p.set cid (p.get cid + 1), by omega,
            by rw [hStep (i + d), hevj]; exact hNext, hremLt⟩
        obtain ⟨j, p', hij, hAt', hlt⟩ := hAdv
        obtain ⟨j', hjj', hRes⟩ := ih (kahn4Rem x25519_4bio_kahnSpec p') (hrem ▸ hlt)
          (j + 1) p' hAt' rfl
        exact ⟨j', by omega, hRes⟩
  intro i _
  obtain ⟨p, hp⟩ := hInvAll i
  exact hMain (kahn4Rem x25519_4bio_kahnSpec p) i p hp rfl

/-! ## 4. Fabricated 1,202-FF Quartz `qPicoRv32` Multi-Core Hardware Lift (All 4 Cores) -/

/-- Reachable single-core `(BioCoreState, BioSharedState)` states along `bioCoreSteps` for core
`cid` of `x25519_4bio`. -/
@[expose] def X25519_4BioCoreReach (cid : CoreId) (c₀ : BioCoreState) (sh₀ : BioSharedState)
    (c : BioCoreState) (sh : BioSharedState) : Prop :=
  ∃ stepEnvs : List BioCoreEnv, bioCoreSteps cid c₀ sh₀ stepEnvs = (c, sh)

end

private theorem bioCoreSteps_append_aux (cid : CoreId) (c : BioCoreState) (sh : BioSharedState)
    (e1 e2 : List BioCoreEnv) :
    let (c1, sh1) := bioCoreSteps cid c sh e1
    bioCoreSteps cid c sh (e1 ++ e2) = bioCoreSteps cid c1 sh1 e2 := by
  induction e1 generalizing c sh with
  | nil => rfl
  | cons e rest ih =>
    simp only [List.cons_append, bioCoreSteps]
    rcases stepCore cid c sh e with ⟨c', sh', _⟩
    exact ih c' sh'

private theorem kahn4At_stepCore_preserves_gen {Inp : Type} {imemPred : Vec4 Imem → Prop}
    {validInp : Inp → Prop} {feedInputs : Inp → BioSystem → BioSystem}
    {expectedOut : Inp → List (BitVec 32)}
    (spec : Kahn4CoreSpec Inp imemPred validInp feedInputs expectedOut)
    {inp : Inp} {p : Vec4 Nat} {bio : BioSystem} (h : Kahn4At spec inp p bio)
    (cid : CoreId) (env : BioCoreEnv) :
    let (c', sh', _) := stepCore cid (bio.cores.get cid) bio.shared env
    ∃ p', Kahn4At spec inp p'
      { bio with cores := bio.cores.set cid c', shared := sh' } := by
  have hle := h.2.2.1 cid
  by_cases hk : p.get cid < (spec.tr inp cid).length
  · have hstep := spec.coreAt_step inp cid (p.get cid) hk
      (bio.cores.get cid) (bio.shared.imems.get cid) bio.shared h.1 (h.2.2.2.2 cid) rfl
    have hcm := spec.comm_step inp p bio.shared cid hk h.1 h.2.2.2.1
    have hle' : ∀ c : CoreId, (p.set cid (p.get cid + 1)).get c ≤ (spec.tr inp c).length :=
      fun c => by
        by_cases hc : c = cid
        · subst hc; rw [Vec4.get_set_same]; omega
        · rw [Vec4.get_set_of_ne _ (Ne.symm hc)]; exact h.2.2.1 c
    have hother : ∀ (c' : BioCoreState) (sh' : BioSharedState),
        (∀ o : CoreId, o ≠ cid → sh'.imems.get o = bio.shared.imems.get o) →
        spec.coreAt inp cid (p.get cid + 1) c' (sh'.imems.get cid) →
        ∀ o : CoreId, spec.coreAt inp o ((p.set cid (p.get cid + 1)).get o)
          ((bio.cores.set cid c').get o) (sh'.imems.get o) := by
      intro c' sh' ho hself o
      by_cases eqo : o = cid
      · subst eqo; simpa [Vec4.get_set_same] using hself
      · rw [Vec4.get_set_of_ne _ (Ne.symm eqo), Vec4.get_set_of_ne _ (Ne.symm eqo), ho o eqo]
        exact h.2.2.2.2 o
    rcases hstep with ⟨_, _, _, _, hio⟩
    generalize hop : ((spec.tr inp cid)[p.get cid]'hk).2 = op at hio hcm
    cases op with
    | pure =>
      obtain ⟨c', im', hst, _, hm'⟩ := hio env
      rw [hst]
      exact ⟨p.set cid (p.get cid + 1), h.1, h.2.1, hle',
        spec.comm_eq inp _ bio.shared _ ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ hcm,
        hother c' _ (fun o hne => Vec4.get_set_of_ne _ (Ne.symm hne) im')
          (by simpa [Vec4.get_set_same] using hm')⟩
    | readClk =>
      obtain ⟨c', hst, hm'⟩ := hio env
      rw [hst]
      exact ⟨p.set cid (p.get cid + 1), h.1, h.2.1, hle', hcm,
        hother c' _ (fun _ _ => rfl) hm'⟩
    | fifoPush fid val =>
      cases hw : (bio.shared.fifos.get fid).writable with
      | false =>
        rw [hio.1 hw env]
        exact ⟨p, by simpa [vec4_set_get_same] using h⟩
      | true =>
        obtain ⟨c', hst, hm'⟩ := hio.2 hw env
        rw [hst]
        exact ⟨p.set cid (p.get cid + 1), h.1, h.2.1, hle', hcm hw,
          hother c' _ (fun _ _ => rfl) hm'⟩
    | fifoPushAny fid =>
      cases hw : (bio.shared.fifos.get fid).writable with
      | false =>
        rw [hio.1 hw env]
        exact ⟨p, by simpa [vec4_set_get_same] using h⟩
      | true =>
        obtain ⟨c', val, hst, hm'⟩ := hio.2 hw env
        rw [hst]
        exact ⟨p.set cid (p.get cid + 1), h.1, h.2.1, hle', hcm hw val,
          hother c' _ (fun _ _ => rfl) hm'⟩
    | fifoPop fid val =>
      cases hr : (bio.shared.fifos.get fid).readable with
      | false =>
        rw [hio.1 hr env]
        exact ⟨p, by simpa [vec4_set_get_same] using h⟩
      | true =>
        obtain ⟨⟨rest, hent⟩, hcm'⟩ := hcm hr
        obtain ⟨c', hst, hm'⟩ := hio.2 rest hent env
        rw [hst]
        exact ⟨p.set cid (p.get cid + 1), h.1, h.2.1, hle', hcm',
          hother c' _ (fun _ _ => rfl) hm'⟩
    | evSet mask =>
      obtain ⟨c', hst, hm'⟩ := hio env
      rw [hst]
      exact ⟨p.set cid (p.get cid + 1), h.1, h.2.1, hle', hcm,
        hother c' _ (fun _ _ => rfl) hm'⟩
    | evClr mask =>
      obtain ⟨c', hst, hm'⟩ := hio env
      rw [hst]
      exact ⟨p.set cid (p.get cid + 1), h.1, h.2.1, hle', hcm,
        hother c' _ (fun _ _ => rfl) hm'⟩
    | evWait mask =>
      by_cases hz : (mask &&& bio.shared.aggregatedEvents) = 0#32
      · rw [hio.1 hz env]
        exact ⟨p, by simpa [vec4_set_get_same] using h⟩
      · obtain ⟨c', hst, hm'⟩ := hio.2 hz env
        rw [hst]
        exact ⟨p.set cid (p.get cid + 1), h.1, h.2.1, hle', hcm hz,
          hother c' _ (fun _ _ => rfl) hm'⟩
    | halt =>
      obtain ⟨hst, hm'⟩ := hio env
      rw [hst]
      exact ⟨p.set cid (p.get cid + 1), h.1, h.2.1, hle', hcm.2.2,
        hother _ _ (fun _ _ => rfl) hm'⟩
  · have heq : p.get cid = (spec.tr inp cid).length := by omega
    have hend := (spec.coreAt_end inp cid _ _ h.1 (heq ▸ h.2.2.2.2 cid)).1
    unfold CoreEndState at hend
    by_cases h0 : cid = 0
    · simp only [h0, ↓reduceIte] at hend
      have hst : stepCore cid (bio.cores.get cid) bio.shared env =
          (bio.cores.get cid, bio.shared, .blocked .trapped) := by
        unfold stepCore; simp [h0 ▸ hend]
      rw [hst]
      exact ⟨p, by simpa [vec4_set_get_same] using h⟩
    · simp only [h0, ↓reduceIte] at hend
      have hnoop := (hend.2 bio.shared rfl).2.2 env
      rw [hnoop]
      exact ⟨p, by simpa [vec4_set_get_same] using h⟩

private theorem kahn4At_stepCore_preserves {k u : List (BitVec 32)} {p : Vec4 Nat}
    {bio : BioSystem} (h : Kahn4At x25519_4bio_kahnSpec (k, u) p bio)
    (cid : CoreId) (env : BioCoreEnv) :
    let (c', sh', _) := stepCore cid (bio.cores.get cid) bio.shared env
    ∃ p', Kahn4At x25519_4bio_kahnSpec (k, u) p'
      { bio with cores := bio.cores.set cid c', shared := sh' } :=
  kahn4At_stepCore_preserves_gen x25519_4bio_kahnSpec h cid env

private theorem kahn4Inv_of_bioSystemSteps {k u : List (BitVec 32)} {bio0 bio : BioSystem}
    {evs : List BioEvent} (hk : k.length = 8) (hu : u.length = 8)
    (hR : CryptoBioReadyState 15#4 (TargetImemsLoaded .x25519_4bio) bio0)
    (hEv : ∀ ev ∈ evs, IsCryptoEnvBioEvent ev)
    (hSteps : BioSystemSteps evs (feedX25519Inputs (k, u) bio0) bio) :
    ∃ p, Kahn4At x25519_4bio_kahnSpec (k, u) p bio := by
  have hAux : ∀ {s1 s2 : BioSystem} {es : List BioEvent},
      BioSystemSteps es s1 s2 → (∀ ev ∈ es, IsCryptoEnvBioEvent ev) →
      (∃ p, Kahn4At x25519_4bio_kahnSpec (k, u) p s1) →
      ∃ p, Kahn4At x25519_4bio_kahnSpec (k, u) p s2 := by
    intro s1 s2 es hst
    induction hst with
    | nil _ => intro _ h1; exact h1
    | @cons ev rest sA sB sC h1 _ ih =>
      intro hev ⟨p, hp⟩
      have hEv0 := hev ev (List.mem_cons_self ..)
      have hEvR : ∀ e ∈ rest, IsCryptoEnvBioEvent e := fun e hm => hev e (List.mem_cons_of_mem _ hm)
      have hB : ∃ p', Kahn4At x25519_4bio_kahnSpec (k, u) p' sB := by
        rw [← h1]
        rcases kahn4At_step_strict_or_same hp ev hEv0 with ⟨ha, _⟩ | ⟨c, _, hb, _⟩
        · exact ⟨p, ha⟩
        · exact ⟨p.set c (p.get c + 1), hb⟩
      exact ih hEvR hB
  exact hAux hSteps hEv ⟨⟨0, 0, 0, 0⟩, kahn4At_init_aux x25519_4bio_kahnSpec ⟨hk, hu⟩ hR⟩

public section

/-- **Fabricated 1,202-FF Quartz `qPicoRv32` Per-Core Lift (`x25519_4bio_qPicoRv32_core_lift`):**
Instantiates the fabricated `qPicoRv32` RTL streaming refinement directly onto all 4 cores
`cid ∈ {0, 1, 2, 3}` running `x25519_4core_c{0,1,2,3}` from ANY reachable `x25519_4bio` system
state `bio` under arbitrary `BusLive readys` wait states and arbitrary per-cycle `envs`.
Certifies all 4 firmware IMEMs remain intact, `NoQuantumAccess` holds, cores 1/2/3 never trap,
and whenever Core 0 halts on `qPicoRv32`, FIFO2 holds exact RFC 7748 `x25519SpecWords k u` and
FIFO3 holds the 1-word cycle count. ZERO Kraken types in the theorem signature! -/
theorem x25519_4bio_qPicoRv32_core_lift (cid : CoreId)
    {k u : List (BitVec 32)} {bio0 bio : BioSystem} {evs : List BioEvent}
    (hk : k.length = 8) (hu : u.length = 8)
    (hR : CryptoBioReadyState 15#4 (TargetImemsLoaded .x25519_4bio) bio0)
    (hEv : ∀ ev ∈ evs, IsCryptoEnvBioEvent ev)
    (hReach : BioSystemSteps evs (feedX25519Inputs (k, u) bio0) bio)
    (q₀ : PicoRv32State) (envs : Nat → BioCoreEnv) (readys : Nat → Bool) (t0 n : Nat)
    (hlive : BusLive readys) (hrel : CoreBoundaryRel cid q₀ (bio.cores.get cid) bio.shared)
    (hPre : ∀ c sh t, X25519_4BioCoreReach cid (bio.cores.get cid) bio.shared c sh →
      StepPrecondStream cid c sh (envs t)) :
    ∃ (K : Nat) (stepEnvs : List BioCoreEnv) (q' : PicoRv32State)
      (c' : BioCoreState) (sh' : BioSharedState),
      K ≥ n ∧ stepEnvs.length = n ∧ StreamSampleAligned envs t0 K stepEnvs ∧
      bioCoreSteps cid (bio.cores.get cid) bio.shared stepEnvs = (c', sh') ∧
      runPicoCoreStream cid q₀ bio.shared envs readys t0 K = (q', sh') ∧
      CoreBoundaryRel cid q' c' sh' ∧
      TargetImemsLoaded .x25519_4bio sh'.imems ∧
      NoQuantumAccess cid c' sh' ∧
      (c'.trapped = true →
        cid = 0 ∧
        (sh'.fifos.get ⟨2, by decide⟩).entries = x25519SpecWords k u ∧
        (sh'.fifos.get ⟨3, by decide⟩).entries.length = 1) := by
  obtain ⟨p0, hAt0⟩ := kahn4Inv_of_bioSystemSteps hk hu hR hEv hReach
  have hInvNext : ∀ c sh tRd tWb, X25519_4BioCoreReach cid (bio.cores.get cid) bio.shared c sh →
      let e : BioCoreEnv := { clkCount := (envs tRd).clkCount, quantum := (envs tWb).quantum }
      let (c', sh', _) := stepCore cid c sh e
      X25519_4BioCoreReach cid (bio.cores.get cid) bio.shared c' sh' := by
    rintro c sh tRd tWb ⟨es, hes⟩
    let e : BioCoreEnv := { clkCount := (envs tRd).clkCount, quantum := (envs tWb).quantum }
    refine ⟨es ++ [e], ?_⟩
    have h := bioCoreSteps_append_aux cid (bio.cores.get cid) bio.shared es [e]
    rw [hes] at h
    rw [h]
    rfl
  have hStepsPres : ∀ (es : List BioCoreEnv),
      let (c', sh') := bioCoreSteps cid (bio.cores.get cid) bio.shared es
      ∃ p', Kahn4At x25519_4bio_kahnSpec (k, u) p'
        { bio with cores := bio.cores.set cid c', shared := sh' } := by
    intro es
    have hGen : ∀ (es : List BioCoreEnv) (b : BioSystem),
        (∃ p, Kahn4At x25519_4bio_kahnSpec (k, u) p b) →
        let (c', sh') := bioCoreSteps cid (b.cores.get cid) b.shared es
        ∃ p', Kahn4At x25519_4bio_kahnSpec (k, u) p'
          { b with cores := b.cores.set cid c', shared := sh' } := by
      intro es
      induction es with
      | nil =>
        intro b ⟨p, hp⟩
        exact ⟨p, by simpa [bioCoreSteps, vec4_set_get_same] using hp⟩
      | cons e rest ih =>
        intro b ⟨p, hp⟩
        simp only [bioCoreSteps]
        have h1 := kahn4At_stepCore_preserves hp cid e
        rcases hsc : stepCore cid (b.cores.get cid) b.shared e with ⟨c1, sh1, st⟩
        rw [hsc] at h1
        dsimp only at h1
        let b1 : BioSystem := { b with cores := b.cores.set cid c1, shared := sh1 }
        have h2 := ih b1 h1
        have hget : b1.cores.get cid = c1 := Vec4.get_set_same b.cores cid c1
        have hsh : b1.shared = sh1 := rfl
        rw [hget, hsh] at h2
        rcases hRes : bioCoreSteps cid c1 sh1 rest with ⟨c', sh'⟩
        rw [hRes] at h2
        dsimp only at h2 ⊢
        simpa [b1, vec4_set_set_same] using h2
    exact hGen es bio ⟨p0, hAt0⟩
  have hSpec : ∀ stepEnvs : List BioCoreEnv, stepEnvs.length = n →
      let (c', sh') := bioCoreSteps cid (bio.cores.get cid) bio.shared stepEnvs
      TargetImemsLoaded .x25519_4bio sh'.imems ∧
      NoQuantumAccess cid c' sh' ∧
      (c'.trapped = true →
        cid = 0 ∧
        (sh'.fifos.get ⟨2, by decide⟩).entries = x25519SpecWords k u ∧
        (sh'.fifos.get ⟨3, by decide⟩).entries.length = 1) := by
    intro stepEnvs _
    have hK := hStepsPres stepEnvs
    rcases hRes : bioCoreSteps cid (bio.cores.get cid) bio.shared stepEnvs with ⟨c', sh'⟩
    rw [hRes] at hK
    dsimp only at hK ⊢
    obtain ⟨p', hp'⟩ := hK
    have hIm : TargetImemsLoaded .x25519_4bio sh'.imems :=
      (targetImems_x25519_4bio_iff sh'.imems).mp fun o =>
        x25519_4bio_kahnSpec.coreAt_imem (k, u) o (p'.get o) _ _ hp'.1 (hp'.2.2.1 o)
          (hp'.2.2.2.2 o)
    have hAtCid : x25519_4bio_kahnSpec.coreAt (k, u) cid (p'.get cid) c' (sh'.imems.get cid) := by
      simpa [Vec4.get_set_same] using hp'.2.2.2.2 cid
    have hle := hp'.2.2.1 cid
    have hNq : NoQuantumAccess cid c' sh' := by
      by_cases hlt : p'.get cid < (x4FullTr k u cid).length
      · exact (x25519_4bio_kahnSpec.coreAt_step (k, u) cid (p'.get cid) hlt c'
          (sh'.imems.get cid) sh' hp'.1 hAtCid rfl).2.2.1
      · have heq : p'.get cid = (x4FullTr k u cid).length := by
          change p'.get cid ≤ (x4FullTr k u cid).length at hle; omega
        have hend := (x25519_4bio_kahnSpec.coreAt_end (k, u) cid c' (sh'.imems.get cid) hp'.1
          (heq ▸ hAtCid)).1
        unfold CoreEndState at hend
        by_cases h0 : cid = 0
        · simp only [h0, ↓reduceIte] at hend
          exact h0 ▸ noQuantumAccess_of_trapped _ _ _ hend
        · simp only [h0, ↓reduceIte] at hend
          exact (hend.2 sh' rfl).1
    refine ⟨hIm, hNq, fun htr => ?_⟩
    by_cases hlt : p'.get cid < (x4FullTr k u cid).length
    · have hnt := (x25519_4bio_kahnSpec.coreAt_step (k, u) cid (p'.get cid) hlt c'
        (sh'.imems.get cid) sh' hp'.1 hAtCid rfl).2.1
      rw [htr] at hnt; cases hnt
    · have heq : p'.get cid = (x4FullTr k u cid).length := by
        change p'.get cid ≤ (x4FullTr k u cid).length at hle; omega
      have hend := (x25519_4bio_kahnSpec.coreAt_end (k, u) cid c' (sh'.imems.get cid) hp'.1
        (heq ▸ hAtCid)).1
      unfold CoreEndState at hend
      by_cases h0 : cid = 0
      · subst h0
        have hout := x25519_4bio_kahnSpec.comm_done_out (k, u) p' sh' hp'.1 hp'.2.2.1 heq
          hp'.2.2.2.1
        rw [pairProj_eq x25519SpecWords k u] at hout
        exact ⟨rfl, hout.1, hout.2.2⟩
      · simp only [h0, ↓reduceIte] at hend
        have hnt := hend.1
        rw [htr] at hnt; cases hnt
  obtain ⟨K, stepEnvs, q', hK, hLen, hAlign, hRun, hRel', hPost⟩ :=
    bioCoreSteps_to_qPicoRv32_crypto cid q₀ (bio.cores.get cid) bio.shared envs readys t0 n
      hlive hrel (X25519_4BioCoreReach cid (bio.cores.get cid) bio.shared)
      (fun c' sh' => TargetImemsLoaded .x25519_4bio sh'.imems ∧ NoQuantumAccess cid c' sh' ∧
        (c'.trapped = true → cid = 0 ∧
          (sh'.fifos.get ⟨2, by decide⟩).entries = x25519SpecWords k u ∧
          (sh'.fifos.get ⟨3, by decide⟩).entries.length = 1))
      ⟨[], rfl⟩ hPre hInvNext hSpec
  rcases hRes : bioCoreSteps cid (bio.cores.get cid) bio.shared stepEnvs with ⟨c', sh'⟩
  rw [hRes] at hRun hRel' hPost
  exact ⟨K, stepEnvs, q', c', sh', hK, hLen, hAlign, hRes, hRun, hRel', hPost.1, hPost.2.1,
    hPost.2.2⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_4Bio
