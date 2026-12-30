/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio.KahnCompose
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency.Safely
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency.LiveRank

/-!
# End-to-End 4-BIO NIST P-256 ECDSA Mega Verifier (`P256.Verify4Bio.EndToEnd`)

Top-level **ZERO-Kraken-semantics** verification headlines for the 4-core Baochip-1x BIO
NIST P-256 ECDSA signature verification firmware (`p256_verify_mega_c{0,1,2,3}`):

1. **Static `BLEP-001` & SRAM fit** (`p256_verify_4bio_static_certs`): all 4 linked binaries are
   `BLEP-001`-free and fit strictly inside 4 KiB per-core SRAM with peak stack.
2. **Concrete non-vacuity witness** (`megaInitBioSystem`, `megaInitBioSystem_ready`,
   `p256_verify_4bio_init_exists`): constructs a concrete `BioSystem` loaded with all 4 exact
   linked binaries satisfying `CryptoBioReadyState 15#4 MegaImemsLoaded`.
3. **Constructive `.coreStep`-only `BioSystemSteps` execution**
   (`p256_verify_4bio_bioSystemSteps`): for ANY valid 40-word `inp : MegaInput` and ANY ready
   4-core `BioSystem`, there exists a `.coreStep`-only schedule `evs` (ZERO `.host _` events)
   reaching `MegaDonePost inp bioDone`:
   - all 4 cores cleanly trapped at `megaHaltPc cid` (`0x0d7e`, `0x07a0`, `0x0936`, `0x0a68`),
   - FIFOs 0 & 1 drained,
   - FIFO 2 holds `[MegaExpectedWord inp.sWs inp.rWs inp.zWs inp.qxWs inp.qyWs]`
     (`1#32` iff `BoringSsl.Ref.ecdsaP256VerifyFixed` accepts, else `0#32`),
   - FIFO 3 holds the 1-word hardware cycle count,
   - all 4 IMEMs preserved (`MegaImemsLoaded`).
4. **Universal deadlock freedom** (`p256_verify_4bio_deadlock_free`): in every reachable non-done
   state under arbitrary interleaving, some core can advance via `.coreStep`.
5. **Arbitrary-interleaving safety (`Safely`)** (`p256_verify_4bio_safely`): under arbitrary
   interleaving of all 4 BIO cores, quantum ticks, and pin changes, every terminal state
   satisfies `MegaDonePost inp`.
6. **Real per-core scheduler fairness termination (`AllCoresFair`)**
   (`p256_verify_4bio_fair_terminates`): under standard `AllCoresFair evs` (every core scheduled
   infinitely often, ZERO rank-decrease fairness assumption!), every arbitrary-interleaving trace
   terminates in `MegaDonePost inp`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio

open Kraken (LeadsTo)
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency

/-! ## 1. Concrete 4-Core Non-Vacuity Witness -/

private theorem lookup_map_range_bv10 (f : Nat → W32) :
    ∀ (n i : Nat), n ≤ 1024 → i < n →
      List.lookup (BitVec.ofNat 10 i) ((List.range n).map fun j => (BitVec.ofNat 10 j, f j)) =
        some (f i) := by
  intro n
  induction n with
  | zero =>
    intro i _ hi
    cases hi
  | succ m ih =>
    intro i hle hi
    rw [List.range_succ, List.map_append, List.map_singleton]
    have hlookupApp : ∀ (xs : List (BitVec 10 × W32)) (p : BitVec 10 × W32) (k : BitVec 10),
        List.lookup k (xs ++ [p]) =
          match List.lookup k xs with
          | some v => some v
          | none => List.lookup k [p] := by
      intro xs p k
      induction xs with
      | nil => rfl
      | cons hd tl ihx =>
        simp only [List.cons_append, List.lookup]
        cases k == hd.1
        · exact ihx
        · rfl
    rw [hlookupApp]
    by_cases hlt : i < m
    · rw [ih i (by omega) hlt]
    · have him : i = m := by omega
      subst him
      have hnone : List.lookup (BitVec.ofNat 10 i)
          ((List.range i).map fun j => (BitVec.ofNat 10 j, f j)) = none := by
        have hgo : ∀ (k : Nat), k ≤ i →
            List.lookup (BitVec.ofNat 10 i)
              ((List.range k).map fun j => (BitVec.ofNat 10 j, f j)) = none := by
          intro k
          induction k with
          | zero =>
            intro _
            rfl
          | succ k' ihk =>
            intro hk'
            rw [List.range_succ, List.map_append, List.map_singleton, hlookupApp, ihk (by omega)]
            have hne : BitVec.ofNat 10 i ≠ BitVec.ofNat 10 k' := by
              intro hEq
              have hnat := congrArg BitVec.toNat hEq
              simp only [BitVec.toNat_ofNat] at hnat
              omega
            simp only [List.lookup, beq_false_of_ne hne]
        exact hgo i (Nat.le_refl i)
      rw [hnone]
      simp [List.lookup]

private theorem extractLsb'_append_hi16 (hi lo : BitVec 16) :
    (hi ++ lo).extractLsb' 16 16 = hi := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi'
  simp only [BitVec.getLsbD_extractLsb', hi', decide_true, Bool.true_and, BitVec.getLsbD_append]
  have hge : ¬ (16 + i < 16) := by omega
  simp [hge]

private theorem extractLsb'_append_lo16 (hi lo : BitVec 16) :
    (hi ++ lo).extractLsb' 0 16 = lo := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi'
  simp only [BitVec.getLsbD_extractLsb', hi', decide_true, Bool.true_and, BitVec.getLsbD_append,
    Nat.zero_add, ↓reduceIte]

@[expose] public section

/-- Word `w` of Core `cid`'s initial 4 KiB IMEM image (`.text` + `.rodata` + zero stack). -/
noncomputable def megaInitWord (cid : CoreId) (w : Nat) : W32 :=
  if w < megaRodataWord cid then
    megaHwAt cid (2 * w + 1) ++ megaHwAt cid (2 * w)
  else if w < megaStackWord cid then
    (megaImg cid).rodataWords.getD (w - megaRodataWord cid) 0#32
  else 0#32

/-- Concrete initial 4 KiB IMEM for Core `cid`. -/
noncomputable def megaInitImem (cid : CoreId) : Imem :=
  ⟨(List.range 1024).map fun w => (BitVec.ofNat 10 w, megaInitWord cid w)⟩

/-- Concrete fresh 4-core `BioSystem` loaded with the exact linked `p256_verify_mega_c{0,1,2,3}`
binaries, all 4 cores enabled & reset at `pc = 0`, FIFOs empty, and events cleared. -/
noncomputable def megaInitBioSystem : BioSystem :=
  let c0 := ({} : CSt).reset
  { cores := Vec4.replicate c0
    coreEnabled := Vec4.replicate true
    quantumEpoch := Vec4.replicate 0
    shared :=
      { imems := ⟨megaInitImem 0, megaInitImem 1, megaInitImem 2, megaInitImem 3⟩ } }

/-- All 4 linked `p256_verify_mega_c{0,1,2,3}` binaries are `BLEP-001`-free and fit in 4 KiB. -/
theorem p256_verify_4bio_static_certs (cid : CoreId) :
    checkBioHalfwords (megaImg cid).execHalfwords = true ∧
    checkBlep001RawHalfwords (megaImg cid).execHalfwords = true ∧
    (megaImg cid).imageBytes + (megaImg cid).peakStackBytes ≤ 4096 :=
  ⟨(megaImg_blep001_free cid).1, (megaImg_blep001_free cid).2, (megaImg_sram_fit cid).1⟩

/-- `megaInitBioSystem` satisfies `CryptoBioReadyState 15#4 MegaImemsLoaded`. -/
theorem megaInitBioSystem_ready :
    CryptoBioReadyState 15#4 MegaImemsLoaded megaInitBioSystem := by
  have h15 : ∀ k < 4, (15#4 : BitVec 4).getLsbD k = true := by decide
  have him : ∀ cid : CoreId, MegaImemLoaded cid (megaInitImem cid) := by
    intro cid
    have hhwBound : megaHwLen cid ≤ 2 * megaRodataWord cid := by
      rcases cid with ⟨n, hn⟩
      match n, hn with
      | 0, _ | 1, _ | 2, _ | 3, _ =>
        dsimp [megaHwLen, megaTextBytes, megaRodataWord]
        decide
    have hstk : megaStackWord cid ≤ 1024 := megaStackWord_le_1024 cid
    refine ⟨fun k hk => ?_, fun i hi => ?_⟩
    · have hwLt : k / 2 < megaRodataWord cid := by omega
      have h1024 : k / 2 < 1024 := by
        have := hstk
        unfold megaStackWord at this
        omega
      have hrd : (megaInitImem cid).readWord (BitVec.ofNat 10 (k / 2)) =
          megaInitWord cid (k / 2) := by
        unfold WordMem.readWord megaInitImem
        rw [lookup_map_range_bv10 (megaInitWord cid) 1024 (k / 2) (Nat.le_refl _) h1024]
      rw [hrd]
      unfold megaInitWord
      rw [ite_eq_left hwLt]
      dsimp only
      by_cases hodd : k % 2 = 1
      · rw [ite_eq_left hodd, extractLsb'_append_hi16]
        exact congrArg (megaHwAt cid) (by omega)
      · rw [ite_eq_right hodd, extractLsb'_append_lo16]
        exact congrArg (megaHwAt cid) (by omega)
    · have hw : megaRodataWord cid + i < 1024 := by
        unfold megaStackWord at hstk
        omega
      have hnotLt : ¬ (megaRodataWord cid + i < megaRodataWord cid) := by omega
      have hltStk : megaRodataWord cid + i < megaStackWord cid := by
        unfold megaStackWord
        omega
      have hrd : (megaInitImem cid).readWord (BitVec.ofNat 10 (megaRodataWord cid + i)) =
          megaInitWord cid (megaRodataWord cid + i) := by
        unfold WordMem.readWord megaInitImem
        rw [lookup_map_range_bv10 (megaInitWord cid) 1024 _ (Nat.le_refl _) hw]
      rw [hrd]
      unfold megaInitWord
      rw [ite_eq_right hnotLt, ite_eq_left hltStk, Nat.add_sub_cancel_left]
  refine ⟨?_, ?_, ?_, ?_, rfl, rfl, ?_⟩
  · intro c
    rcases c with ⟨n, hn⟩
    rw [h15 n hn]
    match n, hn with | 0, _ | 1, _ | 2, _ | 3, _ => rfl
  · intro c _
    rcases c with ⟨n, hn⟩
    match n, hn with | 0, _ | 1, _ | 2, _ | 3, _ => exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · intro c hfalse
    rcases c with ⟨n, hn⟩
    rw [h15 n hn] at hfalse
    cases hfalse
  · intro f
    rcases f with ⟨n, hn⟩
    match n, hn with | 0, _ | 1, _ | 2, _ | 3, _ => rfl
  · intro cid
    rcases cid with ⟨n, hn⟩
    match n, hn with
    | 0, _ => exact him 0
    | 1, _ => exact him 1
    | 2, _ => exact him 2
    | 3, _ => exact him 3

/-- **Concrete Non-Vacuity Witness (`p256_verify_4bio_init_exists`):**
There exists a concrete 4-core `BioSystem` satisfying `CryptoBioReadyState 15#4 MegaImemsLoaded`. -/
theorem p256_verify_4bio_init_exists :
    ∃ bio0 : BioSystem, CryptoBioReadyState 15#4 MegaImemsLoaded bio0 :=
  ⟨megaInitBioSystem, megaInitBioSystem_ready⟩

/-! ## 2. Top-Level Zero-Kraken End-to-End Verification Headlines -/

/-- **Headline 1 — Constructive `.coreStep`-only Execution (`p256_verify_4bio_bioSystemSteps`):**
For ANY valid 40-word `inp : MegaInput` and ANY ready 4-core `bio0`, there exists a
`.coreStep`-only schedule `evs` (ZERO `.host _` events) executing the exact linked
`p256_verify_mega_c{0,1,2,3}` binaries to `bioDone` satisfying `MegaDonePost inp bioDone`:
all 4 cores halted cleanly at `megaHaltPc cid`, FIFOs 0 & 1 drained, FIFO 2 holding the exact
`BoringSsl.Ref.ecdsaP256VerifyFixed` verdict (`1#32` or `0#32`), FIFO 3 holding the 1-word cycle
count, and all 4 IMEMs preserved. -/
theorem p256_verify_4bio_bioSystemSteps (inp : MegaInput) (bio0 : BioSystem)
    (hI : inp.valid) (hR : CryptoBioReadyState 15#4 MegaImemsLoaded bio0) :
    ∃ (evs : List BioEvent) (bioDone : BioSystem),
      (∀ ev ∈ evs, ∃ cid clk, ev = .coreStep cid clk) ∧
      BioSystemSteps evs (megaFeedInputs inp bio0) bioDone ∧
      MegaDonePost inp bioDone :=
  megaKahn_bioSystemSteps megaKahnSpec hI hR

/-- **Headline 2 — Universal Deadlock Freedom (`p256_verify_4bio_deadlock_free`):**
From any reachable non-done state of `p256_verify_mega`, some unfinished core can strictly decrease
the 4-core step countdown via `.coreStep`. -/
theorem p256_verify_4bio_deadlock_free (inp : MegaInput) {cp remV : Vec4 Nat} {bio : BioSystem}
    (h : MegaKahnAt megaKahnSpec inp cp remV bio) (hnd : ¬ MegaAll4Done bio) :
    ∃ cid : CoreId, 0 < remV.get cid ∧ ∀ clk : BitVec 30,
      ∃ cp' remV', megaKahnRem remV' < megaKahnRem remV ∧
        MegaKahnAt megaKahnSpec inp cp' remV' (stepSystem bio (.coreStep cid clk)).1 :=
  megaKahn_deadlock_free megaKahnSpec h hnd

/-- **Headline 3 — Arbitrary-Interleaving Safety (`p256_verify_4bio_safely`):**
Under arbitrary interleaving of all 4 BIO cores, quantum ticks, and pin changes, every terminal
state satisfies `MegaDonePost inp`. -/
theorem p256_verify_4bio_safely (inp : MegaInput) (bio0 : BioSystem)
    (hI : inp.valid) (hR : CryptoBioReadyState 15#4 MegaImemsLoaded bio0) :
    Safely cryptoEnvStepTrans (MegaDonePost inp) (megaFeedInputs inp bio0) :=
  megaKahn_safely megaKahnSpec hI hR

/-- **Headline 4 — Per-Core Scheduler Fairness Termination (`p256_verify_4bio_fair_terminates`):**
Under standard per-core scheduler fairness (`AllCoresFair evs` — every core scheduled infinitely
often, ZERO rank-decrease fairness assumption!), every arbitrary-interleaving trace of
`p256_verify_mega` terminates in `MegaDonePost inp`. -/
theorem p256_verify_4bio_fair_terminates (inp : MegaInput) (bio0 : BioSystem)
    (hI : inp.valid) (hR : CryptoBioReadyState 15#4 MegaImemsLoaded bio0)
    (tr : Nat → BioSystem) (evs : Nat → BioEvent)
    (h0 : tr 0 = megaFeedInputs inp bio0)
    (hEv : ∀ i, IsCryptoEnvBioEvent (evs i))
    (hStep : ∀ i, tr (i + 1) = (stepSystem (tr i) (evs i)).1)
    (hFair : AllCoresFair evs) :
    LeadsTo (fun _ => True) (fun i => MegaDonePost inp (tr i)) :=
  megaKahn_fair_terminates megaKahnSpec hI hR tr evs h0 hEv hStep hFair

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio
