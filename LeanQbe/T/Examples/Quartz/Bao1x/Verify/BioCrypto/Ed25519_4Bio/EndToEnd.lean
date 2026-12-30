/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_4Bio.KahnCompose
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_4Bio.RtlCycleModel
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines.CoreRefinesBioMachine
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency.Safely
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency.LiveRank
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.Theorems

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_4Bio

open Kraken (LeadsTo)
open LeanQbe.T.Examples.Crypto.Ed25519
open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32.MemIf
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32.Core
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective

/-! ## 1. Concrete Non-Vacuity Witness (P1-8) -/

private theorem loadWords_go_readWord_lt (ws : L32) (idx : Nat) (acc : Imem)
    (hfit : idx + ws.length ≤ 1024) (a : Nat) (ha : a < idx) :
    (WordMem.loadWords.go 0#10 idx acc ws).readWord (BitVec.ofNat 10 a) =
      acc.readWord (BitVec.ofNat 10 a) := by
  induction ws generalizing idx acc with
  | nil => rfl
  | cons w rest ih =>
    simp only [WordMem.loadWords.go]
    have hfit' : idx + 1 + rest.length ≤ 1024 := by
      simp at hfit
      omega
    rw [ih (idx + 1) _ hfit' (by omega), WordMem.readWord_writeWord_ne]
    intro heq
    have h0 : (0#10 : BitVec 10) + BitVec.ofNat 10 idx = BitVec.ofNat 10 idx := by simp
    rw [h0] at heq
    have ht := congrArg BitVec.toNat heq
    simp only [BitVec.toNat_ofNat] at ht
    simp only [List.length_cons] at hfit
    omega

private theorem loadWords_go_readWord (ws : L32) (idx : Nat) (acc : Imem)
    (hfit : idx + ws.length ≤ 1024) :
    ∀ (i : Nat) (hi : i < ws.length),
      (WordMem.loadWords.go 0#10 idx acc ws).readWord (BitVec.ofNat 10 (idx + i)) = ws[i]'hi := by
  induction ws generalizing idx acc with
  | nil =>
    intro i hi
    cases hi
  | cons w rest ih =>
    intro i hi
    simp only [WordMem.loadWords.go]
    have hfit' : idx + 1 + rest.length ≤ 1024 := by
      simp at hfit
      omega
    cases i with
    | zero =>
      simp only [Nat.add_zero]
      rw [loadWords_go_readWord_lt rest (idx + 1) _ hfit' idx (by omega)]
      have h0 : (0#10 : BitVec 10) + BitVec.ofNat 10 idx = BitVec.ofNat 10 idx := by simp
      rw [h0, WordMem.readWord_writeWord_same]
      rfl
    | succ j =>
      rw [show idx + (j + 1) = (idx + 1) + j by omega]
      exact ih (idx + 1) _ hfit' j (Nat.lt_of_succ_lt_succ hi)

private theorem imemMatchesImage_loadWords (img : BioCryptoImage)
    (hfit : (imemWordsOfImage img).length ≤ 1024) :
    ImemMatchesImage (({} : Imem).loadWords 0#10 (imemWordsOfImage img)) img := by
  intro i hi
  have h := loadWords_go_readWord (imemWordsOfImage img) 0 {} (by omega) i hi
  simpa [WordMem.loadWords] using h

@[expose] public section

/-- Concrete fresh 4-core `BioSystem` loaded with the exact linked `ed25519_4core_c{0,1,2,3}`
binaries, all 4 cores enabled & reset at `pc = 0`, FIFOs empty, and events cleared. -/
def ed4InitBioSystem : BioSystem :=
  let c0 := ({} : CSt).reset
  { cores := Vec4.replicate c0
    coreEnabled := Vec4.replicate true
    quantumEpoch := Vec4.replicate 0
    shared :=
      { imems := ⟨({} : Imem).loadWords 0#10 (imemWordsOfImage ed25519_4core_c0),
                  ({} : Imem).loadWords 0#10 (imemWordsOfImage ed25519_4core_c1),
                  ({} : Imem).loadWords 0#10 (imemWordsOfImage ed25519_4core_c2),
                  ({} : Imem).loadWords 0#10 (imemWordsOfImage ed25519_4core_c3)⟩ } }

private theorem coreId_cases (cid : CoreId) :
    cid = 0 ∨ cid = 1 ∨ cid = 2 ∨ cid = 3 := by
  rcases cid with ⟨n, hn⟩
  match n, hn with
  | 0, _ => exact Or.inl rfl
  | 1, _ => exact Or.inr (Or.inl rfl)
  | 2, _ => exact Or.inr (Or.inr (Or.inl rfl))
  | 3, _ => exact Or.inr (Or.inr (Or.inr rfl))

private theorem imemWords_length_le_1024_core (cid : CoreId) :
    (imemWordsOfImage (imgOfCore cid)).length ≤ 1024 := by
  simp only [imemWordsOfImage, List.length_append, packHalfwordsToWords32_length,
    coreHwLen_exact, coreRodataLen_exact]
  rcases coreId_cases cid with rfl | rfl | rfl | rfl <;> decide

/-- `ed4InitBioSystem` satisfies `CryptoBioReadyState 15#4 (TargetImemsLoaded .ed25519_4bio)`. -/
theorem ed4InitBioSystem_ready :
    CryptoBioReadyState 15#4 (TargetImemsLoaded .ed25519_4bio) ed4InitBioSystem := by
  have hfit0 : (imemWordsOfImage ed25519_4core_c0).length ≤ 1024 :=
    imemWords_length_le_1024_core 0
  have hfit1 : (imemWordsOfImage ed25519_4core_c1).length ≤ 1024 :=
    imemWords_length_le_1024_core 1
  have hfit2 : (imemWordsOfImage ed25519_4core_c2).length ≤ 1024 :=
    imemWords_length_le_1024_core 2
  have hfit3 : (imemWordsOfImage ed25519_4core_c3).length ≤ 1024 :=
    imemWords_length_le_1024_core 3
  have h15 : ∀ k < 4, (15#4 : BitVec 4).getLsbD k = true := by decide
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
  · intro cid img himg
    rcases coreId_cases cid with rfl | rfl | rfl | rfl
    · change some ed25519_4core_c0 = some img at himg
      cases himg
      dsimp only [ed4InitBioSystem, Vec4.get]
      exact imemMatchesImage_loadWords ed25519_4core_c0 hfit0
    · change some ed25519_4core_c1 = some img at himg
      cases himg
      dsimp only [ed4InitBioSystem, Vec4.get]
      exact imemMatchesImage_loadWords ed25519_4core_c1 hfit1
    · change some ed25519_4core_c2 = some img at himg
      cases himg
      dsimp only [ed4InitBioSystem, Vec4.get]
      exact imemMatchesImage_loadWords ed25519_4core_c2 hfit2
    · change some ed25519_4core_c3 = some img at himg
      cases himg
      dsimp only [ed4InitBioSystem, Vec4.get]
      exact imemMatchesImage_loadWords ed25519_4core_c3 hfit3

/-- **P1-8 Concrete Non-Vacuity Witness (`ed25519_4bio_init_exists`):**
There exists a concrete `BioSystem` (`ed4InitBioSystem`) satisfying the exact initial readiness
precondition `CryptoBioReadyState 15#4 (TargetImemsLoaded .ed25519_4bio)`. -/
theorem ed25519_4bio_init_exists :
    ∃ bio0 : BioSystem, CryptoBioReadyState 15#4 (TargetImemsLoaded .ed25519_4bio) bio0 :=
  ⟨ed4InitBioSystem, ed4InitBioSystem_ready⟩

/-! ## 2. P0-1 & P0-2: Reachability, Arbitrary-Interleaving Safety & `CoreFair` Liveness -/

/-- **P0-1 Complete Done-State Constructive Reachability (`ed25519_4bio_reaches_done`):**
For ANY 8-word scalar `rWords` (`r < 2^256` unrestricted) and ANY ready 4-core BIO subsystem
`bio0`, there exists a `.coreStep`-only schedule `evs` (ZERO `.host _` events) executing the
exact linked `ed25519_4core_c{0,1,2,3}` binaries to `bioDone` with:
- Core 0 intentionally halted (`(bioDone.cores.get 0).trapped = true`),
- ALL auxiliary cores cleanly untrapped (`∀ cid ≠ 0, (bioDone.cores.get cid).trapped = false`),
- All 4 IMEMs preserved (`Ed4ImemsLoaded bioDone.shared.imems`),
- `FIFO2 = edScalarmultBaseSpecWords rWords` (`words32ToBytes ... = edScalarmultBaseSpec ...`),
- `FIFO3.length = 1`. -/
theorem ed25519_4bio_reaches_done (rWords : L32) (bio0 : BioSystem)
    (hr : rWords.length = 8)
    (hR : CryptoBioReadyState 15#4 (TargetImemsLoaded .ed25519_4bio) bio0) :
    let evs := (ed4KahnSpec.waveSched rWords).map fun cid => BioEvent.coreStep cid 0#30
    let bioDone := runTrace (ed4FeedScalar rWords bio0) evs
    (∀ ev ∈ evs, IsCryptoEnvBioEvent ev) ∧
    BioSystemSteps evs (ed4FeedScalar rWords bio0) bioDone ∧
    (bioDone.cores.get 0).trapped = true ∧
    (∀ cid : CoreId, cid ≠ 0 → (bioDone.cores.get cid).trapped = false) ∧
    Ed4ImemsLoaded bioDone.shared.imems ∧
    (bioDone.shared.fifos.get ⟨2, by decide⟩).entries = edScalarmultBaseSpecWords rWords ∧
    words32ToBytes (bioDone.shared.fifos.get ⟨2, by decide⟩).entries =
      edScalarmultBaseSpec (words32ToBytes rWords) ∧
    (bioDone.shared.fifos.get ⟨3, by decide⟩).entries.length = 1 := by
  have hR' := cryptoBioReady_to_ed4 hR
  have hReach := ed4Kahn_reaches_done ed4KahnSpec rWords bio0 hr hR'
  have hInv0 := ed4Kahn_init_ok ed4KahnSpec rWords bio0 hr hR'
  have hInvDone : Ed4KahnInv ed4KahnSpec rWords
      (runTrace (ed4FeedScalar rWords bio0)
        ((ed4KahnSpec.waveSched rWords).map fun cid => BioEvent.coreStep cid 0#30)) := by
    have hPres : ∀ (es : List BioEvent) (b : BioSystem),
        Ed4KahnInv ed4KahnSpec rWords b → (∀ ev ∈ es, IsCryptoEnvBioEvent ev) →
        Ed4KahnInv ed4KahnSpec rWords (runTrace b es) := by
      intro es
      induction es with
      | nil =>
        intro _ hb _
        exact hb
      | cons e rest ih =>
        intro b hb hes
        exact ih _ (ed4Kahn_step_preserves ed4KahnSpec rWords b e hb (hes e List.mem_cons_self))
          (fun ev hev => hes ev (List.mem_cons_of_mem _ hev))
    exact hPres _ _ hInv0 hReach.1
  refine ⟨hReach.1, hReach.2.1, hReach.2.2.1,
    fun cid hne => ed4Kahn_aux_cores_untrapped ed4KahnSpec rWords _ hInvDone cid hne,
    ed4Kahn_imem_preserved ed4KahnSpec rWords _ hInvDone,
    hReach.2.2.2.1,
    hReach.2.2.2.1 ▸ words32ToBytes_edScalarmultBaseSpecWords rWords,
    hReach.2.2.2.2⟩

/-- **P0-1 Arbitrary-Interleaving Safety (`ed25519_4bio_safely`):**
Under arbitrary interleaving of all 4 BIO cores, quantum ticks, and pin changes, every done state
has Core 0 halted (`trapped = true`), Cores 1..3 untrapped (`trapped = false`), all 4 IMEMs
preserved, `FIFO2 = edScalarmultBaseSpecWords rWords`, and `FIFO3.length = 1`. -/
theorem ed25519_4bio_safely (rWords : L32) (bio0 : BioSystem)
    (hr : rWords.length = 8)
    (hR : CryptoBioReadyState 15#4 (TargetImemsLoaded .ed25519_4bio) bio0) :
    Safely cryptoEnvStepTrans
      (fun bio => (bio.cores.get 0).trapped = true ∧
        (∀ cid : CoreId, cid ≠ 0 → (bio.cores.get cid).trapped = false) ∧
        Ed4ImemsLoaded bio.shared.imems ∧
        (bio.shared.fifos.get ⟨2, by decide⟩).entries = edScalarmultBaseSpecWords rWords ∧
        (bio.shared.fifos.get ⟨3, by decide⟩).entries.length = 1)
      (ed4FeedScalar rWords bio0) :=
  ⟨Ed4KahnInv ed4KahnSpec rWords,
   ed4Kahn_init_ok ed4KahnSpec rWords bio0 hr (cryptoBioReady_to_ed4 hR),
   fun y hy =>
     (Classical.em (Core4Done y)).elim
       (fun hd =>
         let ⟨h2, _, h3⟩ := ed4Kahn_done_exact_output ed4KahnSpec rWords y hy hd
         .inl ⟨hd, fun cid hne => ed4Kahn_aux_cores_untrapped ed4KahnSpec rWords y hy cid hne,
           ed4Kahn_imem_preserved ed4KahnSpec rWords y hy, h2, h3⟩)
       (fun _ => .inr ⟨Ed4KahnInv ed4KahnSpec rWords,
         fun _ hEv => ed4Kahn_step_preserves ed4KahnSpec rWords y _ hy hEv, fun _ => id⟩)⟩

/-- IMEM preservation across every arbitrary-interleaving reachable state of `ed25519_4bio`. -/
theorem ed25519_4bio_imem_preserved (rWords : L32) (bio : BioSystem)
    (hInv : Ed4KahnInv ed4KahnSpec rWords bio) : Ed4ImemsLoaded bio.shared.imems :=
  ed4Kahn_imem_preserved ed4KahnSpec rWords bio hInv

/-- Auxiliary-core trap freedom (`∀ cid ≠ 0, trapped = false`) across every reachable state. -/
theorem ed25519_4bio_aux_cores_untrapped (rWords : L32) (bio : BioSystem)
    (hInv : Ed4KahnInv ed4KahnSpec rWords bio) (cid : CoreId) (hne : cid ≠ 0) :
    (bio.cores.get cid).trapped = false :=
  ed4Kahn_aux_cores_untrapped ed4KahnSpec rWords bio hInv cid hne

/-- **P0-2 Real Per-Core Scheduler Fairness Termination
(`ed25519_4bio_fair_terminates_of_coreFair`):**
Under standard per-core scheduler fairness (`CoreFair evs`, every core scheduled infinitely often —
ZERO rank-decrease fairness assumption!), every arbitrary-interleaving trace of `ed25519_4bio`
terminates with Core 0 halted (`trapped = true`), Cores 1..3 untrapped (`trapped = false`),
`FIFO2 = edScalarmultBaseSpecWords rWords`, and `FIFO3.length = 1`. -/
theorem ed25519_4bio_fair_terminates_of_coreFair (rWords : L32) (bio0 : BioSystem)
    (hr : rWords.length = 8)
    (hR : CryptoBioReadyState 15#4 (TargetImemsLoaded .ed25519_4bio) bio0)
    (tr : Nat → BioSystem) (evs : Nat → BioEvent)
    (h0 : tr 0 = ed4FeedScalar rWords bio0)
    (hEv : ∀ i, IsCryptoEnvBioEvent (evs i))
    (hStep : ∀ i, tr (i + 1) = (stepSystem (tr i) (evs i)).1)
    (hCoreFair : CoreFair evs) :
    LeadsTo (fun _ => True)
      (fun i => ((tr i).cores.get 0).trapped = true ∧
        (∀ cid : CoreId, cid ≠ 0 → ((tr i).cores.get cid).trapped = false) ∧
        ((tr i).shared.fifos.get ⟨2, by decide⟩).entries = edScalarmultBaseSpecWords rWords ∧
        ((tr i).shared.fifos.get ⟨3, by decide⟩).entries.length = 1) :=
  ed4Kahn_fair_terminates_of_coreFair ed4KahnSpec hr (cryptoBioReady_to_ed4 hR)
    (ed25519_4bio_kahn_progress rWords hr) tr evs h0 hEv hStep hCoreFair

end

/-! ## 3. P0-3 Real Full-Run 4-Core `qPicoRv32` Hardware RTL Lift -/

private theorem extractLsb'_append_low (hi lo : BitVec 16) (start len : Nat)
    (h : start + len ≤ 16) :
    (hi ++ lo).extractLsb' start len = lo.extractLsb' start len := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi'
  simp only [BitVec.getLsbD_extractLsb', hi', decide_true, Bool.true_and,
    BitVec.getLsbD_append, show start + i < 16 by omega, ↓reduceIte]

private theorem decodeStage1Eval_rs_compr (hi lo : BitVec 16)
    (hc : lo.extractLsb' 0 2 ≠ 3#2) :
    (decodeStage1Eval (hi ++ lo)).decoded_rs1 = (decodeStage1Eval (0#16 ++ lo)).decoded_rs1 ∧
    (decodeStage1Eval (hi ++ lo)).decoded_rs2 = (decodeStage1Eval (0#16 ++ lo)).decoded_rs2 := by
  unfold decodeStage1Eval
  have hne : (lo.extractLsb' 0 2 != 3#2) = true := bne_iff_ne.mpr hc
  simp only [extractLsb'_append_low hi lo 0 2 (by decide),
    extractLsb'_append_low 0#16 lo 0 2 (by decide), hne, ↓reduceIte,
    extractLsb'_append_low hi lo 13 3 (by decide),
    extractLsb'_append_low 0#16 lo 13 3 (by decide),
    extractLsb'_append_low hi lo 7 5 (by decide),
    extractLsb'_append_low 0#16 lo 7 5 (by decide),
    extractLsb'_append_low hi lo 2 5 (by decide),
    extractLsb'_append_low 0#16 lo 2 5 (by decide),
    extractLsb'_append_low hi lo 12 1 (by decide),
    extractLsb'_append_low 0#16 lo 12 1 (by decide),
    extractLsb'_append_low hi lo 7 3 (by decide),
    extractLsb'_append_low 0#16 lo 7 3 (by decide),
    extractLsb'_append_low hi lo 2 3 (by decide),
    extractLsb'_append_low 0#16 lo 2 3 (by decide),
    extractLsb'_append_low hi lo 11 1 (by decide),
    extractLsb'_append_low 0#16 lo 11 1 (by decide),
    extractLsb'_append_low hi lo 10 2 (by decide),
    extractLsb'_append_low 0#16 lo 10 2 (by decide),
    extractLsb'_append_low hi lo 10 3 (by decide),
    extractLsb'_append_low 0#16 lo 10 3 (by decide), and_self]

private theorem bioDecode_compr_irrel (lo : BitVec 16) (w1 w2 : W32)
    (hc : lo.extractLsb' 0 2 ≠ 3#2) :
    bioDecode lo w1 = bioDecode lo w2 := by
  unfold bioDecode
  simp [beq_false_of_ne hc]

private theorem bv32_even_mask_eq (x : W32) (hev : x.toNat % 2 = 0) :
    x &&& ~~~1#32 = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro b hb
  rw [BitVec.getLsbD_and, BitVec.getLsbD_not, decide_eq_true hb, Bool.true_and]
  cases b with
  | zero =>
    have hx0 : x.getLsbD 0 = false := by
      simp [BitVec.getLsbD, Nat.testBit_zero, hev]
    rw [hx0]
    decide
  | succ k =>
    have h1 : (1#32 : W32).getLsbD (k + 1) = false := by
      simp only [BitVec.getLsbD, BitVec.toNat_ofNat, Nat.testBit, Nat.shiftRight_eq_div_pow]
      rw [Nat.mod_eq_of_lt (by decide : 1 < 2 ^ 32),
        Nat.div_eq_of_lt (Nat.one_lt_two_pow (Nat.succ_ne_zero k))]
      rfl
    simp [h1]

private def inCoreImgHw (cid : CoreId) (i : Nat) : Bool :=
  decide (i < coreHwLen cid) ||
  (decide (2 * coreRodataWord cid ≤ i) && decide (i < 2 * coreImageWords cid))

private def coreImgHwAt (cid : CoreId) (i : Nat) : BitVec 16 :=
  if i < coreHwLen cid then coreHwAt cid i
  else if 2 * coreRodataWord cid ≤ i ∧ i < 2 * coreImageWords cid then
    let w := (imgOfCore cid).rodataWords.getD (i / 2 - coreRodataWord cid) 0#32
    if i % 2 = 1 then w.extractLsb' 16 16 else w.extractLsb' 0 16
  else 0#16

private theorem coreImgHw_lt_0x1000 (cid : CoreId) (i : Nat) (hi : inCoreImgHw cid i = true) :
    2 * i < 0x1000 := by
  have htb := coreTextBytes_lt_0x1000 cid
  have hsb : coreStackBase cid < 0x1000 := by
    rcases coreId_cases cid with rfl | rfl | rfl | rfl <;> decide
  have hle := coreImageWords_le_stackWord cid
  unfold inCoreImgHw at hi
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hi
  rcases hi with h1 | ⟨_, h2⟩
  · unfold coreHwLen at h1
    omega
  · unfold coreStackWord at hle
    omega

private theorem bioFetchHalf_text (cid : CoreId) {sh : SSt}
    (hload : coreImemLoaded cid (sh.imems.get cid)) (i : Nat) (hi : i < coreHwLen cid) :
    bioFetchHalf cid sh (w32 (2 * i)) = coreHwAt cid i := by
  have htb := coreTextBytes_lt_0x1000 cid
  have htbe := coreTextBytes_even cid
  have hpc : 2 * i < coreTextBytes cid := by
    unfold coreHwLen at hi
    omega
  have hev : (2 * i) % 2 = 0 := by omega
  have h := bioFetchHalf_core cid hload hev hpc
  have hmask : w32 (2 * i) &&& ~~~1#32 = w32 (2 * i) :=
    bv32_even_mask_eq _ (by
      simp only [BitVec.toNat_ofNat]
      omega)
  rw [hmask] at h
  simpa [Nat.mul_div_cancel_left i (by decide : 0 < 2)] using h

private theorem bioFetchHalf_img (cid : CoreId) {sh : SSt}
    (hload : coreImemLoaded cid (sh.imems.get cid)) (i : Nat) (hi : inCoreImgHw cid i = true) :
    bioFetchHalf cid sh (w32 (2 * i)) = coreImgHwAt cid i := by
  by_cases ht : i < coreHwLen cid
  · unfold coreImgHwAt
    simp only [ht, ↓reduceIte]
    exact bioFetchHalf_text cid hload i ht
  · have hlt := coreImgHw_lt_0x1000 cid i hi
    unfold inCoreImgHw at hi
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hi
    have hr : 2 * coreRodataWord cid ≤ i ∧ i < 2 * coreImageWords cid := by omega
    unfold coreImgHwAt
    simp only [ht, ↓reduceIte, hr, and_self]
    unfold bioFetchHalf bioReadHalf bioReadWord32
    have haToNat : (w32 (2 * i)).toNat = 2 * i := by
      simp only [BitVec.toNat_ofNat]
      omega
    rw [routeAddr_localRam_of_lt_0x1000 sh.filter _ (by omega)]
    dsimp only
    have hex : (w32 (2 * i)).extractLsb' 2 10 =
        BitVec.ofNat 10 (coreRodataWord cid + (i / 2 - coreRodataWord cid)) := by
      apply BitVec.eq_of_toNat_eq
      simp_ext [haToNat]
      omega
    have hj : i / 2 - coreRodataWord cid < coreRodataLen cid := by
      unfold coreImageWords at hr
      omega
    have hw : (sh.imems.get cid).readWord ((w32 (2 * i)).extractLsb' 2 10) =
        (imgOfCore cid).rodataWords.getD (i / 2 - coreRodataWord cid) 0#32 := by
      rw [hex, hload.2 _ hj]
      simp only [List.getD, List.getElem?_eq_getElem (by rw [coreRodataLen_exact]; exact hj),
        Option.getD_some]
    rw [hw]
    have hbit1 : (w32 (2 * i)).getLsbD 1 = decide (i % 2 = 1) := by
      simp only [BitVec.getLsbD, haToNat, Nat.testBit, Nat.shiftRight_eq_div_pow]
      have hdiv : 2 * i / 2 ^ 1 = i := by omega
      rw [hdiv]
      by_cases hodd : i % 2 = 1 <;> simp [hodd]
    rw [hbit1]
    by_cases hodd : i % 2 = 1 <;> simp [hodd]

private noncomputable def imgNoQuantaAt (cid : CoreId) (i : Nat) : Bool :=
  if inCoreImgHw cid i then
    let lo := coreImgHwAt cid i
    if lo.extractLsb' 0 2 != 3#2 then
      let dec := decodeStage1Eval (0#16 ++ lo)
      (dec.decoded_rs1 != 20#5) && (dec.decoded_rs2 != 20#5)
    else if inCoreImgHw cid (i + 1) then
      let dec := decodeStage1Eval (coreImgHwAt cid (i + 1) ++ lo)
      (dec.decoded_rs1 != 20#5) && (dec.decoded_rs2 != 20#5)
    else false
  else false

private def imgStoreSafe (cid : CoreId) (i : Nat) (d : DecodedBioInstr) : Bool :=
  match d.instr.op with
  | .SB .. | .SH .. | .SW .. =>
    d.rd.isNone && (2 * i + d.size + 4 < 4 * (coreHwLen cid / 2))
  | _ => true

private noncomputable def imgStepSafeAt (cid : CoreId) (i : Nat) : Bool :=
  if i < coreHwLen cid then
    let lo := coreHwAt cid i
    let isCompr := lo.extractLsb' 0 2 != 3#2
    if !isCompr && !(i + 1 < coreHwLen cid) then false
    else
      let full32 : W32 := if isCompr then 0#16 ++ lo else coreHwAt cid (i + 1) ++ lo
      match bioDecode lo full32 with
      | some d =>
        bioRefinableInstr d && (d.size == 2 || d.size == 4) &&
        imgNoQuantaAt cid (i + d.size / 2) &&
        imgStoreSafe cid i d
      | none =>
        let dec := decodeStage1Eval full32
        let r1 := dec.decoded_rs1
        let r2 := dec.decoded_rs2
        (r1 != 20#5) && (r2 != 20#5) && (r1 != 30#5) && (r2 != 30#5) &&
        (r1 != 16#5) && (r1 != 17#5) && (r1 != 18#5) && (r1 != 19#5) &&
        (r2 != 16#5) && (r2 != 17#5) && (r2 != 18#5) && (r2 != 19#5)
  else false

private noncomputable def pcStepSafe (cid : CoreId) (pc : W32) : Bool :=
  (pc.toNat % 2 == 0) && imgStepSafeAt cid (pc.toNat / 2)

private def AllSafe (cid : CoreId) (tr : IoTr) : Prop :=
  ∀ e ∈ tr, pcStepSafe cid e.1 = true

private def dedupBV (xs : L32) : L32 :=
  xs.foldl (fun acc x => if acc.any (· == x) then acc else x :: acc) []

private theorem all_of_dedupBV {p : W32 → Bool} {xs : L32}
    (h : (dedupBV xs).all p = true) : ∀ x ∈ xs, p x = true := by
  have hgo : ∀ (ys acc : L32),
      (ys.foldl (fun a x => if a.any (· == x) then a else x :: a) acc).all p = true →
      (∀ x ∈ acc, p x = true) ∧ (∀ x ∈ ys, p x = true) := by
    intro ys
    induction ys with
    | nil =>
      intro acc ha
      exact ⟨List.all_eq_true.mp ha, fun _ h => nomatch h⟩
    | cons y rest ih =>
      intro acc ha
      simp only [List.foldl_cons] at ha
      obtain ⟨hacc', hrest⟩ := ih _ ha
      by_cases hc : acc.any (· == y) = true
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hc)] at hacc'
        refine ⟨hacc', fun x hx => ?_⟩
        rcases List.mem_cons.mp hx with rfl | hr
        · obtain ⟨z, hz, hzy⟩ := List.any_eq_true.mp hc
          rw [beq_iff_eq] at hzy
          exact hzy ▸ hacc' z hz
        · exact hrest x hr
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hc)] at hacc'
        refine ⟨fun x hx => hacc' x (List.mem_cons_of_mem _ hx), fun x hx => ?_⟩
        rcases List.mem_cons.mp hx with rfl | hr
        · exact hacc' x List.mem_cons_self
        · exact hrest x hr
  exact (hgo xs [] h).2

private theorem allSafe_nil (cid : CoreId) : AllSafe cid [] := fun _ h => nomatch h

private theorem allSafe_nil_iff (cid : CoreId) : AllSafe cid [] ↔ True :=
  ⟨fun _ => trivial, fun _ => allSafe_nil cid⟩

private theorem allSafe_cons_iff {cid : CoreId} {e : W32 × BioIoOp}
    {rest : IoTr} :
    AllSafe cid (e :: rest) ↔ pcStepSafe cid e.1 = true ∧ AllSafe cid rest :=
  ⟨fun h => ⟨h e List.mem_cons_self, fun x hx => h x (List.mem_cons_of_mem _ hx)⟩,
   fun ⟨he, hr⟩ x hx => by
     rcases List.mem_cons.mp hx with rfl | h1
     · exact he
     · exact hr x h1⟩

private theorem allSafe_append_iff {cid : CoreId} {a b : IoTr} :
    AllSafe cid (a ++ b) ↔ AllSafe cid a ∧ AllSafe cid b :=
  ⟨fun h => ⟨fun e he => h e (List.mem_append_left _ he),
    fun e he => h e (List.mem_append_right _ he)⟩,
   fun ⟨ha, hb⟩ e he => by
     rcases List.mem_append.mp he with h1 | h2
     · exact ha e h1
     · exact hb e h2⟩

private theorem allSafe_of_all {cid : CoreId} {tr : IoTr}
    (h : (dedupBV (tr.map Prod.fst)).all (pcStepSafe cid) = true) : AllSafe cid tr :=
  fun e he => all_of_dedupBV h e.1 (List.mem_map_of_mem he)

private theorem allSafe_of_map_fst {cid : CoreId} {tr tr' : IoTr}
    (h : tr.map Prod.fst = tr'.map Prod.fst) (hs : AllSafe cid tr') : AllSafe cid tr := by
  intro e he
  have hm : e.1 ∈ tr'.map Prod.fst := h ▸ List.mem_map_of_mem he
  rcases List.mem_map.mp hm with ⟨e', he', hEq⟩
  exact hEq ▸ hs e' he'

private theorem allSafe_flatten_map {α : Type} {cid : CoreId}
    {xs : List α} {f : α → IoTr}
    (h : ∀ x ∈ xs, AllSafe cid (f x)) : AllSafe cid (xs.map f).flatten := fun e he => by
  rcases List.mem_flatten.mp he with ⟨ys, hys, hey⟩
  rcases List.mem_map.mp hys with ⟨x, hx, rfl⟩
  exact h x hx e hey

private theorem allSafe_purePcs_mem {cid : CoreId} {pcs : L32}
    (hp : ∀ pc ∈ pcs, pcStepSafe cid pc = true) : AllSafe cid (purePcs pcs) := by
  intro e he
  unfold purePcs at he
  rcases List.mem_map.mp he with ⟨pc, hpc, rfl⟩
  exact hp pc hpc

private theorem fifoId_cases (fid : FifoId) :
    fid = 0 ∨ fid = 1 ∨ fid = 2 ∨ fid = 3 := by
  rcases fid with ⟨n, hn⟩
  match n, hn with
  | 0, _ => exact Or.inl rfl
  | 1, _ => exact Or.inr (Or.inl rfl)
  | 2, _ => exact Or.inr (Or.inr (Or.inl rfl))
  | 3, _ => exact Or.inr (Or.inr (Or.inr rfl))

private theorem ed4_noQuantaPc0 :
    imgNoQuantaAt 0 0 = true ∧ imgNoQuantaAt 1 0 = true ∧
    imgNoQuantaAt 2 0 = true ∧ imgNoQuantaAt 3 0 = true := by
  decide +kernel

private theorem allSafe_feMulTr (cid : CoreId) : AllSafe cid (feMulTr cid) := by
  rcases coreId_cases cid with rfl | rfl | rfl | rfl
  · exact allSafe_of_all (cid := 0) (by decide +kernel)
  · exact allSafe_of_all (cid := 1) (by decide +kernel)
  · exact allSafe_of_all (cid := 2) (by decide +kernel)
  · exact allSafe_of_all (cid := 3) (by decide +kernel)

private theorem allSafe_feSqrTr (cid : CoreId) : AllSafe cid (feSqrTr cid) := by
  rcases coreId_cases cid with rfl | rfl | rfl | rfl
  · exact allSafe_of_all (cid := 0) (by decide +kernel)
  · exact allSafe_of_all (cid := 1) (by decide +kernel)
  · exact allSafe_of_all (cid := 2) (by decide +kernel)
  · exact allSafe_of_all (cid := 3) (by decide +kernel)

private theorem allSafe_feMulAFifoTr_c0 (a : L32) :
    AllSafe 0 (feMulAFifoTr 0 a) := by
  rcases a with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals try exact allSafe_nil 0
  exact allSafe_of_map_fst (tr' := feMulAFifoTr 0 (List.replicate 8 0#32))
    (by simp_map [feMulAFifoTr, purePcs, List.replicate])
    (allSafe_of_all (by decide +kernel))

private theorem allSafe_feMulAFifoTr_c1 (a : L32) :
    AllSafe 1 (feMulAFifoTr 1 a) := by
  rcases a with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals try exact allSafe_nil 1
  exact allSafe_of_map_fst (tr' := feMulAFifoTr 1 (List.replicate 8 0#32))
    (by simp_map [feMulAFifoTr, purePcs, List.replicate])
    (allSafe_of_all (by decide +kernel))

private theorem allSafe_feMulAFifoTr_c3 (a : L32) :
    AllSafe 3 (feMulAFifoTr 3 a) := by
  rcases a with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals try exact allSafe_nil 3
  exact allSafe_of_map_fst (tr' := feMulAFifoTr 3 (List.replicate 8 0#32))
    (by simp_map [feMulAFifoTr, purePcs, List.replicate])
    (allSafe_of_all (by decide +kernel))

private theorem allSafe_feSubBaFifoTr (cid : CoreId) (hc : cid = 0 ∨ cid = 1)
    (p q : FifoId) (a b : L32) : AllSafe cid (feSubBaFifoTr p q a b) := by
  rcases a with
    _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, _ | ⟨a7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals try exact allSafe_nil cid
  rcases b with
    _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals try exact allSafe_nil cid
  have hm : (feSubBaFifoTr p q [a0, a1, a2, a3, a4, a5, a6, a7]
      [b0, b1, b2, b3, b4, b5, b6, b7]).map Prod.fst =
      (feSubBaFifoTr 0 0 (List.replicate 8 0#32) (List.replicate 8 0#32)).map Prod.fst := by
    simp_map [feSubBaFifoTr, subBaFifoStepTr, purePcs, List.replicate]
  rcases hc with rfl | rfl
  · exact allSafe_of_map_fst hm (allSafe_of_all (by decide +kernel))
  · exact allSafe_of_map_fst hm (allSafe_of_all (by decide +kernel))

private theorem allSafe_feAddFifoTr (cid : CoreId) (hc : cid = 0 ∨ cid = 1)
    (p q : FifoId) (a b : L32) : AllSafe cid (feAddFifoTr p q a b) := by
  rcases a with
    _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, _ | ⟨a7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals try exact allSafe_nil cid
  rcases b with
    _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals try exact allSafe_nil cid
  have hm : (feAddFifoTr p q [a0, a1, a2, a3, a4, a5, a6, a7]
      [b0, b1, b2, b3, b4, b5, b6, b7]).map Prod.fst =
      (feAddFifoTr 0 0 (List.replicate 8 0#32) (List.replicate 8 0#32)).map Prod.fst := by
    simp_map [feAddFifoTr, addFifoStepATr, addFifoStepBTr, purePcs, List.replicate]
  rcases hc with rfl | rfl
  · exact allSafe_of_map_fst hm (allSafe_of_all (by decide +kernel))
  · exact allSafe_of_map_fst hm (allSafe_of_all (by decide +kernel))

private theorem allSafe_c0PopX16 (ws : L32) : AllSafe 0 (c0PopX16Tr ws) := by
  unfold c0PopX16Tr
  simp only [allSafe_append_iff]
  refine ⟨⟨allSafe_of_all (by decide +kernel), allSafe_flatten_map fun _ _ => ?_⟩,
    allSafe_of_all (by decide +kernel)⟩
  simp only [allSafe_cons_iff, allSafe_nil_iff]
  decide +kernel

private theorem allSafe_c0PushX18N (ws : L32) : AllSafe 0 (c0PushX18NTr ws) := by
  unfold c0PushX18NTr
  simp only [allSafe_append_iff]
  refine ⟨allSafe_flatten_map fun _ _ => ?_, allSafe_of_all (by decide +kernel)⟩
  simp only [allSafe_cons_iff, allSafe_nil_iff]
  decide +kernel

private theorem allSafe_c0PushX18 (ws : L32) : AllSafe 0 (c0PushX18Tr ws) := by
  unfold c0PushX18Tr
  simp only [allSafe_cons_iff, allSafe_c0PushX18N, and_true]
  decide +kernel

private theorem allSafe_c0WaitEv (m : W32) : AllSafe 0 (c0WaitEvTr m) := by
  unfold c0WaitEvTr
  simp only [allSafe_cons_iff, allSafe_nil_iff]
  decide +kernel

private theorem allSafe_c0AddSubCt (neg : Bool) (a b : L32) :
    AllSafe 0 (c0AddSubCtTr neg a b) := by
  cases neg
  · unfold c0AddSubCtTr
    simp_ite [allSafe_append_iff]
    exact ⟨allSafe_of_all (by decide +kernel), allSafe_feSubBaFifoTr 0 (Or.inl rfl) 1 0 a b⟩
  · unfold c0AddSubCtTr
    simp only [↓reduceIte, allSafe_append_iff]
    exact ⟨allSafe_of_all (by decide +kernel), allSafe_feAddFifoTr 0 (Or.inl rfl) 1 0 a b⟩

private theorem allSafe_c0Madd (h : Fin 2) (idx : Fin 32) (neg : Bool)
    (X Y M0 M1 E F : L32) :
    AllSafe 0 (c0MaddTr h idx neg X Y M0 M1 E F) := by
  unfold c0MaddTr
  simp only [allSafe_append_iff, allSafe_c0WaitEv, allSafe_c0AddSubCt, allSafe_feMulTr,
    allSafe_feMulAFifoTr_c0]
  repeat' apply And.intro
  all_goals first
    | trivial
    | exact allSafe_of_all (by decide +kernel)
    | (simp only [allSafe_cons_iff, allSafe_nil_iff]
       decide +kernel)
    | (split
       · rw [allSafe_append_iff, allSafe_cons_iff]
         refine ⟨⟨by decide +kernel, allSafe_flatten_map fun _ _ => ?_⟩,
           allSafe_of_all (by decide +kernel)⟩
         simp only [allSafe_cons_iff, allSafe_nil_iff]
         decide +kernel
       · exact allSafe_nil 0)

private theorem allSafe_c0PtDbl (X A B Gneg F' Eneg : L32) :
    AllSafe 0 (c0PtDblTr X A B Gneg F' Eneg) := by
  unfold c0PtDblTr
  rcases X with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals try exact allSafe_nil 0
  rcases Gneg with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals try exact allSafe_nil 0
  simp only [allSafe_append_iff, allSafe_c0PushX18N, allSafe_feSqrTr,
    allSafe_feSubBaFifoTr 0 (Or.inl rfl), allSafe_c0PopX16]
  repeat' apply And.intro
  all_goals first
    | trivial
    | exact allSafe_of_all (by decide +kernel)
    | (simp only [allSafe_cons_iff, allSafe_nil_iff]
       decide +kernel)
    | (apply allSafe_flatten_map
       intro _ _
       simp only [allSafe_cons_iff, allSafe_nil_iff]
       decide +kernel)

private theorem allSafe_c0FullTr (inp : C0RunInputs) : AllSafe 0 (c0FullTr inp) := by
  have hComb : ∀ rds X, AllSafe 0 (c0CombLoopTr rds X) := by
    intro rds
    induction rds with
    | nil =>
      intro _
      exact allSafe_nil 0
    | cons rd rest ih =>
      intro X
      unfold c0CombLoopTr c0CombRoundTr c0MaddInTr
      simp only [allSafe_append_iff, allSafe_c0PtDbl, allSafe_c0Madd, ih]
      repeat' apply And.intro
      all_goals first | trivial | exact allSafe_of_all (by decide +kernel)
  have hSg : ∀ sgs d e, AllSafe 0 (c0SgLoopTr sgs d e) := by
    intro sgs
    induction sgs with
    | nil =>
      intro _ _
      exact allSafe_nil 0
    | cons sg rest ih =>
      intro d e
      unfold c0SgLoopTr
      cases rest with
      | nil =>
        simp only [allSafe_append_iff]
        repeat' apply And.intro
        all_goals first
          | exact allSafe_of_all (by decide +kernel)
          | (simp only [allSafe_cons_iff, allSafe_nil_iff]
             decide +kernel)
      | cons r2 rs =>
        simp only [allSafe_append_iff, allSafe_c0PopX16, ih]
        repeat' apply And.intro
        all_goals first
          | trivial
          | exact allSafe_of_all (by decide +kernel)
          | (simp only [allSafe_cons_iff, allSafe_nil_iff]
             decide +kernel)
          | (apply allSafe_flatten_map
             intro _ _
             simp only [allSafe_cons_iff, allSafe_nil_iff]
             decide +kernel)
  unfold c0FullTr c0PreLoopTr c0PostLoopTr c0MaddInTr
  simp only [allSafe_append_iff, allSafe_c0PopX16, allSafe_c0PushX18, allSafe_c0WaitEv,
    allSafe_feSubBaFifoTr 0 (Or.inl rfl), allSafe_c0Madd, hComb, hSg]
  repeat' apply And.intro
  all_goals first
    | trivial
    | exact allSafe_of_all (by decide +kernel)
    | (simp only [allSafe_cons_iff, allSafe_nil_iff]
       decide +kernel)

private theorem allSafe_c1PopX17 (ws : L32) : AllSafe 1 (c1PopX17Tr ws) := by
  unfold c1PopX17Tr
  simp only [allSafe_append_iff]
  refine ⟨⟨allSafe_of_all (by decide +kernel), allSafe_flatten_map fun _ _ => ?_⟩,
    allSafe_of_all (by decide +kernel)⟩
  simp only [allSafe_cons_iff, allSafe_nil_iff]
  decide +kernel

private theorem allSafe_c1PushX19 (ws : L32) : AllSafe 1 (c1PushX19Tr ws) := by
  rcases ws with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals try exact allSafe_nil 1
  exact allSafe_of_map_fst (tr' := c1PushX19Tr (List.replicate 8 0#32))
    (by simp_map [c1PushX19Tr, List.replicate])
    (allSafe_of_all (by decide +kernel))

private theorem allSafe_c1PushX19S1 (w0 w1 w2 w3 w4 w5 w6 : W32) :
    AllSafe 1 (c1PushX19S1Tr w0 w1 w2 w3 w4 w5 w6) :=
  allSafe_of_map_fst (tr' := c1PushX19S1Tr 0#32 0#32 0#32 0#32 0#32 0#32 0#32)
    (by simp_map [c1PushX19S1Tr])
    (allSafe_of_all (by decide +kernel))

private theorem allSafe_c1WaitEv (m : W32) : AllSafe 1 (c1WaitEvTr m) := by
  unfold c1WaitEvTr
  simp only [allSafe_cons_iff, allSafe_nil_iff]
  decide +kernel

private theorem allSafe_c1AddSubCt (neg : Bool) (a b : L32) :
    AllSafe 1 (c1AddSubCtTr neg a b) := by
  cases neg
  · unfold c1AddSubCtTr
    simp_ite [allSafe_append_iff]
    exact ⟨allSafe_of_all (by decide +kernel), allSafe_feAddFifoTr 1 (Or.inr rfl) 0 1 a b⟩
  · unfold c1AddSubCtTr
    simp only [↓reduceIte, allSafe_append_iff]
    exact ⟨allSafe_of_all (by decide +kernel), allSafe_feSubBaFifoTr 1 (Or.inr rfl) 0 1 a b⟩

private theorem allSafe_c1MaddPushH (ws : L32) : AllSafe 1 (c1MaddPushHTr ws) := by
  rcases ws with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals try exact allSafe_nil 1
  exact allSafe_of_map_fst (tr' := c1MaddPushHTr (List.replicate 8 0#32))
    (by simp_map [c1MaddPushHTr, List.replicate])
    (allSafe_of_all (by decide +kernel))

private theorem allSafe_c1Madd (h : Fin 2) (idx : Fin 32) (neg : Bool)
    (y x m0 gEff : L32) : AllSafe 1 (c1MaddTr h idx neg y x m0 gEff) := by
  unfold c1MaddTr
  simp only [allSafe_append_iff, allSafe_c1WaitEv, allSafe_c1AddSubCt, allSafe_feMulTr,
    allSafe_feMulAFifoTr_c1]
  repeat' apply And.intro
  all_goals first
    | trivial
    | exact allSafe_of_all (by decide +kernel)
    | (simp only [allSafe_cons_iff, allSafe_nil_iff]
       decide +kernel)
    | (split
       · exact allSafe_c1MaddPushH _
       · exact allSafe_nil 1)

private theorem allSafe_c1PtDbl (y a gNeg : L32) :
    AllSafe 1 (c1PtDblTr y a gNeg) := by
  unfold c1PtDblTr
  dsimp only
  split
  · simp only [allSafe_append_iff, allSafe_c1PushX19S1, allSafe_feSqrTr,
      allSafe_feAddFifoTr 1 (Or.inr rfl), allSafe_c1PopX17, allSafe_feMulTr]
    repeat' apply And.intro
    all_goals first
      | trivial
      | exact allSafe_of_all (by decide +kernel)
      | (simp only [allSafe_cons_iff, allSafe_nil_iff]
         decide +kernel)
  · exact allSafe_nil 1

private theorem allSafe_c1FullTr (inp : C1RunInputs) : AllSafe 1 (c1FullTr inp) := by
  have hComb : ∀ rds Y, AllSafe 1 (c1CombLoopTr rds Y) := by
    intro rds
    induction rds with
    | nil =>
      intro _
      exact allSafe_nil 1
    | cons rd rest ih =>
      intro Y
      unfold c1CombLoopTr c1CombRoundTr c1MaddInTr
      simp only [allSafe_append_iff, allSafe_c1PtDbl, allSafe_c1Madd, ih]
      repeat' apply And.intro
      all_goals first | trivial | exact allSafe_of_all (by decide +kernel)
  have hSg : ∀ sgs d e, AllSafe 1 (c1SgLoopTr sgs d e) := by
    intro sgs
    induction sgs with
    | nil =>
      intro _ _
      exact allSafe_nil 1
    | cons sg rest ih =>
      intro d e
      unfold c1SgLoopTr c1SgIterTr
      simp only [allSafe_append_iff, allSafe_c1PopX17, ih]
      repeat' apply And.intro
      all_goals first
        | trivial
        | exact allSafe_of_all (by decide +kernel)
        | (simp only [allSafe_cons_iff, allSafe_nil_iff]
           decide +kernel)
        | (apply allSafe_flatten_map
           intro _ _
           simp only [allSafe_cons_iff, allSafe_nil_iff]
           decide +kernel)
  unfold c1FullTr c1PreLoopTr c1PostLoopTr c1E0FwdTr c1MaddInTr
  simp only [allSafe_append_iff, allSafe_c1WaitEv, allSafe_feAddFifoTr 1 (Or.inr rfl),
    allSafe_c1PushX19, allSafe_feMulTr, allSafe_c1Madd, allSafe_c1PopX17, hComb, hSg]
  repeat' apply And.intro
  all_goals first
    | trivial
    | exact allSafe_of_all (by decide +kernel)
    | (simp only [allSafe_cons_iff, allSafe_nil_iff]
       decide +kernel)
    | (apply allSafe_flatten_map
       intro _ _
       simp only [allSafe_cons_iff, allSafe_nil_iff]
       decide +kernel)

private theorem allSafe_c2WaitEv (m : W32) : AllSafe 2 (c2WaitEvTr m) := by
  unfold c2WaitEvTr
  simp only [allSafe_cons_iff, allSafe_nil_iff]
  decide +kernel

private theorem allSafe_c2BcastCmd (cmd : W32) : AllSafe 2 (c2BcastCmdTr cmd) := by
  unfold c2BcastCmdTr
  simp only [allSafe_cons_iff, allSafe_nil_iff]
  decide +kernel

private theorem allSafe_c2PopX18 (ws : L32) : AllSafe 2 (c2PopX18Tr ws) := by
  rcases ws with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals try exact allSafe_nil 2
  exact allSafe_of_map_fst (tr' := c2PopX18Tr (List.replicate 8 0#32))
    (by simp_map [c2PopX18Tr, List.replicate])
    (allSafe_of_all (by decide +kernel))

private theorem allSafe_c2PopX19 (ws : L32) : AllSafe 2 (c2PopX19Tr ws) := by
  unfold c2PopX19Tr
  simp only [allSafe_append_iff]
  refine ⟨⟨allSafe_of_all (by decide +kernel), allSafe_flatten_map fun _ _ => ?_⟩,
    allSafe_of_all (by decide +kernel)⟩
  simp only [allSafe_cons_iff, allSafe_nil_iff]
  decide +kernel

private theorem allSafe_c2PushFifo (fid : FifoId) (ws : L32) :
    AllSafe 2 (c2PushFifoTr fid ws) := by
  unfold c2PushFifoTr
  rcases fifoId_cases fid with rfl | rfl | rfl | rfl <;> (
    simp only [allSafe_append_iff]
    refine ⟨⟨allSafe_of_all (by decide +kernel), allSafe_flatten_map fun _ _ => ?_⟩,
      allSafe_of_all (by decide +kernel)⟩
    simp only [allSafe_cons_iff, allSafe_nil_iff]
    decide +kernel)

private theorem allSafe_c2GetCmd (isHi : Bool) : AllSafe 2 (c2GetCmdTr isHi) := by
  cases isHi <;> exact allSafe_of_all (by decide +kernel)

private theorem allSafe_c2DivstepsHalf (is10 : Bool) : AllSafe 2 (c2DivstepsHalfTr is10) := by
  cases is10 <;> exact allSafe_of_all (by decide +kernel)

private theorem allSafe_c2SubPop (cVals gVals : L32) :
    AllSafe 2 (c2SubPopX18PushX16Tr cVals gVals) := by
  unfold c2SubPopX18PushX16Tr
  split
  · dsimp only
    exact allSafe_of_map_fst
      (tr' := c2SubPopX18PushX16Tr (List.replicate 8 0#32) (List.replicate 8 0#32))
      (by simp_map [c2SubPopX18PushX16Tr, pfSub8, List.replicate, purePcs])
      (allSafe_of_all (by decide +kernel))
  · exact allSafe_nil 2

private theorem allSafe_c2Madd (neg isHi hasNext nextIsHi : Bool)
    (zVals cVals : L32) :
    AllSafe 2 (c2MaddTr neg isHi hasNext nextIsHi zVals cVals) := by
  unfold c2MaddTr
  simp only [allSafe_append_iff, allSafe_c2PopX18, allSafe_c2PushFifo, allSafe_feMulTr,
    allSafe_c2WaitEv]
  repeat' apply And.intro
  all_goals first
    | trivial
    | exact allSafe_of_all (by decide +kernel)
    | (cases neg <;> exact allSafe_of_all (by decide +kernel))
    | (cases hasNext
       · simp_ite
         exact allSafe_nil 2
       · simp only [↓reduceIte, allSafe_append_iff, allSafe_c2GetCmd]
         exact ⟨⟨allSafe_of_all (by decide +kernel), trivial⟩,
           allSafe_of_all (by decide +kernel)⟩)
    | (cases isHi
       · simp_ite
         exact allSafe_nil 2
       · simp only [↓reduceIte, allSafe_append_iff, allSafe_c2WaitEv]
         exact ⟨allSafe_of_all (by decide +kernel), trivial⟩)

private theorem allSafe_core2FullTr (w : Core2Witness) : AllSafe 2 (core2FullTr w) := by
  have hComb : ∀ rds bs zVals, AllSafe 2 (c2CombLoopTrace bs zVals rds).1 := by
    intro rds
    induction rds with
    | nil =>
      intro _ _
      exact allSafe_nil 2
    | cons cr rest ih =>
      intro bs zVals
      unfold c2CombLoopTrace c2CombRoundStep
      dsimp only
      simp only [allSafe_append_iff, allSafe_feSqrTr, allSafe_c2WaitEv, allSafe_c2SubPop,
        allSafe_feMulTr, allSafe_c2BcastCmd, allSafe_c2Madd, ih]
      repeat' apply And.intro
      all_goals first | trivial | exact allSafe_of_all (by decide +kernel)
  have hSg : ∀ sgs m f0 g0, AllSafe 2 (c2SgLoopTrace m f0 g0 sgs).1 := by
    intro sgs
    induction sgs with
    | nil =>
      intro _ _ _
      exact allSafe_nil 2
    | cons p rest ih =>
      intro m f0 g0
      unfold c2SgLoopTrace c2SgRoundTr
      dsimp only
      simp only [allSafe_append_iff, allSafe_c2DivstepsHalf, ih]
      repeat' apply And.intro
      all_goals first
        | trivial
        | exact allSafe_of_all (by decide +kernel)
        | (simp only [allSafe_cons_iff, allSafe_nil_iff]
           decide +kernel)
  unfold core2FullTr c2Phase1InitTr c2Phase4InitTr c2SgLastAndPhase5Tr
  dsimp only
  simp only [allSafe_append_iff, allSafe_c2PopX18, allSafe_c2GetCmd, allSafe_c2WaitEv,
    allSafe_c2BcastCmd, allSafe_c2Madd, allSafe_c2PushFifo, allSafe_c2DivstepsHalf,
    allSafe_c2PopX19, hComb, hSg]
  repeat' apply And.intro
  all_goals first
    | trivial
    | exact allSafe_of_all (by decide +kernel)
    | (simp only [allSafe_cons_iff, allSafe_nil_iff]
       decide +kernel)
    | (apply allSafe_flatten_map
       intro _ _
       simp only [allSafe_cons_iff, allSafe_nil_iff]
       decide +kernel)

private theorem allSafe_c3WaitEv (m : W32) : AllSafe 3 (c3WaitEvTr m) := by
  unfold c3WaitEvTr
  simp only [allSafe_cons_iff, allSafe_nil_iff]
  decide +kernel

private theorem allSafe_c3PopX19 (ws : L32) : AllSafe 3 (c3PopX19Tr ws) := by
  unfold c3PopX19Tr
  simp only [allSafe_append_iff]
  refine ⟨⟨allSafe_of_all (by decide +kernel), allSafe_flatten_map fun _ _ => ?_⟩,
    allSafe_of_all (by decide +kernel)⟩
  simp only [allSafe_cons_iff, allSafe_nil_iff]
  decide +kernel

private theorem allSafe_c3PopX16 (ws : L32) : AllSafe 3 (c3PopX16Tr ws) := by
  rcases ws with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals try exact allSafe_nil 3
  exact allSafe_of_map_fst (tr' := c3PopX16Tr (List.replicate 8 0#32))
    (by simp_map [c3PopX16Tr, List.replicate])
    (allSafe_of_all (by decide +kernel))

private theorem allSafe_c3PushX18 (ws : L32) : AllSafe 3 (c3PushX18Tr ws) := by
  rcases ws with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals try exact allSafe_nil 3
  exact allSafe_of_map_fst (tr' := c3PushX18Tr (List.replicate 8 0#32))
    (by simp_map [c3PushX18Tr, List.replicate])
    (allSafe_of_all (by decide +kernel))

private theorem allSafe_c3AddX18X19 (xs ys : L32) :
    AllSafe 3 (c3AddX18X19Tr xs ys) := by
  rcases xs with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals try exact allSafe_nil 3
  rcases ys with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals try exact allSafe_nil 3
  exact allSafe_of_map_fst
    (tr' := c3AddX18X19Tr (List.replicate 8 0#32) (List.replicate 8 0#32))
    (by simp_map [c3AddX18X19Tr, List.replicate, purePcs])
    (allSafe_of_all (by decide +kernel))

private theorem allSafe_c3SubPop (s h : L32) :
    AllSafe 3 (c3SubPopX19PushX17Tr s h) := by
  unfold c3SubPopX19PushX17Tr
  split
  · dsimp only
    exact allSafe_of_map_fst
      (tr' := c3SubPopX19PushX17Tr (List.replicate 8 0#32) (List.replicate 8 0#32))
      (by simp_map [c3SubPopX19PushX17Tr, pfSub8, List.replicate, purePcs])
      (allSafe_of_all (by decide +kernel))
  · exact allSafe_nil 3

private theorem allSafe_c3MaddS1 (cmd : W32) (cOut : L32) :
    AllSafe 3 (c3MaddS1Tr cmd cOut) := by
  unfold c3MaddS1Tr
  simp only [allSafe_append_iff, allSafe_c3WaitEv, allSafe_feMulTr, allSafe_c3PushX18]
  repeat' apply And.intro
  all_goals first
    | trivial
    | exact allSafe_of_all (by decide +kernel)
    | (simp only [allSafe_cons_iff, allSafe_nil_iff]
       decide +kernel)

private theorem allSafe_sgUpdateFgTr (n : Nat) : AllSafe 3 (sgUpdateFgTr n) := by
  unfold sgUpdateFgTr
  apply allSafe_purePcs_mem
  intro pc hpc
  rcases List.mem_map.mp hpc with ⟨x, hx, rfl⟩
  have hP : ∀ {l : List Nat} {v : Nat}, v ∈ l →
      (dedupBV (l.map w32)).all (pcStepSafe 3) = true →
      pcStepSafe 3 (w32 v) = true := fun hv hl =>
    all_of_dedupBV hl _ (List.mem_map_of_mem hv)
  simp only [List.mem_append, List.mem_flatten, List.mem_replicate] at hx
  rcases hx with (((h1 | ((h2a | h2b) | h2c)) | ⟨_, ⟨_, rfl⟩, h3⟩) | ((h4a | h4b) | h4c)) | h5
  · exact hP h1 (by decide +kernel)
  · exact hP h2a (by decide +kernel)
  · exact hP h2b (by decide +kernel)
  · exact hP h2c (by decide +kernel)
  · exact hP h3 (by decide +kernel)
  · exact hP h4a (by decide +kernel)
  · exact hP h4b (by decide +kernel)
  · exact hP h4c (by decide +kernel)
  · exact hP h5 (by decide +kernel)

private theorem allSafe_c3CombRound (rd : Core3CombRound) : AllSafe 3 (c3CombRoundTr rd) := by
  unfold c3CombRoundTr
  dsimp only
  simp only [allSafe_append_iff, allSafe_c3WaitEv, allSafe_c3AddX18X19, allSafe_feSqrTr,
    allSafe_c3SubPop, allSafe_feMulTr, allSafe_c3MaddS1, allSafe_c3PopX16,
    allSafe_feMulAFifoTr_c3]
  repeat' apply And.intro
  all_goals first
    | trivial
    | exact allSafe_of_all (by decide +kernel)
    | (simp only [allSafe_cons_iff, allSafe_nil_iff]
       decide +kernel)

private theorem allSafe_core3FullTr (w : Core3Witness) : AllSafe 3 (core3FullTr w) := by
  have hSg : ∀ sgs f g, AllSafe 3 (c3SgLoopTrace f g sgs).1 := by
    intro sgs
    induction sgs with
    | nil =>
      intro _ _
      exact allSafe_nil 3
    | cons sr rest ih =>
      intro f g
      unfold c3SgLoopTrace c3SgRoundStep
      dsimp only
      simp only [allSafe_append_iff, allSafe_sgUpdateFgTr, ih]
      repeat' apply And.intro
      all_goals first
        | trivial
        | exact allSafe_of_all (by decide +kernel)
        | (simp only [allSafe_cons_iff, allSafe_nil_iff]
           decide +kernel)
        | (split
           · exact allSafe_nil 3
           · exact allSafe_of_all (by decide +kernel))
        | (apply allSafe_purePcs_mem
           intro pc hpc
           rcases List.mem_map.mp hpc with ⟨x, hx, rfl⟩
           rcases List.mem_flatten.mp hx with ⟨l, hl, hxl⟩
           rw [List.mem_replicate] at hl
           rw [hl.2] at hxl
           exact List.all_eq_true.mp (by decide +kernel :
             ([0x744, 0x746, 0x748, 0x74a, 0x74c, 0x74e].map w32).all
               (pcStepSafe 3) = true) _ (List.mem_map_of_mem hxl))
  unfold core3FullTr c3Phase1InitTr c3Phase4InitTr c3SgLastTr
  dsimp only
  simp only [allSafe_append_iff, allSafe_c3WaitEv, allSafe_c3PopX19, allSafe_feMulTr,
    allSafe_c3MaddS1, allSafe_sgUpdateFgTr, hSg]
  repeat' apply And.intro
  all_goals first
    | trivial
    | exact allSafe_of_all (by decide +kernel)
    | (simp only [allSafe_cons_iff, allSafe_nil_iff]
       decide +kernel)
    | exact allSafe_flatten_map fun rd _ => allSafe_c3CombRound rd
    | (apply allSafe_flatten_map
       intro _ _
       simp only [allSafe_cons_iff, allSafe_nil_iff]
       decide +kernel)

private theorem ed4CoreTr_allSafe (rWords : L32) (cid : CoreId) :
    AllSafe cid (ed4CoreTr rWords cid) := by
  rcases coreId_cases cid with rfl | rfl | rfl | rfl
  · exact allSafe_c0FullTr _
  · exact allSafe_c1FullTr _
  · exact allSafe_core2FullTr _
  · exact allSafe_core3FullTr _

private theorem bioReadWord32_agree_of_textLoaded (cid : CoreId) {sh1 sh2 : SSt}
    (h1 : coreImemLoaded cid (sh1.imems.get cid))
    (h2 : coreImemLoaded cid (sh2.imems.get cid))
    (addr : W32) (hlt : addr.toNat < 4 * (coreHwLen cid / 2)) :
    bioReadWord32 cid sh2 addr = bioReadWord32 cid sh1 addr := by
  have hlt1000 : addr.toNat < 0x1000 := by
    have := coreTextBytes_lt_0x1000 cid
    unfold coreHwLen at hlt
    omega
  have hex : addr.extractLsb' 2 10 = BitVec.ofNat 10 (addr.toNat / 4) := by
    apply BitVec.eq_of_toNat_eq
    simp_ext
  unfold bioReadWord32
  rw [routeAddr_localRam_of_lt_0x1000 sh2.filter addr hlt1000,
    routeAddr_localRam_of_lt_0x1000 sh1.filter addr hlt1000, hex]
  dsimp only
  let w := addr.toNat / 4
  have h2w : 2 * w < coreHwLen cid := by omega
  have h2w1 : 2 * w + 1 < coreHwLen cid := by omega
  apply BitVec.eq_of_getLsbD_eq
  intro b hb
  by_cases hb16 : b < 16
  · have ha1 := h1.1 (2 * w) h2w
    have ha2 := h2.1 (2 * w) h2w
    simp only [show (2 * w) % 2 = 0 by omega, show (0 : Nat) ≠ 1 by decide, ↓reduceIte,
      Nat.mul_div_cancel_left w (by decide : 0 < 2)] at ha1 ha2
    have hlo := congrArg (fun v : BitVec 16 => v.getLsbD b) (ha2.trans ha1.symm)
    simpa [BitVec.getLsbD_extractLsb', hb16] using hlo
  · have ha1 := h1.1 (2 * w + 1) h2w1
    have ha2 := h2.1 (2 * w + 1) h2w1
    simp only [show (2 * w + 1) % 2 = 1 by omega, ↓reduceIte,
      show (2 * w + 1) / 2 = w by omega] at ha1 ha2
    have hhi := congrArg (fun v : BitVec 16 => v.getLsbD (b - 16)) (ha2.trans ha1.symm)
    simp only [BitVec.getLsbD_extractLsb', show b - 16 < 16 by omega,
      decide_true, Bool.true_and, show 16 + (b - 16) = b by omega] at hhi
    exact hhi

private theorem picoDecodeAll_rs_eq (m : W32) :
    (picoDecodeAll m).decoded_rs1 = (decodeStage1Eval m).decoded_rs1 ∧
    (picoDecodeAll m).decoded_rs2 = (decodeStage1Eval m).decoded_rs2 :=
  ⟨congrArg PicoDecState.decoded_rs1 (picoDecodeAll_eq_direct m),
   congrArg PicoDecState.decoded_rs2 (picoDecodeAll_eq_direct m)⟩

private theorem ed4_noQuantaAt_of_cert (cid : CoreId) {sh : SSt}
    (hload : coreImemLoaded cid (sh.imems.get cid)) (i : Nat)
    (hchk : imgNoQuantaAt cid i = true) :
    NoQuantaRdAt cid sh (w32 (2 * i)) := by
  unfold imgNoQuantaAt at hchk
  by_cases hi : inCoreImgHw cid i = true
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hi)] at hchk
    have hlo := bioFetchHalf_img cid hload i hi
    unfold NoQuantaRdAt
    dsimp only
    rw [(picoDecodeAll_rs_eq _).1, (picoDecodeAll_rs_eq _).2]
    by_cases hcompr : ((coreImgHwAt cid i).extractLsb' 0 2 != 3#2) = true
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hcompr)] at hchk
      have hne : (coreImgHwAt cid i).extractLsb' 0 2 ≠ 3#2 := bne_iff_ne.mp hcompr
      have hLat : ∃ hi16 : BitVec 16,
          picoLatchedWord cid sh (w32 (2 * i)) = hi16 ++ coreImgHwAt cid i := by
        unfold picoLatchedWord bioFetchWord32
        change ∃ hi16 : BitVec 16,
          (if ((w32 (2 * i)).getLsbD 1 &&
              (bioFetchHalf cid sh (w32 (2 * i))).extractLsb' 0 2 != 3#2) = true then
              0#16 ++ bioFetchHalf cid sh (w32 (2 * i))
            else
              bioFetchHalf cid sh (w32 (2 * i) + 2#32) ++
                bioFetchHalf cid sh (w32 (2 * i))) = hi16 ++ coreImgHwAt cid i
        rw [hlo]
        by_cases hcond : ((w32 (2 * i)).getLsbD 1 &&
            (coreImgHwAt cid i).extractLsb' 0 2 != 3#2) = true
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hcond)]
          exact ⟨0#16, rfl⟩
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hcond)]
          exact ⟨bioFetchHalf cid sh (w32 (2 * i) + 2#32), rfl⟩
      rcases hLat with ⟨hi16, hLat⟩
      rw [hLat, (decodeStage1Eval_rs_compr hi16 _ hne).1, (decodeStage1Eval_rs_compr hi16 _ hne).2]
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hchk
      exact hchk
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hcompr)] at hchk
      by_cases hi1 : inCoreImgHw cid (i + 1) = true
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hi1)] at hchk
        have hlt1 := coreImgHw_lt_0x1000 cid (i + 1) hi1
        have hadd2 : w32 (2 * i) + 2#32 = w32 (2 * (i + 1)) := by
          apply BitVec.eq_of_toNat_eq
          simp_bv
          omega
        have hLat : picoLatchedWord cid sh (w32 (2 * i)) =
            coreImgHwAt cid (i + 1) ++ coreImgHwAt cid i := by
          unfold picoLatchedWord bioFetchWord32
          change (if ((w32 (2 * i)).getLsbD 1 &&
              (bioFetchHalf cid sh (w32 (2 * i))).extractLsb' 0 2 != 3#2) = true then
              0#16 ++ bioFetchHalf cid sh (w32 (2 * i))
            else
              bioFetchHalf cid sh (w32 (2 * i) + 2#32) ++
                bioFetchHalf cid sh (w32 (2 * i))) = _
          rw [hlo, Bool.eq_false_iff.mpr hcompr, Bool.and_false]
          simp only [Bool.false_eq_true, ↓reduceIte, hadd2, bioFetchHalf_img cid hload (i + 1) hi1]
        rw [hLat]
        simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hchk
        exact hchk
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hi1)] at hchk
        cases hchk
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hi)] at hchk
    cases hchk

private theorem stepPrecond_of_pcStepSafe (cid : CoreId) (c : CSt)
    (sh : SSt) (env : BioCoreEnv)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hload : coreImemLoaded cid (sh.imems.get cid))
    (hsafe : pcStepSafe cid c.pc = true)
    (hpost : ∃ c' sh' st, stepCore cid c sh env = (c', sh', st) ∧
      (st = .stepped ∨ st = .trapped) ∧ coreImemLoaded cid (sh'.imems.get cid)) :
    StepPrecond cid c sh env := by
  unfold pcStepSafe at hsafe
  simp only [Bool.and_eq_true, beq_iff_eq] at hsafe
  rcases hsafe with ⟨hev, hsafe⟩
  unfold imgStepSafeAt at hsafe
  by_cases hi : c.pc.toNat / 2 < coreHwLen cid
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hi)] at hsafe
    let i := c.pc.toNat / 2
    have hi' : i < coreHwLen cid := hi
    have htb := coreTextBytes_lt_0x1000 cid
    have hpcEq : c.pc &&& ~~~1#32 = w32 (2 * i) := by
      rw [bv32_even_mask_eq c.pc hev]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_ofNat, i]
      have := c.pc.isLt
      omega
    have hlo : bioFetchHalf cid sh (c.pc &&& ~~~1#32) = coreHwAt cid i := by
      rw [hpcEq]
      exact bioFetchHalf_text cid hload i hi'
    let isCompr := (coreHwAt cid i).extractLsb' 0 2 != 3#2
    by_cases hbad32 : ((!isCompr) && !(decide (i + 1 < coreHwLen cid))) = true
    · change (if ((!isCompr) && !(decide (i + 1 < coreHwLen cid))) = true then false else _) =
        true at hsafe
      rw [ite_eq_left_of_eq_true _ _ (eq_true hbad32)] at hsafe
      cases hsafe
    · have hsafe' : (match bioDecode (coreHwAt cid i)
          (if isCompr = true then 0#16 ++ coreHwAt cid i
           else coreHwAt cid (i + 1) ++ coreHwAt cid i) with
          | some d =>
            bioRefinableInstr d && (d.size == 2 || d.size == 4) &&
            imgNoQuantaAt cid (i + d.size / 2) && imgStoreSafe cid i d
          | none =>
            let dec := decodeStage1Eval
              (if isCompr = true then 0#16 ++ coreHwAt cid i
               else coreHwAt cid (i + 1) ++ coreHwAt cid i)
            let r1 := dec.decoded_rs1
            let r2 := dec.decoded_rs2
            (r1 != 20#5) && (r2 != 20#5) && (r1 != 30#5) && (r2 != 30#5) &&
            (r1 != 16#5) && (r1 != 17#5) && (r1 != 18#5) && (r1 != 19#5) &&
            (r2 != 16#5) && (r2 != 17#5) && (r2 != 18#5) && (r2 != 19#5)) = true := by
        change (if ((!isCompr) && !(decide (i + 1 < coreHwLen cid))) = true then false else _) =
          true at hsafe
        rw [ite_eq_right_of_eq_false _ _ (eq_false hbad32)] at hsafe
        exact hsafe
      have hadd2 : w32 (2 * i) + 2#32 = w32 (2 * (i + 1)) := by
        apply BitVec.eq_of_toNat_eq
        unfold coreHwLen at hi'
        simp_bv
        omega
      let full32 : W32 :=
        if isCompr then 0#16 ++ coreHwAt cid i else coreHwAt cid (i + 1) ++ coreHwAt cid i
      have hhi1 : isCompr ≠ true → i + 1 < coreHwLen cid := fun hc =>
        Classical.byContradiction fun hlt => hbad32 (by simp [Bool.eq_false_iff.mpr hc, hlt])
      have hdecEq : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
          (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) =
          bioDecode (coreHwAt cid i) full32 := by
        rw [hlo]
        by_cases hc : isCompr = true
        · exact bioDecode_compr_irrel _ _ _ (bne_iff_ne.mp hc)
        · have hi1 := hhi1 hc
          have hfw : bioFetchWord32 cid sh (c.pc &&& ~~~1#32) =
              coreHwAt cid (i + 1) ++ coreHwAt cid i := by
            unfold bioFetchWord32
            change bioFetchHalf cid sh ((c.pc &&& ~~~1#32) + 2#32) ++
                bioFetchHalf cid sh (c.pc &&& ~~~1#32) =
              coreHwAt cid (i + 1) ++ coreHwAt cid i
            rw [hpcEq, bioFetchHalf_text cid hload i hi', hadd2,
              bioFetchHalf_text cid hload (i + 1) hi1]
          have hfull : full32 = coreHwAt cid (i + 1) ++ coreHwAt cid i :=
            ite_eq_right_of_eq_false _ _ (eq_false hc)
          rw [hfw, hfull]
      unfold StepPrecond
      simp_ite [hnt, hnp, hdecEq]
      cases hdec : bioDecode (coreHwAt cid i) full32 with
      | none =>
        change (match bioDecode (coreHwAt cid i) full32 with
          | some _ => _ | none => _) = true at hsafe'
        rw [hdec] at hsafe'
        have hRsEq :
            (picoDecodeAll (picoLatchedWord cid sh (c.pc &&& ~~~1#32))).decoded_rs1 =
              (decodeStage1Eval full32).decoded_rs1 ∧
            (picoDecodeAll (picoLatchedWord cid sh (c.pc &&& ~~~1#32))).decoded_rs2 =
              (decodeStage1Eval full32).decoded_rs2 := by
          rw [(picoDecodeAll_rs_eq _).1, (picoDecodeAll_rs_eq _).2]
          by_cases hc : isCompr = true
          · have hne : (coreHwAt cid i).extractLsb' 0 2 ≠ 3#2 := bne_iff_ne.mp hc
            have hLat : ∃ hi16 : BitVec 16,
                picoLatchedWord cid sh (c.pc &&& ~~~1#32) = hi16 ++ coreHwAt cid i := by
              unfold picoLatchedWord bioFetchWord32
              change ∃ hi16 : BitVec 16,
                (if ((c.pc &&& ~~~1#32).getLsbD 1 &&
                    (bioFetchHalf cid sh (c.pc &&& ~~~1#32)).extractLsb' 0 2 != 3#2) = true then
                    0#16 ++ bioFetchHalf cid sh (c.pc &&& ~~~1#32)
                  else
                    bioFetchHalf cid sh ((c.pc &&& ~~~1#32) + 2#32) ++
                      bioFetchHalf cid sh (c.pc &&& ~~~1#32)) = hi16 ++ coreHwAt cid i
              rw [hlo]
              by_cases hcond : ((c.pc &&& ~~~1#32).getLsbD 1 &&
                  (coreHwAt cid i).extractLsb' 0 2 != 3#2) = true
              · rw [ite_eq_left_of_eq_true _ _ (eq_true hcond)]
                exact ⟨0#16, rfl⟩
              · rw [ite_eq_right_of_eq_false _ _ (eq_false hcond)]
                exact ⟨bioFetchHalf cid sh ((c.pc &&& ~~~1#32) + 2#32), rfl⟩
            rcases hLat with ⟨hi16, hLat⟩
            have hfull : full32 = 0#16 ++ coreHwAt cid i :=
              ite_eq_left_of_eq_true _ _ (eq_true hc)
            rw [hLat, hfull]
            exact decodeStage1Eval_rs_compr hi16 _ hne
          · have hi1 := hhi1 hc
            have hcF : ((coreHwAt cid i).extractLsb' 0 2 != 3#2) = false :=
              Bool.eq_false_iff.mpr hc
            have hLat : picoLatchedWord cid sh (c.pc &&& ~~~1#32) =
                coreHwAt cid (i + 1) ++ coreHwAt cid i := by
              unfold picoLatchedWord bioFetchWord32
              change (if ((c.pc &&& ~~~1#32).getLsbD 1 &&
                  (bioFetchHalf cid sh (c.pc &&& ~~~1#32)).extractLsb' 0 2 != 3#2) = true then
                  0#16 ++ bioFetchHalf cid sh (c.pc &&& ~~~1#32)
                else
                  bioFetchHalf cid sh ((c.pc &&& ~~~1#32) + 2#32) ++
                    bioFetchHalf cid sh (c.pc &&& ~~~1#32)) = _
              rw [hlo, hcF, Bool.and_false]
              simp only [Bool.false_eq_true, ↓reduceIte, hpcEq, hadd2,
                bioFetchHalf_text cid hload (i + 1) hi1]
            have hfull : full32 = coreHwAt cid (i + 1) ++ coreHwAt cid i :=
              ite_eq_right_of_eq_false _ _ (eq_false hc)
            rw [hLat, hfull]
            exact ⟨rfl, rfl⟩
        rw [hRsEq.1, hRsEq.2]
        simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hsafe'
        grind
      | some d =>
        change (match bioDecode (coreHwAt cid i) full32 with
          | some _ => _ | none => _) = true at hsafe'
        rw [hdec] at hsafe'
        simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hsafe'
        rcases hsafe' with ⟨⟨⟨href, hsz⟩, hnq⟩, hstSafe⟩
        have hnextEq : (c.pc &&& ~~~1#32) + w32 d.size =
            w32 (2 * (i + d.size / 2)) := by
          rw [hpcEq]
          apply BitVec.eq_of_toNat_eq
          unfold coreHwLen at hi'
          simp_bv
          omega
        refine ⟨href, hnextEq ▸ ed4_noQuantaAt_of_cert cid hload _ hnq, ?_⟩
        intro k rs1 rs2 imm64 hop
        unfold imgStoreSafe at hstSafe
        have ⟨hrdNone, hstLim⟩ : d.rd = none ∧ 2 * i + d.size + 4 < 4 * (coreHwLen cid / 2) := by
          rw [hop] at hstSafe
          cases k <;>
            simp only [PicoStoreKind.toOp, Bool.and_eq_true, Option.isNone_iff_eq_none,
              decide_eq_true_eq] at hstSafe <;>
            exact hstSafe
        rcases hpost with ⟨c', sh', st, hstepEq, hstOk, hloadPost⟩
        let evalRegs := buildKrakenEvalRegs cid c sh env d
        let sh1 := popMaskedFifos sh (bioFifoRdMask d)
        let addr := evalRegs.get rs1 + imm64.toBitVec.setWidth 32
        let sh2 := match k with
          | .sb => bioWriteByte cid sh1 addr ((evalRegs.get rs2).setWidth 8)
          | .sh => bioWriteHalf cid sh1 addr ((evalRegs.get rs2).setWidth 16)
          | .sw => bioWriteWord32 cid sh1 addr (evalRegs.get rs2)
        let dummyIn : MemCombIn :=
          { resetn := 1#1
            mem := ⟨0#1, 0#1, 0#30, 0#32, 0#4, 0#2, storeWordsize k, 0#32,
              0#1, 0#1, 0#1, 0#1, 0#1, 0#1, 0#1, 0#1, 0#1, 0#16⟩
            next_pc_hi := 0#31
            reg_op1 := addr
            reg_op2 := evalRegs.get rs2
            latched_branch := 0#1
            mem_ready := 1#1
            mem_rdata := 0#32 }
        have hdp : execBioDatapath cid sh1 evalRegs (c.pc &&& ~~~1#32) d =
            some (((c.pc &&& ~~~1#32) + w32 d.size) &&& ~~~1#32, none, sh2) := by
          unfold execBioDatapath
          rw [hrdNone]
          have hds := datapath_store cid sh1 evalRegs (c.pc &&& ~~~1#32) d.size dummyIn
            hop rfl rfl rfl
          have hmc := memComb_store_eq cid sh1 dummyIn k rfl
          dsimp only [dummyIn] at hds hmc
          rw [hmc] at hds
          cases k <;> exact hds
        unfold stepCore at hstepEq
        simp_ite [hnt, hnp, hdecEq, hdec] at hstepEq
        have hsh2Eq : sh' = sh2 := by
          cases hrb : checkReadBlock c sh env d with
          | some reason =>
            rw [hrb] at hstepEq
            simp only [Prod.mk.injEq] at hstepEq
            rcases hstOk with h1 | h2
            · rw [h1] at hstepEq
              cases hstepEq.2.2
            · rw [h2] at hstepEq
              cases hstepEq.2.2
          | none =>
            rw [hrb] at hstepEq
            dsimp only at hstepEq
            dsimp only [sh1, evalRegs] at hdp
            rw [hdp] at hstepEq
            simp only [hrdNone, Prod.mk.injEq] at hstepEq
            exact hstepEq.2.1.symm
        have hload1 : coreImemLoaded cid (sh1.imems.get cid) := hload
        have hload2 : coreImemLoaded cid (sh2.imems.get cid) := hsh2Eq ▸ hloadPost
        have hnpToNat : ((c.pc &&& ~~~1#32) + w32 d.size).toNat = 2 * i + d.size := by
          rw [hpcEq]
          unfold coreHwLen at hi'
          simp_bv
          omega
        have hnp2ToNat : ((c.pc &&& ~~~1#32) + w32 d.size + 2#32).toNat =
            2 * i + d.size + 2 := by
          unfold coreHwLen at hi'
          simp_bv [hnpToNat]
          omega
        have hnp4ToNat : ((c.pc &&& ~~~1#32) + w32 d.size + 4#32).toNat =
            2 * i + d.size + 4 := by
          unfold coreHwLen at hi'
          simp_bv [hnpToNat]
          omega
        exact ⟨bioReadWord32_agree_of_textLoaded cid hload1 hload2 _ (by omega),
          bioReadWord32_agree_of_textLoaded cid hload1 hload2 _ (by omega),
          bioReadWord32_agree_of_textLoaded cid hload1 hload2 _ (by omega)⟩
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hi)] at hsafe
    cases hsafe

@[expose] public section

/-- **Real 4-Core Fabricated `qPicoRv32` Hardware Execution Relation (`Bio4PicoSteps`):**
Executes a sequence of core IDs `sched : List CoreId` on 4 fabricated 1,202-FF `qPicoRv32`
hardware cores via `CoreRefines.runPicoCore`, advancing each scheduled core `cid` by `k ≥ 1`
RTL clock cycles while leaving sibling cores unchanged. Zero Kraken types. -/
inductive Bio4PicoSteps : List CoreId → Vec4 PicoRv32State → SSt →
    Vec4 PicoRv32State → SSt → Prop where
  | nil (qs : Vec4 PicoRv32State) (sh : SSt) :
      Bio4PicoSteps [] qs sh qs sh
  | cons {cid : CoreId} {rest : List CoreId}
      {qs qs' : Vec4 PicoRv32State} {sh sh1 sh' : SSt} {q1 : PicoRv32State}
      (k : Nat) (hk : k ≥ 1) :
      runPicoCore cid (qs.get cid) sh { clkCount := 0#30 } k = (q1, sh1) →
      Bio4PicoSteps rest (qs.set cid q1) sh1 qs' sh' →
      Bio4PicoSteps (cid :: rest) qs sh qs' sh'

end

/-- **P0-3 Real Full-Run 4-Core `qPicoRv32` Hardware RTL Lift (`ed25519_4bio_qPicoRv32_full_run`):**
Lifts the COMPLETE 4-core `ed25519_4bio` Phase-A execution (`ed4KahnSpec.waveSched rWords`) onto
4 fabricated 1,202-FF `qPicoRv32` hardware cores (`Bio4PicoSteps` over `CoreRefines.runPicoCore`)
for ANY 8-word scalar `rWords` (`r < 2^256`) and ANY initial 4-core hardware state `qs0` satisfying
`CoreBoundaryRel` — with **ZERO** unproved `StepPrecond` hypothesis:
terminates with Core 0 trapped in hardware (`(qs'.get 0).core.exec.trap = 1#1` and
`(bioDone.cores.get 0).trapped = true`), all auxiliary cores untrapped
(`∀ cid ≠ 0, trapped = false`),
all 4 IMEMs preserved, `FIFO2 = edScalarmultBaseSpecWords rWords` (`edScalarmultBaseSpec`), and
`FIFO3.length = 1`. Zero Kraken types in signature. -/
public theorem ed25519_4bio_qPicoRv32_full_run
    (rWords : L32) (bio0 : BioSystem) (qs0 : Vec4 PicoRv32State)
    (hr : rWords.length = 8)
    (hR : CryptoBioReadyState 15#4 (TargetImemsLoaded .ed25519_4bio) bio0)
    (hRel0 : ∀ cid : CoreId,
      CoreBoundaryRel cid (qs0.get cid) (bio0.cores.get cid) (ed4FeedScalar rWords bio0).shared) :
    let bioInit := ed4FeedScalar rWords bio0
    let sched := ed4KahnSpec.waveSched rWords
    let bioDone := runTrace bioInit (sched.map fun cid => BioEvent.coreStep cid 0#30)
    ∃ qs' : Vec4 PicoRv32State,
      Bio4PicoSteps sched qs0 bioInit.shared qs' bioDone.shared ∧
      (∀ cid : CoreId, CoreBoundaryRel cid (qs'.get cid) (bioDone.cores.get cid) bioDone.shared) ∧
      (bioDone.cores.get 0).trapped = true ∧
      (qs'.get 0).core.exec.trap = 1#1 ∧
      (∀ cid : CoreId, cid ≠ 0 → (bioDone.cores.get cid).trapped = false) ∧
      Ed4ImemsLoaded bioDone.shared.imems ∧
      (bioDone.shared.fifos.get ⟨2, by decide⟩).entries = edScalarmultBaseSpecWords rWords ∧
      words32ToBytes (bioDone.shared.fifos.get ⟨2, by decide⟩).entries =
        edScalarmultBaseSpec (words32ToBytes rWords) ∧
      (bioDone.shared.fifos.get ⟨3, by decide⟩).entries.length = 1 := by
  have hReach := ed25519_4bio_reaches_done rWords bio0 hr hR
  have hR' := cryptoBioReady_to_ed4 hR
  have hAt0 : Ed4KahnAt ed4KahnSpec rWords ⟨0, 0, 0, 0⟩ (ed4FeedScalar rWords bio0) := by
    have hEn : (ed4FeedScalar rWords bio0).coreEnabled = ⟨true, true, true, true⟩ := by
      rcases bio0 with ⟨_, ⟨e0, e1, e2, e3⟩, _, _⟩
      have h0 : e0 = true := hR'.1 0
      have h1 : e1 = true := hR'.1 1
      have h2 : e2 = true := hR'.1 2
      have h3 : e3 = true := hR'.1 3
      subst h0 h1 h2 h3
      rfl
    refine ⟨hr, hEn, fun c => by
      rcases c with ⟨n, hn⟩
      match n, hn with | 0, _ | 1, _ | 2, _ | 3, _ => exact Nat.zero_le _,
      ed4KahnSpec.comm_init rWords bio0 hr hR',
      fun cid => by
        have hz : (⟨0, 0, 0, 0⟩ : Vec4 Nat).get cid = 0 := by
          rcases cid with ⟨n, hn⟩
          match n, hn with | 0, _ | 1, _ | 2, _ | 3, _ => rfl
        rw [hz]
        exact ed4KahnSpec.coreAt_init rWords bio0 cid hr hR'⟩
  have hLift : ∀ (sched : List CoreId) (p : Vec4 Nat) (bio : BioSystem) (qs : Vec4 PicoRv32State),
      Ed4KahnAt ed4KahnSpec rWords p bio →
      SchedUnblocked (ed4KahnSpec.tr rWords) (ed4KahnSpec.commInv rWords) sched p →
      (∀ cid : CoreId, CoreBoundaryRel cid (qs.get cid) (bio.cores.get cid) bio.shared) →
      let bioEnd := runTrace bio (sched.map fun cid => BioEvent.coreStep cid 0#30)
      ∃ qs' : Vec4 PicoRv32State,
        Bio4PicoSteps sched qs bio.shared qs' bioEnd.shared ∧
        (∀ cid : CoreId,
          CoreBoundaryRel cid (qs'.get cid) (bioEnd.cores.get cid) bioEnd.shared) := by
    intro sched
    induction sched with
    | nil =>
      intro p bio qs _ _ hRel
      exact ⟨qs, .nil _ _, hRel⟩
    | cons cid rest ih =>
      intro p bio qs hAt hunb hRel
      rcases hunb with ⟨hk, hguard, hrest⟩
      have hen : bio.coreEnabled.get cid = true := by
        rw [hAt.2.1]
        rcases cid with ⟨n, hn⟩
        match n, hn with | 0, _ | 1, _ | 2, _ | 3, _ => rfl
      have hMeta := ed4KahnSpec_coreAt_meta rWords hr cid (p.get cid) hk (bio.cores.get cid)
        (bio.shared.imems.get cid) bio.shared (hAt.2.2.2.2 cid) rfl
      have hSafePc : pcStepSafe cid (bio.cores.get cid).pc = true := by
        rw [hMeta.1]
        have hmem : ((ed4KahnSpec.tr rWords cid)[p.get cid]'hk) ∈ ed4CoreTr rWords cid := by
          rw [← ed4KahnSpec_tr]
          exact List.getElem_mem hk
        exact ed4CoreTr_allSafe rWords cid _ hmem
      rcases hSt : stepCore cid (bio.cores.get cid) bio.shared { clkCount := 0#30 } with
        ⟨c1, sh1, res1⟩
      have hSys1 : (stepSystem bio (.coreStep cid 0#30)).1 =
          { bio with cores := bio.cores.set cid c1, shared := sh1 } := by
        simp [stepSystem, hen, hSt]
      have hStepInfo :
          (res1 = .stepped ∨ res1 = .trapped) ∧
          (∀ o : CoreId, o ≠ cid → sh1.imems.get o = bio.shared.imems.get o) ∧
          sh1.filter = bio.shared.filter ∧
          sh1.extMem = bio.shared.extMem ∧
          Ed4KahnAt ed4KahnSpec rWords (p.set cid (p.get cid + 1))
            (stepSystem bio (.coreStep cid 0#30)).1 := by
        have hstep := ed4KahnSpec.coreAt_step rWords cid (p.get cid) hk (bio.cores.get cid)
          (bio.shared.imems.get cid) bio.shared hr (hAt.2.2.2.2 cid) rfl
        have hcm := ed4KahnSpec.comm_step rWords p bio.shared cid hk hr hAt.2.2.2.1
        have hg := hguard bio.shared hAt.2.2.2.1
        have hle' : ∀ c : CoreId,
            (p.set cid (p.get cid + 1)).get c ≤ (ed4KahnSpec.tr rWords c).length := by
          intro c
          by_cases hc : c = cid
          · subst hc
            rw [Vec4.get_set_same]
            omega
          · rw [Vec4.get_set_of_ne _ (Ne.symm hc)]
            exact hAt.2.2.1 c
        have hother : ∀ (c' : CSt) (sh' : SSt),
            (∀ o : CoreId, o ≠ cid → sh'.imems.get o = bio.shared.imems.get o) →
            ed4KahnSpec.coreAt rWords cid (p.get cid + 1) c' (sh'.imems.get cid) →
            ∀ o : CoreId, ed4KahnSpec.coreAt rWords o ((p.set cid (p.get cid + 1)).get o)
              ((bio.cores.set cid c').get o) (sh'.imems.get o) := by
          intro c' sh' ho hself o
          by_cases eqo : o = cid
          · subst eqo
            simpa [Vec4.get_set_same] using hself
          · rw [Vec4.get_set_of_ne _ (Ne.symm eqo), Vec4.get_set_of_ne _ (Ne.symm eqo), ho o eqo]
            exact hAt.2.2.2.2 o
        rw [hSys1]
        rcases hstep with ⟨_, _, _, _, hio⟩
        generalize hop : ((ed4KahnSpec.tr rWords cid)[p.get cid]'hk).2 = op at hio hcm hg
        cases op with
        | pure =>
          obtain ⟨c', im', hst', hm'⟩ := hio { clkCount := 0#30 }
          rw [hst'] at hSt
          simp only [Prod.mk.injEq] at hSt
          rcases hSt with ⟨hc, hsh, hres⟩
          subst hc
          subst hsh
          subst hres
          exact ⟨Or.inl rfl, fun o hne => Vec4.get_set_of_ne _ (Ne.symm hne) im', rfl, rfl,
            hr, hAt.2.1, hle',
            ed4KahnSpec.comm_eq rWords _ bio.shared _ ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ hcm,
            hother c' _ (fun o hne => Vec4.get_set_of_ne _ (Ne.symm hne) im')
              (by simpa [Vec4.get_set_same] using hm')⟩
        | readClk | evSet _ | evClr _ =>
          obtain ⟨c', hst', hm'⟩ := hio { clkCount := 0#30 }
          rw [hst'] at hSt
          simp only [Prod.mk.injEq] at hSt
          rcases hSt with ⟨hc, hsh, hres⟩
          subst hc
          subst hsh
          subst hres
          exact ⟨Or.inl rfl, fun _ _ => rfl, rfl, rfl, hr, hAt.2.1, hle', hcm,
            hother c' _ (fun _ _ => rfl) hm'⟩
        | fifoPush _ _ =>
          obtain ⟨c', hst', hm'⟩ := hio.2 hg { clkCount := 0#30 }
          rw [hst'] at hSt
          simp only [Prod.mk.injEq] at hSt
          rcases hSt with ⟨hc, hsh, hres⟩
          subst hc
          subst hsh
          subst hres
          exact ⟨Or.inl rfl, fun _ _ => rfl, rfl, rfl, hr, hAt.2.1, hle', hcm hg,
            hother c' _ (fun _ _ => rfl) hm'⟩
        | fifoPushAny _ =>
          obtain ⟨c', val, hst', hm'⟩ := hio.2 hg { clkCount := 0#30 }
          rw [hst'] at hSt
          simp only [Prod.mk.injEq] at hSt
          rcases hSt with ⟨hc, hsh, hres⟩
          subst hc
          subst hsh
          subst hres
          exact ⟨Or.inl rfl, fun _ _ => rfl, rfl, rfl, hr, hAt.2.1, hle', hcm hg val,
            hother c' _ (fun _ _ => rfl) hm'⟩
        | fifoPop _ _ =>
          obtain ⟨⟨rest', hent⟩, hcm'⟩ := hcm hg
          obtain ⟨c', hst', hm'⟩ := hio.2 rest' hent { clkCount := 0#30 }
          rw [hst'] at hSt
          simp only [Prod.mk.injEq] at hSt
          rcases hSt with ⟨hc, hsh, hres⟩
          subst hc
          subst hsh
          subst hres
          exact ⟨Or.inl rfl, fun _ _ => rfl, rfl, rfl, hr, hAt.2.1, hle', hcm',
            hother c' _ (fun _ _ => rfl) hm'⟩
        | evWait _ =>
          obtain ⟨c', hst', hm'⟩ := hio.2 hg { clkCount := 0#30 }
          rw [hst'] at hSt
          simp only [Prod.mk.injEq] at hSt
          rcases hSt with ⟨hc, hsh, hres⟩
          subst hc
          subst hsh
          subst hres
          exact ⟨Or.inl rfl, fun _ _ => rfl, rfl, rfl, hr, hAt.2.1, hle', hcm hg,
            hother c' _ (fun _ _ => rfl) hm'⟩
        | halt =>
          obtain ⟨hst', hm'⟩ := hio { clkCount := 0#30 }
          rw [hst'] at hSt
          simp only [Prod.mk.injEq] at hSt
          rcases hSt with ⟨hc, hsh, hres⟩
          subst hc
          subst hsh
          subst hres
          exact ⟨Or.inr rfl, fun _ _ => rfl, rfl, rfl, hr, hAt.2.1, hle', hcm.2.2,
            hother _ _ (fun _ _ => rfl) hm'⟩
      have hLoadPost : coreImemLoaded cid (sh1.imems.get cid) := by
        have hIm := ed4Kahn_imem_preserved ed4KahnSpec rWords
          (stepSystem bio (.coreStep cid 0#30)).1 ⟨_, hStepInfo.2.2.2.2⟩ cid
        rw [hSys1] at hIm
        exact hIm
      have hpre : StepPrecond cid (bio.cores.get cid) bio.shared { clkCount := 0#30 } :=
        stepPrecond_of_pcStepSafe cid (bio.cores.get cid) bio.shared { clkCount := 0#30 }
          hMeta.2.1 hMeta.2.2.1 hMeta.2.2.2.1 hSafePc ⟨c1, sh1, res1, hSt, hStepInfo.1, hLoadPost⟩
      have hPico := qPicoRv32_refines_stepCore cid (qs.get cid) (bio.cores.get cid)
        bio.shared { clkCount := 0#30 } (hRel cid) hpre
      rw [hSt] at hPico
      dsimp only at hPico
      obtain ⟨k, hk1, q1, hRun1, hRel1⟩ := hPico
      have hRelNext : ∀ o : CoreId, CoreBoundaryRel o ((qs.set cid q1).get o)
          (((stepSystem bio (.coreStep cid 0#30)).1).cores.get o)
          ((stepSystem bio (.coreStep cid 0#30)).1).shared := by
        intro o
        rw [hSys1]
        by_cases ho : o = cid
        · subst ho
          simpa [Vec4.get_set_same] using hRel1
        · rw [Vec4.get_set_of_ne _ (Ne.symm ho), Vec4.get_set_of_ne _ (Ne.symm ho)]
          exact coreBoundaryRel_frame_imem o (qs.get o) (bio.cores.get o) bio.shared sh1
            (fun a => by
              unfold bioReadWord32
              rw [hStepInfo.2.2.1, hStepInfo.2.2.2.1]
              cases routeAddr bio.shared.filter a <;> simp [hStepInfo.2.1 o ho])
            (hRel o)
      obtain ⟨qs', hStepsR, hRelR⟩ := ih (p.set cid (p.get cid + 1))
        (stepSystem bio (.coreStep cid 0#30)).1 (qs.set cid q1) hStepInfo.2.2.2.2 hrest hRelNext
      refine ⟨qs', .cons k hk1 hRun1 ?_, hRelR⟩
      simpa only [runTrace, List.map_cons, List.foldl_cons, hSys1] using hStepsR
  obtain ⟨qs', hSteps, hRelEnd⟩ := hLift (ed4KahnSpec.waveSched rWords) ⟨0, 0, 0, 0⟩
    (ed4FeedScalar rWords bio0) qs0 hAt0 (ed4KahnSpec.wave_unblocked rWords hr) hRel0
  have hTrapHw : (qs'.get 0).core.exec.trap = 1#1 := by
    have h0 := hRelEnd 0
    cases h0 with
    | trapped _ _ _ _ htrapOut _ _ _ _ _ => exact htrapOut
    | clean hnt _ _ =>
      rw [hReach.2.2.1] at hnt
      cases hnt
    | pendingWb hnt _ _ _ _ _ =>
      rw [hReach.2.2.1] at hnt
      cases hnt
  exact ⟨qs', hSteps, hRelEnd, hReach.2.2.1, hTrapHw, hReach.2.2.2.1, hReach.2.2.2.2.1,
    hReach.2.2.2.2.2.1, hReach.2.2.2.2.2.2.1, hReach.2.2.2.2.2.2.2⟩

private theorem ed25519_4bio_qPicoRv32_from_reset_of_ready
    (rWords : L32) (bio0 : BioSystem) (qsPre : Vec4 PicoRv32State)
    (rstInp : PicoRv32In) (hr : rWords.length = 8)
    (hR : CryptoBioReadyState 15#4 (TargetImemsLoaded .ed25519_4bio) bio0)
    (hcores : ∀ cid : CoreId, bio0.cores.get cid = ({} : CSt).reset)
    (hrst : rstInp.resetn = 0#1)
    (hregs0 : ∀ cid : CoreId, absBioRegs (qsPre.get cid).cpuregs.regs = ({} : CSt).regs)
    (hnqr0 : ∀ cid : CoreId, FetchNoQuantaRd (qsPre.get cid).core.dec) :
    let bioInit := ed4FeedScalar rWords bio0
    let sched := ed4KahnSpec.waveSched rWords
    let bioDone := runTrace bioInit (sched.map fun cid => BioEvent.coreStep cid 0#30)
    ∃ qs0 qs' : Vec4 PicoRv32State,
      (∀ cid : CoreId,
        let qRst := PicoRv32State.ofQ (qPicoRv32.stepFn (qsPre.get cid).toQ rstInp.toQ).1
        stepPicoCore cid qRst bioInit.shared { clkCount := 0#30 } true =
          (qs0.get cid, bioInit.shared)) ∧
      Bio4PicoSteps sched qs0 bioInit.shared qs' bioDone.shared ∧
      (∀ cid : CoreId, CoreBoundaryRel cid (qs'.get cid) (bioDone.cores.get cid) bioDone.shared) ∧
      (bioDone.cores.get 0).trapped = true ∧
      (qs'.get 0).core.exec.trap = 1#1 ∧
      (∀ cid : CoreId, cid ≠ 0 → (bioDone.cores.get cid).trapped = false) ∧
      Ed4ImemsLoaded bioDone.shared.imems ∧
      (bioDone.shared.fifos.get ⟨2, by decide⟩).entries = edScalarmultBaseSpecWords rWords ∧
      words32ToBytes (bioDone.shared.fifos.get ⟨2, by decide⟩).entries =
        edScalarmultBaseSpec (words32ToBytes rWords) ∧
      (bioDone.shared.fifos.get ⟨3, by decide⟩).entries.length = 1 := by
  have hImems : Ed4ImemsLoaded (ed4FeedScalar rWords bio0).shared.imems :=
    (cryptoBioReady_to_ed4 hR).2.2.2.2.2.2
  have hNq0 : ∀ cid : CoreId, NoQuantaRdAt cid (ed4FeedScalar rWords bio0).shared 0#32 := by
    intro cid
    have hchk : imgNoQuantaAt cid 0 = true := by
      rcases cid with ⟨n, hn⟩
      match n, hn with
      | 0, _ => exact ed4_noQuantaPc0.1
      | 1, _ => exact ed4_noQuantaPc0.2.1
      | 2, _ => exact ed4_noQuantaPc0.2.2.1
      | 3, _ => exact ed4_noQuantaPc0.2.2.2
    exact ed4_noQuantaAt_of_cert cid (hImems cid) 0 hchk
  have hPost : ∀ cid : CoreId,
      ∃ qPost : PicoRv32State,
        stepPicoCore cid
          (PicoRv32State.ofQ (qPicoRv32.stepFn (qsPre.get cid).toQ rstInp.toQ).1)
          (ed4FeedScalar rWords bio0).shared { clkCount := 0#30 } true =
            (qPost, (ed4FeedScalar rWords bio0).shared) ∧
        CoreBoundaryRel cid qPost (bio0.cores.get cid)
          (ed4FeedScalar rWords bio0).shared := by
    intro cid
    rw [hcores cid]
    exact qPicoRv32_reset_establishes_rel cid (qsPre.get cid) {}
      (ed4FeedScalar rWords bio0).shared { clkCount := 0#30 } rstInp
      (hregs0 cid) (hnqr0 cid) hrst (hNq0 cid)
  obtain ⟨q0, hs0, hr0⟩ := hPost 0
  obtain ⟨q1, hs1, hr1⟩ := hPost 1
  obtain ⟨q2, hs2, hr2⟩ := hPost 2
  obtain ⟨q3, hs3, hr3⟩ := hPost 3
  let qs0 : Vec4 PicoRv32State := ⟨q0, q1, q2, q3⟩
  have hRel0 : ∀ cid : CoreId,
      CoreBoundaryRel cid (qs0.get cid) (bio0.cores.get cid)
        (ed4FeedScalar rWords bio0).shared := fun cid => by
    rcases cid with ⟨n, hn⟩
    match n, hn with | 0, _ => exact hr0 | 1, _ => exact hr1 | 2, _ => exact hr2 | 3, _ => exact hr3
  obtain ⟨qs', hRun, hEnd⟩ := ed25519_4bio_qPicoRv32_full_run rWords bio0 qs0 hr hR hRel0
  refine ⟨qs0, qs', fun cid => ?_, hRun, hEnd⟩
  rcases cid with ⟨n, hn⟩
  match n, hn with | 0, _ => exact hs0 | 1, _ => exact hs1 | 2, _ => exact hs2 | 3, _ => exact hs3

/-- **P0-3 End-to-End From-Reset 4-Core `qPicoRv32` Hardware RTL Theorem
(`ed25519_4bio_qPicoRv32_from_reset`):**
Starting directly from fabricated `qPicoRv32.stepFn` active-low reset (`rstInp.resetn = 0#1`) on
all 4 cores plus 1 active startup cycle on `ed4InitBioSystem` (fed any 8-word scalar `rWords`),
executes the full 4-core `ed25519_4bio` Phase-A program on 4 fabricated 1,202-FF `qPicoRv32`
hardware cores to Core 0 hardware trap (`trap = 1#1`), Cores 1..3 untrapped, and exact RFC 8032
`edScalarmultBaseSpec` output. Zero Kraken types in signature, zero unproved assumptions. -/
public theorem ed25519_4bio_qPicoRv32_from_reset
    (rWords : L32) (qsPre : Vec4 PicoRv32State) (rstInp : PicoRv32In)
    (hr : rWords.length = 8)
    (hrst : rstInp.resetn = 0#1)
    (hregs0 : ∀ cid : CoreId, absBioRegs (qsPre.get cid).cpuregs.regs = ({} : CSt).regs)
    (hnqr0 : ∀ cid : CoreId, FetchNoQuantaRd (qsPre.get cid).core.dec) :
    let bioInit := ed4FeedScalar rWords ed4InitBioSystem
    let sched := ed4KahnSpec.waveSched rWords
    let bioDone := runTrace bioInit (sched.map fun cid => BioEvent.coreStep cid 0#30)
    ∃ qs0 qs' : Vec4 PicoRv32State,
      (∀ cid : CoreId,
        let qRst := PicoRv32State.ofQ (qPicoRv32.stepFn (qsPre.get cid).toQ rstInp.toQ).1
        stepPicoCore cid qRst bioInit.shared { clkCount := 0#30 } true =
          (qs0.get cid, bioInit.shared)) ∧
      Bio4PicoSteps sched qs0 bioInit.shared qs' bioDone.shared ∧
      (∀ cid : CoreId, CoreBoundaryRel cid (qs'.get cid) (bioDone.cores.get cid) bioDone.shared) ∧
      (bioDone.cores.get 0).trapped = true ∧
      (qs'.get 0).core.exec.trap = 1#1 ∧
      (∀ cid : CoreId, cid ≠ 0 → (bioDone.cores.get cid).trapped = false) ∧
      Ed4ImemsLoaded bioDone.shared.imems ∧
      (bioDone.shared.fifos.get ⟨2, by decide⟩).entries = edScalarmultBaseSpecWords rWords ∧
      words32ToBytes (bioDone.shared.fifos.get ⟨2, by decide⟩).entries =
        edScalarmultBaseSpec (words32ToBytes rWords) ∧
      (bioDone.shared.fifos.get ⟨3, by decide⟩).entries.length = 1 :=
  ed25519_4bio_qPicoRv32_from_reset_of_ready rWords ed4InitBioSystem qsPre rstInp hr
    ed4InitBioSystem_ready
    (fun cid => by
      rcases cid with ⟨n, hn⟩
      match n, hn with | 0, _ | 1, _ | 2, _ | 3, _ => rfl)
    hrst hregs0 hnqr0

/-- **Per-Core `qPicoRv32` / `qImemRam` IMEM Framing (`ed25519_4bio_qPicoRv32_imem_frame`):**
Any `CoreBoundaryRel` for active core `cid : CoreId` running `ed25519_4core_c{0,1,2,3}` is
preserved across arbitrary `BioSharedState` mutations (sibling cores' IMEM/FIFO/event steps,
GPIO, or host DMA into other regions) that preserve core `cid`'s local IMEM, filter, and
external memory. -/
public theorem ed25519_4bio_qPicoRv32_imem_frame (cid : CoreId) (q : PicoRv32State)
    (core : CSt) (sh₁ sh₂ : SSt)
    (himem : sh₂.imems.get cid = sh₁.imems.get cid)
    (hfilter : sh₂.filter = sh₁.filter) (hext : sh₂.extMem = sh₁.extMem)
    (hrel : CoreBoundaryRel cid q core sh₁) :
    CoreBoundaryRel cid q core sh₂ :=
  coreBoundaryRel_frame_imem cid q core sh₁ sh₂ (fun a => by
    unfold bioReadWord32
    rw [himem, hfilter, hext]) hrel

/-! ## 4. P0-5 Hardware-Aligned Constant-Time Bundle (`ed25519_4bio_ct_bundle`) -/

@[expose] public section

/-- Step-status trace produced by executing a `BioSystem` event list `evs` from `bio`. -/
def runTraceStatuses : BioSystem → List BioEvent → List (Option StepStatus)
  | _, [] => []
  | bio, ev :: rest =>
    let (bio', st) := stepSystem bio ev
    st :: runTraceStatuses bio' rest

/-- **Zero-Stall Step-Status CT (`ed25519_4bio_wave_status_ct`):**
For ANY 8-word secret scalar `rWords` and ANY ready 4-core `BioSystem`, every `.coreStep` in
`ed4KahnSpec.waveSched rWords` executes without a single `.blocked` / `.blockedWriteback` / `none`
stall — every status in `runTraceStatuses` is strictly `some .stepped` or `some .trapped`. -/
theorem ed25519_4bio_wave_status_ct (rWords : L32) (bio0 : BioSystem)
    (hr : rWords.length = 8)
    (hR : CryptoBioReadyState 15#4 (TargetImemsLoaded .ed25519_4bio) bio0) :
    let evs := (ed4KahnSpec.waveSched rWords).map fun cid => BioEvent.coreStep cid 0#30
    ∀ st ∈ runTraceStatuses (ed4FeedScalar rWords bio0) evs,
      st = some .stepped ∨ st = some .trapped := by
  have hR' := cryptoBioReady_to_ed4 hR
  have hAt0 : Ed4KahnAt ed4KahnSpec rWords ⟨0, 0, 0, 0⟩ (ed4FeedScalar rWords bio0) := by
    have hEn : (ed4FeedScalar rWords bio0).coreEnabled = ⟨true, true, true, true⟩ := by
      rcases bio0 with ⟨_, ⟨e0, e1, e2, e3⟩, _, _⟩
      have h0 : e0 = true := hR'.1 0
      have h1 : e1 = true := hR'.1 1
      have h2 : e2 = true := hR'.1 2
      have h3 : e3 = true := hR'.1 3
      subst h0 h1 h2 h3
      rfl
    refine ⟨hr, hEn, fun c => by
      rcases c with ⟨n, hn⟩
      match n, hn with | 0, _ | 1, _ | 2, _ | 3, _ => exact Nat.zero_le _,
      ed4KahnSpec.comm_init rWords bio0 hr hR',
      fun cid => by
        have hz : (⟨0, 0, 0, 0⟩ : Vec4 Nat).get cid = 0 := by
          rcases cid with ⟨n, hn⟩
          match n, hn with | 0, _ | 1, _ | 2, _ | 3, _ => rfl
        rw [hz]
        exact ed4KahnSpec.coreAt_init rWords bio0 cid hr hR'⟩
  have hGo : ∀ (sched : List CoreId) (p : Vec4 Nat) (bio : BioSystem),
      Ed4KahnAt ed4KahnSpec rWords p bio →
      SchedUnblocked (ed4KahnSpec.tr rWords) (ed4KahnSpec.commInv rWords) sched p →
      ∀ st ∈ runTraceStatuses bio (sched.map fun cid => BioEvent.coreStep cid 0#30),
        st = some .stepped ∨ st = some .trapped := by
    intro sched
    induction sched with
    | nil =>
      intro _ _ _ _ _ hmem
      cases hmem
    | cons cid rest ih =>
      intro p bio hAt hunb st hmem
      rcases hunb with ⟨hk, hguard, hrest⟩
      have hen : bio.coreEnabled.get cid = true := by
        rw [hAt.2.1]
        rcases cid with ⟨n, hn⟩
        match n, hn with | 0, _ | 1, _ | 2, _ | 3, _ => rfl
      have hstep := ed4KahnSpec.coreAt_step rWords cid (p.get cid) hk (bio.cores.get cid)
        (bio.shared.imems.get cid) bio.shared hr (hAt.2.2.2.2 cid) rfl
      have hcm := ed4KahnSpec.comm_step rWords p bio.shared cid hk hr hAt.2.2.2.1
      have hg := hguard bio.shared hAt.2.2.2.1
      have hle' : ∀ c : CoreId,
          (p.set cid (p.get cid + 1)).get c ≤ (ed4KahnSpec.tr rWords c).length := by
        intro c
        by_cases hc : c = cid
        · subst hc
          rw [Vec4.get_set_same]
          omega
        · rw [Vec4.get_set_of_ne _ (Ne.symm hc)]
          exact hAt.2.2.1 c
      have hother : ∀ (c' : CSt) (sh' : SSt),
          (∀ o : CoreId, o ≠ cid → sh'.imems.get o = bio.shared.imems.get o) →
          ed4KahnSpec.coreAt rWords cid (p.get cid + 1) c' (sh'.imems.get cid) →
          ∀ o : CoreId, ed4KahnSpec.coreAt rWords o ((p.set cid (p.get cid + 1)).get o)
            ((bio.cores.set cid c').get o) (sh'.imems.get o) := by
        intro c' sh' ho hself o
        by_cases eqo : o = cid
        · subst eqo
          simpa [Vec4.get_set_same] using hself
        · rw [Vec4.get_set_of_ne _ (Ne.symm eqo), Vec4.get_set_of_ne _ (Ne.symm eqo), ho o eqo]
          exact hAt.2.2.2.2 o
      rcases hSt : stepCore cid (bio.cores.get cid) bio.shared { clkCount := 0#30 } with
        ⟨c1, sh1, res1⟩
      have hSys : stepSystem bio (.coreStep cid 0#30) =
          ({ bio with cores := bio.cores.set cid c1, shared := sh1 }, some res1) := by
        simp [stepSystem, hen, hSt]
      have hStepOk :
          (res1 = .stepped ∨ res1 = .trapped) ∧
          Ed4KahnAt ed4KahnSpec rWords (p.set cid (p.get cid + 1))
            { bio with cores := bio.cores.set cid c1, shared := sh1 } := by
        rcases hstep with ⟨_, _, _, _, hio⟩
        generalize hop : ((ed4KahnSpec.tr rWords cid)[p.get cid]'hk).2 = op at hio hcm hg
        cases op with
        | pure =>
          obtain ⟨c', im', hst', hm'⟩ := hio { clkCount := 0#30 }
          rw [hst'] at hSt
          simp only [Prod.mk.injEq] at hSt
          rcases hSt with ⟨rfl, rfl, rfl⟩
          exact ⟨Or.inl rfl, hr, hAt.2.1, hle',
            ed4KahnSpec.comm_eq rWords _ bio.shared _ ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ hcm,
            hother c' _ (fun o hne => Vec4.get_set_of_ne _ (Ne.symm hne) im')
              (by simpa [Vec4.get_set_same] using hm')⟩
        | readClk | evSet _ | evClr _ =>
          obtain ⟨c', hst', hm'⟩ := hio { clkCount := 0#30 }
          rw [hst'] at hSt
          simp only [Prod.mk.injEq] at hSt
          rcases hSt with ⟨rfl, rfl, rfl⟩
          exact ⟨Or.inl rfl, hr, hAt.2.1, hle', hcm, hother c' _ (fun _ _ => rfl) hm'⟩
        | fifoPush _ _ =>
          obtain ⟨c', hst', hm'⟩ := hio.2 hg { clkCount := 0#30 }
          rw [hst'] at hSt
          simp only [Prod.mk.injEq] at hSt
          rcases hSt with ⟨rfl, rfl, rfl⟩
          exact ⟨Or.inl rfl, hr, hAt.2.1, hle', hcm hg, hother c' _ (fun _ _ => rfl) hm'⟩
        | fifoPushAny _ =>
          obtain ⟨c', val, hst', hm'⟩ := hio.2 hg { clkCount := 0#30 }
          rw [hst'] at hSt
          simp only [Prod.mk.injEq] at hSt
          rcases hSt with ⟨rfl, rfl, rfl⟩
          exact ⟨Or.inl rfl, hr, hAt.2.1, hle', hcm hg val, hother c' _ (fun _ _ => rfl) hm'⟩
        | fifoPop _ _ =>
          obtain ⟨⟨rest', hent⟩, hcm'⟩ := hcm hg
          obtain ⟨c', hst', hm'⟩ := hio.2 rest' hent { clkCount := 0#30 }
          rw [hst'] at hSt
          simp only [Prod.mk.injEq] at hSt
          rcases hSt with ⟨rfl, rfl, rfl⟩
          exact ⟨Or.inl rfl, hr, hAt.2.1, hle', hcm', hother c' _ (fun _ _ => rfl) hm'⟩
        | evWait _ =>
          obtain ⟨c', hst', hm'⟩ := hio.2 hg { clkCount := 0#30 }
          rw [hst'] at hSt
          simp only [Prod.mk.injEq] at hSt
          rcases hSt with ⟨rfl, rfl, rfl⟩
          exact ⟨Or.inl rfl, hr, hAt.2.1, hle', hcm hg, hother c' _ (fun _ _ => rfl) hm'⟩
        | halt =>
          obtain ⟨hst', hm'⟩ := hio { clkCount := 0#30 }
          rw [hst'] at hSt
          simp only [Prod.mk.injEq] at hSt
          rcases hSt with ⟨rfl, rfl, rfl⟩
          exact ⟨Or.inr rfl, hr, hAt.2.1, hle', hcm.2.2, hother _ _ (fun _ _ => rfl) hm'⟩
      simp only [List.map_cons, runTraceStatuses, hSys] at hmem
      rcases List.mem_cons.mp hmem with rfl | htail
      · rcases hStepOk.1 with h1 | h2
        · exact Or.inl (congrArg some h1)
        · exact Or.inr (congrArg some h2)
      · exact ih _ _ hStepOk.2 hrest st htail
  exact hGo (ed4KahnSpec.waveSched rWords) ⟨0, 0, 0, 0⟩ (ed4FeedScalar rWords bio0)
    hAt0 (ed4KahnSpec.wave_unblocked rWords hr)

/-- **P0-5 Hardware-Aligned 4-Core Constant-Time Bundle (`ed25519_4bio_ct_bundle`):**
Combines full `(pc, memAccess, status, cycles)` CT across ALL 4 cores for arbitrary valid secret
scalars `r₁, r₂` (`r₁.length = 8`, `r₂.length = 8`):
1. Exact 0-cycle-delta `Ed25519_3Bio.RtlCycleModel.picoStepCycles`-aligned balance certs directly
   from the checked-in binaries:
   - Core 0 `c0_addsub_ct`: `467 == 467` cycles (`neg = false` vs `neg = true`),
   - Core 1 `c1_addsub_ct`: `467 == 467` cycles (`neg = false` vs `neg = true`),
   - Core 2 `c2_madd` F-arm + G-arm: `738 == 738` cycles (`neg = false` vs `neg = true`),
2. Full-program PC, data-memory access, private SRAM containment, and cycle CT across ALL 4 cores:
   - Core 0: identical communication events, identical PCs outside `c0_addsub_ct`, identical
     data-memory addresses inside `c0_addsub_ct`, private constant-latency 4 KiB SRAM containment
     for every `tbl_ymx` read, identical full-program cycle count,
   - Core 1: identical communication events, identical PCs outside `c1_addsub_ct`, identical
     data-memory addresses inside `c1_addsub_ct`, private constant-latency 4 KiB SRAM containment
     for every `tbl_ypx` read, identical full-program cycle count,
   - Core 2: identical full-program cycle count,
   - Core 3: 100% identical retired PC trace and identical `ed4PicoCycles 3` count. -/
theorem ed25519_4bio_ct_bundle (r₁ r₂ : L32)
    (hr₁ : r₁.length = 8) (hr₂ : r₂.length = 8) (neg : Bool) :
    let b₁ := ed4BuildWitnesses r₁
    let b₂ := ed4BuildWitnesses r₂
    ed4PicoCycles 0 (c0AddSubCt4Pcs neg) = 467 ∧
    ed4PicoCycles 1 (c1AddSubCt4Pcs neg) = 467 ∧
    ed4PicoCycles 2 (c2MaddFArmPcs neg) + ed4PicoCycles 2 (c2MaddGArmPcs neg) = 738 ∧
    c0CommTrace (c0FullTr b₁.c0) = c0CommTrace (c0FullTr b₂.c0) ∧
    c0OutsideAddSubCtPcs (c0FullTr b₁.c0) = c0OutsideAddSubCtPcs (c0FullTr b₂.c0) ∧
    c0PcsPicoCyc ((c0FullTr b₁.c0).map Prod.fst) 0x762#32 =
      c0PcsPicoCyc ((c0FullTr b₂.c0).map Prod.fst) 0x762#32 ∧
    (∀ outPtr inPtr,
      c0AddSubCtDataAddrs false outPtr inPtr = c0AddSubCtDataAddrs true outPtr inPtr) ∧
    (∀ (h : Fin 2) (idx : Fin 32) (k : Fin 8),
      0x0764 ≤ (c0TblAddr h idx + w32 (4 * k.val)).toNat ∧
      (c0TblAddr h idx + w32 (4 * k.val)).toNat < 0x0f64 ∧
      (c0TblAddr h idx + w32 (4 * k.val)).toNat % 4 = 0) ∧
    commTrace (c1FullTr b₁.c1) = commTrace (c1FullTr b₂.c1) ∧
    c1OutsideAddSubCtPcs (c1FullTr b₁.c1) = c1OutsideAddSubCtPcs (c1FullTr b₂.c1) ∧
    c1PcsPicoCyc ((c1FullTr b₁.c1).map Prod.fst) 0x0760#32 =
      c1PcsPicoCyc ((c1FullTr b₂.c1).map Prod.fst) 0x0760#32 ∧
    (∀ outPtr inPtr,
      c1AddSubCtDataAddrs false outPtr inPtr = c1AddSubCtDataAddrs true outPtr inPtr) ∧
    (∀ (h : Fin 2) (idx : Fin 32) (k : Fin 8),
      0x0764 ≤ (c1TblAddr h idx + w32 (4 * k.val)).toNat ∧
      (c1TblAddr h idx + w32 (4 * k.val)).toNat < 0x0f64 ∧
      (c1TblAddr h idx + w32 (4 * k.val)).toNat % 4 = 0) ∧
    c2RtlTraceCycles ((core2FullTr b₁.c2).map Prod.fst) 0xe94#32 =
      c2RtlTraceCycles ((core2FullTr b₂.c2).map Prod.fst) 0xe94#32 ∧
    (core3FullTr b₁.c3).map Prod.fst = (core3FullTr b₂.c3).map Prod.fst ∧
    ed4PicoCycles 3 ((core3FullTr b₁.c3).map Prod.fst) =
      ed4PicoCycles 3 ((core3FullTr b₂.c3).map Prod.fst) := by
  have hv₁ := ed4BuildWitnesses_valid_and_spec r₁ hr₁
  have hv₂ := ed4BuildWitnesses_valid_and_spec r₂ hr₂
  have h3 := core3FullTr_pcs_eq (ed4BuildWitnesses r₁).c3 (ed4BuildWitnesses r₂).c3
    hv₁.2.2.2.1 hv₂.2.2.2.1
  exact ⟨(c0AddSubCt4_cycles_eq neg).1, (c1AddSubCt4_cycles_eq neg).1,
    (c2MaddArms4_cycles_eq neg).1,
    c0FullTr_commEvents_ct _ _ hv₁.1 hv₂.1,
    c0FullTr_outsideAddSubCt_pcs_ct _ _ hv₁.1 hv₂.1,
    c0FullTr_picoRv32Cycles_ct _ _ hv₁.1 hv₂.1,
    c0_addsub_ct_dataAddrs_ct, c0TblAddr_in_local_sram,
    c1FullTr_commEvents_ct _ _ hv₁.2.1 hv₂.2.1,
    c1FullTr_outsideAddSubCt_pcs_ct _ _ hv₁.2.1 hv₂.2.1,
    c1FullTr_picoRv32Cycles_ct _ _ hv₁.2.1 hv₂.2.1,
    c1_addsub_ct_dataAddrs_ct, c1TblAddr_in_local_sram,
    core2FullTr_rtlCycles_const _ _ hv₁.2.2.1 hv₂.2.2.1,
    h3, congrArg (ed4PicoCycles 3) h3⟩

/-- **Hardware-Sound `KrakenKit.RtlCycleSoundness` Core 3 0-Cycle Secret Independence:**
Directly over `KrakenKit.picoTraceCyclesImg` (proved sound against fabricated `1,202`-FF
`qPicoRv32.stepFn`), Core 3 executes in the exact same hardware clock-cycle count across EVERY
pair of 8-word secret scalars `r₁, r₂`. -/
theorem ed25519_4bio_core3_krakenKit_rtl_cycles_indep {r₁ r₂ : L32}
    (hr₁ : r₁.length = 8) (hr₂ : r₂.length = 8) (endPc : W32) :
    KrakenKit.picoTraceCyclesImg ed25519_4core_c3
      ((core3FullTr (ed4BuildWitnesses r₁).c3).map Prod.fst) endPc =
    KrakenKit.picoTraceCyclesImg ed25519_4core_c3
      ((core3FullTr (ed4BuildWitnesses r₂).c3).map Prod.fst) endPc := by
  have hv₁ := ed4BuildWitnesses_valid_and_spec r₁ hr₁
  have hv₂ := ed4BuildWitnesses_valid_and_spec r₂ hr₂
  rw [core3FullTr_pcs_eq _ _ hv₁.2.2.2.1 hv₂.2.2.2.1]

/-- **Fabricated `1,202`-FF `qPicoRv32` Core 3 Equal-Cycles CT Theorem (P0-5 End-to-End):**
Lifts `ed25519_4bio_core3_krakenKit_rtl_cycles_indep` via `KrakenKit.RtlCycleSoundness`
directly onto identical exact `runPicoCore` tick counts `K` across secret scalars `r₁, r₂`. -/
theorem ed25519_4bio_core3_qPicoRv32_equal_cycles (env : BioCoreEnv)
    {r₁ r₂ : L32} (hr₁ : r₁.length = 8) (hr₂ : r₂.length = 8)
    {core₁ core₁' core₂ core₂' : CSt} {sh₁ sh₁' sh₂ sh₂' : SSt}
    {q₁ q₂ : PicoRv32State}
    (hrdy₁ : KrakenKit.ReadyBoundary 3 q₁ core₁ sh₁)
    (hrdy₂ : KrakenKit.ReadyBoundary 3 q₂ core₂ sh₂)
    (htr₁ : KrakenKit.ExactCycleTrace 3 ed25519_4core_c3 env
      ((core3FullTr (ed4BuildWitnesses r₁).c3).map Prod.fst) core₁ sh₁ core₁' sh₁')
    (htr₂ : KrakenKit.ExactCycleTrace 3 ed25519_4core_c3 env
      ((core3FullTr (ed4BuildWitnesses r₂).c3).map Prod.fst) core₂ sh₂ core₂' sh₂')
    (hend : core₁'.pc = core₂'.pc) :
    let K := KrakenKit.picoTraceCyclesImg ed25519_4core_c3
      ((core3FullTr (ed4BuildWitnesses r₁).c3).map Prod.fst) core₁'.pc
    ∃ q₁' q₂' : PicoRv32State,
      runPicoCore 3 q₁ sh₁ env K = (q₁', sh₁') ∧
      runPicoCore 3 q₂ sh₂ env K = (q₂', sh₂') ∧
      KrakenKit.ReadyBoundary 3 q₁' core₁' sh₁' ∧
      KrakenKit.ReadyBoundary 3 q₂' core₂' sh₂' :=
  ed25519_4bio_qPicoRv32_equal_cycles 3 env hrdy₁ hrdy₂ htr₁ htr₂
    (hend ▸ ed25519_4bio_core3_krakenKit_rtl_cycles_indep hr₁ hr₂ core₁'.pc)

/-! ## 5. Host-FIFO `feedEdBaseInputs` Bridge (For `VexPerspective` Driver Wiring) -/

private theorem hostPushFifoWords_feedEdBase (bio0 : BioSystem) (rWords : L32)
    (hr : rWords.length = 8) (hEmpty : (bio0.shared.fifos.get 0).entries = []) :
    ((feedEdBaseInputs rWords bio0).shared.fifos.get 0).entries = rWords ∧
    (∀ f : FifoId, f ≠ 0 →
      (feedEdBaseInputs rWords bio0).shared.fifos.get f = bio0.shared.fifos.get f) ∧
    (feedEdBaseInputs rWords bio0).shared.eventBits = bio0.shared.eventBits ∧
    (feedEdBaseInputs rWords bio0).cores = bio0.cores ∧
    (feedEdBaseInputs rWords bio0).coreEnabled = bio0.coreEnabled ∧
    (feedEdBaseInputs rWords bio0).shared.imems = bio0.shared.imems := by
  have h0eq : (⟨0, by decide⟩ : FifoId) = 0 := rfl
  have hCap : (bio0.shared.fifos.get ⟨0, by decide⟩).entries.length + rWords.length ≤
      bioFifoDepth := by
    rw [h0eq, hEmpty]
    simp [bioFifoDepth, hr]
  have hP := hostPushFifoWords_entries bio0 ⟨0, by decide⟩ rWords hCap
  have hEv : ∀ (sys : BioSystem) (ws : L32),
      (hostPushFifoWords sys ⟨0, by decide⟩ ws).shared.eventBits = sys.shared.eventBits := by
    intro sys ws
    induction ws generalizing sys with
    | nil => rfl
    | cons _ _ ih => exact ih _
  refine ⟨?_, fun f hf => hP.2.1 f (h0eq.symm ▸ hf), hEv bio0 rWords,
    hP.2.2.1, hP.2.2.2.1, hP.2.2.2.2⟩
  dsimp only [feedEdBaseInputs]
  rw [← h0eq, hP.1, h0eq, hEmpty]
  rfl

/-- `feedEdBaseInputs rWords bio0` establishes `Ed4KahnAt ed4KahnSpec rWords ⟨0, 0, 0, 0⟩`
(and hence `Ed4KahnInv`) for any ready 4-core `BioSystem`. -/
theorem ed25519_4bio_feedEdBase_at0 (rWords : L32) (bio0 : BioSystem)
    (hr : rWords.length = 8)
    (hR : CryptoBioReadyState 15#4 (TargetImemsLoaded .ed25519_4bio) bio0) :
    Ed4KahnAt ed4KahnSpec rWords ⟨0, 0, 0, 0⟩ (feedEdBaseInputs rWords bio0) := by
  have hR' := cryptoBioReady_to_ed4 hR
  obtain ⟨hF0, hFO, hEv, hCo, hEn,
    hIm⟩ := hostPushFifoWords_feedEdBase bio0 rWords hr (hR.2.2.2.1 0)
  have hEn4 : bio0.coreEnabled = ⟨true, true, true, true⟩ := by
    rcases bio0 with ⟨_, ⟨e0, e1, e2, e3⟩, _, _⟩
    have h0 : e0 = true := hR'.1 0
    have h1 : e1 = true := hR'.1 1
    have h2 : e2 = true := hR'.1 2
    have h3 : e3 = true := hR'.1 3
    subst h0 h1 h2 h3
    rfl
  refine ⟨hr, hEn.trans hEn4, fun c => by
    rcases c with ⟨n, hn⟩
    match n, hn with | 0, _ | 1, _ | 2, _ | 3, _ => exact Nat.zero_le _,
    ed4KahnSpec_comm_init_of_entries rWords _ hr hF0
      (by rw [hFO 1 (by decide)]; exact hR.2.2.2.1 1)
      (by rw [hFO 2 (by decide)]; exact hR.2.2.2.1 2)
      (by rw [hFO 3 (by decide)]; exact hR.2.2.2.1 3)
      (hEv.trans hR.2.2.2.2.1),
    fun cid => by
      have hz : (⟨0, 0, 0, 0⟩ : Vec4 Nat).get cid = 0 := by
        rcases cid with ⟨n, hn⟩
        match n, hn with | 0, _ | 1, _ | 2, _ | 3, _ => rfl
      rw [hz, hCo, hIm]
      exact ed4KahnSpec.coreAt_init rWords bio0 cid hr hR'⟩

/-- Constructive `.coreStep`-only reachability from `feedEdBaseInputs rWords bio0` to `Core4Done`
with exact `FIFO2 = edScalarmultBaseSpecWords rWords`, `FIFO3.length = 1`, and all sibling cores
`cid ≠ 0` untrapped (for direct `VexCryptoDriver` / `FiveCoreCryptoBridge` wiring). -/
theorem ed25519_4bio_feedEdBase_reaches_done (rWords : L32) (bio0 : BioSystem)
    (hr : rWords.length = 8)
    (hR : CryptoBioReadyState 15#4 (TargetImemsLoaded .ed25519_4bio) bio0) :
    ∃ (evs : List BioEvent) (bioDone : BioSystem),
      (∀ ev ∈ evs, IsCryptoEnvBioEvent ev) ∧
      BioSystemSteps evs (feedEdBaseInputs rWords bio0) bioDone ∧
      Core4Done bioDone ∧
      (∀ cid : CoreId, cid ≠ 0 → (bioDone.cores.get cid).trapped = false) ∧
      (bioDone.shared.fifos.get ⟨2, by decide⟩).entries = edScalarmultBaseSpecWords rWords ∧
      (bioDone.shared.fifos.get ⟨3, by decide⟩).entries.length = 1 := by
  have hAt0 := ed25519_4bio_feedEdBase_at0 rWords bio0 hr hR
  have hGo : ∀ (sched : List CoreId) (p : Vec4 Nat) (bio : BioSystem),
      Ed4KahnAt ed4KahnSpec rWords p bio →
      SchedUnblocked (ed4KahnSpec.tr rWords) (ed4KahnSpec.commInv rWords) sched p →
      Ed4KahnAt ed4KahnSpec rWords (schedProgress sched p)
        (runTrace bio (sched.map fun cid => BioEvent.coreStep cid 0#30)) := by
    intro sched
    induction sched with
    | nil => intro _ _ hAt _; exact hAt
    | cons cid rest ih =>
      intro p bio hAt ⟨hk, hguard, hrest⟩
      have hen : bio.coreEnabled.get cid = true := by
        rw [hAt.2.1]
        rcases cid with ⟨n, hn⟩
        match n, hn with | 0, _ | 1, _ | 2, _ | 3, _ => rfl
      have hstep := ed4KahnSpec.coreAt_step rWords cid (p.get cid) hk (bio.cores.get cid)
        (bio.shared.imems.get cid) bio.shared hr (hAt.2.2.2.2 cid) rfl
      have hcm := ed4KahnSpec.comm_step rWords p bio.shared cid hk hr hAt.2.2.2.1
      have hg := hguard bio.shared hAt.2.2.2.1
      have hle' : ∀ c : CoreId,
          (p.set cid (p.get cid + 1)).get c ≤ (ed4KahnSpec.tr rWords c).length := fun c => by
        by_cases hc : c = cid
        · subst hc
          rw [Vec4.get_set_same]
          omega
        · rw [Vec4.get_set_of_ne _ (Ne.symm hc)]
          exact hAt.2.2.1 c
      have hother : ∀ (c' : CSt) (sh' : SSt),
          (∀ o : CoreId, o ≠ cid → sh'.imems.get o = bio.shared.imems.get o) →
          ed4KahnSpec.coreAt rWords cid (p.get cid + 1) c' (sh'.imems.get cid) →
          ∀ o : CoreId, ed4KahnSpec.coreAt rWords o ((p.set cid (p.get cid + 1)).get o)
            ((bio.cores.set cid c').get o) (sh'.imems.get o) := fun c' sh' ho hself o => by
        by_cases eqo : o = cid
        · subst eqo
          simpa [Vec4.get_set_same] using hself
        · rw [Vec4.get_set_of_ne _ (Ne.symm eqo), Vec4.get_set_of_ne _ (Ne.symm eqo), ho o eqo]
          exact hAt.2.2.2.2 o
      have hNext : Ed4KahnAt ed4KahnSpec rWords (p.set cid (p.get cid + 1))
          (stepSystem bio (.coreStep cid 0#30)).1 := by
        simp_ite [stepSystem, hen, Bool.not_true]
        rcases hstep with ⟨_, _, _, _, hio⟩
        generalize hop : ((ed4KahnSpec.tr rWords cid)[p.get cid]'hk).2 = op at hio hcm hg
        cases op with
        | pure =>
          obtain ⟨c', im', hst', hm'⟩ := hio { clkCount := 0#30 }
          rw [hst']
          exact ⟨hr, hAt.2.1, hle',
            ed4KahnSpec.comm_eq rWords _ bio.shared _ ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ hcm,
            hother c' _ (fun o hne => Vec4.get_set_of_ne _ (Ne.symm hne) im')
              (by simpa [Vec4.get_set_same] using hm')⟩
        | readClk | evSet _ | evClr _ =>
          obtain ⟨c', hst', hm'⟩ := hio { clkCount := 0#30 }
          rw [hst']; exact ⟨hr, hAt.2.1, hle', hcm, hother c' _ (fun _ _ => rfl) hm'⟩
        | fifoPush _ _ =>
          obtain ⟨c', hst', hm'⟩ := hio.2 hg { clkCount := 0#30 }
          rw [hst']; exact ⟨hr, hAt.2.1, hle', hcm hg, hother c' _ (fun _ _ => rfl) hm'⟩
        | fifoPushAny _ =>
          obtain ⟨c', val, hst', hm'⟩ := hio.2 hg { clkCount := 0#30 }
          rw [hst']; exact ⟨hr, hAt.2.1, hle', hcm hg val, hother c' _ (fun _ _ => rfl) hm'⟩
        | fifoPop _ _ =>
          obtain ⟨⟨rest', hent⟩, hcm'⟩ := hcm hg
          obtain ⟨c', hst', hm'⟩ := hio.2 rest' hent { clkCount := 0#30 }
          rw [hst']; exact ⟨hr, hAt.2.1, hle', hcm', hother c' _ (fun _ _ => rfl) hm'⟩
        | evWait _ =>
          obtain ⟨c', hst', hm'⟩ := hio.2 hg { clkCount := 0#30 }
          rw [hst']; exact ⟨hr, hAt.2.1, hle', hcm hg, hother c' _ (fun _ _ => rfl) hm'⟩
        | halt =>
          obtain ⟨hst', hm'⟩ := hio { clkCount := 0#30 }
          rw [hst']; exact ⟨hr, hAt.2.1, hle', hcm.2.2, hother _ _ (fun _ _ => rfl) hm'⟩
      exact ih _ _ hNext hrest
  let evs := (ed4KahnSpec.waveSched rWords).map fun cid => BioEvent.coreStep cid 0#30
  let bioDone := runTrace (feedEdBaseInputs rWords bio0) evs
  have hEnd := hGo (ed4KahnSpec.waveSched rWords) ⟨0, 0, 0, 0⟩ _ hAt0
    (ed4KahnSpec.wave_unblocked rWords hr)
  have hp0 := ed4KahnSpec.wave_reaches_c0_end rWords hr
  have hDone : Core4Done bioDone :=
    (ed4KahnSpec.coreAt_end rWords 0 _ _ hr (hp0 ▸ hEnd.2.2.2.2 0)).1
  have hOut := ed4KahnSpec.comm_done_out rWords _ _ hr hEnd.2.2.1 hp0 hEnd.2.2.2.1
  refine ⟨evs, bioDone, fun ev hev => by
      rcases List.mem_map.mp hev with ⟨_, _, rfl⟩
      trivial,
    bioSystemSteps_of_runTrace _ _, hDone,
    fun cid hne => ed4Kahn_aux_cores_untrapped ed4KahnSpec rWords bioDone ⟨_, hEnd⟩ cid hne,
    hOut.1, hOut.2.2⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_4Bio
