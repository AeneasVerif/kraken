/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.StaticCertsEcdh
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio.Kahn4Liveness
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio.ProtocolChain
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines.CoreRefinesBioMachine
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio.Core0Driver
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio.Core1Driver
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio.Core2Driver
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio.Core3Driver
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio.Core0Strip
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio.Core1Strip
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio.Core2Strip
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio.Core3Strip
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio.EpochChain4Wave
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.Theorems

/-!
# End-to-End 4-BIO NIST P-256 ECDH Verification (`P256.Ecdh4Bio.EndToEnd`)

Top-level **ZERO-Kraken-TCB** verification headlines for the shipped zero-overlay Baochip-1x
4-BIO NIST P-256 ECDH firmware binaries **`p256_ecdh_4core_c{0,1,2,3}`**:
1. **`p256_ecdh_4bio_blep001_certs`**: strict `BLEP-001` errata freedom & 4 KiB SRAM fit across
   all 4 linked firmware binaries `p256_ecdh_4core_c{0,1,2,3}`.
2. **`p256_ecdh_4bio_kahnSpec`** & **`p256_ecdh_4bio_contract`**: complete 4-core `Kahn4ObsSpec`
   and `VexPerspective.BioCryptoOpContract` over pure `BioIsa.BioSystem` (arbitrary non-host
   `IsCryptoEnvBioEvent` interleaving safety, IMEM preservation, zero pre-done traps, constructive
   `.coreStep`-only reachability to exact NIST P-256 `FiatCrypto.P256Ecc.p256ScalarMul` x-coord in
   `FIFO2` + 1-word cycle count in `FIFO3`, and timing-only constant-time).
3. **`p256_ecdh_4bio_safely`** & **`p256_ecdh_4bio_fair_terminates`**: arbitrary-interleaving
   `Safely` safety + `LiveRank` fair termination driven directly by per-core scheduler fairness
   `ActiveCoresFair evs 15#4` (FIFO-liveness & deadlock-freedom under arbitrary interleaving).
4. **`p256_ecdh_4bio_universal_obs_ct`**, **`p256_ecdh_4bio_universal_pc_ct`**, &
   **`p256_ecdh_4bio_timing_ct_and_sram`**: universal-schedule secret-independent `(pc, memAccess,
   status)` (`BioObsStep`) & `corePcTrace` constant-time across all 4 cores and all non-host
   interleavings, paired with `qImemRam`'s observability-mux framing (`qImemRam_obs_irrelevant`).
5. **`p256_ecdh_4bio_dh_agreement`**: end-to-end NIST P-256 Diffie-Hellman key-agreement
   commutativity (`x(kA · (kB · P)) = x(kB · (kA · P))`) on any order-`n256` base point `P`.
6. **`p256_ecdh_4bio_qPicoRv32_core_lift`**: fabricated 1,202-FF Quartz `qPicoRv32` RTL streaming
   lift (`runPicoCoreStream` + `CoreBoundaryRel`) under arbitrary `BusLive readys` wait states.
7. **`p256_ecdh_4bio_init_exists`**: constructive non-vacuity witness instantiating
   `P256Ecdh4ValidInput` (`k = 1, P = G`), `CryptoBioReadyState 15#4 P256Ecdh4ImemsLoaded`, and
   `CoreBoundaryRel`.

Zero `Kraken.RISCV.*`, `Kraken.Effects`, or `BioKrakenRel*` types appear anywhere in any
exported signature (all drivers are imported strictly privately).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio

open Kraken (LeadsTo)
open LeanQbe.T.Examples.FiatCrypto.P256Ecc
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.ImemRam
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32 (PicoRv32State)
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.OnlineS
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency

/-! ## 1. Private Per-Core Execution, Strip, Halt-Uniqueness & Wave Bridges -/

private noncomputable def ecdh4CoreTr (inp : P256Ecdh4Input) (cid : CoreId) : List CoreStepSpec :=
  match cid.val with
  | 0 => core0FullTrace inp
  | 1 => core1FullTrace inp
  | 2 => core2FullTrace inp
  | _ => core3FullTrace inp

private noncomputable def ecdh4PubObs (cid : CoreId) :
    List (BitVec 32 × Option (Bool × BitVec 32 × Nat) × BioCommKind) :=
  (ecdh4CoreTr ecdh4SampleInput cid).map CoreStepSpec.pubObs

private theorem ecdh4CoreTr_pubObs (inp : P256Ecdh4Input) (cid : CoreId) :
    (ecdh4CoreTr inp cid).map CoreStepSpec.pubObs = ecdh4PubObs cid := by
  unfold ecdh4PubObs ecdh4CoreTr
  rcases fin4_cases cid with rfl | rfl | rfl | rfl
  · exact core0_pubObs inp ecdh4SampleInput
  · exact core1_pubObs inp ecdh4SampleInput
  · exact core2_pubObs inp ecdh4SampleInput
  · exact core3_pubObs inp ecdh4SampleInput

private theorem ecdh4CoreTr_strip (inp : P256Ecdh4Input) (hV : P256Ecdh4ValidInput inp)
    (cid : CoreId) :
    stripPureOps (ecdh4CoreTr inp cid) = chainIoOps (ecdh4Chain inp) cid := by
  unfold ecdh4CoreTr
  rcases fin4_cases cid with rfl | rfl | rfl | rfl
  · exact core0_stripPureOps inp hV
  · exact core1_stripPureOps inp hV
  · exact core2_stripPureOps inp hV
  · exact core3_stripPureOps inp hV

private theorem ecdh4Core_full_exec (inp : P256Ecdh4Input) (hV : P256Ecdh4ValidInput inp)
    (cid : CoreId) :
    CoreObsIoExec cid (ecdh4CoreTr inp cid)
      (fun c im => ImemMatchesImage im (imgOfCore cid) ∧ c.trapped = false ∧
        c.pendingWb = none ∧ c.pc = 0#32)
      (fun c im => CoreEndState cid c im ∧ ImemMatchesImage im (imgOfCore cid)) := by
  unfold ecdh4CoreTr
  rcases fin4_cases cid with rfl | rfl | rfl | rfl
  · exact core0_full_exec inp hV
  · exact core1_full_exec inp hV
  · exact core2_full_exec inp hV
  · exact core3_full_exec inp hV

private theorem ecdh4_core_indexed_exists (inp : P256Ecdh4Input) (cid : CoreId) :
    ∃ InvAt : Nat → BioCoreState → Imem → Prop,
      P256Ecdh4ValidInput inp →
      (∀ c im, ImemMatchesImage im (imgOfCore cid) → c.trapped = false → c.pendingWb = none →
        c.pc = 0#32 → InvAt 0 c im) ∧
      (∀ k c im, k ≤ (ecdh4CoreTr inp cid).length → InvAt k c im →
        ImemMatchesImage im (imgOfCore cid)) ∧
      (∀ c im, InvAt (ecdh4CoreTr inp cid).length c im → CoreEndState cid c im) ∧
      (∀ (k : Nat) (hk : k < (ecdh4CoreTr inp cid).length) c im sh,
        InvAt k c im → sh.imems.get cid = im →
        c.pc = ((ecdh4CoreTr inp cid)[k]'hk).1 ∧ c.trapped = false ∧
        bioCoreMemAccess cid c sh = ((ecdh4CoreTr inp cid)[k]'hk).2.1 ∧
        NoQuantumAccess cid c sh ∧ NoGpioAccess cid c sh ∧
        IoStepMatches cid ((ecdh4CoreTr inp cid)[k]'hk).2.2 c sh (InvAt (k + 1))) := by
  by_cases hV : P256Ecdh4ValidInput inp
  · obtain ⟨InvAt, h0, hIm, hEnd, hStep⟩ :=
      coreObsIoExec_to_indexed_imem (ecdh4Core_full_exec inp hV cid)
    exact ⟨InvAt, fun _ =>
      ⟨fun c im h1 h2 h3 h4 => h0 c im ⟨h1, h2, h3, h4⟩ h1, hIm,
       fun c im h => (hEnd c im h).1, hStep⟩⟩
  · exact ⟨fun _ _ _ => False, fun h => absurd h hV⟩

private noncomputable def ecdh4CoreAt (inp : P256Ecdh4Input) (cid : CoreId) :
    Nat → BioCoreState → Imem → Prop :=
  Classical.choose (ecdh4_core_indexed_exists inp cid)

private def isHaltBlockOp : BlockOp → Bool
  | .halt => true
  | _ => false

private def isHaltIoOp : BioIoOp → Bool
  | .halt => true
  | _ => false

private theorem isHaltIoOp_toBioIoOp (tv : FifoId → Nat → BitVec 32) (op : BlockOp) :
    isHaltIoOp (op.toBioIoOp tv) = isHaltBlockOp op := by
  cases op with
  | push _ _ b => cases b <;> rfl
  | _ => rfl

private theorem countP_chainIoOps_halt (chain : List ChainEntry) :
    (chainIoOps chain 0).countP isHaltIoOp =
    ((chain.map (·.1)).map fun B => (B.ops 0).countP isHaltBlockOp).sum := by
  induction chain with
  | nil => rfl
  | cons hd tl ih =>
    simp only [chainIoOps, List.map_cons, List.flatten_cons, List.countP_append, List.sum_cons]
    have htl : (List.map (fun e => List.map (BlockOp.toBioIoOp e.2) (e.1.ops 0)) tl).flatten =
        chainIoOps tl 0 := rfl
    rw [htl, ih]
    congr 1
    rw [List.countP_map]
    apply List.countP_congr
    intro op _
    simp only [Function.comp_apply, isHaltIoOp_toBioIoOp]

private theorem countP_eq_zero_of_ne_halt {xs : List BlockOp}
    (h : ∀ k : Nat, xs[k]? ≠ some BlockOp.halt) : xs.countP isHaltBlockOp = 0 := by
  induction xs with
  | nil => rfl
  | cons hd tl ih =>
    have h0 : hd ≠ BlockOp.halt := fun heq => h 0 (by simp [heq])
    have htl : ∀ k : Nat, tl[k]? ≠ some BlockOp.halt := fun k hk => h (k + 1) (by simpa using hk)
    have hhd : isHaltBlockOp hd = false := by cases hd <;> first | rfl | exact absurd rfl h0
    rw [List.countP_cons, hhd]
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    exact ih htl

private theorem countP_le_one_of_only_last_halt {xs : List BlockOp}
    (h : ∀ k : Nat, xs[k]? = some BlockOp.halt → k + 1 = xs.length) :
    xs.countP isHaltBlockOp ≤ 1 := by
  induction xs with
  | nil => simp
  | cons hd tl ih =>
    cases tl with
    | nil =>
      rw [List.countP_cons, List.countP_nil]
      cases isHaltBlockOp hd <;> decide
    | cons hd2 tl2 =>
      have h0 : hd ≠ BlockOp.halt := by
        intro heq
        have := h 0 (by simp [heq])
        simp at this
      have hhd : isHaltBlockOp hd = false := by cases hd <;> first | rfl | exact absurd rfl h0
      have htl : ∀ k : Nat, (hd2 :: tl2)[k]? = some BlockOp.halt → k + 1 = (hd2 :: tl2).length :=
        fun k hk => by
          have := h (k + 1) (by simpa using hk)
          simp only [List.length_cons] at this ⊢
          omega
      rw [List.countP_cons, hhd]
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      exact ih htl

private theorem checkEpochBlock4_c0_halt_last {B : EpochBlock4} (h : checkEpochBlock4 B = true) :
    ∀ k : Nat, (B.ops 0)[k]? = some BlockOp.halt → k + 1 = (B.ops 0).length := by
  unfold checkEpochBlock4 at h
  simp only [Bool.and_eq_true] at h
  have hnc := h.1.1.1.1.1.2
  unfold checkNeedCore at hnc
  simp only [Bool.and_eq_true] at hnc
  intro k hk
  have hkLt : k < (B.ops 0).length := (List.getElem?_eq_some_iff.mp hk).1
  have hall := List.all_eq_true.mp hnc.2 k (List.mem_range.mpr hkLt)
  simp only [hk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hall
  exact hall.2.1.2

private theorem countP_chainValid_halt_le_one {chain : List ChainEntry} (h : ChainValid chain) :
    (chainIoOps chain 0).countP isHaltIoOp ≤ 1 := by
  rw [countP_chainIoOps_halt]
  induction chain with
  | nil => exact False.elim h
  | cons hd tl ih =>
    cases tl with
    | nil =>
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
      exact countP_le_one_of_only_last_halt (checkEpochBlock4_c0_halt_last h.1)
    | cons e2 rest =>
      simp only [List.map_cons, List.sum_cons]
      have h0 : (hd.1.ops 0).countP isHaltBlockOp = 0 :=
        countP_eq_zero_of_ne_halt fun k => h.2.2.1 0 k
      rw [h0, Nat.zero_add]
      exact ih h.2.2.2.2

private theorem countP_stripPureOps_halt (xs : List CoreStepSpec) :
    (stripPureOps xs).countP isHaltIoOp = xs.countP (fun s => isHaltIoOp s.2.2) := by
  induction xs with
  | nil => rfl
  | cons s tl ih =>
    rcases s with ⟨pc, acc, op⟩
    cases op <;>
      simp only [stripPureOps, isIoStep, Bool.false_eq_true, ↓reduceIte, List.countP_cons, ih] <;>
      rfl

private theorem countP_ge_one_of_getElem? {α : Type} {p : α → Bool} {xs : List α} {k : Nat}
    {x : α} (hk : xs[k]? = some x) (hp : p x = true) : 1 ≤ xs.countP p := by
  induction xs generalizing k with
  | nil => simp at hk
  | cons hd tl ih =>
    cases k with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
      subst hk
      simp [hp]
    | succ k' =>
      simp only [List.getElem?_cons_succ] at hk
      have h := ih hk
      simp only [List.countP_cons]
      cases p hd <;> omega

private theorem list_eq_dropLast_append_of_getLast? {α : Type} {xs : List α} {a : α}
    (h : xs.getLast? = some a) : xs = xs.dropLast ++ [a] := by
  induction xs with
  | nil => cases h
  | cons hd tl ih =>
    cases tl with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at h
      subst h
      rfl
    | cons hd2 tl2 =>
      simp only [List.getLast?_cons_cons] at h
      simp only [List.dropLast_cons_of_ne_nil (List.cons_ne_nil hd2 tl2), List.cons_append]
      exact congrArg (hd :: ·) (ih h)

private theorem ecdh4Core0_last_halt (inp : P256Ecdh4Input) (hV : P256Ecdh4ValidInput inp) :
    ∀ k s, (ecdh4CoreTr inp 0)[k]? = some s → s.2.2 = .halt →
      k + 1 = (ecdh4CoreTr inp 0).length := by
  intro k s hk hs
  have hgl : (ecdh4CoreTr inp 0).getLast? = some (0x0210#32, none, .halt) :=
    core0FullTrace_last_halt inp
  have hsplit : ecdh4CoreTr inp 0 =
      (ecdh4CoreTr inp 0).dropLast ++ [(0x0210#32, none, .halt)] :=
    list_eq_dropLast_append_of_getLast? hgl
  have hcnt1 : (ecdh4CoreTr inp 0).countP (fun x => isHaltIoOp x.2.2) ≤ 1 := by
    rw [← countP_stripPureOps_halt, ecdh4CoreTr_strip inp hV 0]
    exact countP_chainValid_halt_le_one (ecdh4Chain_valid inp)
  have hkLt : k < (ecdh4CoreTr inp 0).length := (List.getElem?_eq_some_iff.mp hk).1
  by_cases hlast : k + 1 = (ecdh4CoreTr inp 0).length
  · exact hlast
  · exfalso
    have hkDrop : k < (ecdh4CoreTr inp 0).dropLast.length := by
      rw [List.length_dropLast]
      omega
    have hgetDrop : (ecdh4CoreTr inp 0).dropLast[k]? = some s := by
      rw [hsplit, List.getElem?_append_left hkDrop] at hk
      exact hk
    have hge1 := countP_ge_one_of_getElem? (p := fun x => isHaltIoOp x.2.2) hgetDrop
      (by simp only [hs]; rfl)
    rw [hsplit, List.countP_append] at hcnt1
    have htail1 : ([(0x0210#32, none, .halt)] : List CoreStepSpec).countP
        (fun x => isHaltIoOp x.2.2) = 1 := rfl
    omega

private noncomputable def ecdh4IoFlags (cid : CoreId) : List Bool :=
  (ecdh4PubObs cid).map fun o => isIoKind o.2.2

private theorem ecdh4IoFlags_eq (inp : P256Ecdh4Input) (cid : CoreId) :
    ecdh4IoFlags cid = (ecdh4CoreTr inp cid).map fun s => isIoStep s.2.2 := by
  unfold ecdh4IoFlags
  rw [← ecdh4CoreTr_pubObs inp cid, List.map_map]
  apply List.map_congr_left
  intro s _
  exact isIoKind_of_pubObs s

private noncomputable def ecdh4WaveSched : List CoreId :=
  chainWaveSched ecdh4IoFlags ecdh4Blocks

private noncomputable def ecdh4CommInv (inp : P256Ecdh4Input) :
    Vec4 Nat → BioSharedState → Prop :=
  ChainFullInv (ecdh4Chain inp) (ecdh4CoreTr inp)

private theorem ecdh4_wave_sound (inp : P256Ecdh4Input) (hV : P256Ecdh4ValidInput inp) :
    SchedUnblocked4 (ecdh4CoreTr inp) (ecdh4CommInv inp) ecdh4WaveSched ⟨0, 0, 0, 0⟩ ∧
    (schedProgress4 ecdh4WaveSched ⟨0, 0, 0, 0⟩).get 0 = (ecdh4CoreTr inp 0).length := by
  unfold ecdh4CommInv
  have h := chainWaveSched_sound (ecdh4Chain_valid inp) (ecdh4CoreTr_strip inp hV)
    (ecdh4IoFlags_eq inp) (fun s hs => by
      have hgl := core0FullTrace_last_halt inp
      change (core0FullTrace inp).getLast? = some s at hs
      rw [hgl, Option.some.injEq] at hs
      subst hs; rfl)
  rwa [ecdh4Chain_map_fst] at h

private theorem ecdh4_wave_reaches_c0_end :
    (schedProgress4 ecdh4WaveSched ⟨0, 0, 0, 0⟩).get 0 = (ecdh4PubObs 0).length := by
  have h := (ecdh4_wave_sound ecdh4SampleInput ecdh4SampleInput_valid).2
  have hlen : (ecdh4PubObs 0).length = (ecdh4CoreTr ecdh4SampleInput 0).length := by
    unfold ecdh4PubObs
    exact List.length_map _
  exact h.trans hlen.symm

attribute [irreducible] ecdh4WaveSched ecdh4PubObs

/-! ## 2. Headline 1: Static `BLEP-001` Errata Freedom & 4 KiB SRAM Fit -/

@[expose] public section

/-- **Headline 1 (`p256_ecdh_4bio_blep001_certs`, ZERO Kraken TCB):**
All 4 linked `p256_ecdh_4core_c{0,1,2,3}` firmware binaries pass Tier-2 `BioIsa.checkBioHalfwords`,
strict `BLEP-001` raw errata validation (`checkBlep001RawHalfwords`), zero inline pools, exact
`.text`/`.rodata` lengths, word alignment, and fit inside 4 KiB BIO SRAM
(`imageBytes + peakStackBytes ≤ 4096`). -/
theorem p256_ecdh_4bio_blep001_certs (cid : CoreId) :
    let img := imgOfCore cid
    checkBioHalfwords img.execHalfwords = true ∧
    checkBlep001RawHalfwords img.execHalfwords = true ∧
    img.textRegions.all checkP256TextRegion = true ∧
    img.textHalfwords.length * 2 = img.textBytes ∧
    img.rodataWords.length * 4 = ((img.rodataBytes + 3) / 4) * 4 ∧
    img.imageBytes + img.peakStackBytes ≤ 4096 ∧
    img.rodataBase % 4 = 0 ∧
    img.imageBytes % 4 = 0 := by
  have hcert : checkP256CryptoImage (imgOfCore cid) = true := by
    rcases fin4_cases cid with rfl | rfl | rfl | rfl
    · exact p256_ecdh_4core_c0_cert
    · exact p256_ecdh_4core_c1_cert
    · exact p256_ecdh_4core_c2_cert
    · exact p256_ecdh_4core_c3_cert
  exact checkP256CryptoImage_sound (imgOfCore cid) hcert

end

/-! ## 3. Complete `Kahn4ObsSpec` & `BioCryptoOpContract` (`p256_ecdh_4bio`) -/

public section

/-- **Headline 2 (`p256_ecdh_4bio_kahnSpec`, ZERO Kraken TCB):**
Complete 4-core observable & Kahn channel specification connecting all 4 linked
`p256_ecdh_4core_c{0,1,2,3}` binaries, arbitrary-interleaving 3-bank event & FIFO ordering,
and exact NIST P-256 `FiatCrypto.P256Ecc.p256ScalarMul` shared-secret output. -/
noncomputable def p256_ecdh_4bio_kahnSpec :
    Kahn4ObsSpec P256Ecdh4Input P256Ecdh4ImemsLoaded P256Ecdh4ValidInput
      feedP256Ecdh4Inputs ecdh4ExpectedOutWords where
  coreImemOk cid im := ImemMatchesImage im (imgOfCore cid)
  imemPred_iff _ := Iff.rfl
  feed_frame inp bio0 hV hR :=
    let hp := feedP256Ecdh4Inputs_props inp bio0 ⟨hV.1, hV.2.1, hV.2.2.1⟩ hR
    ⟨hp.1, hp.2.1, hp.2.2.1⟩
  feed_sync_eq inp₁ inp₂ bio0₁ bio0₂ hV₁ hV₂ hR₁ hR₂ := by
    have hp₁ := feedP256Ecdh4Inputs_props inp₁ bio0₁ ⟨hV₁.1, hV₁.2.1, hV₁.2.2.1⟩ hR₁
    have hp₂ := feedP256Ecdh4Inputs_props inp₂ bio0₂ ⟨hV₂.1, hV₂.2.1, hV₂.2.2.1⟩ hR₂
    refine ⟨fun fid => ?_, hp₁.2.2.2.1.trans hp₂.2.2.2.1.symm,
      hp₁.2.2.2.2.1.trans hp₂.2.2.2.2.1.symm⟩
    rcases fin4_cases fid with rfl | rfl | rfl | rfl
    · rw [hp₁.2.2.2.2.2.1, hp₂.2.2.2.2.2.1, hV₁.1, hV₂.1]
    · rw [hp₁.2.2.2.2.2.2.1, hp₂.2.2.2.2.2.2.1, hV₁.2.1, hV₂.2.1]
    · rw [hp₁.2.2.2.2.2.2.2.1, hp₂.2.2.2.2.2.2.2.1, hV₁.2.2.1, hV₂.2.2.1]
    · rw [hp₁.2.2.2.2.2.2.2.2, hp₂.2.2.2.2.2.2.2.2]
  pubObs := ecdh4PubObs
  tr := ecdh4CoreTr
  tr_pubObs inp cid _ := ecdh4CoreTr_pubObs inp cid
  coreAt := ecdh4CoreAt
  coreAt_init inp bio0 cid hV hR := by
    have hSpec := Classical.choose_spec (ecdh4_core_indexed_exists inp cid) hV
    have hp := feedP256Ecdh4Inputs_props inp bio0 ⟨hV.1, hV.2.1, hV.2.2.1⟩ hR
    have hEnMask : (15#4).getLsbD cid.val = true := by
      rcases fin4_cases cid with rfl | rfl | rfl | rfl <;> decide
    have hC := hR.2.1 cid hEnMask
    rw [hp.1, hp.2.2.1]
    exact hSpec.1 _ _ (hR.2.2.2.2.2.2 cid) hC.2.1 hC.2.2.1 hC.1
  coreAt_imem inp cid k c im hV hle hAt :=
    (Classical.choose_spec (ecdh4_core_indexed_exists inp cid) hV).2.1 k c im hle hAt
  coreAt_step inp cid k hk c im sh hV hAt hIm :=
    (Classical.choose_spec (ecdh4_core_indexed_exists inp cid) hV).2.2.2 k hk c im sh hAt hIm
  coreAt_end inp cid c im hV hAt :=
    (Classical.choose_spec (ecdh4_core_indexed_exists inp cid) hV).2.2.1 c im hAt
  commInv := ecdh4CommInv
  comm_eq inp p sh₁ sh₂ hEq hInv := chainFullInv_comm_eq hEq hInv
  comm_init inp bio0 hV hR := ecdh4Chain_init hV hR
  comm_step inp p sh cid hk hV hInv :=
    chainFullInv_step (ecdh4Chain_valid inp) (ecdh4CoreTr_strip inp hV)
      (ecdh4Core0_last_halt inp hV) hk hInv
  comm_progress inp p sh hV hle hlt0 hInv :=
    chainFullInv_progress (ecdh4Chain_valid inp) (ecdh4CoreTr_strip inp hV) hle hlt0 hInv
  comm_done_out inp p sh hV _ hp0 hInv :=
    ecdh4Chain_done_out hV (ecdh4CoreTr_strip inp hV) hp0 hInv
  waveSched := ecdh4WaveSched
  wave_unblocked inp hV := (ecdh4_wave_sound inp hV).1
  wave_reaches_c0_end := ecdh4_wave_reaches_c0_end

/-- **Headline 3 (`p256_ecdh_4bio_contract`, ZERO Kraken TCB):**
Full `VexPerspective.BioCryptoOpContract` over pure `BioIsa.BioSystem` for `p256_ecdh_4bio`
(`mask = 15#4`): arbitrary non-host interleaving safety, IMEM preservation, zero pre-done traps,
constructive `.coreStep`-only reachability to exact NIST P-256 `ecdh4ExpectedOutWords inp` in
`FIFO2` + 1-word cycle count in `FIFO3`, and timing-only constant-time. -/
noncomputable def p256_ecdh_4bio_contract :
    BioCryptoOpContract P256Ecdh4Input 15#4 P256Ecdh4ImemsLoaded P256Ecdh4ValidInput
      feedP256Ecdh4Inputs ecdh4ExpectedOutWords :=
  p256_ecdh_4bio_kahnSpec.toContract

/-! ## 4. Safety, FIFO-Liveness (`CoreFair`) & Universal-Schedule Constant-Time -/

/-- **Headline 4 (`p256_ecdh_4bio_safely`, ZERO Kraken TCB):**
Arbitrary non-host `IsCryptoEnvBioEvent` interleaving `Safely` theorem over `BioSystem`. -/
theorem p256_ecdh_4bio_safely {inp : P256Ecdh4Input} {bio0 : BioSystem}
    (hV : P256Ecdh4ValidInput inp)
    (hR : CryptoBioReadyState 15#4 P256Ecdh4ImemsLoaded bio0) :
    Safely (fun s R => ∀ ev, IsCryptoEnvBioEvent ev → R (stepSystem s ev).1)
      (fun s =>
        P256Ecdh4ImemsLoaded s.shared.imems ∧
        (Ecdh4CoreDone s →
          (s.shared.fifos.get 2).entries = ecdh4ExpectedOutWords inp ∧
          (ecdh4ExpectedOutWords inp).length = 8 ∧
          (s.shared.fifos.get 3).entries.length = 1))
      (feedP256Ecdh4Inputs inp bio0) :=
  p256_ecdh_4bio_kahnSpec.safely hV hR

/-- **Headline 5 (`p256_ecdh_4bio_fair_terminates`, ZERO Kraken TCB):**
FIFO-liveness & deadlock-free fair termination driven directly by per-core scheduler fairness
`ActiveCoresFair evs 15#4` (`LeadsTo` `Ecdh4CoreDone` with exact NIST P-256 `FIFO2` output and
1-word `FIFO3` cycle count). -/
theorem p256_ecdh_4bio_fair_terminates {inp : P256Ecdh4Input} {bio0 : BioSystem}
    (hV : P256Ecdh4ValidInput inp)
    (hR : CryptoBioReadyState 15#4 P256Ecdh4ImemsLoaded bio0)
    {tr : Nat → BioSystem} {evs : Nat → BioEvent}
    (hInit : tr 0 = feedP256Ecdh4Inputs inp bio0)
    (hEv : ∀ i, IsCryptoEnvBioEvent (evs i))
    (hStep : ∀ i, tr (i + 1) = (stepSystem (tr i) (evs i)).1)
    (hFair : ActiveCoresFair evs 15#4) :
    LeadsTo (fun _ => True) (fun i =>
      Ecdh4CoreDone (tr i) ∧
      ((tr i).shared.fifos.get 2).entries = ecdh4ExpectedOutWords inp ∧
      (ecdh4ExpectedOutWords inp).length = 8 ∧
      ((tr i).shared.fifos.get 3).entries.length = 1) :=
  p256_ecdh_4bio_kahnSpec.fair_terminates_of_coreFair hV hR hInit hEv hStep hFair

/-- **Headline 6 (`p256_ecdh_4bio_universal_obs_ct`, ZERO Kraken TCB):**
Universal-schedule `(pc, memAccess, status)` (`BioObsStep`) constant-time across ALL 4 BIO cores
and ALL arbitrary non-host `IsCryptoEnvBioEvent` interleavings `evs : List BioEvent`. -/
theorem p256_ecdh_4bio_universal_obs_ct {inp₁ inp₂ : P256Ecdh4Input}
    {bio0₁ bio0₂ : BioSystem}
    (hV₁ : P256Ecdh4ValidInput inp₁) (hV₂ : P256Ecdh4ValidInput inp₂)
    (hR₁ : CryptoBioReadyState 15#4 P256Ecdh4ImemsLoaded bio0₁)
    (hR₂ : CryptoBioReadyState 15#4 P256Ecdh4ImemsLoaded bio0₂)
    (evs : List BioEvent) (hev : ∀ ev ∈ evs, IsCryptoEnvBioEvent ev) :
    ∀ cid : CoreId,
      bioSysObsTrace cid (feedP256Ecdh4Inputs inp₁ bio0₁) evs =
      bioSysObsTrace cid (feedP256Ecdh4Inputs inp₂ bio0₂) evs :=
  p256_ecdh_4bio_kahnSpec.universal_obs_ct hV₁ hV₂ hR₁ hR₂ evs hev

/-- **Headline 7 (`p256_ecdh_4bio_universal_pc_ct`, ZERO Kraken TCB):**
Universal-schedule `corePcTrace` constant-time across ALL 4 BIO cores and ALL non-host
interleavings `evs : List BioEvent`. -/
theorem p256_ecdh_4bio_universal_pc_ct {inp₁ inp₂ : P256Ecdh4Input}
    {bio0₁ bio0₂ : BioSystem}
    (hV₁ : P256Ecdh4ValidInput inp₁) (hV₂ : P256Ecdh4ValidInput inp₂)
    (hR₁ : CryptoBioReadyState 15#4 P256Ecdh4ImemsLoaded bio0₁)
    (hR₂ : CryptoBioReadyState 15#4 P256Ecdh4ImemsLoaded bio0₂)
    (evs : List BioEvent) (hev : ∀ ev ∈ evs, IsCryptoEnvBioEvent ev) :
    ∀ cid : CoreId,
      corePcTrace cid (feedP256Ecdh4Inputs inp₁ bio0₁) evs =
      corePcTrace cid (feedP256Ecdh4Inputs inp₂ bio0₂) evs :=
  p256_ecdh_4bio_kahnSpec.universal_pc_ct hV₁ hV₂ hR₁ hR₂ evs hev

/-- **Headline 8 (`p256_ecdh_4bio_timing_ct_and_sram`, ZERO Kraken TCB):**
Timing constant-time paired with `qImemRam`'s ATPG observability-mux wrapper-flop irrelevance
(`ImemRam.qImemRam_obs_irrelevant`). -/
theorem p256_ecdh_4bio_timing_ct_and_sram {inp₁ inp₂ : P256Ecdh4Input} {bio0 : BioSystem}
    (hV₁ : P256Ecdh4ValidInput inp₁) (hV₂ : P256Ecdh4ValidInput inp₂)
    (hR : CryptoBioReadyState 15#4 P256Ecdh4ImemsLoaded bio0) :
    ∃ (evs₁ evs₂ : List BioEvent) (bioDone₁ bioDone₂ : BioSystem),
      (∀ ev ∈ evs₁, IsCryptoEnvBioEvent ev) ∧
      (∀ ev ∈ evs₂, IsCryptoEnvBioEvent ev) ∧
      BioSystemSteps evs₁ (feedP256Ecdh4Inputs inp₁ bio0) bioDone₁ ∧
      BioSystemSteps evs₂ (feedP256Ecdh4Inputs inp₂ bio0) bioDone₂ ∧
      Ecdh4CoreDone bioDone₁ ∧ Ecdh4CoreDone bioDone₂ ∧
      evs₁.length = evs₂.length ∧
      (∀ cid : CoreId,
        corePcTrace cid (feedP256Ecdh4Inputs inp₁ bio0) evs₁ =
        corePcTrace cid (feedP256Ecdh4Inputs inp₂ bio0) evs₂) ∧
      (∀ (st₁ st₂ : ImemRamState) (ramIn : ImemRamIn),
        (qImemRam.stepFn st₁.toQ ramIn.toQ).2 = (qImemRam.stepFn st₂.toQ ramIn.toQ).2) :=
  p256_ecdh_4bio_kahnSpec.timing_ct_and_sram hV₁ hV₂ hR

/-- **Headline 9 (`p256_ecdh_4bio_dh_agreement`, ZERO Kraken TCB):**
Full NIST P-256 Diffie-Hellman key agreement: for any order-`n256` base point `P = (px, py)`
(e.g. NIST P-256 generator `G` via `p256G_orderN`) and valid secret scalars `1 ≤ kA, kB < n256`,
both public keys `pA = kA · P`, `pB = kB · P` are valid `P256Ecdh4ValidInput` peers and running
`p256_ecdh_4bio` on `(kA, pB)` and `(kB, pA)` yields identical 8-word shared secrets in `FIFO2`. -/
theorem p256_ecdh_4bio_dh_agreement {kA kB px py : Nat} {bio0 : BioSystem}
    (hkA1 : 1 ≤ kA) (hkA : kA < n256) (hkB1 : 1 ≤ kB) (hkB : kB < n256)
    (hOrd : P256OrderN (.pt px py))
    (hR : CryptoBioReadyState 15#4 P256Ecdh4ImemsLoaded bio0) :
    let pA := p256ScalarMul kA px py
    let pB := p256ScalarMul kB px py
    let inpA : P256Ecdh4Input :=
      (ecdh4NatToWords32 8 kA, ecdh4NatToWords32 8 pB.1, ecdh4NatToWords32 8 pB.2)
    let inpB : P256Ecdh4Input :=
      (ecdh4NatToWords32 8 kB, ecdh4NatToWords32 8 pA.1, ecdh4NatToWords32 8 pA.2)
    P256Ecdh4ValidInput inpA ∧ P256Ecdh4ValidInput inpB ∧
    ecdh4ExpectedOutWords inpA = ecdh4ExpectedOutWords inpB ∧
    ∃ (evsA evsB : List BioEvent) (doneA doneB : BioSystem),
      (∀ ev ∈ evsA, IsCryptoEnvBioEvent ev) ∧ (∀ ev ∈ evsB, IsCryptoEnvBioEvent ev) ∧
      BioSystemSteps evsA (feedP256Ecdh4Inputs inpA bio0) doneA ∧
      BioSystemSteps evsB (feedP256Ecdh4Inputs inpB bio0) doneB ∧
      Ecdh4CoreDone doneA ∧ Ecdh4CoreDone doneB ∧
      (doneA.shared.fifos.get 2).entries = (doneB.shared.fifos.get 2).entries ∧
      (doneA.shared.fifos.get 2).entries = ecdh4ExpectedOutWords inpA := by
  have hSym := ecdh4_dh_symmetry hkA1 hkA hkB1 hkB hOrd
  dsimp only at hSym ⊢
  let pA := p256ScalarMul kA px py
  let pB := p256ScalarMul kB px py
  have hkALt : kA < 2 ^ (32 * 8) := Nat.lt_trans hkA n256_lt_pow256
  have hkBLt : kB < 2 ^ (32 * 8) := Nat.lt_trans hkB n256_lt_pow256
  have hpA1Lt : pA.1 < 2 ^ (32 * 8) := Nat.lt_trans hSym.1.1.1 p256_lt_pow256
  have hpA2Lt : pA.2 < 2 ^ (32 * 8) := Nat.lt_trans hSym.1.1.2.1 p256_lt_pow256
  have hpB1Lt : pB.1 < 2 ^ (32 * 8) := Nat.lt_trans hSym.2.1.1.1 p256_lt_pow256
  have hpB2Lt : pB.2 < 2 ^ (32 * 8) := Nat.lt_trans hSym.2.1.1.2.1 p256_lt_pow256
  have hValA : P256Ecdh4ValidInput
      (ecdh4NatToWords32 8 kA, ecdh4NatToWords32 8 pB.1, ecdh4NatToWords32 8 pB.2) := by
    refine ⟨ecdh4NatToWords32_length 8 kA, ecdh4NatToWords32_length 8 pB.1,
      ecdh4NatToWords32_length 8 pB.2, ?_, ?_, ?_⟩
    · rw [ecdh4WordsVal_natToWords32 8 kA hkALt]; exact hkA1
    · rw [ecdh4WordsVal_natToWords32 8 kA hkALt]; exact hkA
    · rw [ecdh4WordsVal_natToWords32 8 pB.1 hpB1Lt, ecdh4WordsVal_natToWords32 8 pB.2 hpB2Lt]
      exact hSym.2.1
  have hValB : P256Ecdh4ValidInput
      (ecdh4NatToWords32 8 kB, ecdh4NatToWords32 8 pA.1, ecdh4NatToWords32 8 pA.2) := by
    refine ⟨ecdh4NatToWords32_length 8 kB, ecdh4NatToWords32_length 8 pA.1,
      ecdh4NatToWords32_length 8 pA.2, ?_, ?_, ?_⟩
    · rw [ecdh4WordsVal_natToWords32 8 kB hkBLt]; exact hkB1
    · rw [ecdh4WordsVal_natToWords32 8 kB hkBLt]; exact hkB
    · rw [ecdh4WordsVal_natToWords32 8 pA.1 hpA1Lt, ecdh4WordsVal_natToWords32 8 pA.2 hpA2Lt]
      exact hSym.1
  have hOutEq :
      ecdh4ExpectedOutWords
        (ecdh4NatToWords32 8 kA, ecdh4NatToWords32 8 pB.1, ecdh4NatToWords32 8 pB.2) =
      ecdh4ExpectedOutWords
        (ecdh4NatToWords32 8 kB, ecdh4NatToWords32 8 pA.1, ecdh4NatToWords32 8 pA.2) := by
    unfold ecdh4ExpectedOutWords
    rw [ecdh4WordsVal_natToWords32 8 kA hkALt, ecdh4WordsVal_natToWords32 8 pB.1 hpB1Lt,
      ecdh4WordsVal_natToWords32 8 pB.2 hpB2Lt, ecdh4WordsVal_natToWords32 8 kB hkBLt,
      ecdh4WordsVal_natToWords32 8 pA.1 hpA1Lt, ecdh4WordsVal_natToWords32 8 pA.2 hpA2Lt,
      hSym.2.2]
  obtain ⟨eA, dA, hEvA, hStA, hDnA, hOutA, _⟩ :=
    p256_ecdh_4bio_contract.reaches_done _ bio0 hValA hR
  obtain ⟨eB, dB, hEvB, hStB, hDnB, hOutB, _⟩ :=
    p256_ecdh_4bio_contract.reaches_done _ bio0 hValB hR
  exact ⟨hValA, hValB, hOutEq, eA, eB, dA, dB, hEvA, hEvB, hStA, hStB, hDnA, hDnB,
    hOutA.trans (hOutEq.trans hOutB.symm), hOutA⟩

end

/-! ## 5. Fabricated 1,202-FF Quartz `qPicoRv32` Per-Core RTL Lift & Non-Vacuity Witness -/

@[expose] public section

/-- Single-core `bioCoreSteps` reachability predicate for `p256_ecdh_4bio`. -/
def Ecdh4BioCoreReach (cid : CoreId) (c0 : BioCoreState) (sh0 : BioSharedState)
    (c : BioCoreState) (sh : BioSharedState) : Prop :=
  ∃ es : List BioCoreEnv, bioCoreSteps cid c0 sh0 es = (c, sh)

end

private theorem bioCoreSteps_append_ecdh4 (cid : CoreId) (c : BioCoreState) (sh : BioSharedState)
    (es₁ es₂ : List BioCoreEnv) :
    let (c₁, sh₁) := bioCoreSteps cid c sh es₁
    bioCoreSteps cid c sh (es₁ ++ es₂) = bioCoreSteps cid c₁ sh₁ es₂ := by
  induction es₁ generalizing c sh with
  | nil => rfl
  | cons e rest ih =>
    simp only [List.cons_append, bioCoreSteps]
    rcases stepCore cid c sh e with ⟨c1, sh1, _⟩
    exact ih c1 sh1

private theorem kahn4At_stepCore_preserves_ecdh4 {inp : P256Ecdh4Input} {p : Vec4 Nat}
    {bio : BioSystem} (h : Kahn4At p256_ecdh_4bio_kahnSpec inp p bio)
    (cid : CoreId) (env : BioCoreEnv) :
    let (c', sh', _) := stepCore cid (bio.cores.get cid) bio.shared env
    ∃ p', Kahn4At p256_ecdh_4bio_kahnSpec inp p'
      { bio with cores := bio.cores.set cid c', shared := sh' } := by
  let spec := p256_ecdh_4bio_kahnSpec
  by_cases hk : p.get cid < (spec.tr inp cid).length
  · have hst := spec.coreAt_step inp cid (p.get cid) hk (bio.cores.get cid)
      (bio.shared.imems.get cid) bio.shared h.1 (h.2.2.2.1 cid) rfl
    rcases hst with ⟨_, _, _, _, _, hio⟩
    have hcm := spec.comm_step inp p bio.shared cid hk h.1 h.2.2.2.2
    let p' := p.set cid (p.get cid + 1)
    have hpLe : ∀ d : CoreId, p'.get d ≤ (spec.tr inp d).length := by
      intro d
      by_cases hd : d = cid
      · subst hd
        rw [vec4_set_get_eq]
        omega
      · rw [vec4_set_get_ne p hd]
        exact h.2.2.1 d
    have mkNext : ∀ (c' : BioCoreState) (sh' : BioSharedState),
        spec.coreAt inp cid (p.get cid + 1) c' (sh'.imems.get cid) →
        (∀ d : CoreId, d ≠ cid → sh'.imems.get d = bio.shared.imems.get d) →
        spec.commInv inp p' sh' →
        Kahn4At spec inp p' { bio with cores := bio.cores.set cid c', shared := sh' } := by
      intro c' sh' hM hImOther hcm'
      refine ⟨h.1, h.2.1, hpLe, fun d => ?_, hcm'⟩
      by_cases hd : d = cid
      · subst hd
        simpa [p', vec4_set_get_eq] using hM
      · rw [vec4_set_get_ne p hd, vec4_set_get_ne bio.cores hd, hImOther d hd]
        exact h.2.2.2.1 d
    cases hop : ((spec.tr inp cid)[p.get cid]'hk).2.2 with
    | pure =>
      rw [hop] at hio hcm
      rcases hio env with ⟨c', im', hstep, _, hM⟩
      rw [hstep]
      refine ⟨p', mkNext c' _ (by simpa [vec4_set_get_eq] using hM)
        (fun d hd => vec4_set_get_ne _ hd im') ?_⟩
      exact spec.comm_eq inp p' bio.shared _ ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ hcm
    | readClk =>
      rw [hop] at hio hcm
      rcases hio env with ⟨c', hstep, hM⟩
      rw [hstep]
      exact ⟨p', mkNext c' bio.shared hM (fun _ _ => rfl) hcm⟩
    | fifoPush fid val =>
      rw [hop] at hio hcm
      cases hw : (bio.shared.fifos.get fid).writable
      · rw [hio.1 hw env]
        exact ⟨p, by simpa [vec4_set_self_eq] using h⟩
      · rcases hio.2 hw env with ⟨c', hstep, hM⟩
        rw [hstep]
        exact ⟨p', mkNext c' _ hM (fun _ _ => rfl) (hcm hw)⟩
    | fifoPushAny fid =>
      rw [hop] at hio hcm
      cases hw : (bio.shared.fifos.get fid).writable
      · rw [hio.1 hw env]
        exact ⟨p, by simpa [vec4_set_self_eq] using h⟩
      · rcases hio.2 hw env with ⟨c', val, hstep, hM⟩
        rw [hstep]
        exact ⟨p', mkNext c' _ hM (fun _ _ => rfl) (hcm hw val)⟩
    | fifoPop fid val =>
      rw [hop] at hio hcm
      cases hr : (bio.shared.fifos.get fid).readable
      · rw [hio.1 hr env]
        exact ⟨p, by simpa [vec4_set_self_eq] using h⟩
      · rcases hcm hr with ⟨⟨rest, hent⟩, hcm'⟩
        rcases hio.2 rest hent env with ⟨c', hstep, hM⟩
        rw [hstep]
        exact ⟨p', mkNext c' _ hM (fun _ _ => rfl) hcm'⟩
    | evSet mask =>
      rw [hop] at hio hcm
      rcases hio env with ⟨c', hstep, hM⟩
      rw [hstep]
      exact ⟨p', mkNext c' _ hM (fun _ _ => rfl) hcm⟩
    | evClr mask =>
      rw [hop] at hio hcm
      rcases hio env with ⟨c', hstep, hM⟩
      rw [hstep]
      exact ⟨p', mkNext c' _ hM (fun _ _ => rfl) hcm⟩
    | evWait mask =>
      rw [hop] at hio hcm
      by_cases hnz : (mask &&& bio.shared.aggregatedEvents) ≠ 0#32
      · rcases hio.2 hnz env with ⟨c', hstep, hM⟩
        rw [hstep]
        exact ⟨p', mkNext c' _ hM (fun _ _ => rfl) (hcm hnz)⟩
      · have h0 : (mask &&& bio.shared.aggregatedEvents) = 0#32 :=
          Classical.byContradiction hnz
        rw [hio.1 h0 env]
        exact ⟨p, by simpa [vec4_set_self_eq] using h⟩
    | halt =>
      rw [hop] at hio hcm
      rcases hio env with ⟨hstep, hM⟩
      rw [hstep]
      exact ⟨p', mkNext _ bio.shared hM (fun _ _ => rfl) hcm.2.2⟩
  · have heq : p.get cid = (spec.tr inp cid).length := by
      have hle : p.get cid ≤ (spec.tr inp cid).length := h.2.2.1 cid
      omega
    have hend := spec.coreAt_end inp cid (bio.cores.get cid) (bio.shared.imems.get cid) h.1
      (heq ▸ h.2.2.2.1 cid)
    by_cases hc0 : cid = 0
    · subst hc0
      simp only [CoreEndState, ↓reduceIte] at hend
      have htr : stepCore 0 (bio.cores.get 0) bio.shared env =
          (bio.cores.get 0, bio.shared, .blocked .trapped) := by
        simp [stepCore, hend.2]
      rw [htr]
      exact ⟨p, by simpa [vec4_set_self_eq] using h⟩
    · simp only [CoreEndState, hc0, ↓reduceIte] at hend
      rw [(hend.2.2 bio.shared rfl).2.2.2 env]
      exact ⟨p, by simpa [vec4_set_self_eq] using h⟩

private theorem kahn4Inv_of_bioSystemSteps_ecdh4 {inp : P256Ecdh4Input} {bio0 bio : BioSystem}
    {evs : List BioEvent} (hV : P256Ecdh4ValidInput inp)
    (hR : CryptoBioReadyState 15#4 P256Ecdh4ImemsLoaded bio0)
    (hEv : ∀ ev ∈ evs, IsCryptoEnvBioEvent ev)
    (hSteps : BioSystemSteps evs (feedP256Ecdh4Inputs inp bio0) bio) :
    ∃ p, Kahn4At p256_ecdh_4bio_kahnSpec inp p bio := by
  have hAux : ∀ {s1 s2 : BioSystem} {es : List BioEvent},
      BioSystemSteps es s1 s2 → (∀ ev ∈ es, IsCryptoEnvBioEvent ev) →
      (∃ p, Kahn4At p256_ecdh_4bio_kahnSpec inp p s1) →
      ∃ p, Kahn4At p256_ecdh_4bio_kahnSpec inp p s2 := by
    intro s1 s2 es hst
    induction hst with
    | nil _ => intro _ h1; exact h1
    | @cons ev rest sA sB sC h1 _ ih =>
      intro hev ⟨p, hp⟩
      have hEv0 := hev ev (List.mem_cons_self ..)
      have hEvR : ∀ e ∈ rest, IsCryptoEnvBioEvent e := fun e hm => hev e (List.mem_cons_of_mem _ hm)
      obtain ⟨p', _, hp'⟩ := kahn4_step_env p256_ecdh_4bio_kahnSpec hp hEv0
      rw [h1] at hp'
      exact ih hEvR ⟨p', hp'⟩
  exact hAux hSteps hEv ⟨⟨0, 0, 0, 0⟩, kahn4At_init p256_ecdh_4bio_kahnSpec hV hR⟩

public section

/-- **Headline 10 (`p256_ecdh_4bio_qPicoRv32_core_lift`, ZERO Kraken TCB):**
Direct fabricated 1,202-FF Quartz `qPicoRv32` streaming RTL lift onto every core
`cid ∈ {0, 1, 2, 3}` running `p256_ecdh_4core_c{0,1,2,3}` from ANY reachable `p256_ecdh_4bio`
system state `bio` under arbitrary `BusLive readys` wait states and arbitrary per-cycle `envs`. -/
theorem p256_ecdh_4bio_qPicoRv32_core_lift (cid : CoreId)
    {inp : P256Ecdh4Input} {bio0 bio : BioSystem} {evs : List BioEvent}
    (hV : P256Ecdh4ValidInput inp)
    (hR : CryptoBioReadyState 15#4 P256Ecdh4ImemsLoaded bio0)
    (hEv : ∀ ev ∈ evs, IsCryptoEnvBioEvent ev)
    (hReach : BioSystemSteps evs (feedP256Ecdh4Inputs inp bio0) bio)
    (q₀ : PicoRv32State) (envs : Nat → BioCoreEnv) (readys : Nat → Bool) (t0 n : Nat)
    (hlive : BusLive readys) (hrel : CoreBoundaryRel cid q₀ (bio.cores.get cid) bio.shared)
    (hPre : ∀ c sh t, Ecdh4BioCoreReach cid (bio.cores.get cid) bio.shared c sh →
      StepPrecondStream cid c sh (envs t)) :
    ∃ (K : Nat) (stepEnvs : List BioCoreEnv) (q' : PicoRv32State)
      (c' : BioCoreState) (sh' : BioSharedState),
      K ≥ n ∧ stepEnvs.length = n ∧ StreamSampleAligned envs t0 K stepEnvs ∧
      bioCoreSteps cid (bio.cores.get cid) bio.shared stepEnvs = (c', sh') ∧
      runPicoCoreStream cid q₀ bio.shared envs readys t0 K = (q', sh') ∧
      CoreBoundaryRel cid q' c' sh' ∧
      P256Ecdh4ImemsLoaded sh'.imems ∧
      NoQuantumAccess cid c' sh' ∧
      (c'.trapped = true →
        cid = 0 ∧
        (sh'.fifos.get 2).entries = ecdh4ExpectedOutWords inp ∧
        (sh'.fifos.get 3).entries.length = 1) := by
  obtain ⟨p0, hAt0⟩ := kahn4Inv_of_bioSystemSteps_ecdh4 hV hR hEv hReach
  have hInvNext : ∀ c sh tRd tWb, Ecdh4BioCoreReach cid (bio.cores.get cid) bio.shared c sh →
      let e : BioCoreEnv := { clkCount := (envs tRd).clkCount, quantum := (envs tWb).quantum }
      let (c', sh', _) := stepCore cid c sh e
      Ecdh4BioCoreReach cid (bio.cores.get cid) bio.shared c' sh' := by
    rintro c sh tRd tWb ⟨es, hes⟩
    let e : BioCoreEnv := { clkCount := (envs tRd).clkCount, quantum := (envs tWb).quantum }
    refine ⟨es ++ [e], ?_⟩
    have h := bioCoreSteps_append_ecdh4 cid (bio.cores.get cid) bio.shared es [e]
    rw [hes] at h
    rw [h]
    rfl
  have hStepsPres : ∀ (es : List BioCoreEnv),
      let (c', sh') := bioCoreSteps cid (bio.cores.get cid) bio.shared es
      ∃ p', Kahn4At p256_ecdh_4bio_kahnSpec inp p'
        { bio with cores := bio.cores.set cid c', shared := sh' } := by
    have hGen : ∀ (es : List BioCoreEnv) (b : BioSystem),
        (∃ p, Kahn4At p256_ecdh_4bio_kahnSpec inp p b) →
        let (c', sh') := bioCoreSteps cid (b.cores.get cid) b.shared es
        ∃ p', Kahn4At p256_ecdh_4bio_kahnSpec inp p'
          { b with cores := b.cores.set cid c', shared := sh' } := by
      intro es
      induction es with
      | nil =>
        intro b ⟨p, hp⟩
        exact ⟨p, by simpa [bioCoreSteps, vec4_set_self_eq] using hp⟩
      | cons e rest ih =>
        intro b ⟨p, hp⟩
        simp only [bioCoreSteps]
        have h1 := kahn4At_stepCore_preserves_ecdh4 hp cid e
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
    intro es
    exact hGen es bio ⟨p0, hAt0⟩
  have hSpec : ∀ stepEnvs : List BioCoreEnv, stepEnvs.length = n →
      let (c', sh') := bioCoreSteps cid (bio.cores.get cid) bio.shared stepEnvs
      P256Ecdh4ImemsLoaded sh'.imems ∧
      NoQuantumAccess cid c' sh' ∧
      (c'.trapped = true →
        cid = 0 ∧
        (sh'.fifos.get 2).entries = ecdh4ExpectedOutWords inp ∧
        (sh'.fifos.get 3).entries.length = 1) := by
    intro stepEnvs _
    have hK := hStepsPres stepEnvs
    rcases hRes : bioCoreSteps cid (bio.cores.get cid) bio.shared stepEnvs with ⟨c', sh'⟩
    rw [hRes] at hK
    dsimp only at hK ⊢
    obtain ⟨p', hp'⟩ := hK
    have hIm : P256Ecdh4ImemsLoaded sh'.imems := kahn4At_imem p256_ecdh_4bio_kahnSpec hp'
    have hNq : NoQuantumAccess cid c' sh' := by
      have h := kahn4At_noQuantum p256_ecdh_4bio_kahnSpec hp' cid
      simpa [Vec4.get_set_same] using h
    refine ⟨hIm, hNq, fun htr => ?_⟩
    by_cases h0 : cid = 0
    · subst h0
      have hd : Ecdh4CoreDone { bio with cores := bio.cores.set 0 c', shared := sh' } := by
        unfold Ecdh4CoreDone; simpa [Vec4.get_set_same] using htr
      have hp0 := (kahn4At_c0_trapped_iff p256_ecdh_4bio_kahnSpec hp').mp hd
      have hout := p256_ecdh_4bio_kahnSpec.comm_done_out inp p' sh' hp'.1 hp'.2.2.1 hp0 hp'.2.2.2.2
      exact ⟨rfl, hout.1, hout.2.2⟩
    · have hnt := kahn4At_other_not_trapped p256_ecdh_4bio_kahnSpec hp' h0
      simp only [Vec4.get_set_same] at hnt
      rw [htr] at hnt
      cases hnt
  obtain ⟨K, stepEnvs, q', hK, hLen, hAlign, hRun, hRel', hPost⟩ :=
    bioCoreSteps_to_qPicoRv32_crypto cid q₀ (bio.cores.get cid) bio.shared envs readys t0 n
      hlive hrel (Ecdh4BioCoreReach cid (bio.cores.get cid) bio.shared)
      (fun c' sh' => P256Ecdh4ImemsLoaded sh'.imems ∧ NoQuantumAccess cid c' sh' ∧
        (c'.trapped = true → cid = 0 ∧
          (sh'.fifos.get 2).entries = ecdh4ExpectedOutWords inp ∧
          (sh'.fifos.get 3).entries.length = 1))
      ⟨[], rfl⟩ hPre hInvNext hSpec
  rcases hRes : bioCoreSteps cid (bio.cores.get cid) bio.shared stepEnvs with ⟨c', sh'⟩
  rw [hRes] at hRun hRel' hPost
  exact ⟨K, stepEnvs, q', c', sh', hK, hLen, hAlign, hRes, hRun, hRel', hPost.1, hPost.2.1,
    hPost.2.2⟩

/-- **Headline 11 (`p256_ecdh_4bio_init_exists`, ZERO Kraken TCB):**
Constructive non-vacuity witness showing all hypotheses of the 4-BIO NIST P-256 ECDH contract,
liveness, universal obs-CT, and `qPicoRv32` lift are simultaneously satisfiable (`k = 1, P = G`,
`ecdh4ReadyBioInit`, and `CoreBoundaryRel` on all 4 cores). -/
theorem p256_ecdh_4bio_init_exists :
    ∃ (inp : P256Ecdh4Input) (bio0 : BioSystem),
      P256Ecdh4ValidInput inp ∧
      CryptoBioReadyState 15#4 P256Ecdh4ImemsLoaded bio0 ∧
      ∀ cid : CoreId, ∃ q₀ : PicoRv32State,
        CoreBoundaryRel cid q₀
          ((feedP256Ecdh4Inputs inp bio0).cores.get cid)
          (feedP256Ecdh4Inputs inp bio0).shared := by
  refine ⟨ecdh4SampleInput, ecdh4ReadyBioInit, ecdh4SampleInput_valid,
    ecdh4ReadyBioInit_ready, fun cid => ?_⟩
  let shFed := (feedP256Ecdh4Inputs ecdh4SampleInput ecdh4ReadyBioInit).shared
  let preCore : BioCoreState := { regs := { ({} : BioRegs) with X2 := 0#32 } }
  have hp := feedP256Ecdh4Inputs_props ecdh4SampleInput ecdh4ReadyBioInit
    ⟨ecdh4SampleInput_valid.1, ecdh4SampleInput_valid.2.1, ecdh4SampleInput_valid.2.2.1⟩
    ecdh4ReadyBioInit_ready
  have hImFed : ImemMatchesImage (shFed.imems.get cid) (imgOfCore cid) := by
    change ImemMatchesImage ((feedP256Ecdh4Inputs _ _).shared.imems.get cid) (imgOfCore cid)
    rw [hp.2.2.1]
    exact ecdh4ReadyBioInit_ready.2.2.2.2.2.2 cid
  have hW0 : (imemWordsOfImage (imgOfCore cid))[0]? = some 0x00001137#32 := by
    rcases fin4_cases cid with rfl | rfl | rfl | rfl <;> decide +kernel
  have hLenPos : 0 < (imemWordsOfImage (imgOfCore cid)).length := by
    cases h : (imemWordsOfImage (imgOfCore cid)) with
    | nil => rw [h] at hW0; cases hW0
    | cons _ _ => simp
  have hw0 : bioReadWord32 cid shFed 0#32 = 0x00001137#32 := by
    unfold bioReadWord32 routeAddr
    have h0 : ((0#32 &&& ~~~3#32).extractLsb' 28 4) = 0#4 := by decide
    dsimp only
    rw [h0]
    have hM := hImFed 0 hLenPos
    rw [List.getElem?_eq_getElem hLenPos, Option.some.injEq] at hW0
    exact hM.trans hW0
  have hNqr0 : NoQuantaRdAt cid shFed 0#32 := by
    unfold NoQuantaRdAt picoLatchedWord
    dsimp only
    rw [show (0#32 : BitVec 32).getLsbD 1 = false by decide, Bool.false_and]
    simp only [Bool.false_eq_true, ↓reduceIte]
    unfold bioFetchWord32 bioReadHalf
    have hw2 : bioReadWord32 cid shFed (0#32 + 2#32) = 0x00001137#32 := by
      rw [← hw0]; unfold bioReadWord32 routeAddr; rfl
    rw [hw0, hw2, picoDecodeAll_eq_direct]
    exact ⟨by decide, by decide⟩
  have hRegs0 : absBioRegs witnessQ0.cpuregs.regs = preCore.regs := by
    dsimp only [witnessQ0, preCore, absBioRegs,
      LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRegsBio.readReg, zeroQVec32]
    rfl
  obtain ⟨q₀, _, hRel₀⟩ :=
    qPicoRv32_reset_establishes_rel cid witnessQ0 preCore shFed {} witnessRstInp
      hRegs0 ⟨by decide, by decide⟩ rfl hNqr0
  have hcEq : (feedP256Ecdh4Inputs ecdh4SampleInput ecdh4ReadyBioInit).cores.get cid =
      BioCoreState.reset preCore := by
    rw [hp.1]
    rcases fin4_cases cid with rfl | rfl | rfl | rfl <;> rfl
  rw [hcEq]
  exact ⟨q₀, hRel₀⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio
