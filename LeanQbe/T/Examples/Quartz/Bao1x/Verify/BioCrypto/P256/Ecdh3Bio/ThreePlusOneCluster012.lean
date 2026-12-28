/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh3Bio.EndToEnd
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh3Bio.CoreDrivers
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit.StaticThreePlusOne
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.Theorems

/-!
# BaoWeb `3+1` Cluster `012` Finalize Invariant (`P256.Ecdh3Bio.ThreePlusOneCluster012`)

Real linked-binary Cluster `012` shutdown/finalize invariant on `p256_ecdh_3core_c{0,1,2}`
(Core `3` completely unconstrained):
- Core `0`: at architectural `0x0000` `c.unimp` halt trap `0x0d5a` (`trapped = false ∨ true`),
- Core `1`: parked at `.Lc1_done = 0x0d7c` (`j .`, `trapped = false`),
- Core `2`: parked at `.Lc2_done = 0x0cae` (`j .`, `trapped = false`).

Proves `ecdh3Finalize_step_core012` (`Core012ConfinedAt`, `NoQuantumAccess`, `StateEq3` framing,
monotone + strict countdown rank descent, secret-independent step status and next `(trapped, pc)`),
plus `feedP256Ecdh3Inputs_preserves_3plus1` (secret ECDH input injection on FIFOs `0..2` leaves
Core `3` bit-for-bit untouched via `StateEq3`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh3Bio

open Kraken
open Kraken.RISCV
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256

@[expose] public section

private theorem ecdh3_coreId_four_cases (c : CoreId) :
    c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 := by
  rcases c with ⟨n, hn⟩
  match n, hn with
  | 0, _ => exact .inl rfl
  | 1, _ => exact .inr (.inl rfl)
  | 2, _ => exact .inr (.inr (.inl rfl))
  | 3, _ => exact .inr (.inr (.inr rfl))

/-- Exact 3-core completion/shutdown invariant on the linked `p256_ecdh_3core_c{0,1,2}` binaries
(Core `3` completely unconstrained). -/
def Ecdh3FinalizeInv012 (s : BioSystem) : Prop :=
  s.coreEnabled.get 0 = true ∧ s.coreEnabled.get 1 = true ∧ s.coreEnabled.get 2 = true ∧
  P256Ecdh3ImemsLoaded s.shared.imems ∧
  (s.cores.get 0).pendingWb = none ∧ (s.cores.get 0).pc = 0x0d5a#32 ∧
  (s.cores.get 1).pendingWb = none ∧ (s.cores.get 1).trapped = false ∧
    (s.cores.get 1).pc = 0x0d7c#32 ∧
  (s.cores.get 2).pendingWb = none ∧ (s.cores.get 2).trapped = false ∧
    (s.cores.get 2).pc = 0x0cae#32

/-- Finalized 3-core completion state: C0 cleanly halted at `0x0d5a`, C1 & C2 parked at
`.Lc1_done` (`0x0d7c`) and `.Lc2_done` (`0x0cae`). -/
def Ecdh3Finalized (s : BioSystem) : Prop :=
  P256Ecdh3ImemsLoaded s.shared.imems ∧
  P256Ecdh3Done s ∧
  (s.cores.get 0).pc = 0x0d5a#32 ∧
  P256Ecdh3C12Parked s

/-- Exact countdown rank for `Ecdh3FinalizeInv012` (`≤ 1`, `= 0 → Ecdh3Finalized`). -/
def ecdh3FinalizeRank (s : BioSystem) : Nat :=
  if (s.cores.get 0).trapped then 0 else 1

/-- Secret-independent single-step `StepStatus` for `Ecdh3FinalizeInv012`. -/
def ecdh3FinalizeExpectedStatus (cid : CoreId) (tr0 : Bool) : StepStatus :=
  if cid = 0 then if tr0 then .blocked .trapped else .trapped else .stepped

/-- Secret-independent next `(trapped, pc)` control state for `Ecdh3FinalizeInv012`. -/
def ecdh3FinalizeNextCtrl (cid : CoreId) (pc : BitVec 32) : Bool × BitVec 32 :=
  if cid = 0 then (true, 0x0d5a#32) else (false, pc)

theorem ecdh3FinalizeInv012_eq012 {s₁ s₂ : BioSystem} (hEq : StateEq012 s₁ s₂)
    (hI : Ecdh3FinalizeInv012 s₁) : Ecdh3FinalizeInv012 s₂ := by
  rcases hI with ⟨he0, he1, he2, him, h0p, h0pc, h1p, h1t, h1pc, h2p, h2t, h2pc⟩
  exact ⟨(hEq.2.1 0 (by decide)).symm.trans he0,
    (hEq.2.1 1 (by decide)).symm.trans he1,
    (hEq.2.1 2 (by decide)).symm.trans he2,
    ⟨(hEq.2.2.1 0 (by decide)) ▸ him.1, (hEq.2.2.1 1 (by decide)) ▸ him.2.1,
     (hEq.2.2.1 2 (by decide)) ▸ him.2.2⟩,
    (hEq.1 0 (by decide)) ▸ h0p, (hEq.1 0 (by decide)) ▸ h0pc,
    (hEq.1 1 (by decide)) ▸ h1p, (hEq.1 1 (by decide)) ▸ h1t, (hEq.1 1 (by decide)) ▸ h1pc,
    (hEq.1 2 (by decide)) ▸ h2p, (hEq.1 2 (by decide)) ▸ h2t, (hEq.1 2 (by decide)) ▸ h2pc⟩

theorem ecdh3FinalizeRank_eq012 {s₁ s₂ : BioSystem} (hEq : StateEq012 s₁ s₂) :
    ecdh3FinalizeRank s₁ = ecdh3FinalizeRank s₂ := by
  unfold ecdh3FinalizeRank
  rw [hEq.1 0 (by decide)]

theorem ecdh3Finalized_of_rank_zero {s : BioSystem} (hI : Ecdh3FinalizeInv012 s)
    (hz : ecdh3FinalizeRank s = 0) : Ecdh3Finalized s := by
  rcases hI with ⟨_, _, _, him, _, h0pc, _, h1t, h1pc, _, h2t, h2pc⟩
  have htr0 : (s.cores.get 0).trapped = true := by
    unfold ecdh3FinalizeRank at hz
    cases ht : (s.cores.get 0).trapped
    · simp [ht] at hz
    · rfl
  exact ⟨him, htr0, h0pc, ⟨h1pc, h1t, h2pc, h2t⟩⟩

private theorem hostPushFifoWords_stateEq3 (bio : BioSystem) (fid : FifoId) (hf : fid ≠ 3)
    (ws : List (BitVec 32)) :
    StateEq3 bio (hostPushFifoWords bio fid ws) ∧
    (hostPushFifoWords bio fid ws).cores = bio.cores ∧
    (hostPushFifoWords bio fid ws).coreEnabled = bio.coreEnabled ∧
    (hostPushFifoWords bio fid ws).shared.imems = bio.shared.imems ∧
    (hostPushFifoWords bio fid ws).shared.fifoEvents = bio.shared.fifoEvents := by
  induction ws generalizing bio with
  | nil => exact ⟨.refl bio, rfl, rfl, rfl, rfl⟩
  | cons w rest ih =>
    have h1 : StateEq3 bio (hostPushFifo bio fid w) := by
      refine ⟨rfl, rfl, rfl, ?_, rfl, rfl⟩
      simp only [hostPushFifo, applyHostAction]
      exact (Vec4.get_set_of_ne bio.shared.fifos hf _).symm
    obtain ⟨h3, hc, he, hi, hfe⟩ := ih (hostPushFifo bio fid w)
    exact ⟨h1.trans h3, hc, he, hi, hfe⟩

/-- Feeding any secret ECDH input `(k, Px, Py)` via `feedP256Ecdh3Inputs` onto FIFOs `0, 1, 2`
leaves Core `3` bit-for-bit untouched (`StateEq3`) and preserves `Ecdh3FinalizeInv012`,
`fifoEvents`, `cores`, `coreEnabled`, and `imems`. -/
theorem feedP256Ecdh3Inputs_preserves_3plus1 (inp : P256Ecdh3Input) (bio : BioSystem) :
    let s := feedP256Ecdh3Inputs inp bio
    StateEq3 bio s ∧
    s.cores = bio.cores ∧ s.coreEnabled = bio.coreEnabled ∧
    s.shared.imems = bio.shared.imems ∧ s.shared.fifoEvents = bio.shared.fifoEvents ∧
    (Ecdh3FinalizeInv012 bio → Ecdh3FinalizeInv012 s) := by
  obtain ⟨h30, hc0, he0, hi0, hfe0⟩ :=
    hostPushFifoWords_stateEq3 bio ⟨0, by decide⟩ (by decide) inp.1
  obtain ⟨h31, hc1, he1, hi1, hfe1⟩ :=
    hostPushFifoWords_stateEq3 _ ⟨1, by decide⟩ (by decide) inp.2.1
  obtain ⟨h32, hc2, he2, hi2, hfe2⟩ :=
    hostPushFifoWords_stateEq3 _ ⟨2, by decide⟩ (by decide) inp.2.2
  have hc : (feedP256Ecdh3Inputs inp bio).cores = bio.cores := hc2.trans (hc1.trans hc0)
  have he : (feedP256Ecdh3Inputs inp bio).coreEnabled = bio.coreEnabled :=
    he2.trans (he1.trans he0)
  have hi : (feedP256Ecdh3Inputs inp bio).shared.imems = bio.shared.imems :=
    hi2.trans (hi1.trans hi0)
  have hfe : (feedP256Ecdh3Inputs inp bio).shared.fifoEvents = bio.shared.fifoEvents :=
    hfe2.trans (hfe1.trans hfe0)
  refine ⟨h30.trans (h31.trans h32), hc, he, hi, hfe, fun hI => ?_⟩
  unfold Ecdh3FinalizeInv012 at hI ⊢
  rw [hc, he, hi]
  exact hI

private noncomputable def checkEcdhParkConfinedHw (hws : List (BitVec 16)) (k : Nat) : Bool :=
  if hk : k + 1 < hws.length then
    match bioDecode (hws[k]'(by omega)) (hws[k + 1]'hk ++ hws[k]'(by omega)) with
    | some d =>
      (bioFifoRdMask d == 0#4) && !bioEventRd d && !bioQuantaRd d &&
      decide (d.raddr1 ≠ .x19) && decide (d.raddr1 ≠ .x21) &&
      decide (d.raddr2 ≠ .x19) && decide (d.raddr2 ≠ .x21) &&
      (match d.rd with
       | none => true
       | some rd => decide (rd ≠ .x16) && decide (rd ≠ .x17) && decide (rd ≠ .x18) &&
           decide (rd ≠ .x19) && decide (rd ≠ .x20) && decide (rd ≠ .x21) &&
           decide (rd ≠ .x22) && decide (rd ≠ .x23) && decide (rd ≠ .x24) &&
           decide (rd ≠ .x25))
    | none => false
  else false

private theorem ecdh3_finalize_hw_certs :
    checkEcdhDecodeNoneHw (wordsToHalfwords ecdhC0ImemWords) 1709 = true ∧
    checkEcdhDecodeHw (wordsToHalfwords ecdhC1ImemWords) 1726 2 (.JAL .x0 (.int64 0)) = true ∧
    checkEcdhParkConfinedHw (wordsToHalfwords ecdhC1ImemWords) 1726 = true ∧
    checkEcdhDecodeHw (wordsToHalfwords ecdhC2ImemWords) 1623 2 (.JAL .x0 (.int64 0)) = true ∧
    checkEcdhParkConfinedHw (wordsToHalfwords ecdhC2ImemWords) 1623 = true := by
  decide +kernel

private theorem core012_park_confined_and_stepped {cid : CoreId} {c : BioCoreState}
    {sh : BioSharedState} {env : BioCoreEnv} {img : BioCryptoImage} {k : Nat}
    (hfit : (imemWordsOfImage img).length ≤ 1024)
    (hload : ImemMatchesImage (sh.imems.get cid) img)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hpc : c.pc = BitVec.ofNat 32 (2 * k))
    (hl0 : isLocalRamAddr (c.pc &&& ~~~1#32) = true)
    (hl2 : isLocalRamAddr ((c.pc &&& ~~~1#32) + 2#32) = true)
    (hchk : checkEcdhDecodeHw (wordsToHalfwords (imemWordsOfImage img)) k 2
      (.JAL .x0 (.int64 0)) = true)
    (hcf : checkEcdhParkConfinedHw (wordsToHalfwords (imemWordsOfImage img)) k = true)
    (hnt' : (stepCore cid c sh env).1.trapped = false) :
    Core012ConfinedAt cid c sh ∧ (stepCore cid c sh env).2.2 = .stepped := by
  obtain ⟨d, hdec, _, hop, _⟩ := bioDecode_at_of_checkEcdhHw hfit hload hchk
  unfold checkEcdhParkConfinedHw at hcf
  split at hcf
  · rename_i hk
    have hk2 : k + 1 < 2 * (imemWordsOfImage img).length := by
      rwa [wordsToHalfwords_length] at hk
    cases hbd : bioDecode ((wordsToHalfwords (imemWordsOfImage img))[k]'(by omega))
      ((wordsToHalfwords (imemWordsOfImage img))[k + 1]'hk ++
        (wordsToHalfwords (imemWordsOfImage img))[k]'(by omega)) with
    | none =>
      rw [hbd] at hcf
      cases hcf
    | some d' =>
      rw [hbd] at hcf
      have hdec' : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
          (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = some d := by
        simpa [hpc] using hdec
      have hdeq : d' = d := by
        have hev : BitVec.ofNat 32 (2 * k) &&& ~~~1#32 = BitVec.ofNat 32 (2 * k) := by
          apply BitVec.eq_of_getLsbD_eq
          intro i hi
          simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_ofNat]
          cases i with
          | zero => simp [Nat.testBit_zero]
          | succ j => simp [hi, Nat.testBit_succ]
        have h1 : bioDecode (bioFetchHalf cid sh (BitVec.ofNat 32 (2 * k) &&& ~~~1#32))
            (bioFetchWord32 cid sh (BitVec.ofNat 32 (2 * k) &&& ~~~1#32)) = some d' := by
          rw [hev, bioFetchHalf_of_imemMatches hfit hload (by omega),
            bioFetchWord32_of_imemMatches hfit hload hk2, hbd]
        exact Option.some.inj (h1.symm.trans hdec)
      subst d'
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, beq_iff_eq] at hcf
      rcases hcf with ⟨⟨⟨⟨⟨⟨⟨hfm, hev⟩, hq⟩, hr19⟩, hr21⟩, h2r19⟩, h2r21⟩, hrdOk⟩
      have hrb : checkReadBlock c sh env d = none := by
        unfold checkReadBlock
        rw [hq, hfm, show firstEmptyFifo sh 0#4 = none from rfl, hev]
        rfl
      have hmem : ∀ e, bioStepMemAddr? cid c sh e = none := fun e => by
        unfold bioStepMemAddr?
        simp only [hnt, Bool.false_eq_true, ↓reduceIte, hnp, hdec']
        cases checkReadBlock c sh e d with
        | some _ => rfl
        | none => simp [hop]
      refine ⟨?_, ?_⟩
      · unfold Core012ConfinedAt
        simp only [hnt, Bool.false_eq_true, ↓reduceIte, hnp, hdec']
        refine ⟨hl0, hl2, ?_, hr19, h2r19, hr21, h2r21, fun rd hrd => ?_, fun clk a ha => ?_⟩
        · rw [hfm]
          rfl
        · rw [hrd] at hrdOk
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hrdOk
          rcases hrdOk with ⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, h19⟩, _⟩, h21⟩, h22⟩, h23⟩, h24⟩, h25⟩
          exact ⟨h19, h21, h22, h23, h24, h25⟩
        · rw [hmem] at ha
          cases ha
      · unfold stepCore at hnt' ⊢
        simp only [hnt, Bool.false_eq_true, ↓reduceIte, hnp, hdec', hrb] at hnt' ⊢
        cases hdp : execBioDatapath cid (popMaskedFifos sh (bioFifoRdMask d))
            (buildKrakenEvalRegs cid c sh env d) (c.pc &&& ~~~1#32) d with
        | none =>
          rw [hdp] at hnt'
          simp at hnt'
        | some res =>
          rcases res with ⟨_, wb?, shM⟩
          cases hrd : d.rd with
          | none => rfl
          | some rd =>
            cases wb? with
            | none => rfl
            | some _ =>
              rw [hrd] at hrdOk
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hrdOk
              rcases hrdOk with ⟨⟨⟨⟨⟨⟨⟨⟨⟨h16, h17⟩, h18⟩, h19⟩, h20⟩, _⟩, _⟩, _⟩, _⟩, _⟩
              have hwb : checkWriteBlock shM env rd = none := by
                cases rd <;> first | rfl | exact absurd rfl h16 | exact absurd rfl h17 |
                  exact absurd rfl h18 | exact absurd rfl h19 | exact absurd rfl h20
              simp [hwb]
  · cases hcf

private theorem ecdh3Finalize_parked_step {s : BioSystem} {cid : CoreId} {img : BioCryptoImage}
    {k : Nat} (clk : BitVec 30) (hI : Ecdh3FinalizeInv012 s)
    (hc0 : cid ≠ 0) (hen : s.coreEnabled.get cid = true)
    (hfit : (imemWordsOfImage img).length ≤ 1024)
    (hload : ImemMatchesImage (s.shared.imems.get cid) img)
    (hnt : (s.cores.get cid).trapped = false) (hnp : (s.cores.get cid).pendingWb = none)
    (hpc : (s.cores.get cid).pc = BitVec.ofNat 32 (2 * k))
    (hl0 : isLocalRamAddr ((s.cores.get cid).pc &&& ~~~1#32) = true)
    (hl2 : isLocalRamAddr (((s.cores.get cid).pc &&& ~~~1#32) + 2#32) = true)
    (hchk : checkEcdhDecodeHw (wordsToHalfwords (imemWordsOfImage img)) k 2
      (.JAL .x0 (.int64 0)) = true)
    (hcf : checkEcdhParkConfinedHw (wordsToHalfwords (imemWordsOfImage img)) k = true)
    (hIo : CoreIoExec cid (s.cores.get cid) s.shared [clk]
      (s.cores.get cid) s.shared [] [(s.cores.get cid).pc]) :
    Core012ConfinedAt cid (s.cores.get cid) s.shared ∧
    NoQuantumAccess cid (s.cores.get cid) s.shared ∧
    Ecdh3FinalizeInv012 (stepSystem s (.coreStep cid clk)).1 ∧
    StateEq3 s (stepSystem s (.coreStep cid clk)).1 ∧
    ecdh3FinalizeRank (stepSystem s (.coreStep cid clk)).1 ≤ ecdh3FinalizeRank s ∧
    (cid = 0 → (s.cores.get 0).trapped = false →
      ecdh3FinalizeRank (stepSystem s (.coreStep cid clk)).1 < ecdh3FinalizeRank s) ∧
    (stepSystem s (.coreStep cid clk)).2 =
      some (ecdh3FinalizeExpectedStatus cid (s.cores.get 0).trapped) ∧
    (((stepSystem s (.coreStep cid clk)).1.cores.get cid).trapped,
     ((stepSystem s (.coreStep cid clk)).1.cores.get cid).pc) =
      ecdh3FinalizeNextCtrl cid (s.cores.get cid).pc ∧
    (∀ o : CoreId, o ≠ cid → (stepSystem s (.coreStep cid clk)).1.cores.get o = s.cores.get o) := by
  let env : BioCoreEnv := { clkCount := clk }
  have hRun : (stepCore cid (s.cores.get cid) s.shared env).1 = s.cores.get cid ∧
      (stepCore cid (s.cores.get cid) s.shared env).2.1 = s.shared := by
    have hr := hIo.run_eq
    simp only [nonQuantumEnvs, List.map_cons, List.map_nil, bioCoreSteps] at hr
    exact Prod.mk.inj hr
  have hNoQ : NoQuantumAccess cid (s.cores.get cid) s.shared := by
    simpa [nonQuantumEnvs, bioCoreSteps] using (hIo.prefix_safe 0 (by simp)).2.1
  obtain ⟨hConf, hSt⟩ := core012_park_confined_and_stepped (env := env) hfit hload hnt hnp hpc
    hl0 hl2 hchk hcf (hRun.1.symm ▸ hnt)
  have hsys : (stepSystem s (.coreStep cid clk)).1 = s := by
    unfold stepSystem
    simp only [hen, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    change { s with
      cores := s.cores.set cid (stepCore cid (s.cores.get cid) s.shared env).1
      shared := (stepCore cid (s.cores.get cid) s.shared env).2.1 } = s
    rw [hRun.1, hRun.2]
    rcases s with ⟨cs, _, _, _⟩
    cases cs
    rcases ecdh3_coreId_four_cases cid with rfl | rfl | rfl | rfl <;> rfl
  refine ⟨hConf, hNoQ, hsys.symm ▸ hI, hsys.symm ▸ .refl s, hsys.symm ▸ Nat.le_refl _,
    fun h => absurd h hc0, ?_, ?_, fun _ _ => by rw [hsys]⟩
  · unfold stepSystem
    simp only [hen, Bool.not_true, Bool.false_eq_true, ↓reduceIte, ecdh3FinalizeExpectedStatus, hc0]
    change some (stepCore cid (s.cores.get cid) s.shared env).2.2 = some .stepped
    rw [hSt]
  · rw [hsys]
    simp [ecdh3FinalizeNextCtrl, hc0, hnt]

/-- **Single-Step `Ecdh3FinalizeInv012` Master Lemma (`ecdh3Finalize_step_core012`):**
For ANY Core `cid ∈ {0, 1, 2}` and ANY `clk : BitVec 30` from `Ecdh3FinalizeInv012 s`:
discharges `Core012ConfinedAt`, `NoQuantumAccess`, `Ecdh3FinalizeInv012 s'`, `StateEq3 s s'`,
monotone + strict rank drop, exact `StepStatus`, exact next `(trapped, pc)`, and framing of all
other cores. -/
theorem ecdh3Finalize_step_core012 {s : BioSystem} {cid : CoreId} (hc3 : cid ≠ 3)
    (clk : BitVec 30) (hI : Ecdh3FinalizeInv012 s) :
    Core012ConfinedAt cid (s.cores.get cid) s.shared ∧
    NoQuantumAccess cid (s.cores.get cid) s.shared ∧
    Ecdh3FinalizeInv012 (stepSystem s (.coreStep cid clk)).1 ∧
    StateEq3 s (stepSystem s (.coreStep cid clk)).1 ∧
    ecdh3FinalizeRank (stepSystem s (.coreStep cid clk)).1 ≤ ecdh3FinalizeRank s ∧
    (cid = 0 → (s.cores.get 0).trapped = false →
      ecdh3FinalizeRank (stepSystem s (.coreStep cid clk)).1 < ecdh3FinalizeRank s) ∧
    (stepSystem s (.coreStep cid clk)).2 =
      some (ecdh3FinalizeExpectedStatus cid (s.cores.get 0).trapped) ∧
    (((stepSystem s (.coreStep cid clk)).1.cores.get cid).trapped,
     ((stepSystem s (.coreStep cid clk)).1.cores.get cid).pc) =
      ecdh3FinalizeNextCtrl cid (s.cores.get cid).pc ∧
    (∀ o : CoreId, o ≠ cid → (stepSystem s (.coreStep cid clk)).1.cores.get o = s.cores.get o) := by
  have hIOrig := hI
  rcases hI with ⟨he0, he1, he2, him, h0p, h0pc, h1p, h1t, h1pc, h2p, h2t, h2pc⟩
  let env : BioCoreEnv := { clkCount := clk }
  have ⟨hd0, hd1, hcf1, hd2, hcf2⟩ := ecdh3_finalize_hw_certs
  rcases ecdh3_coreId_four_cases cid with rfl | rfl | rfl | rfl
  · cases ht0 : (s.cores.get 0).trapped with
    | true =>
      have hstep : stepCore 0 (s.cores.get 0) s.shared env =
          (s.cores.get 0, s.shared, .blocked .trapped) := by simp [stepCore, ht0]
      have hsys : (stepSystem s (.coreStep 0 clk)).1 = s := by
        unfold stepSystem
        simp only [he0, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        change { s with
          cores := s.cores.set 0 (stepCore 0 (s.cores.get 0) s.shared env).1
          shared := (stepCore 0 (s.cores.get 0) s.shared env).2.1 } = s
        rw [hstep]
        rcases s with ⟨cs, _, _, _⟩
        cases cs
        rfl
      refine ⟨by simp [Core012ConfinedAt, ht0],
        by simp [NoQuantumAccess, isWaitingQuantum, stepCore, ht0],
        hsys.symm ▸ hIOrig, hsys.symm ▸ .refl s,
        hsys.symm ▸ Nat.le_refl _, fun _ h => Bool.noConfusion h, ?_, ?_, fun _ _ => by rw [hsys]⟩
      · unfold stepSystem
        simp only [he0, Bool.not_true, Bool.false_eq_true, ↓reduceIte, ecdh3FinalizeExpectedStatus]
        change some (stepCore 0 (s.cores.get 0) s.shared env).2.2 = _
        simp [hstep]
      · rw [hsys]
        simp [ecdh3FinalizeNextCtrl, ht0, h0pc]
    | false =>
      have hdecNone : bioDecode (bioFetchHalf 0 s.shared ((s.cores.get 0).pc &&& ~~~1#32))
          (bioFetchWord32 0 s.shared ((s.cores.get 0).pc &&& ~~~1#32)) = none := by
        simpa [h0pc] using bioDecode_none_of_checkEcdhNoneHw ecdhC0_imem_fit him.1 hd0
      let sc0 := s.cores.get 0
      have hstep : stepCore 0 sc0 s.shared env =
          ({ sc0 with trapped := true }, s.shared, .trapped) := by
        unfold stepCore
        simp only [sc0, ht0, Bool.false_eq_true, ↓reduceIte, h0p, hdecNone]
      have hsys : (stepSystem s (.coreStep 0 clk)).1 =
          { s with cores := s.cores.set 0 { sc0 with trapped := true } } := by
        unfold stepSystem
        simp only [he0, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        change { s with
          cores := s.cores.set 0 (stepCore 0 sc0 s.shared env).1
          shared := (stepCore 0 sc0 s.shared env).2.1 } = _
        rw [hstep]
      have hconf0 : Core012ConfinedAt 0 (s.cores.get 0) s.shared := by
        unfold Core012ConfinedAt
        simp only [ht0, Bool.false_eq_true, ↓reduceIte, h0p, hdecNone]
        exact ⟨h0pc.symm ▸ by decide, h0pc.symm ▸ by decide, trivial⟩
      refine ⟨hconf0,
        by
          unfold NoQuantumAccess isWaitingQuantum stepCore
          simp only [ht0, Bool.false_eq_true, ↓reduceIte, h0p, hdecNone],
        ?_, ?_, ?_, fun _ _ => ?_, ?_, ?_, fun o ho => by rw [hsys, Vec4.get_set_of_ne _ ho.symm]⟩
      · rw [hsys]
        exact ⟨he0, he1, he2, him, by simp [sc0, Vec4.get_set_same, h0p],
          by simp [sc0, Vec4.get_set_same, h0pc], by simp [Vec4.get_set_of_ne, h1p],
          by simp [Vec4.get_set_of_ne, h1t], by simp [Vec4.get_set_of_ne, h1pc],
          by simp [Vec4.get_set_of_ne, h2p], by simp [Vec4.get_set_of_ne, h2t],
          by simp [Vec4.get_set_of_ne, h2pc]⟩
      · rw [hsys]
        exact ⟨by simp [Vec4.get_set_of_ne], rfl, rfl, rfl, rfl, rfl⟩
      · rw [hsys]
        unfold ecdh3FinalizeRank
        simp [Vec4.get_set_same, ht0]
      · rw [hsys]
        unfold ecdh3FinalizeRank
        simp [Vec4.get_set_same, ht0]
      · unfold stepSystem
        simp only [he0, Bool.not_true, Bool.false_eq_true, ↓reduceIte, ecdh3FinalizeExpectedStatus]
        change some (stepCore 0 sc0 s.shared env).2.2 = _
        simp [hstep]
      · rw [hsys]
        simp [sc0, Vec4.get_set_same, ecdh3FinalizeNextCtrl, h0pc]
  · exact ecdh3Finalize_parked_step clk hIOrig (by decide) he1 ecdhC1_imem_fit him.2.1 h1t h1p
      h1pc (h1pc.symm ▸ by decide) (h1pc.symm ▸ by decide) hd1 hcf1
      (h1pc.symm ▸ ecdhC1_done_parked_loop [clk] him.2.1 h1t h1p h1pc)
  · exact ecdh3Finalize_parked_step clk hIOrig (by decide) he2 ecdhC2_imem_fit him.2.2 h2t h2p
      h2pc (h2pc.symm ▸ by decide) (h2pc.symm ▸ by decide) hd2 hcf2
      (h2pc.symm ▸ ecdhC2_done_parked_loop [clk] him.2.2 h2t h2p h2pc)
  · exact absurd rfl hc3

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh3Bio
