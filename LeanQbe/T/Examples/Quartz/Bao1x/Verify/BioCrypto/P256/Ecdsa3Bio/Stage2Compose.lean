/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa3Bio.Stage2Startup
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.Theorems

/-!
# Stage 2 Finalize Invariant, Universal Obs-CT & Pure 3-Core `CoreFair` Liveness
(`P256.Ecdsa3Bio.Stage2Compose`)

Re-exports `Stage2Startup` and proves the 3-core finalize/shutdown invariant
`Ecdsa3FinalizeInv012` on the linked `p256_3core_c{0,1,2}` binaries (`C0` halt trap `0x0a3c`,
`C1` parked `0x0a60`, `C2` `ev4=16` signal `0x099c..0x099e` → parked `0x09a0`), discharging:
1. `ecdsa3Finalize_step_core012`: `Core012ConfinedAt`, `NoQuantumAccess`, `StateEq3`, exact rank
   monotone/strict descent, exact `bioCoreObs`, and exact next `(trapped, pc)`.
2. `ecdsa3Finalize_coreFair_terminates`: pure 3-core `ActiveCoresFair evs 7#4 → LeadsTo
   Ecdsa3Finalized ∧ Safely cryptoEnvStepTrans`.
3. `ecdsa3Finalize_universal_obs_ct`: universal-schedule full `(pc, memAddr?, status)`
   `bioObsTrace` + `corePcTrace` constant-time noninterference across all 4 cores.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa3Bio

open Kraken
open Kraken.RISCV
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency

@[expose] public section

private theorem ecdsa3_coreId_four_cases (c : CoreId) :
    c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 := by
  rcases c with ⟨n, hn⟩
  match n, hn with
  | 0, _ => exact .inl rfl
  | 1, _ => exact .inr (.inl rfl)
  | 2, _ => exact .inr (.inr (.inl rfl))
  | 3, _ => exact .inr (.inr (.inr rfl))

/-- Exact 3-core completion/shutdown invariant on the linked `p256_3core_c{0,1,2}` binaries
(Core 3 unconstrained!):
- Core 0: at architectural halt trap `0x0a3c` (`trapped = false ∨ trapped = true`),
- Core 1: parked at `.Lc1_done = 0x0a60` (`trapped = false`),
- Core 2: `0x099c` (`li a3, 16`) → `0x099e` (`mv x28, a3`, signals `ev4=16`) →
  `0x09a0` (`.Lc2_done` parked loop, `(eventBits &&& 16#24) = 16#24`). -/
def Ecdsa3FinalizeInv012 (s : BioSystem) : Prop :=
  s.coreEnabled.get 0 = true ∧ s.coreEnabled.get 1 = true ∧ s.coreEnabled.get 2 = true ∧
  P256Ecdsa3ImemsLoaded s.shared.imems ∧
  (s.cores.get 0).pendingWb = none ∧ (s.cores.get 0).pc = 0x0a3c#32 ∧
  (s.cores.get 1).pendingWb = none ∧ (s.cores.get 1).trapped = false ∧
    (s.cores.get 1).pc = 0x0a60#32 ∧
  (s.cores.get 2).pendingWb = none ∧ (s.cores.get 2).trapped = false ∧
  ((s.cores.get 2).pc = 0x099c#32 ∨
   ((s.cores.get 2).pc = 0x099e#32 ∧ (s.cores.get 2).regs.get .x13 = 16#32) ∨
   ((s.cores.get 2).pc = 0x09a0#32 ∧ (s.shared.eventBits &&& 16#24) = 16#24))

/-- Finalized 3-core completion state: C0 cleanly halted at `0x0a3c`, C1 & C2 parked at
`.Lc1_done` / `.Lc2_done`, and host completion event `ev4 = 16#24` asserted! -/
def Ecdsa3Finalized (s : BioSystem) : Prop :=
  P256Ecdsa3ImemsLoaded s.shared.imems ∧
  (s.cores.get 0).trapped = true ∧ (s.cores.get 0).pc = 0x0a3c#32 ∧
  P256C12Parked s ∧
  (s.shared.eventBits &&& 16#24) = 16#24

/-- Exact countdown rank for `Ecdsa3FinalizeInv012` (`≤ 3`, `= 0 → Ecdsa3Finalized`). -/
def ecdsa3FinalizeRank (s : BioSystem) : Nat :=
  (if (s.cores.get 0).trapped then 0 else 1) +
  (if (s.cores.get 2).pc = 0x099c#32 then 2
   else if (s.cores.get 2).pc = 0x099e#32 then 1
   else 0)

/-- Secret-independent single-step `(pc, memAddr?, status)` observation for
`Ecdsa3FinalizeInv012`. -/
def ecdsa3FinalizeExpectedObs (cid : CoreId) (tr : Bool) (pc : BitVec 32) : BioObsEvent :=
  if cid = 0 then
    if tr then { pc := pc, memAddr? := none, status := .blocked .trapped }
    else { pc := pc, memAddr? := none, status := .trapped }
  else { pc := pc, memAddr? := none, status := .stepped }

/-- Secret-independent next `(trapped, pc)` control state for `Ecdsa3FinalizeInv012`. -/
def ecdsa3FinalizeNextCtrl (cid : CoreId) (_tr : Bool) (pc : BitVec 32) : Bool × BitVec 32 :=
  if cid = 0 then (true, pc)
  else if cid = 1 then (false, 0x0a60#32)
  else if pc = 0x099c#32 then (false, 0x099e#32)
  else (false, 0x09a0#32)

/-- Matching control state across Cores `0..2` for `Ecdsa3FinalizeInv012`. -/
def Ecdsa3FinalizeCtrlEq (s₁ s₂ : BioSystem) : Prop :=
  ∀ c : CoreId, c ≠ 3 →
    (s₁.cores.get c).trapped = (s₂.cores.get c).trapped ∧
    (s₁.cores.get c).pc = (s₂.cores.get c).pc

theorem ecdsa3FinalizeInv012_eq012 {s₁ s₂ : BioSystem} (hEq : StateEq012 s₁ s₂)
    (hI : Ecdsa3FinalizeInv012 s₁) : Ecdsa3FinalizeInv012 s₂ := by
  rcases hI with ⟨he0, he1, he2, him, h0p, h0pc, h1p, h1t, h1pc, h2p, h2t, h2c⟩
  refine ⟨(hEq.2.1 0 (by decide)).symm.trans he0,
    (hEq.2.1 1 (by decide)).symm.trans he1,
    (hEq.2.1 2 (by decide)).symm.trans he2,
    ⟨(hEq.2.2.1 0 (by decide)) ▸ him.1, (hEq.2.2.1 1 (by decide)) ▸ him.2.1,
     (hEq.2.2.1 2 (by decide)) ▸ him.2.2⟩,
    (hEq.1 0 (by decide)) ▸ h0p, (hEq.1 0 (by decide)) ▸ h0pc,
    (hEq.1 1 (by decide)) ▸ h1p, (hEq.1 1 (by decide)) ▸ h1t, (hEq.1 1 (by decide)) ▸ h1pc,
    (hEq.1 2 (by decide)) ▸ h2p, (hEq.1 2 (by decide)) ▸ h2t, ?_⟩
  rw [← hEq.1 2 (by decide), ← hEq.2.2.2.2.1]
  exact h2c

theorem ecdsa3FinalizeRank_eq012 {s₁ s₂ : BioSystem} (hEq : StateEq012 s₁ s₂) :
    ecdsa3FinalizeRank s₁ = ecdsa3FinalizeRank s₂ := by
  unfold ecdsa3FinalizeRank
  rw [hEq.1 0 (by decide), hEq.1 2 (by decide)]

theorem ecdsa3Finalized_of_rank_zero {s : BioSystem} (hI : Ecdsa3FinalizeInv012 s)
    (hz : ecdsa3FinalizeRank s = 0) : Ecdsa3Finalized s := by
  rcases hI with ⟨_, _, _, him, _, h0pc, _, h1t, h1pc, _, h2t, h2c⟩
  unfold ecdsa3FinalizeRank at hz
  have htr0 : (s.cores.get 0).trapped = true := by
    cases ht : (s.cores.get 0).trapped
    · simp [ht] at hz
    · rfl
  rcases h2c with h | ⟨h, _⟩ | ⟨h2pc, hev⟩
  · simp [htr0, h] at hz
  · simp [htr0, h] at hz
  · exact ⟨him, htr0, h0pc, ⟨h1pc, h1t, h2pc, h2t⟩, hev⟩

private theorem c1_park_hw_cert :
    checkBioDecodeHw (wordsToHalfwords c1ImemWords) 1328 2 (.JAL .x0 (.int64 0)) = true := by
  decide +kernel

private theorem c2_fin_hw_certs :
    let hws := wordsToHalfwords c2ImemWords
    checkBioDecodeHw hws 1230 2 (.ADDI .x13 .x0 (.int64 16)) = true ∧
    checkBioDecodeHw hws 1231 2 (.ADD .x28 .x0 .x13) = true ∧
    checkBioDecodeHw hws 1232 2 (.JAL .x0 (.int64 0)) = true := by
  decide +kernel

private def isNonMemOp : Operation → Prop
  | .LB _ _ | .LH _ _ | .LW _ _ | .LBU _ _ | .LHU _ _
  | .SB _ _ | .SH _ _ | .SW _ _ => False
  | _ => True

private theorem bioStepMemAddr_none_of_not_mem' {cid : CoreId} {c : BioCoreState}
    {sh : BioSharedState} {env : BioCoreEnv} {d : DecodedBioInstr}
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hdec : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = some d)
    (hnm : isNonMemOp d.instr.op) :
    bioStepMemAddr? cid c sh env = none := by
  unfold bioStepMemAddr?
  simp only [hnt, Bool.false_eq_true, ↓reduceIte, hnp, hdec]
  cases checkReadBlock c sh env d with
  | some _ => rfl
  | none => cases hop : d.instr.op <;> simp [hop, isNonMemOp] at hnm ⊢

private noncomputable def checkDecodedConfinedBool (hws : List (BitVec 16)) (k : Nat) : Bool :=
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
           decide (rd ≠ .x22) && decide (rd ≠ .x23) && decide (rd ≠ .x24) && decide (rd ≠ .x25))
    | none => false
  else false

private theorem c12_fin_confined_checks :
    checkDecodedConfinedBool (wordsToHalfwords c1ImemWords) 1328 = true ∧
    checkDecodedConfinedBool (wordsToHalfwords c2ImemWords) 1230 = true ∧
    checkDecodedConfinedBool (wordsToHalfwords c2ImemWords) 1231 = true ∧
    checkDecodedConfinedBool (wordsToHalfwords c2ImemWords) 1232 = true := by
  decide +kernel

private theorem core012_and_stepped_of_check {cid : CoreId} {c : BioCoreState}
    {sh : BioSharedState} {env : BioCoreEnv} {img : BioCryptoImage} {k sz : Nat} {op : Operation}
    (hfit : (imemWordsOfImage img).length ≤ 1024)
    (hload : ImemMatchesImage (sh.imems.get cid) img)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hpc : c.pc = BitVec.ofNat 32 (2 * k))
    (hl0 : isLocalRamAddr (c.pc &&& ~~~1#32) = true)
    (hl2 : isLocalRamAddr ((c.pc &&& ~~~1#32) + 2#32) = true)
    (hchk : checkBioDecodeHw (wordsToHalfwords (imemWordsOfImage img)) k sz op = true)
    (hcf : checkDecodedConfinedBool (wordsToHalfwords (imemWordsOfImage img)) k = true)
    (hnm : isNonMemOp op)
    (hnt' : (stepCore cid c sh env).1.trapped = false) :
    Core012ConfinedAt cid c sh ∧
    bioStepMemAddr? cid c sh env = none ∧
    (stepCore cid c sh env).2.2 = .stepped := by
  obtain ⟨d, hdec, _, hop, _⟩ := bioDecode_at_of_checkHw hfit hload hchk
  unfold checkDecodedConfinedBool at hcf
  split at hcf
  · rename_i hk
    have hk2 : k + 1 < 2 * (imemWordsOfImage img).length := by rwa [wordsToHalfwords_length] at hk
    cases hbd : bioDecode ((wordsToHalfwords (imemWordsOfImage img))[k]'(by omega))
      ((wordsToHalfwords (imemWordsOfImage img))[k + 1]'hk ++
        (wordsToHalfwords (imemWordsOfImage img))[k]'(by omega)) with
    | none =>
      rw [hbd] at hcf
      cases hcf
    | some d' =>
      rw [hbd] at hcf
      have hdeq : d' = d := Option.some.inj
        ((bioDecode_at_of_imemMatches hfit hload hk2 hbd).symm.trans hdec)
      subst d'
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, beq_iff_eq] at hcf
      rcases hcf with ⟨⟨⟨⟨⟨⟨⟨hfm, hev⟩, hq⟩, hr19⟩, hr21⟩, h2r19⟩, h2r21⟩, hrdOk⟩
      have hdec' : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
          (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = some d := by simpa [hpc] using hdec
      have hnmD : isNonMemOp d.instr.op := hop.symm ▸ hnm
      have hmem := bioStepMemAddr_none_of_not_mem' (env := env) hnt hnp hdec' hnmD
      have hrb : checkReadBlock c sh env d = none := by
        unfold checkReadBlock
        rw [hq, hfm, show firstEmptyFifo sh 0#4 = none from rfl, hev]
        rfl
      have hwb : ∀ shM rd, d.rd = some rd → checkWriteBlock shM env rd = none := by
        intro shM rd hrd
        have hlast := hrdOk
        rw [hrd] at hlast
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hlast
        rcases hlast with ⟨⟨⟨⟨⟨⟨⟨⟨⟨h16, h17⟩, h18⟩, h19⟩, h20⟩, _⟩, _⟩, _⟩, _⟩, _⟩
        cases rd <;> first | rfl | exact absurd rfl h16 | exact absurd rfl h17 |
          exact absurd rfl h18 | exact absurd rfl h19 | exact absurd rfl h20
      refine ⟨?_, hmem, ?_⟩
      · unfold Core012ConfinedAt
        simp only [hnt, Bool.false_eq_true, ↓reduceIte, hnp, hdec']
        refine ⟨hl0, hl2, by
            rw [hfm]
            rfl,
          hr19, h2r19, hr21, h2r21, fun rd hrd => ?_,
          fun clk a ha => by
            rw [bioStepMemAddr_none_of_not_mem' hnt hnp hdec' hnmD] at ha
            cases ha⟩
        have hlast := hrdOk
        rw [hrd] at hlast
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hlast
        rcases hlast with ⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, h19⟩, _⟩, h21⟩, h22⟩, h23⟩, h24⟩, h25⟩
        exact ⟨h19, h21, h22, h23, h24, h25⟩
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
            | some _ => simp [hwb shM rd hrd]
  · cases hcf

/-- **Single-Step `Ecdsa3FinalizeInv012` Master Lemma (`ecdsa3Finalize_step_core012`):**
For ANY Core `cid ∈ {0, 1, 2}` and ANY `clk : BitVec 30` from `Ecdsa3FinalizeInv012 s`:
discharges `Core012ConfinedAt`, `NoQuantumAccess`, `Ecdsa3FinalizeInv012 s'`, `StateEq3 s s'`,
monotone + strict rank drop, exact `bioCoreObs`, and exact next `(trapped, pc)`. -/
theorem ecdsa3Finalize_step_core012 {s : BioSystem} {cid : CoreId} (hc3 : cid ≠ 3)
    (clk : BitVec 30) (hI : Ecdsa3FinalizeInv012 s) :
    let s' := (stepSystem s (.coreStep cid clk)).1
    Core012ConfinedAt cid (s.cores.get cid) s.shared ∧
    NoQuantumAccess cid (s.cores.get cid) s.shared ∧
    Ecdsa3FinalizeInv012 s' ∧
    StateEq3 s s' ∧
    ecdsa3FinalizeRank s' ≤ ecdsa3FinalizeRank s ∧
    (cid = 0 → (s.cores.get 0).trapped = false → ecdsa3FinalizeRank s' < ecdsa3FinalizeRank s) ∧
    (cid = 2 → (s.cores.get 2).pc ≠ 0x09a0#32 → ecdsa3FinalizeRank s' < ecdsa3FinalizeRank s) ∧
    bioCoreObs cid s clk =
      ecdsa3FinalizeExpectedObs cid (s.cores.get cid).trapped (s.cores.get cid).pc ∧
    ((s'.cores.get cid).trapped, (s'.cores.get cid).pc) =
      ecdsa3FinalizeNextCtrl cid (s.cores.get cid).trapped (s.cores.get cid).pc ∧
    (∀ o : CoreId, o ≠ cid → s'.cores.get o = s.cores.get o) := by
  have hIOrig := hI
  rcases hI with ⟨he0, he1, he2, him, h0p, h0pc, h1p, h1t, h1pc, h2p, h2t, h2c⟩
  let env : BioCoreEnv := { clkCount := clk }
  have hfit1 := ecdsa3_all3_imem_fit.2.1
  have hfit2 := ecdsa3_all3_imem_fit.2.2
  have hStepUnpack : ∀ (c : CoreId) (c' : BioCoreState) (sh' : BioSharedState)
      {ops pcs}, CoreIoExec c (s.cores.get c) s.shared [clk] c' sh' ops pcs →
      (stepCore c (s.cores.get c) s.shared env).1 = c' ∧
      (stepCore c (s.cores.get c) s.shared env).2.1 = sh' := by
    intro c c' sh' _ _ hIo
    have hr := hIo.run_eq
    simp only [nonQuantumEnvs, List.map_cons, List.map_nil, bioCoreSteps] at hr
    exact Prod.mk.inj hr
  have hStayEq : ∀ (c : CoreId), s.coreEnabled.get c = true →
      (stepCore c (s.cores.get c) s.shared env).1 = s.cores.get c →
      (stepCore c (s.cores.get c) s.shared env).2.1 = s.shared →
      (stepSystem s (.coreStep c clk)).1 = s := by
    intro c hen h1 h2
    unfold stepSystem
    simp only [hen, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    change { s with
      cores := s.cores.set c (stepCore c (s.cores.get c) s.shared env).1
      shared := (stepCore c (s.cores.get c) s.shared env).2.1 } = s
    rw [h1, h2]
    rcases s with ⟨cs, _, _, _⟩
    cases cs
    rcases ecdsa3_coreId_four_cases c with rfl | rfl | rfl | rfl <;> rfl
  have hObsNe0 : ∀ (c : CoreId), c ≠ 0 → s.coreEnabled.get c = true →
      bioStepMemAddr? c (s.cores.get c) s.shared env = none →
      (stepCore c (s.cores.get c) s.shared env).2.2 = .stepped →
      bioCoreObs c s clk =
        ecdsa3FinalizeExpectedObs c (s.cores.get c).trapped (s.cores.get c).pc := by
    intro c hc0 hen hmem hst
    unfold bioCoreObs
    simp only [hen, Bool.not_true, Bool.false_eq_true, ↓reduceIte, ecdsa3FinalizeExpectedObs, hc0]
    change BioObsEvent.mk _ (bioStepMemAddr? c (s.cores.get c) s.shared env)
      (stepCore c (s.cores.get c) s.shared env).2.2 = _
    rw [hmem, hst]
  rcases ecdsa3_coreId_four_cases cid with rfl | rfl | rfl | rfl
  · cases ht0 : (s.cores.get 0).trapped with
    | true =>
      have hstep : stepCore 0 (s.cores.get 0) s.shared env =
          (s.cores.get 0, s.shared, .blocked .trapped) := by simp [stepCore, ht0]
      have hsys : (stepSystem s (.coreStep 0 clk)).1 = s :=
        hStayEq 0 he0 (by rw [hstep]) (by rw [hstep])
      refine ⟨by simp [Core012ConfinedAt, ht0],
        by simp [NoQuantumAccess, isWaitingQuantum, stepCore, ht0],
        by
          rw [hsys]
          exact hIOrig,
        by
          rw [hsys]
          exact .refl s,
        by
          rw [hsys]
          exact Nat.le_refl _,
        fun _ h => Bool.noConfusion h,
        fun h => absurd h (by decide), ?_,
        by
          rw [hsys]
          simp [ecdsa3FinalizeNextCtrl, ht0],
        fun _ _ => by rw [hsys]⟩
      unfold bioCoreObs bioStepMemAddr?
      simp only [he0, Bool.not_true, Bool.false_eq_true, ↓reduceIte, ht0,
        ecdsa3FinalizeExpectedObs]
      change BioObsEvent.mk _ none (stepCore 0 (s.cores.get 0) s.shared env).2.2 = _
      simp [hstep]
    | false =>
      have hload0 : C0ImemLoaded (s.shared.imems.get 0) :=
        (c0ImemLoaded_iff_imemMatches _).mpr him.1
      have ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
        _, _, _, _, _, _, _, _, _, _, hdTrap⟩ := c0_io_hw_certs
      have hdecNone : bioDecode (bioFetchHalf 0 s.shared ((s.cores.get 0).pc &&& ~~~1#32))
          (bioFetchWord32 0 s.shared ((s.cores.get 0).pc &&& ~~~1#32)) = none := by
        simpa [h0pc] using c0BioDecode_none_of_checkHw hload0 hdTrap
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
        ?_,
        by
          rw [hsys]
          exact ⟨by simp [Vec4.get_set_of_ne], rfl, rfl, rfl, rfl, rfl⟩,
        by
          rw [hsys]
          unfold ecdsa3FinalizeRank
          simp [Vec4.get_set_same, Vec4.get_set_of_ne, ht0],
        fun _ _ => by
          rw [hsys]
          unfold ecdsa3FinalizeRank
          simp [Vec4.get_set_same, Vec4.get_set_of_ne, ht0],
        fun h => absurd h (by decide), ?_,
        by
          rw [hsys]
          simp [sc0, Vec4.get_set_same, ecdsa3FinalizeNextCtrl],
        fun o ho => by rw [hsys, Vec4.get_set_of_ne _ ho.symm]⟩
      · rw [hsys]
        exact ⟨he0, he1, he2, him,
          by simp [Vec4.get_set_same, sc0, h0p], by simp [Vec4.get_set_same, sc0, h0pc],
          by simp [Vec4.get_set_of_ne, h1p], by simp [Vec4.get_set_of_ne, h1t],
          by simp [Vec4.get_set_of_ne, h1pc], by simp [Vec4.get_set_of_ne, h2p],
          by simp [Vec4.get_set_of_ne, h2t], by simpa [Vec4.get_set_of_ne] using h2c⟩
      · unfold bioCoreObs bioStepMemAddr?
        simp only [he0, Bool.not_true, Bool.false_eq_true, ↓reduceIte, ht0, h0p, hdecNone,
          ecdsa3FinalizeExpectedObs]
        change BioObsEvent.mk _ none (stepCore 0 sc0 s.shared env).2.2 = _
        simp [hstep]
  · have hIo := c1_done_parked_loop [clk] him.2.1 h1t h1p h1pc
    obtain ⟨hc1', hsh1'⟩ := hStepUnpack 1 _ _ hIo
    obtain ⟨hconf, hmem, hstEq⟩ := core012_and_stepped_of_check hfit1 him.2.1 h1t h1p h1pc
      (h1pc.symm ▸ by decide) (h1pc.symm ▸ by decide) c1_park_hw_cert c12_fin_confined_checks.1
      trivial (hc1'.symm ▸ h1t)
    have hsys : (stepSystem s (.coreStep 1 clk)).1 = s := hStayEq 1 he1 hc1' hsh1'
    exact ⟨hconf, (hIo.prefix_safe 0 (by simp)).2.1,
      by
        rw [hsys]
        exact hIOrig,
      by
        rw [hsys]
        exact .refl s,
      by
        rw [hsys]
        exact Nat.le_refl _,
      fun h => absurd h (by decide), fun h => absurd h (by decide),
      hObsNe0 1 (by decide) he1 hmem hstEq,
      by
        rw [hsys]
        simp [ecdsa3FinalizeNextCtrl, h1t, h1pc],
      fun _ _ => by rw [hsys]⟩
  · have ⟨hd30, hd31, hd32⟩ := c2_fin_hw_certs
    rcases h2c with hpc2 | ⟨hpc2, hx13⟩ | ⟨hpc2, hev4⟩
    · obtain ⟨d0, hdec0, hsz0, hop0, hwf0⟩ := bioDecode_at_of_checkHw hfit2 him.2.2 hd30
      have hIo := coreIoExec_addi_step (cid := 2) (c := s.cores.get 2) (sh := s.shared) clk h2t h2p
        (by simpa [hpc2] using hdec0) hwf0 hop0 (by decide) (by decide) (by decide)
      dsimp only at hIo
      rw [hpc2, hsz0, show (s.cores.get 2).regs.get .x0 = 0#32 from rfl, BitVec.zero_add,
        show ((0x099c#32 &&& ~~~1#32) + BitVec.ofNat 32 2) &&& ~~~1#32 = 0x099e#32 by decide] at hIo
      obtain ⟨hc2', hsh2'⟩ := hStepUnpack 2 _ _ hIo
      obtain ⟨hconf, hmem, hstEq⟩ := core012_and_stepped_of_check hfit2 him.2.2 h2t h2p hpc2
        (hpc2.symm ▸ by decide) (hpc2.symm ▸ by decide) hd30 c12_fin_confined_checks.2.1
        trivial (by
          rw [hc2']
          exact h2t)
      have hsys : (stepSystem s (.coreStep 2 clk)).1 =
          { s with cores := s.cores.set 2 (stepCore 2 (s.cores.get 2) s.shared env).1 } := by
        unfold stepSystem
        simp only [he2, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        change { s with
          cores := s.cores.set 2 (stepCore 2 (s.cores.get 2) s.shared env).1
          shared := (stepCore 2 (s.cores.get 2) s.shared env).2.1 } = _
        rw [hsh2']
      refine ⟨hconf, (hIo.prefix_safe 0 (by simp)).2.1, ?_,
        by
          rw [hsys]
          exact ⟨by simp [Vec4.get_set_of_ne], rfl, rfl, rfl, rfl, rfl⟩,
        by
          rw [hsys]
          unfold ecdsa3FinalizeRank
          simp [Vec4.get_set_of_ne, Vec4.get_set_same, hc2', hpc2],
        fun h => absurd h (by decide),
        fun _ _ => by
          rw [hsys]
          unfold ecdsa3FinalizeRank
          simp [Vec4.get_set_of_ne, Vec4.get_set_same, hc2', hpc2],
        hObsNe0 2 (by decide) he2 hmem hstEq,
        by
          rw [hsys]
          simp [Vec4.get_set_same, hc2', h2t, hpc2, ecdsa3FinalizeNextCtrl],
        fun o ho => by rw [hsys, Vec4.get_set_of_ne _ ho.symm]⟩
      rw [hsys]
      exact ⟨he0, he1, he2, him,
        by simp [Vec4.get_set_of_ne, h0p], by simp [Vec4.get_set_of_ne, h0pc],
        by simp [Vec4.get_set_of_ne, h1p], by simp [Vec4.get_set_of_ne, h1t],
        by simp [Vec4.get_set_of_ne, h1pc], by simp [Vec4.get_set_same, hc2', h2p],
        by simp [Vec4.get_set_same, hc2', h2t],
        .inr (.inl ⟨by simp [Vec4.get_set_same, hc2'], by
          simp only [Vec4.get_set_same, hc2']
          cases (s.cores.get 2).regs
          dsimp only [BioRegs.set, BioRegs.get]
          decide⟩)⟩
    · obtain ⟨d1, hdec1, hsz1, hop1, hwf1⟩ := bioDecode_at_of_checkHw hfit2 him.2.2 hd31
      have hIo := coreIoExec_cmv_evSet (cid := 2) (c := s.cores.get 2) (sh := s.shared) clk h2t h2p
        (by simpa [hpc2] using hdec1) hwf1 hop1 (by decide)
      dsimp only [readCoreScratchReg] at hIo
      rw [hpc2, hsz1, hx13,
        show ((0x099e#32 &&& ~~~1#32) + BitVec.ofNat 32 2) &&& ~~~1#32 = 0x09a0#32 by decide] at hIo
      obtain ⟨hc2', hsh2'⟩ := hStepUnpack 2 _ _ hIo
      obtain ⟨hconf, hmem, hstEq⟩ := core012_and_stepped_of_check hfit2 him.2.2 h2t h2p hpc2
        (hpc2.symm ▸ by decide) (hpc2.symm ▸ by decide) hd31 c12_fin_confined_checks.2.2.1
        trivial (by
          rw [hc2']
          exact h2t)
      have hsys : (stepSystem s (.coreStep 2 clk)).1 =
          { s with
            cores := s.cores.set 2 (stepCore 2 (s.cores.get 2) s.shared env).1
            shared := (stepCore 2 (s.cores.get 2) s.shared env).2.1 } := by
        unfold stepSystem
        simp only [he2, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        rfl
      have hevBit : ((s.shared.eventBits ||| (16#32 : BitVec 32).extractLsb' 0 24) &&& 16#24) =
          16#24 := by
        rw [show (16#32 : BitVec 32).extractLsb' 0 24 = 16#24 by decide]
        ext i hi
        simp only [BitVec.getElem_and, BitVec.getElem_or]
        cases (16#24 : BitVec 24)[i] <;> simp
      refine ⟨hconf, (hIo.prefix_safe 0 (by simp)).2.1, ?_,
        by
          rw [hsys, hsh2']
          exact ⟨by simp [Vec4.get_set_of_ne], rfl, rfl, rfl, rfl, rfl⟩,
        by
          rw [hsys]
          unfold ecdsa3FinalizeRank
          simp [Vec4.get_set_of_ne, Vec4.get_set_same, hc2', hpc2],
        fun h => absurd h (by decide),
        fun _ _ => by
          rw [hsys]
          unfold ecdsa3FinalizeRank
          simp [Vec4.get_set_of_ne, Vec4.get_set_same, hc2', hpc2],
        hObsNe0 2 (by decide) he2 hmem hstEq,
        by
          rw [hsys]
          simp [Vec4.get_set_same, hc2', h2t, hpc2, ecdsa3FinalizeNextCtrl],
        fun o ho => by rw [hsys, Vec4.get_set_of_ne _ ho.symm]⟩
      rw [hsys, hsh2']
      exact ⟨he0, he1, he2, him,
        by simp [Vec4.get_set_of_ne, h0p], by simp [Vec4.get_set_of_ne, h0pc],
        by simp [Vec4.get_set_of_ne, h1p], by simp [Vec4.get_set_of_ne, h1t],
        by simp [Vec4.get_set_of_ne, h1pc], by simp [Vec4.get_set_same, hc2', h2p],
        by simp [Vec4.get_set_same, hc2', h2t],
        .inr (.inr ⟨by simp [Vec4.get_set_same, hc2'], hevBit⟩)⟩
    · have hIo := c2_done_parked_loop [clk] him.2.2 h2t h2p hpc2
      obtain ⟨hc2', hsh2'⟩ := hStepUnpack 2 _ _ hIo
      obtain ⟨hconf, hmem, hstEq⟩ := core012_and_stepped_of_check hfit2 him.2.2 h2t h2p hpc2
        (hpc2.symm ▸ by decide) (hpc2.symm ▸ by decide) hd32 c12_fin_confined_checks.2.2.2
        trivial (hc2'.symm ▸ h2t)
      have hsys : (stepSystem s (.coreStep 2 clk)).1 = s := hStayEq 2 he2 hc2' hsh2'
      exact ⟨hconf, (hIo.prefix_safe 0 (by simp)).2.1,
        by
          rw [hsys]
          exact hIOrig,
        by
          rw [hsys]
          exact .refl s,
        by
          rw [hsys]
          exact Nat.le_refl _,
        fun h => absurd h (by decide), fun _ h => absurd hpc2 h,
        hObsNe0 2 (by decide) he2 hmem hstEq,
        by
          rw [hsys]
          simp [ecdsa3FinalizeNextCtrl, h2t, hpc2],
        fun _ _ => by rw [hsys]⟩
  · exact absurd rfl hc3

/-- **Pure 3-Core `ActiveCoresFair evs 7#4` Liveness & `Safely`:**
Under ANY infinite `IsCryptoEnvBioEvent` schedule `evs` with Core 3 disabled and Cores `0, 1, 2`
scheduled fairly (`ActiveCoresFair evs 7#4`), `Ecdsa3FinalizeInv012` guarantees `LeadsTo`
`Ecdsa3Finalized` and `Safely cryptoEnvStepTrans`. -/
theorem ecdsa3Finalize_coreFair_terminates (s0 : BioSystem) (tr : Nat → BioSystem)
    (evs : Nat → BioEvent)
    (hI0 : Ecdsa3FinalizeInv012 s0) (hDis3 : s0.coreEnabled.get 3 = false)
    (h0 : tr 0 = s0) (hEv : ∀ i, IsCryptoEnvBioEvent (evs i))
    (hStep : ∀ i, tr (i + 1) = (stepSystem (tr i) (evs i)).1)
    (hFair : ActiveCoresFair evs 7#4) :
    LeadsTo (fun _ => True) (fun i => Ecdsa3Finalized (tr i)) ∧
    Safely cryptoEnvStepTrans Ecdsa3Finalized s0 := by
  let Inv : BioSystem → Prop := fun s => Ecdsa3FinalizeInv012 s ∧ s.coreEnabled.get 3 = false
  have hPres : ∀ s ev, Inv s → IsCryptoEnvBioEvent ev →
      Inv (stepSystem s ev).1 ∧ ecdsa3FinalizeRank (stepSystem s ev).1 ≤ ecdsa3FinalizeRank s := by
    intro s ev ⟨hI, hd3⟩ hev
    cases ev with
    | coreStep cid clk =>
      by_cases hc3 : cid = 3
      · subst hc3
        rw [stepSystem_coreStep_disabled_eq s 3 clk hd3]
        exact ⟨⟨hI, hd3⟩, Nat.le_refl _⟩
      · have hs := ecdsa3Finalize_step_core012 hc3 clk hI
        exact ⟨⟨hs.2.2.1, hs.2.2.2.1.2.1.symm.trans hd3⟩, hs.2.2.2.2.1⟩
    | pinChange p =>
      have hEq : StateEq012 s (stepSystem s (.pinChange p)).1 := by simp [stepSystem, StateEq012]
      exact ⟨⟨ecdsa3FinalizeInv012_eq012 hEq hI, hd3⟩,
        by
          rw [ecdsa3FinalizeRank_eq012 hEq]
          exact Nat.le_refl _⟩
    | quantumTick m clks =>
      have hNoQ : ∀ c : CoreId, s.coreEnabled.get c = true →
          NoQuantumAccess c (s.cores.get c) s.shared := fun c hen => by
        by_cases hc3 : c = 3
        · subst hc3
          exact absurd (hd3.symm.trans hen) (by decide)
        · exact (ecdsa3Finalize_step_core012 hc3 0#30 hI).2.1
      have hv := stepSystem_quantumTick_viewEq s m clks hNoQ
      have hEq := stateEq012_of_viewEq hv
      exact ⟨⟨ecdsa3FinalizeInv012_eq012 hEq hI,
          by
            rw [← hv.2.1]
            exact hd3⟩,
        by
          rw [ecdsa3FinalizeRank_eq012 hEq]
          exact Nat.le_refl _⟩
    | host _ | dmaReqSet _ => exact False.elim hev
  have hFairDone : LeadsTo (fun _ => True) (fun i => Ecdsa3Finalized (tr i)) := by
    refine fair_terminates_of_coreFair_done (Inv := Inv) (rank := ecdsa3FinalizeRank)
      (EvOk := IsCryptoEnvBioEvent) (activeMask := 7#4) (h0 ▸ ⟨hI0, hDis3⟩) hEv hStep
      (fun s ev hI hE => (hPres s ev hI hE).1)
      (fun s ev hI hE => (hPres s ev hI hE).2) ?_ ?_ hFair
      (fun s hI hz => ecdsa3Finalized_of_rank_zero hI.1 hz)
    · intro s ⟨hI, _⟩ hpos
      by_cases ht0 : (s.cores.get 0).trapped = false
      · exact ⟨0, by decide, fun clk =>
          (ecdsa3Finalize_step_core012 (by decide) clk hI).2.2.2.2.2.1 rfl ht0⟩
      · by_cases hp2 : (s.cores.get 2).pc = 0x09a0#32
        · have ht0' : (s.cores.get 0).trapped = true := Bool.eq_true_of_ne_false ht0
          simp [ecdsa3FinalizeRank, ht0', hp2] at hpos
        · exact ⟨2, by decide, fun clk =>
            (ecdsa3Finalize_step_core012 (by decide) clk hI).2.2.2.2.2.2.1 rfl hp2⟩
    · intro s ev cid ⟨hI, hd3⟩ hev hDec hEq clk
      have hI' := (hPres s ev ⟨hI, hd3⟩ hev).1.1
      have hNoQ : ∀ c : CoreId, s.coreEnabled.get c = true →
          NoQuantumAccess c (s.cores.get c) s.shared := fun c hen => by
        by_cases hc3 : c = 3
        · subst hc3
          exact absurd (hd3.symm.trans hen) (by decide)
        · exact (ecdsa3Finalize_step_core012 hc3 0#30 hI).2.1
      rcases ecdsa3_coreId_four_cases cid with rfl | rfl | rfl | rfl
      · have hnt0 : (s.cores.get 0).trapped = false := by
          cases ht : (s.cores.get 0).trapped
          · rfl
          · have hlt := hDec clk
            have hstep : stepCore 0 (s.cores.get 0) s.shared { quantum := false, clkCount := clk } =
                (s.cores.get 0, s.shared, .blocked .trapped) := by simp [stepCore, ht]
            have hstay : (stepSystem s (.coreStep 0 clk)).1 = s := by
              unfold stepSystem
              simp only [hI.1, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hstep]
              rcases s with ⟨cs, _, _, _⟩
              cases cs
              rfl
            rw [hstay] at hlt
            omega
        have hnt0' : ((stepSystem s ev).1.cores.get 0).trapped = false := by
          cases ev with
          | coreStep c k =>
            by_cases hc3 : c = 3
            · subst hc3
              rw [stepSystem_coreStep_disabled_eq s 3 k hd3]
              exact hnt0
            · by_cases hc0' : c = 0
              · subst hc0'
                have hlt := (ecdsa3Finalize_step_core012 (by decide) k hI).2.2.2.2.2.1 rfl hnt0
                omega
              · rw [(ecdsa3Finalize_step_core012 hc3 k hI).2.2.2.2.2.2.2.2.2 0 (Ne.symm hc0')]
                exact hnt0
          | pinChange _ => exact hnt0
          | quantumTick m clks =>
            rw [← (stepSystem_quantumTick_viewEq s m clks hNoQ).1]
            exact hnt0
          | host _ | dmaReqSet _ => exact False.elim hev
        exact (ecdsa3Finalize_step_core012 (by decide) clk hI').2.2.2.2.2.1 rfl hnt0'
      · have hlt := hDec clk
        have hs := ecdsa3Finalize_step_core012 (by decide : (1 : CoreId) ≠ 3) clk hI
        have hEqR :
            ecdsa3FinalizeRank (stepSystem s (.coreStep 1 clk)).1 = ecdsa3FinalizeRank s := by
          unfold ecdsa3FinalizeRank
          rw [hs.2.2.2.2.2.2.2.2.2 0 (by decide), hs.2.2.2.2.2.2.2.2.2 2 (by decide)]
        omega
      · have hne2 : (s.cores.get 2).pc ≠ 0x09a0#32 := by
          intro hp2
          have hlt := hDec clk
          have hs := ecdsa3Finalize_step_core012 (by decide : (2 : CoreId) ≠ 3) clk hI
          have hnxt := hs.2.2.2.2.2.2.2.2.1
          simp [ecdsa3FinalizeNextCtrl, hp2] at hnxt
          have hEqR :
              ecdsa3FinalizeRank (stepSystem s (.coreStep 2 clk)).1 = ecdsa3FinalizeRank s := by
            unfold ecdsa3FinalizeRank
            rw [hs.2.2.2.2.2.2.2.2.2 0 (by decide)]
            simp [hp2, hnxt.2]
          omega
        have hne2' : ((stepSystem s ev).1.cores.get 2).pc ≠ 0x09a0#32 := by
          cases ev with
          | coreStep c k =>
            by_cases hc3 : c = 3
            · subst hc3
              rw [stepSystem_coreStep_disabled_eq s 3 k hd3]
              exact hne2
            · by_cases hc2' : c = 2
              · subst hc2'
                have hlt := (ecdsa3Finalize_step_core012 (by decide) k hI).2.2.2.2.2.2.1 rfl hne2
                omega
              · rw [(ecdsa3Finalize_step_core012 hc3 k hI).2.2.2.2.2.2.2.2.2 2 (Ne.symm hc2')]
                exact hne2
          | pinChange _ => exact hne2
          | quantumTick m clks =>
            rw [← (stepSystem_quantumTick_viewEq s m clks hNoQ).1]
            exact hne2
          | host _ | dmaReqSet _ => exact False.elim hev
        exact (ecdsa3Finalize_step_core012 (by decide) clk hI').2.2.2.2.2.2.1 rfl hne2'
      · have hlt := hDec clk
        rw [stepSystem_coreStep_disabled_eq s 3 clk hd3] at hlt
        omega
  refine ⟨hFairDone, ⟨Inv, ⟨hI0, hDis3⟩, fun y hy => ?_⟩⟩
  by_cases hd : Ecdsa3Finalized y
  · exact .inl hd
  · exact .inr ⟨fun z => ∃ ev, IsCryptoEnvBioEvent ev ∧ z = (stepSystem y ev).1,
      fun ev he => ⟨ev, he, rfl⟩, fun _ ⟨ev, he, hEq⟩ => hEq ▸ (hPres y ev hy he).1⟩

/-- **Universal-Schedule Full `(pc, memAddr?, status)` CT (`ecdsa3Finalize_universal_obs_ct`):**
For ANY two states `sA, sB` in `Ecdsa3FinalizeInv012` with matching control state (arbitrary
different secret registers/SRAM!) and ANY arbitrary Cluster-`012` `.coreStep` interleaving `evs`,
BOTH `bioObsTrace c` AND `corePcTrace c` are **100% identical across ALL 4 cores**! -/
theorem ecdsa3Finalize_universal_obs_ct (sA sB : BioSystem) (evs : List BioEvent)
    (hIA : Ecdsa3FinalizeInv012 sA) (hIB : Ecdsa3FinalizeInv012 sB)
    (hCtrl : Ecdsa3FinalizeCtrlEq sA sB)
    (hPc3 : (sA.cores.get 3).pc = (sB.cores.get 3).pc)
    (hevs : ∀ ev ∈ evs, ∃ cid : CoreId, cid ≠ 3 ∧ ∃ clk : BitVec 30, ev = .coreStep cid clk) :
    (∀ c : CoreId, bioObsTrace c sA evs = bioObsTrace c sB evs) ∧
    (∀ c : CoreId, corePcTrace c sA evs = corePcTrace c sB evs) := by
  induction evs generalizing sA sB with
  | nil =>
    refine ⟨fun _ => rfl, fun c => ?_⟩
    by_cases hc : c = 3
    · subst hc
      simp [corePcTrace, hPc3]
    · simp only [corePcTrace]
      congr 1
      exact (hCtrl c hc).2
  | cons ev rest ih =>
    obtain ⟨cid, hc3, clk, rfl⟩ := hevs ev (List.mem_cons_self ..)
    have hRest := fun e h => hevs e (List.mem_cons_of_mem _ h)
    have hsA := ecdsa3Finalize_step_core012 hc3 clk hIA
    have hsB := ecdsa3Finalize_step_core012 hc3 clk hIB
    have hCtrl' : Ecdsa3FinalizeCtrlEq (stepSystem sA (.coreStep cid clk)).1
        (stepSystem sB (.coreStep cid clk)).1 := fun c hc => by
      by_cases hcc : c = cid
      · subst hcc
        have hMid : ecdsa3FinalizeNextCtrl c (sA.cores.get c).trapped (sA.cores.get c).pc =
            ecdsa3FinalizeNextCtrl c (sB.cores.get c).trapped (sB.cores.get c).pc := by
          rw [(hCtrl c hc).1, (hCtrl c hc).2]
        exact Prod.mk.inj (hsA.2.2.2.2.2.2.2.2.1.trans (hMid.trans hsB.2.2.2.2.2.2.2.2.1.symm))
      · rw [hsA.2.2.2.2.2.2.2.2.2 c hcc, hsB.2.2.2.2.2.2.2.2.2 c hcc]
        exact hCtrl c hc
    have hPc3' : ((stepSystem sA (.coreStep cid clk)).1.cores.get 3).pc =
        ((stepSystem sB (.coreStep cid clk)).1.cores.get 3).pc := by
      rw [← hsA.2.2.2.1.1, ← hsB.2.2.2.1.1, hPc3]
    obtain ⟨hObsR, hPcR⟩ := ih _ _ hsA.2.2.1 hsB.2.2.1 hCtrl' hPc3' hRest
    refine ⟨fun c => ?_, fun c => ?_⟩
    · simp only [bioObsTrace]
      by_cases hc : (cid == c) = true
      · have hceq : cid = c := beq_iff_eq.mp hc
        subst hceq
        simp only [hc, ↓reduceIte]
        rw [hsA.2.2.2.2.2.2.2.1, hsB.2.2.2.2.2.2.2.1, (hCtrl cid hc3).1, (hCtrl cid hc3).2, hObsR]
      · simp only [hc]
        exact hObsR c
    · simp only [corePcTrace]
      rw [hPcR c]
      congr 1
      by_cases hc : c = 3
      · subst hc
        exact hPc3
      · exact (hCtrl c hc).2

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa3Bio
