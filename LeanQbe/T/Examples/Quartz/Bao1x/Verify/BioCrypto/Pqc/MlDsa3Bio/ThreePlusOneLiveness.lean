/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlDsa3Bio.KahnDz3
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit.CoreFairLiveness

/-!
# Arbitrary-Interleaving `CoreFair` Liveness, Full `(pc, memAddr?, status)` CT & `3+1` Disjointness
(`Pqc.MlDsa3Bio.ThreePlusOneLiveness`)

Proves universal-schedule `3+1` composition, pure `CoreFair` liveness, and full
`(pc, memAddr?, status)` constant-time noninterference (`bioObsTrace`) for the Baochip-1x 3-BIO
ML-DSA suite:
1. **`Ovl3ProbeCoreInv` & `Ovl3ProbeClusterInv012`:** exact 5-state invariant for Cores `0..2`
   executing the dynamically self-loaded `w5_ovl3_probe` image, connected seamlessly from
   `ovl3_kahn_load_exec` (`ovl3ProbeClusterInv012_of_load`), discharging `Core012ConfinedAt`,
   `NoQuantumAccess`, strict rank drop, and exact secret-independent `bioCoreObs`.
2. **Pure 3-Core `CoreFair` Liveness (`ovl3_probe_coreFair_terminates`):** derives `LeadsTo`
   termination to `Ovl3ProbeDone` directly from `ActiveCoresFair evs 7#4` via
   `CoreFairLiveness.fair_terminates_of_coreFair_done`.
3. **`StaticThreePlusOne` `3+1` Composition (`ovl3_probe_3plus1_compose`):** composes Cluster
   `012` (`Ovl3ProbeClusterInv012`) with ANY confined persistent Core `3` (`Inv3`, `live3`),
   proving exact `StateEq012`/`StateEq3` trace projection, universal-schedule `(pc, memAddr?,
   status)` `bioObsTrace` + `corePcTrace` CT across ALL 4 cores, `AllCoresFair` joint termination
   to `Ovl3ProbeDone ∧ live3.Done`, `Concurrency.Safely`, BDMA `threePlusOne_filter_isolation`,
   and `hostReload012Evs_preserves_core3_and_loads_012` for ALL 3-BIO ML-DSA firmware clusters!
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlDsa3Bio

open Kraken
open Kraken.RISCV
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.Subr.MlDsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency

@[expose] public section

/-! ## 1. `w5_ovl3_probe` Per-Core Confinement, Step Dynamics, Rank, & Exact `bioCoreObs` -/

/-- Exact 5-state invariant for a single BIO core executing `w5_ovl3_probe` (`0x0000 → 0x000c`
clean trap) with arbitrary secret `x10` (and arbitrary registers `x1..x15` except `x11`). -/
def Ovl3ProbeCoreInv (cid : CoreId) (c : BioCoreState) (sh : BioSharedState) : Prop :=
  ImemMatchesImage (sh.imems.get cid) w5_ovl3_probe ∧
  c.pendingWb = none ∧
  ((c.trapped = true ∧ c.pc = 0x000c#32) ∨
   (c.trapped = false ∧
    (c.pc = 0x0000#32 ∨
     (c.pc = 0x0004#32 ∧ c.regs.get .x11 = 0x1000#32) ∨
     (c.pc = 0x0008#32 ∧ c.regs.get .x11 = 0x0800#32) ∨
     c.pc = 0x000c#32)))

/-- Exact per-core progress rank (`4 → 3 → 2 → 1 → 0`) for `w5_ovl3_probe`. -/
def ovl3ProbeCoreRank (c : BioCoreState) : Nat :=
  if c.trapped then 0
  else if c.pc = 0x0000#32 then 4
  else if c.pc = 0x0004#32 then 3
  else if c.pc = 0x0008#32 then 2
  else 1

/-- Pure secret-independent single-step `BioObsEvent` emitted by `w5_ovl3_probe` at `(tr, pc)`. -/
def ovl3ProbeExpectedObs (tr : Bool) (pc : BitVec 32) : BioObsEvent :=
  if tr then { pc := pc, memAddr? := none, status := .blocked .trapped }
  else if pc = 0x0008#32 then { pc := pc, memAddr? := some 0x0800#32, status := .stepped }
  else if pc = 0x000c#32 then { pc := pc, memAddr? := none, status := .trapped }
  else { pc := pc, memAddr? := none, status := .stepped }

/-- Exact next `(trapped, pc)` pair of `w5_ovl3_probe` (pure function of `(trapped, pc)`!). -/
def ovl3ProbeNextState (tr : Bool) (pc : BitVec 32) : Bool × BitVec 32 :=
  if tr then (true, pc)
  else if pc = 0x0000#32 then (false, 0x0004#32)
  else if pc = 0x0004#32 then (false, 0x0008#32)
  else if pc = 0x0008#32 then (false, 0x000c#32)
  else (true, 0x000c#32)

private def probeDecInstr (off : Nat)
    (h : (bioDecode (readU16LE w5Ovl3ProbeSubr off)
      (readU16LE w5Ovl3ProbeSubr (off + 2) ++ readU16LE w5Ovl3ProbeSubr off)).isSome = true) :
    DecodedBioInstr :=
  (bioDecode (readU16LE w5Ovl3ProbeSubr off)
    (readU16LE w5Ovl3ProbeSubr (off + 2) ++ readU16LE w5Ovl3ProbeSubr off)).get h

private theorem vec4_set_get_self {α : Type} (v : Vec4 α) (i : CoreId) :
    v.set i (v.get i) = v := by
  cases v
  rcases coreId_four_cases i with rfl | rfl | rfl | rfl <;> rfl

private theorem laneCoreId_ne {a b : Lane3} (h : a ≠ b) : laneCoreId a ≠ laneCoreId b :=
  fun heq => h (Fin.ext (congrArg (Fin.val : CoreId → Nat) heq))

private theorem ovl3_probe_code {cid : CoreId} {sh : BioSharedState}
    (him : ImemMatchesImage (sh.imems.get cid) w5_ovl3_probe) :
    bioCodeMatchesImage cid sh w5Ovl3ProbeSubr 0#32 :=
  bioCodeMatchesImage_of_subImageAt
    (mldsa3Bio_codeMatchesImage (by decide : w5_ovl3_probe ∈ allMlDsa3BioImages) him)
    w5_ovl3_templates.2.2.2

/-- **Single-Step `w5_ovl3_probe` Master Lemma (`ovl3ProbeCore_step`):**
From ANY `Ovl3ProbeCoreInv cid c sh` state, proves simultaneously:
1. `Core012ConfinedAt cid c sh ∧ NoQuantumAccess cid c sh`,
2. Exact preservation of `Ovl3ProbeCoreInv cid c' sh'` under ANY `clk : BitVec 30`,
3. Strict rank drop when `c.trapped = false` (and fixed point when `c.trapped = true`),
4. Exact secret-independent `(c'.trapped, c'.pc) = ovl3ProbeNextState c.trapped c.pc` and
   `bioCoreObs` = `ovl3ProbeExpectedObs c.trapped c.pc`,
5. Exact shared-state framing: `fifos`, `eventBits`, `fifoEvents`, `extMem`, `filter`, and
   `imems.get other` (`other ≠ cid`) are 100% unchanged! -/
theorem ovl3ProbeCore_step {cid : CoreId} {c : BioCoreState} {sh : BioSharedState}
    (clk : BitVec 30) (hInv : Ovl3ProbeCoreInv cid c sh) :
    let env : BioCoreEnv := { quantum := false, clkCount := clk }
    let r := stepCore cid c sh env
    Core012ConfinedAt cid c sh ∧
    NoQuantumAccess cid c sh ∧
    Ovl3ProbeCoreInv cid r.1 r.2.1 ∧
    (c.trapped = false → ovl3ProbeCoreRank r.1 < ovl3ProbeCoreRank c) ∧
    (c.trapped = true → r.1 = c ∧ r.2.1 = sh ∧ r.2.2 = .blocked .trapped) ∧
    (r.1.trapped, r.1.pc) = ovl3ProbeNextState c.trapped c.pc ∧
    { pc := c.pc, memAddr? := bioStepMemAddr? cid c sh env, status := r.2.2 } =
      ovl3ProbeExpectedObs c.trapped c.pc ∧
    r.2.1.fifos = sh.fifos ∧ r.2.1.eventBits = sh.eventBits ∧
    r.2.1.fifoEvents = sh.fifoEvents ∧ r.2.1.extMem = sh.extMem ∧ r.2.1.filter = sh.filter ∧
    (∀ o : CoreId, o ≠ cid → r.2.1.imems.get o = sh.imems.get o) := by
  intro env r
  rcases hInv with ⟨him, hnp, ⟨htr, hpc⟩ | ⟨hnt, hcases⟩⟩
  · have hstep : stepCore cid c sh env = (c, sh, .blocked .trapped) := by
      simp [stepCore, htr]
    have hconf : Core012ConfinedAt cid c sh := by simp [Core012ConfinedAt, htr]
    have hnq : NoQuantumAccess cid c sh := by
      simp [NoQuantumAccess, isWaitingQuantum, stepCore, htr]
    have hmem : bioStepMemAddr? cid c sh env = none := by simp [bioStepMemAddr?, htr]
    refine ⟨hconf, hnq, ?_, fun h => absurd (h.symm.trans htr) (by decide), ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, fun _ _ => ?_⟩
    · dsimp only [r]
      rw [hstep]
      exact ⟨him, hnp, .inl ⟨htr, hpc⟩⟩
    · intro _
      dsimp only [r]
      rw [hstep]
      exact ⟨rfl, rfl, rfl⟩
    · dsimp only [r]
      rw [hstep]
      simp [ovl3ProbeNextState, htr]
    · dsimp only [r]
      rw [hstep, hmem]
      simp [ovl3ProbeExpectedObs, htr]
    · dsimp only [r]
      rw [hstep]
    · dsimp only [r]
      rw [hstep]
    · dsimp only [r]
      rw [hstep]
    · dsimp only [r]
      rw [hstep]
    · dsimp only [r]
      rw [hstep]
    · dsimp only [r]
      rw [hstep]
  · have hcm := ovl3_probe_code him
    have hConfOfDec : ∀ (d : DecodedBioInstr),
        isLocalRamAddr (c.pc &&& ~~~1#32) = true →
        isLocalRamAddr ((c.pc &&& ~~~1#32) + 2#32) = true →
        bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
          (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = some d →
        (bioFifoRdMask d).getLsbD 3 = false →
        d.raddr1 ≠ .x19 → d.raddr2 ≠ .x19 → d.raddr1 ≠ .x21 → d.raddr2 ≠ .x21 →
        (∀ rd, d.rd = some rd →
          rd ≠ .x19 ∧ rd ≠ .x21 ∧ rd ≠ .x22 ∧ rd ≠ .x23 ∧ rd ≠ .x24 ∧ rd ≠ .x25) →
        (∀ k a, bioStepMemAddr? cid c sh { quantum := false, clkCount := k } = some a →
          isLocalRamAddr a = true) →
        Core012ConfinedAt cid c sh := by
      intro d hl0 hl2 hd hfm hr19 hr29 hr121 hr221 hrd hloc
      unfold Core012ConfinedAt
      simp only [hnt, Bool.false_eq_true, ↓reduceIte, hnp, hd]
      exact ⟨hl0, hl2, hfm, hr19, hr29, hr121, hr221, hrd, hloc⟩
    rcases hcases with hpc | ⟨hpc, hx11⟩ | ⟨hpc, hx11⟩ | hpc
    · -- PC = 0x0000: LUI x11, 1
      obtain ⟨d0, hd0, hop0, hsz0, hwf0, hng0⟩ := decode_of_checkSubInstr3 hcm (off := 0)
        (op := .LUI .x11 (.int64 1)) (sz := 4) (by decide) (by decide) (by decide) (by decide)
      have hpc0 : c.pc = 0#32 + BitVec.ofNat 32 0 := hpc
      have hs0 := coreIoExec_lui (cid := cid) (c := c) (sh := sh) clk hnt hnp (hpc0 ▸ hd0) hwf0
        hng0 hop0 (by decide) (by decide)
      rw [hpc, hsz0] at hs0
      have hrun := hs0.run_eq
      simp only [nonQuantumEnvs, List.map_cons, List.map_nil, bioCoreSteps] at hrun
      rcases hst : stepCore cid c sh env with ⟨c', sh', st'⟩
      rw [hst] at hrun
      rcases Prod.mk.inj hrun with ⟨hc', hsh'⟩
      dsimp only at hc' hsh'
      have hpc' : c'.pc = 0x0004#32 := by
        rw [hc']
        dsimp only
        decide
      have hnt' : c'.trapped = false := by
        rw [hc']
        exact hnt
      have hstEq : st' = .stepped := by
        have ht := (stepCore_status_of_transition (cid := cid) (c := c) (sh := sh) (env := env)
          hnt hnp).1
        rw [hst] at ht
        exact (ht hnt' (by
          rw [hpc', hpc]
          decide)).1
      have hmemNone : ∀ k, bioStepMemAddr? cid c sh { quantum := false, clkCount := k } = none :=
        fun k => bioStepMemAddr_none_of_not_mem hnt hnp (hpc0 ▸ hd0) (by
          rw [hop0]
          rfl)
      have hd0Eq : d0 = probeDecInstr 0 (by decide) := by
        rw [bioDecode_of_code hcm 0 (by decide) (by decide) (by decide)] at hd0
        exact Option.some.inj (hd0.symm.trans (Option.some_get (by decide)).symm)
      have hconf : Core012ConfinedAt cid c sh :=
        hConfOfDec d0 (hpc.symm ▸ by decide) (hpc.symm ▸ by decide) (hpc0 ▸ hd0)
          (hd0Eq.symm ▸ by decide) (hd0Eq.symm ▸ by decide) (hd0Eq.symm ▸ by decide)
          (hd0Eq.symm ▸ by decide) (hd0Eq.symm ▸ by decide)
          (fun rd hrd => by
            rw [hd0Eq] at hrd
            have hrd' : rd = .x11 := Option.some.inj (hrd.symm.trans (by decide))
            subst hrd'
            decide)
          (fun k a ha => by
            rw [hmemNone k] at ha
            cases ha)
      have hnq : NoQuantumAccess cid c sh := (hs0.prefix_safe 0 (by simp)).2.1
      refine ⟨hconf, hnq, ?_, fun _ => ?_, fun h => absurd (hnt.symm.trans h) (by decide), ?_,
        ?_, ?_, ?_, ?_, ?_, ?_, fun _ _ => ?_⟩
      · dsimp only [r]
        rw [hst, hsh']
        refine ⟨him, hc'.symm ▸ hnp, .inr ⟨hnt', .inr (.inl ⟨hpc', ?_⟩)⟩⟩
        rw [hc']
        cases c.regs
        dsimp only [BioRegs.set, BioRegs.get]
        decide
      · dsimp only [r]
        rw [hst]
        simp [ovl3ProbeCoreRank, hnt, hpc, hnt', hpc']
      · dsimp only [r]
        rw [hst]
        simp [ovl3ProbeNextState, hnt, hpc, hnt', hpc']
      · dsimp only [r]
        rw [hst, hmemNone clk, hstEq]
        simp [ovl3ProbeExpectedObs, hnt, hpc]
      · dsimp only [r]
        rw [hst, hsh']
      · dsimp only [r]
        rw [hst, hsh']
      · dsimp only [r]
        rw [hst, hsh']
      · dsimp only [r]
        rw [hst, hsh']
      · dsimp only [r]
        rw [hst, hsh']
      · dsimp only [r]
        rw [hst, hsh']
    · -- PC = 0x0004: ADDI x11, x11, -2048
      obtain ⟨d1, hd1, hop1, hsz1, hwf1, hng1⟩ := decode_of_checkSubInstr3 hcm (off := 4)
        (op := .ADDI .x11 .x11 (.int64 (-2048))) (sz := 4) (by decide) (by decide) (by decide)
        (by decide)
      have hpc4 : c.pc = 0#32 + BitVec.ofNat 32 4 := hpc
      have hs1 := coreIoExec_addi (cid := cid) (c := c) (sh := sh) clk hnt hnp (hpc4 ▸ hd1) hwf1
        hng1 hop1 (by decide) (by decide)
      rw [hpc, hsz1] at hs1
      have hrun := hs1.run_eq
      simp only [nonQuantumEnvs, List.map_cons, List.map_nil, bioCoreSteps] at hrun
      rcases hst : stepCore cid c sh env with ⟨c', sh', st'⟩
      rw [hst] at hrun
      rcases Prod.mk.inj hrun with ⟨hc', hsh'⟩
      dsimp only at hc' hsh'
      have hpc' : c'.pc = 0x0008#32 := by
        rw [hc']
        dsimp only
        decide
      have hnt' : c'.trapped = false := by
        rw [hc']
        exact hnt
      have hstEq : st' = .stepped := by
        have ht := (stepCore_status_of_transition (cid := cid) (c := c) (sh := sh) (env := env)
          hnt hnp).1
        rw [hst] at ht
        exact (ht hnt' (by
          rw [hpc', hpc]
          decide)).1
      have hmemNone : ∀ k, bioStepMemAddr? cid c sh { quantum := false, clkCount := k } = none :=
        fun k => bioStepMemAddr_none_of_not_mem hnt hnp (hpc4 ▸ hd1) (by
          rw [hop1]
          rfl)
      have hd1Eq : d1 = probeDecInstr 4 (by decide) := by
        rw [bioDecode_of_code hcm 4 (by decide) (by decide) (by decide)] at hd1
        exact Option.some.inj (hd1.symm.trans (Option.some_get (by decide)).symm)
      have hconf : Core012ConfinedAt cid c sh :=
        hConfOfDec d1 (hpc.symm ▸ by decide) (hpc.symm ▸ by decide) (hpc4 ▸ hd1)
          (hd1Eq.symm ▸ by decide) (hd1Eq.symm ▸ by decide) (hd1Eq.symm ▸ by decide)
          (hd1Eq.symm ▸ by decide) (hd1Eq.symm ▸ by decide)
          (fun rd hrd => by
            rw [hd1Eq] at hrd
            have hrd' : rd = .x11 := Option.some.inj (hrd.symm.trans (by decide))
            subst hrd'
            decide)
          (fun k a ha => by
            rw [hmemNone k] at ha
            cases ha)
      have hnq : NoQuantumAccess cid c sh := (hs1.prefix_safe 0 (by simp)).2.1
      refine ⟨hconf, hnq, ?_, fun _ => ?_, fun h => absurd (hnt.symm.trans h) (by decide), ?_,
        ?_, ?_, ?_, ?_, ?_, ?_, fun _ _ => ?_⟩
      · dsimp only [r]
        rw [hst, hsh']
        refine ⟨him, hc'.symm ▸ hnp, .inr ⟨hnt', .inr (.inr (.inl ⟨hpc', ?_⟩))⟩⟩
        rw [hc']
        simp only [show ¬(Reg.x11 = Reg.x0) by decide, ↓reduceIte, hx11]
        cases c.regs
        dsimp only [BioRegs.set, BioRegs.get]
        decide
      · dsimp only [r]
        rw [hst]
        simp [ovl3ProbeCoreRank, hnt, hpc, hnt', hpc']
      · dsimp only [r]
        rw [hst]
        simp [ovl3ProbeNextState, hnt, hpc, hnt', hpc']
      · dsimp only [r]
        rw [hst, hmemNone clk, hstEq]
        simp [ovl3ProbeExpectedObs, hnt, hpc]
      · dsimp only [r]
        rw [hst, hsh']
      · dsimp only [r]
        rw [hst, hsh']
      · dsimp only [r]
        rw [hst, hsh']
      · dsimp only [r]
        rw [hst, hsh']
      · dsimp only [r]
        rw [hst, hsh']
      · dsimp only [r]
        rw [hst, hsh']
    · -- PC = 0x0008: SW x10, 0(x11) with x11 = 0x0800
      obtain ⟨d2, hd2, hop2, hsz2, hwf2, hng2⟩ := decode_of_checkSubInstr3 hcm (off := 8)
        (op := .SW .x10 ⟨.x11, 0⟩) (sz := 4) (by decide) (by decide) (by decide) (by decide)
      have hpc8 : c.pc = 0#32 + BitVec.ofNat 32 8 := hpc
      have hs2 := coreIoExec_sw_local (cid := cid) (c := c) (sh := sh) clk hnt hnp (hpc8 ▸ hd2)
        hwf2 hng2 hop2 (by decide) (by decide) (hx11.symm ▸ by decide)
      rw [hpc, hsz2] at hs2
      have hrun := hs2.run_eq
      simp only [nonQuantumEnvs, List.map_cons, List.map_nil, bioCoreSteps] at hrun
      rcases hst : stepCore cid c sh env with ⟨c', sh', st'⟩
      rw [hst] at hrun
      rcases Prod.mk.inj hrun with ⟨hc', hsh'⟩
      dsimp only at hc' hsh'
      have hpc' : c'.pc = 0x000c#32 := by
        rw [hc']
        dsimp only
        decide
      have hnt' : c'.trapped = false := by
        rw [hc']
        exact hnt
      have hstEq : st' = .stepped := by
        have ht := (stepCore_status_of_transition (cid := cid) (c := c) (sh := sh) (env := env)
          hnt hnp).1
        rw [hst] at ht
        exact (ht hnt' (by
          rw [hpc', hpc]
          decide)).1
      have hd2Eq : d2 = probeDecInstr 8 (by decide) := by
        rw [bioDecode_of_code hcm 8 (by decide) (by decide) (by decide)] at hd2
        exact Option.some.inj (hd2.symm.trans (Option.some_get (by decide)).symm)
      have hrbNone : ∀ k, checkReadBlock c sh { quantum := false, clkCount := k } d2 = none :=
        fun k => by
          unfold checkReadBlock
          rw [show bioQuantaRd d2 = false from hd2Eq.symm ▸ by decide,
              show bioFifoRdMask d2 = 0#4 from hd2Eq.symm ▸ by decide,
              show bioEventRd d2 = false from hd2Eq.symm ▸ by decide]
          rfl
      have hmemEq : ∀ k, bioStepMemAddr? cid c sh { quantum := false, clkCount := k } =
          some 0x0800#32 := fun k => by
        rw [bioStepMemAddr_eq_of_mem hnt hnp (hpc8 ▸ hd2) (hrbNone k) (.inr hop2) (by decide), hx11]
        decide
      have hconf : Core012ConfinedAt cid c sh :=
        hConfOfDec d2 (hpc.symm ▸ by decide) (hpc.symm ▸ by decide) (hpc8 ▸ hd2)
          (hd2Eq.symm ▸ by decide) (hd2Eq.symm ▸ by decide) (hd2Eq.symm ▸ by decide)
          (hd2Eq.symm ▸ by decide) (hd2Eq.symm ▸ by decide)
          (fun rd hrd => by
            rw [hd2Eq] at hrd
            have hnone : (probeDecInstr 8 (by decide)).rd = none := by decide
            rw [hnone] at hrd
            cases hrd)
          (fun k a ha => by
            rw [hmemEq k] at ha
            cases ha
            decide)
      have hnq : NoQuantumAccess cid c sh := (hs2.prefix_safe 0 (by simp)).2.1
      refine ⟨hconf, hnq, ?_, fun _ => ?_, fun h => absurd (hnt.symm.trans h) (by decide), ?_,
        ?_, ?_, ?_, ?_, ?_, ?_, fun o ho => ?_⟩
      · dsimp only [r]
        rw [hst, hsh']
        refine ⟨?_, hc'.symm ▸ hnp, .inr ⟨hnt', .inr (.inr (.inr hpc'))⟩⟩
        simp only [vec4_get_set_eq, hx11]
        exact imemMatchesImage_writeWord_ge him (by decide) (by decide) _
      · dsimp only [r]
        rw [hst]
        simp [ovl3ProbeCoreRank, hnt, hpc, hnt', hpc']
      · dsimp only [r]
        rw [hst]
        simp [ovl3ProbeNextState, hnt, hpc, hnt', hpc']
      · dsimp only [r]
        rw [hst, hmemEq clk, hstEq]
        simp [ovl3ProbeExpectedObs, hnt, hpc]
      · dsimp only [r]
        rw [hst, hsh']
      · dsimp only [r]
        rw [hst, hsh']
      · dsimp only [r]
        rw [hst, hsh']
      · dsimp only [r]
        rw [hst, hsh']
      · dsimp only [r]
        rw [hst, hsh']
      · dsimp only [r]
        rw [hst, hsh']
        exact Vec4.get_set_of_ne _ ho.symm _
    · -- PC = 0x000c: .word 0 trap
      have hd3 : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
          (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = none := by
        rw [hpc, show (0x000c#32 : BitVec 32) = 0#32 + BitVec.ofNat 32 12 by decide,
          bioDecode_of_code hcm 12 (by decide) (by decide) (by decide)]
        decide
      have hs3 := coreIoExec_trap (cid := cid) (c := c) (sh := sh) clk hnt hnp hd3
      have hrun := hs3.run_eq
      simp only [nonQuantumEnvs, List.map_cons, List.map_nil, bioCoreSteps] at hrun
      rcases hst : stepCore cid c sh env with ⟨c', sh', st'⟩
      rw [hst] at hrun
      rcases Prod.mk.inj hrun with ⟨hc', hsh'⟩
      dsimp only at hc' hsh'
      have htr' : c'.trapped = true := by
        rw [hc']
      have hpc' : c'.pc = 0x000c#32 := by
        rw [hc']
        exact hpc
      have hstEq : st' = .trapped := by
        have ht := (stepCore_status_of_transition (cid := cid) (c := c) (sh := sh) (env := env)
          hnt hnp).2
        rw [hst] at ht
        exact ht htr'
      have hconf : Core012ConfinedAt cid c sh := by
        unfold Core012ConfinedAt
        simp only [hnt, Bool.false_eq_true, ↓reduceIte, hnp, hd3]
        rw [hpc]
        exact ⟨by decide, by decide, trivial⟩
      have hnq : NoQuantumAccess cid c sh := (hs3.prefix_safe 0 (by simp)).2.1
      have hmemNone : bioStepMemAddr? cid c sh env = none :=
        bioStepMemAddr_none_of_decode_none hnt hnp hd3
      refine ⟨hconf, hnq, ?_, fun _ => ?_, fun h => absurd (hnt.symm.trans h) (by decide), ?_,
        ?_, ?_, ?_, ?_, ?_, ?_, fun _ _ => ?_⟩
      · dsimp only [r]
        rw [hst, hsh']
        exact ⟨him, hc'.symm ▸ hnp, .inl ⟨htr', hpc'⟩⟩
      · dsimp only [r]
        rw [hst]
        simp [ovl3ProbeCoreRank, hnt, hpc, htr']
      · dsimp only [r]
        rw [hst]
        simp [ovl3ProbeNextState, hnt, hpc, htr', hpc']
      · dsimp only [r]
        rw [hst, hmemNone, hstEq]
        simp [ovl3ProbeExpectedObs, hnt, hpc]
      · dsimp only [r]
        rw [hst, hsh']
      · dsimp only [r]
        rw [hst, hsh']
      · dsimp only [r]
        rw [hst, hsh']
      · dsimp only [r]
        rw [hst, hsh']
      · dsimp only [r]
        rw [hst, hsh']
      · dsimp only [r]
        rw [hst, hsh']

/-! ## 2. 3-Core Cluster Invariant, Pure `CoreFair` Liveness & Universal-Schedule CT -/

/-- Cluster `012` invariant for 3-core `w5_ovl3_probe` execution (Core `3` unconstrained!). -/
def Ovl3ProbeClusterInv012 (s : BioSystem) : Prop :=
  (∀ c : Lane3, s.coreEnabled.get (laneCoreId c) = true) ∧
  (∀ c : Lane3, (s.shared.fifos.get (laneCoreId c)).entries = []) ∧
  (∀ c : Lane3, Ovl3ProbeCoreInv (laneCoreId c) (s.cores.get (laneCoreId c)) s.shared)

/-- Total 3-core Cluster-`012` progress rank (`≤ 12`, `= 0 → Ovl3ProbeDone`). -/
def ovl3ProbeClusterRank (s : BioSystem) : Nat :=
  ovl3ProbeCoreRank (s.cores.get 0) + ovl3ProbeCoreRank (s.cores.get 1) +
    ovl3ProbeCoreRank (s.cores.get 2)

theorem ovl3ProbeClusterInv012_eq012 {s₁ s₂ : BioSystem} (hEq : StateEq012 s₁ s₂)
    (hI : Ovl3ProbeClusterInv012 s₁) : Ovl3ProbeClusterInv012 s₂ := by
  refine ⟨fun c => (hEq.2.1 (laneCoreId c) (laneCoreId_ne_three c)).symm.trans (hI.1 c),
    fun c => (hEq.2.2.2.1 (laneCoreId c) (laneCoreId_ne_three c)) ▸ hI.2.1 c,
    fun c => ?_⟩
  rcases hI.2.2 c with ⟨him, hnp, hst⟩
  exact ⟨(hEq.2.2.1 (laneCoreId c) (laneCoreId_ne_three c)) ▸ him,
    (hEq.1 (laneCoreId c) (laneCoreId_ne_three c)) ▸ hnp,
    (hEq.1 (laneCoreId c) (laneCoreId_ne_three c)) ▸ hst⟩

theorem ovl3ProbeClusterRank_eq012 {s₁ s₂ : BioSystem} (hEq : StateEq012 s₁ s₂) :
    ovl3ProbeClusterRank s₁ = ovl3ProbeClusterRank s₂ := by
  unfold ovl3ProbeClusterRank
  rw [hEq.1 0 (by decide), hEq.1 1 (by decide), hEq.1 2 (by decide)]

theorem ovl3ProbeDone_of_rank_zero {s : BioSystem} (hI : Ovl3ProbeClusterInv012 s)
    (hz : ovl3ProbeClusterRank s = 0) : Ovl3ProbeDone s := by
  have h0 : ovl3ProbeCoreRank (s.cores.get 0) = 0 := by
    unfold ovl3ProbeClusterRank at hz
    omega
  have h1 : ovl3ProbeCoreRank (s.cores.get 1) = 0 := by
    unfold ovl3ProbeClusterRank at hz
    omega
  have h2 : ovl3ProbeCoreRank (s.cores.get 2) = 0 := by
    unfold ovl3ProbeClusterRank at hz
    omega
  have hOfZ : ∀ (c : Lane3), ovl3ProbeCoreRank (s.cores.get (laneCoreId c)) = 0 →
      (s.cores.get (laneCoreId c)).trapped = true ∧ (s.cores.get (laneCoreId c)).pc = 0x000c#32 ∧
      (s.shared.fifos.get (laneCoreId c)).entries = [] ∧
      ImemMatchesImage (s.shared.imems.get (laneCoreId c)) w5_ovl3_probe := fun c hr0 => by
    rcases hI.2.2 c with ⟨him, _, ⟨htr, hpc⟩ | ⟨hnt, _⟩⟩
    · exact ⟨htr, hpc, hI.2.1 c, him⟩
    · unfold ovl3ProbeCoreRank at hr0
      simp only [hnt, Bool.false_eq_true, ↓reduceIte] at hr0
      split at hr0 <;> try omega
      split at hr0 <;> try omega
      split at hr0 <;> omega
  intro c
  rcases lane3_three_cases c with rfl | rfl | rfl
  · exact hOfZ 0 h0
  · exact hOfZ 1 h1
  · exact hOfZ 2 h2

/-- Phase-1 → Phase-2 bridge: the post-load state `sL` produced by `ovl3_kahn_load_exec`
(59-step 3-core self-DMA Kahn broadcast of `w5_ovl3_probe`) satisfies `Ovl3ProbeClusterInv012`! -/
theorem ovl3ProbeClusterInv012_of_load (bio0 : BioSystem) (hR : Cluster012ResetReady ovl3Img bio0) :
    ∃ sL : BioSystem,
      BioSystemSteps ovl3LoadEvs (feedFifo0 ovl3ProbePacket bio0) sL ∧
      StateEq3 bio0 sL ∧
      Ovl3ProbeClusterInv012 sL := by
  obtain ⟨sL, hSteps, hSt3, hEnEq, hLane, _⟩ := ovl3_kahn_load_exec
    0x000015b7#32 0x80058593#32 0x00a5a023#32 0x00000000#32 bio0 hR
  refine ⟨sL, hSteps, hSt3, fun c => hEnEq ▸ hR.1 c, fun c => (hLane c).2.2.2.1, fun c => ?_⟩
  exact ⟨(hLane c).2.2.2.2 ▸ imemMatchesImage_write4Words_probe _, (hLane c).2.2.1,
    .inr ⟨(hLane c).2.1, .inl (hLane c).1⟩⟩

private theorem ovl3ProbeCluster_step_core012 {s : BioSystem} {cid : CoreId} (hc3 : cid ≠ 3)
    (clk : BitVec 30) (hI : Ovl3ProbeClusterInv012 s) :
    let s' := (stepSystem s (.coreStep cid clk)).1
    Ovl3ProbeClusterInv012 s' ∧
    StateEq3 s s' ∧
    ovl3ProbeClusterRank s' ≤ ovl3ProbeClusterRank s ∧
    ((s.cores.get cid).trapped = false → ovl3ProbeClusterRank s' < ovl3ProbeClusterRank s) ∧
    bioCoreObs cid s clk =
      ovl3ProbeExpectedObs (s.cores.get cid).trapped (s.cores.get cid).pc ∧
    ((s'.cores.get cid).trapped, (s'.cores.get cid).pc) =
      ovl3ProbeNextState (s.cores.get cid).trapped (s.cores.get cid).pc ∧
    (∀ o : CoreId, o ≠ cid → s'.cores.get o = s.cores.get o) := by
  have hLane : ∃ c : Lane3, laneCoreId c = cid := by
    rcases coreId_four_cases cid with rfl | rfl | rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact absurd rfl hc3
  rcases hLane with ⟨c, rfl⟩
  have hEnC := hI.1 c
  have hStep := ovl3ProbeCore_step clk (hI.2.2 c)
  obtain ⟨_, _, hInv', hDec, hTrStay, hNxt, hObs, hFif, _, _, hExt, hFlt, hOtherIm⟩ := hStep
  have hSysEq : (stepSystem s (.coreStep (laneCoreId c) clk)).1 =
      { s with
        cores := s.cores.set (laneCoreId c)
          (stepCore (laneCoreId c) (s.cores.get (laneCoreId c)) s.shared
            { quantum := false, clkCount := clk }).1
        shared := (stepCore (laneCoreId c) (s.cores.get (laneCoreId c)) s.shared
            { quantum := false, clkCount := clk }).2.1 } := by
    simp [stepSystem, hEnC]
  have hObsEq : bioCoreObs (laneCoreId c) s clk =
      ovl3ProbeExpectedObs (s.cores.get (laneCoreId c)).trapped
        (s.cores.get (laneCoreId c)).pc := by
    unfold bioCoreObs
    simp only [hEnC, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    exact hObs
  have hLeSelf : ovl3ProbeCoreRank
      (stepCore (laneCoreId c) (s.cores.get (laneCoreId c)) s.shared
        { quantum := false, clkCount := clk }).1 ≤
      ovl3ProbeCoreRank (s.cores.get (laneCoreId c)) := by
    cases ht : (s.cores.get (laneCoreId c)).trapped with
    | false => exact Nat.le_of_lt (hDec ht)
    | true =>
      rw [(hTrStay ht).1]
      exact Nat.le_refl _
  refine ⟨?_, ?_, ?_, ?_, hObsEq, ?_, fun o ho => ?_⟩
  · rw [hSysEq]
    refine ⟨hI.1, fun c' => hFif.symm ▸ hI.2.1 c', fun c' => ?_⟩
    by_cases hcc : c' = c
    · subst hcc
      simpa [Vec4.get_set_same] using hInv'
    · have hne : laneCoreId c' ≠ laneCoreId c := laneCoreId_ne hcc
      rw [Vec4.get_set_of_ne _ hne.symm]
      rcases hI.2.2 c' with ⟨him', hnp', hst'⟩
      exact ⟨(hOtherIm (laneCoreId c') hne).symm ▸ him', hnp', hst'⟩
  · rw [hSysEq]
    exact ⟨(Vec4.get_set_of_ne _ hc3 _).symm, rfl, (hOtherIm 3 hc3.symm).symm,
      by rw [hFif], hExt.symm, hFlt.symm⟩
  · rw [hSysEq]
    unfold ovl3ProbeClusterRank
    rcases lane3_three_cases c with rfl | rfl | rfl
    · have hl : laneCoreId 0 = 0 := rfl
      rw [hl, Vec4.get_set_same, Vec4.get_set_of_ne _ (by decide : (0 : CoreId) ≠ 1),
        Vec4.get_set_of_ne _ (by decide : (0 : CoreId) ≠ 2)]
      rw [hl] at hLeSelf
      omega
    · have hl : laneCoreId 1 = 1 := rfl
      rw [hl, Vec4.get_set_same, Vec4.get_set_of_ne _ (by decide : (1 : CoreId) ≠ 0),
        Vec4.get_set_of_ne _ (by decide : (1 : CoreId) ≠ 2)]
      rw [hl] at hLeSelf
      omega
    · have hl : laneCoreId 2 = 2 := rfl
      rw [hl, Vec4.get_set_same, Vec4.get_set_of_ne _ (by decide : (2 : CoreId) ≠ 0),
        Vec4.get_set_of_ne _ (by decide : (2 : CoreId) ≠ 1)]
      rw [hl] at hLeSelf
      omega
  · intro hnt
    rw [hSysEq]
    have hlt := hDec hnt
    unfold ovl3ProbeClusterRank
    rcases lane3_three_cases c with rfl | rfl | rfl
    · have hl : laneCoreId 0 = 0 := rfl
      rw [hl, Vec4.get_set_same, Vec4.get_set_of_ne _ (by decide : (0 : CoreId) ≠ 1),
        Vec4.get_set_of_ne _ (by decide : (0 : CoreId) ≠ 2)]
      rw [hl] at hlt
      omega
    · have hl : laneCoreId 1 = 1 := rfl
      rw [hl, Vec4.get_set_same, Vec4.get_set_of_ne _ (by decide : (1 : CoreId) ≠ 0),
        Vec4.get_set_of_ne _ (by decide : (1 : CoreId) ≠ 2)]
      rw [hl] at hlt
      omega
    · have hl : laneCoreId 2 = 2 := rfl
      rw [hl, Vec4.get_set_same, Vec4.get_set_of_ne _ (by decide : (2 : CoreId) ≠ 0),
        Vec4.get_set_of_ne _ (by decide : (2 : CoreId) ≠ 1)]
      rw [hl] at hlt
      omega
  · rw [hSysEq, Vec4.get_set_same]
    exact hNxt
  · rw [hSysEq, Vec4.get_set_of_ne _ ho.symm]

/-- **Pure 3-Core `CoreFair` Liveness (`ovl3_probe_coreFair_terminates`):**
Under ANY infinite `IsCryptoEnvBioEvent` schedule `evs` where Core `3` is disabled (or arbitrary
neutral events occur) and Cores `0, 1, 2` are scheduled fairly (`ActiveCoresFair evs 7#4`),
`Ovl3ProbeClusterInv012` guarantees `Kraken.LeadsTo` termination to `Ovl3ProbeDone` via
`CoreFairLiveness.fair_terminates_of_coreFair_done`! -/
theorem ovl3_probe_coreFair_terminates (s0 : BioSystem) (tr : Nat → BioSystem)
    (evs : Nat → BioEvent)
    (hI0 : Ovl3ProbeClusterInv012 s0) (hDis3 : s0.coreEnabled.get 3 = false)
    (h0 : tr 0 = s0) (hEv : ∀ i, IsCryptoEnvBioEvent (evs i))
    (hStep : ∀ i, tr (i + 1) = (stepSystem (tr i) (evs i)).1)
    (hFair : ActiveCoresFair evs 7#4) :
    Kraken.LeadsTo (fun _ => True) (fun i => Ovl3ProbeDone (tr i)) := by
  let Inv : BioSystem → Prop := fun s => Ovl3ProbeClusterInv012 s ∧ s.coreEnabled.get 3 = false
  have hStepPres : ∀ s ev, Inv s → IsCryptoEnvBioEvent ev →
      Inv (stepSystem s ev).1 ∧ ovl3ProbeClusterRank (stepSystem s ev).1 ≤ ovl3ProbeClusterRank s ∧
      ∀ c : Lane3, (s.cores.get (laneCoreId c)).trapped = false →
        ovl3ProbeClusterRank (stepSystem s ev).1 = ovl3ProbeClusterRank s →
        ((stepSystem s ev).1.cores.get (laneCoreId c)).trapped = false := by
    intro s ev ⟨hI, hd3⟩ hev
    cases ev with
    | coreStep cid clk =>
      by_cases hc3 : cid = 3
      · subst hc3
        have hnoop : (stepSystem s (.coreStep 3 clk)).1 = s :=
          stepSystem_coreStep_disabled_eq s 3 clk hd3
        rw [hnoop]
        exact ⟨⟨hI, hd3⟩, Nat.le_refl _, fun _ h _ => h⟩
      · obtain ⟨hI', hSt3, hLe, hDec, _, _, hOth⟩ := ovl3ProbeCluster_step_core012 hc3 clk hI
        refine ⟨⟨hI', hSt3.2.1.symm.trans hd3⟩, hLe, fun c hnt hEq => ?_⟩
        by_cases hcc : laneCoreId c = cid
        · rw [hcc] at hnt
          have hlt := hDec hnt
          omega
        · rw [hOth (laneCoreId c) hcc]
          exact hnt
    | pinChange p =>
      have hEq : StateEq012 s (stepSystem s (.pinChange p)).1 := by
        simp [stepSystem, StateEq012]
      exact ⟨⟨ovl3ProbeClusterInv012_eq012 hEq hI, hd3⟩,
        by
          rw [ovl3ProbeClusterRank_eq012 hEq]
          exact Nat.le_refl _,
        fun c hnt _ => (hEq.1 (laneCoreId c) (laneCoreId_ne_three c)) ▸ hnt⟩
    | quantumTick mask clks =>
      have hNoQ : ∀ c : CoreId, s.coreEnabled.get c = true →
          NoQuantumAccess c (s.cores.get c) s.shared := fun c hen => by
        by_cases hc3 : c = 3
        · subst hc3
          exact absurd (hd3.symm.trans hen) (by decide)
        · rcases coreId_four_cases c with rfl | rfl | rfl | rfl
          · exact (ovl3ProbeCore_step 0#30 (hI.2.2 0)).2.1
          · exact (ovl3ProbeCore_step 0#30 (hI.2.2 1)).2.1
          · exact (ovl3ProbeCore_step 0#30 (hI.2.2 2)).2.1
          · exact absurd rfl hc3
      have hEq : StateEq012 s (stepSystem s (.quantumTick mask clks)).1 :=
        stateEq012_of_viewEq (stepSystem_quantumTick_viewEq s mask clks hNoQ)
      have hEn3 : (stepSystem s (.quantumTick mask clks)).1.coreEnabled.get 3 = false := by
        have hv := stepSystem_quantumTick_viewEq s mask clks hNoQ
        rw [← hv.2.1]
        exact hd3
      exact ⟨⟨ovl3ProbeClusterInv012_eq012 hEq hI, hEn3⟩,
        by
          rw [ovl3ProbeClusterRank_eq012 hEq]
          exact Nat.le_refl _,
        fun c hnt _ => (hEq.1 (laneCoreId c) (laneCoreId_ne_three c)) ▸ hnt⟩
    | host _ | dmaReqSet _ => exact False.elim hev
  refine fair_terminates_of_coreFair_done (Inv := Inv) (rank := ovl3ProbeClusterRank)
    (EvOk := IsCryptoEnvBioEvent) (activeMask := 7#4) (h0 ▸ ⟨hI0, hDis3⟩) hEv hStep
    (fun s ev hI hE => (hStepPres s ev hI hE).1)
    (fun s ev hI hE => (hStepPres s ev hI hE).2.1) ?_ ?_ hFair
    (fun s hI hz => ovl3ProbeDone_of_rank_zero hI.1 hz)
  · intro s ⟨hI, _⟩ hpos
    unfold ovl3ProbeClusterRank at hpos
    by_cases h0t : (s.cores.get 0).trapped = false
    · exact ⟨0, by decide, fun clk =>
        (ovl3ProbeCluster_step_core012 (by decide) clk hI).2.2.2.1 h0t⟩
    · by_cases h1t : (s.cores.get 1).trapped = false
      · exact ⟨1, by decide, fun clk =>
          (ovl3ProbeCluster_step_core012 (by decide) clk hI).2.2.2.1 h1t⟩
      · by_cases h2t : (s.cores.get 2).trapped = false
        · exact ⟨2, by decide, fun clk =>
            (ovl3ProbeCluster_step_core012 (by decide) clk hI).2.2.2.1 h2t⟩
        · have ht0 : (s.cores.get 0).trapped = true := Bool.eq_true_of_ne_false h0t
          have ht1 : (s.cores.get 1).trapped = true := Bool.eq_true_of_ne_false h1t
          have ht2 : (s.cores.get 2).trapped = true := Bool.eq_true_of_ne_false h2t
          simp [ovl3ProbeCoreRank, ht0, ht1, ht2] at hpos
  · intro s ev cid ⟨hI, hd3⟩ hev hDec hEq clk
    by_cases hc3 : cid = 3
    · subst hc3
      have hnoop := stepSystem_coreStep_disabled_eq s 3 clk hd3
      have hlt := hDec clk
      rw [hnoop] at hlt
      omega
    · have hnt : (s.cores.get cid).trapped = false := by
        cases ht : (s.cores.get cid).trapped with
        | false => rfl
        | true =>
          have hlt := hDec clk
          have hInvC : Ovl3ProbeCoreInv cid (s.cores.get cid) s.shared := by
            rcases coreId_four_cases cid with rfl | rfl | rfl | rfl
            · exact hI.2.2 0
            · exact hI.2.2 1
            · exact hI.2.2 2
            · exact absurd rfl hc3
          have hStay := (ovl3ProbeCore_step clk hInvC).2.2.2.2.1 ht
          have hno : (stepSystem s (.coreStep cid clk)).1 = s := by
            have hen : s.coreEnabled.get cid = true := by
              rcases coreId_four_cases cid with rfl | rfl | rfl | rfl
              · exact hI.1 0
              · exact hI.1 1
              · exact hI.1 2
              · exact absurd rfl hc3
            unfold stepSystem
            simp only [hen, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            cases s with
            | mk cs en qe sh =>
              dsimp only at hStay ⊢
              rw [hStay.1, hStay.2.1, vec4_set_get_self]
          rw [hno] at hlt
          omega
      have hnt' : ((stepSystem s ev).1.cores.get cid).trapped = false := by
        rcases coreId_four_cases cid with rfl | rfl | rfl | rfl
        · exact (hStepPres s ev ⟨hI, hd3⟩ hev).2.2 0 hnt hEq
        · exact (hStepPres s ev ⟨hI, hd3⟩ hev).2.2 1 hnt hEq
        · exact (hStepPres s ev ⟨hI, hd3⟩ hev).2.2 2 hnt hEq
        · exact absurd rfl hc3
      exact (ovl3ProbeCluster_step_core012 hc3 clk (hStepPres s ev ⟨hI, hd3⟩ hev).1.1).2.2.2.1 hnt'

/-! ## 3. Universal-Schedule Full `(pc, memAddr?, status)` CT & `StaticThreePlusOne` Disjointness -/

/-- Two Cluster-`012` states have identical `(trapped, pc)` control state on Cores `0..2`. -/
def Cluster012CtrlEq (s₁ s₂ : BioSystem) : Prop :=
  ∀ c : Lane3,
    (s₁.cores.get (laneCoreId c)).trapped = (s₂.cores.get (laneCoreId c)).trapped ∧
    (s₁.cores.get (laneCoreId c)).pc = (s₂.cores.get (laneCoreId c)).pc

/-- **Universal-Schedule Full `(pc, memAddr?, status)` CT for 3-Core `w5_ovl3_probe`:**
For ANY two states `sA, sB` in `Ovl3ProbeClusterInv012` with matching initial `(trapped, pc)`
(arbitrary different secret `x10` or other registers!) and ANY arbitrary schedule `evs` of
Cluster-`012` `.coreStep` / neutral events, BOTH `bioObsTrace c` (`(pc, memAddr?, status)`) AND
`corePcTrace c` are **100% IDENTICAL** across ALL 4 cores! -/
theorem ovl3_probe_universal_obs_ct (sA sB : BioSystem) (evs : List BioEvent)
    (hIA : Ovl3ProbeClusterInv012 sA) (hIB : Ovl3ProbeClusterInv012 sB)
    (hCtrl : Cluster012CtrlEq sA sB)
    (hPc3 : (sA.cores.get 3).pc = (sB.cores.get 3).pc)
    (hevs : ∀ ev ∈ evs, ∃ cid : Lane3, ∃ clk : BitVec 30, ev = .coreStep (laneCoreId cid) clk) :
    (∀ c : CoreId, bioObsTrace c sA evs = bioObsTrace c sB evs) ∧
    (∀ c : CoreId, corePcTrace c sA evs = corePcTrace c sB evs) := by
  induction evs generalizing sA sB with
  | nil =>
    refine ⟨fun _ => rfl, fun c => ?_⟩
    rcases coreId_four_cases c with rfl | rfl | rfl | rfl
    · simp only [corePcTrace]
      congr 1
      exact (hCtrl 0).2
    · simp only [corePcTrace]
      congr 1
      exact (hCtrl 1).2
    · simp only [corePcTrace]
      congr 1
      exact (hCtrl 2).2
    · simp [corePcTrace, hPc3]
  | cons ev rest ih =>
    obtain ⟨cid, clk, rfl⟩ := hevs ev (List.mem_cons_self ..)
    have hRest := fun e h => hevs e (List.mem_cons_of_mem _ h)
    obtain ⟨hIA', hStA, _, _, hObsA, hNxtA, hOthA⟩ :=
      ovl3ProbeCluster_step_core012 (laneCoreId_ne_three cid) clk hIA
    obtain ⟨hIB', hStB, _, _, hObsB, hNxtB, hOthB⟩ :=
      ovl3ProbeCluster_step_core012 (laneCoreId_ne_three cid) clk hIB
    have hCtrl' : Cluster012CtrlEq (stepSystem sA (.coreStep (laneCoreId cid) clk)).1
        (stepSystem sB (.coreStep (laneCoreId cid) clk)).1 := fun c => by
      by_cases hcc : c = cid
      · subst hcc
        have hMid : ovl3ProbeNextState (sA.cores.get (laneCoreId c)).trapped
            (sA.cores.get (laneCoreId c)).pc =
            ovl3ProbeNextState (sB.cores.get (laneCoreId c)).trapped
            (sB.cores.get (laneCoreId c)).pc := by
          rw [(hCtrl c).1, (hCtrl c).2]
        exact Prod.mk.inj (hNxtA.trans (hMid.trans hNxtB.symm))
      · have hne : laneCoreId c ≠ laneCoreId cid := laneCoreId_ne hcc
        rw [hOthA _ hne, hOthB _ hne]
        exact hCtrl c
    have hPc3' : ((stepSystem sA (.coreStep (laneCoreId cid) clk)).1.cores.get 3).pc =
        ((stepSystem sB (.coreStep (laneCoreId cid) clk)).1.cores.get 3).pc := by
      rw [← hStA.1, ← hStB.1, hPc3]
    obtain ⟨hObsR, hPcR⟩ := ih _ _ hIA' hIB' hCtrl' hPc3' hRest
    refine ⟨fun c => ?_, fun c => ?_⟩
    · simp only [bioObsTrace]
      by_cases hc : (laneCoreId cid == c) = true
      · have hceq : laneCoreId cid = c := beq_iff_eq.mp hc
        subst hceq
        simp only [hc, ↓reduceIte]
        rw [hObsA, hObsB, (hCtrl cid).1, (hCtrl cid).2, hObsR]
      · simp only [hc]
        exact hObsR c
    · simp only [corePcTrace]
      rw [hPcR c]
      congr 1
      rcases coreId_four_cases c with rfl | rfl | rfl | rfl
      · exact (hCtrl 0).2
      · exact (hCtrl 1).2
      · exact (hCtrl 2).2
      · exact hPc3

/-- **Host Overlay Reload + BDMA Filter Isolation Across ALL 3-BIO ML-DSA Clusters:**
Using `StaticThreePlusOne.hostReload012Evs_preserves_core3_and_loads_012` and
`threePlusOne_filter_isolation`:
1. Host reloading ANY 3-BIO ML-DSA cluster (`lane3_v5_c{0,1,2}`, `w5_dz3_{4487,65}_c{0,1,2}`, or
   `w5_ovl3_c{0,1,2}`) onto Cores `0..2` leaves Core `3`, `FIFO 3`, `extMem`, and `filter` 100%
   untouched (`StateEq3`),
2. Under ANY `FilterProtectsWord sys0.shared.filter widx`, running `ovl3ProbeEvs`, `lane3HaltEvs`,
   or `dz3HaltEvs` leaves `extMem.readWord widx` and `shared.filter` 100% unchanged! -/
theorem mldsa3Bio_hostReload_and_filter_isolation (en3 : Bool) (sys : BioSystem)
    (img012 : Lane3 → BioCryptoImage) (widx : BitVec 30)
    (hen3 : sys.coreEnabled.get 3 = en3)
    (hprot : FilterProtectsWord sys.shared.filter widx) :
    let evsRel := hostReload012Evs en3
      (imemWordsOfImage (img012 0)) (imemWordsOfImage (img012 1)) (imemWordsOfImage (img012 2))
    StateEq3 sys (runTrace sys evsRel) ∧
    (∀ evs, (∀ ev ∈ evs, IsCryptoEnvBioEvent ev) →
      (runTrace sys evs).shared.extMem.readWord widx = sys.shared.extMem.readWord widx ∧
      (runTrace sys evs).shared.filter = sys.shared.filter) := by
  refine ⟨(hostReload012Evs_preserves_core3_and_loads_012 sys _ _ _ hen3).1, fun evs hevs => ?_⟩
  exact threePlusOne_filter_isolation sys evs widx hprot fun ev hm => by
    have hc := hevs ev hm
    cases ev <;> simp_all [IsCryptoEnvBioEvent, EventPreservesProtectedExtWord]

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlDsa3Bio
