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
`(pc, memAddr?, status)` constant-time noninterference (`bioObsTrace`) for the 3-BIO ML-DSA suite.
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

/-- **Single-Step `w5_ovl3_probe` Master Lemma (`ovl3ProbeCore_step`):** -/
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
  · have hstep : r = (c, sh, .blocked .trapped) := by simp [r, stepCore, htr]
    have hmem : bioStepMemAddr? cid c sh env = none := by simp [bioStepMemAddr?, htr]
    rw [hstep]
    exact ⟨by simp [Core012ConfinedAt, htr],
      by simp [NoQuantumAccess, isWaitingQuantum, stepCore, htr],
      ⟨him, hnp, .inl ⟨htr, hpc⟩⟩, fun h => absurd (h.symm.trans htr) (by decide),
      fun _ => ⟨rfl, rfl, rfl⟩, by simp [ovl3ProbeNextState, htr],
      by simp [hmem, ovl3ProbeExpectedObs, htr], rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩
  · have hcm := ovl3_probe_code him
    have hConfOfDec : ∀ (d : DecodedBioInstr) (off : Nat) (hS : (bioDecode
        (readU16LE w5Ovl3ProbeSubr off)
        (readU16LE w5Ovl3ProbeSubr (off + 2) ++ readU16LE w5Ovl3ProbeSubr off)).isSome = true),
        isLocalRamAddr (c.pc &&& ~~~1#32) = true →
        isLocalRamAddr ((c.pc &&& ~~~1#32) + 2#32) = true →
        bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
          (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = some d →
        d = probeDecInstr off hS →
        (bioFifoRdMask (probeDecInstr off hS)).getLsbD 3 = false →
        (probeDecInstr off hS).raddr1 ≠ .x19 → (probeDecInstr off hS).raddr2 ≠ .x19 →
        (probeDecInstr off hS).raddr1 ≠ .x21 → (probeDecInstr off hS).raddr2 ≠ .x21 →
        (∀ rd, (probeDecInstr off hS).rd = some rd →
          rd ≠ .x19 ∧ rd ≠ .x21 ∧ rd ≠ .x22 ∧ rd ≠ .x23 ∧ rd ≠ .x24 ∧ rd ≠ .x25) →
        (∀ k a, bioStepMemAddr? cid c sh { quantum := false, clkCount := k } = some a →
          isLocalRamAddr a = true) →
        Core012ConfinedAt cid c sh := by
      intro d off hS hl0 hl2 hd heq hfm h1 h2 h3 h4 hrd hloc
      unfold Core012ConfinedAt
      simp only [hnt, Bool.false_eq_true, ↓reduceIte, hnp, hd]
      subst heq
      exact ⟨hl0, hl2, hfm, h1, h2, h3, h4, hrd, hloc⟩
    have hRun : ∀ {c₁ sh₁ ops pcs}, CoreIoExec cid c sh [clk] c₁ sh₁ ops pcs →
        r.1 = c₁ ∧ r.2.1 = sh₁ := fun hs => by
      have hr := hs.run_eq
      simp only [nonQuantumEnvs, List.map_cons, List.map_nil, bioCoreSteps] at hr
      exact Prod.mk.inj hr
    rcases hcases with hpc | ⟨hpc, hx11⟩ | ⟨hpc, hx11⟩ | hpc
    · obtain ⟨d0, hd0, hop0, hsz0, hwf0, hng0⟩ := decode_of_checkSubInstr3 hcm (off := 0)
        (op := .LUI .x11 (.int64 1)) (sz := 4) (by decide) (by decide) (by decide) (by decide)
      have hs0 := coreIoExec_lui (cid := cid) (c := c) (sh := sh) clk hnt hnp (hpc ▸ hd0) hwf0
        hng0 hop0 (by decide) (by decide)
      rw [hpc, hsz0] at hs0
      obtain ⟨hc', hsh'⟩ := hRun hs0
      have hpc' : r.1.pc = 0x0004#32 := by
        rw [hc']
        dsimp only
        decide
      have hnt' : r.1.trapped = false := hc'.symm ▸ hnt
      have hstEq : r.2.2 = .stepped :=
        ((stepCore_status_of_transition hnt hnp).1 hnt' (by rw [hpc', hpc]; decide)).1
      have hmemNone : ∀ k, bioStepMemAddr? cid c sh { quantum := false, clkCount := k } = none :=
        fun _ => bioStepMemAddr_none_of_not_mem hnt hnp (by rw [hpc]; exact hd0) (by rw [hop0]; rfl)
      have hdEq : d0 = probeDecInstr 0 (by decide) := by
        rw [bioDecode_of_code hcm 0 (by decide) (by decide) (by decide)] at hd0
        exact Option.some.inj (hd0.symm.trans (Option.some_get (by decide : (bioDecode
          (readU16LE w5Ovl3ProbeSubr 0)
          (readU16LE w5Ovl3ProbeSubr (0 + 2) ++ readU16LE w5Ovl3ProbeSubr 0)).isSome = true)).symm)
      have hconf := hConfOfDec d0 0 (by decide) (by rw [hpc]; decide) (by rw [hpc]; decide)
        (by rw [hpc]; exact hd0) hdEq (by decide) (by decide) (by decide) (by decide) (by decide)
        (fun rd hrd => by
          have h : rd = .x11 := Option.some.inj (hrd.symm.trans (by decide))
          subst h; decide)
        (fun k _ ha => by rw [hmemNone k] at ha; cases ha)
      refine ⟨hconf, (hs0.prefix_safe 0 (by simp)).2.1,
        ⟨hsh'.symm ▸ him, hc'.symm ▸ hnp, .inr ⟨hnt', .inr (.inl ⟨hpc', by
          rw [hc']
          cases c.regs
          rfl⟩)⟩⟩,
        fun _ => by simp [ovl3ProbeCoreRank, hnt, hpc, hnt', hpc'],
        fun h => absurd (hnt.symm.trans h) (by decide),
        by simp [ovl3ProbeNextState, hnt, hpc, hnt', hpc'],
        by dsimp only [env]; simp [hmemNone clk, hstEq, ovl3ProbeExpectedObs, hnt, hpc],
        hsh'.symm ▸ rfl, hsh'.symm ▸ rfl, hsh'.symm ▸ rfl, hsh'.symm ▸ rfl, hsh'.symm ▸ rfl,
        fun _ _ => hsh'.symm ▸ rfl⟩
    · obtain ⟨d1, hd1, hop1, hsz1, hwf1, hng1⟩ := decode_of_checkSubInstr3 hcm (off := 4)
        (op := .ADDI .x11 .x11 (.int64 (-2048))) (sz := 4) (by decide) (by decide) (by decide)
        (by decide)
      have hs1 := coreIoExec_addi (cid := cid) (c := c) (sh := sh) clk hnt hnp (hpc ▸ hd1) hwf1
        hng1 hop1 (by decide) (by decide)
      rw [hpc, hsz1] at hs1
      obtain ⟨hc', hsh'⟩ := hRun hs1
      have hpc' : r.1.pc = 0x0008#32 := by
        rw [hc']
        dsimp only
        decide
      have hnt' : r.1.trapped = false := hc'.symm ▸ hnt
      have hstEq : r.2.2 = .stepped :=
        ((stepCore_status_of_transition hnt hnp).1 hnt' (by rw [hpc', hpc]; decide)).1
      have hmemNone : ∀ k, bioStepMemAddr? cid c sh { quantum := false, clkCount := k } = none :=
        fun _ => bioStepMemAddr_none_of_not_mem hnt hnp (by rw [hpc]; exact hd1) (by rw [hop1]; rfl)
      have hdEq : d1 = probeDecInstr 4 (by decide) := by
        rw [bioDecode_of_code hcm 4 (by decide) (by decide) (by decide)] at hd1
        exact Option.some.inj (hd1.symm.trans (Option.some_get (by decide : (bioDecode
          (readU16LE w5Ovl3ProbeSubr 4)
          (readU16LE w5Ovl3ProbeSubr (4 + 2) ++ readU16LE w5Ovl3ProbeSubr 4)).isSome = true)).symm)
      have hconf := hConfOfDec d1 4 (by decide) (by rw [hpc]; decide) (by rw [hpc]; decide)
        (by rw [hpc]; exact hd1) hdEq (by decide) (by decide) (by decide) (by decide) (by decide)
        (fun rd hrd => by
          have h : rd = .x11 := Option.some.inj (hrd.symm.trans (by decide))
          subst h; decide)
        (fun k _ ha => by rw [hmemNone k] at ha; cases ha)
      refine ⟨hconf, (hs1.prefix_safe 0 (by simp)).2.1,
        ⟨hsh'.symm ▸ him, hc'.symm ▸ hnp, .inr ⟨hnt', .inr (.inr (.inl ⟨hpc', by
          rw [hc']; simp only [show ¬(Reg.x11 = Reg.x0) by decide, ↓reduceIte, hx11]
          cases c.regs
          rfl⟩))⟩⟩,
        fun _ => by simp [ovl3ProbeCoreRank, hnt, hpc, hnt', hpc'],
        fun h => absurd (hnt.symm.trans h) (by decide),
        by simp [ovl3ProbeNextState, hnt, hpc, hnt', hpc'],
        by dsimp only [env]; simp [hmemNone clk, hstEq, ovl3ProbeExpectedObs, hnt, hpc],
        hsh'.symm ▸ rfl, hsh'.symm ▸ rfl, hsh'.symm ▸ rfl, hsh'.symm ▸ rfl, hsh'.symm ▸ rfl,
        fun _ _ => hsh'.symm ▸ rfl⟩
    · obtain ⟨d2, hd2, hop2, hsz2, hwf2, hng2⟩ := decode_of_checkSubInstr3 hcm (off := 8)
        (op := .SW .x10 ⟨.x11, 0⟩) (sz := 4) (by decide) (by decide) (by decide) (by decide)
      have hs2 := coreIoExec_sw_local (cid := cid) (c := c) (sh := sh) clk hnt hnp (hpc ▸ hd2)
        hwf2 hng2 hop2 (by decide) (by decide) (by rw [hx11]; decide)
      rw [hpc, hsz2] at hs2
      obtain ⟨hc', hsh'⟩ := hRun hs2
      have hpc' : r.1.pc = 0x000c#32 := by
        rw [hc']
        dsimp only
        decide
      have hnt' : r.1.trapped = false := hc'.symm ▸ hnt
      have hstEq : r.2.2 = .stepped :=
        ((stepCore_status_of_transition hnt hnp).1 hnt' (by rw [hpc', hpc]; decide)).1
      have hdEq : d2 = probeDecInstr 8 (by decide) := by
        rw [bioDecode_of_code hcm 8 (by decide) (by decide) (by decide)] at hd2
        exact Option.some.inj (hd2.symm.trans (Option.some_get (by decide : (bioDecode
          (readU16LE w5Ovl3ProbeSubr 8)
          (readU16LE w5Ovl3ProbeSubr (8 + 2) ++ readU16LE w5Ovl3ProbeSubr 8)).isSome = true)).symm)
      have hmemEq : ∀ k, bioStepMemAddr? cid c sh { quantum := false, clkCount := k } =
          some 0x0800#32 := fun _ => by
        rw [bioStepMemAddr_eq_of_mem hnt hnp (hpc ▸ hd2) (by
            unfold checkReadBlock
            rw [show bioQuantaRd d2 = false from hdEq.symm ▸ by decide,
              show bioFifoRdMask d2 = 0#4 from hdEq.symm ▸ by decide,
              show bioEventRd d2 = false from hdEq.symm ▸ by decide]; rfl)
          (.inr hop2) (by decide), hx11]
        decide
      have hconf := hConfOfDec d2 8 (by decide) (by rw [hpc]; decide) (by rw [hpc]; decide)
        (hpc ▸ hd2) hdEq (by decide) (by decide) (by decide) (by decide) (by decide)
        (fun _ hrd => by rw [show (probeDecInstr 8 (by decide)).rd =
          none by decide] at hrd; cases hrd)
        (fun k _ ha => by rw [hmemEq k] at ha; cases ha; decide)
      refine ⟨hconf, (hs2.prefix_safe 0 (by simp)).2.1,
        ⟨by rw [hsh']; simp only [vec4_get_set_eq, hx11]
            exact imemMatchesImage_writeWord_ge him (by decide) (by decide) _,
         hc'.symm ▸ hnp, .inr ⟨hnt', .inr (.inr (.inr hpc'))⟩⟩,
        fun _ => by simp [ovl3ProbeCoreRank, hnt, hpc, hnt', hpc'],
        fun h => absurd (hnt.symm.trans h) (by decide),
        by simp [ovl3ProbeNextState, hnt, hpc, hnt', hpc'],
        by dsimp only [env]; simp [hmemEq clk, hstEq, ovl3ProbeExpectedObs, hnt, hpc],
        hsh'.symm ▸ rfl, hsh'.symm ▸ rfl, hsh'.symm ▸ rfl, hsh'.symm ▸ rfl, hsh'.symm ▸ rfl,
        fun _ ho => by rw [hsh']; exact Vec4.get_set_of_ne _ ho.symm _⟩
    · have hd3 : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
          (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = none := by
        rw [hpc, show (0x000c#32 : BitVec 32) = 0#32 + BitVec.ofNat 32 12 by decide,
          bioDecode_of_code hcm 12 (by decide) (by decide) (by decide)]
        decide
      have hs3 := coreIoExec_trap (cid := cid) (c := c) (sh := sh) clk hnt hnp hd3
      obtain ⟨hc', hsh'⟩ := hRun hs3
      have htr' : r.1.trapped = true := hc'.symm ▸ rfl
      have hpc' : r.1.pc = 0x000c#32 := hc'.symm ▸ hpc
      have hstEq : r.2.2 = .trapped := (stepCore_status_of_transition hnt hnp).2 htr'
      have hconf : Core012ConfinedAt cid c sh := by
        unfold Core012ConfinedAt
        simp only [hnt, Bool.false_eq_true, ↓reduceIte, hnp, hd3]
        rw [hpc]
        exact ⟨by decide, by decide, trivial⟩
      refine ⟨hconf, (hs3.prefix_safe 0 (by simp)).2.1,
        ⟨hsh'.symm ▸ him, hc'.symm ▸ hnp, .inl ⟨htr', hpc'⟩⟩,
        fun _ => by simp [ovl3ProbeCoreRank, hnt, hpc, htr'],
        fun h => absurd (hnt.symm.trans h) (by decide),
        by simp [ovl3ProbeNextState, hnt, hpc, htr', hpc'],
        by rw [bioStepMemAddr_none_of_decode_none hnt hnp hd3]
           simp [hstEq, ovl3ProbeExpectedObs, hnt, hpc],
        hsh'.symm ▸ rfl, hsh'.symm ▸ rfl, hsh'.symm ▸ rfl, hsh'.symm ▸ rfl, hsh'.symm ▸ rfl,
        fun _ _ => hsh'.symm ▸ rfl⟩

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
    fun c => (hEq.2.2.2.1 (laneCoreId c) (laneCoreId_ne_three c)) ▸ hI.2.1 c, fun c => ?_⟩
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
  unfold ovl3ProbeClusterRank at hz
  have hOfZ : ∀ c : Lane3, ovl3ProbeCoreRank (s.cores.get (laneCoreId c)) = 0 →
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
  · exact hOfZ 0 (by change ovl3ProbeCoreRank (s.cores.get 0) = 0; omega)
  · exact hOfZ 1 (by change ovl3ProbeCoreRank (s.cores.get 1) = 0; omega)
  · exact hOfZ 2 (by change ovl3ProbeCoreRank (s.cores.get 2) = 0; omega)

/-- Phase-1 → Phase-2 bridge: post-load state `sL` satisfies `Ovl3ProbeClusterInv012`. -/
theorem ovl3ProbeClusterInv012_of_load (bio0 : BioSystem) (hR : Cluster012ResetReady ovl3Img bio0) :
    ∃ sL : BioSystem,
      BioSystemSteps ovl3LoadEvs (feedFifo0 ovl3ProbePacket bio0) sL ∧
      StateEq3 bio0 sL ∧
      Ovl3ProbeClusterInv012 sL := by
  obtain ⟨sL, hSteps, hSt3, hEnEq, hLane, _⟩ := ovl3_kahn_load_exec
    0x000015b7#32 0x80058593#32 0x00a5a023#32 0x00000000#32 bio0 hR
  exact ⟨sL, hSteps, hSt3, fun c => hEnEq ▸ hR.1 c, fun c => (hLane c).2.2.2.1,
    fun c => ⟨(hLane c).2.2.2.2 ▸ imemMatchesImage_write4Words_probe _, (hLane c).2.2.1,
      .inr ⟨(hLane c).2.1, .inl (hLane c).1⟩⟩⟩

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
  obtain ⟨_, _, hInv', hDec, hTrStay, hNxt, hObs, hFif, _, _, hExt, hFlt, hOtherIm⟩ :=
    ovl3ProbeCore_step clk (hI.2.2 c)
  have hSysEq : (stepSystem s (.coreStep (laneCoreId c) clk)).1 =
      { s with
        cores := s.cores.set (laneCoreId c)
          (stepCore (laneCoreId c) (s.cores.get (laneCoreId c)) s.shared
            { quantum := false, clkCount := clk }).1
        shared := (stepCore (laneCoreId c) (s.cores.get (laneCoreId c)) s.shared
            { quantum := false, clkCount := clk }).2.1 } := by
    simp [stepSystem, hEnC]
  have hRankSum : ∀ cNew shNew,
      ovl3ProbeClusterRank { s with cores := s.cores.set (laneCoreId c) cNew, shared := shNew } +
        ovl3ProbeCoreRank (s.cores.get (laneCoreId c)) =
      ovl3ProbeClusterRank s + ovl3ProbeCoreRank cNew := fun cNew shNew => by
    cases s with
    | mk cs ce qe sh =>
      cases cs
      rcases lane3_three_cases c with rfl | rfl | rfl <;>
        simp [ovl3ProbeClusterRank, laneCoreId, Vec4.get, Vec4.set] <;> omega
  have hLeSelf : ovl3ProbeCoreRank
      (stepCore (laneCoreId c) (s.cores.get (laneCoreId c)) s.shared
        { quantum := false, clkCount := clk }).1 ≤
      ovl3ProbeCoreRank (s.cores.get (laneCoreId c)) := by
    cases ht : (s.cores.get (laneCoreId c)).trapped with
    | false => exact Nat.le_of_lt (hDec ht)
    | true =>
      rw [(hTrStay ht).1]
      exact Nat.le_refl _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun o ho => ?_⟩
  · rw [hSysEq]
    refine ⟨hI.1, fun c' => hFif.symm ▸ hI.2.1 c', fun c' => ?_⟩
    by_cases hcc : c' = c
    · subst hcc
      simpa [Vec4.get_set_same] using hInv'
    · rw [Vec4.get_set_of_ne _ (laneCoreId_ne hcc).symm]
      rcases hI.2.2 c' with ⟨him', hnp', hst'⟩
      exact ⟨(hOtherIm (laneCoreId c') (laneCoreId_ne hcc)).symm ▸ him', hnp', hst'⟩
  · rw [hSysEq]
    exact ⟨(Vec4.get_set_of_ne _ hc3 _).symm, rfl, (hOtherIm 3 hc3.symm).symm,
      by rw [hFif], hExt.symm, hFlt.symm⟩
  · rw [hSysEq]
    have := hRankSum
      (stepCore (laneCoreId c) (s.cores.get (laneCoreId c)) s.shared
        { quantum := false, clkCount := clk }).1
      (stepCore (laneCoreId c) (s.cores.get (laneCoreId c)) s.shared
        { quantum := false, clkCount := clk }).2.1
    omega
  · intro hnt
    rw [hSysEq]
    have hlt := hDec hnt
    have := hRankSum
      (stepCore (laneCoreId c) (s.cores.get (laneCoreId c)) s.shared
        { quantum := false, clkCount := clk }).1
      (stepCore (laneCoreId c) (s.cores.get (laneCoreId c)) s.shared
        { quantum := false, clkCount := clk }).2.1
    omega
  · unfold bioCoreObs
    simp only [hEnC, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    exact hObs
  · rw [hSysEq, Vec4.get_set_same]
    exact hNxt
  · rw [hSysEq, Vec4.get_set_of_ne _ ho.symm]

/-- **Pure 3-Core `CoreFair` Liveness (`ovl3_probe_coreFair_terminates`):** -/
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
        rw [stepSystem_coreStep_disabled_eq s 3 clk hd3]
        exact ⟨⟨hI, hd3⟩, Nat.le_refl _, fun _ h _ => h⟩
      · obtain ⟨hI', hSt3, hLe, hDec, _, _, hOth⟩ := ovl3ProbeCluster_step_core012 hc3 clk hI
        refine ⟨⟨hI', hSt3.2.1.symm.trans hd3⟩, hLe, fun c hnt hEq => ?_⟩
        by_cases hcc : laneCoreId c = cid
        · have hlt := hDec (hcc ▸ hnt)
          omega
        · rw [hOth (laneCoreId c) hcc]
          exact hnt
    | pinChange p =>
      have hEq : StateEq012 s (stepSystem s (.pinChange p)).1 := by simp [stepSystem, StateEq012]
      exact ⟨⟨ovl3ProbeClusterInv012_eq012 hEq hI, hd3⟩,
        ovl3ProbeClusterRank_eq012 hEq ▸ Nat.le_refl _,
        fun c hnt _ => (hEq.1 (laneCoreId c) (laneCoreId_ne_three c)) ▸ hnt⟩
    | quantumTick mask clks =>
      have hNoQ : ∀ c : CoreId, s.coreEnabled.get c = true →
          NoQuantumAccess c (s.cores.get c) s.shared := fun c hen => by
        rcases coreId_four_cases c with rfl | rfl | rfl | rfl
        · exact (ovl3ProbeCore_step 0#30 (hI.2.2 0)).2.1
        · exact (ovl3ProbeCore_step 0#30 (hI.2.2 1)).2.1
        · exact (ovl3ProbeCore_step 0#30 (hI.2.2 2)).2.1
        · exact absurd (hd3.symm.trans hen) (by decide)
      have hv := stepSystem_quantumTick_viewEq s mask clks hNoQ
      have hEq := stateEq012_of_viewEq hv
      exact ⟨⟨ovl3ProbeClusterInv012_eq012 hEq hI, hv.2.1 ▸ hd3⟩,
        ovl3ProbeClusterRank_eq012 hEq ▸ Nat.le_refl _,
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
        · simp [ovl3ProbeCoreRank, Bool.eq_true_of_ne_false h0t, Bool.eq_true_of_ne_false h1t,
            Bool.eq_true_of_ne_false h2t] at hpos
  · intro s ev cid ⟨hI, hd3⟩ hev hDec hEq clk
    by_cases hc3 : cid = 3
    · subst hc3
      have hlt := hDec clk
      rw [stepSystem_coreStep_disabled_eq s 3 clk hd3] at hlt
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
          have hen : s.coreEnabled.get cid = true := by
            rcases coreId_four_cases cid with rfl | rfl | rfl | rfl
            · exact hI.1 0
            · exact hI.1 1
            · exact hI.1 2
            · exact absurd rfl hc3
          have hStay := (ovl3ProbeCore_step clk hInvC).2.2.2.2.1 ht
          have hno : (stepSystem s (.coreStep cid clk)).1 = s := by
            unfold stepSystem
            simp only [hen, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            cases s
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

/-- **Universal-Schedule Full `(pc, memAddr?, status)` CT for 3-Core `w5_ovl3_probe`:** -/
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
    · simpa [corePcTrace, laneCoreId] using (hCtrl 0).2
    · simpa [corePcTrace, laneCoreId] using (hCtrl 1).2
    · simpa [corePcTrace, laneCoreId] using (hCtrl 2).2
    · simp [corePcTrace, hPc3]
  | cons ev rest ih =>
    obtain ⟨cid, clk, rfl⟩ := hevs ev (List.mem_cons_self ..)
    obtain ⟨hIA', hStA, _, _, hObsA, hNxtA, hOthA⟩ :=
      ovl3ProbeCluster_step_core012 (laneCoreId_ne_three cid) clk hIA
    obtain ⟨hIB', hStB, _, _, hObsB, hNxtB, hOthB⟩ :=
      ovl3ProbeCluster_step_core012 (laneCoreId_ne_three cid) clk hIB
    have hCtrl' : Cluster012CtrlEq (stepSystem sA (.coreStep (laneCoreId cid) clk)).1
        (stepSystem sB (.coreStep (laneCoreId cid) clk)).1 := fun c => by
      by_cases hcc : c = cid
      · subst hcc
        exact Prod.mk.inj (hNxtA.trans
          ((show ovl3ProbeNextState _ _ =
            ovl3ProbeNextState _ _ by rw [(hCtrl c).1, (hCtrl c).2]).trans
            hNxtB.symm))
      · rw [hOthA _ (laneCoreId_ne hcc), hOthB _ (laneCoreId_ne hcc)]
        exact hCtrl c
    obtain ⟨hObsR, hPcR⟩ := ih _ _ hIA' hIB' hCtrl'
      (by rw [← hStA.1, ← hStB.1, hPc3]) (fun e h => hevs e (List.mem_cons_of_mem _ h))
    refine ⟨fun c => ?_, fun c => ?_⟩
    · simp only [bioObsTrace]
      by_cases hc : (laneCoreId cid == c) = true
      · have hceq := beq_iff_eq.mp hc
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

/-- **Host Overlay Reload + BDMA Filter Isolation Across ALL 3-BIO ML-DSA Clusters:** -/
theorem mldsa3Bio_hostReload_and_filter_isolation (en3 : Bool) (sys : BioSystem)
    (img012 : Lane3 → BioCryptoImage) (widx : BitVec 30)
    (hen3 : sys.coreEnabled.get 3 = en3)
    (hprot : FilterProtectsWord sys.shared.filter widx) :
    let evsRel := hostReload012Evs en3
      (imemWordsOfImage (img012 0)) (imemWordsOfImage (img012 1)) (imemWordsOfImage (img012 2))
    StateEq3 sys (runTrace sys evsRel) ∧
    (∀ evs, (∀ ev ∈ evs, IsCryptoEnvBioEvent ev) →
      (runTrace sys evs).shared.extMem.readWord widx = sys.shared.extMem.readWord widx ∧
      (runTrace sys evs).shared.filter = sys.shared.filter) :=
  ⟨(hostReload012Evs_preserves_core3_and_loads_012 sys _ _ _ hen3).1, fun evs hevs =>
    threePlusOne_filter_isolation sys evs widx hprot fun ev hm => by
      have hc := hevs ev hm
      cases ev <;> simp_all [IsCryptoEnvBioEvent, EventPreservesProtectedExtWord]⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlDsa3Bio
